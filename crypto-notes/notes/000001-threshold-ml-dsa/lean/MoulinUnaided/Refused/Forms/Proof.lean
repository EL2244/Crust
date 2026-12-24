import MoulinUnaided.Refused.Forms.Statement
import MoulinUnaided.Proof.Wire
import MoulinUnaided.Proof.WireKeys.Top
import MoulinUnaided.Proof.WireKeys.Started
import MoulinUnaided.Proof.First.Logs
import MoulinUnaided.Wire.Main
import MoulinUnaided.Proof.Many.Goal
import MoulinUnaided.Proof.Many.Top
import MoulinUnaided.Proof.Quantum.Lift
import MoulinUnaided.Proof.Many.Cheap
import MoulinUnaided.Proof.Many.Quantum
import MoulinUnaided.Proof.Quantum.Top
import MoulinUnaided.Quantum.Main
import MoulinUnaided.Many.Main
import MoulinUnaided.Proof.Sampled.Top
import MoulinUnaided.Sampled.Main
import MoulinUnaided.Secure.Main
import MoulinUnaided.Refused.Base
import Common.Threshold.Refused.Proof.BearingChannels
import Common.Threshold.Refused.Proof.BearingJudge
/-! # The last steps read only that the key was born -/
noncomputable section
open Common.Threshold.Refused.Proof (new_bearing protects_bearing bearingPlain)
section
namespace MoulinUnaided.Exchanges
open Classical Common Common.Threshold Common.Channels Moulin Finset Function
open IdealSigner (Oracle)
def ComposesBorn : Prop := IdealSigner.Classical → Refused.Secure
end MoulinUnaided.Exchanges
end

section
namespace MoulinUnaided
open Classical Common Common.Threshold Common.Channels Moulin
theorem onWire_ofBorn (h : ForgeriesBorn) : Refused.OnWire := fun f Q C A hA => by
  have := ((h τ _ _ rounds (protocol Q) (suite f) (model Q) (.random IdealSigner.Oracle.law) C 4 _ _ _
    ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []) (fun _ => .init, (.empty, 0), .init _)).1 A (budget hA)).2.1
  have r := running _ _ _ _ _ _ (.random IdealSigner.Oracle.law) f.hash readView
    (toCollision (τ := τ) (Γ := suite f) (Refused.leftOpen f Q C A) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])) readView_injective
  unfold Refused.wireForgery Refused.forgery Refused.wireCost Refused.toHash
  unfold Refused.leftOpen at r ⊢
  unfold price at this
  refine this.trans (add_le_add (by convert le_rfl) (add_le_add (add_le_add (by convert le_rfl) (by convert r)) (small_guesses f)))
theorem wireSecure_ofBorn (h : Refused.OnWire) (s : Refused.Secure) : Refused.WireSecure := fun f Q C A α n M hQ hα hA hn hM le => by
  have calls := sameCalls τ _ _ _ rounds (protocol Q) (suite f) A 2
  have := s Q C (simulator 2 A) α n (5 * M) ⟨hQ, hα, fun w => (((calls n).1 _ _ _ hn w).of_le fun x => by
    rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> exact id).law, fun w => ((calls M).2 hM w).law, by omega⟩
  have k := h f Q C A hA
  exact ⟨by linarith [this.1], by linarith [this.2]⟩
end MoulinUnaided
end

section
namespace MoulinUnaided.WireKeys
open Classical Common Common.Channels Common.Threshold Moulin
theorem oneKey_ofBorn (h : Refused.OnWire) (many : Common.Channels.ManyKeys) : Refused.WireOneKey := fun f Q C A n ⟨le, a, b⟩ => by
  have k := handles_open (b := 2) (fun _ _ x _ _ => acts_step x) (model Q) C
    (onLog ((model Q).bearing.unanswered 4) (fun _ => .init, (.empty, 0), .init _)) (A := A) (n := n) fun w => (a w).of_le fun x => by cases x <;> exact id
  have := h f Q C A ⟨fun w => (a w).mono le, b⟩
  unfold Refused.wireCost at this
  have e : prfMany (.random IdealSigner.Oracle.law) f.prf (toPrf (τ := τ) (Γ := suite f) (Refused.leftOpen f Q C A)) =
      oneKey _ f.prf (toPrf (τ := τ) (Γ := suite f) (Refused.leftOpen f Q C A)) (1280 * n) := many _ _ _ _ _ _ _ _ _ _ k
  rw [e] at this
  exact this
end MoulinUnaided.WireKeys
end

section
namespace MoulinUnaided.Exchanges
open Classical Function Common Common.Channels Common.Threshold Suite Many
open WireKeys (keyedHost game_draw)
open Moulin in
theorem toIdeal_ofBorn (many : Common.Channels.ManyKeys) (pair : PairKeys) : Refused.ToIdeal := by
  intro f Q C K₀ X _ _ _ κ σ party F₀ A B
  refine ⟨?_, fun o m h => calls_alone F₀ h fun _ => id⟩
  have a := pair _ K₀ (Octets 32) _ _ κ σ (.random IdealSigner.Oracle.law) F₀ (Refused.network f Q C party A)
  rw [many _ _ _ _ _ _ _ _ _ _ (WireKeys.handles_all _ ∅), Fintype.card_fin] at a
  have b : (Env.random IdealSigner.Oracle.law).Pr (idealKeys F₀ (Refused.network f Q C party A)) ≤ _ := ideal_le (τ := τ) (Γ := suite f) party F₀ (model Q) _ C _ A
  have : (wired (model Q)).adv (.random IdealSigner.Oracle.law) C (LogGoal.onWire (Γ := suite f)
    (onLog ((model Q).bearing.unanswered 4) (fun _ => .init, (.empty, 0), .init _))) B = Refused.wireForgery f Q C B :=
    congrArg ((wired (model Q)).adv _ C · B) (funext₂ fun a g => (via_self _).trans (by
      simp only [Model.unanswered, Model.forged, onLog, valid_eqBorn, new_eqBorn, answered_eq]))
  unfold Refused.forgeryOnKeys Refused.keyTerms oneKey
  linarith
theorem secure_ofBorn (t : Refused.ToIdeal) (k : Refused.WireOneKey) (s : MoulinUnaided.Refused.Secure) : Refused.Secure := by
  intro f Q C K₀ X _ _ _ κ σ party F₀ A α st n M hQ hα le hs hg hn hM cap A' B extra
  have a := (t f Q C K₀ X κ σ party F₀ A).1
  have b := k f Q C A' st ⟨le, calls_alone F₀ hs fun x => by cases x <;> exact id,
    calls_alone F₀ hg fun x => by rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> exact id⟩
  have calls := sameCalls τ _ _ _ rounds (protocol Q) (suite f) A' 2
  have c := s Q C (simulator 2 A') α n (5 * M) ⟨hQ, hα, fun w => (((calls n).1 _ _ _ (calls_alone F₀ hn fun _ => id) w).of_le fun x => by
    rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> exact id).law, fun w => ((calls M).2 (calls_alone F₀ hM fun _ => id) w).law, by omega⟩
  exact ⟨by linarith [c.1], by linarith [c.2]⟩
end MoulinUnaided.Exchanges
end

section
namespace MoulinUnaided
open Common Common.Threshold Classical Finset
variable {τ : Types} {O O' : Type} {RO : O → Type} {RO' : O' → Type} {S : Scheme τ O RO} {S' : Scheme τ O' RO'}
namespace Agree
variable {w : Log S} {w' : Log S'} (e : Agree w w') {M : Model S} {M' : Model S'} (f : Bear M M')
include e
include f
theorem protectsBorn {s h} (p : M.Protects w s h) : M'.Protects w' s h :=
  ⟨e.born ▸ p.1, fun h' r => e.fit f ▸ p.2 h' (e.symm.reach ⟨f.1.symm, f.2.symm⟩ r)⟩
end Agree
end MoulinUnaided
end

section
namespace MoulinUnaided
theorem on_wireBorn : Refused.OnWire := onWire_ofBorn Common.Channels.forgeriesBorn
theorem wire_secureBorn : Refused.Secure → Refused.WireSecure := wireSecure_ofBorn on_wireBorn
theorem wire_one_keyBorn : Refused.WireOneKey := WireKeys.oneKey_ofBorn on_wireBorn Common.Channels.many_keys
theorem exchanges_to_idealBorn : Exchanges.Refused.ToIdeal := Exchanges.toIdeal_ofBorn Common.Channels.many_keys Common.Channels.pair_keys
theorem exchanges_composeBorn : Exchanges.ComposesBorn := fun h => Exchanges.secure_ofBorn exchanges_to_idealBorn wire_one_keyBorn (composesBorn h)
end MoulinUnaided
end

section
namespace MoulinUnaided
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
variable {G : ℕ} {Q : Caps} (g : ℕ)
def ManyComposesBorn : Prop := IdealSigner.Classical → Refused.ManySecure
end MoulinUnaided
end

section
namespace MoulinUnaided.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
open IdealSigner (Oracle)
variable (Q : Caps) (C : Finset ℕ) (𝒜 : Forger Q)
def ComposesBorn : Prop := IdealSigner.Quantum → _root_.MoulinUnaided.Refused.QuantumSecure ∧ (IdealSigner.AtStock → Refused.AtStock) ∧
  (IdealSigner.Figure → Refused.Figure)
end MoulinUnaided.Quantum
end

section
namespace MoulinUnaided.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum Finset
open IdealSigner (Oracle)
variable {G : ℕ} {Q : Caps} (g : ℕ) (C : Finset ℕ) (𝒜 : ManyForger G Q)
def ManyComposesBorn : Prop := IdealSigner.Quantum → Refused.ManySecure
end MoulinUnaided.Quantum
end

section
namespace MoulinUnaided.Many
open Common Common.Threshold Common.Channels Moulin Classical Function Finset
open IdealSigner (Oracle)
variable {G g : ℕ} {Q : Caps} {bad : ℕ → Prop} {w u : Cfg G Q} {r : Config (scheme Q)}
variable (H : Tied bad g w u r)
include H
namespace Tied
theorem protectsBorn {s h} (b : BornAt g w h) (p : (capped _ Q).bearing.Protects w.log s h) : (model Q).bearing.Protects r.log s h := by
  obtain ⟨i, mem, n, sid, st, nt, o⟩ := b
  have := (H.back i n _ sid st rfl (Ours.free o)).2 _ nt
  refine ⟨.inr ⟨i, mem, party₁.2 ⟨n, _, this⟩⟩, fun _ _ => trivial⟩
end Tied
end MoulinUnaided.Many
end

section
namespace MoulinUnaided.Many
open Common Common.Threshold Common.Channels Moulin Classical Function Finset
open IdealSigner (Oracle)
variable {G g : ℕ} {Q : Caps} {C : Finset ℕ} {α : Type}
theorem manyKeysBorn : Refused.ManyKeys := fun G Q C A => by
  have := by_keys (C := C) (.random Oracle.law) A (fun f => (scheme Q).verify () f.origin.key f.msg f.sig) (·.origin)
    (fun f ok w => (ok ∧ (capped _ Q).bearing.Protects w.log true f.origin) ∧ (capped _ Q).bearing.New w.log w.log.Answered true 4 f)
    (fun f ok r => (ok ∧ (model Q).bearing.Protects r.log true f.origin) ∧ (model Q).bearing.New r.log r.log.Answered true 4 f) (fun _ _ _ h => h.1.2.1)
    fun g w u r f ok H b h => ⟨⟨h.1.1, H.protectsBorn b h.1.2⟩, new_bearing.2 (H.new (fun _ _ => Exists.imp fun _ => H.released) (new_bearing.1 h.2))⟩
  unfold Refused.forgeryMany Refused.forgery
  convert this using 2
  · funext f w; exact bind_assoc ..
  · congr 1
end MoulinUnaided.Many
end

section
namespace MoulinUnaided.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum _root_.Quantum.Lifting
open IdealSigner (Oracle)
theorem game_runBorn (Q C A) : (Refused.game Q C).run A () = (model Q).game C ((model Q).bearing.unanswered 4) A := by
  simp only [Code.run, Refused.game, Model.game, Model.play, bind_map_left]
  exact (Law.bind_assoc ..).symm
theorem game_pointwiseBorn (Q C) : Law.Pointwise Move.isOracle (fun _ => true) 1 (Refused.game Q C).host := fun x s hx => by
  cases x <;> first | exact ⟨call _, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩ | cases hx
theorem playedBorn : Refused.Played := fun Q C => by
  have run (A) : Refused.forgery Q C A = (Env.random Oracle.law).Pr ((Refused.game Q C).run A ()) := by rw [game_runBorn]; rfl
  refine ⟨run, game_pointwiseBorn Q C, tabled_random _ _, fun 𝒜 q d h T u => ?_⟩
  have meets : (𝒜.inside (Refused.game Q C)).Meets (fun _ => false) (Law.Plain (fun _ => true) · (1 * 1)) q d 0 :=
    ⟨u.1, fun _ => caps_after_none fun y => caps_serve _ (u.2 y.1) (fun f s v => plain_served (game_pointwiseBorn Q C) v s) _⟩
  have b := born _ _ _ _ _ _ T _ _ _ _ _ _ () (fun p : Prop => if p then 1 else 0) meets
  have same : (Env.random Oracle.law).law ((Refused.game Q C).run 𝒜.shadow ()) = (Env.random Oracle.law).law ((𝒜.inside (Refused.game Q C)).shadow ()) :=
    congrArg (PMF.bind _) (funext fun s => congrArg _ ((inside_alike 𝒜 _ (game_pointwiseBorn Q C) u ()).lawWith_eq _ s))
  rw [run, Env.Pr, same]
  refine congrArg ENNReal.toReal (.trans ?_ b)
  rw [tsum_eq_single True fun p hp => by rw [if_neg fun t => hp (eq_true t), mul_zero], if_pos trivial, mul_one]
end MoulinUnaided.Quantum
end

section
namespace MoulinUnaided.Many
open Common Common.Threshold Common.Channels Moulin Classical Function Finset Prog.Calls
open IdealSigner (Oracle)
variable {G : ℕ} {Q : Caps} {C : Finset ℕ}
theorem manySecure_ofBorn (s : Refused.Secure) : Refused.ManySecure := fun G Q C A α n M h1 range hn hM cap => by
  have each (g) := s Q C (atKey g C A) α _ _ ⟨h1, range, (atKey_counts g hn hM).1, (atKey_counts g hn hM).2, by omega⟩
  have sum {f : ℕ → ℝ} {x : ℝ} (h : ∀ g, Refused.forgery Q C (atKey g C A) ≤ f g + x) : Refused.forgeryMany G Q C A ≤ ∑ g ∈ Finset.range G, f g + G * x :=
    (manyKeysBorn G Q C A).trans ((sum_le_sum fun g _ => h g).trans_eq (by rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]))
  exact ⟨sum fun g => (each g).1, sum fun g => (each g).2⟩
end MoulinUnaided.Many
end

section
namespace MoulinUnaided.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum _root_.Quantum.Lifting Finset
open IdealSigner (Oracle)
variable {G : ℕ} {Q : Caps} (g : ℕ) (C : Finset ℕ) {𝒜 : ManyForger G Q} {q d h M : ℕ}
theorem many_runBorn (A) : (Refused.manyGame C G Q).run A () = (capped (many G Q) Q).game C ((capped _ Q).bearing.unanswered 4) A := by
  simp only [Code.run, Refused.manyGame, Model.game, Model.play, bind_map_left, opening]
  exact (Law.bind_assoc ..).symm
theorem manyPlayedBorn : Refused.ManyPlayed := fun G Q C 𝒜 q d h T u => by
  have pw : Law.Pointwise Move.isOracle (fun _ => true) 1 (Refused.manyGame C G Q).host := fun x s hx => by
    cases x <;> first | exact ⟨call _, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩ | cases hx
  have run : Refused.forgeryMany G Q C 𝒜.shadow = (Env.random Oracle.law).Pr ((Refused.manyGame C G Q).run 𝒜.shadow ()) := by
    rw [many_runBorn]; rfl
  have meets : (𝒜.inside (Refused.manyGame C G Q)).Meets (fun _ => false) (Law.Plain (fun _ => true) · (1 * 1)) q d 0 :=
    ⟨u.1, fun _ => caps_after_none fun y => caps_serve _ (u.2 y.1) (fun f s v => plain_served pw v s) _⟩
  have b := born _ _ _ _ _ _ T _ _ _ _ _ _ () (fun p : Prop => if p then 1 else 0) meets
  have same : (Env.random Oracle.law).law ((Refused.manyGame C G Q).run 𝒜.shadow ()) = (Env.random Oracle.law).law ((𝒜.inside (Refused.manyGame C G Q)).shadow ()) :=
    congrArg (PMF.bind _) (funext fun s => congrArg _ ((inside_alike 𝒜 _ pw u ()).lawWith_eq _ s))
  rw [run, Env.Pr, same]
  refine congrArg ENNReal.toReal (.trans ?_ b)
  rw [tsum_eq_single True fun p hp => by rw [if_neg fun t => hp (eq_true t), mul_zero], if_pos trivial, mul_one]
theorem manyKeysBorn : Refused.ManyKeys := fun G Q C 𝒜 f q d h M c u => by
  have w (g) := key_within (ok' := (Law.Plain Move.isOracle · 1)) g C u c (fun _ v => v) fun _ s v => plain_served (Many.cheapKeys G Q g).pointwise v s
  have like (g i) : Alike (atKey g C 𝒜.shadow i) ((guessing g C 𝒜 f h M).shadow i) := by
    rw [key_run]
    exact (inside_alike 𝒜 _ (Many.cheapKeys G Q g).pointwise c i).trans
      (Log.cutOff _ _ _ _ _ _ _ _ _ _ _ q d 0 ((w g).2 i) ((w g).1.2 i)).1.symm
  refine ⟨(Many.manyKeysBorn G Q C _).trans_eq (sum_congr rfl fun g _ => Prog.Same.pr (.of_alike ?_) _), fun g => ⟨⟨(trims _ _ _ _ _ _ _ _ _ _ _ (w g)).1,
    fun i => ((like g i).calls_iff _).1 fun k _ => law_map Prod.fst ((Many.cheapKeys G Q g).sends (u _) _)⟩, fun enc v => ?_⟩⟩
  · exact Alike.bind_left (Alike.bind_right _ fun y => Alike.serve_left (like g _) _ _) _
  · refine (trims _ _ _ _ _ _ _ _ _ _ _ (key_within g C u v (fun _ e => e.plain) ?_)).1
    rintro _ s ⟨x, hx, rfl⟩
    cases x <;> cases hx
    exact ⟨.oracle _, rfl, rfl⟩
theorem manySecure_ofBorn (s : _root_.MoulinUnaided.Refused.QuantumSecure) : Refused.ManySecure := fun G Q C 𝒜 f α q d h M h1 range c u cap => by
  obtain ⟨a, b⟩ := manyKeysBorn G Q C 𝒜 f q d h M c u
  refine a.trans ((sum_le_sum fun g _ => (s Q C _ α q d _ _ ⟨h1, range, (b g).1, by omega⟩).1).trans_eq ?_)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
end MoulinUnaided.Quantum
end

section
namespace MoulinUnaided.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
variable {Q : Caps} (C : Finset ℕ) {𝒜 : Forger Q} {q d h M : ℕ}
theorem to_muBorn (on : OnlineBorn) (ideal : IdealSigner.Quantum) {α} (u : Inside Q 𝒜 α q d h M) :
    Refused.forgery Q C 𝒜.shadow ≤ (IdealSigner.game Q.signer .mu).chance (circuit Q C 𝒜 h M).shadow + added Q q d h M := by
  obtain ⟨h1, range, counts, cap⟩ := u
  have m := (ideal Q.signer α _ _ _ _ _ range (circuit_caps C counts) (circuit_sends C counts) (by omega)).2.2
  have o := on Q C 𝒜.shadow h1
  rw [show Core.simulator Q (toCore Q C 𝒜.shadow) = reduction Q C 𝒜.shadow from rfl, chance_alike _ (circuit_alike C counts)] at o
  unfold added gains
  linarith
theorem composes_ofBorn (on : OnlineBorn) : ComposesBorn := fun ideal => by
  refine ⟨fun Q C 𝒜 α q d h M u => ?_, fun stock Q C 𝒜 α q d h M pre S N L u l l' => ?_, fun figure Q C 𝒜 q d h M z u => ?_⟩
  · have m := to_muBorn C on ideal u
    obtain ⟨-, range, counts, cap⟩ := u
    obtain ⟨f, l, -⟩ := ideal Q.signer α _ _ _ _ _ range (circuit_caps C counts) (circuit_sends C counts) (by omega)
    exact ⟨m.trans (add_le_add l le_rfl), m.trans (add_le_add f le_rfl)⟩
  · have m := to_muBorn C on ideal u
    obtain ⟨-, range, counts, cap⟩ := u
    exact m.trans (add_le_add (stock Q.signer α _ _ _ _ _ pre S N L range (circuit_caps C counts) (circuit_sends C counts)
      (by omega) l l') le_rfl)
  · have a := added_le z
    obtain ⟨h1, hr, hb, ha, hd, hq, hM⟩ := z
    have range : IdealSigner.Range Q.signer 4096 := ⟨ha, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩
    have m := to_muBorn C on ideal ⟨h1, range, u, by omega⟩
    obtain ⟨f, l⟩ := figure Q.signer _ _ _ _ _ range hr (circuit_caps C u) (circuit_sends C u) hd (by omega)
    exact ⟨by linarith, by linarith⟩
end MoulinUnaided.Quantum
end

section
namespace MoulinUnaided.Quantum.Main
theorem playedBorn : Refused.Played := Quantum.playedBorn
theorem composesBorn : ComposesBorn := composes_ofBorn onlineBorn
end MoulinUnaided.Quantum.Main
end

section
namespace MoulinUnaided.Many.Main
theorem composesBorn : ManyComposesBorn := fun h => manySecure_ofBorn (MoulinUnaided.composesBorn h)
theorem playedBorn : Quantum.Refused.ManyPlayed := Quantum.manyPlayedBorn
theorem quantum_composesBorn : Quantum.ManyComposesBorn := fun h => Quantum.manySecure_ofBorn (Quantum.Main.composesBorn h).1
end MoulinUnaided.Many.Main
end

section
namespace MoulinUnaided
open Common Common.Threshold Common.Channels Moulin
open IdealSigner (Oracle)
def SampledComposesBorn : Prop := IdealSigner.Classical → Refused.SampledSecure
end MoulinUnaided
end

section
namespace MoulinUnaided.Sampled
open Common Common.Threshold Common.Channels Moulin Classical Function
open IdealSigner (Oracle)
open scoped ENNReal
variable {Q : Caps} {bad : ℕ → Prop}
theorem samplerCostBorn : Refused.SamplerCost := fun Q C A => by
  have k1 : 1 ≤ κ := one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le)
  have pos : 0 ≤ (one ^ 1301) ^ (Q.resharings + 1) := by have := one_le; positivity
  refine (Below.pr pos ?_ _).trans (mul_le_mul_of_nonneg_right (factor_le _) (Env.pr_nonneg ..))
  rw [ENNReal.ofReal_pow (by have := one_le; positivity), ENNReal.ofReal_pow (zero_le_one.trans one_le)]
  refine Up.bind (p := (scheme Q).setup) (p' := (scheme Q).setup) (T := fun m a b => a = b ∧ Room Q a.2.2.1.1 m)
    (U := fun m r r' => r.1 = r'.1 ∧ Tied m r.2 r'.2) (.draw _ fun _ => .ret ⟨rfl, ∅, nofun, (add_comm ..).le⟩) ?_ _ _ ?_
  · rintro m ⟨pub, st, z⟩ _ ⟨rfl, room⟩
    dsimp only; rw [serve_via]
    exact Up.serve up_move _ ⟨by simp only [upLog, List.map_map]; rfl, rfl, rfl, room⟩
  · rintro m ⟨f, g⟩ ⟨_, g'⟩ ⟨rfl, e, -⟩
    simp only [Model.unanswered, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
    refine Up.same _ _ _ ?_
    rintro _ mat _ ⟨rfl, rfl⟩
    refine Up.same _ _ _ ?_
    rintro _ ok _ ⟨rfl, rfl⟩
    exact .ret (one_le_pow₀ k1) fun p => ⟨⟨p.1.1, e ▸ (agree g.log).symm.protects ⟨rfl, rfl⟩ p.1.2⟩, e ▸ (agree g.log).symm.new ⟨rfl, rfl⟩ p.2⟩
theorem secure_ofBorn (cost : Refused.SamplerCost) (s : Refused.Secure) : Refused.SampledSecure := fun Q C A α n M w =>
  have pos : 0 ≤ Q.sampler := (Real.exp_pos _).le
  ⟨(cost Q C A).trans (mul_le_mul_of_nonneg_left (s Q C A α n M w).1 pos), (cost Q C A).trans (mul_le_mul_of_nonneg_left (s Q C A α n M w).2 pos)⟩
end MoulinUnaided.Sampled
end

section
namespace MoulinUnaided
theorem sampler_costBorn : Refused.SamplerCost := Sampled.samplerCostBorn
theorem sampled_composesBorn : SampledComposesBorn := fun h => Sampled.secure_ofBorn sampler_costBorn (composesBorn h)
end MoulinUnaided
end

section
namespace MoulinUnaided
open Moulin
theorem secure_on_wireBorn : Refused.WireSecure := wire_secureBorn Refused.secure
theorem secure_on_keysBorn : Exchanges.Refused.Secure := exchanges_composeBorn IdealSigner.secure_classical
theorem secure_sampledBorn : Refused.SampledSecure := sampled_composesBorn IdealSigner.secure_classical
theorem secure_manyBorn : Refused.ManySecure := MoulinUnaided.Many.Main.composesBorn IdealSigner.secure_classical
theorem secure_quantum_stockBorn : Quantum.Refused.AtStock := (Quantum.Main.composesBorn IdealSigner.secure_quantum).2.1 IdealSigner.at_stock
theorem secure_quantum_figureBorn : Quantum.Refused.Figure := (Quantum.Main.composesBorn IdealSigner.secure_quantum).2.2 IdealSigner.in_numbers
theorem secure_quantum_manyBorn : Quantum.Refused.ManySecure := MoulinUnaided.Many.Main.quantum_composesBorn IdealSigner.secure_quantum
end MoulinUnaided
end

namespace MoulinUnaided
section
open Classical Common Common.Threshold Common.Channels Common.Threshold.Refused.Proof
theorem started_mono {τ : Types} [LinearOrder τ.Id] {O α β K₀ X : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ}
    {Γ : Suite ρ} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Γ.K] (party) (M : Model P.onBoard) (C) (p : α → Log P.onBoard → Prog O RO β)
    {f g : α → Log P.onBoard → β → Prop} (h : ∀ a w b, f a w b → g a w b) (F₀) (A : Exchanges.Starting P Γ κ σ X α) (E : Env O RO) :
    E.Pr (realKeys F₀ (Exchanges.started party (Exchanges.leftOpen M C (fun a w => f a w <$> p a w) A))) ≤
      E.Pr (realKeys F₀ (Exchanges.started party (Exchanges.leftOpen M C (fun a w => g a w <$> p a w) A))) := by
  unfold Exchanges.started Exchanges.leftOpen realKeys Model.game LogGoal.onWire
  simp only [via_map, serve_seq, serve_map, via_bind, _root_.map_bind, Functor.map_map]
  exact Prog.Le.pr _ (Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.ret fun u => ⟨h _ _ _ u.1, u.2⟩)
theorem onLog_judge {τ : Types} {O : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} (N : Model P.onBoard) (z) :
    onLog (N.unanswered 4) z = fun a w => (fun v => judge N (v, a, ⟨w, z.1, z.2⟩)) <$> P.onBoard.verify w.pub a.origin.key a.msg a.sig := by
  funext a w
  simp only [onLog, Model.unanswered, Model.forged, Model.valid, judge, ← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
theorem keys_larger (f Q C) {K₀ X : Type} [Fintype K₀] [Inhabited K₀] [AddCommGroup (Octets 32)] {κ : Capsule K₀} {σ} (party F₀)
    (A : Exchanges.Starting (protocol Q) (suite f) κ σ X (Forgery τ)) :
    Exchanges.forgeryOnKeys f Q C party F₀ A ≤ Exchanges.Refused.forgeryOnKeys f Q C party F₀ A := by
  unfold Exchanges.forgeryOnKeys Exchanges.Refused.forgeryOnKeys Exchanges.network Exchanges.Refused.network
  rw [onLog_judge (τ := τ) (model Q), onLog_judge (τ := τ) (model Q).bearing]
  exact started_mono (τ := τ) (Γ := suite f) party _ C _ (fun _ _ _ => judge_le _ _) F₀ A _
end
theorem formsLarger : Refused.FormsLarger := by
  refine ⟨fun f Q C A => ?_, fun G Q C A => ?_, fun Q C A => ?_, fun f Q C K₀ X _ _ _ κ σ party F₀ A => ?_⟩
  · unfold wireForgery Refused.wireForgery; exact (((bearingPlain _ _ _ _ (Common.Channels.wired (model Q))).2.2.2 _ C 4).1 A).2.1
  · unfold forgeryMany Refused.forgeryMany; exact (((bearingPlain _ _ _ _ (capped (many G Q) Q)).2.2.2 _ C 4).1 A).2.1
  · unfold sampledForgery Refused.sampledForgery; exact (((bearingPlain _ _ _ _ (capped (sampledScheme Q) Q)).2.2.2 _ C 4).1 _).2.1
  · exact keys_larger f Q C party F₀ A
end MoulinUnaided
