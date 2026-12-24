import Block.Refused.Forms.Statement
import Block.Proof.Many.Goal
import Block.Proof.Many.Top
import Block.Proof.Composed
import Block.Proof.Many.Cheap
import Block.Proof.Many.Quantum
import Block.Proof.Quantum.Top
import Block.Main
import Block.Quantum.Main
import Block.Many.Main
import Block.Proof.Tossed.Plan
import Block.Proof.Tossed.Ideal
import Block.Proof.Tossed.Counts
import Block.Proof.Tossed.Top
import Block.Tossed.Main
import Block.Proof.Wire
import Block.Wire.Main
import Block.Refused.Proof
import Common.Threshold.Refused.Proof.BearingChannels
import Common.Threshold.Refused.Proof.BearingJudge
/-! # The last steps read only that the key was born -/
noncomputable section
open Common.Threshold.Refused.Proof (new_bearing protects_bearing bearingPlain)
namespace Block
open MoulinTracked.Signer (Kit)
def ToCoreBorn : Prop := ∀ [Kit] Q C A, Q.names = 1 → Refused.forgery Q C A ≤ (Core.game Q).chance (toCore Q C A)
theorem toCore_holdsBorn : ToCoreBorn := fun Q C A h => Refused.Proof.toCore_le Q C A h
end Block
section
namespace Block
open Common Common.Threshold Moulin
open MoulinTracked.Signer (Kit)
def OnlineBorn : Prop := ∀ [Kit] Q C A, Q.names = 1 →
  Refused.forgery Q C A ≤ (MoulinTracked.Signer.game Q.signer .message).chance (Core.simulator Q (toCore Q C A)) + Q.checks
end Block
end

section
namespace Block
open Common Common.Threshold Moulin
open MoulinTracked.Signer (Kit Loss Holds bound toLattices toForgery lines18)
variable [kit : Kit] (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ))
def ComposesBorn : Prop := ∀ [Kit] cap (l : IdealSigner.Caps → Loss), Holds cap l →
  ∀ Q C A α n M, cap Q.signer → Within Q A α n M → Refused.Bounded Q C A (l Q.signer) α n M
def LinesBorn : Prop := letI := lines18
  Refused.Secure (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ Refused.Secure (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩
def WideLinesBorn : Prop := letI := wide18
  Refused.Secure (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ Refused.Secure (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
end Block
end

section
namespace Block
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinUnaided (Light)
open MoulinTracked.Signer (Kit Loss bound toLattices toForgery toStock lines18)
variable [kit : Kit]
variable {G : ℕ} {Q : Caps} (g : ℕ)
def ManyComposesBorn : Prop := ∀ [Kit] N l, 1 ≤ l.a → 0 ≤ l.c → 0 ≤ l.e → Refused.Secure N l → Refused.ManySecure N l
end Block
end

section
namespace Block.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
open IdealSigner (Oracle)
open MoulinUnaided (Light)
open MoulinUnaided.Quantum (carry)
open MoulinTracked.Signer (Kit Loss Holds bound toLattices toForgery toStock lines18)
variable [kit : Kit]
variable (Q : Caps) (C : Finset ℕ) (𝒜 : Forger Q)
def ComposesBorn : Prop := ∀ [Kit] cap (l : IdealSigner.Caps → Loss), Holds cap l → ∀ Q C 𝒜 α q d h M, cap Q.signer → Inside Q 𝒜 α q d h M →
  let l := l Q.signer; Refused.Bounded Q C 𝒜 l α q d h M ∧ (1 ≤ l.a → 0 ≤ l.c → 0 ≤ l.e → Refused.Stocked Q C 𝒜 l α q d h M)
end Block.Quantum
end

section
namespace Block.Many
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function Finset
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {G g : ℕ} {Q : Caps} {bad : ℕ → Prop} {w u : Cfg G Q} {r : Config (scheme Q)}
variable (H : Tied bad g w u r)
include H
namespace Tied
theorem protectsBorn {s h} (b : BornAt g w h) (p : (capped _ Q).bearing.Protects w.log s h) : (model Q).bearing.Protects r.log s h := by
  obtain ⟨i, mem, n, sid, st, nt, o⟩ := b
  have := (H.back i n _ sid st rfl (Ours.free o)).2 _ nt
  refine ⟨.inr ⟨i, mem, party₁.2 ⟨n, _, this⟩⟩, fun _ _ => trivial⟩
end Tied
end Block.Many
end

section
namespace Block.Many
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function Finset
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {G g : ℕ} {Q : Caps} {C : Finset ℕ} {α : Type}
omit kit in
theorem manyKeysBorn : Refused.ManyKeys := fun G Q C A => by
  have := by_keys (C := C) (.random Oracle.law) A (fun f => (scheme Q).verify () f.origin.key f.msg f.sig) (·.origin)
    (fun f ok w => (ok ∧ (capped _ Q).bearing.Protects w.log true f.origin) ∧ (capped _ Q).bearing.New w.log w.log.Answered true 4 f)
    (fun f ok r => (ok ∧ (model Q).bearing.Protects r.log true f.origin) ∧ (model Q).bearing.New r.log r.log.Answered true 4 f) (fun _ _ _ h => h.1.2.1)
    fun g w u r f ok H b h => ⟨⟨h.1.1, H.protectsBorn b h.1.2⟩, new_bearing.2 (H.new (fun _ _ => Exists.imp fun _ => H.released) (new_bearing.1 h.2))⟩
  unfold Refused.forgeryMany Refused.forgery
  convert this using 2
  · funext f w; exact bind_assoc ..
  · congr 1
end Block.Many
end

section
namespace Block
open Common Common.Threshold Moulin
open MoulinTracked.Signer (Kit Loss Holds bound toLattices toForgery lines18)
set_option exponentiation.threshold 6000
theorem online_ofBorn (a : ToCoreBorn) (b : Core.Simulated) : OnlineBorn := fun Q C A h => (a Q C A h).trans (b Q _)
theorem composes_ofBorn (on : OnlineBorn) (count : Counted) : ComposesBorn := by
  rintro _ cap l ideal Q C A α n M hcap ⟨h1, a1, a2, calls, sends, room⟩
  obtain ⟨c, s⟩ := count Q C A n M calls sends
  obtain ⟨f, t, m⟩ := (ideal Q.signer α hcap a1 a2).1 _ _ _ c s (by omega)
  have e : ((1 : ℕ) : ℝ) * ((n + 462 * M : ℕ) : ℝ) + ((64 * (48 * M + 2) : ℕ) : ℝ) = hashed n M := by
    unfold hashed; push_cast; ring
  simp only [Gains.counted, e, mul_one_div] at f m
  have o := on Q C A h1
  have r : Q.signer.resharings = Q.resharings := rfl
  rw [r] at f t
  unfold Refused.Bounded Caps.extra reduction
  exact ⟨by linarith, by linarith⟩
theorem secure_ofBorn (h : ComposesBorn) [Kit] {N : ℕ} {l : Loss} (ideal : Holds (MoulinTracked.Signer.Within N) fun _ => l) : Refused.Secure N l :=
  fun Q C A α n M hb ha w => h _ _ ideal Q C A α n M ⟨hb, ha⟩ w
theorem lines_ofBorn (h : ComposesBorn) : LinesBorn :=
  ⟨@secure_ofBorn h lines18 _ _ MoulinTracked.Signer.Main.lines18.1, @secure_ofBorn h lines18 _ _ MoulinTracked.Signer.Main.lines18.2⟩
theorem wideLines_ofBorn (h : ComposesBorn) (w : WideSigner) : WideLinesBorn := ⟨@secure_ofBorn h wide18 _ _ w.1, @secure_ofBorn h wide18 _ _ w.2⟩
theorem inNumbers_ofBorn [kit : Kit] {N a E : ℕ} {c k p : ℝ} (H : Refused.Secure N ⟨a, c, 1 / 2 ^ E⟩) (a1 : 1 ≤ a) (c1 : 1 ≤ c)
    (hE : E ≤ 131) (hk : 1.0175 * (1.0001 * c) ≤ k) (p0 : 0 ≤ p) (hp : p ≤ ((a : ℝ) - 1) / a * (1 - 1 / 4096)) :
    Refused.InNumbers N k p E := fun Q C A n M hr hb ha w hn => by
  obtain ⟨t, f⟩ := H Q C A 4096 n M hb ha w
  obtain ⟨x0, x1⟩ := hashed_le hn
  have e0 : 0 ≤ Q.extra n M := add_nonneg (div_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_two) (by positivity))
    (by unfold Caps.checks; positivity)
  have one : Refused.forgery Q C A ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
  have f0 : 0 ≤ toForgery Q.signer (reduction Q C A) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have h0 : 0 ≤ hashed n M / 2 ^ 512 := div_nonneg (by linarith) (by positivity)
  have h1 : hashed n M / 2 ^ 512 + 1 / 2 ^ 4000 ≤ 1 / 2 ^ 300 :=
    (add_le_add (div_le_div_of_nonneg_right x1 (by positivity)) le_rfl).trans (by norm_num)
  have b1 := MoulinTracked.Signer.bound_figure (w := Refused.forgery Q C A - Q.extra n M) hr a1 c1 hE hk p0 hp (by linarith)
    (MoulinTracked.Signer.positive Q.signer (reduction Q C A)) le_rfl (sub_le_iff_le_add.2 t)
  have b2 := MoulinTracked.Signer.bound_figure (w := Refused.forgery Q C A - Q.extra n M) (Z := toForgery Q.signer (reduction Q C A) + 1 / 2 ^ 300)
    hr a1 c1 hE hk p0 hp (by linarith) (add_nonneg (add_nonneg f0 h0) (by positivity)) (by rw [add_assoc]; exact add_le_add le_rfl h1)
    (sub_le_iff_le_add.2 f)
  exact ⟨sub_le_iff_le_add.1 b1, sub_le_iff_le_add.1 b2⟩
theorem figure_ofBorn (h : LinesBorn) (w : WideLinesBorn) : Refused.Figure :=
  ⟨⟨@inNumbers_ofBorn lines18 _ _ _ _ _ _ h.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    @inNumbers_ofBorn lines18 _ _ _ _ _ _ h.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    @inNumbers_ofBorn wide18 _ _ _ _ _ _ w.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    @inNumbers_ofBorn wide18 _ _ _ _ _ _ w.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
end Block
end

section
namespace Block.Many
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function Finset Prog.Calls
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {G : ℕ} {Q : Caps} {C : Finset ℕ}
theorem endings_ofBorn {A : Adversary (many G Q) (Forgery τ)} {b : ℝ → ℝ} {μ x : ℝ} (mono : ∀ Y Z, 0 ≤ Y → Y ≤ Z → b Y ≤ b Z) (μ0 : 0 ≤ μ)
    (each : ∀ g, let B := reduction Q C (atKey g C A); Refused.forgery Q C (atKey g C A) ≤ b (MoulinTracked.Signer.toLattices Q.signer B) + x ∧
      Refused.forgery Q C (atKey g C A) ≤ b (MoulinTracked.Signer.toForgery Q.signer B + μ) + x) : Refused.Endings C A b μ (G * x) := by
  have sum {f : ℕ → ℝ} (h : ∀ g, Refused.forgery Q C (atKey g C A) ≤ f g + x) : Refused.forgeryMany G Q C A ≤ ∑ g ∈ Finset.range G, f g + G * x :=
    (manyKeysBorn G Q C A).trans ((sum_le_sum fun g _ => h g).trans_eq (by rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]))
  exact ⟨sum fun g => (each g).1, sum fun g => (each g).2, fun pre S N L l l' => sum fun g => (each g).2.trans (add_le_add (mono _ _
    (add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) μ0)
    (add_le_add (MoulinTracked.Signer.Main.to_stock _ _ pre S N L l l') le_rfl)) le_rfl)⟩
omit kit in
theorem manyComposesBorn : ManyComposesBorn := fun N l l₁ l₂ l₃ s G Q C A α n M ⟨hb, ha, h1, hn, hM⟩ a1 a2 cap =>
  endings_ofBorn (fun _ _ => MoulinTracked.Signer.bound_mono l₁ l₂ l₃ _ a1) (by unfold hashed; positivity) fun g =>
    s Q C (atKey g C A) α _ _ hb ha ⟨h1, a1, a2, (atKey_counts g hn hM).1, (atKey_counts g hn hM).2, by omega⟩
omit kit in
theorem manyLinesBorn (a : LinesBorn) (b : WideLinesBorn) : Refused.ManyLines :=
  ⟨⟨@manyComposesBorn MoulinTracked.Signer.lines18 _ _ (by norm_num) (by norm_num) (by norm_num) a.1,
    @manyComposesBorn MoulinTracked.Signer.lines18 _ _ (by norm_num) (by norm_num) (by norm_num) a.2⟩,
    @manyComposesBorn wide18 _ _ (by norm_num) (by norm_num) (by norm_num) b.1, @manyComposesBorn wide18 _ _ (by norm_num) (by norm_num) (by norm_num) b.2⟩
theorem manyInNumbersBorn {N E : ℕ} {k p : ℝ} (m : kit.m = 238) (hN : N ≤ 2 ^ 64) (k0 : 0 ≤ k) (p0 : 0 ≤ p) (H : Refused.InNumbers N k p E) :
    Refused.ManyInNumbers N k p E := fun G Q C A n M ⟨hb, ha, h1, hn, hM⟩ hr cap => by
  have mono (Y Z : ℝ) (y : 0 ≤ Y) (h : Y ≤ Z) : k * Y ^ p ≤ k * Z ^ p := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow y h p0) k0
  refine endings_ofBorn (fun Y Z y h => mono _ _ (by positivity) (add_le_add h le_rfl)) (by positivity) fun g => ?_
  obtain ⟨a, b⟩ := H Q C (atKey g C A) _ _ hr hb ha
    ⟨h1, by norm_num, by norm_num, (atKey_counts g hn hM).1, (atKey_counts g hn hM).2, by omega⟩ (by omega)
  have s := small Q (n + 39 * M) (2 * M) h1 hr (m ▸ hb.trans hN) ha (by omega)
  have c := mono _ _ (add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (by positivity))
    (le_add_of_nonneg_right (a := MoulinTracked.Signer.toForgery Q.signer (reduction Q C (atKey g C A)) + 1 / 2 ^ 300) (b := 1 / 2 ^ 4000) (by positivity))
  exact ⟨a.trans ((add_assoc ..).trans_le (add_le_add le_rfl (add_le_add le_rfl s))),
    b.trans ((add_assoc ..).trans_le (add_le_add c (add_le_add le_rfl s)))⟩
omit kit in
theorem manyFigureBorn (f : Refused.Figure) : Refused.ManyFigure :=
  ⟨⟨@manyInNumbersBorn MoulinTracked.Signer.lines18 _ _ _ _ rfl (by norm_num) (by norm_num) (by norm_num) f.1.1,
    @manyInNumbersBorn MoulinTracked.Signer.lines18 _ _ _ _ rfl le_rfl (by norm_num) (by norm_num) f.1.2⟩,
    @manyInNumbersBorn wide18 _ _ _ _ rfl (by norm_num) (by norm_num) (by norm_num) f.2.1,
    @manyInNumbersBorn wide18 _ _ _ _ rfl le_rfl (by norm_num) (by norm_num) f.2.2⟩
end Block.Many
end

section
namespace Block.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum _root_.Quantum.Lifting Finset
open IdealSigner (Oracle)
open MoulinUnaided (law_map)
open MoulinUnaided.Quantum (inside_alike)
open MoulinTracked.Signer (Kit Loss lines18)
variable [kit : Kit]
variable {G : ℕ} {Q : Caps} (g : ℕ) (C : Finset ℕ) {𝒜 : ManyForger G Q} {q d h M : ℕ}
theorem many_runBorn (A) : (Refused.manyGame C G Q).run A () = (capped (many G Q) Q).game C ((capped _ Q).bearing.unanswered 4) A := by
  simp only [Code.run, Refused.manyGame, Model.game, Model.play, bind_map_left, opening]
  exact (Law.bind_assoc ..).symm
omit kit in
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
omit kit in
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
theorem manySecure_ofBorn {N : ℕ} {l : Loss} (s : _root_.Block.Refused.QuantumSecure N l) (t : Refused.AtStock N l) : Refused.ManySecure N l := fun G Q C 𝒜 f α q d h M r h1 a1 a2 c u cap => by
  obtain ⟨a, b⟩ := manyKeysBorn G Q C 𝒜 f q d h M c u
  have i (g) : Inside Q (guessing g C 𝒜 f h M) α q d (h + 39 * M) (2 * M) := ⟨h1, a1, a2, (b g).1, by omega⟩
  have sum {y : ℕ → ℝ} {x : ℝ} (e : ∀ g, Refused.forgery Q C (guessing g C 𝒜 f h M).shadow ≤ y g + x) :
      Refused.forgeryMany G Q C 𝒜.shadow ≤ ∑ g ∈ range G, y g + G * x :=
    a.trans ((sum_le_sum fun g _ => e g).trans_eq (by rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]))
  exact ⟨sum fun g => (s Q C _ α q d _ _ r (i g)).1, sum fun g => (s Q C _ α q d _ _ r (i g)).2,
    fun pre S N L x y => sum fun g => t Q C _ α q d _ _ r (i g) pre S N L x y⟩
omit kit in
theorem manyLinesBorn (s : _root_.Block.Refused.QuantumLines) (t : Refused.LinesAtStock) : Refused.ManyLines :=
  ⟨⟨@manySecure_ofBorn lines18 _ _ s.1.1 t.1.1, @manySecure_ofBorn lines18 _ _ s.1.2 t.1.2⟩,
    @manySecure_ofBorn wide18 _ _ s.2.1 t.2.1, @manySecure_ofBorn wide18 _ _ s.2.2 t.2.2⟩
end Block.Quantum
end

section
namespace Block.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
open MoulinUnaided.Quantum (chance_alike)
open MoulinTracked.Signer (Kit Loss Holds lines18)
theorem to_muBorn [Kit] {Q : Caps} (C : Finset ℕ) {𝒜 : Forger Q} {q d h M : ℕ} (on : OnlineBorn) {cap l} (ideal : Holds cap l) {α}
    (hc : cap Q.signer) (u : Inside Q 𝒜 α q d h M) :
    Refused.forgery Q C 𝒜.shadow ≤ (MoulinTracked.Signer.game Q.signer .mu).chance (circuit Q C 𝒜 h M).shadow + added Q q d h M := by
  obtain ⟨h1, a1, a2, counts, room⟩ := u
  have m := ((ideal Q.signer α hc a1 a2).2 _ _ _ _ _ (circuit_caps C counts) (circuit_sends C counts) (by omega)).2.2
  have o := on Q C 𝒜.shadow h1
  rw [show Core.simulator Q (toCore Q C 𝒜.shadow) = reduction Q C 𝒜.shadow from rfl, chance_alike _ (circuit_alike C counts)] at o
  unfold added gains
  linarith
theorem composes_ofBorn (on : OnlineBorn) : ComposesBorn := by
  intro _ cap l ideal Q C 𝒜 α q d h M hc u
  have m := to_muBorn C on ideal hc u
  obtain ⟨-, a1, a2, counts, room⟩ := u
  obtain ⟨f, t, -⟩ := (ideal Q.signer α hc a1 a2).2 _ _ _ _ _ (circuit_caps C counts) (circuit_sends C counts) (by omega)
  exact ⟨⟨m.trans (add_le_add t le_rfl), m.trans (add_le_add f le_rfl)⟩, fun x y z pre S N L b b' =>
    m.trans (add_le_add (MoulinTracked.Signer.Main.at_stock cap l ideal Q.signer α _ _ _ _ _ pre S N L hc x y z a1 a2 (circuit_caps C counts)
      (circuit_sends C counts) (by omega) b b') le_rfl)⟩
theorem both_ofBorn (h : ComposesBorn) [Kit] {N : ℕ} {l : Loss} (ideal : Holds (MoulinTracked.Signer.Within N) fun _ => l) (x : 1 ≤ l.a) (y : 0 ≤ l.c)
    (z : 0 ≤ l.e) : _root_.Block.Refused.QuantumSecure N l ∧ Refused.AtStock N l :=
  ⟨fun Q C 𝒜 α q d n M r u => (h _ _ ideal Q C 𝒜 α q d n M r u).1, fun Q C 𝒜 α q d n M r u => (h _ _ ideal Q C 𝒜 α q d n M r u).2 x y z⟩
theorem lines_ofBorn (h : ComposesBorn) (w : WideSigner) : _root_.Block.Refused.QuantumLines ∧ Refused.LinesAtStock :=
  have a := @both_ofBorn h lines18 _ _ MoulinTracked.Signer.Main.lines18.1 (by norm_num) (by norm_num) (by norm_num)
  have a' := @both_ofBorn h lines18 _ _ MoulinTracked.Signer.Main.lines18.2 (by norm_num) (by norm_num) (by norm_num)
  have b := @both_ofBorn h wide18 _ _ w.1 (by norm_num) (by norm_num) (by norm_num)
  have b' := @both_ofBorn h wide18 _ _ w.2 (by norm_num) (by norm_num) (by norm_num)
  ⟨⟨⟨a.1, a'.1⟩, b.1, b'.1⟩, ⟨a.2, a'.2⟩, b.2, b'.2⟩
set_option exponentiation.threshold 5000 in
theorem inNumbers_ofBorn [kit : Kit] {N a E : ℕ} {c k p : ℝ} (H : _root_.Block.Refused.QuantumSecure N ⟨a, c, 1 / 2 ^ E⟩) (a1 : 1 ≤ a) (c1 : 1 ≤ c) (hE : E ≤ 131)
    (hk : 1.0175 * (1.0001 * c) ≤ k) (p0 : 0 ≤ p) (hp : p ≤ ((a : ℝ) - 1) / a * (1 - 1 / 4096)) : Refused.InNumbers N k p E :=
  fun Q C 𝒜 q d h M hN z u => by
  have s := (sizes z).2
  obtain ⟨h1, hr, -, ha, z⟩ := z
  obtain ⟨t, f⟩ := H Q C 𝒜 4096 q d h M ⟨hN, ha⟩ ⟨h1, by norm_num, by norm_num, u, by omega⟩
  have e0 : 0 ≤ added Q q d h M := add_nonneg (by simp only [gains, Gains.quantum]; positivity) (by unfold Caps.checks; positivity)
  have one : Refused.forgery Q C 𝒜.shadow ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
  have f0 : 0 ≤ MoulinTracked.Signer.toForgery Q.signer (circuit Q C 𝒜 h M).shadow := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have s0 : 0 ≤ searched q d h M := sq_nonneg _
  have s1 : searched q d h M + 1 / 2 ^ 4000 ≤ 1 / 2 ^ 227 := (add_le_add s le_rfl).trans (by norm_num)
  have last {Y : ℝ} (l : MoulinTracked.Signer.toForgery Q.signer (circuit Q C 𝒜 h M).shadow ≤ Y) := sub_le_iff_le_add.1
    (MoulinTracked.Signer.bound_figure (w := Refused.forgery Q C 𝒜.shadow - added Q q d h M) (Z := Y + 1 / 2 ^ 227) hr a1 c1 hE hk p0 hp (by linarith)
      (add_nonneg (add_nonneg f0 s0) (by positivity)) (by rw [add_assoc]; exact add_le_add l s1) (sub_le_iff_le_add.2 f))
  exact ⟨last le_rfl, sub_le_iff_le_add.1 (MoulinTracked.Signer.bound_figure (w := Refused.forgery Q C 𝒜.shadow - added Q q d h M) hr a1 c1 hE hk p0 hp
    (by linarith) (MoulinTracked.Signer.positive _ _) le_rfl (sub_le_iff_le_add.2 t)),
    fun pre S N L l l' => last (MoulinTracked.Signer.Main.to_stock _ _ pre S N L l l')⟩
theorem figure_ofBorn (h : _root_.Block.Refused.QuantumLines) : Refused.Figure :=
  ⟨⟨@inNumbers_ofBorn lines18 _ _ _ _ _ _ h.1.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    @inNumbers_ofBorn lines18 _ _ _ _ _ _ h.1.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    @inNumbers_ofBorn wide18 _ _ _ _ _ _ h.2.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    @inNumbers_ofBorn wide18 _ _ _ _ _ _ h.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
theorem classical_ofBorn [Kit] {N : ℕ} {l : Loss} (H : Block.Refused.Secure N l) (x : 1 ≤ l.a) (y : 0 ≤ l.c) (z : 0 ≤ l.e) : Refused.ClassicalAtStock N l :=
  fun Q C A α n M pre S probes L r w a b => (H Q C A α n M r.1 r.2 w).2.trans (add_le_add (MoulinTracked.Signer.bound_mono x y z _ w.2.1
    (add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (by unfold hashed; positivity))
    (add_le_add (MoulinTracked.Signer.Main.to_stock _ _ pre S probes L a b) le_rfl)) le_rfl)
theorem classicalLinesBorn (a : Block.LinesBorn) (b : WideLinesBorn) : Refused.ClassicalLines :=
  ⟨⟨@classical_ofBorn lines18 _ _ a.1 (by norm_num) (by norm_num) (by norm_num), @classical_ofBorn lines18 _ _ a.2 (by norm_num) (by norm_num) (by norm_num)⟩,
    @classical_ofBorn wide18 _ _ b.1 (by norm_num) (by norm_num) (by norm_num), @classical_ofBorn wide18 _ _ b.2 (by norm_num) (by norm_num) (by norm_num)⟩
end Block.Quantum
end

section
namespace Block
theorem onlineBorn : OnlineBorn := online_ofBorn toCore_holdsBorn Core.simulated
theorem composesBorn : ComposesBorn := composes_ofBorn onlineBorn counted
theorem secureBorn : LinesBorn := lines_ofBorn composesBorn
theorem secure_wideBorn : WideLinesBorn := wideLines_ofBorn composesBorn wide_signer
theorem in_numbersBorn : Refused.Figure := figure_ofBorn secureBorn secure_wideBorn
end Block
end

section
namespace Block.Quantum.Main
theorem composesBorn : ComposesBorn := composes_ofBorn onlineBorn
theorem secureBorn : _root_.Block.Refused.QuantumLines := (Quantum.lines_ofBorn composesBorn wide_signer).1
theorem at_stockBorn : Refused.LinesAtStock := (Quantum.lines_ofBorn composesBorn wide_signer).2
theorem in_numbersBorn : Refused.Figure := Quantum.figure_ofBorn secureBorn
theorem classical_at_stockBorn : Refused.ClassicalLines := Quantum.classicalLinesBorn Block.secureBorn secure_wideBorn
end Block.Quantum.Main
end

section
namespace Block.Many.Main
theorem secure_manyBorn : Refused.ManyLines := manyLinesBorn secureBorn secure_wideBorn
theorem in_numbersBorn : Refused.ManyFigure := manyFigureBorn Block.in_numbersBorn
theorem playedBorn : Quantum.Refused.ManyPlayed := Quantum.manyPlayedBorn
theorem quantum_secureBorn : Quantum.Refused.ManyLines := Quantum.manyLinesBorn Quantum.Main.secureBorn Quantum.Main.at_stockBorn
end Block.Many.Main
end

section
namespace Block.Tossed
open Common Common.Threshold Moulin MoulinUnaided.EngineWire
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit)
def IdealBorn : Prop := ∀ [Kit] Q C A q n M, Plays Q C A q n M → let m := capped (tossed Q C) Q
  wins (Tosses.host false) (.init _) (aside Oracle.law (m.game C (m.bearing.unanswered 4) A)) ≤
    (Env.random Oracle.law).law ((model Q).game C ((model Q).bearing.unanswered 4) (toTrusted Q C A)) True
end Block.Tossed
end

section
namespace Block.Tossed
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit)
open MoulinUnaided.EngineWire
set_option linter.unusedSectionVars false
open MoulinUnaided (Agree)
variable [kit : Kit]
variable {Q : Caps} {C : Finset ℕ}
variable {w : Log (tossed Q C)} {σ : Sim C} {c : Config (scheme Q)} {T : Tab Oracle.Answer}
variable (H : Holds w σ c)
include H
theorem endsBorn (f : Forgery τ) :
    mean (lawWith (both C) ((capped (tossed Q C) Q).bearing.unanswered 4 f (conf w σ c)) (T, σ.z)) (fun r => ind r.1) ≤
      mean (lawWith ro ((model Q).bearing.unanswered 4 f c) T) fun r => ind r.1 := by
  simp only [Model.unanswered, Model.forged, Model.valid, mean_lawWith_seq, mean_lawWith_pure]
  rw [lift_law, mean_map, mean_lawWith_seq]
  refine mean_mono _ fun _ _ => mean_mono _ fun r _ => ind_mono fun h => ?_
  exact ⟨⟨h.1.1, H.log.protects ⟨rfl, rfl⟩ h.1.2⟩, H.log.new ⟨rfl, rfl⟩ h.2⟩
end Block.Tossed
end

section
namespace Block.Tossed
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit)
open MoulinUnaided.EngineWire
set_option linter.unusedSectionVars false
open MoulinUnaided (Agree)
variable [kit : Kit]
variable {Q : Caps} {C : Finset ℕ}
variable {w : Log (tossed Q C)} {σ : Sim C} {c : Config (scheme Q)} {T : Tab Oracle.Answer}
variable (H : Holds w σ c)
include H
omit H
omit kit in
theorem idealBorn : IdealBorn := fun Q C A q n M plays => by
  intro m
  let σ₀ : Sim C := ⟨fun _ _ => .idle, (⟨fun _ => none, 0, fun _ _ => none⟩, []), .init _⟩
  let c₀ (s : Pair) : Config (scheme Q) := ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩
  let w₀ : Log (tossed Q C) := ⟨(), C.toList.map .corrupt⟩
  let inp (i : ℕ) : Option Machine := if i ∈ C then some .init else none
  let p := A ((), fun i => (inp i).map (·, fun _ => .idle))
  have H (s) : Holds w₀ σ₀ (c₀ s) := by
    refine ⟨⟨rfl, rfl, ?_, ?_, ?_⟩, ?_, ?_, ⟨fun _ _ h => absurd rfl h, fun _ _ _ _ => rfl, nofun, nofun, nofun, le_rfl, nofun, nofun⟩⟩
    · funext i; simp [Log.Corrupt, w₀, c₀]
    · funext i n t; simp [Log.Started, w₀, c₀]
    · funext i n t; simp [Log.Noted, w₀, c₀]
    · funext i; simp [Log.Corrupt, c₀]
    · simp [attempts, Log.Started, c₀]
  have eL : m.game C (m.bearing.unanswered 4) A = sample Stock.key >>= fun s => p.serve m.answer (conf w₀ σ₀ (c₀ s)) >>= fun r => m.bearing.unanswered 4 r.1 r.2 :=
    game_eq m C _ A _ () (fun _ => (.init, fun _ => .idle)) (fun s => (conf w₀ σ₀ (c₀ s)).shared) rfl _
      fun i => by by_cases h : i ∈ C <;> simp [inp, h]
  have eR : (model Q).game C ((model Q).bearing.unanswered 4) (toTrusted Q C A) = sample Stock.key >>= fun s =>
      (Prod.fst <$> p.serve (simulate Q C) σ₀).serve (model Q).answer (c₀ s) >>= fun r => (model Q).bearing.unanswered 4 r.1 r.2 :=
    game_eq (model Q) C _ _ _ () (fun _ => .init) (fun s => (c₀ s).shared) rfl inp fun i => by by_cases h : i ∈ C <;> simp [inp, h]
  rw [MoulinUnaided.EngineWire.wins, ← mean_ind_true, mean_map, aside, mean_lawWith_map, mean_lawWith_serve, under_keeps, eL, Env.law_true, eR]
  refine le_trans ?_ (mean_pure (fun _ => none : Tab Oracle.Answer) _).ge
  change _ ≤ mean (lawWith ro _ fun _ => none) fun r => ind r.1
  simp only [mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_serve, mean_lawWith_map]
  refine mean_mono _ fun s _ => ?_
  have run := Coupled.run (h := left Q C) (h' := right Q C) (Inv := fun k a b => k = 0 ∧ Rel a b) (κ := 1) (δ := 0) le_rfl
    (c := fun x => (barred x).toNat)
    (fun x a b k le ⟨e, w, ea, H⟩ => by
      subst e ea
      have hx : barred x = false := Bool.toNat_eq_zero.1 (Nat.le_zero.1 le)
      exact (moves H x hx).mono (fun _ _ r => ⟨r.1, Nat.zero_sub _, r.2⟩) (one_pow _).ge zero_le)
    (Prog.Spent.of_calls (plays _).2.2.2) (s := (conf w₀ σ₀ (c₀ s), fun _ => none, .init _)) (t := (σ₀, c₀ s, fun _ => none)) (p := p)
    ⟨rfl, w₀, rfl, H s⟩
  refine (run _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans (by rw [one_pow, one_mul, mul_zero, add_zero])
  rintro ⟨f, a⟩ ⟨f', b⟩ ⟨e, k, -, w, ea, H⟩
  dsimp only at e ea H
  subst e ea
  exact endsBorn H f
end Block.Tossed
end

section
namespace Block.Tossed
open Common Common.Threshold Moulin Classical MoulinUnaided.EngineWire
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit)
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
variable [kit : Kit] {Q : Caps} {C : Finset ℕ} {α : Type}
variable {o : Tosses.Call (plan C) → Bool}
theorem calls_gameBorn {b : ℕ} (hb : ∀ y, (∀ x, y ≠ .G x) → (o y).toNat ≤ b) (M : Model (tossed Q C)) {c : Move (tossed Q C) → Bool}
    (ho : ∀ z, (marks o z).toNat ≤ (c (.oracle z)).toNat) (hm : ∀ x, x.isOracle = false → b ≤ (c x).toNat)
    {A : Adversary (tossed Q C) (Forgery τ)} {m : ℕ} (hA : ∀ w, (A w).Calls c m) :
    (aside Oracle.law (M.game C (M.bearing.unanswered 4) A)).Calls o m := by
  refine calls_aside (Prog.Calls.bind_le (a := 0 + 1 * m) (b := 0) (Prog.Calls.bind (calls_lift _ 0).map fun _ =>
    Prog.Calls.serve (fun x g => calls_answer hb M x g (fun z e => ?_) fun e => ?_) (hA _) _) (fun _ => ?_) (by omega))
  · rw [e, one_mul]; exact ho z
  · rw [one_mul]; exact hm x e
  · exact Prog.Calls.bind (b := 0) (Prog.Calls.bind (b := 0) (calls_lift _ 0) fun _ => trivial) fun _ => trivial
end Block.Tossed
end

section
namespace Block.Tossed
open Common Common.Threshold Moulin Classical MoulinUnaided.EngineWire
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit)
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
variable [kit : Kit] {Q : Caps} {C : Finset ℕ} {α : Type}
variable {o : Tosses.Call (plan C) → Bool}
variable {A : Adversary (tossed Q C) (Forgery τ)} {q n M : ℕ}
theorem Plays.hashesBorn (h : Plays Q C A q n M) (m : Model (tossed Q C)) :
    (aside Oracle.law (m.game C (m.bearing.unanswered 4) A)).Calls (· matches .G _) q :=
  calls_gameBorn (b := 0) (fun y hy => by cases y <;> first | exact absurd rfl (hy _) | exact le_rfl) m
    (fun z => by rcases z with z | z; exacts [by cases z <;> exact le_rfl, Nat.zero_le _]) (fun _ _ => Nat.zero_le _) fun w => (h w).1
theorem Plays.stepsBorn (h : Plays Q C A q n M) (m : Model (tossed Q C)) :
    (aside Oracle.law (m.game C (m.bearing.unanswered 4) A)).Calls (fun x => !(x matches .G _)) M :=
  calls_gameBorn (b := 1) (fun _ _ => Bool.toNat_le _) m
    (fun z => by rcases z with z | z; exacts [by cases z <;> exact le_rfl, Nat.zero_le _]) (fun x e => by simp only [e]; exact le_rfl)
    fun w => (h w).2.2.1.or (h w).2.2.2
end Block.Tossed
end

section
namespace Block.Tossed
open Common Common.Threshold Moulin MoulinUnaided.EngineWire
open MoulinTracked.Signer (Kit Loss lines18)
open scoped ENNReal
set_option exponentiation.threshold 600
theorem toTrusted_ofBorn (ideal : IdealBorn) : Refused.ToTrusted := fun Q C A q n M h => by
  refine ⟨?_, h.reduction⟩
  have a := (Tosses.claim (plan C) _ q M (.of_le (fun x => by cases x <;> exact id) (h.hashesBorn (capped _ Q)))
    (.of_le (fun x => by cases x <;> exact id) (h.stepsBorn (capped _ Q)))).trans (add_le_add (ideal Q C A q n M h) le_rfl)
  rw [guesses_eq] at a
  exact (toReal_le_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top a).trans_eq
    (congrArg _ (ENNReal.toReal_ofReal (guesses_nonneg q M)))
theorem secure_ofBorn (t : Refused.ToTrusted) [Kit] {N : ℕ} {l : Loss} (h : Block.Refused.Secure N l) : Refused.Secure N l :=
  fun Q C A α q n M hb ha h1 a1 a2 p cap => by
  obtain ⟨e, c, s⟩ := t Q C A q n M p
  obtain ⟨x, y⟩ := h Q C _ α n M hb ha ⟨h1, a1, a2, c, s, cap⟩
  exact ⟨e.trans (add_le_add x le_rfl), e.trans (add_le_add y le_rfl)⟩
theorem lines_ofBorn (t : Refused.ToTrusted) (h : Block.LinesBorn) (w : WideLinesBorn) : Refused.Lines :=
  ⟨⟨@secure_ofBorn t lines18 _ _ h.1, @secure_ofBorn t lines18 _ _ h.2⟩, @secure_ofBorn t wide18 _ _ w.1, @secure_ofBorn t wide18 _ _ w.2⟩
theorem inNumbers_ofBorn (t : Refused.ToTrusted) [Kit] {N E : ℕ} {k p : ℝ} (h : Block.Refused.InNumbers N k p E) : Refused.InNumbers N k p E :=
  fun Q C A q n M hr hb ha h1 pl cap => by
  obtain ⟨e, c, s⟩ := t Q C A q n M pl
  obtain ⟨x, y⟩ := h Q C _ n M hr hb ha ⟨h1, by norm_num, by norm_num, c, s, by omega⟩ cap
  exact ⟨e.trans (add_le_add x le_rfl), e.trans (add_le_add y le_rfl)⟩
theorem figure_ofBorn (t : Refused.ToTrusted) (h : Block.Refused.Figure) : Refused.Figure :=
  ⟨⟨@inNumbers_ofBorn t lines18 _ _ _ _ h.1.1, @inNumbers_ofBorn t lines18 _ _ _ _ h.1.2⟩, @inNumbers_ofBorn t wide18 _ _ _ _ h.2.1,
    @inNumbers_ofBorn t wide18 _ _ _ _ h.2.2⟩
end Block.Tossed
end

section
namespace Block.Tossed.Main
theorem to_trustedBorn : Refused.ToTrusted := toTrusted_ofBorn idealBorn
theorem secureBorn : Refused.Lines := lines_ofBorn to_trustedBorn Block.secureBorn Block.secure_wideBorn
theorem in_numbersBorn : Refused.Figure := figure_ofBorn to_trustedBorn Block.in_numbersBorn
end Block.Tossed.Main
end

section
namespace Block.Wire
open Classical Common Common.Threshold Common.Channels Moulin
open MoulinUnaided (Auth Octets)
open MoulinTracked.Signer (Kit Slot Loss lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit]
omit kit in
theorem onWire_ofBorn (h : ForgeriesBorn) : Refused.OnWire := fun f Q C A hA => by
  have := ((h τ _ _ rounds (protocol Q) (suite f) (model Q) (.random IdealSigner.Oracle.law) C 4 _ _ _
    ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []) (fun _ => .init, (.empty, 0), .init _)).1 A (budget hA)).2.1
  have r := running _ _ _ _ _ _ (.random IdealSigner.Oracle.law) f.hash readView
    (toCollision (τ := τ) (Γ := suite f) (Refused.leftOpen f Q C A) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])) readView_injective
  unfold Refused.wireForgery Refused.forgery Refused.wireCost Refused.toHash
  unfold Refused.leftOpen at r ⊢
  unfold price at this
  refine this.trans (add_le_add (by convert le_rfl) (add_le_add (add_le_add (by convert le_rfl) (by convert r)) (small_guesses f)))
theorem bounded_ofBorn (h : Refused.OnWire) {f Q C A} {l : Loss} {α n M} (w : Within f Q A α n M)
    (s : Block.Within Q (simulator 2 A) α n (5 * M) → Block.Refused.Bounded Q C (simulator 2 A) l α n (5 * M)) : Refused.Bounded f Q C A l α n M := by
  obtain ⟨hQ, a1, a2, hA, hn, hM, le⟩ := w
  have calls := sameCalls τ _ _ _ rounds (protocol Q) (suite f) A 2
  have := s ⟨hQ, a1, a2, fun w => (((calls n).1 _ _ _ hn w).of_le fun x => by
    rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> exact id).law, fun w => ((calls M).2 hM w).law, by omega⟩
  have k := h f Q C A hA
  exact ⟨by linarith [this.1], by linarith [this.2]⟩
theorem secure_ofBorn (h : Refused.OnWire) {N : ℕ} {l : Loss} (s : Block.Refused.Secure N l) : Refused.Secure N l := fun _ Q C _ α n _ hb ha w =>
  bounded_ofBorn h w (s Q C _ α n _ hb ha)
omit kit in
theorem lines_ofBorn (h : Refused.OnWire) (s : Block.LinesBorn) (s' : WideLinesBorn) : Refused.Lines :=
  ⟨⟨@secure_ofBorn lines18 h _ _ s.1, @secure_ofBorn lines18 h _ _ s.2⟩, @secure_ofBorn wide18 h _ _ s'.1, @secure_ofBorn wide18 h _ _ s'.2⟩
end Block.Wire
end

section
namespace Block.Wire.Main
theorem on_wireBorn : Refused.OnWire := onWire_ofBorn Common.Channels.forgeriesBorn
theorem secure_on_wireBorn : Wire.Refused.Lines := Wire.lines_ofBorn on_wireBorn Block.secureBorn Block.secure_wideBorn
end Block.Wire.Main
end

namespace Block
open Common.Threshold.Refused.Proof (game_judge aside_map pr_mono judge_le)
theorem formsLarger : Refused.FormsLarger := by
  refine ⟨fun G Q C A => ?_, fun f Q C A => ?_, fun Q C A => ?_⟩
  · unfold forgeryMany Refused.forgeryMany; exact (((bearingPlain _ _ _ _ (capped (many G Q) Q)).2.2.2 _ C 4).1 A).2.1
  · unfold Wire.wireForgery Wire.Refused.wireForgery; exact (((bearingPlain _ _ _ _ (Common.Channels.wired (model Q))).2.2.2 _ C 4).1 A).2.1
  · have e {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (s : σ) (p : Common.Prog Q R Prop) :
        (MoulinUnaided.EngineWire.wins h s p).toReal = (⟨σ, .pure s, h⟩ : Common.Env Q R).Pr p := by
      simp [MoulinUnaided.EngineWire.wins, Common.Env.Pr, Common.Env.law]
    unfold Tossed.tossedForgery Tossed.Refused.tossedForgery
    simp only [game_judge, aside_map, e]
    exact pr_mono _ _ _ _ (judge_le _)
end Block

