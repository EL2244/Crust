import MoulinUnaided.Refused.Late.Statement
import MoulinUnaided.Proof.Released.ToCore
import MoulinUnaided.Proof.Released.Composed
import MoulinUnaided.Proof.Released.Quantum
import MoulinUnaided.Released.Main
import MoulinUnaided.Proof.Strong.ToCore
import MoulinUnaided.Proof.Strong.Quantum
import MoulinUnaided.Strong.Main
import MoulinUnaided.Proof.Lists.Top
import MoulinUnaided.Proof.Lists.Quantum
import MoulinUnaided.Lists.Main
import Common.Threshold.Refused.Proof.Bearing
/-! # The last steps read only that the key was born -/
noncomputable section
open Common.Threshold.Refused.Proof (new_bearing protects_bearing bearingPlain)
section
namespace MoulinUnaided.Released
open Common Common.Threshold Moulin Classical Function
open IdealSigner (Oracle)
variable (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ))
def ComposesBorn : Prop := IdealSigner.Released.Classical → Refused.Secure
end MoulinUnaided.Released
end

section
namespace MoulinUnaided.Released.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
open IdealSigner (Oracle)
open IdealSigner.Released (late toLattices toForgery toStock)
open MoulinUnaided.Quantum (Start calls carry searched added Sized)
variable (Q : Caps) (C : Finset ℕ) (𝒜 : Forger Q)
def ComposesBorn : Prop := IdealSigner.Released.Quantum → Refused.Secure ∧ (IdealSigner.Released.AtStock → Refused.AtStock) ∧
  (IdealSigner.Released.Figure → Refused.Figure)
end MoulinUnaided.Released.Quantum
end

section
namespace MoulinUnaided.Released
open Common Common.Threshold Common.Channels Moulin Classical Function Middle Middle.OnCore Finset
open IdealSigner (Oracle)
open _root_.MoulinUnaided.Core (Secrets Public)
open scoped ENNReal
variable {g : Table} {Q : Caps} {bad : ℕ → Prop} {K : Book} {w : Log (scheme Q)}
theorem last_leBorn (f : Forgery τ) (c t) (rel : Rel g bad c t) : fixed g ((fun b : Prop => decide b) <$> (model Q).bearing.unreleased 4 f c) true ≤
    fixed g (Core.wins (f.msg, f.sig) { t.2.1.1 with signed := t.2.2.answered }) true := by
  obtain ⟨z, v, -, -, -, e, -, fine, -, late, beside⟩ := rel
  by_cases ok : c.log.Born f.origin ∧ ∀ y, (model Q).New c.log (c.log.Released y) true 4 f
  · obtain ⟨key, new⟩ := fresh_late fine late beside ok.1 ok.2
    simp only [Model.unreleased, Model.forged, Model.valid, Core.wins, e, key, Option.elim, fix_bind, fix_pure, fix_map, PMF.bind_bind,
      PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    refine ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _) _
    simp only [PMF.pure_apply]
    split_ifs with x y
    · rfl
    · exact absurd (decide_eq_true ⟨(@of_decide_eq_true _ (_) x.symm).1.1, new⟩).symm y
    all_goals exact zero_le
  · simp only [Model.unreleased, Model.forged, Model.valid, fix_bind, fix_pure, fix_map, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
      PMF.pure_map]
    refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun v => mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun u =>
      mul_eq_zero_of_right _ ?_)) zero_le
    exact (PMF.pure_apply ..).trans (if_neg fun x => ok ⟨(@of_decide_eq_true _ (_) x.symm).1.2.1, fun y => new_bearing.1 ((@of_decide_eq_true _ (_) x.symm).2 y)⟩)
theorem toCore_holdsBorn : Refused.ToCore := fun Q C A hQ => by
  let p := (model Q).game C ((model Q).bearing.unreleased 4) A
  have flip {P : PMF Prop} : (P.map fun x => decide x) true = P True := by
    rw [PMF.map_apply]
    exact (tsum_eq_single True fun x n => if_neg fun (e : true = decide x) => n (eq_true (of_decide_eq_true e.symm))).trans (by simp)
  have h := Hop.lazy_le Oracle.law ((fun x => decide x) <$> p) ((core Q).play (toCore Q C A)) (pure false) 1 0 fun g => by
    rw [one_mul, add_zero]
    refine le_trans ?_ le_self_add
    unfold core
    rw [Hop.play_on]
    refine ENNReal.tsum_le_tsum fun s => mul_le_mul_right ?_ _
    suffices ∀ q : Prog (Move (scheme Q)) Move.Reply (Forgery τ), fixed g ((fun b : Prop => decide b) <$> (q.serve (model Q).answer
        ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩ >>= fun r => (model Q).bearing.unreleased 4 r.1 r.2)) true ≤
      fixed g (((fun r : Forgery τ × _ => (r.1.msg, r.1.sig)) <$> (q.via (toShadow Q)).serve (capped (shadow Q) Q).answer
        ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, ⟨0, 0, fun _ => none, fun _ => none⟩), .init _⟩).serve (answer Q)
        ((.init, ⟨s, default, default, 0⟩), ⟨fun _ => none, []⟩) >>= fun r => Core.wins r.1 { r.2.1.1 with signed := r.2.2.answered }) true
      from this _
    intro q
    rw [_root_.map_bind, serve_via, serve_map, serve_serve_pair, Functor.map_map, bind_map_left]
    exact (Hop.fixed_run g _ (fun f c => (fun b : Prop => decide b) <$> (model Q).bearing.unreleased 4 f c) q _).trans_le
      ((Hop.val_le_rel (Rel g _) last_leBorn (step_le hQ) q _ _ (rel_start C s)).trans_eq (Hop.fixed_run g _
        (fun (f : Forgery τ) (t : Config (shadow Q) × (Public × Secrets) × Book) => Core.wins (f.msg, f.sig) { t.2.1.1 with signed := t.2.2.answered }) q _).symm)
  have m : lazy Oracle.law ((fun x => decide x) <$> p) (fun _ => none) =
      (lazy Oracle.law p fun _ => none).map fun x => decide x := by rw [← Env.law_random, ← Env.law_random, Env.law_map]
  have z : lazy Oracle.law (pure false : Prog _ _ Bool) (fun _ => none) true = 0 := by
    show PMF.pure false true = 0
    simp
  rw [m, flip, z, one_mul, add_zero, add_zero] at h
  rw [Hop.chance_law _ _ rfl, Refused.forgery, Model.adv, Env.Pr, Env.law_random]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) h
end MoulinUnaided.Released
end

section
namespace MoulinUnaided.Released
open Common Common.Threshold Moulin Classical
theorem online_holdsBorn : Refused.Online := fun Q C A h => (toCore_holdsBorn Q C A h).trans (simulated Q _)
theorem composes_holdsBorn : ComposesBorn := fun ideal => by
  rintro Q C A α n M ⟨h1, range, calls, sends, cap⟩
  obtain ⟨c, s⟩ := counted Q C A n M calls sends
  obtain ⟨f, l, m⟩ := ideal Q.signer α _ _ _ range c s (by omega)
  have e : ((1 : ℕ) : ℝ) * ((n + 462 * M : ℕ) : ℝ) + ((64 * (96 * M + 2) : ℕ) : ℝ) = hashed n M := by
    unfold hashed; push_cast; ring
  simp only [Gains.counted, e, mul_one_div] at f m
  have o := online_holdsBorn Q C A h1
  unfold Caps.extra
  simp only [Caps.signer] at f l m o ⊢
  exact ⟨by linarith, by linarith⟩
end MoulinUnaided.Released
end

section
namespace MoulinUnaided.Released.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum _root_.Quantum.Lifting
open IdealSigner (Oracle Instance Output State Table)
open MoulinUnaided.Quantum (calls carry searched added gains Sized inside_alike chance_alike carry_pointwise carry_run calls_up live_passed added_le)
theorem game_runBorn (Q C A) : (Refused.game Q C).run A () = (model Q).game C ((model Q).bearing.unreleased 4) A := by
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
theorem to_muBorn {Q : Caps} (C : Finset ℕ) {𝒜 : Forger Q} {q d h M : ℕ} (ideal : IdealSigner.Released.Quantum) {α} (u : Inside Q 𝒜 α q d h M) :
    Refused.forgery Q C 𝒜.shadow ≤ (IdealSigner.Released.game Q.signer .mu).chance (circuit Q C 𝒜 h M).shadow + added Q q d h M := by
  obtain ⟨h1, range, counts, cap⟩ := u
  have m := (ideal Q.signer α _ _ _ _ _ range (circuit_caps C counts) (circuit_sends C counts) (by omega)).2.2
  have o := online_holdsBorn Q C 𝒜.shadow h1
  rw [chance_alike _ (circuit_alike C counts)] at o
  unfold added gains
  linarith
theorem composesBorn : ComposesBorn := fun ideal => by
  refine ⟨fun Q C 𝒜 α q d h M u => ?_, fun stock Q C 𝒜 α q d h M pre S N L u l l' => ?_, fun figure Q C 𝒜 q d h M z u => ?_⟩
  · have m := to_muBorn C ideal u
    obtain ⟨-, range, counts, cap⟩ := u
    obtain ⟨f, l, -⟩ := ideal Q.signer α _ _ _ _ _ range (circuit_caps C counts) (circuit_sends C counts) (by omega)
    exact ⟨m.trans (add_le_add l le_rfl), m.trans (add_le_add f le_rfl)⟩
  · have m := to_muBorn C ideal u
    obtain ⟨-, range, counts, cap⟩ := u
    exact m.trans (add_le_add (stock Q.signer α _ _ _ _ _ pre S N L range (circuit_caps C counts) (circuit_sends C counts)
      (by omega) l l') le_rfl)
  · have a := added_le z
    obtain ⟨h1, hr, hb, ha, hd, hq, hM⟩ := z
    have range : IdealSigner.Range Q.signer 4096 := ⟨ha, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩
    have m := to_muBorn C ideal ⟨h1, range, u, by omega⟩
    obtain ⟨f, l⟩ := figure Q.signer _ _ _ _ _ range hr (circuit_caps C u) (circuit_sends C u) hd (by omega)
    exact ⟨by linarith, by linarith⟩
end MoulinUnaided.Released.Quantum
end

section
namespace MoulinUnaided.Released.Main
theorem onlineBorn : Refused.Online := online_holdsBorn
theorem composesBorn : ComposesBorn := composes_holdsBorn
theorem playedBorn : Quantum.Refused.Played := Quantum.playedBorn
theorem quantum_composesBorn : Quantum.ComposesBorn := Quantum.composesBorn
theorem secureBorn : Refused.Secure := composesBorn Moulin.IdealSigner.Released.secure_classical
theorem secure_quantumBorn : Quantum.Refused.Secure := (quantum_composesBorn Moulin.IdealSigner.Released.secure_quantum).1
theorem secure_quantum_stockBorn : Quantum.Refused.AtStock :=
  (quantum_composesBorn Moulin.IdealSigner.Released.secure_quantum).2.1 Moulin.IdealSigner.Released.at_stock
theorem secure_quantum_figureBorn : Quantum.Refused.Figure :=
  (quantum_composesBorn Moulin.IdealSigner.Released.secure_quantum).2.2 Moulin.IdealSigner.Released.in_numbers
end MoulinUnaided.Released.Main
end

section
namespace MoulinUnaided.Strong
open Common Common.Threshold Moulin Classical Function
open IdealSigner (Oracle)
variable (Q : Caps) (C : Finset ℕ) (A : Adversary (Released.scheme Q) (Forgery τ × Sig))
def ComposesBorn : Prop := IdealSigner.Strong.Classical → Refused.Secure
end MoulinUnaided.Strong
end

section
namespace MoulinUnaided.Strong.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
open IdealSigner (Oracle)
open IdealSigner.Released (late lastUnwritten)
open IdealSigner.Strong (toLattices toForgery selected lastPair)
open MoulinUnaided.Quantum (Start calls searched added Sized)
variable (Q : Caps) (C : Finset ℕ) (𝒜 : Forger Q)
def ComposesBorn : Prop := IdealSigner.Strong.Quantum → Refused.Secure ∧ (IdealSigner.Strong.Figure → Refused.Figure)
end MoulinUnaided.Strong.Quantum
end

section
namespace MoulinUnaided.Strong
open Common Common.Threshold Common.Channels Moulin Classical Function Middle Middle.OnCore Finset
open IdealSigner (Oracle)
open _root_.MoulinUnaided.Core (Secrets Public)
open Released (Late Beside Twin un grow lateHost lateHost_eq honest_late line_late down_noted answer_renote notes_up late_move)
open scoped ENNReal
variable {g : Table} {Q : Caps} {bad : ℕ → Prop} {K : Released.Book} {B : Book} {w : Log (Released.scheme Q)}
theorem last_leBorn (f : Forgery τ × Sig) (c t) (rel : Rel g bad c t) :
    fixed g ((fun b : Prop => decide b) <$> (Released.model Q).bearing.strong (marking _) 4 f c) true ≤
      fixed g (wins ((f.1.msg, f.1.sig), f.2) t.2.1.1.1.key t.2.2.answered) true := by
  obtain ⟨z, v, -, -, -, e, -, fine, -, late, beside, marks⟩ := rel
  obtain ⟨f, s⟩ := f
  by_cases ok : c.log.Born f.origin
  · obtain ⟨key, new⟩ := fresh_mark fine late marks beside ok
    simp only [Model.strong, Model.valid, marking, wins, e, key, Option.elim, fix_bind, fix_pure, fix_map, PMF.bind_bind,
      PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    rw [show fixed g (call (Oracle.expandA f.origin.key.1) : Prog Oracle Oracle.Answer _) = PMF.pure (g (.expandA f.origin.key.1)) from rfl]
    simp only [PMF.pure_bind]
    refine ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _) _
    simp only [PMF.pure_apply]
    split_ifs with x y
    · rfl
    · have := @of_decide_eq_true _ (_) x.symm
      exact absurd (decide_eq_true ⟨this.1.1, this.2.imp (fun n => new _ (new_bearing.1 n)) fun u => ⟨u.1, u.2.1.symm, fun q => u.2.2 q.symm⟩⟩).symm y
    all_goals exact zero_le
  · simp only [Model.strong, Model.valid, marking, fix_bind, fix_pure, fix_map, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
      PMF.pure_map]
    refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun v => mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun u =>
      mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun _ => mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun _ =>
      mul_eq_zero_of_right _ ?_)))) zero_le
    exact (PMF.pure_apply ..).trans (if_neg fun x => ok (@of_decide_eq_true _ (_) x.symm).1.2.1)
theorem toCore_holdsBorn : Refused.ToCore := fun Q C A hQ => by
  let p := (Released.model Q).game C ((Released.model Q).bearing.strong (marking _) 4) A
  have flip {P : PMF Prop} : (P.map fun x => decide x) true = P True := by
    rw [PMF.map_apply]
    exact (tsum_eq_single True fun x n => if_neg fun (e : true = decide x) => n (eq_true (of_decide_eq_true e.symm))).trans (by simp)
  have h := Hop.lazy_le Oracle.law ((fun x => decide x) <$> p) ((core Q).play (toCore Q C A)) (pure false) 1 0 fun g => by
    rw [one_mul, add_zero]
    refine le_trans ?_ le_self_add
    unfold core
    rw [Hop.play_on]
    refine ENNReal.tsum_le_tsum fun s => mul_le_mul_right ?_ _
    suffices ∀ q : Prog (Move (Released.scheme Q)) Move.Reply (Forgery τ × Sig), fixed g ((fun b : Prop => decide b) <$>
        (q.serve (Released.model Q).answer ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩ >>= fun r =>
          (Released.model Q).bearing.strong (marking _) 4 r.1 r.2)) true ≤
      fixed g (((fun r : (Forgery τ × Sig) × _ => ((r.1.1.msg, r.1.1.sig), r.1.2)) <$> (q.via (Released.toShadow Q)).serve
        (capped (Released.shadow Q) Q).answer
        ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, ⟨0, 0, fun _ => none, fun _ => none⟩), .init _⟩).serve (answer Q)
        ((.init, ⟨s, default, default, 0⟩), ⟨fun _ => none, []⟩) >>= fun r => wins r.1 r.2.1.1.key r.2.2.answered) true
      from this _
    intro q
    erw [← serve_snd _ (((.init, ⟨s, default, default, 0⟩), ⟨fun _ => none, []⟩), ⟨fun _ => none, []⟩)]
    rw [bind_map_left, _root_.map_bind, serve_via, serve_map, serve_serve_pair, Functor.map_map, bind_map_left]
    obtain ⟨z, v, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩ := Released.rel_start (g := g) (Q := Q) C s
    exact (Hop.fixed_run g _ (fun f c => (fun b : Prop => decide b) <$> (Released.model Q).bearing.strong (marking _) 4 f c) q _).trans_le
      ((Hop.val_le_rel (Rel g _) last_leBorn (step_le hQ) q _ (_, ((_, _), ⟨fun _ => none, []⟩))
        ⟨z, v, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, nofun, nofun⟩).trans_eq (Hop.fixed_run g _
        (fun (f : Forgery τ × Sig) (t : Config (Released.shadow Q) × Books) => wins ((f.1.msg, f.1.sig), f.2) t.2.1.1.1.key t.2.2.answered) q _).symm)
  have m : lazy Oracle.law ((fun x => decide x) <$> p) (fun _ => none) =
      (lazy Oracle.law p fun _ => none).map fun x => decide x := by rw [← Env.law_random, ← Env.law_random, Env.law_map]
  have z : lazy Oracle.law (pure false : Prog _ _ Bool) (fun _ => none) true = 0 := by
    show PMF.pure false true = 0
    simp
  rw [m, flip, z, one_mul, add_zero, add_zero] at h
  rw [Hop.chance_law _ _ rfl, Refused.forgery, Model.adv, Env.Pr, Env.law_random]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) h
theorem online_holdsBorn : Refused.Online := fun Q C A h => (toCore_holdsBorn Q C A h).trans (simulated Q _)
theorem composes_holdsBorn : ComposesBorn := fun ideal => by
  rintro Q C A α n M ⟨h1, range, calls, sends, cap⟩
  obtain ⟨c, s⟩ := counted Q C A n M calls sends
  obtain ⟨f, l, m⟩ := ideal Q.signer α _ _ _ range c s (by omega)
  have e : ((1 : ℕ) : ℝ) * ((n + 462 * M : ℕ) : ℝ) + ((64 * (96 * M + 2) : ℕ) : ℝ) = hashed n M := by
    unfold hashed; push_cast; ring
  simp only [Gains.counted, e, mul_one_div] at f m
  have o := online_holdsBorn Q C A h1
  unfold Caps.extra
  simp only [Caps.signer] at f l m o ⊢
  exact ⟨by linarith, by linarith⟩
end MoulinUnaided.Strong
end

section
namespace MoulinUnaided.Strong.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum _root_.Quantum.Lifting
open IdealSigner (Oracle Instance Output State Table)
open MoulinUnaided.Quantum (calls searched added gains Sized inside_alike chance_alike added_le)
theorem game_runBorn (Q C A) : (Refused.game Q C).run A () = (Released.model Q).game C ((Released.model Q).bearing.strong (marking _) 4) A := by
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
theorem to_muBorn {Q : Caps} (C : Finset ℕ) {𝒜 : Forger Q} {q d h M : ℕ} (ideal : IdealSigner.Strong.Quantum) {α} (u : Inside Q 𝒜 α q d h M) :
    Refused.forgery Q C 𝒜.shadow ≤ (IdealSigner.Strong.game Q.signer .mu).chance (circuit Q C 𝒜 h M).shadow + added Q q d h M := by
  obtain ⟨h1, range, counts, cap⟩ := u
  have m := (ideal Q.signer α _ _ _ _ _ range (circuit_caps C counts) (circuit_sends C counts) (by omega)).2.2
  have o := online_holdsBorn Q C 𝒜.shadow h1
  rw [chance_alike _ (circuit_alike C counts)] at o
  unfold added gains
  linarith
theorem composesBorn : ComposesBorn := fun ideal => by
  refine ⟨fun Q C 𝒜 α q d h M u => ?_, fun figure Q C 𝒜 q d h M z u => ?_⟩
  · have m := to_muBorn C ideal u
    obtain ⟨-, range, counts, cap⟩ := u
    obtain ⟨f, l, -⟩ := ideal Q.signer α _ _ _ _ _ range (circuit_caps C counts) (circuit_sends C counts) (by omega)
    exact ⟨m.trans (add_le_add l le_rfl), m.trans (add_le_add f le_rfl)⟩
  · have a := added_le z
    obtain ⟨h1, hr, hb, ha, hd, hq, hM⟩ := z
    have range : IdealSigner.Range Q.signer 4096 := ⟨ha, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩
    have m := to_muBorn C ideal ⟨h1, range, u, by omega⟩
    obtain ⟨f, l⟩ := figure Q.signer _ _ _ _ _ range hr (circuit_caps C u) (circuit_sends C u) hd (by omega)
    exact ⟨by linarith, by linarith⟩
end MoulinUnaided.Strong.Quantum
end

section
namespace MoulinUnaided.Strong.Main
open Moulin
theorem onlineBorn : Refused.Online := online_holdsBorn
theorem composesBorn : ComposesBorn := composes_holdsBorn
theorem secureBorn : Refused.Secure := composesBorn IdealSigner.Strong.secure_classical
theorem playedBorn : Quantum.Refused.Played := Quantum.playedBorn
theorem quantum_composesBorn : Quantum.ComposesBorn := Quantum.composesBorn
theorem secure_quantumBorn : Quantum.Refused.Secure := (quantum_composesBorn IdealSigner.Strong.secure_quantum).1
theorem secure_quantum_figureBorn : Quantum.Refused.Figure := (quantum_composesBorn IdealSigner.Strong.secure_quantum).2 IdealSigner.Strong.in_numbers
end MoulinUnaided.Strong.Main
end

section
namespace MoulinUnaided.Lists
open Common Common.Threshold Common.Channels Moulin Classical Function Many Finset
open IdealSigner (Oracle)
variable {Q : Caps} {bad : ℕ → Prop} {w : Config (lists Q)} {u : Seen Q} {r : Config (scheme Q)} {C : Finset ℕ} {α : Type}
theorem toCore_holdsBorn : Refused.ToCore := fun Q C A hQ => by
  refine le_trans (Prog.Le.pr _ ((plays' A).1 _ _ ?_)) (unread_core C hQ (fun _ => (A (seen' C)).serve listHost (first C))
    (fun r => ⟨hold r.1.origin, r.1.msg, r.1.sig⟩) (fun r => complete r.2) fun _ => (declares_serve ..).2)
  rintro ⟨f, w⟩ ⟨⟨_, u⟩, r⟩ ⟨rfl, H⟩
  simp only [Model.unanswered, Model.forged, Model.valid, unread, Prog.bind_eq, Prog.pure_eq, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]
  exact .bind fun _ => .bind fun _ => .ret fun h => ⟨h.1.1, H.unread h.1.2.1 (new_bearing.1 h.2)⟩
set_option exponentiation.threshold 600 in
theorem secure_ofBorn (ideal : IdealSigner.Classical) : Refused.Secure := by
  intro Q C A α n M h1 range hn hM cap
  have calls (i) : Law.Calls Move.isOracle (unlist C A i) (n + M) := by
    refine law_map _ (law_mono (law_serve (k := 1) (k' := 1) (fun x s => ?_) (hn _) (hM _) _) (by omega))
    rw [ite_self]; exact (cheap Q).oracles x s
  obtain ⟨c, s⟩ := counted Q C (unlist C A) _ _ calls fun i => law_map _ ((cheap Q).sends (hM _) _)
  obtain ⟨f, l, m⟩ := ideal Q.signer α _ _ _ range c s (by omega)
  have e : ((1 : ℕ) : ℝ) * ((n + M + 462 * (64 * M) : ℕ) : ℝ) + ((64 * (96 * (64 * M) + 2) : ℕ) : ℝ) = hashed (n + M) (64 * M) := by
    unfold hashed; push_cast; ring
  simp only [Gains.counted, e, mul_one_div] at f m
  have o := (toCore_holdsBorn Q C A h1).trans (Core.simulated Q _)
  unfold Caps.extra reduction
  simp only [Caps.signer] at f l m o ⊢
  exact ⟨by linarith, by linarith⟩
end MoulinUnaided.Lists
end

section
namespace MoulinUnaided.Lists
open Classical Common Common.Threshold Moulin _root_.Quantum _root_.Quantum.Lifting MoulinUnaided.Quantum
open IdealSigner (Oracle)
theorem game_runBorn (Q C A) : (Refused.game Q C).run A () = (model' Q).game C ((model' Q).bearing.unanswered 4) A := by
  simp only [Code.run, Refused.game, Model.game, Model.play, bind_map_left]
  exact (Law.bind_assoc ..).symm
theorem playedBorn : Refused.Played := fun Q C 𝒜 q d h T u => by
  have pw : Law.Pointwise Move.isOracle (fun _ => true) 1 (Refused.game Q C).host := fun x s hx => by
    cases x <;> first | exact ⟨call _, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩ | cases hx
  have run : Refused.forgery' Q C 𝒜.shadow = (Env.random Oracle.law).Pr ((Refused.game Q C).run 𝒜.shadow ()) := by rw [game_runBorn]; rfl
  have meets : (𝒜.inside (Refused.game Q C)).Meets (fun _ => false) (Law.Plain (fun _ => true) · (1 * 1)) q d 0 :=
    ⟨u.1, fun _ => caps_after_none fun y => caps_serve _ (u.2 y.1) (fun f s v => plain_served pw v s) _⟩
  have b := born _ _ _ _ _ _ T _ _ _ _ _ _ () (fun p : Prop => if p then 1 else 0) meets
  have same : (Env.random Oracle.law).law ((Refused.game Q C).run 𝒜.shadow ()) = (Env.random Oracle.law).law ((𝒜.inside (Refused.game Q C)).shadow ()) :=
    congrArg (PMF.bind _) (funext fun s => congrArg _ ((inside_alike 𝒜 _ pw u ()).lawWith_eq _ s))
  rw [run, Env.Pr, same]
  refine congrArg ENNReal.toReal (.trans ?_ b)
  rw [tsum_eq_single True fun p hp => by rw [if_neg fun t => hp (eq_true t), mul_zero], if_pos trivial, mul_one]
theorem to_muBorn (ideal : IdealSigner.Quantum) {Q C} {𝒜 : Forger Q} (f) {α q d h M} (h1 : Q.names = 1) (range : IdealSigner.Range Q.signer α)
    (c : 𝒜.Caps Move.isOracle 1 q d h) (u : Sends Move.isOracle 𝒜.shadow M) (cap : q + h + M + 558 * (64 * M) ≤ 2 ^ 256) :
    Refused.forgery' Q C 𝒜.shadow ≤ (IdealSigner.game Q.signer .mu).chance (circuit Q C (unlisted Q C 𝒜 f h M) (h + M) (64 * M)).shadow +
      added Q q d (h + M) (64 * M) := by
  have counts := (unlisted_counts Q C 𝒜 f q d h M c u).1
  have m := (ideal Q.signer α _ _ _ _ _ range (circuit_caps C counts) (circuit_sends C counts) (by omega)).2.2
  have o := (toCore_holdsBorn Q C 𝒜.shadow h1).trans (Core.simulated Q _)
  rw [show Core.simulator Q (toCore Q C (unlist C 𝒜.shadow)) = reduction Q C (unlist C 𝒜.shadow) from rfl,
    chance_alike (B := (circuit Q C (unlisted Q C 𝒜 f h M) (h + M) (64 * M)).shadow) _ fun i => .trans (by
      rw [code_run, code_run]; exact Alike.bind_left (Alike.serve_left (like C f c u _) _ _) _) (circuit_alike C counts i)] at o
  unfold added gains; linarith
theorem quantumSecure_ofBorn (ideal : IdealSigner.Quantum) (stock : IdealSigner.AtStock) : Refused.QuantumSecure := fun Q C 𝒜 f α q d h M h1 range c u cap => by
  have counts := (unlisted_counts Q C 𝒜 f q d h M c u).1
  obtain ⟨a, b, -⟩ := ideal Q.signer α _ _ _ _ _ range (circuit_caps C counts) (circuit_sends C counts) (by omega)
  have mu := to_muBorn (C := C) ideal f h1 range c u cap
  exact ⟨mu.trans (add_le_add b le_rfl), mu.trans (add_le_add a le_rfl), fun pre S N L l l' => mu.trans (add_le_add
    (stock Q.signer α _ _ _ _ _ pre S N L range (circuit_caps C counts) (circuit_sends C counts) (by omega) l l') le_rfl)⟩
theorem figure_ofBorn (ideal : IdealSigner.Quantum) (figure : IdealSigner.Figure) : Refused.Figure := fun Q C 𝒜 f q d h M h1 hr hb ha hd hq hM c u => by
  have a := added_le (Q := Q) (q := q) (d := d) (h := h + M) (M := 64 * M) ⟨h1, hr, hb, ha, hd, by omega, by omega⟩
  have counts := (unlisted_counts Q C 𝒜 f q d h M c u).1
  have range : IdealSigner.Range Q.signer 4096 := ⟨ha, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩
  have m := to_muBorn (C := C) ideal f h1 range c u (by omega)
  obtain ⟨x, y⟩ := figure Q.signer _ _ _ _ _ range hr (circuit_caps C counts) (circuit_sends C counts) hd (by omega)
  exact ⟨by linarith, by linarith⟩
end MoulinUnaided.Lists
end

section
namespace MoulinUnaided.Lists.Main
theorem secureBorn : Refused.Secure := secure_ofBorn Moulin.IdealSigner.secure_classical
theorem playedBorn : Refused.Played := Lists.playedBorn
theorem secure_quantumBorn : Refused.QuantumSecure := quantumSecure_ofBorn Moulin.IdealSigner.secure_quantum Moulin.IdealSigner.at_stock
theorem figureBorn : Refused.Figure := figure_ofBorn Moulin.IdealSigner.secure_quantum Moulin.IdealSigner.in_numbers
end MoulinUnaided.Lists.Main
end

namespace MoulinUnaided
theorem lateLarger : Refused.LateLarger := by
  refine ⟨fun Q C A => ?_, fun Q C A => ?_, fun Q C A => ?_⟩
  · unfold Released.forgery Released.Refused.forgery; exact (((bearingPlain _ _ _ _ (Released.model Q)).2.2.2 _ C 4).1 A).2.2
  · unfold Strong.forgery Strong.Refused.forgery; exact ((bearingPlain _ _ _ _ (Released.model Q)).2.2.2 _ C 4).2 _ A
  · unfold Lists.forgery' Lists.Refused.forgery'; exact (((bearingPlain _ _ _ _ (Lists.model' Q)).2.2.2 _ C 4).1 A).2.1
end MoulinUnaided
