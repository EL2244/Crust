import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.ToilBox
import Glaze.Game.Quantum.Proof.Argument.Toil
/-! # Part D: the tries of honest work are drawn anew -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Able)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (down)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Argument.Tables
export Glaze.Game.Quantum.Argument.Tables (near_squeeze val_le_calls)
end Glaze.Game.At228.Quantum.Argument.Tables
namespace Glaze.Game.At228.Quantum.Argument.Toil
export Glaze.Game.Quantum.Argument.Toil (Values' mem_fixed place write_get write_off)
end Glaze.Game.At228.Quantum.Argument.Toil
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument
open Common hiding Vec box map_bind
open Common.Hop Function Classical Tables
open _root_.Quantum.Extract (Call)
open Finset hiding image
open scoped ENNReal
open At228.Argument (Able)
namespace Toil
variable {Γ : Setting} {α β σ : Type} (C : Finset (Party Γ.ρ)) (cap m : ℕ) (G : (z : All Γ) → z.Ans)

abbrev State (Γ : Setting) := Noted Γ × Bench Γ × Values' Γ
theorem toiling_plain (n : Noted Γ) {x : Use Γ} (h : ∀ id i c r, x ≠ .prove id i c r) (s) : toiling n x s = (runFake true false n x s).via down := by
  cases x <;> first | rfl | exact (h _ _ _ _ rfl).elim

/-! ## With no new values the box gives the world with no tries of its own -/
theorem use_old (n : Noted Γ) (x : Use Γ) (s) (t : Held Γ) (l : t.1 < m) (F F') (le : ∀ r s' k, k ≤ t.1 + 1 → F (r, s') ≤ F' ((r, s'), k, t.2)) :
    mean (fixed (table G t.2) (runFake true false n x s)) F ≤ mean (lawWith (lower' m false G) (toiling n x s) t) F' := by
  have same (r s') : F (r, s') ≤ F' ((r, s'), t) := le r s' _ (Nat.le_succ _)
  by_cases h : ∀ id i c r, x ≠ .prove id i c r
  · rw [toiling_plain n h, law_down, mean_map]; exact mean_mono _ fun r _ => same ..
  push Not at h
  obtain ⟨id, i, c, r, rfl⟩ := h
  simp only [toiling, runFake]
  cases s.1.faked (id, i) with
  | none => exact (mean_pure ..).trans_le ((same ..).trans_eq (mean_pure ..).symm)
  | some f =>
    simp only [Option.elim_some]
    split_ifs
    swap; · exact (mean_pure ..).trans_le ((same ..).trans_eq (mean_pure ..).symm)
    rw [mean_lawWith_map, mean_opened m false G _ _ _ _ _ l, prove_eq, Hop.fixed_map, mean_map]
    show mean (fixed _ (Bench.pen _ _ ((f.block (c.n / Γ.ρ.K)).elim _ _))) _ ≤ (f.block (c.n / Γ.ρ.K)).elim _ _
    cases f.block (c.n / Γ.ρ.K) with
    | none => exact (mean_pure ..).trans_le (same ..)
    | some z =>
      simp only [Option.elim_some, pen_bind _ _ (early ..), pen_sample, Hop.fixed_bind, KeyOnly.fixed_sample, mean_bind, mean_unif_prod,
        Bool.false_eq_true, if_false, mean_const]
      exact mean_mono _ fun r _ => mean_mono _ fun a _ => mean_mono _ fun k _ => mean_mono _ fun o _ => le _ _ _ le_rfl
theorem old_le {D : Plays Γ} (u : Law.Calls (!·.isLeft) D m) : truly (fake C cap true false) D id ≤
    (Redraw.game Got false m (1 / 2 ^ 7000)).chance ((mid C cap).run fun _ => D) := by
  refine (has_plain C cap _ _ D).le (has_mid C cap m false D) fun G => ?_
  refine val_le_calls (fun x : Ora₃ Γ ⊕ Use Γ => !x.isLeft) (fun n s (s' : State Γ × Held Γ) => s'.1 = s ∧ s'.2.2 = (fun _ => none) ∧ s'.2.1 + n ≤ m)
    (fun _ _ _ _ _ => by exact le_rfl) ?_ u ⟨rfl, rfl, (Nat.zero_add m).le⟩
  rintro (z | x) n s ⟨_, k, _⟩ F F' one ⟨rfl, rfl, l⟩ le
  · simp only [Common.under, serving, mean_map, mean_lawWith_map, law_down, Hop.fixed_map]
    exact mean_mono _ fun r _ => le _ _ _ ⟨rfl, rfl, l⟩
  · have one : 1 ≤ n := one
    have l : k + n ≤ m := l
    rw [mean_use]; simp only [serving]
    split_ifs
    · rw [Hop.fixed_map, mean_map]
      exact use_old m G _ x _ (k, fun _ => none) (by omega) _ _ fun r s' j (h : j ≤ k + 1) => le _ _ _ ⟨rfl, rfl, show j + (n - 1) ≤ m by omega⟩
    · exact (mean_pure ..).trans_le (le _ _ _ ⟨rfl, rfl, show k + (n - 1) ≤ m by omega⟩)

/-! ## With new values it gives the world with private tries -/
/-- The written tries are those of the drawn blocks, from the noted starts. -/
structure Match (τ : Starts Γ) (T : Blocks Γ) (W : Try Γ → Option Got) : Prop where
  fresh : ∀ b, τ b = none → T (b, 0) = none
  off : ∀ x : Try Γ, (∀ w ∈ τ x.1.1, ¬ Within w x) → W x = none
  inside : ∀ x : Try Γ, ∀ w ∈ τ x.1.1, Within w x → ∃ f, T (x.1.1, 0) = some f ∧ W x = some (f (place (x.2.2.2 - w.2.2.2)))
section
variable {τ : Starts Γ} {T : Blocks Γ} {W : Try Γ → Option Got} (M : Match τ T W) {g : Bench Γ} (e : g.toil = fun _ => none)
include M
theorem Match.start {t : Start Γ} (h : τ t.1 = none) (q v n) (y : Fin (points (2 ^ 20) t q v n).length → Got) :
    Match (update τ t.1 (some (t, q, v, n))) (update T (t.1, 0) (some fun i => y (i.cast (length_points ..).symm))) (Redraw.write W _ y) := by
  have name {x : Try Γ} (w : Within (t, q, v, n) x) : x.1.1 = t.1 := (congrArg (·.1.1) w.1).symm
  refine ⟨fun b hb => ?_, fun x hx => ?_, fun x w hw hx => ?_⟩
  · have ne : b ≠ t.1 := fun c => by simp [c] at hb
    rw [update_of_ne ne] at hb
    rw [update_of_ne (by simp [ne]), M.fresh b hb]
  · rw [write_off fun c => hx _ (by simp [name (within_points c)]) (within_points c)]
    refine M.off x fun w hw => hx w ?_
    rwa [update_of_ne fun c => by simp [c, h] at hw]
  · by_cases c : x.1.1 = t.1
    · obtain rfl : (t, q, v, n) = w := by simpa [c] using hw
      obtain ⟨t', q', v', n'⟩ := x
      obtain ⟨⟨⟩, l, l'⟩ := hx
      dsimp only at l l'
      have lt : n' - n < 2 ^ 20 := by omega
      refine ⟨_, update_self .., ?_⟩
      have := write_get (nodup_points (2 ^ 20) t q v n) W y ((place (n' - n)).cast (length_points ..).symm)
      rwa [get_points, show n + ((place (n' - n)).cast (length_points (2 ^ 20) t q v n).symm : ℕ) = n' by
        simp only [Fin.val_cast, place, Nat.mod_eq_of_lt lt]; omega] at this
    · rw [update_of_ne c] at hw
      rw [update_of_ne (by simp [c]), write_off fun a => c (name (within_points a))]
      exact M.inside x w hw hx
include e
theorem law_read (z : Ora₃ Γ) : lawWith (tried G) (({ g with toil := τ } : Bench Γ).read z) T = (fixed (table G W) (g.read z)).map (·, T) := by
  by_cases h : isTry z
  · cases z <;> try cases h
    rename_i t q v n
    rw [read_out g (by simp [e]), apart, KeyOnly.fixed_call, PMF.pure_map]
    by_cases c : ∀ w ∈ τ t.1, ¬ Within w (t, q, v, n)
    · rw [read_out _ c, apart, lawWith_call, tried_finish]
      simp only [table, Tables.answers, seen, M.off (t, q, v, n) c, Option.getD_none]
    · push Not at c
      obtain ⟨w, hw, c⟩ := c
      obtain ⟨f, a, b⟩ := M.inside (t, q, v, n) w hw c
      rw [read_in _ hw c, apart, lawWith_call, tried_some G T (by have := c.2; dsimp only at this; omega) a]
      simp only [table, Tables.answers, seen, b, Option.getD_some]
  · rw [read_toil g τ h]
    rcases once_read g h with ⟨r, a⟩ | ⟨c, f, u, a⟩ <;> rw [a]
    · exact (PMF.pure_map (·, T) r).symm
    · rw [lawWith_map, lawWith_call, tried_quiet G T u W, Hop.fixed_map, KeyOnly.fixed_call]
      simp only [PMF.pure_map]
theorem law_reads (p : Code₃ Γ α) : lawWith (tried G) (({ g with toil := τ } : Bench Γ).reads p) T = (fixed (table G W) (g.reads p)).map (·, T) := by
  unfold Bench.reads
  induction p using Prog.induction_do with
  | hp a => exact (PMF.pure_map (·, T) a).symm
  | hs β l k ih => simp only [Common.via_bind, via_sample, lawWith_sample_seq, ih, Hop.fixed_bind, KeyOnly.fixed_sample, PMF.map_bind]
  | hc c k ih =>
    simp only [Common.via_bind, Common.via_call, lawWith_seq, law_read G M e, PMF.bind_map, comp_def, ih, Hop.fixed_bind, PMF.map_bind]
theorem law_pen (p : Pen Γ α) : lawWith (tried G) (({ g with toil := τ } : Bench Γ).pen false p) T =
    (fixed (table G W) (g.pen false p)).map fun r => ((r.1, { r.2 with toil := τ }), T) := by
  induction p using Prog.induction_do generalizing g with
  | hp a => exact (PMF.pure_map (fun r : α × Bench Γ => ((r.1, ({ r.2 with toil := τ } : Bench Γ)), T)) (a, g)).symm
  | hs β l k ih => simp only [pen_sample, lawWith_sample_seq, ih _ e, Hop.fixed_bind, KeyOnly.fixed_sample, PMF.map_bind]
  | hc x k ih =>
    rw [pen_bind, pen_bind]
    rcases x with z | x
    · simp only [pen_read _ false z nofun, bind_map_left, lawWith_seq, law_read G M e, PMF.bind_map, comp_def, ih _ e, Hop.fixed_bind,
        PMF.map_bind]
    · rw [pen_write, pen_write, pure_bind, pure_bind, wrote_toil]
      exact ih () (by obtain ⟨z, d⟩ := x; cases z <;> exact e)
end
theorem pen_rest (g : Bench Γ) (f b s z) (y : Early Γ) (d) (h : g.toil y.2.1.1 = none) : g.pen true (rest f b s z y d) =
    (started g y.2.1 y.2.2.1 (y.2.2.2.2, d.1) d.2).pen false (rest f b s z y d) := by
  simp only [rest, pen_bind, pen_start _ _ _ _ h (Nat.two_pow_pos 20), pen_reading, bind_map_left, pen_quiet _ (calls_late _ _ _ _ _ _ _)]
theorem work_first (g : Bench Γ) {t q v n k} (h : g.toil t.1 = some (t, q, v, n)) (pos : 0 < k) :
    ∃ f, g.reads (work t q v k n) = apart (.inr (t.1, 0)) >>= f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt pos
  rw [work, Bench.reads, Common.via_bind, ora₃, Common.via_call, read_in g h ⟨rfl, le_rfl, Nat.lt_add_of_pos_right (Nat.two_pow_pos 20)⟩, Nat.sub_self]
  exact ⟨_, rfl⟩
theorem law_first {b : Name Γ} {T : Blocks Γ} (h : T (b, 0) = none) (f : _ → Deep Γ α) : lawWith (tried G) (apart (.inr (b, 0)) >>= f) T =
    whole.bind fun a => lawWith (tried G) (apart (.inr (b, 0)) >>= f) (update T (b, 0) (some a)) := by
  rw [apart, lawWith_call_seq, tried_none G T h, PMF.bind_map]
  refine congrArg _ (funext fun a => ?_)
  rw [lawWith_call_seq, tried_some G _ (Nat.two_pow_pos 20) (update_self ..), PMF.pure_bind]; rfl
/-- The two states differ in the noted starts alone, and each start is under a block that is proved. -/
def Twin (n : Noted Γ) (s : Bench Γ × Values' Γ) (W : Try Γ → Option Got) (s' : Bench Γ × Values' Γ) (T : Blocks Γ) : Prop :=
  s.1.toil = (fun _ => none) ∧ ∃ τ, s' = ({ s.1 with toil := τ }, s.2) ∧ Match τ T W ∧ ∀ b, τ b ≠ none → b ∈ n.proved
theorem use_new (n : Noted Γ) (x : Use Γ) (may : n.Allows C cap x) {s s' T} (t : Held Γ) (l : t.1 < m) (twin : Twin n s t.2 s' T) (F F')
    (le : ∀ r u k W u' T', k ≤ t.1 + 1 → Twin (n.after x) u W u' T' → F ((r, u), k, W) ≤ F' ((r, u'), T')) :
    mean (lawWith (lower' m true G) (toiling n x s) t) F ≤ mean (lawWith (tried G) (runFake true true n x s') T) F' := by
  obtain ⟨e, τ, rfl, M, done⟩ := twin
  have keep : ∀ b, τ b ≠ none → b ∈ (n.after x).proved := fun b hb => by
    cases x <;> first | exact done b hb | exact .inr (done b hb)
  have same (r) (g : Bench Γ) (v) (e : g.toil = fun _ => none) : F ((r, g, v), t) ≤ F' ((r, { g with toil := τ }, v), T) :=
    le _ _ _ _ _ _ (Nat.le_succ _) ⟨e, τ, rfl, M, keep⟩
  cases x with
  | commit id i B v =>
    simp only [toiling, law_down, runFake, if_true, made_eq, mean_map, mean_lawWith_map, mean_lawWith_sample_seq, law_reads G M e, Hop.fixed_map,
      Hop.fixed_bind, KeyOnly.fixed_sample, mean_bind]
    exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => same _ _ _ e
  | accept r B => exact (mean_pure ..).trans_le ((same _ _ _ e).trans_eq (mean_pure ..).symm)
  | verify r c o =>
    simp only [toiling, law_down, runFake, checks, mean_map, mean_lawWith_map, law_reads G M e, Hop.fixed_map]
    exact mean_mono _ fun _ _ => same _ _ _ e
  | prove id i c r =>
    simp only [toiling, runFake]
    cases s.1.faked (id, i) with
    | none => exact (mean_pure ..).trans_le ((same _ _ _ e).trans_eq (mean_pure ..).symm)
    | some f =>
      simp only [Option.elim_some]
      split_ifs
      swap; · exact (mean_pure ..).trans_le ((same _ _ _ e).trans_eq (mean_pure ..).symm)
      rw [mean_lawWith_map, mean_opened m true G _ _ _ _ _ l, prove_eq, mean_lawWith_map]
      show (f.block (c.n / Γ.ρ.K)).elim _ _ ≤ mean (lawWith _ (Bench.pen _ _ ((f.block (c.n / Γ.ρ.K)).elim _ _)) _) _
      cases f.block (c.n / Γ.ρ.K) with
      | none => exact (same _ _ _ e).trans_eq (mean_pure ((none, { s.1 with toil := τ }), T) fun r => F' ((r.1.1, r.1.2, s.2), r.2)).symm
      | some z =>
        simp only [Option.elim_some, pen_bind _ _ (early ..), pen_sample, pen_quiet _ (calls_early _ _ _ _), mean_lawWith_seq, law_pen G M e,
          mean_map, mean_lawWith_sample, mean_unif_prod, if_true]
        refine mean_mono _ fun r hr => mean_mono _ fun a _ => mean_mono _ fun k _ => ?_
        have name : r.1.2.1.1 = (id, i, c.n / Γ.ρ.K) := mem_fixed (early_name _ _ _ _ _) _ r hr
        have e' : r.2.toil = fun _ => none := (mem_fixed (pen_toil _ _) _ r hr).trans e
        have new : τ r.1.2.1.1 = none := by_contra fun h => may.2.1 (name ▸ done _ h)
        rw [pen_rest _ _ _ _ _ _ _ new]
        obtain ⟨w, first⟩ := work_first (started { r.2 with toil := τ } r.1.2.1 r.1.2.2.1 (r.1.2.2.2.2, a) k) (update_self ..) (Nat.two_pow_pos 20)
        have split : ∃ w, (started { r.2 with toil := τ } r.1.2.1 r.1.2.2.1 (r.1.2.2.2.2, a) k).pen false
            (rest f (id, i, c.n / Γ.ρ.K) c.shown z r.1 (a, k)) = apart (.inr (r.1.2.1.1, 0)) >>= w :=
          ⟨_, by rw [rest, pen_bind, pen_reading, bind_map_left, first, LawfulMonad.bind_assoc]⟩
        obtain ⟨w, split⟩ := split
        erw [split, law_first G (M.fresh _ new), ← split]
        rw [mean_bind, whole, ← mean_unif_congr (Equiv.arrowCongr (finCongr (length_points (2 ^ 20) r.1.2.1 r.1.2.2.1 (r.1.2.2.2.2, a) k)) (.refl Got))]
        refine mean_mono _ fun y _ => ?_
        have M' := M.start new r.1.2.2.1 (r.1.2.2.2.2, a) k y
        erw [law_pen G M' e', mean_map]
        refine mean_mono _ fun o ho => le _ _ _ _ _ _ le_rfl ⟨(mem_fixed (pen_toil _ _) _ o ho).trans e', _, rfl, M', fun b hb => ?_⟩
        by_cases c : b = r.1.2.1.1
        · exact .inl (c.trans name)
        · exact keep b (by rwa [update_of_ne c] at hb)
theorem new_le {D : Plays Γ} (u : Law.Calls (!·.isLeft) D m) :
    (Redraw.game Got true m (1 / 2 ^ 7000)).chance ((mid C cap).run fun _ => D) ≤ truly (fake C cap true true) D id := by
  refine (has_mid C cap m true D).le (has_tried C cap _ _ D) fun G => ?_
  refine val_le_calls (fun x : Ora₃ Γ ⊕ Use Γ => !x.isLeft) (fun n (s : State Γ × Held Γ) (s' : State Γ × Blocks Γ) =>
    s'.1.1 = s.1.1 ∧ Twin s.1.1 s.1.2 s.2.2 s'.1.2 s'.2 ∧ s.2.1 + n ≤ m) (fun _ _ _ _ _ => by exact le_rfl) ?_ u
    ⟨rfl, ⟨rfl, fun _ => none, rfl, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => by cases h⟩, fun _ h => (h rfl).elim⟩, (Nat.zero_add m).le⟩
  rintro (z | x) n ⟨⟨a, s⟩, t⟩ ⟨⟨a', s'⟩, T⟩ F F' one ⟨same, twin, l⟩ le <;> dsimp only at same twin l <;> subst same
  · obtain ⟨e, τ, rfl, M, done⟩ := id twin
    simp only [Common.under, serving, mean_map, mean_lawWith_map, law_down, law_read G M e]
    exact mean_mono _ fun r _ => le _ _ _ ⟨rfl, twin, l⟩
  · have one : 1 ≤ n := one
    rw [mean_use, mean_use]
    split_ifs with may
    · exact use_new C cap m G _ x may t (by omega) twin _ _ fun r u k W u' T' h w => le _ _ _ ⟨rfl, w, show k + (n - 1) ≤ m by omega⟩
    · exact le _ _ _ ⟨rfl, twin, show t.1 + (n - 1) ≤ m by omega⟩

end Toil
open Toil

theorem toiled : Toiled := fun Γ C cap m v D _ gains uses => by
  have near := redraws _ _ Got ((mid C cap).run fun _ => D) _ m (1 / 2 ^ 7000) false (by positivity)
    (by convert mid_bounds C cap gains uses using 2 with x; cases x <;> rfl)
  exact near_squeeze (by simpa [Gains.under] using near) (old_le C cap m uses) (new_le C cap m uses)

end Glaze.Game.At228.Quantum.Argument
