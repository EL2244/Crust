import ExactSeeds.SlotBatch.Statement.Ideal
import ExactSeeds.SlotBatch.Proof.ValuesLate
import Common.Tools.Product
/-! # Runs of plain programs, and products over names -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof.Sim
open Classical Finset Function ExactSeeds.SlotBatch.Proof.Batch
open Batch hiding pick
open Common hiding law
open SeedEngine (Setting)
open SeedEngine.Setting (known pick User Adv Both Hash user adversary func)
open scoped BigOperators ENNReal

section Pi
open Common.Subgaussian
variable {ι α β : Type} [Fintype ι]
theorem pi_first (P : ι → PMF α) (i : ι) : pi P = (P i).bind fun a => pi (update P i (PMF.pure a)) := by
  ext z
  rw [PMF.bind_apply, tsum_eq_single (z i) fun a ha => ?_]
  · rw [pi_apply, pi_apply, ← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i), update_self,
      PMF.pure_apply_self, one_mul]
    exact congrArg _ (prod_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_erase hk)])
  · rw [pi_apply, prod_eq_zero (mem_univ i) (by rw [update_self, PMF.pure_apply_of_ne _ _ ha.symm]), mul_zero]
/-- One factor of a product may be drawn in two steps. -/
theorem mean_pi_split (P : ι → PMF α) (i : ι) (μ : PMF β) (ν : β → PMF α) (h : ∀ φ, mean (P i) φ = mean μ fun b => mean (ν b) φ)
    (F : (ι → α) → ℝ≥0∞) : mean (pi P) F = mean μ fun b => mean (pi (update P i (ν b))) F := by
  rw [pi_first P i, mean_bind, h]
  refine congrArg _ (funext fun b => ?_)
  rw [pi_first _ i, mean_bind, update_self]
  simp only [update_idem]
theorem pi_mem {P : ι → PMF α} {z : ι → α} (h : z ∈ (pi P).support) (i : ι) : z i ∈ (P i).support := fun e =>
  h (by rw [pi_apply]; exact prod_eq_zero (mem_univ i) e)
theorem pi_unif [Fintype α] [Nonempty α] : (pi fun _ : ι => unif α) = unif (ι → α) := by
  ext z
  simp [pi_apply, ENNReal.inv_pow]
end Pi

variable {G : Setting} [G.Chosen] {X : G.Profile} {P : G.Program}
/-- The part of `Plain` that does not speak of public tests. -/
structure Tame (P : G.Program) : Prop where
  roles : ∀ p, match P.role p with
    | .note .. | .loose .. => False
    | .input _ value => ∀ o x e, value { o with priv := x } e = value o e
    | .sum _ term .. => ∀ j o x e e' y y', term j { o with priv := x } e y = term j o e' y'
    | _ => True
  claims : ∀ c, P.claim c = none
  carried : ∀ s c, P.knows s c = ∅
  outputs : ∀ s o u, P.out s o = some u → u.knows = ∅
  reads : ∀ j t t', P.early j t = P.early j t' ∧ P.late j t = P.late j t'
  bare : ¬ P.Sealed
theorem tame (h : Plain P) : Tame P := ⟨h.roles, h.claims, h.carried, h.outputs, h.reads, h.bare⟩
instance : Coe (Plain P) (Tame P) := ⟨tame⟩
theorem wire_las {k : SeedEngine.Kind G.H G.σ} {w : G.Wire k} (hw : P.Placed False w) (o h l e) :
    P.wire w o { h with las := l } e = P.wire w o h e := by
  have n (s c) : w.lasting s c e = none := Option.not_isSome_iff_eq_none.1 fun a => (hw.2 s c e a).1
  simp only [Setting.Program.wire, n, Option.map_none]
theorem form_las {k : SeedEngine.Kind G.H G.σ} {φ : G.Form k} (hw : φ.All (P.Placed False)) (c o h l e) :
    P.form φ c o { h with las := l } e = P.form φ c o h e := by
  unfold Setting.Program.form Setting.Program.linear
  congr 2 <;> refine List.map_congr_left fun t ht => ?_
  · rw [wire_las (hw.1 t ht).1, wire_las (hw.1 t ht).2.1]
  · rw [wire_las (hw.2 t ht)]
theorem truth_las (hs : P.Shape X) (hp : Tame P) (h : G.Hand) (l x x' e p) :
    P.truth { h with las := l } x e p = P.truth h x' e p := by
  have a := (hs.places p).1
  have b := hp.roles p
  unfold Setting.Program.truth
  unfold Setting.Program.Fitted at a
  have m : P.masked p none { h with las := l } = P.masked p none h := rfl
  rw [m]
  split <;> rename_i e' <;> try rw [e'] at a b
  · exact congrArg (· - _) ((b (P.own _ h (x' _)) (x _) _))
  · rw [form_las (by simpa only [hp.bare, false_and] using a.2.2.1)]
  · rw [form_las (by simpa only [hp.bare, false_and] using a.2.2.1)]
  · exact b.elim
  · rfl
theorem run_las (hs : P.Shape X) (hp : Tame P) (h : G.Hand) (l x x' e r) :
    P.run { h with las := l } x e r = P.run h x' e r := by
  induction r with
  | zero => rfl
  | succ r ih => funext p; simp only [Setting.Program.run, ih, truth_las hs hp h l x x']
theorem summed_las (hs : P.Shape X) (h : G.Hand) (l e p) : P.summed { h with las := l } e p = P.summed h e p := by
  have a := (hs.places p).1
  unfold Setting.Program.summed
  unfold Setting.Program.Fitted at a
  split
  next e' =>
    rw [e'] at a
    exact congrArg _ (congrArg _ (List.map_congr_left fun w hw => by rw [wire_las (a.2.2.1 w hw)]))
  rfl
theorem gap_las (hs : P.Shape X) (h : G.Hand) (l e) : P.gap { h with las := l } e = P.gap h e := by
  funext ι
  unfold Setting.Program.gap Setting.Program.num
  rw [wire_las (hs.sides ι)]
  congr 1
  refine sum_congr rfl fun j hj => sum_congr rfl fun n hn => ?_
  simp only [wire_las (((hs.dealers j hj).2.2.2.1 n hn).2 _).1]
theorem run_later (h : G.Hand) (x e) {p r r'} (a : P.round p ≤ r) (b : r ≤ r') : P.run h x e r' p = P.run h x e r p := by
  induction b with
  | refl => rfl
  | step b ih => exact (if_neg (by have := Nat.le.step b; have : r ≤ _ := b; omega)).trans ih
theorem run_early (h : G.Hand) (x e) {p r} (a : r < P.round p ∨ P.round p = 0) : P.run h x e r p = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => exact (if_neg (by omega)).trans (ih (by omega))
theorem run_named (h h' : G.Hand) (x x' e r) {p} (a : ¬ P.Formed p) : P.run h x e r p = P.run h' x' e r p := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Setting.Program.run, if_neg a, ih]
theorem wire_mem {k : SeedEngine.Kind G.H G.σ} (w : G.Wire k) {h : G.Hand} (hv : P.Values h) (e) : P.wire w none h e ∈ k.W := by
  refine add_mem (add_mem (add_mem (sum_mem fun U _ => w.piece_mem ..) (sum_mem fun s _ => sum_mem fun c _ => ?_))
    (sum_mem fun s _ => sum_mem fun c _ => ?_)) (w.const_mem _)
  · cases w.carried s c e
    exacts [zero_mem _, SeedEngine.Kind.Map.value _ _ (hv.1 s c).1]
  · cases w.lasting s c e
    exacts [zero_mem _, SeedEngine.Kind.Map.value _ _ (hv.2 s c)]
/-- What a party knows does not read carried or lasting values. -/
theorem own_eq (hp : Tame P) (j : G.H) {h h' : G.Hand} (e : Setting.Program.held j h.t = Setting.Program.held j h'.t) (x) :
    P.own j h x = P.own j h' x := by
  simp only [Setting.Program.own, Setting.Program.mine, hp.carried, notMem_empty, if_false, e]
theorem privately_eq (hp : Tame P) (j : G.H) (h : G.Hand) (x x' e e' y y' p) :
    P.privately j (P.own j h x) e y p = P.privately j (P.own j h x') e' y' p := by
  have b := hp.roles p
  unfold Setting.Program.privately
  split
  next e => rw [e] at b; exact b j (P.own j h x') x _ _ _ _
  rfl
theorem held_plus {j : G.H} (hj : j ∈ G.plus.1) {t t' : G.Sets → G.Stream} (e : known t = known t') :
    Setting.Program.held j t = Setting.Program.held j t' := funext fun U => by
  unfold Setting.Program.held
  split_ifs with c
  · rfl
  · have : U ≠ G.plus := fun a => c (a ▸ hj)
    simpa [known, this] using congrFun e U
/-- The input of a member of `C⁺` reads known streams only. -/
theorem input_eq (hp : Tame P) {p j value} (hr : P.role p = .input j value) (hj : j ∈ G.plus.1) {h h' : G.Hand}
    (k : known h.t = known h'.t) (x x' e) : P.truth h x e p = P.truth h' x' e p := by
  have b := hp.roles p
  unfold Setting.Program.truth Setting.Program.masked
  rw [hr] at b ⊢
  dsimp only
  rw [own_eq hp j (held_plus hj k)]
  congr 1
  · exact b (P.own j h' (x' j)) (x j) _
  · congr 2
    funext U
    unfold SeedEngine.without
    split_ifs with c
    · rfl
    · have := congrFun (held_plus hj k) U
      simp only [Setting.Program.held, if_neg c, Option.some.injEq] at this
      simp only [this]
theorem known_pick (a : G.Stream) (t : G.Sets → G.Stream) : known (pick a t) = known t := funext fun U => by
  unfold known pick; split_ifs <;> rfl
theorem pick_plus (a : G.Stream) (t : G.Sets → G.Stream) : pick a t G.plus = a := if_pos rfl
end ExactSeeds.SlotBatch.Prep.Proof.Sim
