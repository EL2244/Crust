import Ml87.Glaze.Centred.Proof.Plants.FoldsTools
-- A copy of `Glaze.Centred.Proof.Plants.FoldsSafe` at the constants of ML-DSA-87.
/-! # The safe at level 0 beside the simulator's code for the first rounds -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Folding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {O α : Type} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ}
  {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {E : Fin R → Early Γ.ρ} {H : (x : Offer D R) → O → PMF (x.Reply × O)}

abbrev Table (π : Primitives) (Γ : Setting) (R₀ : ℕ) := Tab (Low.Ans (π := π) (Γ := Γ) (R₀ := R₀))
def rekey (z : Stock Γ π R₀) (u : Link Γ R₀ → Shared32) : Stock Γ π R₀ := { z with key := u }
variable (C z u) in
/-- The capsule to `l` with its key. -/
def full (l : Party Γ.ρ) (e : Capsule π) : Capsule π := (linkOf C z l e.1).elim e fun x => (e.1, u x)
def lowHost : Host (Low.Ans (π := π) (Γ := Γ) (R₀ := R₀)) (Table π Γ R₀ × O) := fun y s => (ro Low.law y s.1).map fun r => .inr (r.1, r.2, s.2)
theorem val_low (p : OnLow π Γ R₀ α) (V G) (T : Table π Γ R₀) (o : O) : val lowHost V p G (T, o) = mean (lawWith (ro Low.law) p T) fun r => G (r.1, r.2, o) := by
  induction p generalizing T with
  | ret a => exact (val_ret _).trans (mean_pure (a, T) fun r => G (r.1, r.2, o)).symm
  | draw l k ih => rw [val_draw, lawWith, mean_bind]; exact congrArg _ (funext fun b => ih b T)
  | ask x k ih => rw [val_ask, lawWith, mean_bind, lowHost, mean_map]; exact congrArg _ (funext fun r => ih r.1 r.2)
def Grows (T T' : Table π Γ R₀) : Prop := ∀ y v, T y = some v → T' y = some v
/-- The tables agree, and only they have changed. -/
def Alike (g₀ : Lab Γ π R) (T₀ T : Table π Γ R₀) (g : Lab Γ π R) : Prop := (∀ y, T (.pub y) = g.table y) ∧ g = { g₀ with table := g.table } ∧ Grows T₀ T
variable {g₀ g : Lab Γ π R} {T₀ T : Table π Γ R₀} {i : Party Γ.ρ} {run : ℕ}
theorem Alike.refl (a : Alike g₀ T₀ T g) : Alike g T T g := ⟨a.1, rfl, fun _ _ h => h⟩
theorem Alike.trans {T' g'} (a : Alike g₀ T₀ T g) (a' : Alike g T T' g') : Alike g₀ T₀ T' g' :=
  ⟨a'.1, by rw [a'.2.1, a.2.1], fun _ _ h => a'.2.2 _ _ (a.2.2 _ _ h)⟩
theorem read_le (y : Ora₅ π Γ.ρ) (a : Alike g₀ T₀ T g) :
    Le H lowHost Prod.mk (low (.pub y)) T (g.read (D := D) y) fun v T' r => v = r.1 ∧ Alike g₀ T₀ T' r.2 ∧ T' (.pub y) = some v := fun o G G' e => by
  rw [val_low, low, lawWith_call, Lab.read, ← a.1]
  rcases t : T (.pub y) with _ | v
  · rw [ro_none _ t, mean_map, Option.elim_none, mean_lawWith_map, mean_lawWith_sample]
    refine mean_mono _ fun v _ => e _ _ _ _ ⟨rfl, ⟨fun y' => ?_, by rw [a.2.1], fun y' v' h => ?_⟩, by simp⟩
    · by_cases c : y' = y
      · subst c; simp
      · simp [update_of_ne c, update_of_ne (show Low.pub y' ≠ .pub y by simpa using c), a.1]
    · have h' := a.2.2 _ _ h
      exact (update_of_ne (by rintro rfl; simp [t] at h') ..).trans h'
  · rw [ro_some _ t, mean_pure, Option.elim_some, mean_lawWith_pure]; exact e _ _ _ _ ⟨rfl, a, t⟩
theorem read_le' (y : Ora₅ π Γ.ρ) (a : Alike g₀ T₀ T g) :
    Le H lowHost Prod.mk (low (.pub y)) T (g.read (D := D) y) fun v T' r => v = r.1 ∧ Alike g₀ T₀ T' r.2 := (read_le y a).mono fun _ _ _ x => ⟨x.1, x.2.1⟩
/-- A read that finds its value. -/
theorem reread {y : Low π Γ R₀} {v} (t : T y = some v) : Le H lowHost Prod.mk (low y) T (pure ()) fun a T' _ => a = v ∧ T' = T := fun o G G' e => by
  rw [val_low, low, lawWith_call, ro_some _ t, mean_pure, mean_lawWith_pure]; exact e _ _ _ _ ⟨rfl, rfl⟩

/-! ## Keys -/
theorem listed_eq {l} (hl : l ∉ C) (c) : (rekey z u).listed C True l c = (linkOf C z l c).map u := by simp [Stock.listed, linkOf, rekey, hl]
theorem padAt_eq (i j cm e) : padAt C 0 z u i j cm e = low (.pub (.pad i j cm (full C z u j e))) := by
  unfold padAt full; cases linkOf C z j e.1 <;> simp
theorem tagAt_eq (i j cm e box) : tagAt C 0 z u i j cm e box = low (.pub (.tag i j cm (full C z u j e) box)) := by
  unfold tagAt full; cases linkOf C z j e.1 <;> simp
theorem sameAt_eq (sid i j e x) : sameAt C 0 z u sid i j e x = low (.pub (.same sid i j (full C z u i e) x)) := by
  unfold sameAt full; cases linkOf C z i e.1 <;> simp
theorem rootAt_eq (s : Sec π Γ.ρ) (sid G) : rootAt (R₀ := R₀) 0 s sid G = low (.pub (.root sid G (among s.seeds G))) := by simp [rootAt]
theorem full_fst (l e) : (full C z u l e).1 = e.1 := by unfold full; cases linkOf C z l e.1 <;> rfl
variable (C U z u E i run) in
abbrev sim := pretend₅ (D := D) C U (rekey z u) E i run
theorem sim_hashed (y) (g) : (hashed y).serve (sim (D := D) C U z u E i run) g = g.read y := serve_call ..
theorem serve_closed {Q Q' σ : Type} {V : Q → Type} {V' : Q' → Type} (k : (x : Q) → σ → Prog Q' V' (V x × σ)) (c : Prog Empty Nil α) (s : σ) :
    (closed c).serve k s = (·, s) <$> closed c := by
  induction c with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x => exact x.elim
theorem sim_encaps (hi : i ∉ C) {l} (ne : l ≠ i) {k} (lt : k < R₀) (ek) (g) : (op₅ (.crypt (.encaps k l ek))).serve (sim (D := D) C U z u E i run) g =
    (fun e => (full C z u l e, g)) <$> if h : l ∉ C ∧ k < R₀ then pure ((z.link (⟨k, h.2⟩, i, l)).1, 0) else closed (π.kem.encaps ek) := by
  simp only [op₅, serve_call, pretend₅, byService]
  split
  · next h =>
    have found : linkOf C z l (z.link (⟨k, h.2⟩, i, l)).1 ≠ none := by
      simp only [linkOf, if_neg h.1, ne_eq, List.find?_eq_none, not_forall]
      exact ⟨(⟨k, h.2⟩, i, l), by simp, by simp [hi, ne.symm]⟩
    obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 found
    have e' : (rekey z u).listed C True l ((rekey z u).link (⟨k, h.2⟩, i, l)).1 = some (u x) := by rw [listed_eq h.1]; exact congrArg (Option.map u) e
    simp only [serve_call, Stock.serve, serving, hi, h.1, ne.symm, or_self, if_false, e', map_pure, full, e]; rfl
  · next h =>
    have c : l ∈ C := by simpa [lt] using h
    simp only [serve_closed, Functor.map_map, full, linkOf, if_pos c, Option.elim_none]
theorem sim_decaps (hi : i ∉ C) (c) (g) : (op₅ (.crypt (.decaps c))).serve (sim (D := D) C U z u E i run) g =
    pure ((full C z u i (c, if linkOf C z i c = none then π.opens (z.kem i).2 c else 0)).2, g) := by
  simp only [op₅, serve_call, pretend₅, byService, Stock.serve, serving, if_neg hi, listed_eq hi, full]
  cases linkOf C z i c <;> rfl

theorem hash_le (y : Ora₅ π Γ.ρ) (a : Alike g₀ T₀ T g) : Le H lowHost Prod.mk (low (.pub y)) T ((hashed y).serve (sim (D := D) C U z u E i run) g)
    fun v T' r => v = r.1 ∧ Alike g₀ T₀ T' r.2 := by rw [sim_hashed]; exact read_le' y a
theorem roots_le {m : ℕ} (sid) (G : Fin m → Finset (Party Γ.ρ)) (s : Fin m → SeedList Γ.ρ) (a : Alike g₀ T₀ T g) :
    Le H lowHost Prod.mk (each m fun j => (low (.pub (.root sid (G j) (s j))) : OnLow π Γ R₀ Dig)) T
      ((each m fun j => (hashed (.root sid (G j) (s j)) : Code₅ π Γ Dig)).serve (sim (D := D) C U z u E i run) g)
      fun v T' r => v = r.1 ∧ Alike g₀ T₀ T' r.2 ∧ ∀ j, T' (.pub (.root sid (G j) (s j))) = some (v j) := by
  induction m generalizing g₀ T₀ T g with
  | zero => exact .pure ⟨rfl, a, fun j => j.elim0⟩
  | succ m ih =>
    rw [each_succ, each_succ, serve_seq, sim_hashed]
    refine (read_le _ a).bind fun v T' r x => ?_
    rw [serve_seq]
    refine (ih _ _ x.2.1.refl).bind fun w T'' r' y => .pure ⟨by rw [x.1, y.1], x.2.1.trans y.2.1, fun j => ?_⟩
    cases j using Fin.cases
    exacts [y.2.1.2.2 _ _ x.2.2, y.2.2 _]

/-! ## The operations -/
variable (C z u) in
/-- The run `cm` of `i` in the safe holds what the simulator keeps. -/
def Cur (b : Notes π Γ.ρ) (i : Party Γ.ρ) (cm : Dig) (s : Kept π Γ.ρ) : Prop :=
  (b.sec (i, cm)).stage ≠ 0 ∧ (b.sec (i, cm)).seeds = s.seeds ∧ ∀ j, s.sent j = ((b.sec (i, cm)).sent j).map (full C z u j)
/-- Only the run `y` has changed. -/
def Only (y : Party Γ.ρ × Dig) (b b' : Notes π Γ.ρ) : Prop := ∀ y' ≠ y, b'.sec y' = b.sec y'
theorem members_le {β β' : Type} {d : β} {d' : β'} {f : Party Γ.ρ → OnLow π Γ R₀ β} {f' : Party Γ.ρ → Code₅ π Γ β'} {P : Party Γ.ρ → β → β' → Prop} (base : P i d d')
    (l : ∀ j ≠ i, ∀ T g, Alike g₀ T₀ T g → Le H lowHost Prod.mk (f j) T ((f' j).serve (sim (D := D) C U z u E i run) g) fun a T' r => P j a r.1 ∧ Alike g₀ T₀ T' r.2)
    (a : Alike g₀ T₀ T g) : Le H lowHost Prod.mk (beside i d f) T ((others i d' f').serve (sim (D := D) C U z u E i run) g)
      fun a T' r => (∀ j, P j (a j) (r.1 j)) ∧ Alike g₀ T₀ T' r.2 :=
  Le.each (fun j T g a => by
    split
    · next m => exact l j (ne_of_mem_erase m) T g a
    · next m => exact .pure ⟨(by simpa using m : j = i) ▸ base, a⟩) a
variable {b : Notes π Γ.ρ} {s : Kept π Γ.ρ} {cm : Dig}
theorem deal_le (hi : i ∉ C) {count keys} (lt : count < R₀) (a : Alike g₀ T₀ T g) :
    Le H lowHost Prod.mk (dealing C 0 z u i cm count keys b) T ((coded i (.deal cm count keys) s).serve (sim (D := D) C U z u E i run) g)
      fun r T' r' => r.1 = r'.1.1 ∧ Alike g₀ T₀ T' r'.2 ∧ Only (i, cm) b r.2 ∧ Cur C z u r.2 i cm r'.1.2 := by
  simp only [dealing, coded, serve_seq, serve_sample, bind_map_left, serve_pure, Nat.reduceLeDiff, false_and, if_false]
  refine .draw _ fun s₀ => .bind (members_le (P := fun j e e' => e' = e.map fun y => (full C z u j y.1, y.2)) rfl (fun j ne T g a => ?_) a) fun e T' r x => .pure ?_
  · rw [serve_seq, sim_encaps hi ne lt, bind_map_left]
    simp only [padAt_eq, tagAt_eq, serve_seq]
    split
    on_goal 2 => refine (Le.closed _ (L := fun a T' c => a = c ∧ T' = T) fun _ => ⟨rfl, rfl⟩).bind ?_; rintro e _ _ ⟨rfl, rfl⟩
    on_goal 1 => rw [pure_bind, pure_bind]
    all_goals
      refine (hash_le _ a).bind fun p _ r x => ?_
      rw [← x.1]
      exact (hash_le _ x.2).bind fun t _ r' y => .pure ⟨by rw [full_fst, ← y.1]; rfl, y.2⟩
  · exact ⟨funext fun j => by simp [x.1, Function.comp_def], x.2, fun y ne => update_of_ne ne .., by simp, by simp, fun j => by simp [x.1, Function.comp_def]⟩
theorem take_le (hi : i ∉ C) {cms parcels} (cur : Cur C z u b i cm s) (a : Alike g₀ T₀ T g) :
    Le H lowHost Prod.mk (taking C 0 z u i cm cms parcels b) T ((coded i (.take cm cms parcels) s).serve (sim (D := D) C U z u E i run) g)
      fun r T' r' => r.1 = r'.1.1 ∧ Alike g₀ T₀ T' r'.2 ∧ Only (i, cm) b r.2 ∧
        (r.1 → Cur C z u r.2 i cm r'.1.2 ∧ ∀ j, r'.1.2.got j = ((r.2.sec (i, cm)).got j).map (full C z u i)) := by
  simp only [taking, coded, serve_seq, serve_pure, Nat.reduceLeDiff, false_and, if_false]
  refine .bind (members_le (P := fun j e e' => e' = e.map fun y => (full C z u i y.1, y.2)) rfl (fun j ne T g a => ?_) a) fun e T' r x => .pure ?_
  · rw [serve_seq, sim_decaps hi, pure_bind]
    simp only [padAt_eq, tagAt_eq, serve_seq]
    generalize hy : ((parcels j).ct, if linkOf C z i (parcels j).ct = none then π.opens (z.kem i).2 (parcels j).ct else 0) = y
    rw [show ((parcels j).ct, (full C z u i y).2) = full C z u i y from Prod.ext (by rw [full_fst, ← hy]) rfl]
    refine (hash_le _ a).bind fun t _ r x => ?_
    rw [← x.1, serve_ite, serve_map]
    exact .ite (fun _ => (hash_le _ x.2).map fun p _ r' y => ⟨by rw [y.1]; rfl, y.2⟩) fun _ => .pure ⟨rfl, x.2⟩
  · refine ⟨by simp [x.1], x.2, fun y ne => update_of_ne ne .., fun ok => ?_⟩
    simp only [Cur, update_self, if_pos (show ∀ j ≠ i, e j ≠ none from ok)]
    exact ⟨⟨by simp, by simp [x.1, cur.2.1, Function.comp_def], cur.2.2⟩, fun j => by simp [x.1, Function.comp_def]⟩
/-- The run has read the roots of its pairs. -/
def Rooted (b : Notes π Γ.ρ) (T : Table π Γ R₀) (i : Party Γ.ρ) (cm sid : Dig) (seeds : SeedList Γ.ρ) (roots : Party Γ.ρ → Dig) : Prop :=
  (b.sec (i, cm)).sid = some sid ∧ (b.sec (i, cm)).seeds = seeds ∧ ∀ j, T (.pub (.root sid {i, j} (among seeds {i, j}))) = some (roots j)
theorem greet_le {sid} (cur : Cur C z u b i cm s) (got : ∀ j, s.got j = ((b.sec (i, cm)).got j).map (full C z u i)) (a : Alike g₀ T₀ T g) :
    Le H lowHost Prod.mk (greeting C 0 z u i cm sid b) T ((coded i (.greet cm sid) s).serve (sim (D := D) C U z u E i run) g)
      fun r T' r' => r.1 = r'.1.1 ∧ Alike g₀ T₀ T' r'.2 ∧ Only (i, cm) b r.2 ∧ Cur C z u r.2 i cm r'.1.2 ∧ Rooted r.2 T' i cm sid r'.1.2.seeds r'.1.2.roots := by
  simp only [greeting, coded, serve_seq, serve_map, Nat.reduceLeDiff, false_and, or_self, if_false, rootAt_eq, sameAt_eq]
  rw [cur.2.1]
  refine (roots_le sid (fun j => {i, j}) _ a).bind fun roots T' r x => ?_
  rw [← bind_pure_comp]
  refine .bind (members_le (P := fun _ => Eq) rfl (fun j _ T g a => ?_) x.2.1.refl) fun same T'' r' y => .pure
    ⟨funext y.1, x.2.1.trans y.2, fun y' ne => update_of_ne ne .., ⟨by simp, by simp, by simpa using cur.2.2⟩, by simp, by simp, fun j => y.2.2.2 _ _ (x.1 ▸ x.2.2 j)⟩
  rw [got, ← x.1]
  cases (b.sec (i, cm)).got j
  exacts [.pure ⟨rfl, a⟩, hash_le _ a]
theorem meet_le {r same} (cur : Cur C z u b i r.cm s) (root : Rooted b T₀ i r.cm r.sid s.seeds s.roots) (a : Alike g₀ T₀ T g) :
    Le H lowHost Prod.mk (meeting C 0 z u i r.cm same b) T ((coded i (.meet r same) s).serve (sim (D := D) C U z u E i run) g)
      fun y T' y' => y.1 = y'.1.1 ∧ y'.1.2 = s ∧ Alike g₀ T₀ T' y'.2 ∧ ∃ k ≠ 0, y.2 = { b with sec := update b.sec (i, r.cm) { b.sec (i, r.cm) with stage := k } } := by
  simp only [meeting, coded, serve_map, Nat.reduceLeDiff, false_and, if_false, rootAt_eq, sameAt_eq, root.1, Option.getD_some]
  rw [root.2.1, ← bind_pure_comp]
  refine .bind (members_le (P := fun j ok e => ok ↔ (j ≠ i → e = some (same j))) (by simp) (fun j ne T g a => ?_) a) fun ok T' r' y =>
    .pure ⟨by simp [y.1], rfl, y.2, _, by split <;> simp, rfl⟩
  rw [cur.2.2]
  rcases (b.sec (i, r.cm)).sent j with _ | e
  · exact .pure ⟨by simp [ne], a⟩
  simp only [Option.elim_some, Option.map_some, serve_map]
  refine .left ((reread (a.2.2 _ _ (root.2.2 j))).mono ?_)
  rintro _ _ _ ⟨rfl, rfl⟩
  rw [bind_pure_comp]
  exact (hash_le _ a).map fun v _ r x => ⟨by simp [ne, x.1], x.2⟩

end Glaze.Game.Generated.Plants.Folding
