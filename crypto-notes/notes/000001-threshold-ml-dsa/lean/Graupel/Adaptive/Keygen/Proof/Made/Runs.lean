import Graupel.Adaptive.Keygen.Proof.Made.RunsTools
/-! # Keys from the KEM: the layer in the game with uniform keys, and the solver on the true secret -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Made
open Classical Finset Function Common Common.Threshold Common.Channels
open Moulin.Engine (Crs draws crs distM)
open Net (Seat Base)
open Rounds (Joint Move)
open RoundsKeyed (joint Naming Book under inner)
open Keyed (Keeps keeps_all)
open scoped ENNReal
variable {T N : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ}
  {K₀ : Type} [Fintype K₀] [Inhabited K₀] {κ : Capsule K₀}

/-! ## The game with uniform keys -/
abbrev Below (T : ℕ) (J : Joint N) (F : Primitives E) (n : ℕ) := Book (N := N) (2 * n) × RoundsKeyed.Stage T J (2 * n) F
def first : Below T J F n := (.start _, .start T J _ F)
attribute [local irreducible] draws crs RoundsKeyed.inner RoundsKeyed.passing in
theorem played_eq (K : RoundsKeyed.Keys (2 * n)) (X : RoundsKeyed.Adversary T J (2 * n) F) :
    (RoundsKeyed.played T J (2 * n) loads F c n fun s => Prod.fst <$> (X s).serve (RoundsKeyed.passing K (fun x => call (Sum.inl x))
      (fun _ k x => call (Sum.inr (Sum.inl (Sum.inl (k, J.late.hashed x))))) (fun _ k d => call (Sum.inr (Sum.inl (Sum.inr (k, (RoundsKeyed.label J _ d).2)))))
      fun _ k y => call (Sum.inr (Sum.inr (k, RoundsKeyed.hashed J y)))) (.start _)).via (under J _ K) =
    draws crs >>= fun s => (X s).serve (step T J loads F n K s) first >>= fun r => closing T J F c K r.1 r.2.2 := by
  unfold RoundsKeyed.played
  rw [via_bind, via_coins]
  refine congrArg (_ >>= ·) (funext fun s => ?_)
  rw [via_bind, serve_map, serve_serve_pair, Functor.map_map, via_map, bind_map_left, via_serve]
  refine congrArg₂ (· >>= ·) (congrArg (Prog.serve · (X s) _) (funext₂ fun x u => ?_)) (funext fun r => ?_)
  · rw [via_map, via_serve, step]
    refine congrArg (fun h => _ <$> Prog.serve h _ _) (funext₂ ?_)
    rintro (x | z) v
    · exact (via_via ..).trans (congrArg (Prog.via · _) (funext fun z => via_call ..))
    · exact (via_map ..).trans (congrArg _ (via_call ..))
  · exact ((via_via ..).trans (via_via ..)).trans (congrArg (Prog.via · _) (funext fun z => (via_call ..).trans (via_call ..)))
attribute [local irreducible] draws crs RoundsKeyed.played step closing RoundsKeyed.under distM in
theorem keyed_eq (X : RoundsKeyed.Adversary T J (2 * n) F) : .ofReal (RoundsKeyed.forge T J (2 * n) loads F c n X) =
    mean (unif (RoundsKeyed.Keys (2 * n))) fun K => mean (distM 0 (crs (G := Base N))) fun s => mean (lawWith (ro RoundsKeyed.Cell.law)
      ((X s).serve (step T J loads F n K s) first >>= fun r => closing T J F c K r.1 r.2.2) fun _ => none) fun r => ind r.1 := by
  rw [RoundsKeyed.forge, Env.ofReal_pr, Env.law_true]
  refine (mean_pure ..).trans ((mean_bind ..).trans (mean_congr _ fun K _ => ?_))
  exact (congrArg (fun p => mean (lawWith (ro RoundsKeyed.Cell.law) p fun _ => none) fun r => ind r.1) (played_eq K X)).trans (Net.mean_draws ..)
variable (loads) in
/-- The layer over this game, for the capsules cap, the keys dk that falls show and the decapsulation dec. -/
def bare (cap : Slot N n → κ.CT × K₀) (dk : Seat N → κ.DK) (dec : Seat N → κ.CT → K₀) (K : RoundsKeyed.Keys (2 * n)) (s : Crs (Base N))
    (x : Call T J F n κ) (k : Desk n κ N) (v : Below T J F n) :=
  (serving (Z := Empty) (V := Nothing) T J F cap dk (fun j y => pure (dec j y)) x k).serve
    (fun | .inl x, v => step T J loads F n K s x v | .inr z, _ => z.elim) v
theorem unmade_eq : Unmade := fun T N J loads E F c n K₀ _ _ κ A _ => by
  beta_reduce
  rw [keyed_eq]
  simp only [worth]
  refine Eq.trans ?_ (mean_comm ..)
  refine mean_congr _ fun K _ => Eq.trans ?_ (mean_comm ..)
  refine mean_congr _ fun s _ => ?_
  rw [unmade, serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, lawWith_sample_seq, mean_bind]
  refine mean_congr _ fun d _ => ?_
  have e := serve_abs (h := laid T J loads F n κ d K s) (h' := fun x (u : Desk n κ N × Below T J F n) => (fun r => (r.1.1, r.1.2, r.2)) <$>
    bare loads d.2 (fun j => (d.1 j).2) (fun j => κ.decaps (d.1 j).2) K s x u.1 u.2) (fun u => (u.1.1, u.2))
    (fun x u => Functor.map_map ..) (A (s, fun j => (d.1 j).1, fun x => (d.2 x).1)) ((.start n κ, fun _ => (0, False)), first)
  rw [serve_via, serve_map, serve_serve_pair, Functor.map_map, bind_map_left, mean_lawWith_seq, mean_lawWith_seq]
  refine Eq.trans (congrArg (fun p => mean (lawWith _ p _) _) (Eq.trans (congrArg (Prog.serve · _ _) (funext₂ fun x u => ?_)) e.symm)) ?_
  · refine congrArg (fun h => _ <$> Prog.serve h _ _) (funext₂ ?_)
    rintro (x | z) v
    exacts [serve_call .., z.elim]
  · rw [mean_lawWith_map]
    exact mean_congr _ fun r _ => by rw [mean_lawWith_map]

/-! ## The layer with fixed answers to its further calls -/
section
variable {Z : Type} {V : Z → Type} (f : (z : Z) → V z) {cap : Slot N n → κ.CT × K₀}
def resolve : (x : RoundsKeyed.Call T J (2 * n) F ⊕ Z) →
    Prog (RoundsKeyed.Call T J (2 * n) F ⊕ Empty) (Two (RoundsKeyed.Call.Ans T J _ F) Nothing) (Two (RoundsKeyed.Call.Ans T J _ F) V x)
  | .inl x => call (Sum.inl x) | .inr z => pure (f z)
omit [Fintype K₀] [Inhabited K₀] in
theorem read_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) (k : Desk n κ N) (z) :
    (k.read z : Prog Q R _).via g = k.read z := by
  simp only [Desk.read, Suite.lookup]
  split <;> rfl
variable {f} {dec : Seat N → κ.CT → Prog (RoundsKeyed.Call T J (2 * n) F ⊕ Z) (Two (RoundsKeyed.Call.Ans T J _ F) V) K₀}
  {dec' : Seat N → κ.CT → K₀} (e : ∀ j y, slotOf cap j y = none → (dec j y).via (resolve f) = pure (dec' j y))
include e
omit [Fintype K₀] [Inhabited K₀] in
theorem name_via (j i p y k) : (Desk.name cap dec j i p y k).via (resolve f) = Desk.name cap (fun j y => pure (dec' j y)) j i p y k := by
  have other : ((slotOf cap j y).elim (dec j y) fun s => pure (cap s).2).via (resolve f) =
      (slotOf cap j y).elim (pure (dec' j y)) fun s => pure (cap s).2 := by
    cases m : slotOf cap j y
    exacts [e j y m, rfl]
  unfold Desk.name
  dsimp only
  by_cases m : p.party ∈ k.fallen
  · simp only [if_pos m, via_bind, other, read_via]; rfl
  · simp only [if_neg m]
    cases k.numbers (if j < p then (j, p, (cap (j, i, p)).1, y) else (p, j, y, (cap (j, i, p)).1))
    · simp only [Option.elim, via_bind, read_via]
      erw [other]; rfl
    · rfl
omit [Fintype K₀] [Inhabited K₀] in
theorem serving_via (dk x k) : (serving T J F cap dk dec x k).via (resolve f) = serving T J F cap dk (fun j y => pure (dec' j y)) x k := by
  cases x with
  | move x =>
    simp only [serving]
    unfold named
    split
    · cases k.holds _ _ <;> rfl
    · rfl
  | half a l => exact read_via ..
  | hand j i y =>
    simp only [serving]
    split_ifs
    · rfl
    rw [via_map, via_foldlM]
    refine congrArg (fun g => _ <$> List.foldlM g _ _) (funext₂ fun u p => ?_)
    split_ifs
    · rfl
    · rw [via_map, name_via e]
  | _ => rfl
end

/-! ## One mark -/
abbrev Marked (T : ℕ) (J : Joint N) (F : Primitives E) (n : ℕ) (κ : Capsule K₀) := (Desk n κ N × ℕ × Prop) × Below T J F n
variable (loads) (cap : Slot N n → κ.CT × K₀) (dec : Seat N → κ.CT → K₀) (K : RoundsKeyed.Keys (2 * n)) (s : Crs (Base N)) (y : Slot N n)
def one (dk : Seat N → κ.DK) (x : Call T J F n κ) (u : Marked T J F n κ) : Prog (RoundsKeyed.Cell N) RoundsKeyed.Cell.Ans (x.Ans × Marked T J F n κ) :=
  (fun r => (r.1.1, (r.1.2, mark cap u.1.1.fallen y u.1.2 x), r.2)) <$> bare loads cap dk dec K s x u.1.1 u.2
variable {loads cap dec}
omit [Fintype K₀] [Inhabited K₀] in
theorem grows (dk x) (k : Desk n κ N) : Keeps (fun _ => True) (fun r => k.fallen ⊆ r.2.fallen)
    (serving (Z := Empty) (V := Nothing) T J F cap dk (fun j y => pure (dec j y)) x k) := by
  have read (k' : Desk n κ N) (z) : Keeps (Q := RoundsKeyed.Call T J (2 * n) F ⊕ Empty) (R := Two (RoundsKeyed.Call.Ans T J _ F) Nothing)
      (fun _ => True) (fun r => r.2.fallen = k'.fallen) (k'.read z) := (keeps_all _).map fun _ _ => rfl
  cases x with
  | move x =>
    simp only [serving]
    unfold named
    split
    · cases k.holds _ _
      exacts [Subset.rfl, (keeps_all _).map fun _ _ => Subset.rfl]
    · exact (keeps_all _).map fun _ _ => Subset.rfl
  | fall j => exact (keeps_all _).map (by rintro (_ | r) _; exacts [Subset.rfl, subset_insert ..])
  | half a l => exact (read k _).mono fun _ e => e.ge
  | hand j i w =>
    refine .ite (fun _ => Subset.rfl) fun _ => Keeps.map (P := fun r => r.2.fallen = k.fallen) ?_ fun _ e => e.ge
    generalize (List.finRange N) = l
    generalize e : ((default : Seat N → Naming (2 * n)), k) = u
    replace e : u.2.fallen = k.fallen := e ▸ rfl
    induction l generalizing u with
    | nil => exact e
    | cons p l ih =>
      refine Keeps.bind (P := fun r : (Seat N → Naming (2 * n)) × Desk n κ N => r.2.fallen = k.fallen) (.ite (fun _ => by exact e) fun _ => Keeps.map (P := fun r => r.2.fallen = k.fallen) ?_ fun _ => id) ih
      have other : Keeps (Q := RoundsKeyed.Call T J (2 * n) F ⊕ Empty) (R := Two (RoundsKeyed.Call.Ans T J _ F) Nothing) (fun _ => True)
          (fun r : Key × Desk n κ N => r.2.fallen = k.fallen) (((slotOf cap j (w p)).elim (pure (dec j (w p))) fun s => pure (cap s).2) >>= fun a =>
            u.2.read (a, p, j, w p, (cap (j, i, p)).1)) := (keeps_all _).bind fun _ _ => (read ..).mono fun _ q => q.trans e
      unfold Desk.name
      refine .ite (fun _ => other.bind fun a q => (read ..).bind fun _ q' => q'.trans q) fun _ => ?_
      cases u.2.numbers _
      exacts [other.bind fun _ q => q, e]
  | _ => exact (keeps_all _).map fun _ _ => Subset.rfl
attribute [local irreducible] step in
omit [Fintype K₀] [Inhabited K₀] in
/-- The key that a fall of the receiver shows does not move the mark. -/
theorem one_frozen {dk dk' : Seat N → κ.DK} (e : ∀ j, j ≠ y.2.2 → dk j = dk' j) {α} (p : Prog (Call T J F n κ) (Call.Ans T J F n κ) α) (u t)
    (ψ : ℕ × Prop → ℝ≥0∞) : mean (lawWith (ro RoundsKeyed.Cell.law) (p.serve (one loads cap dec K s y dk) u) t) (fun r => ψ r.1.2.1.2) =
      mean (lawWith (ro RoundsKeyed.Cell.law) (p.serve (one loads cap dec K s y dk') u) t) fun r => ψ r.1.2.1.2 := by
  rw [mean_lawWith_serve, mean_lawWith_serve]
  refine mean_frozen (Fz := fun u : Marked T J F n κ × Tab RoundsKeyed.Cell.Ans => y.2.2.party ∈ u.1.1.1.fallen) (ψ := fun u => ψ u.1.1.2) (fun x u => ?_) (fun x u z r m => ?_) p _
  · by_cases fall : x = .fall y.2.2
    · subst fall
      refine ⟨_, lawWith (ro RoundsKeyed.Cell.law) (step T J loads F n K s (.fall y.2.2.party) u.1.2) u.2,
        fun b => b.1.1.map fun a => (a.1, a.2.2, dk y.2.2, fun i p => (cap (y.2.2, i, p)).2),
        fun b => b.1.1.map fun a => (a.1, a.2.2, dk' y.2.2, fun i p => (cap (y.2.2, i, p)).2),
        fun b => (((b.1.1.elim u.1.1.1 fun a => u.1.1.1.fall y.2.2 a.2.1, u.1.1.2), b.1.2), b.2), ?_, ?_, ?_⟩
      iterate 2
        simp only [Common.under, one, bare, serving, serve_map, Functor.map_map, lawWith_map, PMF.map_comp]
        erw [serve_call]
        refine congrArg (PMF.map · _) (funext ?_)
        rintro ⟨⟨_ | a, v⟩, t⟩ <;> rfl
      rintro ⟨⟨_ | a, v⟩, t⟩
      exacts [.inl rfl, .inr (mem_insert_self ..)]
    · refine ⟨_, Common.under _ (one loads cap dec K s y dk) x u, Prod.fst, Prod.fst, Prod.snd, (PMF.map_id _).symm, Eq.trans ?_ (PMF.map_id _).symm,
        fun _ => .inl rfl⟩
      have : serving (Z := Empty) (V := Nothing) T J F cap dk' (fun j y => pure (dec j y)) x u.1.1.1 =
          serving T J F cap dk (fun j y => pure (dec j y)) x u.1.1.1 := by
        cases x with
        | fall j => simp only [serving, e j fun q => fall (congrArg _ q)]
        | _ => simp only [serving]
      simp only [Common.under, one, bare, this]
  · obtain ⟨r, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    have := (((grows (cap := cap) (dec := dec) dk x u.1.1.1).serve (G' := fun _ => True) (I := fun _ => True)
      (g := fun | .inl x, v => step T J loads F n K s x v | .inr z, _ => z.elim) (fun _ _ _ _ => keeps_all _) (s := u.1.2) trivial).map
        (f := fun r => (r.1.1, (r.1.2, mark cap u.1.1.1.fallen y u.1.1.2 x), r.2))
        (P'' := fun r => y.2.2.party ∈ r.2.1.1.fallen ∧ r.2.1.2 = u.1.1.2) fun r q => ⟨q.1 z, by
          cases x <;> first | rfl | exact if_neg fun w => w.2.2 z⟩).mem r m'
    exact ⟨this.1, congrArg ψ this.2⟩
omit [Fintype K₀] [Inhabited K₀] in
/-- The worth of a mark, on the game with this mark alone. -/
theorem worth_one (A : Adversary T J F n κ) (d : Drawn n κ N) (ψ : ℕ × Prop → ℝ≥0∞) : worth T J loads F c n κ A d (fun _ u => ψ (u y)) =
    mean (unif (RoundsKeyed.Keys (2 * n))) fun K => mean (distM 0 (crs (G := Base N))) fun s => mean (lawWith (ro RoundsKeyed.Cell.law)
      ((A (s, fun j => (d.1 j).1, fun x => (d.2 x).1)).serve (one loads d.2 (fun j => κ.decaps (d.1 j).2) K s y fun j => (d.1 j).2)
        ((.start n κ, 0, False), first)) fun _ => none) fun r => ψ r.1.2.1.2 := by
  refine mean_congr _ fun K _ => mean_congr _ fun s _ => ?_
  have e := serve_abs (h := laid T J loads F n κ d K s) (h' := one loads d.2 (fun j => κ.decaps (d.1 j).2) K s y fun j => (d.1 j).2)
    (fun u => ((u.1.1, u.1.2 y), u.2)) (fun x u => Functor.map_map ..) (A (s, fun j => (d.1 j).1, fun x => (d.2 x).1))
    ((.start n κ, fun _ => (0, False)), first)
  rw [mean_lawWith_seq, ← e, mean_lawWith_map]
  exact mean_congr _ fun r _ => by rw [mean_lawWith_map]; exact mean_const _ (ψ (r.1.2.1.2 y))
theorem via_same {Q α : Type} {R : Q → Type} (p : Prog Q R α) : p.via call = p := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs _ l k ih => simp only [via_bind, via_sample, ih]
  | hc x k ih => simp only [via_bind, via_call, ih]
attribute [local irreducible] draws crs step serving distM in
omit [Fintype K₀] [Inhabited K₀] in
/-- The run of the solver, when its calls have the fixed answers f. -/
theorem mean_running {Z τ : Type} {V : Z → Type} (f : (z : Z) → V z) (g : (e : Empty) → τ → PMF (Nothing e × τ)) (t : τ) {dk decZ}
    (e : ∀ j x, slotOf cap j x = none → (decZ j x).via (resolve f) = pure (dec j x)) (X : Crs (Base N) → Prog (Call T J F n κ) (Call.Ans T J F n κ) (Forgery types))
    (ψ : ℕ × Prop → ℝ≥0∞) : mean (lawWith g ((running T J loads F n fun s => (X s).serve (fun x (u : Desk n κ N × ℕ × Prop) =>
      (fun r => (r.1, r.2, mark cap u.1.fallen y u.2 x)) <$> serving T J F cap dk decZ x u.1) (.start n κ, 0, False)).via fun z => pure (f z)) t)
      (fun r => ψ r.1.2.2) = mean (unif (RoundsKeyed.Keys (2 * n))) fun K => mean (distM 0 (crs (G := Base N))) fun s =>
        mean (lawWith (ro RoundsKeyed.Cell.law) ((X s).serve (one loads cap dec K s y dk) ((.start n κ, 0, False), first)) fun _ => none)
          fun r => ψ r.1.2.1.2 := by
  rw [running, mean_aside, via_bind, via_sample, lawWith_sample_seq, mean_bind]
  refine mean_congr _ fun K _ => ?_
  rw [via_bind, via_coins, Net.mean_draws]
  refine mean_congr _ fun s _ => ?_
  rw [via_map, via_serve, serve_serve_pair, Functor.map_map, mean_lawWith_map]
  refine congrArg (fun h => mean (lawWith _ (Prog.serve h (X s) _) _) _) (funext₂ fun x u => ?_)
  rw [serve_map, Functor.map_map, one, bare, ← serving_via e, serve_via]
  refine congrArg (fun h => _ <$> Prog.serve h _ _) (funext₂ ?_)
  rintro (x | z) v
  · dsimp only [resolve]
    rw [serve_call, via_via]
    exact (congrArg (Prog.via · _) (funext fun z => via_call ..)).trans (via_same _)
  · rfl
theorem mean_tail {Q Q' α β τ : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q') → τ → PMF (R' x × τ)) (h : (x : Q) → Prog Q' R' (R x))
    (p : Prog Q R (α × β × ℕ × Prop)) (t : τ) {q : ℕ} (l : q ≤ Fintype.card K₀) : mean (lawWith g ((p >>= fun r => sample (unif K₀) >>= fun u =>
      pure (r.2.2.2 ∨ (Fintype.equivFin K₀ u).val < q - r.2.2.1)).via h) t) (fun r => ind r.1) =
    mean (lawWith g (p.via h) t) fun r => if r.1.2.2.2 then 1 else ((q - r.1.2.2.1 : ℕ) : ℝ≥0∞) / Fintype.card K₀ := by
  rw [via_bind, mean_lawWith_seq]
  exact mean_congr _ fun r _ => ((mean_bind ..).trans (mean_congr _ fun u _ => mean_pure ..)).trans (mean_last ((Nat.sub_le ..).trans l) _)
theorem ret_then {Q α β : Type} {R : Q → Type} (a : α) (k : α → Prog Q R β) : (Prog.ret a).bind k = k a := rfl
attribute [local irreducible] running worth in
theorem runs : Runs := fun T N J loads E F c n K₀ _ _ κ A _ q y l => by
  beta_reduce
  rw [accepts, Env.ofReal_pr, Env.law_true, mean_drawn κ y]
  refine (mean_pure ..).trans ((mean_bind ..).trans (mean_congr _ fun k _ => (mean_bind ..).trans (mean_congr _ fun x _ =>
    (mean_bind ..).trans ((mean_congr _ fun _ _ => ?_).trans (mean_const ..)))))
  let f : (z : Empty ⊕ κ.CT) → Two Nothing (fun _ => Option K₀) z := fun | .inl z => z.elim | .inr z => if z = x.1 then none else some (κ.decaps k.2 z)
  refine (congrArg (fun h => mean (lawWith _ (Prog.via h _) _) _) (show _ = fun z => pure (f z) from funext ?_)).trans ?_
  · rintro (z | z)
    exacts [z.elim, by simp only [f]; split_ifs <;> rfl]
  refine (mean_bind ..).trans (mean_congr _ fun k' _ => (mean_bind ..).trans (mean_congr _ fun cap _ => ?_))
  let ψ (u : ℕ × Prop) : ℝ≥0∞ := if u.2 then 1 else ((q - u.1 : ℕ) : ℝ≥0∞) / Fintype.card K₀
  refine Eq.trans ?_ (worth_one y A (update k' y.2.2 k, update cap y x) ψ).symm
  beta_reduce
  rw [ret_then]
  refine (mean_tail _ _ _ _ l).trans ?_
  refine (mean_running (dec := fun j => κ.decaps (update k' y.2.2 k j).2) y f _ _ (fun j w m => ?_) _ ψ).trans
    (mean_congr _ fun K _ => mean_congr _ fun s _ => ?_)
  · split_ifs with e
    · have : w ≠ x.1 := fun q => by simpa [slotOf] using (show ∀ s : Slot N n, s.2.2 = j → (update cap y x s).1 ≠ w by simpa [slotOf] using m) y e.symm (by simp [q])
      rw [e, update_self]
      exact congrArg (fun o : Option K₀ => Prog.ret (o.getD default)) (if_neg this)
    · rw [update_of_ne e]; rfl
  · have : (fun j => (update k' y.2.2 k j).1) = update (fun j => (k' j).1) y.2.2 k.1 := funext fun j => apply_update (fun _ => Prod.fst) ..
    rw [this]
    exact one_frozen K s y (fun j e => congrArg Prod.snd (update_of_ne e ..).symm) _ _ _ ψ
end Graupel.Adaptive.Keygen.Made
