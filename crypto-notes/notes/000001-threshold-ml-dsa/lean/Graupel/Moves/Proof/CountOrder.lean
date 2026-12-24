import Graupel.Moves.Proof.StorePlan
import Common.Tools.Same
/-! # Across resharing under adaptive corruption: the players keep the order, and their last step does not reach the stores -/
noncomputable section
namespace Graupel.Reshare.Moves.Count
open Classical Finset Function Common Common.Threshold
open Graupel.Tamper.Release (Test)
variable {E : Evaluator} {L : Line} {kem : Kem} {Q α β σ : Type} {R : Q → Type}

/-! ## The order of calls -/
/-- The test on a call, the corrupted machines after it, and whether keys were used or picked. -/
def Allowed (C : List (Seat L)) (b : Bool) : Door L kem → Prop | .key s .. | .fall s _ => s ∉ C | .pick _ => ¬ b | _ => True
def fell (C : List (Seat L)) : Door L kem → List (Seat L) | .fall s _ => s :: C | _ => C
def begun (b : Bool) : Door L kem → Bool | .key .. | .pick _ => true | _ => b
/-- The order is kept, and P holds at the end. -/
def Kept : Over L kem α → List (Seat L) → Bool → (α → List (Seat L) → Bool → Prop) → Prop
  | .ret a, C, b, P => P a C b
  | .draw _ k, C, b, P => ∀ y, Kept (k y) C b P
  | .ask (.inr _) k, C, b, P => ∀ y, Kept (k y) C b P
  | .ask (.inl x) k, C, b, P => Allowed C b x ∧ ∀ y, Kept (k y) (fell C x) (begun b x) P
variable {C : List (Seat L)} {b : Bool}
theorem Kept.bind {p : Over L kem α} {f : α → Over L kem β} {P P'} (h : Kept p C b P) (k : ∀ a C b, P a C b → Kept (f a) C b P') :
    Kept (p >>= f) C b P' := by
  induction p generalizing C b with
  | ret a => exact k a C b h
  | draw q g ih => exact fun y => ih y (h y)
  | ask x g ih => rcases x with x | z; exacts [⟨h.1, fun y => ih y (h.2 y)⟩, fun y => ih y (h y)]
theorem Kept.orderly {p : Over L kem α} {P} (h : Kept p C b P) (T) : Orderly C b (Prod.fst <$> p.serve (keeps Oracles.dist) T) := by
  induction p generalizing C b T with
  | ret a => trivial
  | draw q g ih => exact fun y => ih y (h y) T
  | ask x g ih =>
    rcases x with x | z
    · cases x
      exacts [⟨h.1, fun y => ih y (h.2 y) T⟩, fun y => ih y (h.2 y) T, ⟨h.1, fun y => ih y (h.2 y) T⟩, fun y => ih y (h.2 y) T,
        ⟨h.1, fun y => ih y (h.2 y) T⟩]
    · simp only [Prog.serve, keeps]; split
      exacts [ih _ (h _) T, fun y => ih y (h y) _]
theorem kept_serve {h : (x : Q) → σ → Over L kem (R x × σ)} (Inv : σ → List (Seat L) → Bool → Prop)
    (step : ∀ x s C b, Inv s C b → Kept (h x s) C b fun r => Inv r.2) (p : Prog Q R α) :
    ∀ s C b, Inv s C b → Kept (p.serve h s) C b fun r => Inv r.2 := by
  induction p with
  | ret a => exact fun _ _ _ => id
  | draw q g ih => exact fun s C b i y => ih y s C b i
  | ask x g ih => exact fun s C b i => (step x s C b i).bind fun r => ih r.1 r.2
theorem kept_via {h : (x : Q) → Over L kem (R x)} {P : List (Seat L) → Bool → Prop} (step : ∀ x, Kept (h x) C b fun _ C' b' => C' = C ∧ b' = b)
    (i : P C b) (p : Prog Q R α) : Kept (p.via h) C b fun _ => P := by
  induction p with
  | ret a => exact i
  | draw q g ih => exact ih
  | ask x g ih => exact (step x).bind fun r _ _ ⟨u, v⟩ => u ▸ v ▸ ih r
theorem kept_oracles (z : Query kem.CT) : Kept (oracles (L := L) z) C b fun _ C' b' => C' = C ∧ b' = b := by
  rcases z with z | z; exacts [fun _ => ⟨rfl, rfl⟩, ⟨trivial, fun _ => ⟨rfl, rfl⟩⟩]
variable (F : Prims E L kem.CT) (S : Source) (test : Test E) (pass : Keys → Bool)
  (fin : Bytes × Sig → Players F → Prog Oracles Oracles.Ans β) (lost : β) (A : Adversary F S)
theorem kept_serving (h s ek mark) (u : s ∉ C) (x l) : Kept (serving F h s ek mark x l) C b fun _ C' _ => C' = C := by
  rcases x with z | x | x
  · exact fun _ => rfl
  · exact rfl
  · simp only [serving]; split_ifs
    · cases x <;> first | exact ⟨u, fun _ => rfl⟩ | exact ⟨trivial, fun _ => ⟨u, fun _ => rfl⟩⟩
    · exact rfl
theorem orderly_players (i) : Orderly [] false ((players F S test pass fin lost).run A i) := by
  let Bad (w : Log (scheme F)) (C : List (Seat L)) := ∀ s ∈ C, w.Corrupt s
  have add {w C} (e) (h : Bad w C) : Bad (w.add e) C := fun s u => List.mem_cons_of_mem _ (h s u)
  have fall {w C} (i) (h : Bad w C) : Bad (w.add (.corrupt i)) (i :: C) := List.forall_mem_cons.2 ⟨List.mem_cons_self, add _ h⟩
  let Inv : (players F S test pass fin lost).σ → List (Seat L) → Bool → Prop
    | .inl s, C, b => Bad s.2.log C ∧ b = false | .inr s, C, _ => Bad s.2.log C
  refine Kept.orderly (P := fun _ _ _ => True) (Kept.bind (P := fun y : _ × _ => Inv y.2) ?_ fun y C b u =>
    (kept_serve Inv ?_ _ _ C b u).bind ?_) _
  · exact Kept.bind (Kept.bind (kept_via (P := fun C b => C = [] ∧ b = false) (fun _ _ => ⟨rfl, rfl⟩) ⟨rfl, rfl⟩ _)
      (P' := fun _ C b => C = [] ∧ b = false) fun _ _ _ => id) fun _ _ _ ⟨u, v⟩ => ⟨u ▸ nofun, v⟩
  · rintro ((x | d) | c) (⟨_ | _, g⟩ | ⟨k, g⟩) C b u
    iterate 2
      refine Kept.bind (P := fun r C b => Bad r.2.log C ∧ b = false) ?_ fun _ _ _ => id
      rcases x with z | _ | i | _
      · exact (kept_oracles z).bind fun _ _ _ ⟨v, w⟩ => v ▸ w ▸ u
      · exact u
      · simp only [waiting]; split_ifs with h
        exacts [u, ⟨fun m => h (u.1 i m), fun _ => ⟨fall i u.1, u.2⟩⟩]
      · exact u
    · refine Kept.bind (P := fun r C _ => Bad r.2.log C) ?_ fun _ _ _ => id
      rcases x with z | ⟨i, run, x⟩ | i | _
      · exact (kept_oracles z).bind fun _ _ _ ⟨v, _⟩ => v ▸ u
      · simp only [playing]; split_ifs with h
        exacts [fun _ => (kept_serve (fun _ C' _ => C' = C) (fun x l _ _ e => e ▸ kept_serving F _ _ _ _ (fun m => h.1 (u i (e ▸ m))) x l)
          _ _ C b rfl).bind fun _ _ _ e => e ▸ add _ u, u]
      · simp only [playing]; split_ifs with h
        exacts [u, ⟨fun m => h (u i m), fun _ => (kept_via (P := fun C' _ => C' = i :: C) kept_oracles rfl _).bind fun _ _ _ e => e ▸ fall i u⟩]
      · exact u
    exacts [u, ⟨by simp [Allowed, u.2], fun _ => u.1⟩, u, fun _ => u, u, u]
  · rintro ⟨f, _ | ⟨_ | _, g⟩⟩ C b -
    exacts [trivial, trivial, kept_via (P := fun _ _ => True) (fun _ _ => ⟨rfl, rfl⟩) trivial _]

/-! ## The last step -/
/-- A program on private oracles, whose result is not read. -/
theorem silent {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) : ∀ T,
    ((fun _ => ()) <$> (p.via fun z => (call (Sum.inr z) : Prog (Q ⊕ Z) (Two R V) _)).serve (keeps ν) T).Same (pure ()) := by
  induction p with
  | ret a => exact fun _ => .refl _
  | draw q g ih => exact fun T => (Prog.Same.right (sample q) fun y => ih y T).trans (.sample_const _ _)
  | ask z g ih =>
    intro T
    show ((fun _ => ()) <$> (keeps ν (.inr z) T >>= _)).Same _
    simp only [keeps]; split
    exacts [ih _ T, (Prog.Same.right (sample (ν z)) fun y => ih y _).trans (.sample_const _ _)]
section
variable {I Z Q' : Type} {V : Z → Type} {R' : Q' → Type} (ν : (z : Z) → PMF (V z)) (first : Prog (Q ⊕ Z) (Two R V) (I × σ))
  (host : (x : Q') → σ → Prog (Q ⊕ Z) (Two R V) (R' x × σ))
/-- A silent last step may go, and the host may be read through a map of states. -/
theorem same_end {H : (x : Q') → σ → Prog (Q ⊕ Z) (Two R V) (R' x × σ)} (f : σ → σ)
    (e : ∀ x s, (fun r => (r.1, f r.2)) <$> host x s = H x (f s)) (last : α → σ → Prog (Q ⊕ Z) (Two R V) β)
    (quiet : ∀ a s T, ((fun _ => ()) <$> (last a s).serve (keeps ν) T).Same (pure ())) (B : I → Prog Q' R' α) :
    ((fun _ => ()) <$> aside ν (first >>= fun y => (B y.1).serve host y.2 >>= fun r => last r.1 r.2)).Same
      ((fun _ => ()) <$> aside ν (first >>= fun y => (B y.1).serve H (f y.2))) := by
  simp only [← serve_abs f e, aside, serve_seq, serve_map, _root_.map_bind, Functor.map_map]
  refine .right _ fun y => ?_
  rw [← bind_pure_comp (fun _ => ()) (Prog.serve _ _ _)]
  exact .right _ fun _ => quiet _ _ _
/-- A layer that does not read the caller's output. -/
theorem same_unread (last : σ → Prog (Q ⊕ Z) (Two R V) β) {B : I → Prog Q' R' α} {B' : I → Prog Q' R' Unit}
    (e : ∀ i, ((fun _ => ()) <$> B i).Same (B' i)) : (aside ν (first >>= fun y => (B y.1).serve host y.2 >>= fun r => last r.2)).Same
      (aside ν (first >>= fun y => (B' y.1).serve host y.2 >>= fun r => last r.2)) := by
  refine .map (.serve (.right first fun u => .trans (.of_eq ?_) (.left ((e u.1).serve host u.2) _)) _ _) _
  rw [serve_map, bind_map_left]
end
/-- The state with no record and no test of the change. -/
def plain : Bool × Waiting F ⊕ Bool × Players F → Bool × Waiting F ⊕ Bool × Players F := Sum.map id fun s => (true, { s.2 with record := [] })
theorem plain_playing (k x g) : (fun r => (r.1, plain F (.inr (k, r.2)))) <$> playing F test x g =
    (fun r => (r.1, plain F (.inr (true, r.2)))) <$> playing F (fun _ _ _ _ _ => True) x { g with record := [] } := by
  rcases x with z | ⟨i, run, x⟩ | i | _ <;> simp only [playing]
  · exact (Functor.map_map ..).trans (Eq.symm (Functor.map_map ..))
  · split_ifs <;> simp only [_root_.map_bind, map_pure, plain, Sum.map_inr]
  · split_ifs <;> simp only [_root_.map_bind, map_pure, Functor.map_map, plain, Sum.map_inr]
  · rfl
theorem same_players (i) : ((fun _ => ()) <$> (players F S test pass fin lost).run A i).Same (caller F S A i) := by
  let P := players F S (fun _ _ _ _ _ => True) (fun _ => true) (fun _ _ => pure ()) ()
  have all {β} (test pass fin) (lost : β) := same_end Oracles.dist (P.first i) (players F S test pass fin lost).host
    (H := fun x s => (fun r => (r.1, plain F r.2)) <$> P.host x s) (plain F) (fun x s => by
      rcases x with (x | d) | c <;> rcases s with ⟨_ | _, g⟩ | ⟨k, g⟩ <;> try rfl
      exact (Functor.map_map ..).trans ((plain_playing F test k x g).trans (Eq.symm (Functor.map_map ..))))
    (players F S test pass fin lost).last (by rintro f (_ | ⟨_ | _, g⟩) T; exacts [.refl _, .refl _, silent _ _ T]) A
  exact (all test pass fin lost).trans ((all _ _ _ ()).symm.trans (.of_eq (id_map _)))
theorem cca_same {D D' : kem.EK × kem.CT × Key → Prog kem.CT (fun _ => Option Key) Bool} (e : ∀ y, (D y).Same (D' y)) : kem.cca D = kem.cca D' := by
  have (b : Bool) := Prog.Same.fixed_eq (V := Nothing) (.right (sample kem.keygen) fun k => .right (sample (unif Key)) fun c =>
    .right (sample (unif Key)) fun u => (e (k.1, (kem.encaps k.1 c).1, if b then (kem.encaps k.1 c).2 else u)).via fun d =>
      pure (if d = (kem.encaps k.1 c).1 then none else some (kem.decaps k.2 d))) fun _ => ()
  exact congrArg₂ (fun p p' : PMF Bool => (p true).toReal - (p' true).toReal) (this true) (this false)
theorem kemTerms_players (δ γ n) : kemTerms F ((players F S test pass fin lost).run A) δ γ n = advKem F A δ γ n :=
  congrArg (· + _) (sum_congr rfl fun s _ => sum_congr rfl fun j _ => congrArg (|·| + δ + _) (cca_same fun y =>
    let T := toCca (α := Unit) F s j; same_unread T.ν (T.first y) T.host (T.last ()) (same_players F S test pass fin lost A)))
end Graupel.Reshare.Moves.Count
