import RobustTables.Proof.Sworn.Ports

/-! # What the proofs on single calls share -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g g' : Fns Y C} {N N' : Note Y C} {t : PairKeys X}

theorem left_deed {x : Y.Deed C} (hx : ∀ y, x ≠ .move y) (s : X.State) (O : Y.Oath C) (u) : left C' Q key g (.inr x) ((s, O), u) =
    (lawWith (tower extra (byFun g)) (deed C' (truePorts key s) s.1 O False x) u).map fun r => (r.1.1, (s, r.1.2), r.2) := by
  have e : host C' Q key (.inr x) (s, O) = (fun r => (r.1, s, r.2)) <$> deed C' (truePorts key s) s.1 O False x := by
    cases x with
    | move y => exact (hx y rfl).elim
    | _ => rfl
  rw [left, under, e, lawWith_map, PMF.map_comp]; rfl
theorem right_deed {x : Y.Deed C} (hx : ∀ y, x ≠ .move y) (s : X.Front × Set Item × Prop) (O : Y.Oath C) (u) : right C' Q key g (.inr x) ((s, O), u) =
    (lawWith (tower (own (V := Extra.Val)) (inner C' Q key g)) (deed C' (falsePorts s.1) s.1 O True x) u).map fun r => (r.1.1, (s, r.1.2), r.2) := by
  have e : feigned' C' (.inr x) (s, O) = (fun r => (r.1, s, r.2)) <$> deed C' (falsePorts s.1) s.1 O True x := by
    cases x with
    | move y => exact (hx y rfl).elim
    | _ => rfl
  rw [right, under, e, lawWith_map, PMF.map_comp]; rfl
/-- The further oracles of the simulator, but for pads. -/
theorem false_more (F : X.Front) {z : Y.More C} (h : ∀ l e k, z ≠ .pad l e k) (N s) :
    lawWith (inner C' Q key g) ((falsePorts F).extra (.inl z)) (N, s, ()) = .pure (more g z, noted z (more g z) N, s, ()) := by
  cases z with
  | pad l e k => exact (h l e k rfl).elim
  | _ => exact inner_more C' Q key g N s _
theorem true_prove (k : Linked g g') (L b j st S h) : lawWith (tower extra (byFun g)) (act (.prove j st S h)) (L, b, ()) =
    (talked (fun r u e => more g' (.step r u e)) S st).map fun m => (m, proved L j st S h m, b, ()) :=
  tower_prove _ _ L b () (fun r u e => true_more k (z := .step r u e) (fun _ _ _ => nofun) ()) ..
theorem false_prove (L b N s j st S h) : lawWith (tower (own (V := Extra.Val)) (inner C' Q key g)) (act (.prove j st S h)) (L, b, N, s, ()) =
    (talked (fun r u e => more g (.step r u e)) S st).map fun m => (m, proved L j st S h m, b, N, s, ()) :=
  tower_prove _ _ L b _ (fun r u e => inner_more C' Q key g N s (.step r u e)) ..

/-! ## The record grows -/
theorem subset_noted (z : Y.More C) (v) (N : Note Y C) : N ⊆ noted z v N := by
  cases z <;> first | exact List.subset_cons_self .. | exact List.Subset.refl _
theorem Clash.mono {D : Type} {f : (z : Y.More C) × z.Val → Option D} (h : Clash f N) (m : N ⊆ N') : Clash f N' :=
  let ⟨x, a, y, b, c⟩ := h; ⟨x, m a, y, m b, c⟩
theorem Bad.mono (h : Bad t N) (m : N ⊆ N') : Bad t N' :=
  h.imp (·.mono m) (Or.imp (·.mono m) fun ⟨l, e, v, a, b⟩ => ⟨l, e, v, m a, b⟩)
theorem name_inj (h : ¬ Bad t N) {j c j' c'} (a : Asked g N (.name j c)) (b : Asked g N (.name j' c')) (e : more g (.name j c) = more g (.name j' c')) :
    j = j' ∧ c = c' := by
  by_contra z
  exact h (.inl ⟨_, a, _, b, fun u => z (by cases u; exact ⟨rfl, rfl⟩), nofun, congrArg some e⟩)
theorem sketch_inj (h : ¬ Bad t N) {e d e' d'} (a : Asked g N (.sketch e d)) (b : Asked g N (.sketch e' d')) (u : more g (.sketch e d) = more g (.sketch e' d')) :
    e = e' ∧ d = d' := by
  by_contra z
  exact h (.inl ⟨_, a, _, b, fun u => z (by cases u; exact ⟨rfl, rfl⟩), nofun, congrArg some u⟩)
theorem summary_inj (h : ¬ Bad t N) {z z'} (a : Asked g N (.summary z)) (b : Asked g N (.summary z')) (u : more g (.summary z) = more g (.summary z')) : z = z' := by
  by_contra c
  exact h (.inr (.inl ⟨_, a, _, b, fun u => c (by cases u; rfl), nofun, congrArg some u⟩))
theorem Stays.refl (a : All X) (s : X.State) : Stays key a s s := fun _ h => ⟨h, fun _ _ => rfl⟩
theorem Books.grow {s s' : X.State} {O L b} (h : Books C' key g s O L b N) (m : N ⊆ N') (k : Stays key (low g) s s') : Books C' key g s' O L b N' where
  fair := h.fair
  shown := h.shown
  signed j x e := (h.signed j x e).imp
    (fun ⟨src, st, S, t, u, a, b, c, d, f⟩ => ⟨src, st, S, t, u, a, m b, c, (k src d).1, by rw [(k src d).2]; exact f⟩) fun ⟨l, d, a, b⟩ => ⟨l, d, a, m b⟩
  proved j st e := let ⟨c, a, b, d⟩ := h.proved j st e; ⟨c, a, m b, d⟩
  first j sm y e := let ⟨z, u, a, b, c, d, f, w⟩ := h.first j sm y e; ⟨z, u, a, m b, c, d, (k _ f).1, by rw [(k _ f).2]; exact w⟩
/-- The record of calls grows, and all else stays. -/
theorem Tied.note {l : Left Y C} {u O L b s} (h : Tied C' key g l ((u, O), L, b, N, s, ())) (m : N ⊆ N') : Tied C' key g l ((u, O), L, b, N', s, ()) :=
  ⟨h.state, h.oath, h.said, h.book, h.tracks, h.kept, h.books.grow m (.refl _ _)⟩
theorem told_unsign (s : X.State) (j c) : Told (unsign s) j c = Told s j c := by cases c <;> rfl
theorem stands_congr {F F' : X.Front} (e : F'.names = F.names) (src) : Y.Stands F' src = Y.Stands F src := by simp only [Stands, e]

end RobustTables.Sworn
