import RobustTables.Proof.Joined.Game.Ports

/-! # What the proofs on single calls share -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding law_byFun gives_fixed law_foldlM foldl_masks)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g g' : Fns J C} {N N' : Note J C} {t : PairKeys X}

theorem left_deed {x : J.Deed C} (hx : ∀ y, x ≠ .move y) (s : J.Inside C) (K : Records J) (O : J.Oath C) (u) : left U w Q key g (.inr x) ((s, K, O), u) =
    (lawWith (tower extra (byFun g)) (deed U (truePorts w.1 w.2 key s) (boardOf s K) O False x) u).map fun r => (r.1.1, (s, K, r.1.2), r.2) := by
  have e : host U w.1 w.2 Q key (.inr x) (s, K, O) = (fun r => (r.1, s, K, r.2)) <$> deed U (truePorts w.1 w.2 key s) (boardOf s K) O False x := by
    cases x with
    | move y => exact (hx y rfl).elim
    | _ => rfl
  rw [left, under, e, lawWith_map, PMF.map_comp]; rfl
theorem right_deed {x : J.Deed C} (hx : ∀ y, x ≠ .move y) (s : J.Board × Set Item × Prop) (O : J.Oath C) (u) : right U w Q key g (.inr x) ((s, O), u) =
    (lawWith (tower (own (V := Extra.Val)) (inner U w Q key g)) (deed U (falsePorts s.1) s.1 O True x) u).map fun r => (r.1.1, (s, r.1.2), r.2) := by
  have e : feigned U (.inr x) (s, O) = (fun r => (r.1, s, r.2)) <$> deed U (falsePorts s.1) s.1 O True x := by
    cases x with
    | move y => exact (hx y rfl).elim
    | _ => rfl
  rw [right, under, e, lawWith_map, PMF.map_comp]; rfl
/-- The further oracles of the simulator, but for pads. -/
theorem false_more (B : J.Board) {z : J.More C} (h : ∀ l e k, z ≠ .pad l e k) (N s) :
    lawWith (inner U w Q key g) ((falsePorts B).extra (.inl z)) (N, s, ()) = .pure (more g z, noted z (more g z) N, s, ()) := by
  cases z with
  | pad l e k => exact (h l e k rfl).elim
  | _ => exact inner_more U w Q key g N s _
theorem true_prove (k : Linked g g') (L b j st S h) : lawWith (tower extra (byFun g)) (act (.prove j st S h)) (L, b, ()) =
    (talked (fun r u e => more g' (.step r u e)) S st).map fun m => (m, proved L j st S h m, b, ()) :=
  tower_prove _ _ L b () (fun r u e => true_more k (z := .step r u e) (fun _ _ _ => nofun) ()) ..
theorem false_prove (L b N s j st S h) : lawWith (tower (own (V := Extra.Val)) (inner U w Q key g)) (act (.prove j st S h)) (L, b, N, s, ()) =
    (talked (fun r u e => more g (.step r u e)) S st).map fun m => (m, proved L j st S h m, b, N, s, ()) :=
  tower_prove _ _ L b _ (fun r u e => inner_more U w Q key g N s (.step r u e)) ..

/-! ## The record grows -/
theorem subset_noted (z : J.More C) (v) (N : Note J C) : N ⊆ noted z v N := by
  cases z <;> first | exact List.subset_cons_self .. | exact List.Subset.refl _
theorem Clash.mono {D : Type} {f : (z : J.More C) × z.Val → Option D} (h : Clash f N) (m : N ⊆ N') : Clash f N' :=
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
theorem Stays.refl (a : All X) (s : J.Inside C) : Stays w key a s s := fun _ _ h => ⟨h, fun _ _ => rfl⟩
theorem Books.grow {s s' : J.Inside C} {O L b} (h : Books U w key g s O L b N) (m : N ⊆ N') (k : Stays w key (low g) s s') : Books U w key g s' O L b N' where
  fair := h.fair
  shown := h.shown
  signed j x e := (h.signed j x e).imp
    (fun ⟨src, runs, st, S, t, u, a, b, c, d, f⟩ => ⟨src, runs, st, S, t, u, a, m b, c, (k src runs d).1, by rw [(k src runs d).2]; exact f⟩)
    fun ⟨l, d, a, b⟩ => ⟨l, d, a, m b⟩
  proved j st e := let ⟨c, a, b, d⟩ := h.proved j st e; ⟨c, a, m b, d⟩
  first j sm y e := let ⟨z, u, a, b, c, d, f, v⟩ := h.first j sm y e; ⟨z, u, a, m b, c, d, (k _ _ f).1, by rw [(k _ _ f).2]; exact v⟩
/-- The record of calls grows, and all else stays. -/
theorem Tied.note {l : Left J C} {u O L b s} (h : Tied U w key g l ((u, O), L, b, N, s, ())) (m : N ⊆ N') : Tied U w key g l ((u, O), L, b, N', s, ()) :=
  ⟨h.state, h.records, h.oath, h.said, h.book, h.tracks, h.kept, h.books.grow m (.refl _ _)⟩
/-- Both games test one record of names and offers. -/
theorem stands_congr {u : J.Board × Set Item × Prop} {s : J.Inside C} (h : Tracks u s) (K src runs) :
    u.1.Stands src runs = (boardOf (wiped s) K).Stands src runs := by
  have e : u.1.front.names = s.1.1.1.names := h.1.1
  simp only [Board.Stands, Sworn.stands_congr e, h.2.1, h.2.2]
  rfl
theorem named_of {s : J.Inside C} {K src runs} (h : (boardOf (wiped s) K).Stands src runs) : Named s src runs :=
  ⟨⟨h.1.1, h.1.2.1⟩, h.2.1, fun b hb e => h.2.2 b hb (by show Option.map _ (s.1.2.1.offers b) = none; rw [e]; rfl)⟩

end RobustTables.Knitting
