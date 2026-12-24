import Refine.SeedEngineFirm.Proof.Honest.Hands.Wires
/-! # The books of holders while rows are made -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Hold
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Prove (Rows Grid Star Book Six)
open Account Refine.SeedEngineFirm.Proof Refine.SeedEngineFirm.Proof.Sheet
variable {ι α β R : Type} [CommRing R] {A : ℕ} {B : Plan} {y : Book}

/-! ## One book -/
/-- The rules on a book but for its size. -/
structure Good (y : Book) : Prop where
  rows : Fine y.k ∧ Fine y.f ∧ Fine y.p ∧ Fine y.a ∧ Fine y.b ∧ Fine y.g
  closed : y.Closed
  stars : ∀ s ∈ y.stars, Degree s.m ∧ 0 < s.lin.length ∧ (∀ r ∈ s.rights, 0 < r.length ∧ 256 ∣ r.length) ∧
    ∀ a ∈ s.lefts, a.1 + 256 ≤ s.m * s.lin.length ∧ a.2.1 < s.rights.length ∧ a.2.2.length = (s.rights.getD a.2.1 []).length
  grids : ∀ g ∈ y.grids, g.Ok y.shorts
  spent : ∀ a ∈ y.spent, a.1 < y.p.lin.length ∧ a.2.1 < y.shorts
theorem Good.of (h : y.Ok) (c : y.Closed) : Good y :=
  let ⟨a, b, d, e, f, g⟩ := h.rows
  ⟨⟨fine a, fine b, fine d, fine e, fine f, fine g⟩, c, fun s m => let k := h.parts.1 s m; ⟨k.1, k.2.1, k.2.2.2⟩, h.parts.2.1, h.parts.2.2⟩
theorem Good.ok (h : Good y) (n : entries y < 2 ^ 30) : y.Ok := by
  have lt {k} (le : k ≤ entries y) : k < cap := by rw [cap_eq]; omega
  obtain ⟨a, b, d, e, f, g⟩ := h.rows
  refine ⟨⟨a.ok (lt (shelfK.count y y.k).2), b.ok (lt (shelfF.count y y.f).2), d.ok (lt (shelfP.count y y.p).2), e.ok (lt ((shelfA 2).count y y.a).2),
    f.ok (lt (shelfB.count y y.b).2), g.ok (lt (shelfG.count y y.g).2)⟩, ⟨fun s m => ?_, h.grids, h.spent⟩, lt le_rfl⟩
  obtain ⟨k1, k2, k3, k4⟩ := h.stars s m
  refine ⟨k1, k2, lt (le_trans ?_ ((List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := fun s : Star => (s.lefts.map (·.2.2.length)).sum) m)).trans
    (Nat.le_add_left ..))), k3, k4⟩
  simpa using List.card_nsmul_le_sum (s.lefts.map (·.2.2.length)) 1 fun n hn => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
    obtain ⟨-, a1, a2⟩ := k4 a ha
    rw [a2, List.getD_eq_getElem _ _ a1]
    exact (k3 _ (List.getElem_mem a1)).1
theorem grid_more {g : Grid} {n n' : ℕ} (h : g.Ok n) (le : n ≤ n') : g.Ok n' :=
  let ⟨a, b, c, d, e, f, k, k'⟩ := h; ⟨a, b, c, d, e, f, fun u m => (k u m).trans le, fun u m => (k' u m).trans le⟩

/-! ## All holders -/
/-- Whole values of a ring fit. -/
def Whole (A : ℕ) (B : Plan) (ring : Ring) (v : In A → Vec) : Prop := (∀ i, At B A (pointE (deg B)) fun l => (v l).ks.getD i 0) ∧
  (∀ i, At B A (inF <| pointQ ·) fun l => (v l).fs.getD i 0) ∧ (∀ i, At B A (inP <| pointS ·) fun l => (v l).ts.getD i 0) ∧
  (ring = .L 17#usize → ∀ i, At B A (pointZ (deg B) 17) fun l => ((v l).ls 17).getD i 0)
theorem whole_none (ring : Ring) : Whole A B ring fun _ => .none :=
  ⟨fun _ => (lin_curve ..).zero, fun _ => (lin_curve ..).zero, fun _ => (lin_curve ..).zero, fun _ _ => (lin_curve ..).zero⟩
theorem whole_weighed (h : Valid B.terms) {ring : Ring} (hr : Commits ring) {n} {w : ℕ → Vec} (lie : Lie B.terms (unitRing (classOf ring)) n A w)
    (has : ∀ l, (w l).Has (unitRing (classOf ring)) n) (c U j : ℕ) : Whole A B ring fun l => weighedWord B.terms ring c U j (w l) := by
  have k (i : ℕ) := weighed_lie h hr lie (fun l _ => has l) c U j (i + 1)
  have z {R : Type} [CommRing R] {x : ℕ → R} (i : ℕ) : At B A x fun _ => ([] : List R).getD i 0 := (lin_curve ..).zero
  rcases hr with rfl | rfl | rfl | ⟨n, rfl, -⟩
  · exact ⟨fun i => onCurve_iff.1 (k i) i (by omega), z, z, nofun⟩
  · exact ⟨z, fun i => onCurve_iff.1 (k i) i (by omega), z, nofun⟩
  · exact ⟨z, z, fun i => onCurve_iff.1 (k i) i (by omega), nofun⟩
  · exact ⟨z, z, z, by rintro ⟨⟩ i; exact onCurve_iff.1 (k i) i (by omega)⟩
/-- The books fit and keep their rules, and the whole values that wait fit. -/
structure Inv (A : ℕ) (B : Plan) (tests : List Test) (w : In A → Making) : Prop where
  book : BookIn (At B A pointS) (curves B.terms A) (w · |>.book)
  same : ∃ n I, ∀ l, (w l).book.shorts = n ∧ (w l).inner = I
  good : ∀ l, Good (w l).book ∧ ∀ a ∈ (w l).inner, a.2 + a.1.rows.val * a.1.cols.val * a.1.outer.val ≤ (w l).book.shorts
  rest : ∀ p, Whole A B (step B p).ring (w · |>.rest p)
  ends : ∀ i : ℕ, Whole A B tests[i]!.ring fun l => (w l).ends[i]!
section
variable {tests : List Test} {w : In A → Making} (h : Inv A B tests w)
include h
theorem Inv.k {u : In A → Rows K} (hu : RowsIn (curves B.terms A).k u) (l : ∀ l, Longer (w l).book.k (u l) ∧ (u l).Closed) :
    Inv A B tests fun l => { w l with book.k := u l } :=
  ⟨⟨⟨hu, h.book.rows.2⟩, h.book.stars, h.book.grids, h.book.spent⟩, h.same, fun i => let g := (h.good i).1
    ⟨⟨⟨(l i).1.1 g.rows.1, g.rows.2⟩, ⟨(l i).2, g.closed.2⟩, g.stars, g.grids, g.spent⟩, (h.good i).2⟩, h.rest, h.ends⟩
theorem Inv.f {u : In A → Rows F} (hu : RowsIn (curves B.terms A).f u) (l : ∀ l, Longer (w l).book.f (u l) ∧ (u l).Closed) :
    Inv A B tests fun l => { w l with book.f := u l } :=
  ⟨⟨⟨h.book.rows.1, hu, h.book.rows.2.2⟩, h.book.stars, h.book.grids, h.book.spent⟩, h.same, fun i => let g := (h.good i).1
    ⟨⟨⟨g.rows.1, (l i).1.1 g.rows.2.1, g.rows.2.2⟩, ⟨g.closed.1, (l i).2, g.closed.2.2⟩, g.stars, g.grids, g.spent⟩, (h.good i).2⟩, h.rest, h.ends⟩
theorem Inv.p {u : In A → Rows P26} (hu : RowsIn (curves B.terms A).p u) (l : ∀ l, Longer (w l).book.p (u l) ∧ (u l).Closed)
    (more : List (ℕ × ℕ × Fs)) (hm : ∀ l, ∀ a ∈ more, a.1 < (u l).lin.length ∧ a.2.1 < (w l).book.shorts) :
    Inv A B tests fun l => { w l with book.p := u l, book.spent := (w l).book.spent ++ more } :=
  ⟨⟨⟨h.book.rows.1, h.book.rows.2.1, hu, h.book.rows.2.2.2⟩, h.book.stars, h.book.grids, let ⟨s, e⟩ := h.book.spent; ⟨s ++ more, fun i => by rw [← e i]⟩⟩,
    h.same, fun i => let g := (h.good i).1
    ⟨⟨⟨g.rows.1, g.rows.2.1, (l i).1.1 g.rows.2.2.1, g.rows.2.2.2⟩, ⟨g.closed.1, g.closed.2.1, (l i).2, g.closed.2.2.2⟩, g.stars, g.grids,
      List.forall_mem_append.2 ⟨fun a m => ⟨(g.spent a m).1.trans_le (l i).1.2.1, (g.spent a m).2⟩, hm i⟩⟩, (h.good i).2⟩, h.rest, h.ends⟩
theorem Inv.a {u : In A → Rows (Lam 17)} (hu : RowsIn (curves B.terms A).a u) (l : ∀ l, Longer (w l).book.a (u l) ∧ (u l).Closed) :
    Inv A B tests fun l => { w l with book.a := u l } :=
  ⟨⟨⟨h.book.rows.1, h.book.rows.2.1, h.book.rows.2.2.1, hu, h.book.rows.2.2.2.2⟩, h.book.stars, h.book.grids, h.book.spent⟩, h.same,
    fun i => let g := (h.good i).1
    ⟨⟨⟨g.rows.1, g.rows.2.1, g.rows.2.2.1, (l i).1.1 g.rows.2.2.2.1, g.rows.2.2.2.2⟩,
      ⟨g.closed.1, g.closed.2.1, g.closed.2.2.1, (l i).2, g.closed.2.2.2.2⟩, g.stars, g.grids, g.spent⟩, (h.good i).2⟩, h.rest, h.ends⟩
/-- A grid, with n more inputs for the dots in I. -/
theorem Inv.grid {g : In A → Grid} (hg : GridIn (At B A pointS) g) (n : ℕ) (I : ℕ → List (Dot × ℕ)) (ok : ∀ l, (g l).Ok ((w l).book.shorts + n))
    (hI : ∀ s, ∀ a ∈ I s, a.2 + a.1.rows.val * a.1.cols.val * a.1.outer.val ≤ s + n) : Inv A B tests fun l =>
      { w l with book.grids := (w l).book.grids ++ [g l], book.shorts := (w l).book.shorts + n, inner := (w l).inner ++ I (w l).book.shorts } :=
  ⟨⟨h.book.rows, h.book.stars, h.book.grids.append (.cons hg .nil), h.book.spent⟩,
    let ⟨s, J, e⟩ := h.same; ⟨s + n, J ++ I s, fun i => by simp only [(e i).1, (e i).2, and_self]⟩, fun i => let k := (h.good i).1
    ⟨⟨k.rows, k.closed, k.stars, List.forall_mem_append.2 ⟨fun a m => grid_more (k.grids a m) (Nat.le_add_right ..), by simpa using ok i⟩,
      fun a m => ⟨(k.spent a m).1, (k.spent a m).2.trans_le (Nat.le_add_right ..)⟩⟩,
      List.forall_mem_append.2 ⟨fun a m => ((h.good i).2 a m).trans (Nat.le_add_right ..), hI _⟩⟩, h.rest, h.ends⟩
end

/-! ## Steps -/
theorem ok_bind {m : ι → Rowing α} {f : ι → α → Rowing β} {w w' : ι → Making} {b : ι → β} (e : ∀ l, (m l >>= f l) (w l) = some (.ok (b l), w' l)) :
    ∃ a : ι → α, ∃ u : ι → Making, (∀ l, m l (w l) = some (.ok (a l), u l)) ∧ ∀ l, f l (a l) (u l) = some (.ok (b l), w' l) := by
  have k (l : ι) : ∃ a u, m l (w l) = some (.ok a, u) ∧ f l a u = some (.ok (b l), w' l) := by
    obtain ⟨_, _, -, k⟩ | k := Run.then_some (e l)
    · cases k
    · exact k
  choose a u h1 h2 using k
  exact ⟨a, u, h1, h2⟩
/-- The steps m keep I, where none refuses. -/
def Keeps (I : (ι → Making) → Prop) (m : ι → Rowing Unit) : Prop := ∀ w w', I w → (∀ l, m l (w l) = some (.ok (), w' l)) → I w'
variable {I : (ι → Making) → Prop}
theorem Keeps.seq {m n : ι → Rowing Unit} (h : Keeps I m) (h' : Keeps I n) : Keeps I fun l => m l >>= fun _ => n l := fun w w' k e =>
  let ⟨_, u, e1, e2⟩ := ok_bind (b := fun _ => ()) e; h' u w' (h w u k e1) e2
theorem Keeps.forM (L : List α) {f : ι → α → Rowing Unit} (h : ∀ a ∈ L, Keeps I (f · a)) : Keeps I fun l => L.forM (f l) := by
  induction L with
  | nil => exact fun w w' k e => (funext fun l => (Prod.mk.inj (Option.some.inj (e l))).2 : w = w') ▸ k
  | cons a L ih => exact (h a (by simp)).seq (ih fun b m => h b (by simp [m]))
/-- The steps m keep I, give one result, which has Q, and take no input back. -/
def Yields (I : (ι → Making) → Prop) (m : ι → Rowing α) (Q : α → ℕ → Prop) : Prop := ∀ w (a : ι → α) w', I w → (∀ l, m l (w l) = some (.ok (a l), w' l)) →
  I w' ∧ (∀ l, (w l).book.shorts ≤ (w' l).book.shorts) ∧ ∃ c, ∀ l, a l = c ∧ Q c (w' l).book.shorts
theorem Yields.mapM (L : List α) {f : ι → α → Rowing β} {Q : α → β → ℕ → Prop} (mono : ∀ a b n n', Q a b n → n ≤ n' → Q a b n')
    (h : ∀ a ∈ L, Yields I (f · a) (Q a)) : Yields I (fun l => L.mapM (f l)) fun c n => ∀ b ∈ c, ∃ a ∈ L, Q a b n := by
  induction L with
  | nil =>
    intro w a w' k e
    have e (l) := Prod.mk.inj (Option.some.inj (e l))
    exact ⟨(funext fun l => (e l).2 : w = w') ▸ k, fun l => (e l).2 ▸ le_rfl, [], fun l => ⟨(Except.ok.inj (e l).1).symm, nofun⟩⟩
  | cons a L ih =>
    intro w r w' k e
    simp only [List.mapM_cons] at e
    obtain ⟨b, u, e1, e⟩ := ok_bind e
    obtain ⟨c, v, e2, e⟩ := ok_bind e
    have e (l) := Prod.mk.inj (Option.some.inj (e l))
    obtain rfl : v = w' := funext fun l => (e l).2
    obtain ⟨k1, m1, b', q1⟩ := h a (by simp) w b u k e1
    obtain ⟨k2, m2, c', q2⟩ := ih (fun b m => h b (by simp [m])) u c v k1 e2
    refine ⟨k2, fun l => (m1 l).trans (m2 l), b' :: c', fun l => ⟨by rw [← Except.ok.inj (e l).1, (q1 l).1, (q2 l).1], List.forall_mem_cons.2
      ⟨⟨a, by simp, mono _ _ _ _ (q1 l).2 (m2 l)⟩, fun x m => let ⟨y, my, q⟩ := (q2 l).2 x m; ⟨y, by simp [my], q⟩⟩⟩⟩

end Refine.SeedEngineFirm.Honest.Hold
