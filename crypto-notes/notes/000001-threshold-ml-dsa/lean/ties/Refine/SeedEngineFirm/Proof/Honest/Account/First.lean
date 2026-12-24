import Refine.SeedEngineFirm.Proof.Honest.Account.Linear
/-! # The first claims -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Account
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Rows Grid Star Book Six overTwo)
variable {ι R : Type} [CommRing R] {β γ δ : Type → Type}

/-- Ring by ring: a map, a claim, and a family. -/
def two (f : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → γ R → δ R) (x : Six β) (y : Six γ) : Six δ :=
  ⟨f checkK 0 x.k y.k, f checkF 1 x.f y.f, f checkP 2 x.p y.p, f (overTwo 17).toChecks 3 x.a y.a, f (overTwo 22).toChecks 4 x.b y.b, f checkLarge 5 x.g y.g⟩
def Both (f : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → γ R → Prop) (x : Six β) (y : Six γ) : Prop :=
  f checkK 0 x.k y.k ∧ f checkF 1 x.f y.f ∧ f checkP 2 x.p y.p ∧ f (overTwo 17).toChecks 3 x.a y.a ∧ f (overTwo 22).toChecks 4 x.b y.b ∧
    f checkLarge 5 x.g y.g
def fam (c : ι → Six β) : Six fun R => ι → β R := ⟨(c · |>.k), (c · |>.f), (c · |>.p), (c · |>.a), (c · |>.b), (c · |>.g)⟩
def rowsOf (y : Book) : Six Rows := ⟨y.k, y.f, y.p, y.a, y.b, y.g⟩

/-- The weights of the rows, of the grids and of the stars. -/
structure Wts where
  rows : Six List
  grids : List (List P26)
  stars : List (List (Lam 17))
/-- The claims before x₀, and the first claims. -/
def bare (y : Book) (w : Wts) : Six Check.Parts := ⟨y.k.weigh w.rows.k, y.f.weigh w.rows.f,
  (y.grids.zip w.grids).foldl (fun p a => a.1.weigh a.2 p) (y.p.weigh w.rows.p),
  (y.stars.zip w.stars).foldl (fun p a => a.1.weigh a.2 p) (y.a.weigh w.rows.a), y.b.weigh w.rows.b, y.g.weigh w.rows.g⟩
def first (y : Book) (w : Wts) (x : Six List) : Six Check.Parts := two (fun _ _ p x => Book.ended p x) (bare y w) x

/-- Families modulo p and in each ring, closed under sums and factors. -/
structure Mods (S : (ι → Fs) → Prop) (M : Six fun R => (ι → R) → Prop) : Prop where
  short : Lin S
  six : Both (fun _ _ M _ => Lin M) M M
  up : ∀ a, S a → M.p fun l => inP (a l)
/-- Books of one form with entries in these families. -/
structure BookIn (S : (ι → Fs) → Prop) (M : Six fun R => (ι → R) → Prop) (y : ι → Book) : Prop where
  rows : Both (fun _ _ M r => RowsIn M r) M (fam fun l => rowsOf (y l))
  stars : Each (StarIn M.a) (y · |>.stars)
  grids : Each (GridIn S) (y · |>.grids)
  spent : ∃ u, ∀ l, (y l).spent = u
variable [Nonempty ι] {S : (ι → Fs) → Prop} {M : Six fun R => (ι → R) → Prop} {y : ι → Book} (h : BookIn S M y) (L : Mods S M)
include h L
theorem BookIn.enter {s : ι → List Fs} (hs : Each S s) {e : ι → Six List} {n : ℕ → ℕ}
    (hn : ∀ l, Both (fun _ i r _ => r.inputs.length ≤ n i) (rowsOf (y l)) (rowsOf (y l)))
    (he : Both (fun _ i M e => ∀ k < n i, M fun l => (e l).getD k 0) M (fam e)) : BookIn S M fun l => (y l).enter (s l) (e l) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.rows
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := L.six
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := he
  obtain ⟨u, hu⟩ := h.spent
  refine ⟨⟨a1.enter b1 (fun l => (hn l).1) c1, a2.enter b2 (fun l => (hn l).2.1) c2, RowsIn.enter (r := fun l => { (y l).p with
      lin := (y l).spent.foldl (fun u a => u.modify a.1 (· + inP ((s l).getD a.2.1 0 * a.2.2))) (y l).p.lin }) ⟨a3.1, ?_, a3.2.2⟩ b3 (fun l => (hn l).2.2.1) c3,
    a4.enter b4 (fun l => (hn l).2.2.2.1) c4, a5.enter b5 (fun l => (hn l).2.2.2.2.1) c5, a6.enter b6 (fun l => (hn l).2.2.2.2.2) c6⟩, h.stars,
    h.grids.map fun g hg => hg.enter L.short hs, u, hu⟩
  simp only [hu]
  refine (Each.const u).foldl (T := Each M.p) ?_ a3.2.1
  rintro c _ hc ⟨b, -, rfl⟩
  exact hc.modify _ fun a ha => b3.add ha (L.up _ (L.short.right (hs.getD L.short.zero _) _))
theorem BookIn.first (w : Wts) {x : ι → Six List} (hx : Both (fun _ _ M x => M fun l => (x l).getD 0 0) M (fam x)) :
    Both (fun _ _ M c => PartsIn M c) M (fam fun l => first (y l) w (x l)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.rows
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := L.six
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hx
  refine ⟨(a1.weigh b1 _).ended b1 c1, (a2.weigh b2 _).ended b2 c2, PartsIn.ended ?_ b3 c3, PartsIn.ended ?_ b4 c4, (a5.weigh b5 _).ended b5 c5,
    (a6.weigh b6 _).ended b6 c6⟩
  · refine (h.grids.zip_const w.grids).foldl (T := PartsIn M.p) ?_ (a3.weigh b3 _)
    rintro c a hc ⟨ha, v, hv⟩
    simp only [hv]
    exact ha.weigh L.short b3 L.up v hc
  · refine (h.stars.zip_const w.stars).foldl (T := PartsIn M.a) ?_ (a4.weigh b4 _)
    rintro c a hc ⟨ha, v, hv⟩
    simp only [hv]
    exact ha.weigh b4 v hc

end Refine.SeedEngineFirm.Honest.Account
