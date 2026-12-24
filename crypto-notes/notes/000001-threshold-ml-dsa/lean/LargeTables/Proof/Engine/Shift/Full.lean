import LargeTables.Proof.Engine.Shift.Same
import LargeTables.Proof.Engine.Move.Slope

/-! The whole change of drafts: it is the base change but on masks of levels and b_y, and consists of words. -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine
namespace Setting.Program
variable {G : Setting} {ρ : G.Rg} {P : G.Program}
/-- A change of masks of levels and of b_y alone. -/
structure Late (d : G.Pts) : Prop where
  zero : ∀ ρ x, (∀ i n t, x ≠ .level i n t) → (∀ t, x ≠ .form t) → d ρ x = 0
theorem Late.aside {d : G.Pts} (h : Late d) : Aside d :=
  ⟨fun _ _ => h.zero _ _ nofun nofun, fun _ _ => h.zero _ _ nofun nofun, fun _ _ => h.zero _ _ nofun nofun, fun _ _ => h.zero _ _ nofun nofun⟩
theorem Late.folded {d : G.Pts} (h : Late d) (y : G.Pts) (v : G.Seen) (i : ℕ) :
    (P.folded ρ (y + d) v i).X = (P.folded ρ y v i).X ∧ (P.folded ρ (y + d) v i).Y = (P.folded ρ y v i).Y := by
  refine ⟨funext₂ fun s n => ?_, funext fun n => ?_⟩
  · have a (t) : d ρ (.x₀ t) = 0 := h.zero _ _ nofun nofun
    have b (t) : d ρ (.blind t) = 0 := h.zero _ _ nofun nofun
    simp only [P.folded_X_aside v h.aside b, a, Kind.join_zero, smul_zero, add_zero]
  · have a (t) : d ρ (.y₀ t) = 0 := h.zero _ _ nofun nofun
    simp only [P.folded_Y_aside v h.aside, a, Kind.join_zero, smul_zero, add_zero]
/-- Such a change moves the term of a level by its mask alone. -/
theorem Late.levelTerm {d : G.Pts} (h : Late d) (j : G.H) (y : G.Pts) (v : G.Seen) (i : ℕ) (m : Fin 14) : (P.levelTerm j (y + d) v i ρ m).getD 0 =
    (P.levelTerm j y v i ρ m).getD 0 - if ρ ∈ P.rings ∧ m.val < 2 * (P.blocks ρ).getD i 0 - 2 then weight ρ j (G.nodeAt m).2 • mask ρ d i m else 0 := by
  simp only [Program.levelTerm, (h.folded y v i).1, (h.folded y v i).2, mask_add]
  split_ifs
  exacts [by simp only [Option.getD_some, smul_add]; abel, by simp]
theorem Late.valued {d : G.Pts} (h : Late d) (j : G.H) (D : G.Drafts) (y : G.Pts) (r : ℕ) : P.valued j D (y + d) r = P.valued j D y r := by
  funext ρ v; simp only [Program.valued, h.aside.form]
theorem Late.veiled {d : G.Pts} (h : Late d) (D : G.Drafts) (y : G.Pts) (r : ℕ) : P.veiled D (y + d) r = P.veiled D y r := by
  funext ρ v; simp only [Program.veiled, h.aside.form]
theorem Late.lifted {d : G.Pts} (h : Late d) (D : G.Drafts) (y : G.Pts) (r : ℕ) : P.lifted D (y + d) r = P.lifted D y r := by
  funext ρ v; simp only [Program.lifted, h.aside.form, Pi.add_apply, h.aside.seed, add_zero]
/-- The part of y on masks of levels and b_y. -/
def latePart (y : G.Pts) : G.Pts := fun ρ => fun | .level i n t => y ρ (.level i n t) | .form t => y ρ (.form t) | _ => 0
theorem late_latePart (y : G.Pts) : Late (latePart y) := ⟨fun ρ x a b => by
  cases x <;> first | rfl | exact absurd rfl (a _ _ _) | exact absurd rfl (b _)⟩
/-- The test of form reads b_y once. -/
theorem formPoint_form (j : G.H) {y y' : G.Pts} (h : ∀ ρ x, P.slice x ≠ 0 → (∀ t, x ≠ .form t) → y ρ x = y' ρ x) (c : G.Coins) (hρ : ρ ∈ P.rings) :
    P.formPoint j y c ρ - (G.kind ρ).glue (y ρ <| .form ·) = P.formPoint j y' c ρ - (G.kind ρ).glue (y' ρ <| .form ·) := by
  simp only [formPoint, hρ, if_true, add_sub_cancel_left]
  exact sum_congr rfl fun x hx => by rw [h ρ x.1 (mem_filter.1 hx).2.1 (mem_filter.1 hx).2.2.1]
end Setting.Program

namespace Engine
open Setting Program
variable {G : Setting} {C C' : Finset G.H} {z : Pub G} {rid : G.Dg} {Pr : G.Program} {y : G.H → G.Pts} {B : G.H → G.Drafts} {e : G.H → Givens G}
  {δ : G.H → G.Priv} {ρ : G.Rg}
theorem masked_other (j : G.H) {x : G.Held ρ} (h : ∀ i n t, x ≠ .level i n t) : (masked C C' z rid Pr y B e j).1 ρ x = (B j).1 ρ x := by
  cases x <;> first | rfl | exact absurd rfl (h _ _ _)
theorem full_masked (j : G.H) {x : G.Held ρ} (h : ∀ t, x ≠ .form t) : (full C C' z rid Pr y B e j).1 ρ x = (masked C C' z rid Pr y B e j).1 ρ x := by
  cases x <;> first | rfl | exact absurd rfl (h _)
theorem full_other (j : G.H) {x : G.Held ρ} (h : ∀ i n t, x ≠ .level i n t) (h' : ∀ t, x ≠ .form t) : (full C C' z rid Pr y B e j).1 ρ x = (B j).1 ρ x :=
  (full_masked j h').trans (masked_other j h)
theorem full_snd (j : G.H) : (full C C' z rid Pr y B e j).2 = (B j).2 := rfl
theorem moved_full_other (j : G.H) {x : G.Held ρ} (h : ∀ i n t, x ≠ .level i n t) (h' : ∀ t, x ≠ .form t) :
    Pr.moved (full C C' z rid Pr y B e j) (e j) ρ x = Pr.moved (B j) (e j) ρ x :=
  moved_congr _ (fun _ _ => full_other j nofun nofun) (fun _ _ => full_other j nofun nofun) (full_other j h h')
theorem moved_full_masked (j : G.H) {x : G.Held ρ} (h' : ∀ t, x ≠ .form t) :
    Pr.moved (full C C' z rid Pr y B e j) (e j) ρ x = Pr.moved (masked C C' z rid Pr y B e j) (e j) ρ x :=
  moved_congr _ (fun _ _ => full_masked j nofun) (fun _ _ => full_masked j nofun) (full_masked j h')
/-- The change of points is that of the base change, plus the drafts on masks of levels and b_y. -/
theorem moved_full (clean : ∀ j ρ, (∀ i n t, (B j).1 ρ (.level i n t) = 0) ∧ ∀ t, (B j).1 ρ (.form t) = 0) (j : G.H) :
    Pr.moved (full C C' z rid Pr y B e j) (e j) = Pr.moved (B j) (e j) + latePart (full C C' z rid Pr y B e j).1 := by
  funext ρ x
  cases x with
  | level i n t => simp only [moved, latePart, Pi.add_apply, (clean j ρ).1, zero_add]
  | form t => simp only [moved, latePart, Pi.add_apply, (clean j ρ).2, zero_add]
  | _ => exact (moved_full_other j (by nofun) (by nofun)).trans (add_zero _).symm
theorem Ground.clean' (h : Ground C C' Pr y B e δ) (j ρ) : (∀ i n t, (B j).1 ρ (.level i n t) = 0) ∧ ∀ t, (B j).1 ρ (.form t) = 0 :=
  ⟨(h.clean j ρ).1, (h.clean j ρ).2.1⟩
/-- b_y cancels the change of the listed point. -/
theorem formPoint_full (h : Ground C C' Pr y B e δ) (j : G.H) :
    Pr.formPoint j (Pr.moved (full C C' z rid Pr y B e j) (e j)) (z.view rid (Pr.depth + 1 + Pr.height + 1)).2 = 0 := by
  funext ρ
  by_cases hρ : ρ ∈ Pr.rings
  · have a := formPoint_form (P := Pr) j (y := Pr.moved (full C C' z rid Pr y B e j) (e j)) (y' := Pr.moved (masked C C' z rid Pr y B e j) (e j))
      (fun ρ x _ hx => moved_full_masked j hx)
      (z.view rid (Pr.depth + 1 + Pr.height + 1)).2 hρ
    have b (t) : Pr.moved (masked C C' z rid Pr y B e j) (e j) ρ (.form t) = 0 := (h.clean j ρ).2.1 t
    simp only [b, Kind.glue_zero, sub_zero] at a
    have c : (G.kind ρ).glue (Pr.moved (full C C' z rid Pr y B e j) (e j) ρ <| .form ·) =
        -Pr.formPoint j (Pr.moved (masked C C' z rid Pr y B e j) (e j)) (z.view rid (Pr.depth + 1 + Pr.height + 1)).2 ρ := by
      rw [← Kind.glue_repr _ (-_)]; simp only [moved, full, map_neg, Finsupp.neg_apply]
    rw [c, sub_neg_eq_add, add_eq_right] at a
    exact a
  · simp [formPoint, hρ]
theorem masked_zero (h : Ground C C' Pr y B e δ) {j : G.H} (hj : j ∈ C') : masked C C' z rid Pr y B e j = 0 := by
  refine Prod.ext (funext₂ fun ρ x => ?_) (congrArg Prod.snd (h.zero j hj).1 :)
  cases x with
  | level i n t => simp only [masked]; split_ifs; exacts [Ring.fill_mem _ _ _ hj, rfl]
  | _ => exact (masked_other j (by nofun)).trans (by rw [(h.zero j hj).1])
theorem full_zero (h : Ground C C' Pr y B e δ) {j : G.H} (hj : j ∈ C') : full C C' z rid Pr y B e j = 0 := by
  refine Prod.ext (funext₂ fun ρ x => ?_) (congrArg Prod.snd (h.zero j hj).1 :)
  cases x with
  | form t => simp [full, masked_zero h hj, (h.zero j hj).2.2, moved_zero, formPoint_zero]
  | _ => exact (full_masked j (by nofun)).trans (by rw [masked_zero h hj])

/-- Under words and given changes that fit, the change of points fits on each wire in use. -/
theorem moved_fits (g : Pr.Good) {D : G.H → G.Drafts} {U : G.Among} (hU : ∀ ρ l, U ρ (.seed l))
    (hD : ∀ ρ x, U ρ x → Pr.Drafted x → (G.kind ρ).Fits univ ((Pr.held x).deg G.f) fun j => (D j).1 ρ x)
    (he : ∀ ρ x, (G.kind ρ).Fits univ ((Pr.shape ρ x).deg G.f) (e · ρ x)) {x : G.Held ρ} (u : Pr.Used x) (hx : U ρ x) (lan : ∀ ρ, (G.laned ρ).used = univ) :
    (G.kind ρ).Fits univ ((Pr.held x).deg G.f) fun j => Pr.moved (D j) (e j) ρ x := by
  have zero (d : ℕ) : (G.kind ρ).Fits univ d fun _ => 0 := (Ring.Has.zero _ _ _).fits
  cases x with
  | prog x =>
    have w := (g.wires ρ x).2.2
    have k (s : Pr.slice (.prog x) ≠ 0) := hD ρ (.prog x) hx ⟨s, nofun, nofun⟩
    simp only [moved, Program.slice] at k ⊢
    cases r : Pr.role ρ x with
    | parity ρ' l e' =>
      rw [r] at w
      obtain ⟨m, hm⟩ := Ring.fits_iff.1 (hD ρ' (.seed l) (hU _ _) ⟨by simp [Program.slice, isSome_of_liftRound w.2], nofun, nofun⟩)
      have a := (hm.red (G.down ρ' l)).fits
      have d : (Pr.held (.seed l)).deg G.f = (Pr.held (.prog x)).deg G.f := by simp only [LargeTables.Setting.Program.held, Ring.Shape.deg, lan, w.1]
      rw [d] at a
      generalize (Pr.held (.prog x)).deg G.f = n at a
      exact (fun (ρ : G.Rg) (e' : G.bit = ρ) => (by subst e'; exact a :
        (G.kind ρ).Fits univ n fun j => (e' ▸ (G.down ρ' l).red ((D j).1 ρ' (.seed l)) : G.P ρ))) ρ e'
    | drawn | chosen => rw [r] at k; exact k one_ne_zero
    | kept n => rw [r] at k w; exact k (by have := w.1; simp only; omega)
    | stored | carried => exact he ρ x
    | _ => exact zero _
  | root | iota => exact zero _
  | _ => exact hD ρ _ hx ⟨u, nofun, nofun⟩
theorem whole_domain (U : Finset G.σ) {m : G.σ → G.P ρ} (h : ∀ s ∉ U, m s = 0) : m ∈ (⟨U, 0⟩ : (G.kind ρ).Shape).domain :=
  ⟨h, fun _ => by simp [Ring.guarded]⟩
theorem deg_lt (ok : G.Ok) (h : (G.kind ρ).Shape) : h.deg G.f < Fintype.card G.H := by
  have := h.deg_le G.f; have := ok.holders; unfold Setting.f' at this; omega
theorem masked_fits (ok : G.Ok) (card : #C' = G.f) (h : Ground C C' Pr y B e δ) (x : G.Held ρ) (hx : Pr.Drafted x) :
    (G.kind ρ).Fits univ ((Pr.held x).deg G.f) fun j => (masked C C' z rid Pr y B e j).1 ρ x := by
  by_cases c : ∃ i n t, x = .level i n t
  · obtain ⟨i, n, t, rfl⟩ := c
    simp only [masked]; split_ifs
    exacts [(Ring.fill_shape (⟨univ, 0⟩ : (G.kind ρ).Shape) card (deg_lt ok _) 0 (by simp)).1, (Ring.Has.zero _ _ _).fits]
  · push Not at c
    simp only [masked_other _ c]; exact ((h.words ρ).1 x hx).1
theorem full_fits (ok : G.Ok) (card : #C' = G.f) (g : Pr.Good) (h : Ground C C' Pr y B e δ) (x : G.Held ρ) (hx : Pr.Drafted x) :
    (G.kind ρ).Fits univ ((Pr.held x).deg G.f) fun j => (full C C' z rid Pr y B e j).1 ρ x := by
  by_cases c : ∃ t, x = .form t
  · obtain ⟨t, rfl⟩ := c
    obtain ⟨m, hm⟩ := form_fits (P := Pr) (ρ := ρ) (S := univ) (y := fun j => Pr.moved (masked C C' z rid Pr y B e j) (e j)) (fun x hx =>
      moved_fits g (U := fun _ _ => True) (fun _ _ => trivial) (fun _ x _ => masked_fits ok card h x) h.given (used_of_slice hx) trivial
        fun ρ => (ok.shapes ρ).1.1) (z.view rid (Pr.depth + 1 + Pr.height + 1)).2
    have k (a : G.P ρ) (u : G.Λ ρ) : ((G.kind ρ).whole.coord t).toAddMonoidHom ((G.kind ρ).up a * u) =
        RingHom.id _ a * ((G.kind ρ).whole.coord t).toAddMonoidHom u := by rw [← Algebra.smul_def]; simp
    exact ((hm.map (k' := (G.kind ρ).toRing) (φ' := .id _) ((G.kind ρ).whole.coord t).toAddMonoidHom (fun _ _ => k ..) fun _ _ => k ..).neg.mono
      (by simp [LargeTables.Setting.Program.held, Ring.Shape.deg, Setting.f'])).fits
  · push Not at c
    simp only [full_masked _ c]; exact masked_fits ok card h x hx
theorem full_words (ok : G.Ok) (card : #C' = G.f) (g : Pr.Good) (h : Ground C C' Pr y B e δ) : Pr.Words (full C C' z rid Pr y B e) δ := by
  intro ρ
  refine ⟨fun x hx => ⟨full_fits ok card g h x hx, ?_⟩, (h.words ρ).2⟩
  cases x with
  | level | form => exact whole_domain _ (by simp)
  | _ => exact ((h.words ρ).1 _ hx).2
theorem full_fit (ok : G.Ok) (card : #C' = G.f) (g : Pr.Good) (h : Ground C C' Pr y B e δ) :
    Fit (Pr.Stands Pr.depth) univ (fun j => Pr.moved (full C C' z rid Pr y B e j) (e j)) (slid Pr e (full C C' z rid Pr y B e)) :=
  Fit.through (fun ρ x u => let ⟨_, a⟩ := Ring.fits_iff.1 (moved_fits g (U := fun _ _ => True) (fun _ _ => trivial)
      (fun _ x _ => full_fits ok card g h x) h.given (used_of_stands u) trivial fun ρ => (ok.shapes ρ).1.1)
    (a.mono (Ring.Shape.deg_le ..)).fits) (by have := ok.two_lt; omega)
end Engine
end LargeTables
