import QuantumEngine.MainTermOnce
/-! The points of the compiler meet the hypotheses of the model; the search bound. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
/-- The format of points: (ty, x), round, digests so far, link; and other points.  Rounds are 0, …, r. -/
abbrev Pnt (St Dg Lk Oth : Type) (r : ℕ) := (St × Fin (r + 1) × (Fin (r + 1) → Dg) × Lk) ⊕ Oth
/-- A form as the output lists it: (ty, x), stub, links, rounds. -/
structure Form (St Dg Lk : Type) (r : ℕ) where
  st : St
  ds : Fin (r + 1) → Dg
  lk : ℕ → Lk
  rd : ℕ
/-- Padding digest, first link, the link inside a cell, and the list of at most n forms in the output. -/
structure Fmt (A Val St Dg Lk Oth : Type) (r n : ℕ) where
  d0 : Dg
  lk0 : Lk
  link : Val → Lk
  frm : A → Fin n → Option (Form St Dg Lk r)
namespace Fmt
variable {A Val St Dg Lk Oth : Type} {r n : ℕ} (F : Fmt A Val St Dg Lk Oth r n)
/-- z = (st, i, d_0 … d_i, l). -/
def mk' (st : St) (i : ℕ) (d : Fin (r + 1) → Dg) (l : Lk) : Pnt St Dg Lk Oth r :=
  .inl (st, ⟨min i r, by omega⟩, fun j => if j ≤ i then d j else F.d0, l)
def point (f : Form St Dg Lk r) (i : ℕ) : Pnt St Dg Lk Oth r := F.mk' f.st i f.ds (if i = 0 then F.lk0 else f.lk (i - 1))
def fst : Pnt St Dg Lk Oth r → Pnt St Dg Lk Oth r := Sum.elim (fun x => F.mk' x.1 0 x.2.2.1 F.lk0) .inr
def lvl : Pnt St Dg Lk Oth r → ℕ := Sum.elim (fun x => x.2.1) fun _ => 0
def below (z : Pnt St Dg Lk Oth r) (j : ℕ) (v : Val) : Pnt St Dg Lk Oth r :=
  z.elim (fun x => F.mk' x.1 j x.2.2.1 (F.link v)) .inr
def dig : Pnt St Dg Lk Oth r → Dg := Sum.elim (fun x => x.2.2.1 x.2.1) fun _ => F.d0
/-- First points differ. -/
def Dist (a : A) : Prop := ∀ j j' f f', F.frm a j = some f → F.frm a j' = some f' → F.point f 0 = F.point f' 0 → j = j'
def shows (z : Pnt St Dg Lk Oth r) (a : A) : Prop :=
  F.Dist a ∧ ∃ j f, F.frm a j = some f ∧ ∃ i < f.rd, i ≤ r ∧ F.point f i = z
def pt (z : Pnt St Dg Lk Oth r) (i : ℕ) (a : A) : Pnt St Dg Lk Oth r :=
  if h : ∃ f, (∃ j, F.frm a j = some f) ∧ F.point f 0 = z then F.point h.choose i else z
/-- The part of the local test that concerns points: f is listed, has first point z and rd rounds, and zero bits and
links are those of the cells. -/
def Loc (z : Pnt St Dg Lk Oth r) (rd : ℕ) (ok : ℕ → Finset Val) (b : A × (Pnt St Dg Lk Oth r → Val))
    (f : Form St Dg Lk r) : Prop :=
  F.Dist b.1 ∧ (∃ j, F.frm b.1 j = some f) ∧ F.point f 0 = z ∧ f.rd = rd ∧
    ∀ i < rd, b.2 (F.point f i) ∈ ok i ∧ F.link (b.2 (F.point f i)) = f.lk i
theorem mk'_mk' (st : St) {i j : ℕ} (h : j ≤ i) (d : Fin (r + 1) → Dg) (l : Lk) :
    F.mk' st j (fun k => if k ≤ i then d k else F.d0) l = F.mk' st j d l := by
  unfold mk'; congr; funext k; beta_reduce; split_ifs <;> first | rfl | omega
theorem fst_point (f : Form St Dg Lk r) (i : ℕ) : F.fst (F.point f i) = F.point f 0 := F.mk'_mk' _ (Nat.zero_le i) _ _
theorem lvl_point (f : Form St Dg Lk r) {i : ℕ} (h : i ≤ r) : lvl (F.point f i) = i := min_eq_left h
theorem dig_point (f : Form St Dg Lk r) (i : Fin (r + 1)) : F.dig (F.point f i) = f.ds i := by
  have : min i.1 r = i := min_eq_left (by omega)
  simp [dig, point, mk', this]
theorem lvl_fst (z : Pnt St Dg Lk Oth r) : lvl (F.fst z) = 0 := by cases z <;> simp [lvl, fst, mk']
theorem lvl_below (z : Pnt St Dg Lk Oth r) (v : Val) : ∀ j < lvl z, lvl (F.below z j v) = j := by
  rcases z with x | x
  · exact fun j (hj : j < x.2.1) => min_eq_left (by omega)
  · exact fun j hj => absurd hj (Nat.not_lt_zero j)
variable {F} {z : Pnt St Dg Lk Oth r} {rd : ℕ} {ok : ℕ → Finset Val} {b : A × (Pnt St Dg Lk Oth r → Val)}
  {f : Form St Dg Lk r}
theorem Dist.eq {a : A} (d : F.Dist a) {f f' : Form St Dg Lk r} (h : ∃ j, F.frm a j = some f) (h' : ∃ j, F.frm a j = some f')
    (e : F.point f 0 = F.point f' 0) : f = f' := by
  obtain ⟨j, h⟩ := h
  obtain ⟨j', h'⟩ := h'
  obtain rfl := d j j' f f' h h' e
  exact Option.some.inj (h.symm.trans h')
theorem Loc.pt_eq (l : F.Loc z rd ok b f) (i : ℕ) : F.pt z i b.1 = F.point f i := by
  have ex : ∃ f, (∃ j, F.frm b.1 j = some f) ∧ F.point f 0 = z := ⟨f, l.2.1, l.2.2.1⟩
  rw [pt, dif_pos ex, l.1.eq ex.choose_spec.1 l.2.1 (ex.choose_spec.2.trans l.2.2.1.symm)]
/-- pt0, shown, zero, links, and the digest of a point. -/
theorem Loc.facts (l : F.Loc z rd ok b f) (hr : rd ≤ r + 1) : F.pt z 0 b.1 = z ∧ ∀ i, (hi : i < rd) →
    (F.shows (F.pt z i b.1) b.1 ∧ F.fst (F.pt z i b.1) = z ∧ lvl (F.pt z i b.1) = i) ∧ b.2 (F.pt z i b.1) ∈ ok i ∧
    (∀ j, j + 1 < i → F.pt z (j + 1) b.1 = F.below (F.pt z i b.1) (j + 1) (b.2 (F.pt z j b.1))) ∧
    F.dig (F.pt z i b.1) = f.ds ⟨i, by omega⟩ := by
  simp only [l.pt_eq]
  obtain ⟨d, ⟨j, hj⟩, e, rfl, c⟩ := l
  refine ⟨e, fun i hi => ⟨⟨⟨d, j, f, hj, i, hi, by omega, rfl⟩, (F.fst_point f i).trans e, F.lvl_point f (by omega)⟩,
    (c i hi).1, fun k hk => ?_, F.dig_point f ⟨i, by omega⟩⟩⟩
  refine Eq.trans ?_ (F.mk'_mk' _ hk.le _ _).symm
  rw [(c k (by omega)).2]; rfl
theorem Loc.only (l : F.Loc (F.fst z) rd ok b f) (s : F.shows z b.1) : lvl z < rd ∧ F.pt (F.fst z) (lvl z) b.1 = z := by
  obtain ⟨-, j, f', hj, i, hi, ir, rfl⟩ := s
  obtain rfl := l.1.eq l.2.1 ⟨j, hj⟩ (l.2.2.1.trans (F.fst_point f' i))
  rw [l.pt_eq, F.lvl_point f ir]
  exact ⟨l.2.2.2.1 ▸ hi, rfl⟩
variable [Fintype St] [Fintype Dg] [Fintype Lk] [Fintype Oth]
/-- At most n first points, and at most n(r+1) points. -/
theorem count (p : Pnt St Dg Lk Oth r → Prop) (a : A) (h : ∀ z, p z → ∃ f, (∃ j, F.frm a j = some f) ∧ F.point f 0 = z) :
    (univ.filter p).card ≤ n := by
  refine le_trans (Finset.card_le_card_of_injOn some (t := univ.image fun j => (F.frm a j).map (F.point · 0))
    (fun z hz => ?_) (Option.some_injective _).injOn) (card_image_le.trans (by simp))
  obtain ⟨f, ⟨j, e⟩, rfl⟩ := h z (by simpa using hz)
  exact mem_coe.2 (mem_image.2 ⟨j, mem_univ _, by rw [e]; rfl⟩)
theorem count_shown (a : A) : (univ.filter fun z => F.shows z a).card ≤ n * (r + 1) := by
  refine le_trans (Finset.card_le_card_of_injOn some
    (t := univ.image fun x : Fin n × Fin (r + 1) => (F.frm a x.1).map (F.point · x.2))
    (fun z hz => ?_) (Option.some_injective _).injOn) (card_image_le.trans (by simp))
  obtain ⟨-, j, f, e, i, -, ir, rfl⟩ : F.shows z a := by simpa using hz
  exact mem_coe.2 (mem_image.2 ⟨(j, ⟨i, by omega⟩), mem_univ _, by rw [e]; rfl⟩)
end Fmt

variable {W X Y Pt Val : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val]
/-- Search: values of C_z are marked with density at most δ by a rule fixed by z and the other cells. -/
theorem search {𝒯 : Two W X Y Pt Val} {β : Bg} (f : 𝒯.Fl β.d) {𝒵 : Finset Pt} (B : f.Bud 𝒵 β.q β.qc β.Q)
    (names : Pt → W → Prop) (hn : ∀ w, ((𝒵.filter fun z => names z w).card : ℝ) ≤ β.rb)
    (D : Pt → (Pt → Val) → Finset Val) (own : ∀ z g v, D z (Function.update g z v) = D z g) {δ : ℝ} (δ0 : 0 ≤ δ)
    (hD : ∀ z g, ((D z g).card : ℝ) ≤ δ * Fintype.card Val) :
    𝒯.Pr (fun w g => ∃ z ∈ 𝒵, names z w ∧ g z ∈ D z g) ≤ β.Lam ^ 2 * δ := by
  let Λ : LayerBudget.Labels 𝒯.comp (Finset Val) fun _ => 0 :=
    ⟨fun z b => D z b.2, fun z _ => own z, fun t _ z l => pj_ctrl (fun g => D z g = l) _,
      fun t _ z => Near.of_comm fun l => pj_ctrl (fun g => D z g = l) _⟩
  have a := Λ.bad f.flags β.hr β.hg δ0 B.bud β.hq (fun z a => names z a.1) (fun a => by convert hn a.1) (fun _ => univ)
    (fun _ => univ_nonempty) one_pos.le (fun _ => by simp)
    (fun _ l => if (l.card : ℝ) ≤ δ * Fintype.card Val then l else ∅) (fun _ _ => subset_univ _) fun _ l => by
      split_ifs with c; exacts [c, by simpa using mul_nonneg δ0 (Nat.cast_nonneg _)]
  simp only [Λ, hD, if_true, sum_const_zero, zero_pow two_ne_zero, zero_mul, Real.sqrt_zero, add_zero, mul_pow,
    Real.sq_sqrt δ0] at a
  rw [← 𝒯.comp_pr]; exact a

end QueryEngine
