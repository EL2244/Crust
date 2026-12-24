import Refine.SeedEngine.Proof.Plan.Planes
import Refine.SeedEngine.Proof.Images
import Refine.SeedEngine.Proof.Prime.Lists
import Refine.SeedEngine.Proof.Large.Lists
import Refine.SeedEngine.Proof.Short.Field
/-! # Vectors and the store -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {m planes count : ℕ} {ring : Ring} {d d' : store.Data} {v v' : Vec} {l l' : List U64} {x x' : List K}

/-! ## Vectors -/
/-- v has count values of the ring, and values modulo 2^n in n bits. -/
def Vec.Has : Ring → ℕ → Vec → Prop
  | .Residue, c, v => v = .q v.qs ∧ v.qs.length = c
  | .F, c, v => v = .f v.fs ∧ v.fs.length = c
  | .Z n, c, v | .L n, c, v => v = .two n.val (v.ls n.val) ∧ (v.ls n.val).length = c
  | .P, c, v => v = .big v.ps ∧ v.ps.length = c
  | .Six, c, v => v = .six v.sixes ∧ v.sixes.length = c
  | .Short, c, v => v = .ten v.ss ∧ v.ss.length = c
  | .P26, c, v => v = .p26 v.ts ∧ v.ts.length = c
  | .Large, c, v => v = .large v.larges ∧ v.larges.length = c
  | .Large6, c, v => v = .large6 v.large6s ∧ v.large6s.length = c
  | _, c, v => v = .k v.ks ∧ v.ks.length = c
@[simp] theorem Vec.ls_two {n : ℕ} (l : List (Lam n)) : (Vec.two n l).ls n = l := map_readAt_self l
theorem two_has {n : ℕ} (l : List (Lam n)) (h : l.length = count) :
    Vec.two n l = .two n ((Vec.two n l).ls n) ∧ ((Vec.two n l).ls n).length = count := by rw [Vec.ls_two]; exact ⟨rfl, h⟩
theorem Vec.Has.there (h : v.Has ring count) : v.There := by
  rintro rfl
  cases ring <;> exact nomatch h.1
theorem Vec.Has.add (h : v.Has ring count) (h' : v'.Has ring count) : (v.add v').Has ring count := by
  cases ring <;> obtain ⟨a, b⟩ := h <;> obtain ⟨c, e⟩ := h' <;> rw [a, c] <;>
    first | exact two_has _ (by simp [b, e]) | exact ⟨rfl, List.length_zipWith.trans (by rw [b, e, min_self])⟩
theorem Vec.Has.mul (h : v.Has ring count) (h' : v'.Has ring count) : (v.mul v').Has ring count := by
  cases ring <;> obtain ⟨a, b⟩ := h <;> obtain ⟨c, e⟩ := h' <;> rw [a, c] <;>
    first | exact two_has _ (by simp [b, e]) | exact ⟨rfl, List.length_zipWith.trans (by rw [b, e, min_self])⟩
theorem Vec.Has.neg (h : v.Has ring count) : v.neg.Has ring count := by
  cases ring <;> obtain ⟨a, b⟩ := h <;> rw [a] <;> first | exact two_has _ (by simp [b]) | exact ⟨rfl, (List.length_map _).trans b⟩
theorem Vec.Has.scale (h : v.Has ring count) (w : Weights) : (v.scale w).Has ring count := by
  cases ring <;> obtain ⟨a, b⟩ := h <;> rw [a] <;> first | exact two_has _ (by simp [b]) | exact ⟨rfl, (List.length_map _).trans b⟩
theorem Vec.has_zero (ring : Ring) (count : ℕ) : (Vec.zero ring count).Has ring count := by
  cases ring <;> first | exact two_has _ List.length_replicate | exact ⟨rfl, List.length_replicate⟩
theorem Vec.Has.zero_add (h : v.Has ring count) : (Vec.zero ring count).add v = v := by
  have z : ∀ {R : Type} [AddMonoid R] (l : List R), List.zipWith (· + ·) (List.replicate l.length (0 : R)) l = l := fun l =>
    List.ext_getElem (by simp) fun i _ _ => by simp
  cases ring <;> obtain ⟨a, rfl⟩ := h <;> rw [a] <;>
    simp only [Vec.zero, Vec.add, Vec.ks, Vec.qs, Vec.fs, Vec.ps, Vec.sixes, Vec.ss, Vec.ts, Vec.larges, Vec.large6s, Vec.ls_two,
      map_readAt_self, z]

@[simp] theorem isVec_none : IsVec m planes ring count .None v ↔ v = .none := by
  rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;> simp [IsVec]
theorem IsVec.there (h : IsVec m planes ring count d v) : d ≠ .None ↔ v.There := by
  cases d <;> rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;> first | exact h.elim | simp [Vec.There]
theorem IsVec.none (h : IsVec m planes ring count d .none) : d = .None := by cases d <;> simp_all [IsVec]
/-- The words behind a vector that is there, ring by ring. -/
theorem IsVec.bit (h : IsVec m planes .Bit count d v) (t : v.There) :
    ∃ a, d = .Words a ∧ v = .k v.ks ∧ Planes m planes count a.val v.ks := by
  cases d <;> rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;>
    first | exact h.elim | exact (t rfl).elim | (cases h.1; done) | (cases h.1.choose_spec.1; done) | skip
  exact ⟨_, rfl, rfl, h.2⟩
theorem IsVec.residue (h : IsVec m planes .Residue count d v) (t : v.There) :
    ∃ a, d = .Residues a ∧ v = .q (a.val.map res) ∧ a.val.length = count ∧ Red a.val := by
  cases d <;> rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;>
    first | exact h.elim | exact (t rfl).elim | (cases h.1; done) | (cases h.1.choose_spec.1; done) | skip
  exact ⟨_, rfl, h.2.2.2 ▸ rfl, h.2.1, h.2.2.1⟩
theorem IsVec.k (h : IsVec m planes .K count d v) (t : v.There) : ∃ a, d = .K a ∧ v = .k (elsK a.val) ∧ a.val.length = count := by
  cases d <;> rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;>
    first | exact h.elim | exact (t rfl).elim | (cases h.1; done) | (cases h.1.choose_spec.1; done) | skip
  exact ⟨_, rfl, h.2.2 ▸ rfl, h.2.1⟩
theorem IsVec.f (h : IsVec m planes .F count d v) (t : v.There) :
    ∃ a, d = .F a ∧ v = .f (elsF a.val) ∧ a.val.length = count ∧ RedF a.val := by
  cases d <;> rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;>
    first | exact h.elim | exact (t rfl).elim | (cases h.1; done) | (cases h.1.choose_spec.1; done) | skip
  exact ⟨_, rfl, h.2.2.2 ▸ rfl, h.2.1, h.2.2.1⟩
theorem IsVec.z {n : Usize} (h : IsVec m planes (.Z n) count d v) (t : v.There) : ∃ a k, d = .Wide a ∧ v = .two k (pointsZ m k planes count a.val) ∧
    (1 ≤ n.val ∧ n.val ≤ k ∧ k ≤ 41 ∧ (planes = 1 → k = n.val)) ∧ a.val.length = planes * count ∧ Under k a.val := by
  cases d <;> rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;>
    first | exact h.elim | exact (t rfl).elim | (cases h.1; done) | skip
  · obtain ⟨⟨_, ⟨⟩, e⟩, a, b, rfl⟩ := h
    exact ⟨_, _, rfl, rfl, e, a, b⟩
  · cases h.1.choose_spec.1
theorem IsVec.lam {n : Usize} (h : IsVec m planes (.L n) count d v) (t : v.There) : ∃ a, d = .L a ∧ v = .two n.val (a.val.map (elL n.val)) ∧
    (1 ≤ n.val ∧ n.val ≤ 41) ∧ a.val.length = count ∧ ∀ x ∈ a.val, Under n.val x.val := by
  cases d <;> rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;>
    first | exact h.elim | exact (t rfl).elim | (cases h.1; done) | skip
  · cases h.1.choose_spec.1
  · obtain ⟨⟨_, ⟨⟩, rfl, e⟩, a, b, rfl⟩ := h
    exact ⟨_, rfl, rfl, e, a, b⟩
theorem IsVec.p (h : IsVec m planes .P count d v) (t : v.There) :
    ∃ a, d = .Wide a ∧ v = .big (a.val.map resP) ∧ a.val.length = count ∧ RedP a.val := by
  cases d <;> rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;>
    first | exact h.elim | exact (t rfl).elim | (cases h.1; done) | (cases h.1.choose_spec.1; done) | skip
  exact ⟨_, rfl, h.2.2.2 ▸ rfl, h.2.1, h.2.2.1⟩
theorem IsVec.six (h : IsVec m planes .Six count d v) (t : v.There) :
    ∃ a, d = .Six a ∧ v = .six (elsSix a.val) ∧ a.val.length = count ∧ RedSix a.val := by
  cases d <;> rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;>
    first | exact h.elim | exact (t rfl).elim | (cases h.1; done) | (cases h.1.choose_spec.1; done) | skip
  exact ⟨_, rfl, h.2.2.2 ▸ rfl, h.2.1, h.2.2.1⟩
theorem IsVec.ten (h : IsVec m planes .Short count d v) (t : v.There) :
    ∃ a, d = .Residues a ∧ v = .ten (a.val.map resS) ∧ a.val.length = count ∧ RedS a.val := by
  cases d <;> rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;>
    first | exact h.elim | exact (t rfl).elim | (cases h.1; done) | (cases h.1.choose_spec.1; done) | skip
  exact ⟨_, rfl, h.2.2.2 ▸ rfl, h.2.1, h.2.2.1⟩
theorem IsVec.p26 (h : IsVec m planes .P26 count d v) (t : v.There) :
    ∃ a, d = .P a ∧ v = .p26 (elsP a.val) ∧ a.val.length = count ∧ RedPs a.val := by
  cases d <;> rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;>
    first | exact h.elim | exact (t rfl).elim | (cases h.1; done) | (cases h.1.choose_spec.1; done) | skip
  exact ⟨_, rfl, h.2.2.2 ▸ rfl, h.2.1, h.2.2.1⟩
theorem IsVec.large (h : IsVec m planes .Large count d v) (t : v.There) :
    ∃ a, d = .Wide a ∧ v = .large (a.val.map Large.resP) ∧ a.val.length = count ∧ Large.RedP a.val := by
  cases d <;> rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;>
    first | exact h.elim | exact (t rfl).elim | (cases h.1; done) | (cases h.1.choose_spec.1; done) | skip
  exact ⟨_, rfl, h.2.2.2 ▸ rfl, h.2.1, h.2.2.1⟩
theorem IsVec.large6 (h : IsVec m planes .Large6 count d v) (t : v.There) :
    ∃ a, d = .Large a ∧ v = .large6 (Large.elsSix a.val) ∧ a.val.length = count ∧ Large.RedSix a.val := by
  cases d <;> rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;>
    first | exact h.elim | exact (t rfl).elim | (cases h.1; done) | (cases h.1.choose_spec.1; done) | skip
  exact ⟨_, rfl, h.2.2.2 ▸ rfl, h.2.1, h.2.2.1⟩
@[simp] theorem pointsZ_length (m n planes count : ℕ) (l : List U64) : (pointsZ m n planes count l).length = count := by simp [pointsZ]
theorem IsVec.has (h : IsVec m planes ring count d v) (t : v.There) (hz : planes = 1 ∨ ∀ n, ring ≠ .Z n := by simp) :
    RingOk ring ∧ v.Has ring count := by
  cases ring
  · obtain ⟨a, -, e, p⟩ := h.bit t; exact ⟨okBit, e, p.length⟩
  · obtain ⟨a, -, rfl, e, -⟩ := h.residue t; exact ⟨okQ, rfl, (List.length_map _).trans e⟩
  · obtain ⟨a, -, rfl, e⟩ := h.k t; exact ⟨okK, rfl, (List.length_map _).trans e⟩
  · obtain ⟨a, -, rfl, e, -⟩ := h.f t; exact ⟨okF, rfl, (List.length_map _).trans e⟩
  · obtain ⟨a, k, -, rfl, ⟨e1, e2, e3, e4⟩, -⟩ := h.z t
    obtain rfl := e4 (hz.resolve_right fun c => c _ rfl)
    exact ⟨okZ e1 e3, two_has _ (pointsZ_length ..)⟩
  · obtain ⟨a, -, rfl, ⟨e1, e2⟩, e, -⟩ := h.lam t; exact ⟨okL e1 e2, two_has _ ((List.length_map _).trans e)⟩
  · obtain ⟨a, -, rfl, e, -⟩ := h.p t; exact ⟨okP, rfl, (List.length_map _).trans e⟩
  · obtain ⟨a, -, rfl, e, -⟩ := h.six t; exact ⟨okSix, rfl, (List.length_map _).trans e⟩
  · obtain ⟨a, -, rfl, e, -⟩ := h.ten t; exact ⟨okS, rfl, (List.length_map _).trans e⟩
  · obtain ⟨a, -, rfl, e, -⟩ := h.p26 t; exact ⟨okP26, rfl, (List.length_map _).trans e⟩
  · obtain ⟨a, -, rfl, e, -⟩ := h.large t; exact ⟨okLarge, rfl, (List.length_map _).trans e⟩
  · obtain ⟨a, -, rfl, e, -⟩ := h.large6 t; exact ⟨okLarge6, rfl, (List.length_map _).trans e⟩
/-- A vector of a plain ring has no width. -/
theorem IsVec.plain (h : IsVec m planes ring count d v) (hr : ∀ n, ring ≠ .Z n ∧ ring ≠ .L n) (k l) : v ≠ .two k l := by
  rintro rfl
  cases d <;> first | exact h.elim | exact (hr _).1 h.1.choose_spec.1 | exact (hr _).2 h.1.choose_spec.1
theorem _root_.Refine.SeedEngine.Batch.PlainRing.narrow (h : PlainRing ring) (n) : ring ≠ .Z n ∧ ring ≠ .L n := by
  rcases h with rfl | rfl | rfl | rfl <;> simp
/-- The same through the accessors. -/
theorem IsVec.wordsOf (h : IsVec m planes .Bit count d v) (t : v.There) : Planes m planes count (wordsOf d) v.ks := by
  obtain ⟨a, rfl, -, p⟩ := h.bit t; exact p
theorem IsVec.residuesIn (h : IsVec m planes .Residue count d v) :
    (residuesIn d).map res = v.qs ∧ Red (residuesIn d) ∧ (v.There → (residuesIn d).length = count) := by
  by_cases t : v.There
  · obtain ⟨a, rfl, rfl, b, c⟩ := h.residue t; exact ⟨rfl, c, fun _ => b⟩
  · obtain rfl := not_not.1 t
    obtain rfl := h.none
    exact ⟨rfl, (fun _ h => nomatch h), fun c => (t c).elim⟩
theorem IsVec.ksOf (h : IsVec m planes .K count d v) : elsK (Proof.ksOf d) = v.ks ∧ (v.There → (Proof.ksOf d).length = count) := by
  by_cases t : v.There
  · obtain ⟨a, rfl, rfl, b⟩ := h.k t; exact ⟨rfl, fun _ => b⟩
  · obtain rfl := not_not.1 t
    obtain rfl := h.none
    exact ⟨rfl, fun c => (t c).elim⟩
theorem IsVec.fsOf (h : IsVec m planes .F count d v) : elsF (Proof.fsOf d) = v.fs ∧ RedF (Proof.fsOf d) ∧ (v.There → (Proof.fsOf d).length = count) := by
  by_cases t : v.There
  · obtain ⟨a, rfl, rfl, b, c⟩ := h.f t; exact ⟨rfl, c, fun _ => b⟩
  · obtain rfl := not_not.1 t
    obtain rfl := h.none
    exact ⟨rfl, (fun _ h => nomatch h), fun c => (t c).elim⟩
theorem IsVec.psOf (h : IsVec m planes .P count d v) : (wideOf d).map resP = v.ps ∧ RedP (wideOf d) ∧ (v.There → (wideOf d).length = count) := by
  by_cases t : v.There
  · obtain ⟨a, rfl, rfl, b, c⟩ := h.p t; exact ⟨rfl, c, fun _ => b⟩
  · obtain rfl := not_not.1 t
    obtain rfl := h.none
    exact ⟨rfl, (fun _ h => nomatch h), fun c => (t c).elim⟩
theorem IsVec.sixOf (h : IsVec m planes .Six count d v) :
    elsSix (Proof.sixOf d) = v.sixes ∧ RedSix (Proof.sixOf d) ∧ (v.There → (Proof.sixOf d).length = count) := by
  by_cases t : v.There
  · obtain ⟨a, rfl, rfl, b, c⟩ := h.six t; exact ⟨rfl, c, fun _ => b⟩
  · obtain rfl := not_not.1 t
    obtain rfl := h.none
    exact ⟨rfl, (fun _ h => nomatch h), fun c => (t c).elim⟩
theorem IsVec.largesOf (h : IsVec m planes .Large count d v) :
    (wideOf d).map Large.resP = v.larges ∧ Large.RedP (wideOf d) ∧ (v.There → (wideOf d).length = count) := by
  by_cases t : v.There
  · obtain ⟨a, rfl, rfl, b, c⟩ := h.large t; exact ⟨rfl, c, fun _ => b⟩
  · obtain rfl := not_not.1 t
    obtain rfl := h.none
    exact ⟨rfl, (fun _ h => nomatch h), fun c => (t c).elim⟩
theorem IsVec.largeOf (h : IsVec m planes .Large6 count d v) :
    Large.elsSix (Proof.largeOf d) = v.large6s ∧ Large.RedSix (Proof.largeOf d) ∧ (v.There → (Proof.largeOf d).length = count) := by
  by_cases t : v.There
  · obtain ⟨a, rfl, rfl, b, c⟩ := h.large6 t; exact ⟨rfl, c, fun _ => b⟩
  · obtain rfl := not_not.1 t
    obtain rfl := h.none
    exact ⟨rfl, (fun _ h => nomatch h), fun c => (t c).elim⟩
theorem IsVec.tenIn (h : IsVec m planes .Short count d v) :
    (Proof.residuesIn d).map resS = v.ss ∧ RedS (Proof.residuesIn d) ∧ (v.There → (Proof.residuesIn d).length = count) := by
  by_cases t : v.There
  · obtain ⟨a, rfl, rfl, b, c⟩ := h.ten t; exact ⟨rfl, c, fun _ => b⟩
  · obtain rfl := not_not.1 t
    obtain rfl := h.none
    exact ⟨rfl, (fun _ h => nomatch h), fun c => (t c).elim⟩
theorem IsVec.p26Of (h : IsVec m planes .P26 count d v) :
    elsP (Proof.psOf d) = v.ts ∧ RedPs (Proof.psOf d) ∧ (v.There → (Proof.psOf d).length = count) := by
  by_cases t : v.There
  · obtain ⟨a, rfl, rfl, b, c⟩ := h.p26 t; exact ⟨rfl, c, fun _ => b⟩
  · obtain rfl := not_not.1 t
    obtain rfl := h.none
    exact ⟨rfl, (fun _ h => nomatch h), fun c => (t c).elim⟩
/-- What the readers of residues and of elements modulo p give, in any ring. -/
theorem IsVec.asResidues (h : IsVec m planes ring count d v) {l : Slice U32} (e : l.val = Proof.residuesIn d) : AsResidues v l := by
  cases d <;> rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;> first | exact h.elim | skip
  all_goals simp only [AsResidues, e, Proof.residuesIn, Vec.qs]
  all_goals first | exact ⟨h.2.2.1, h.2.2.2⟩ | exact ⟨(fun _ c => nomatch c), rfl⟩
theorem IsVec.asP (h : IsVec m planes ring count d v) : RedPs (Proof.psOf d) ∧ elsP (Proof.psOf d) = v.ts := by
  cases d <;> rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;> first | exact h.elim | skip
  all_goals first | exact ⟨h.2.2.1, h.2.2.2⟩ | exact ⟨(fun _ c => nomatch c), rfl⟩
/-! Public vectors, with and without lane numbers. -/
theorem IsVec.asQ (h : IsVec m planes ring count d v) (e : ring = .Residue) {s : Slice U32} (a : AsResidues v s) :
    Red s.val ∧ s.val.map res = v.qs := by
  subst e
  cases d <;> cases v <;> first | exact a | simp_all [IsVec]
theorem IsPublic.isVec {u : Shown} (h : IsPublic m u d v) (hn : ¬ IsPicks u) : IsVec m 1 u.ring u.count.val d v :=
  h.resolve_right fun c => hn c.1
theorem IsVec.isPublic {u : Shown} (h : IsVec m 1 u.ring u.count.val d v) (_ : ¬ IsPicks u) : IsPublic m u d v := .inl h
theorem isPublic_picks {u : Shown} (hp : IsPicks u) {a : alloc.vec.Vec U32} (hl : a.val.length = u.count.val) :
    IsPublic m u (.Residues a) (.lanes (nats a.val)) := .inr ⟨hp, a, rfl, hl, rfl⟩
theorem IsPublic.picks {u : Shown} (h : IsPublic m u d v) (hp : IsPicks u) (t : v.There) :
    ∃ a, d = .Residues a ∧ a.val.length = u.count.val ∧ v.ns = nats a.val := by
  rcases h with h | ⟨-, a, rfl, e, rfl⟩
  · rw [hp.2] at h
    cases d <;> cases v <;> simp only [IsVec, reduceCtorEq, false_and, exists_false, false_or, and_false] at h
    · exact (t rfl).elim
    · rename_i a x
      refine ⟨a, rfl, h.2.1, ?_⟩
      rw [← h.2.2.2]
      simp only [Vec.ns, nats, List.map_map]
      exact List.map_congr_left fun z hz => ZMod.val_cast_of_lt (h.2.2.1 z hz)
  · exact ⟨a, rfl, e, rfl⟩
@[simp] theorem isPublic_none {u : Shown} : IsPublic m u .None v ↔ v = .none := by
  unfold IsPublic; simp
theorem IsPublic.there {u : Shown} (h : IsPublic m u d v) : d ≠ .None ↔ v.There := by
  rcases h with h | ⟨-, a, rfl, -, rfl⟩
  · exact h.there
  · simp [Vec.There]
theorem IsPublic.asResidues {u : Shown} (h : IsPublic m u d v) {l : Slice U32} (e : l.val = Proof.residuesIn d) : AsResidues v l := by
  rcases h with h | ⟨-, a, rfl, -, rfl⟩
  · exact h.asResidues e
  · simp only [AsResidues, e, Proof.residuesIn]
/-- Only bits and values modulo 2^n have planes. -/
theorem IsVec.other (h : IsVec m planes ring count d v) (hr : ring ≠ .Bit) (m' planes' : ℕ) (hz : ∀ n, ring ≠ .Z n := by simp) :
    IsVec m' planes' ring count d v := by
  cases d <;> rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;> first | exact h | exact (hr h.1).elim | exact (hz _ h.1.choose_spec.1).elim
theorem IsVec.right (h : IsVec m planes ring count d v) (h' : IsVec m planes ring count d v')
    (w : ∀ k l k' l', v = .two k l → v' = .two k' l' → k = k') : v = v' := by
  cases d <;> rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;> first | exact h.elim | skip
  all_goals rcases v' with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;> first | exact h'.elim | rfl | (cases h.1.symm.trans h'.1; done) | skip
  all_goals first | rw [h.2.2.2, h'.2.2.2] | rw [← h.2.2.2, h'.2.2.2] | rw [← h.2.2, h'.2.2] | skip
  all_goals first | (cases h.1.choose_spec.1.symm.trans h'.1; done) | (cases h'.1.choose_spec.1.symm.trans h.1; done) | skip
  all_goals obtain rfl := w _ _ _ _ rfl rfl; rw [← h.2.2.2, h'.2.2.2]
theorem map_inj_on {α β : Type} {f : α → β} {p : α → Prop} (hf : ∀ a b, p a → p b → f a = f b → a = b) {a b : List α}
    (ha : ∀ x ∈ a, p x) (hb : ∀ x ∈ b, p x) (e : a.map f = b.map f) : a = b := by
  have l : a.length = b.length := by simpa using congrArg List.length e
  refine List.ext_getElem l fun i h1 h2 => hf _ _ (ha _ (List.getElem_mem h1)) (hb _ (List.getElem_mem h2)) ?_
  have := List.getElem_of_eq e (i := i) (by simpa using h1)
  rwa [List.getElem_map, List.getElem_map] at this
theorem under_get {k : ℕ} (h : Under k l) (i : ℕ) : (nats l)[i]! < 2 ^ k := by
  rw [Residue.nats_get]
  by_cases c : i < l.length
  · rw [getElem!_pos l i c]; exact h _ (List.getElem_mem c)
  · rw [getElem!_neg l i c]; exact Nat.two_pow_pos k
theorem along_pad {R : Type} [CommRing R] (z : R) (hp : planes ≤ m) (f : ℕ → ℕ) :
    along z planes f = along z m fun c => if c < planes then f c else 0 := by
  unfold along
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hp) fun c _ hc => by simp only [if_neg (show ¬ c < planes by simpa using hc)]; simp]
  exact Finset.sum_congr rfl fun c hc => by simp only [if_pos (Finset.mem_range.1 hc)]
theorem words_ext (hl : l.length = l'.length) (h : ∀ i < l.length, (nats l)[i]! = (nats l')[i]!) : l = l' :=
  List.ext_getElem hl fun i a b => UScalar.eq_of_val_eq (by
    have := h i a
    rwa [Residue.nats_get, Residue.nats_get, getElem!_pos l i a, getElem!_pos l' i b] at this)
theorem pointsZ_inj {k : ℕ} (hm : Degree m) (hp : planes ≤ m) (h1 : 1 ≤ k) (a : l.length = planes * count) (a' : l'.length = planes * count)
    (u : Under k l) (u' : Under k l') (e : pointsZ m k planes count l = pointsZ m k planes count l') : l = l' := by
  refine words_ext (a.trans a'.symm) fun i hi => ?_
  have pos : 0 < count := Nat.pos_of_ne_zero fun z => by rw [a, z] at hi; omega
  have lt : i / count < planes := (Nat.div_lt_iff_lt_mul pos).2 (a ▸ hi)
  have := List.map_inj_left.1 e (i % count) (List.mem_range.2 (Nat.mod_lt _ pos))
  rw [along_pad _ hp, along_pad _ hp (fun c => (nats l')[_]!)] at this
  have := alongZ_inj hm h1 this (lt.trans_le hp)
  rwa [if_pos lt, if_pos lt, Nat.div_add_mod', Nat.mod_eq_of_lt (under_get u _), Nat.mod_eq_of_lt (under_get u' _)] at this
theorem elL_inj {k : ℕ} (h1 : 1 ≤ k) {a b : Array U64 256#usize} (u : Under k a.val) (u' : Under k b.val) (e : elL k a = elL k b) : a = b := by
  refine Aeneas.Std.Array.ext _ _ (words_ext (a.property.trans b.property.symm) fun i hi => ?_)
  have := along_inj (monic_L k) (degree_L h1) e i (hi.trans_eq a.property)
  rwa [Nat.mod_eq_of_lt (under_get u _), Nat.mod_eq_of_lt (under_get u' _)] at this
theorem IsVec.left (hm : Degree m) (hp : planes ≤ m) (h : IsVec m planes ring count d v) (h' : IsVec m planes ring count d' v) : d = d' := by
  rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;> cases d <;> first | exact h.elim | skip
  all_goals cases d' <;> first
    | exact h'.elim | rfl | (cases h.1.symm.trans h'.1; done) | (cases h.1.choose_spec.1.symm.trans h'.1.choose_spec.1; done) | congr 1
  all_goals apply alloc.vec.Vec.ext
  · exact h.2.inj hm hp h'.2
  · exact List.map_injective_iff.2 elK_inj (h.2.2.trans h'.2.2.symm)
  · exact map_inj_on (fun _ _ => Rings.elF_inj) h.2.2.1 h'.2.2.1 (h.2.2.2.trans h'.2.2.2.symm)
  · exact map_inj_on (fun _ _ a b e => UScalar.eq_of_val_eq (Rings.cast_q_inj a b e)) h.2.2.1 h'.2.2.1 (h.2.2.2.trans h'.2.2.2.symm)
  · exact pointsZ_inj hm hp (h.1.choose_spec.2.1.trans h.1.choose_spec.2.2.1) h.2.1 h'.2.1 h.2.2.1 h'.2.2.1 (h.2.2.2.trans h'.2.2.2.symm)
  · exact map_inj_on (fun _ _ => elL_inj h.1.choose_spec.2.2.1) h.2.2.1 h'.2.2.1 (h.2.2.2.trans h'.2.2.2.symm)
  · exact map_inj_on (fun _ _ a b e => UScalar.eq_of_val_eq (cast_P_inj a b e)) h.2.2.1 h'.2.2.1 (h.2.2.2.trans h'.2.2.2.symm)
  · exact map_inj_on elSix_inj h.2.2.1 h'.2.2.1 (h.2.2.2.trans h'.2.2.2.symm)
  · exact map_inj_on (fun _ _ a b e => UScalar.eq_of_val_eq (Rabin.cast_p_inj a b e)) h.2.2.1 h'.2.2.1 (h.2.2.2.trans h'.2.2.2.symm)
  · exact map_inj_on (fun _ _ => elP_inj) h.2.2.1 h'.2.2.1 (h.2.2.2.trans h'.2.2.2.symm)
  · exact map_inj_on (fun _ _ a b e => UScalar.eq_of_val_eq (Large.cast_P_inj a b e)) h.2.2.1 h'.2.2.1 (h.2.2.2.trans h'.2.2.2.symm)
  · exact map_inj_on Large.elSix_inj h.2.2.1 h'.2.2.1 (h.2.2.2.trans h'.2.2.2.symm)

/-! ## The store -/
variable {P : Plan} {s : store.Store} {y : Mem}
theorem Stands.point (h : Stands P s y) {w : ℕ} (hw : w < P.nodes.val.length) :
    IsVec (deg P) (deg P) (node P w).ring (node P w).count.val s.points.val[w]! (y.points w) := by
  rw [getElem!_pos s.points.val w (h.points.1 ▸ hw)]; exact h.points.2 w _
theorem Stands.value (h : Stands P s y) {w : ℕ} (hw : w < P.nodes.val.length) :
    IsVec (deg P) 1 (node P w).ring (node P w).count.val s.values.val[w]! (y.values w) := by
  rw [getElem!_pos s.values.val w (h.values.1 ▸ hw)]; exact h.values.2 w _
theorem Shows.any {a : List store.Data} {z : ℕ → Vec} (h : Shows P a z) {p : ℕ} (hp : p < P.publics.val.length) :
    IsPublic (deg P) (shown P p) a[p]! (z p) := by
  rw [getElem!_pos a p (h.1 ▸ hp)]; exact h.2 p _
theorem Shows.at {a : List store.Data} {z : ℕ → Vec} (h : Shows P a z) {p : ℕ} (hp : p < P.publics.val.length) (hn : ¬ IsPicks (shown P p)) :
    IsVec (deg P) 1 (shown P p).ring (shown P p).count.val a[p]! (z p) := (h.any hp).isVec hn
theorem Stands.hand (h : Stands P s y) {p : ℕ} (hp : p < P.steps.val.length) :
    IsVec (deg P) 1 (step P p).ring (step P p).count.val s.handed.val[p]! (y.handed p) := by
  rw [getElem!_pos s.handed.val p (h.handed.1 ▸ hp)]; exact h.handed.2 p _
/-- A write into a list of vectors. -/
theorem isVec_set {n : ℕ} {R : ℕ → store.Data → Vec → Prop} {a : List store.Data} {z : ℕ → Vec}
    (h : a.length = n ∧ ∀ w (h : w < a.length), R w a[w] (z w)) {w : ℕ} (hd : R w d v) :
    (a.set w d).length = n ∧ ∀ u (h : u < (a.set w d).length), R u (a.set w d)[u] (Function.update z w v u) := by
  refine ⟨by simpa using h.1, fun u hu => ?_⟩
  by_cases e : u = w
  · subst e; simpa using hd
  · rw [List.getElem_set_ne (Ne.symm e), Function.update_of_ne e]; exact h.2 u _
theorem Shows.set {a : List store.Data} {z : ℕ → Vec} (h : Shows P a z) {p : ℕ}
    (hd : IsPublic (deg P) (shown P p) d v) : Shows P (a.set p d) (Function.update z p v) :=
  isVec_set (R := fun p => IsPublic (deg P) (shown P p)) h hd
theorem Stands.set_point (h : Stands P s y) {w : ℕ} (hd : IsVec (deg P) (deg P) (node P w).ring (node P w).count.val d v)
    {a : alloc.vec.Vec store.Data} (e : a.val = s.points.val.set w d) (hh : ∀ k l, v = .two k l → k = heldBits P w := by simp) :
    Stands P { s with points := a } { y with points := Function.update y.points w v } :=
  { h with
    points := e ▸ isVec_set (R := fun w => IsVec (deg P) (deg P) (node P w).ring (node P w).count.val) h.points hd
    held := fun u hu k l c => by
      by_cases q : u = w
      · subst q; exact hh k l ((Function.update_self ..).symm.trans c)
      · exact h.held u hu k l ((Function.update_of_ne q ..).symm.trans c) }
theorem Stands.set_value (h : Stands P s y) {w : ℕ} (hd : IsVec (deg P) 1 (node P w).ring (node P w).count.val d v)
    {a : alloc.vec.Vec store.Data} (e : a.val = s.values.val.set w d) :
    Stands P { s with values := a } { y with values := Function.update y.values w v } :=
  { h with values := e ▸ isVec_set (R := fun w => IsVec (deg P) 1 (node P w).ring (node P w).count.val) h.values hd }
theorem Stands.set_public (h : Stands P s y) {p : ℕ} (hd : IsPublic (deg P) (shown P p) d v)
    {a : alloc.vec.Vec store.Data} (e : a.val = s.publics.val.set p d) :
    Stands P { s with publics := a } { y with publics := Function.update y.publics p v } :=
  { h with publics := e ▸ h.publics.set hd }
theorem Stands.set_handed (h : Stands P s y) {p : ℕ} (hd : IsVec (deg P) 1 (step P p).ring (step P p).count.val d v)
    {a : alloc.vec.Vec store.Data} (e : a.val = s.handed.val.set p d) :
    Stands P { s with handed := a } { y with handed := Function.update y.handed p v } :=
  { h with handed := e ▸ isVec_set (R := fun p => IsVec (deg P) 1 (step P p).ring (step P p).count.val) h.handed hd }

end Refine.SeedEngine.Batch
