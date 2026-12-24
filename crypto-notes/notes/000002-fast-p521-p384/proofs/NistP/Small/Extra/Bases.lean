import NistP.Small.Check.ExtraBases
import NistP.Small.Extra.Halves
import NistP.Small.ApiReal
/-! # What bases, the sum after it and verify_multiples give -/
namespace NistP.Small
variable [rt : Routines]
open Classical Finset NistP.SmallBase Expect
open NistP.SmallBase.Trace (real RTree)
set_option exponentiation.threshold 600
variable {C : Curve} {K : Consts} {ι : ℕ → List ℕ} {R : C.S}
local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R

theorem after_holds {n t r} (N : ∀ x ∈ n, (D).pre x.1 x.2) (h : RTree.Holds (D) t r) : (after n t).Holds (D) r := by
  cases t
  exacts [⟨List.forall_mem_append.2 ⟨N, h.1⟩, h.2⟩, ⟨List.forall_mem_append.2 ⟨N, h.1⟩, h.2⟩, h]

omit rt in
theorem States.append : ∀ {l l' : List C.Point} {r r'}, States l r → States l' r' → States (l ++ l') (r ++ r')
  | [], _, _, _, h, h' => by cases h; exact h'
  | _ :: _, _, _, _, ⟨σ, η, t, H, _, e, rfl, h⟩, h' => ⟨σ, η, t, H, _, e, rfl, h.append h'⟩
omit rt in
theorem States.split : ∀ {l l' : List C.Point} {r}, States (l ++ l') r → States l (r.take (4 * l.length)) ∧ States l' (r.drop (4 * l.length))
  | [], _, _, h => ⟨rfl, h⟩
  | _ :: _, _, _, ⟨σ, η, t, H, _, e, rfl, h⟩ => ⟨⟨σ, η, t, H, _, e, rfl, h.split.1⟩, h.split.2⟩
omit rt in
theorem States.nth : ∀ {l : List C.Point} {r}, States l r → ∀ i, i < l.length → ∃ σ η t H : C.F, Entered (l.getD i 0) σ η t H ∧
    r.getD (4 * i + 0) [0] = [σ.val] ∧ r.getD (4 * i + 1) [0] = [η.val] ∧ r.getD (4 * i + 2) [0] = [t.val] ∧ r.getD (4 * i + 3) [0] = [H.val]
  | _ :: _, _, ⟨σ, η, t, H, _, e, rfl, _⟩, 0, _ => ⟨σ, η, t, H, e, rfl, rfl, rfl, rfl⟩
  | _ :: _, _, ⟨_, _, _, _, _, _, rfl, h⟩, i + 1, hi => h.nth i (by simpa using hi)

variable (k : K.Of C R)
include k

theorem entering_real {x y : ℕ} {bad go} {Q : List (List ℕ) → Prop} (hb : (¬ ∃ P, At C x y P) → ∃ r, RTree.Holds (D) bad r ∧ Q r)
    (hg : ∀ P (o σ η t H : C.F), At C x y P → Opened K P σ η t H → ∃ r, RTree.Holds (D) (go [[0], [o.val], [0], [1], [σ.val], [η.val], [t.val], [H.val]]) r ∧ Q r) :
    ∃ r, (entering (S) K [x] [y] bad go).Holds (D) r ∧ Q r := by
  simp only [entering, num_real, k.p, with_real, show ∀ a b, f (S) "below" [[a], [b]] = [if a < b then 1 else 0] from fun _ _ => rfl]
  by_cases hx : x < C.p; swap
  · obtain ⟨r, a, b⟩ := hb fun ⟨_, h⟩ => hx h.1
    exact ⟨r, fork_if (by simp) (fun c => absurd c hx) fun _ => a, b⟩
  by_cases hy : y < C.p; swap
  · obtain ⟨r, a, b⟩ := hb fun ⟨_, h⟩ => hy h.2.1
    exact ⟨r, fork_if (by simp) (fun _ => fork_if (by simp) (fun c => absurd c hy) fun _ => a) fun c => absurd hx c, b⟩
  obtain ⟨σ, η, t, H, ct, en⟩ := curveTest_real (R := R) (K := K) (ι := laid [(10, [x]), (11, [y]), (13, [K.b])] (S).inp) hx hy rfl rfl (congrArg ([·]) k.b)
  obtain ⟨v, n⟩ := vals_of ct ⟨_, _, rfl⟩
  rw [v, nth_real]
  simp only [List.getD_cons_succ, List.getD_cons_zero, zero_real, ZMod.val_eq_zero, offBy_zero]
  by_cases on : (y : C.F) ^ 2 = (x : C.F) ^ 3 + -3 * x + C.b; swap
  · obtain ⟨r, a, b⟩ := hb fun ⟨_, h⟩ => on h.2.2.eqn
    exact ⟨r, fork_if (by simp) (fun _ => fork_if (by simp) (fun _ => fork_if n (fun c => absurd c on) fun _ => a) fun c => absurd hy c) fun c => absurd hx c, b⟩
  obtain ⟨P, hP⟩ := Curve.exists_isAff_of_eqn on
  obtain ⟨r, a, b⟩ := hg P _ σ η t H ⟨hx, hy, hP⟩ (en P hP)
  exact ⟨r, fork_if (by simp) (fun _ => fork_if (by simp) (fun _ => fork_if n (fun _ => a) fun c => absurd on c) fun c => absurd hy c) fun c => absurd hx c, b⟩

theorem sharing_real {count} (hc : 1 ≤ 6 / count) {bad go} {Q : List (List ℕ) → Prop} : ∀ (pts : List (ℕ × ℕ)) (j : ℕ) {l A teeth start}, States l teeth → (j ≠ 0 → States [A, A] start) →
    ((¬ ∀ x ∈ pts, ∃ P, At C x.1 x.2 P) → ∃ r, RTree.Holds (D) bad r ∧ Q r) →
    (∀ Bs teeth start, List.Forall₂ (fun x P => At C x.1 x.2 P) pts Bs → States (l ++ Bs.flatMap (shareOf K.across (6 / count) false)) teeth →
      (j ≠ 0 ∨ Bs ≠ [] → let A := if j = 0 then 2 • Bs.headD 0 else A; States [A, A] start) → ∃ r, RTree.Holds (D) (go teeth start) r ∧ Q r) →
    ∃ r, (sharing (S) K count bad go j (pts.map fun x => ([x.1], [x.2])) teeth start).Holds (D) r ∧ Q r
  | [], j, _, _, _, _, t, s, _, hg => hg [] _ _ .nil (by simpa using t) fun c => by have c : j ≠ 0 := by simpa using c
                                                                                    simpa [c] using s c
  | x :: pts, j, l, A, teeth, start, t, s, hb, hg => by
    refine entering_real k (fun c => hb fun a => c (a x (by simp))) fun B o σ η u H hB e => ?_
    obtain ⟨r, st, p⟩ := piece_real (ι := laid ((List.range 4).map fun i => (40 + i, kept (S) [[0], [o.val], [0], [1], [σ.val], [η.val], [u.val], [H.val]] (4 + i))) (S).inp) k (j := j) hc hB.2.2.ne_zero e
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    obtain ⟨v, n⟩ := vals_of p ⟨_, _, rfl⟩
    obtain ⟨s1, s2⟩ := States.split st
    simp only [List.length_map, List.length_range] at s1 s2
    simp only [with_real, v, List.tail_cons]
    obtain ⟨r, a, b⟩ := sharing_real hc pts (j + 1) (A := if j = 0 then 2 • B else A) (start := if j = 0 then r.drop (4 * (6 / count)) else start) (t.append s1)
      (fun _ => by split <;> rename_i c; exacts [by simpa [c] using s2, s c]) (fun c => hb fun a => c fun y hy => a y (by simp [hy])) fun Bs teeth start f t s =>
        hg (B :: Bs) teeth start (.cons hB f) (by simpa [shareOf] using t) fun _ => by simpa using s
    exact ⟨r, after_holds n a, b⟩

/-- bases refuses unless all points are on the curve, and else gives the table of their teeth. -/
theorem basesOf_real {pts : List (ℕ × ℕ)} (hc : pts.length ∈ [2, 3, 6]) {bad go} {Q : List (List ℕ) → Prop} (hb : (¬ ∀ x ∈ pts, ∃ P, At C x.1 x.2 P) → ∃ r, RTree.Holds (D) bad r ∧ Q r)
    (hg : ∀ (B : ℕ → C.Point) tables, (∀ j (h : j < pts.length), At C pts[j].1 pts[j].2 (B j)) → (∀ l rest, (∀ a ∈ l, a.1 < 24) → HasTeeth (laid (l ++ tables) rest) (toothOf B pts.length K.across) (2 • B 0)) →
      (∀ a ∈ tables, 24 ≤ a.1 ∧ a.1 < 1000) → ∃ r, RTree.Holds (D) (go tables) r ∧ Q r) :
    ∃ r, (basesOf (S) K (pts.map fun x => ([x.1], [x.2])) bad go).Holds (D) r ∧ Q r := by
  rw [basesOf, List.length_map]
  refine sharing_real k (by revert hc; generalize pts.length = n; decide +revert) pts 0 (l := []) (A := 0) rfl (by simp) hb fun Bs teeth start on t s => ?_
  have lb := on.length_eq
  replace s := s (.inr (by rintro rfl; simp [lb] at hc))
  have all : Bs.flatMap (shareOf K.across (6 / pts.length) false) = (List.range 6).map (toothOf (Bs.getD · 0) pts.length K.across) := by
    rw [lb] at hc ⊢
    match Bs, hc with
    | [_, _], _ | [_, _, _], _ | [_, _, _, _, _, _], _ => simp [shareOf, toothOf, List.range_succ]
  simp only [List.nil_append, all, if_true] at t s
  generalize hl : ((12, _) :: _ : List (ℕ × List ℕ)) = L
  have at' (h) (hh : h < 28) : laid L (S).inp (40 + h) = if h < 24 then teeth.getD (4 * sixOrder.getD (h / 4) 0 + h % 4) [0] else start.getD (h % 4) [0] := by
    rw [← hl, laid, List.lookup_cons, show (40 + h == 12) = false by simp; omega, lookup_range _ _ _ _ hh]; rfl
  have sm := k.small
  obtain ⟨_, ⟨Z, l, q, len, rfl, o⟩, c⟩ := bases_real (R := R) (ι := laid L (S).inp) (T := toothOf (Bs.getD · 0) pts.length K.across) (A := 2 • Bs.getD 0 0) (fun i hi => by
      have m : sixOrder.getD i 0 < 6 := by revert i; decide
      obtain ⟨σ, η, u, H, e, a⟩ := t.nth _ (by simpa using m)
      have g (j) (hj : j < 4) : laid L (S).inp (40 + (4 * i + j)) = teeth.getD (4 * sixOrder.getD i 0 + j) [0] := by
        rw [at' _ (by omega), if_pos (by omega), show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega]
      exact ⟨σ, η, u, H, by rwa [List.getD_eq_getElem _ _ (by simpa using m), List.getElem_map, List.getElem_range] at e, ⟨(g 0 (by decide)).trans a.1, (g 1 (by decide)).trans a.2.1⟩, (g 2 (by decide)).trans a.2.2.1, (g 3 (by decide)).trans a.2.2.2⟩)
    (by obtain ⟨σ, η, u, H, e, a⟩ := s.nth 0 (by simp)
        exact ⟨σ, η, u, H, by cases Bs <;> simpa using e, ⟨(at' 24 (by decide)).trans a.1, (at' 25 (by decide)).trans a.2.1⟩, (at' 26 (by decide)).trans a.2.2.1, (at' 27 (by decide)).trans a.2.2.2⟩)
    fun _ => ⟨2 ^ 256, hl ▸ rfl, Nat.two_pow_pos _, by omega⟩
  obtain ⟨v, n⟩ := vals_of c ⟨_, _, rfl⟩
  simp only [with_real, v]
  generalize ht : ((26, _) :: _ : List (ℕ × List ℕ)) = T
  obtain ⟨r, a, b⟩ := hg (Bs.getD · 0) T (fun j h => by simpa [lb ▸ h] using on.get h (lb ▸ h)) (fun p rest hp => by
    have skip (h) (c : 24 ≤ h) : laid (p ++ T) rest h = laid T rest h := by
      rw [laid, List.lookup_append, List.lookup_eq_none_iff.2 fun a ha => by have := hp a ha; simp; omega]; rfl
    have six : sixPlaces.length = 32 ∧ ∀ e < 32, e ∈ sixPlaces := by decide +kernel
    have ix (e) (he : e < 32) : sixPlaces.idxOf e < l.length := (List.idxOf_lt_length_of_mem (six.2 e he)).trans_eq (six.1.trans len.symm)
    have fl (F : ℕ → ℕ) : f (S) "table" ((List.range 32).map fun e => [F e]) = (List.range 32).map F := by
      show List.flatten _ = _
      generalize List.range 32 = L; induction L <;> simp [*]
    have tail := listed_at (l ++ [q, (Z ^ 2, Z ^ 3)]) []
    rw [List.append_nil] at tail
    have t32 := tail 32 (by simp [len])
    have t33 := tail 33 (by simp [len])
    simp only [List.getElem_append, len, lt_irrefl, dite_false, show ¬ 33 < 32 by decide] at t32 t33
    refine ⟨Z, (List.range 32).map fun e => l.getD (sixPlaces.idxOf e) (0, 0), q, by simp, fun m hm => ?_, ?_, ?_, fun z => ⟨⟨by simp, fun e he => ?_⟩, (o z).2⟩⟩
    · obtain rfl : m = 0 := by omega
      rw [skip _ (by decide), skip _ (by decide), ← ht]
      simp only [List.getD_cons_zero, List.map_map]
      constructor <;> refine Eq.trans ?_ (fl _) <;> refine congrArg (f (S) "table") (List.map_congr_left fun e he => ?_) <;>
        simp [nth_real, add_comm 1, listed_at l _ _ (ix e (List.mem_range.1 he)), ix e (List.mem_range.1 he)]
    · rw [Paired, skip _ (by decide), skip _ (by decide), ← ht]
      simp [laid, List.lookup, kept_real, t33]
    · rw [Paired, skip _ (by decide), skip _ (by decide), ← ht]
      simp [laid, List.lookup, kept_real, t32]
    · have he : e < 32 := by simpa using he
      have := (o z).1.get (List.idxOf_lt_length_of_mem (six.2 e he)) (ix e he)
      simpa [ix e he] using this) (by simp [← ht])
  exact ⟨r, after_holds n a, b⟩

theorem halfSum_real (lt : (K.shape 0).columns < K.across) (G : HasPublic C K ι 300 C.G) {tables T} {A : C.Point} (hc : ∀ l rest, (∀ a ∈ l, a.1 < 24) → HasTeeth (laid (l ++ tables) rest) T A)
    (low : ∀ a ∈ tables, 24 ≤ a.1 ∧ a.1 < 1000) {g u : ℕ} (hg : g < C.n) (hu : u < 2 ^ 576) :
    ∃ (E : C.F) (v : C.F × C.F), (halfSum (S) K tables [g] [u]).2 = [[0], [(E ^ 2).val], [v.1.val], [v.2.val], [(E ^ 2).val], [(E ^ 3).val]] ∧ (∀ x ∈ (halfSum (S) K tables [g] [u]).1, (D).pre x.1 x.2) ∧
      Arrived ((2 * g : C.S) • C.G + (2 ^ K.across • A + spanned T K.across u)) E v := by
  obtain ⟨vd, nd⟩ := vals_of (halves_real (ι := laid [(12, [g])] (S).inp) k rfl hg) ⟨_, _, rfl⟩
  obtain ⟨t, ht, de⟩ := G
  obtain ⟨np, pk, -⟩ := picking_real (R := R) k (u := g + 2 ^ (K.shape 0).columns) (u' := g + 2 ^ (K.shape 0).columns) false ht ht.1 de nofun
    (n := (K.shape 0).count * (K.shape 0).columns) (ds := digitsOf C (K.shape 0) (g + 2 ^ (K.shape 0).columns) ++ [0]) (by simp) (by simp)
  simp only [halfSum, with_real, vd, List.tail_cons]
  obtain ⟨E, v, ts, s⟩ := halvesSum_real (ι := laid ((11, [u]) :: tables) (picking (S) K ((digitsOf C (K.shape 0) (g + 2 ^ (K.shape 0).columns) ++ [0]).map ([·]))
    ((K.shape 0).count * (K.shape 0).columns))) k lt ht.1 (hc [(11, [u])] _ (by simp)) hg rfl hu fun j hj => by
      have no (i) : ((11, [u]) :: tables).lookup (1000 + i) = none :=
        List.lookup_eq_none_iff.2 (List.forall_mem_cons.2 ⟨by simp; omega, fun a ha => by have := low a ha; simp; omega⟩)
      simp only [laid, no]
      exact pk j hj
  obtain ⟨vs, ns⟩ := vals_of ts ⟨_, _, rfl⟩
  exact ⟨E, v, vs, List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨nd, np⟩, ns⟩, s⟩

omit rt k in
/-- What the calls on combs of several points ask of the constants -/
def Consts.Far (K : Consts) (C : Curve) : Prop := (K.shape 0).columns < K.across ∧ Fits C (wide K.across) ∧ Ahead C (wide K.across) ∧
  K.offset 2 = (wide K.across).ahead C.n + begun K ∧ K.offset 2 + C.n < 2 ^ 576
omit rt k in
instance : Decidable (K.Far C) := by unfold Consts.Far; infer_instance

omit rt k in
theorem sum_zsmul_helper (s : Finset ℕ) (a : ℕ → ℤ) (P : C.Point) : ∑ v ∈ s, a v • P = (∑ v ∈ s, a v) • P := (sum_smul (R := ℤ)).symm

omit rt k in
theorem spanned_one {c} (h : Fits C (wide c)) (a : Ahead C (wide c)) (P : C.Point) {u} (hu : u < C.n) :
    2 ^ c • 2 • P + spanned (fun v => 2 ^ (c * v) • P) c (u + (wide c).ahead C.n) = (2 * u : C.S) • P := by
  rw [← started h a P hu]
  refine congrArg _ (sum_congr rfl fun j _ => congrArg _ ?_)
  rw [Shape.col, Shape.val_plain rfl, ← sum_zsmul_helper]
  refine sum_congr rfl fun v hv => ?_
  have : v < 6 := mem_range.1 hv
  simp [Shape.seg, wide, Shape.first, this, mul_smul, ← natCast_zsmul]

omit rt k in
/-- The pairs m are the points P, [2^(c·6/count)] P and so on. -/
def Multiples (C : Curve) (c : ℕ) (m : List (Bytes × Bytes)) (P : C.Point) : Prop := ∀ j (h : j < m.length), Names C m[j].1 m[j].2 (2 ^ (c * (6 / m.length) * j) • P)

/-- STATUS: given the multiples m of a key, or points of which one is not on the curve, verify_multiples returns 0 exactly for valid signatures. -/
theorem verifyMultiples_real (far : K.Far C) (w : Writable (K.shape 2) true) (G : HasPublic C K ι 300 C.G) {n} {h a b : Bytes} {m : List (Bytes × Bytes)} (hc : m.length ∈ [2, 3, 6])
    (e2 : ι 2 = values h) (l : h.length = n) (e5 : ι 5 = values a) (e6 : ι 6 = values b) (la : a.length = C.bytes) (lb : b.length = C.bytes)
    (em : ∀ j (h : j < m.length), ι (if j = 0 then 3 else 60 + 2 * j) = values m[j].1 ∧ ι (if j = 0 then 4 else 61 + 2 * j) = values m[j].2 ∧ m[j].1.length = C.bytes ∧ m[j].2.length = C.bytes)
    (right : (∀ x ∈ m, ∃ P, Names C x.1 x.2 P) → ∃ P, Multiples C K.across m P) :
    (verifyMultiples (S) K m.length n).Holds (D) [[if ∃ P, Multiples C K.across m P ∧ Valid C P h a b then 0 else 1]] := by
  suffices ∃ r, (verifyMultiples (S) K m.length n).Holds (D) r ∧ r = [[if ∃ P, Multiples C K.across m P ∧ Valid C P h a b then 0 else 1]] by obtain ⟨_, a, rfl⟩ := this; exact a
  have pos : 0 < m.length := by revert hc; generalize m.length = n; decide +revert
  have e : ((List.range m.length).map fun j => if j = 0 then (load (S) K 3, load (S) K 4) else (load (S) K (60 + 2 * j), load (S) K (61 + 2 * j))) =
      (m.map fun x => (beNat x.1, beNat x.2)).map fun x => ([x.1], [x.2]) := List.ext_getElem (by simp) fun j _ hj => by
    obtain ⟨x, y, lx, ly⟩ := em j (by simpa using hj)
    simp only [List.getElem_map, List.getElem_range, ← load_real (R := R) x (lx.trans k.size.symm), ← load_real (R := R) y (ly.trans k.size.symm)]
    split <;> rfl
  rw [verifyMultiples, e]
  refine basesOf_real k (by simpa using hc) (fun c => ⟨_, status_holds 1, congrArg (fun a => [[a]]) (if_neg fun ⟨P, z, _⟩ => c fun x hx => ?one).symm⟩) fun B tables on hc' low => ⟨_, ?two, rfl⟩
  case one =>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    exact ⟨_, z j hj⟩
  simp only [List.length_map, List.getElem_map] at on hc'
  obtain ⟨P, hP⟩ := right fun x hx => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx; exact ⟨_, on j hj⟩
  have p0 : Names C m[0].1 m[0].2 P := by simpa using hP 0 pos
  have one {Q} (q : Multiples C K.across m Q) : Q = P := (show Names C m[0].1 m[0].2 Q by simpa using q 0 pos).2.2.point_eq p0.2.2
  have same : (∃ Q, Multiples C K.across m Q ∧ Valid C Q h a b) ↔ ∃ Q, Names C m[0].1 m[0].2 Q ∧ Valid C Q h a b :=
    ⟨fun ⟨_, q, v⟩ => ⟨P, p0, one q ▸ v⟩, fun ⟨_, q, v⟩ => ⟨P, hP, q.2.2.point_eq p0.2.2 ▸ v⟩⟩
  obtain ⟨e3, e4, lx, ly⟩ := em 0 pos
  have V := verify_real (R := R) k w G e2 l e3 e4 e5 e6 lx ly la lb
  simp only [same]
  refine scalars'_real k e2 l e5 e6 la lb (fun c => ⟨fun ⟨_, _, z⟩ => c ⟨z.1, z.2.1⟩, status_holds 1⟩) fun N k₁ k₂ ra rb hN hv => ?_
  obtain ⟨lt, fit, ah, off, room⟩ := far
  have l2 := hv.2.1
  have eu : f (S) "add" [[k₂], (S).num (K.offset 2 - begun K)] = [k₂ + (wide K.across).ahead C.n] := by
    rw [num_real, add_real, Nat.mod_eq_of_lt (by omega), off, Nat.add_sub_cancel]
  obtain ⟨E, v, vs, ns, s⟩ := halfSum_real (R := R) k lt G hc' low hv.1 (u := k₂ + (wide K.across).ahead C.n) (by omega)
  have b (j) (hj : j < m.length) : B j = 2 ^ (K.across * (6 / m.length) * j) • P := (on j hj).2.2.point_eq (hP j hj).2.2
  have t : spanned (toothOf B m.length K.across) K.across (k₂ + (wide K.across).ahead C.n) = spanned (fun v => 2 ^ (K.across * v) • P) K.across (k₂ + (wide K.across).ahead C.n) :=
    sum_congr rfl fun j _ => congrArg _ (sum_congr rfl fun v hv => congrArg _ (by
      rw [toothOf, b _ (by revert hc; have := mem_range.1 hv; generalize m.length = n; revert n; interval_cases v <;> decide), smul_smul, ← pow_add, mul_assoc, ← mul_add, Nat.mod_add_div]))
  rw [t, b 0 pos, mul_zero, pow_zero, one_smul, spanned_one fit ah P l2] at s
  simp only [eu, vs, nth_real, kept_real, zero_real, List.getD_cons_succ, List.getD_cons_zero, ZMod.val_eq_zero]
  refine fork_if (List.forall_mem_append.2 ⟨hN, ns⟩) (fun _ => V) fun z => ?_
  simp only [valid_iff p0 ra rb, matches_iff ra.1 ra.2 rb.1 rb.2 hv (.of s) z]
  exact comparing_real k (by simp) ra.1 ra.2 _ z

end NistP.Small

namespace NistP.Small.Expect
open NistP.SmallBase NistP.SmallBase.Trace
variable {α δ β ε : Type} {S : Sig α δ} {T : Sig β ε} {φ : α → β} {g : δ → ε} (K : Consts)

theorem after_map (n) (t : RTree δ) : (after n t).map g = after (onNeeds g n) (t.map g) := by cases t <;> simp [after, RTree.map]

variable (H : SigHom S T φ g)
include H

theorem entering_map (x y) {bad go go'} (hg : ∀ v, RTree.map g (go v) = go' (v.map g)) : (entering S K x y bad go).map g = entering T K (g x) (g y) (bad.map g) go' := by
  have a := run_map K H 9 [(10, x), (11, y), (13, S.num K.b)] H.inp
  simp only [program, pairs, List.map_cons, List.map_nil, H.num] at a
  simp only [entering, a, vals_map, needs_map, nth_map H, RTree.map, hg, isZero, f_map H, List.map_cons, List.map_nil, H.num]

theorem piece_map (c j) : (piece S K c j).map g = piece T K c j := by
  have e : ([40, 41, 42, 43].map fun h => T.cast (T.inp h)) = ([40, 41, 42, 43].map fun h => S.cast (S.inp h)).map φ := by simp [H.cast, H.inp]
  have z (l : List _) (i) : (l.map φ).getD i T.zero = φ (l.getD i S.zero) := by simp [← H.toHom.zero]
  simp only [piece, e, z, H.toHom.entry6, ← apply_ite (List.map φ), state_map H, share_map H.toHom]
  simp [RTree.map, f_map H, all_map H, fine_map H, H.get, List.map_flatMap, List.flatMap_map, Plane.map, H.toHom.add]

theorem sharing_map (c) {bad go go'} (hg : ∀ a b, RTree.map g (go a b) = go' (a.map g) (b.map g)) : ∀ (l : List (δ × δ)) j a b,
    (sharing S K c bad go j l a b).map g = sharing T K c (bad.map g) go' j (l.map (both g)) (a.map g) (b.map g)
  | [], _, _, _ => hg ..
  | x :: l, j, a, b => entering_map K H _ _ fun v => by
    have p := piece_map K (with_hom H ((List.range 4).map fun i => (40 + i, kept S v (4 + i))) H.inp) c j
    simp only [pairs, List.map_map, Function.comp_def, ← kept_map H] at p
    simp only [after_map, sharing_map c hg l, ← p, needs_map, vals_map, List.map_append, List.map_take, List.map_tail, apply_ite (List.map g), List.map_drop]

theorem basesOf_map (l) {bad go go'} (hg : ∀ t, RTree.map g (go t) = go' (pairs g t)) : (basesOf S K l bad go).map g = basesOf T K (l.map (both g)) (bad.map g) go' := by
  rw [basesOf, basesOf, List.length_map]
  refine sharing_map K H _ (fun a b => ?_) l 0 [] []
  have c := run_map K H 23 ((12, S.num (2 ^ 256)) :: (List.range 28).map fun h => (40 + h, if h < 24 then kept S a (4 * sixOrder.getD (h / 4) 0 + h % 4) else kept S b (h % 4))) H.inp
  simp only [program, pairs, List.map_cons, H.num, List.map_map, Function.comp_def, apply_ite g, ← kept_map H] at c
  simp only [c]
  simp only [after_map, needs_map, vals_map, hg, pairs, List.map_cons, List.map_nil, kept_map H, nth_map H, f_map H, List.map_map, Function.comp_def]

theorem halfSum_map (l a b) : halfSum T K (pairs g l) (g a) (g b) = (onNeeds g (halfSum S K l a b).1, (halfSum S K l a b).2.map g) := by
  have d := run_map K H 24 [(12, a)] H.inp
  have s (ds m) := run_map K H 25 ((11, b) :: l) (picking_map K H ds m)
  simp only [program, pairs, List.map_cons, List.map_nil] at d s
  simp only [halfSum, pairs, d, vals_map, ← List.map_tail, s, needs_map, List.map_append, pickNeeds_map K H]

theorem verifyMultiples_map (c n) : (verifyMultiples S K c n).map g = verifyMultiples T K c n := by
  rw [verifyMultiples, verifyMultiples, basesOf_map K H, status_map H]
  · congr 1
    simp only [List.map_map]
    exact List.map_congr_left fun j _ => by simp only [Function.comp]; split <;> simp [both, load_map H]
  intro t
  refine scalars_map K H n (status_map H 1) fun N r u2 u1 => ?_
  have e : f T "add" [g u2, T.num (K.offset 2 - begun K)] = g (f S "add" [u2, S.num (K.offset 2 - begun K)]) := by simp [f_map H, H.num]
  simp only [e, halfSum_map K H, RTree.map, List.map_append, isZero, nth_map H, kept_map H, verify_map K H, comparing_map K H, List.map_nil]
  simp only [f_map H, List.map_cons, List.map_nil]

end NistP.Small.Expect
