import Aggregate.Circuit.Proof.Fidelity.OpenClose
import Aggregate.Circuit.Proof.Fidelity.OpenLast

open Classical
open Finset hiding val

namespace Aggregate.Iop.Fidelity.Opening

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Inner Aggregate.Iop.Inner.Open
open Aggregate.Iop.Fidelity.Walk hiding rounds val
open Aggregate.Iop.Fidelity.Top (Tied)
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {lb : R → ℕ → R}

local notation "val" => Walk.val

theorem capOf_map {α β : Type} (f : α → β) (q d : ℕ) (w : List α) :
    (capOf q d w).map (List.map f) = capOf q d (w.map f) := by
  have e : digestsOf (2 ^ capBits q d) (w.map f) = (digestsOf (2 ^ capBits q d) w).map (List.map f) := by
    simp [digestsOf, List.map_take, List.map_drop]
  rw [capOf, capOf, e]
  unfold capOrder
  rw [List.length_map]
  split_ifs
  · rfl
  · rw [List.map_map]
    exact List.map_congr_left fun i _ => (List.getD_map _ [] (List.map f)).symm

variable (X σ) in
def Rose (S : Sched) (salt : ℕ → Lc R) (cap : List (Lc R)) (qs : List (Qv R)) (i tr : ℕ) : Prop :=
  ∀ v ∈ qs, cap.length = 7 * 2 ^ capBits (S.tree tr).2.1 (S.tree tr).1 →
    Climbed X S (fun l => vk σ (salt l)) (cap.map (vk σ)) ((v.opn i tr).read σ)

theorem Done.rose (h1 : σ (stmt 0) = 1) {S : Sched} {salt} {n rate queries words trees c q₀ fld qs}
    (h : Done X σ salt (querySet X.O S n rate queries words trees) c q₀ fld qs) (i : ℕ)
    (hi : i < trees.length) {tr : ℕ} {cap : List (Lc R)} (ht : S.tree tr = (n + rate, queries, trees[i].wd))
    (hc : trees[i].cap = capOf queries (n + rate) cap) : Rose X σ S salt cap qs i tr := by
  intro v hv hl
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  obtain ⟨a, b, d⟩ := h.2 j (h.1 ▸ hj)
  obtain ⟨d1, d2⟩ := d ⟨i, hi⟩
  simp only [rowAt, List.getD_eq_getElem _ _ hj] at b d1 d2
  simp only [Climbed, Opn.read, Qv.opn, ht, b] at hl ⊢
  refine ⟨by simpa using hl, d1, a, ?_⟩
  simp only [querySet, Fin.getElem_fin, hc, capOf_map, vk_eq (ev_const h1 _)] at d2
  exact d2

variable (σ) in
def Lie (c : Open.Code) (q₀ : ℕ) (fld : ℕ → ℕ) (qs : List (Qv R)) : Prop :=
  qs.length = c.queries ∧ ∀ j < c.queries, spelled σ (qs.getD j {}).bits = c.pos j (fld (q₀ + j))

theorem Done.lie {salt s c q₀ fld qs} (h : Done X σ salt s c q₀ fld qs) : Lie σ c q₀ fld qs :=
  ⟨h.1, fun j hj => (h.2 j hj).2.1⟩

variable (φ σ) in
def RingIs (g : Red R) (n k : ℕ) (w : (ℕ → E4) → E4) : Prop :=
  ∀ r, w r = ringWeight (n + k) (vals φ σ g.ch 0, vals φ σ g.ch 1) (vals φ σ g.rho)
    (Open.mix n r (shift n (vals φ σ g.col)))

theorem RingIs.at {g : Red R} {n k w} (h : RingIs φ σ g n k w) (r : ℕ → E4) {p col : List (Lc R)}
    (hp : p.length = n) (hr : ∀ b < n, r b = vals φ σ p b) (hc : vals φ σ col = vals φ σ g.col) :
    w r = ringWeight (n + k) (vals φ σ g.ch 0, vals φ σ g.ch 1) (vals φ σ g.rho) (vals φ σ (p ++ col)) := by
  rw [h r, ringWeight, ringWeight]
  refine sum_congr rfl fun i _ => congrArg _ (eqPt_congr (fun _ _ => rfl) fun b _ => ?_)
  rw [V.vals_append, hp, Open.mix, shift, hc]
  split_ifs with h1 h2
  · exact hr b h1
  · rfl
  · omega

noncomputable def rowExt (k : ℕ) (row : List K) (p : ℕ → E4) : E4 :=
  Open.ext k (fun i => Ran.e4 fun l => row.getD (4 * i + l) 0) p

def Has (c : Open.Code) (n rate queries : ℕ) : Prop := c.n = n ∧ c.rate = rate ∧ c.queries = queries

theorem coded {S : Sched} {c : Open.Code} {n rate queries words} {trees : List (Opened R)}
    (h : Has c n rate queries) (f : SetFits n rate queries) :
    Coded (querySet X.O S n rate queries words trees) c := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, f.1, f.2⟩

theorem prod_prefix (u w : List (Lc R)) :
    ∏ b ∈ range u.length, vals φ σ (u ++ w) b = (u.map (val φ σ)).prod := by
  rw [V.prod_vals]
  exact prod_congr rfl fun b hb => by rw [V.vals_append, if_pos (mem_range.1 hb)]

variable (X φ σ) in
def ClosingOk (S : Sched) (salt : ℕ → Lc R) (c1 c2 c3 : List (Lc R)) (g0 g1 : Red R) (t : Tape R)
    (ids₁ ids₂ ids₃ : Finset ℕ) (k0 k1 kA kB : Open.Code) (r : Out R) : Prop :=
  let fld0 := fldOf X σ t.b0.d.words k0.queries
  let fld1 := fldOf X σ t.b1.d.words (kA.queries + k1.queries)
  let fld2 := fldOf X σ t.b2.words kB.queries
  let ptA := bindPt kA.n (ys φ σ t.b0.d) 0
  let ptB := bindPt kB.n (ys φ σ t.b1.d) 0
  let ptC := bindPt 0 (ys φ σ t.b2) 0
  let words := fun (qs : List (Qv R)) (i j k : ℕ) => (rowAt σ qs i j).getD k 0
  (r.capA = t.b0.cap ∧ r.capB = t.b1.cap) ∧
  (Rose X σ S salt c1 r.set0 0 1 ∧ Rose X σ S salt r.capA r.setA 0 4 ∧ Rose X σ S salt c2 r.set1 0 2 ∧
    Rose X σ S salt c3 r.set1 1 3 ∧ Rose X σ S salt r.capB r.setB 0 5) ∧
  (Lie σ k0 0 fld0 r.set0 ∧ Lie σ kA 0 fld1 r.setA ∧ Lie σ k1 kA.queries fld1 r.set1 ∧
    Lie σ kB 0 fld2 r.setB) ∧
  ((∀ b, kA.n ≤ b → b < k0.n → ptA b ≠ 0) ∧ (ptB kA.n ≠ 1 ∧ ∀ b, kB.n ≤ b → b < kA.n + 1 → ptB b ≠ 0) ∧
    (∀ b, 0 ≤ b → b < kB.n → ptC b ≠ 0) ∧ Open.ext kB.n (vals φ σ t.fin) ptC ≠ 0) ∧
  ∀ (w0 w1 : (ℕ → E4) → E4) (y0 y1 yA yB : ℕ → E4) (zA zC : E4),
    RingIs φ σ g0 k0.n S.g0.kappa w0 → RingIs φ σ g1 k1.n S.g1.kappa w1 →
    (∀ j < k0.queries, y0 (k0.pos j (fld0 (0 + j))) =
      colSum ids₁ S.g0.kappa (vals φ σ g0.col) (words r.set0 0 j)) →
    (∀ j < kA.queries, yA (kA.pos j (fld1 (0 + j))) =
      rowExt S.a.fold (rowAt σ r.setA 0 j) (drop kA.n ptA)) →
    (∀ j < k1.queries, y1 (k1.pos j (fld1 (kA.queries + j))) =
      colSum ids₂ S.g1.kappa (vals φ σ g1.col) (words r.set1 0 j) +
        colSum ids₃ S.g1.kappa (vals φ σ g1.col) (words r.set1 1 j)) →
    (∀ j < kB.queries, yB (kB.pos j (fld2 (0 + j))) =
      rowExt S.b.fold (rowAt σ r.setB 0 j) (drop kB.n ptB)) →
    let RA := next (afterQueries Fields.cm ⟨val φ σ g0.h, w0, y0, k0⟩ none zA fld0 (val φ σ t.b0.d.gamma))
      (t.b0.d.ms.map (tv φ σ)) kA.n k0.n ptA (val φ σ t.b0.z) (val φ σ t.b0.v) (val φ σ t.b0.d.gamma) yA kA
    let RB := next (afterQueries Fields.cm RA (some ⟨val φ σ g1.h, w1, y1, k1⟩) (val φ σ t.zj) fld1
      (val φ σ t.b1.d.gamma)) (t.b1.d.ms.map (tv φ σ)) kB.n (kA.n + 1) ptB (val φ σ t.b1.z)
      (val φ σ t.b1.v) (val φ σ t.b1.d.gamma) yB kB
    let s := afterQueries Fields.cm RB none zC fld2 (val φ σ t.b2.gamma)
    s.2 ptC * Open.ext kB.n (vals φ σ t.fin) ptC = after (t.b2.ms.map (tv φ σ)) s.1

theorem added_one {s : QuerySet R} {a} (h : s.trees = [a]) (lo hi qs j) :
    added X φ σ s lo hi qs j = φ (rowSum X σ s.words a lo hi (rowAt σ qs 0 j)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, trees⟩ := s
  obtain rfl : trees = [a] := h
  exact Fin.sum_univ_one _

theorem added_two {s : QuerySet R} {a b} (h : s.trees = [a, b]) (lo hi qs j) :
    added X φ σ s lo hi qs j = φ (rowSum X σ s.words a lo hi (rowAt σ qs 0 j)) +
      φ (rowSum X σ s.words b lo hi (rowAt σ qs 1 j)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, trees⟩ := s
  obtain rfl : trees = [a, b] := h
  exact Fin.sum_univ_two _

theorem drop_shift (n : ℕ) (f : ℕ → E4) : drop n (shift n f) = f :=
  funext fun b => by simp [drop, shift]

theorem spec_closing (T : Tied X φ lb) (HR : RoundClaims X σ) (HP : PathClaims X σ) (HI : IndexClaims X σ)
    (HQ : QueryClaim X σ) (salt) (S : Sched) (c1 c2 c3 : List (Lc R)) (g0 g1 : Red R) (t : Tape R)
    {ids₁ ids₂ ids₃ : Finset ℕ} {l₁ l₂ l₃ : List ℕ} (o0 : S.g0.oracles = [l₁]) (o1 : S.g1.oracles = [l₂, l₃])
    (i1 : Lists l₁ ids₁ S.g0.kappa) (i2 : Lists l₂ ids₂ S.g1.kappa) (i3 : Lists l₃ ids₃ S.g1.kappa)
    (hb : ∀ x < 2 ^ 32, omega X S.basis x = Fields.cm x) (k0 k1 kA kB : Open.Code)
    (h0 : Has k0 S.g0.logMsg S.g0.rate S.g0.queries) (h1 : Has k1 S.g1.logMsg S.g1.rate S.g1.queries)
    (hA : Has kA S.g1.logMsg S.a.rate S.a.queries) (hB : Has kB S.last S.b.rate S.b.queries)
    (f0 : SetFits S.g0.logMsg S.g0.rate S.g0.queries) (f1 : SetFits S.g1.logMsg S.g1.rate S.g1.queries)
    (fA : SetFits S.g1.logMsg S.a.rate S.a.queries) (fB : SetFits S.last S.b.rate S.b.queries)
    (n0 : S.g1.logMsg + S.a.fold = S.g0.logMsg) (n1 : S.last + S.b.fold = S.g1.logMsg + 1)
    (n2 : 1 ≤ S.b.fold) (p0 : 0 < S.g0.kappa) (p1 : 0 < S.g1.kappa) (p2 : 0 < S.last) :
    Spec X σ (closing X.O salt S c1 [c2, c3] g0 g1 t) fun r =>
      g0.col.length = S.g0.kappa → g0.rho.length = S.g0.logMsg + S.g0.kappa →
      g1.col.length = S.g1.kappa → g1.rho.length = S.g1.logMsg + S.g1.kappa →
      t.b0.d.ms.length = S.a.fold → t.b1.d.ms.length = S.b.fold → t.b2.ms.length = S.last →
      ClosingOk X φ σ S salt c1 c2 c3 g0 g1 t ids₁ ids₂ ids₃ k0 k1 kA kB r := by
  have L := T.laws
  refine (spec_fixed (φ := φ) t g0 g1).bind fun f => (spec_weights (φ := φ) _ _).bind fun w0 =>
    (spec_weights (φ := φ) _ _).bind fun w1 => (spec_scales (φ := φ) HR f t.fin).bind fun k =>
    (spec_oneSet (φ := φ) L HP HI HQ salt S hb _ k0 (coded h0 f0) _ _ _ _ _ _).bind fun u0 =>
    (spec_sampled (φ := φ) _ _ _ _).bind fun a0 =>
    (spec_twoSets (φ := φ) L HP HI HQ salt S hb _ _ kA k1 (coded hA fA) (coded h1 f1) f k _).bind fun u1 =>
    (spec_sampled (φ := φ) _ _ _ _).bind fun a1 => (V.mul φ _ _).bind fun v =>
    (spec_oneSet (φ := φ) L HP HI HQ salt S hb _ kB (coded hB fB) _ _ _ _ _ _).bind fun u2 =>
    (V.mul φ _ _).bind fun s1 => (V.mul φ _ _).bind fun s2 => (V.mul φ _ _).bind fun a2 =>
    (spec_claims (φ := φ) _ _ _).bind fun x0 => (spec_claims (φ := φ) _ _ _).bind fun x1 =>
    (spec_claims (φ := φ) _ _ _).bind fun x2 => (spec_ladders φ _ _ _ _ _ _).bind fun ring =>
    (V.mul φ _ _).bind fun x => (V.prodList φ _).bind fun y => (V.assertMul φ _ _ _).bind fun _ =>
    .pure fun one hf hy hx hring hx2 hx1 hx0 ha2 hs2 hs1 ⟨hiB, HB, dB, sB⟩ hv ha1
      ⟨hiA, hi1, HA, H1, dA, d1, s1'⟩ ha0 ⟨hi0, H0, d0, s0⟩ hk hw1 hw0 ⟨e0, e1, e2, ec0, ec1⟩
      lc0 lr0 lc1 lr1 m0 m1 m2 => ?_
  obtain ⟨r0, r1, r2, col0, col1⟩ := f
  have len : ∀ {d : Drawn R} {l : List (Lc R)}, (ys φ σ d).reverse = l.map (val φ σ) →
      l.length = d.ms.length := fun e => by simpa [ys] using (congrArg List.length e).symm
  have prd : ∀ {d : Drawn R} {l : List (Lc R)}, (ys φ σ d).reverse = l.map (val φ σ) →
      ((d.ms.map (tv φ σ)).map (·.2.2)).prod = (l.map (val φ σ)).prod := fun e => by
    rw [← e, List.prod_reverse]; rfl
  have l0 := (len e0).trans m0
  have l1 := (len e1).trans m1
  have l2 := (len e2).trans m2
  dsimp only at e0 e1 e2 ec0 ec1 l0 l1 l2
  obtain ⟨r1, top, rfl⟩ : ∃ a b, r1 = a ++ [b] := by
    rcases List.eq_nil_or_concat r1 with h | ⟨a, b, h⟩
    · rw [h] at l1; simp at l1; omega
    · exact ⟨a, b, by simpa using h⟩
  obtain ⟨lo0, loA, lo1, loB, hgv, hlen, hq, higv, htop, hd, hid⟩ := hk
  simp only [Fixed.pt, Fixed.top, List.dropLast_concat, List.getLastD_concat] at *
  obtain ⟨c0l, c0v⟩ := vals_of_map ec0
  obtain ⟨c1l, c1v⟩ := vals_of_map ec1
  have l1' : r1.length + 1 = S.b.fold := by simpa using l1
  have lm : (r2 ++ r1).length = kA.n := by rw [List.length_append, hA.1]; omega
  have lp : (r2 ++ r1 ++ r0).length = k0.n := by rw [List.length_append, lm, hA.1, h0.1]; omega
  have l2' : r2.length = kB.n := l2.trans hB.1.symm
  have eB : ∀ b, Open.mix kB.n (shift 0 (vals φ σ r2)) (shift kB.n (vals φ σ (r1 ++ [top]))) b =
      vals φ σ (r2 ++ (r1 ++ [top])) b := fun b => by
    rw [V.vals_append φ r2, l2', Open.mix, shift, shift]
    split_ifs <;> first | rfl | omega
  have eT : vals φ σ (r2 ++ (r1 ++ [top])) kA.n = val φ σ top := by
    rw [← List.append_assoc, V.vals_append, lm, if_neg (lt_irrefl _), Nat.sub_self]; rfl
  have eA : ∀ b, Open.mix kA.n (Open.mix kB.n (shift 0 (vals φ σ r2)) (shift kB.n (vals φ σ (r1 ++ [top]))))
      (shift kA.n (vals φ σ r0)) b = vals φ σ (r2 ++ r1 ++ r0) b := fun b => by
    rw [V.vals_append φ (r2 ++ r1), lm, Open.mix, eB, shift, ← List.append_assoc,
      V.vals_append φ (r2 ++ r1), lm]
    split_ifs <;> first | rfl | omega
  have eS : shift 0 (vals φ σ r2) = vals φ σ r2 := funext fun b => by simp [shift]
  rw [lp] at hq hlen
  rw [l2'] at hgv
  simp only [ClosingOk, bound_shift e0, bound_shift e1, bound_shift e2, drop_shift]
  refine ⟨⟨trivial, trivial⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨d0.lie, dA.lie, d1.lie, dB.lie⟩, ⟨fun b a c => ?_,
    ⟨?_, fun b a c => ?_⟩, fun b _ c => ?_, ?_⟩, ?_⟩
  · exact d0.rose one 0 (by simp [o0]) (by simp [Sched.tree, o0]) (by simp [o0])
  · exact dA.rose one 0 (by simp) rfl rfl
  · exact d1.rose one 0 (by simp [o1]) (by simp [Sched.tree, o1]) (by simp [o1])
  · exact d1.rose one 1 (by simp [o1]) (by simp [Sched.tree, o1]) (by simp [o1])
  · exact dB.rose one 0 (by simp) rfl rfl
  · have := (hq b c).1
    rwa [← eA, Open.mix, if_neg (by omega)] at this
  · have := eB kA.n
    rw [Open.mix, if_neg (by rw [hA.1, hB.1]; omega), eT] at this
    rw [this]; exact htop.2.1
  · have e := eB b
    rw [Open.mix, if_neg (by omega)] at e
    rcases Nat.lt_succ_iff_lt_or_eq.1 c with c | rfl
    · have := (hq b (by rw [hA.1] at c; rw [h0.1]; omega)).1
      rwa [← eA, Open.mix, if_pos c, Open.mix, if_neg (by omega)] at this
    · rw [e, eT]; exact htop.1
  · have hb' : b < kA.n := by rw [hA.1]; rw [hB.1] at c; omega
    have := (hq b (by rw [hA.1] at hb'; rw [h0.1]; omega)).1
    rwa [← eA, Open.mix, if_pos hb', Open.mix, if_pos c] at this
  · rw [eS, ← hgv]; exact higv.1
  intro W0 W1 y0 y1 yA yB zA zC hW0 hW1 hy0 hyA hy1 hyB
  have hne : k.q ≠ [] := List.ne_nil_of_length_pos (by rw [hlen, h0.1]; omega)
  obtain ⟨ring0, ring1⟩ := hring (by rw [lr0, lp, h0.1, c0l, lc0]) (by rw [lr1, c1l, lc1])
    (by rw [lp, h0.1]; omega) (by omega) (by omega)
  have ltk : (k.q.take S.g1.logMsg).length = kA.n := by
    rw [List.length_take, hlen, h0.1, hA.1]; omega
  have key := listing_last (V.two φ X) Fields.cm ⟨val φ σ g0.h, W0, y0, k0⟩ ⟨val φ σ g1.h, W1, y1, k1⟩ yA yB
    kA kB (shift kA.n (vals φ σ r0)) (shift kB.n (vals φ σ (r1 ++ [top]))) (shift 0 (vals φ σ r2))
    (vals φ σ k.q) (fldOf X σ t.b0.d.words k0.queries) (fldOf X σ t.b1.d.words (kA.queries + k1.queries))
    (fldOf X σ t.b2.words kB.queries) (t.b0.d.ms.map (tv φ σ)) (t.b1.d.ms.map (tv φ σ))
    (t.b2.ms.map (tv φ σ)) zA (val φ σ t.zj) zC (val φ σ t.b0.z) (val φ σ t.b0.v) (val φ σ t.b1.z)
    (val φ σ t.b1.v) (val φ σ t.b0.d.gamma) (val φ σ t.b1.d.gamma) (val φ σ t.b2.gamma) (val φ σ k.gv)
    (val φ σ k.x) (val φ σ k.igv) (val φ σ k.id) (val φ σ a0) (val φ σ a1) (val φ σ a2)
    (hA.1.trans h1.1.symm) (by rw [hA.1, hB.1]; omega) (by rw [hA.1]; exact h0.1 ▸ by omega)
  rw [eS, ← hgv, ← eS]
  have PA : ∏ b ∈ range kA.n, vals φ σ (r2 ++ r1 ++ r0) b = ((r2 ++ r1).map (val φ σ)).prod := by
    rw [← lm, prod_prefix]
  have PB : ∏ b ∈ range kB.n, vals φ σ (r2 ++ r1 ++ r0) b = (r2.map (val φ σ)).prod := by
    rw [← l2', List.append_assoc, prod_prefix]
  refine key (fun b hb' => ?_) ?_ higv.2 hid ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [eA]; exact (hq b hb').2
  · rw [eB, eT]; exact htop.2.2
  · simp only [eA]
    rw [PA, prd e0, ← lp, ← V.prod_vals, List.map_append (l₁ := r2 ++ r1), List.prod_append, mul_comm]
  · simp only [eA]
    rw [eB, eT, PA, PB, prd e1]
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  · simp only [eA]
    rw [PB, prd e2]
  · rw [ha0 hne, hd, hlen, s0, summed_congr (y' := fun j => val φ σ k.id *
      y0 (k0.pos j (fldOf X σ t.b0.d.words k0.queries (0 + j)))) fun j hj => ?_]
    · rfl
    rw [hy0 j hj, ← c0v, ← group_row (X := X) i1 (by simp [o0]) (c0l.trans lc0) lo0 H0 hw0
      (capOf S.g0.queries (S.g0.logMsg + S.g0.rate) c1)]
    exact added_one (by simp only [groupSet, querySet, o0]; rfl) _ _ _ _
  · rw [ha1 (by simp), s1', summed_congr (y' := fun j => val φ σ k.igv *
      y1 (k1.pos j (fldOf X σ t.b1.d.words (kA.queries + k1.queries) (kA.queries + j)))) fun j hj => ?_,
      summed_congr (c := kA) (y' := fun j => val φ σ k.id *
      yA (kA.pos j (fldOf X σ t.b1.d.words (kA.queries + k1.queries) (0 + j)))) fun j hj => ?_,
      List.length_append, ltk]
    · congr 4
      refine prod_congr rfl fun b hb' => ?_
      rw [V.vals_append, ltk, V.vals_take, ← hA.1]
      split_ifs with c
      · rfl
      · rw [show b - kA.n = 0 by have := mem_range.1 hb'; simp at this; omega]; rfl
    · rw [hyA j hj, rowExt, ← l0, ← level_row T loA HA (capOf S.a.queries (S.g1.logMsg + S.a.rate) t.b0.cap)]
      exact added_one (by simp only [levelSet, querySet, l0]) _ _ _ _
    · rw [hy1 j hj, ← c1v, mul_add, ← group_row (X := X) i2 (by simp [o1]) (c1l.trans lc1) lo1 H1 hw1
        (capOf S.g1.queries (S.g1.logMsg + S.g1.rate) c2), ← group_row (X := X) i3 (by simp [o1])
        (c1l.trans lc1) lo1 H1 hw1 (capOf S.g1.queries (S.g1.logMsg + S.g1.rate) c3)]
      exact added_two (by simp only [groupSet, querySet, o1]; rfl) _ _ _ _
  · rw [ha2, hs2, hs1, sB, summed_congr (y' := fun j => val φ σ k.igv *
      yB (kB.pos j (fldOf X σ t.b2.words kB.queries (0 + j)))) fun j hj => ?_]
    · rfl
    rw [hyB j hj, rowExt, ← l1, ← level_row T loB HB (capOf S.b.queries (S.last + S.b.rate) t.b1.cap)]
    exact added_one (by simp only [levelSet, querySet, l1]) _ _ _ _
  · have tk : (r2 ++ r1 ++ r0).take S.g1.logMsg = r2 ++ r1 := List.take_left' (lm.trans hA.1)
    rw [tk] at ring1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at hy
    rw [V.val_add, hx, hy, V.val_compl φ one, hx2, hx1, hx0, V.val_add, hv, ring0, ring1, lp, c0l, c1l,
      lc0, lc1, ← h1.1] at hf
    dsimp only
    rw [hW0.at _ lp (fun b _ => eA b) c0v, hW1.at _ (lm.trans (hA.1.trans h1.1.symm)) (fun b hb' => by
      rw [eB, ← List.append_assoc, V.vals_append φ (r2 ++ r1), lm, hA.1, ← h1.1, if_pos hb']) c1v, eB, eT,
      ← hf]
    ring

end Aggregate.Iop.Fidelity.Opening
