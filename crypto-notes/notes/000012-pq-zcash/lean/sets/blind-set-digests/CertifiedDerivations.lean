import Mathlib
/-! Section A, Lemma 1 and the deterministic part of Theorem 1: an accepted certified edge is the digest of
the multiset that its history defines, or the history exhibits a collision. -/
open Finset
namespace BlindSetDigests.EdgeCertification
variable {U G : Type*} [Fintype U] [AddCommGroup G]

/-- a derivation (a DAG with reuse unfolds to a tree) -/
inductive Der (U : Type*) where
  | list (L : U → ℕ)                       -- singleton, or a list that the verifier digests itself
  | union (a b : Der U)
  | quot (e c : Der U)                     -- quotient e - c (raw)
  | eq (e c : Der U)                       -- e, certified against c
  | opn (e : Der U) (L : U → ℕ)            -- full opening by listing, extracted list L
  | part (e : Der U) (L M : U → ℕ)        -- one output of a partition: e lists as L, and M is the marked sublist

def up (L : U → ℕ) : U → ℤ := fun x => L x
def size (m : U → ℤ) : ℤ := ∑ x, m x
def pos (m : U → ℤ) : ℤ := ∑ x, max (m x) 0
def neg (m : U → ℤ) : ℤ := ∑ x, max (-m x) 0

/-- the three fields of the edge, computed as the verifier does (blind) -/
def dig (g : (U → ℤ) →+ G) : Der U → G
  | .list L => g (up L)
  | .union a b => dig g a + dig g b
  | .quot e c => dig g e - dig g c
  | .eq e _ => dig g e
  | .opn e _ => dig g e
  | .part _ _ M => g (up M)
def sz : Der U → ℤ
  | .list L => size (up L)
  | .union a b => sz a + sz b
  | .quot e c => sz e - sz c
  | .eq e _ => sz e
  | .opn e _ => sz e
  | .part _ _ M => size (up M)
def cert : Der U → Prop
  | .quot _ _ => False
  | _ => True

/-- signed multiplicities along the history -/
def val : Der U → U → ℤ
  | .list L => up L
  | .union a b => val a + val b
  | .quot e c => val e - val c
  | .eq e _ => val e
  | .opn e _ => val e
  | .part _ _ M => up M
/-- target multiset (truncated subtraction) -/
def tgt : Der U → U → ℕ
  | .list L => L
  | .union a b => fun x => tgt a x + tgt b x
  | .quot e c => fun x => tgt e x - tgt c x
  | .eq e _ => tgt e
  | .opn e _ => tgt e
  | .part _ _ M => M
/-- every removal in the history is contained, every Eq and listing is true -/
def good : Der U → Prop
  | .list _ => True
  | .union a b => good a ∧ good b
  | .quot e c => good e ∧ good c ∧ tgt c ≤ tgt e
  | .eq e c => good e ∧ good c ∧ tgt e = tgt c
  | .opn e L => good e ∧ tgt e = L
  | .part e L M => good e ∧ tgt e = L ∧ M ≤ L

/-- the checks; they read only sums, sizes, the bits and the lists -/
def Acc (g : (U → ℤ) →+ G) (n : ℤ) : Der U → Prop
  | .list L => size (up L) ≤ n
  | .union a b => Acc g n a ∧ Acc g n b ∧ cert a ∧ cert b ∧ sz a + sz b ≤ n
  | .quot e c => Acc g n e ∧ Acc g n c ∧ cert c
  | .eq e c => Acc g n e ∧ Acc g n c ∧ cert c ∧ dig g e = dig g c ∧ sz e = sz c
  | .opn e L => Acc g n e ∧ dig g e = g (up L) ∧ sz e = size (up L)
  | .part e L M => Acc g n e ∧ dig g e = g (up L) ∧ sz e = size (up L) ∧ M ≤ L

/-- a balanced short collision: a nonzero difference in the kernel of g with equal positive and negative mass, at most n -/
def Coll (g : (U → ℤ) →+ G) (n : ℤ) (z : U → ℤ) : Prop :=
  z ≠ 0 ∧ g z = 0 ∧ pos z = neg z ∧ pos z ≤ n
/-- none of the differences compared along d is a collision -/
def NoBreak (g : (U → ℤ) →+ G) (n : ℤ) : Der U → Prop
  | .list _ => True
  | .union a b => NoBreak g n a ∧ NoBreak g n b
  | .quot e c => NoBreak g n e ∧ NoBreak g n c
  | .eq e c => NoBreak g n e ∧ NoBreak g n c ∧ ¬ Coll g n (val e - val c)
  | .opn e L => NoBreak g n e ∧ ¬ Coll g n (val e - up L)
  | .part e L _ => NoBreak g n e ∧ ¬ Coll g n (val e - up L)

omit [Fintype U] in
theorem dig_val (g : (U → ℤ) →+ G) (d : Der U) : dig g d = g (val d) := by
  induction d <;> simp_all only [dig, val, map_add, map_sub]
theorem sz_val (d : Der U) : sz d = size (val d) := by
  induction d <;> simp_all [sz, val, size, sum_add_distrib]

theorem pos_mono {m m' : U → ℤ} (h : m ≤ m') : pos m ≤ pos m' :=
  sum_le_sum (fun x _ => max_le_max (h x) le_rfl)
theorem pos_of_nonneg {m : U → ℤ} (h : 0 ≤ m) : pos m = size m :=
  sum_congr rfl (fun x _ => max_eq_left (h x))
omit [Fintype U] in
theorem up_nonneg (L : U → ℕ) : 0 ≤ up L := fun x => Int.natCast_nonneg (L x)
omit [Fintype U] in
theorem up_inj {L L' : U → ℕ} (h : up L = up L') : L = L' :=
  funext fun x => by have := congrFun h x; simp only [up] at this; omega

/-- balance clause of Lemma 1: m - L has equal positive and negative mass, at most n -/
theorem balanced (m L : U → ℤ) (n : ℤ) (hm : pos m ≤ n) (hL : 0 ≤ L) (hs : size m = size L) :
    pos (m - L) = neg (m - L) ∧ pos (m - L) ≤ n := by
  refine ⟨?_, (pos_mono (sub_le_self m hL)).trans hm⟩
  have : pos (m - L) - neg (m - L) = size m - size L := by
    simp only [pos, neg, size, ← sum_sub_distrib]
    refine sum_congr rfl (fun x _ => ?_)
    simp only [Pi.sub_apply]; omega
  omega

theorem bind_eq {g : (U → ℤ) →+ G} {n : ℤ} (m L : U → ℤ) (hb : ¬ Coll g n (m - L)) (hm : pos m ≤ n)
    (hL : 0 ≤ L) (hg : g m = g L) (hs : size m = size L) : m = L := by
  obtain ⟨h1, h2⟩ := balanced m L n hm hL hs
  by_contra hne
  exact hb ⟨sub_ne_zero.mpr hne, by rw [map_sub, hg, sub_self], h1, h2⟩

theorem inv (g : (U → ℤ) →+ G) (n : ℤ)
    (d : Der U) (hb : NoBreak g n d) (h : Acc g n d) :
    pos (val d) ≤ n ∧ (cert d → 0 ≤ val d) ∧ (0 ≤ val d → good d ∧ val d = up (tgt d)) := by
  induction d with
  | list L =>
    exact ⟨by rw [val, pos_of_nonneg (up_nonneg L)]; exact h, fun _ => up_nonneg L, fun _ => ⟨trivial, rfl⟩⟩
  | union a b iha ihb =>
    obtain ⟨ha, hb', ca, cb, hs⟩ := h
    obtain ⟨-, a2, a3⟩ := iha hb.1 ha
    obtain ⟨-, b2, b3⟩ := ihb hb.2 hb'
    have h0 : 0 ≤ val (.union a b) := add_nonneg (a2 ca) (b2 cb)
    refine ⟨by rw [pos_of_nonneg h0, ← sz_val]; exact hs, fun _ => h0,
      fun _ => ⟨⟨(a3 (a2 ca)).1, (b3 (b2 cb)).1⟩, ?_⟩⟩
    rw [val, (a3 (a2 ca)).2, (b3 (b2 cb)).2]; funext x; simp [up, tgt]
  | quot e c ihe ihc =>
    obtain ⟨he, hc, cc⟩ := h
    obtain ⟨e1, -, e3⟩ := ihe hb.1 he
    obtain ⟨-, c2, c3⟩ := ihc hb.2 hc
    refine ⟨(pos_mono (sub_le_self _ (c2 cc))).trans e1, fun h => h.elim, fun h0 => ?_⟩
    have hle : val c ≤ val e := sub_nonneg.mp h0
    obtain ⟨ge, ve⟩ := e3 ((c2 cc).trans hle)
    obtain ⟨gc, vc⟩ := c3 (c2 cc)
    rw [ve, vc] at hle
    have hle' : ∀ x, tgt c x ≤ tgt e x := fun x => by have := hle x; simp only [up] at this; omega
    refine ⟨⟨ge, gc, hle'⟩, ?_⟩
    rw [val, ve, vc]; funext x; have := hle' x; simp only [up, tgt, Pi.sub_apply]; omega
  | eq e c ihe ihc =>
    obtain ⟨he, hc, cc, hd, hs⟩ := h
    obtain ⟨e1, -, e3⟩ := ihe hb.1 he
    obtain ⟨-, c2, c3⟩ := ihc hb.2.1 hc
    have hv : val e = val c := bind_eq _ _ hb.2.2 e1 (c2 cc) (by rwa [← dig_val, ← dig_val])
      (by rwa [← sz_val, ← sz_val])
    have h0 : 0 ≤ val e := hv ▸ c2 cc
    refine ⟨e1, fun _ => h0, fun _ => ⟨⟨(e3 h0).1, (c3 (c2 cc)).1, up_inj ?_⟩, (e3 h0).2⟩⟩
    rw [← (e3 h0).2, ← (c3 (c2 cc)).2, hv]
  | opn e L ihe =>
    obtain ⟨he, hd, hs⟩ := h
    obtain ⟨e1, -, e3⟩ := ihe hb.1 he
    have hv : val e = up L := bind_eq _ _ hb.2 e1 (up_nonneg L) (by rwa [← dig_val]) (by rwa [← sz_val])
    have h0 : 0 ≤ val e := hv ▸ up_nonneg L
    exact ⟨e1, fun _ => h0, fun _ => ⟨⟨(e3 h0).1, up_inj (by rw [← (e3 h0).2, hv])⟩, (e3 h0).2⟩⟩
  | part e L M ihe =>
    obtain ⟨he, hd, hs, hM⟩ := h
    obtain ⟨e1, -, e3⟩ := ihe hb.1 he
    have hv : val e = up L := bind_eq _ _ hb.2 e1 (up_nonneg L) (by rwa [← dig_val]) (by rwa [← sz_val])
    have h0 : 0 ≤ val e := hv ▸ up_nonneg L
    have ht : tgt e = L := up_inj (by rw [← (e3 h0).2, hv])
    refine ⟨(pos_mono ?_).trans e1, fun _ => up_nonneg _, fun _ => ⟨⟨(e3 h0).1, ht, hM⟩, rfl⟩⟩
    rw [hv]; intro x; have : M x ≤ L x := hM x
    simp only [val, up]; omega

/-- an accepted certified edge whose history meets no collision is D(m), with m ≥ 0 the target multiset, all removals contained, 0 ≤ sz ≤ n -/
theorem cert_sound (g : (U → ℤ) →+ G) (n : ℤ)
    (d : Der U) (hb : NoBreak g n d) (h : Acc g n d) (hc : cert d) :
    0 ≤ val d ∧ good d ∧ dig g d = g (up (tgt d)) ∧ sz d = size (up (tgt d)) ∧ sz d ≤ n := by
  obtain ⟨h1, h2, h3⟩ := inv g n d hb h
  obtain ⟨h4, h5⟩ := h3 (h2 hc)
  refine ⟨h2 hc, h4, by rw [dig_val, h5], by rw [sz_val, h5], ?_⟩
  rwa [sz_val, ← pos_of_nonneg (h2 hc)]

/-- the chain form m = m0 - m1 - .. - mt -/
def head : Der U → Der U
  | .quot e _ => head e
  | d => d
def subs : Der U → List (Der U)
  | .quot e c => c :: subs e
  | _ => []
theorem chain (g : (U → ℤ) →+ G) (n : ℤ) (d : Der U) (h : Acc g n d) :
    val d = val (head d) - ((subs d).map val).sum ∧ (Acc g n (head d) ∧ cert (head d)) ∧
      ∀ c ∈ subs d, Acc g n c ∧ cert c := by
  induction d with
  | quot e c ihe _ =>
    obtain ⟨he, hc, cc⟩ := h
    obtain ⟨h1, h2, h3⟩ := ihe he
    refine ⟨?_, h2, ?_⟩
    · simp only [val, head, subs, List.map_cons, List.sum_cons]; rw [h1]; abel
    · intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | h'
      · exact ⟨hc, cc⟩
      · exact h3 c' h'
  | _ => exact ⟨by simp [head, subs], ⟨h, trivial⟩, by simp [subs]⟩

/-! ### The collision is exhibited -/

/-- the differences compared along d: one for each equality, full opening and partition -/
def diffs : Der U → List (U → ℤ)
  | .list _ => []
  | .union a b => diffs a ++ diffs b
  | .quot e c => diffs e ++ diffs c
  | .eq e c => (val e - val c) :: (diffs e ++ diffs c)
  | .opn e L => (val e - up L) :: diffs e
  | .part e L _ => (val e - up L) :: diffs e

theorem noBreak_iff (g : (U → ℤ) →+ G) (n : ℤ) (d : Der U) :
    NoBreak g n d ↔ ∀ z ∈ diffs d, ¬ Coll g n z := by
  induction d <;> simp_all only [NoBreak, diffs, List.mem_append, List.mem_cons, or_imp, forall_and,
    forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true] <;> tauto

/-- what the binding game asks of a certified edge -/
def Sound (g : (U → ℤ) →+ G) (n : ℤ) (d : Der U) : Prop :=
  good d ∧ dig g d = g (up (tgt d)) ∧ sz d = size (up (tgt d)) ∧ sz d ≤ n

/-- an accepted certified edge is sound, or one of the compared differences is a collision -/
theorem sound_or_collision (g : (U → ℤ) →+ G) (n : ℤ) (d : Der U) (h : Acc g n d) (hc : cert d) :
    Sound g n d ∨ ∃ z ∈ diffs d, Coll g n z := by
  by_cases hb : NoBreak g n d
  · exact Or.inl (cert_sound g n d hb h hc).2
  · rw [noBreak_iff] at hb; push Not at hb; exact Or.inr hb

/-! ### The table digest (Theorem 1) -/
section Table
variable {W C : Type*} [Fintype W] [Fintype C] [DecidableEq C]

/-- count tables: window a sends the element x to the cell win a x -/
def lam (win : W → U → C) : (U → ℤ) →+ (W × C → ℤ) where
  toFun m := fun p => ∑ x, if win p.1 x = p.2 then m x else 0
  map_zero' := by funext p; simp
  map_add' m m' := by
    funext p; simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl (fun x _ => by split_ifs <;> simp)

omit [Fintype W] in
theorem lam_mass (win : W → U → C) (m : U → ℤ) (a : W) : ∑ c, lam win m (a, c) = size m := by
  show ∑ c, ∑ x, (if win a x = c then m x else 0) = ∑ x, m x
  rw [sum_comm]; simp

omit [Fintype W] [Fintype C] in
theorem lam_nonneg (win : W → U → C) {m : U → ℤ} (h : 0 ≤ m) (p : W × C) : 0 ≤ lam win m p :=
  sum_nonneg (fun x _ => by split_ifs; exacts [h x, le_rfl])

/-- tables of a vector with both masses at most n: entries at most n, squared norm at most 2 w n² -/
theorem lam_short (win : W → U → C) (n : ℤ) (z : U → ℤ) (hp : pos z ≤ n) (hn : neg z ≤ n) :
    (∀ p, |lam win z p| ≤ n) ∧ ∑ p, lam win z p ^ 2 ≤ 2 * Fintype.card W * n ^ 2 := by
  set P : U → ℤ := fun x => max (z x) 0
  set M : U → ℤ := fun x => max (-z x) 0
  have hP : 0 ≤ P := fun x => le_max_right _ _
  have hM : 0 ≤ M := fun x => le_max_right _ _
  have e : lam win z = lam win P - lam win M := by
    rw [← map_sub]; congr 1; funext x; simp only [P, M, Pi.sub_apply]; omega
  have sP : ∀ a, ∑ c, lam win P (a, c) ≤ n := fun a => by rw [lam_mass]; exact hp
  have sM : ∀ a, ∑ c, lam win M (a, c) ≤ n := fun a => by rw [lam_mass]; exact hn
  have bP : ∀ p, lam win P p ≤ n := fun p =>
    (single_le_sum (f := fun c => lam win P (p.1, c)) (fun c _ => lam_nonneg win hP _) (mem_univ p.2)).trans (sP p.1)
  have bM : ∀ p, lam win M p ≤ n := fun p =>
    (single_le_sum (f := fun c => lam win M (p.1, c)) (fun c _ => lam_nonneg win hM _) (mem_univ p.2)).trans (sM p.1)
  have n0 : 0 ≤ n := (sum_nonneg (fun x _ => hP x)).trans hp
  refine ⟨fun p => ?_, ?_⟩
  · have := lam_nonneg win hP p; have := lam_nonneg win hM p; have := bP p; have := bM p
    rw [e, Pi.sub_apply, abs_le]; constructor <;> linarith
  · rw [Fintype.sum_prod_type]
    have one : ∀ a, ∑ c, lam win z (a, c) ^ 2 ≤ 2 * n ^ 2 := fun a => by
      calc ∑ c, lam win z (a, c) ^ 2 ≤ ∑ c, (n * lam win P (a, c) + n * lam win M (a, c)) := by
            refine sum_le_sum (fun c _ => ?_)
            have := lam_nonneg win hP (a, c); have := lam_nonneg win hM (a, c)
            have := bP (a, c); have := bM (a, c)
            rw [e, Pi.sub_apply]; nlinarith
        _ = n * ∑ c, lam win P (a, c) + n * ∑ c, lam win M (a, c) := by
            rw [sum_add_distrib, mul_sum, mul_sum]
        _ ≤ 2 * n ^ 2 := by have := sP a; have := sM a; nlinarith
    calc _ ≤ ∑ _a : W, 2 * n ^ 2 := sum_le_sum (fun a _ => one a)
      _ = _ := by simp; ring

/-- the event that Lemma 2 bounds: a nonzero vector with both masses at most n and empty tables -/
def Cancels (win : W → U → C) (n : ℤ) (z : U → ℤ) : Prop :=
  z ≠ 0 ∧ pos z ≤ n ∧ neg z ≤ n ∧ lam win z = 0

/-- a solution of SIS for the matrix B modulo q at radius n √(2w): nonzero modulo q, in the kernel, short -/
def Solves {R : Type*} {q : ℕ} (B : Matrix R (W × C) (ZMod q)) (n : ℤ) (v : W × C → ℤ) : Prop :=
  (fun p => (v p : ZMod q)) ≠ 0 ∧ B.mulVec (fun p => (v p : ZMod q)) = 0 ∧
    ∑ p, v p ^ 2 ≤ 2 * Fintype.card W * n ^ 2

/-- the table digest: B times the count tables, modulo q -/
def tableDigest {R : Type*} {q : ℕ} (B : Matrix R (W × C) (ZMod q)) (win : W → U → C) :
    (U → ℤ) →+ (R → ZMod q) where
  toFun m := B.mulVec (fun p => (lam win m p : ZMod q))
  map_zero' := by
    rw [map_zero]; simp only [Pi.zero_apply, Int.cast_zero]; exact Matrix.mulVec_zero B
  map_add' m m' := by
    rw [← Matrix.mulVec_add, map_add]; congr 1; funext p; simp

/-- Theorem 1, given the lists and n < q: an accepted certified edge of the table digest is sound, or one of the compared differences cancels in the tables, or its tables solve SIS for B. -/
theorem table_sound {R : Type*} {q : ℕ} (B : Matrix R (W × C) (ZMod q)) (win : W → U → C) (n : ℤ)
    (hq : n < q) (d : Der U) (h : Acc (tableDigest B win) n d) (hc : cert d) :
    Sound (tableDigest B win) n d ∨
      ∃ z ∈ diffs d, Cancels win n z ∨ Solves B n (lam win z) := by
  refine (sound_or_collision _ n d h hc).imp id (fun ⟨z, hz, z0, hg, hb, hp⟩ => ⟨z, hz, ?_⟩)
  by_cases h0 : lam win z = 0
  · exact Or.inl ⟨z0, hp, hb ▸ hp, h0⟩
  · obtain ⟨s1, s2⟩ := lam_short win n z hp (hb ▸ hp)
    refine Or.inr ⟨fun hv => h0 (funext fun p => ?_), hg, s2⟩
    have hd : (q : ℤ) ∣ lam win z p := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (congrFun hv p)
    exact Int.eq_zero_of_abs_lt_dvd hd ((s1 p).trans_lt hq)
end Table

/-! ### The hypotheses can be met: honest histories -/

omit [Fintype U] in
theorem val_of_good (d : Der U) (h : good d) : val d = up (tgt d) := by
  induction d with
  | list L => rfl
  | union a b iha ihb => rw [val, iha h.1, ihb h.2]; funext x; simp [up, tgt]
  | quot e c ihe ihc =>
    rw [val, ihe h.1, ihc h.2.1]; funext x; have : tgt c x ≤ tgt e x := h.2.2 x
    simp only [up, tgt, Pi.sub_apply]; omega
  | eq e c ihe _ => exact ihe h.1
  | opn e L ihe => exact ihe h.1
  | part e L M _ => rfl

/-- in a true history every compared difference is zero, so NoBreak holds for every digest map -/
theorem noBreak_of_good (g : (U → ℤ) →+ G) (n : ℤ) (d : Der U) (h : good d) : NoBreak g n d := by
  induction d with
  | list L => trivial
  | union a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | quot e c ihe ihc => exact ⟨ihe h.1, ihc h.2.1⟩
  | eq e c ihe ihc =>
    exact ⟨ihe h.1, ihc h.2.1, fun k => k.1 (by rw [val_of_good e h.1, val_of_good c h.2.1, h.2.2, sub_self])⟩
  | opn e L ihe => exact ⟨ihe h.1, fun k => k.1 (by rw [val_of_good e h.1, h.2, sub_self])⟩
  | part e L M ihe => exact ⟨ihe h.1, fun k => k.1 (by rw [val_of_good e h.1, h.2.1, sub_self])⟩

/-- the checks that do not read the digest: the bits and the capacity -/
def Shape (n : ℤ) : Der U → Prop
  | .list L => size (up L) ≤ n
  | .union a b => Shape n a ∧ Shape n b ∧ cert a ∧ cert b ∧ sz a + sz b ≤ n
  | .quot e c => Shape n e ∧ Shape n c ∧ cert c
  | .eq e c => Shape n e ∧ Shape n c ∧ cert c
  | .opn e _ => Shape n e
  | .part e _ _ => Shape n e

/-- a true history within the capacity is accepted, for every digest map -/
theorem acc_of_good (g : (U → ℤ) →+ G) (n : ℤ) (d : Der U) (h : good d) (hs : Shape n d) :
    Acc g n d := by
  induction d with
  | list L => exact hs
  | union a b iha ihb => exact ⟨iha h.1 hs.1, ihb h.2 hs.2.1, hs.2.2⟩
  | quot e c ihe ihc => exact ⟨ihe h.1 hs.1, ihc h.2.1 hs.2.1, hs.2.2⟩
  | eq e c ihe ihc =>
    have v : val e = val c := by rw [val_of_good e h.1, val_of_good c h.2.1, h.2.2]
    exact ⟨ihe h.1 hs.1, ihc h.2.1 hs.2.1, hs.2.2, by rw [dig_val, dig_val, v], by rw [sz_val, sz_val, v]⟩
  | opn e L ihe =>
    exact ⟨ihe h.1 hs, by rw [dig_val, val_of_good e h.1, h.2], by rw [sz_val, val_of_good e h.1, h.2]⟩
  | part e L M ihe =>
    exact ⟨ihe h.1 hs, by rw [dig_val, val_of_good e h.1, h.2.1],
      by rw [sz_val, val_of_good e h.1, h.2.1], h.2.2⟩

/-- a history with every rule: merge L and M, remove M, certify the rest against L, open it, merge
with M again and keep the part P -/
def roundTrip (L M P : U → ℕ) : Der U :=
  .part (.union (.opn (.eq (.quot (.union (.list L) (.list M)) (.list M)) (.list L)) L) (.list M))
    (L + M) P

/-- for every digest map, and all multisets that fit the capacity together, it meets the hypotheses
of cert_sound -/
theorem roundTrip_meets (g : (U → ℤ) →+ G) (n : ℤ) (L M P : U → ℕ)
    (h : size (up L) + size (up M) ≤ n) (hP : P ≤ L + M) :
    NoBreak g n (roundTrip L M P) ∧ Acc g n (roundTrip L M P) ∧ cert (roundTrip L M P) := by
  have e : (fun x => L x + M x - M x) = L := by funext x; omega
  have l0 : 0 ≤ size (up L) := sum_nonneg (fun x _ => up_nonneg L x)
  have m0 : 0 ≤ size (up M) := sum_nonneg (fun x _ => up_nonneg M x)
  have t : (fun x => L x + M x - M x + M x) = L + M := by funext x; simp
  have hg : good (roundTrip L M P) :=
    ⟨⟨⟨⟨⟨⟨trivial, trivial⟩, trivial, fun x => Nat.le_add_left _ _⟩, trivial, e⟩, e⟩, trivial⟩, t, hP⟩
  refine ⟨noBreak_of_good g n _ hg, acc_of_good g n _ hg ?_, trivial⟩
  simp only [roundTrip, Shape, cert, sz, and_true, true_and]
  omega

/-! ### What cannot be dropped -/

/-- a digest that does not bind loses: with g = 0, {a,a} - {b} is certified against {a} -/
theorem bind_needed : ∃ d : Der (Fin 2), Acc (0 : (Fin 2 → ℤ) →+ ℤ) 2 d ∧ cert d ∧ ¬ good d := by
  refine ⟨.eq (.quot (.list ![2,0]) (.list ![0,1])) (.list ![1,0]), ?_, trivial, fun h => ?_⟩
  · simp [Acc, cert, dig, sz, size, up]
  · have := h.1.2.2 1; simp [tgt] at this

/-- a union needs certified inputs: for every digest map, the union of {a} - {b} with {b} passes
every check but that one and meets no collision, yet the removal of b was not contained -/
theorem union_needs_cert (g : (Fin 2 → ℤ) →+ G) : ∃ a b : Der (Fin 2),
    Acc g 1 a ∧ Acc g 1 b ∧ cert b ∧ sz a + sz b ≤ 1 ∧ NoBreak g 1 (.union a b) ∧
      ¬ good (.union a b) := by
  refine ⟨.quot (.list ![1,0]) (.list ![0,1]), .list ![0,1], ?_, ?_, trivial, ?_, ?_, fun h => ?_⟩
  · simp [Acc, cert, size, up]
  · simp [Acc, size, up]
  · simp [sz, size, up]
  · simp [NoBreak]
  · have := h.1.2.2 1; simp [tgt] at this

/-- an equality must compare sizes: with one element and g = 0 there is no balanced collision, yet
{a,a} and the empty set have equal sums -/
theorem eq_needs_size : ∃ e c : Der (Fin 1), let g : (Fin 1 → ℤ) →+ ℤ := 0
    Acc g 2 e ∧ Acc g 2 c ∧ cert c ∧ dig g e = dig g c ∧ NoBreak g 2 (.eq e c) ∧ ¬ good (.eq e c) := by
  refine ⟨.list ![2], .list ![0], ?_, ?_, trivial, rfl, ⟨trivial, trivial, fun h => ?_⟩, fun h => ?_⟩
  · simp [Acc, size, up]
  · simp [Acc, size, up]
  · have := h.2.2.1; simp [pos, neg, val, up] at this
  · have := congrFun h.2.2 0; simp [tgt] at this

#print axioms cert_sound
#print axioms chain
#print axioms balanced
#print axioms sound_or_collision
#print axioms table_sound
#print axioms noBreak_of_good
#print axioms acc_of_good
#print axioms roundTrip_meets
#print axioms bind_needed
#print axioms union_needs_cert
#print axioms eq_needs_size
end BlindSetDigests.EdgeCertification
