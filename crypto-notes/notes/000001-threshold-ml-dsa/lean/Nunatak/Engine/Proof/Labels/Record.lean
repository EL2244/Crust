import Nunatak.Engine.Proof.Labels.Values
import Nunatak.Engine.Proof.Labels.Reads
import Nunatak.Engine.Proof.Facts.Sizes
/-! # The record that the streams give, under one reading

For each piece and request, the seed that uniform bytes give agrees with a uniform seed on all that a batch of the request reads
of that piece, and no sampler runs past the bytes read, up to 260 times the chance for one sampler. -/
noncomputable section
namespace Nunatak.Engine.Labels
open Classical Finset Function Common Nunatak.Protocol
open Nunatak.Adder (Bit bit Slot carryAt maskAt prodAt)
open scoped ENNReal

/-! ## Planes -/
theorem block_eq {b u u' y : ℕ} (h1 : b * u ≤ y) (h2 : y < b * u + b) (h3 : b * u' ≤ y) (h4 : y < b * u' + b) : u = u' := by
  by_contra c
  rcases lt_or_gt_of_ne c with l | l
  · have := Nat.mul_le_mul_left b (show u + 1 ≤ u' from l); rw [Nat.mul_succ] at this; omega
  · have := Nat.mul_le_mul_left b (show u' + 1 ≤ u from l); rw [Nat.mul_succ] at this; omega
/-- Distinct slots have distinct planes, each below `P`. -/
def Planes {s : Side} (plane : Slot s.n → Option ℕ) (P : ℕ) : Prop :=
  (∀ l p, plane l = some p → p < P) ∧ ∀ l l' p, plane l = some p → plane l' = some p → l = l'
theorem side_facts (s : Side) : 3 < s.b ∧ s.b < s.n ∧ s.coords = 8 * Side.bytes s := by cases s <;> decide
theorem planes_A (s : Side) : Planes (planeA s) (s.n + s.b + (s.b - 3)) := by
  obtain ⟨h1, h2, -⟩ := side_facts s
  refine ⟨fun l p h => ?_, fun l l' p h h' => ?_⟩
  · rcases l with i | i | i | i <;> simp only [planeA] at h <;> (try split_ifs at h) <;>
      simp only [Option.some.injEq] at h <;> omega
  · rcases l with i | i | i | i <;> rcases l' with j | j | j | j <;> simp only [planeA] at h h' <;> (try split_ifs at h h') <;>
      simp only [Option.some.injEq] at h h' <;> first | omega | exact congrArg _ (Fin.ext (by omega))
theorem planes_B (s : Side) : Planes (planeB s) (s.b - 3) := by
  refine ⟨fun l p h => ?_, fun l l' p h h' => ?_⟩
  · rcases l with i | i | i | i <;> simp only [planeB, reduceCtorEq] at h
    split_ifs at h; simp only [Option.some.injEq] at h; omega
  · rcases l with i | i | i | i <;> rcases l' with j | j | j | j <;> simp only [planeB, reduceCtorEq] at h h'
    split_ifs at h h'; simp only [Option.some.injEq] at h h'; exact congrArg _ (Fin.ext (by omega))
theorem planes_D (s : Side) : Planes (planeD s) (s.n + s.b) := by
  obtain ⟨h1, h2, -⟩ := side_facts s
  refine ⟨fun l p h => ?_, fun l l' p h h' => ?_⟩
  · rcases l with i | i | i | i <;> simp only [planeD, reduceCtorEq] at h <;> (try split_ifs at h) <;>
      simp only [Option.some.injEq] at h <;> omega
  · rcases l with i | i | i | i <;> rcases l' with j | j | j | j <;> simp only [planeD, reduceCtorEq] at h h' <;>
      (try split_ifs at h h') <;> simp only [Option.some.injEq] at h h' <;> first | omega | exact congrArg _ (Fin.ext (by omega))
/-- The bytes of item `k` of `n` in `P` planes from byte `a` on, with `b` bytes for an item in a plane. -/
def cells (a b n k P : ℕ) : Set ℕ := {x | ∃ p < P, a + b * (k + n * p) ≤ x ∧ x < a + b * (k + n * p) + b}
theorem cell_le {b n k p P : ℕ} (hk : k < n) (hp : p < P) : b * (k + n * p) + b ≤ b * n * P := by
  have : k + n * p + 1 ≤ n * P := by have := Nat.mul_le_mul_left n (show p + 1 ≤ P from hp); rw [Nat.mul_succ] at this; omega
  rw [← Nat.mul_succ, mul_assoc]; exact Nat.mul_le_mul_left b this
theorem seg_planes {L : ℕ} (s : Side) {plane : Slot s.n → Option ℕ} {P : ℕ} (hP : Planes plane P) (a n k : ℕ) (hk : k < n)
    (h : a + Side.bytes s * n * P ≤ L) : Seg L (cells a (Side.bytes s) n k P) (fun f (v : Fin s.coords → Adder.Seed s.n) =>
      ∀ c l, (plane l).isSome → planesAt s plane f (a + Side.bytes s * k) (Side.bytes s * n) c l = v c l) 0 := by
  set b := Side.bytes s
  have pos : ∀ p, a + b * k + b * n * p = a + b * (k + n * p) := fun p => by ring
  have one : ∀ l, Seg L {x | ∃ p, plane l = some p ∧ a + b * (k + n * p) ≤ x ∧ x < a + b * (k + n * p) + b}
      (fun f (w : Fin s.coords → Bit) => ∀ p, plane l = some p → w = bitsAt f (a + b * (k + n * p)) s.coords) 0 := fun l => by
    rcases e : plane l with _ | p
    · exact (seg_free.mono (Set.empty_subset _) le_rfl).congr fun _ _ => by simp
    · have := cell_le (b := b) hk (hP.1 l p e)
      refine Seg.congr (Seg.mono (seg_bits (a + b * (k + n * p)) b (side_facts s).2.2 (by omega)) (fun x hx => ?_) le_rfl)
        fun _ _ => by simp
      exact ⟨p, rfl, hx⟩
  refine (((Seg.pi one fun l l' c => Set.disjoint_left.2 ?_).mono ?_ le_rfl).equiv
    (Equiv.piComm fun (_ : Fin s.coords) (_ : Slot s.n) => Bit)).congr fun f v => ⟨fun r c l hl => ?_, fun r l p e => funext fun c => ?_⟩
  · rintro x ⟨p, e, h1, h2⟩ ⟨p', e', h3, h4⟩
    have := block_eq (b := b) (u := k + n * p) (u' := k + n * p') (y := x - a) (by omega) (by omega) (by omega) (by omega)
    obtain rfl : p = p' := Nat.eq_of_mul_eq_mul_left (show 0 < n by omega) (by omega)
    exact c (hP.2 l l' p e e')
  · intro x hx
    obtain ⟨l, p, e, hx⟩ := Set.mem_iUnion.1 hx
    exact ⟨p, hP.1 l p e, hx⟩
  · obtain ⟨p, e⟩ := Option.isSome_iff_exists.1 hl
    simp only [planesAt, e, Option.elim, pos]
    exact (congrFun (r l p e) c).symm
  · have := r c l (by rw [e]; rfl)
    simp only [planesAt, e, Option.elim, pos] at this
    exact this.symm
theorem seg_dealt {L : ℕ} (s : Side) (n a : ℕ) (h : a + Side.bytes s * n * (s.n + s.b) ≤ L) :
    Seg L (Set.Ico a (a + Side.bytes s * n * (s.n + s.b))) (fun f (v : Halves s) =>
      ∀ k c l, k.val < n → (planeD s l).isSome → dealtAt s n f a k c l = v k c l) 0 := by
  have one : ∀ k : Fin cap, Seg L {x | k.val < n ∧ x ∈ cells a (Side.bytes s) n k (s.n + s.b)}
      (fun f (v : Fin s.coords → Adder.Seed s.n) => ∀ c l, k.val < n → (planeD s l).isSome → dealtAt s n f a k c l = v c l) 0 :=
    fun k => by
      by_cases hk : k.val < n
      · refine Seg.congr (Seg.mono (seg_planes s (planes_D s) a n k hk h) (fun x hx => ?_) le_rfl) fun _ _ => by
          simp only [dealtAt, hk, if_true, forall_const]
        exact ⟨hk, hx⟩
      · exact (seg_free.mono (Set.empty_subset _) le_rfl).congr fun _ _ => by simp [hk]
  refine (Seg.pi one fun k k' c => Set.disjoint_left.2 ?_).mono ?_ le_rfl
  · rintro x ⟨hk, p, -, h1, h2⟩ ⟨hk', p', -, h3, h4⟩
    have := block_eq (b := Side.bytes s) (u := k + n * p) (u' := k' + n * p') (y := x - a) (by omega) (by omega) (by omega) (by omega)
    have := congrArg (· % n) this
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at this
    exact c (Fin.ext this)
  · intro x hx
    obtain ⟨k, hk, p, hp, h1, h2⟩ := Set.mem_iUnion.1 hx
    have := cell_le (b := Side.bytes s) hk hp
    exact ⟨by omega, by omega⟩
theorem halfEq_of (s : Side) {x y : Slot s.n → Bit} (h : ∀ l, (planeA s l).isSome → x l = y l) : HalfEq s.shape x y := by
  refine ⟨funext fun i => ?_, fun j => h _ rfl, fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
  · unfold carryAt; split_ifs with c
    · exact h _ (by simp only [planeA]; rw [if_pos (show 1 ≤ i from c.1)]; rfl)
    · rfl
  · unfold maskAt; split_ifs with c
    · exact h _ (by simp only [planeA]; rw [if_pos ⟨h1, h2⟩]; rfl)
    · rfl
  · unfold prodAt; split_ifs with c
    · exact h _ (by simp only [planeA]; rw [if_pos ⟨h1, h2⟩]; rfl)
    · rfl
theorem maskEq_of (s : Side) {x y : Slot s.n → Bit} (h : ∀ l, (planeB s l).isSome → x l = y l) : MaskEq s.shape x y := by
  intro i h1 h2
  unfold maskAt; split_ifs with c
  · exact h _ (by simp only [planeB]; rw [if_pos ⟨h1, h2⟩]; rfl)
  · rfl
theorem planeD_of (s : Side) {l : Slot s.n} (h : Adder.Dealt s.shape l) : (planeD s l).isSome := by
  rcases l with i | i | i | i
  · simp only [planeD]; rw [if_pos (show 1 ≤ i.val from h)]; rfl
  · rfl
  · exact h.elim
  · simp only [planeD]; rw [if_pos (show 3 ≤ i.val ∧ i.val < s.b from h)]; rfl

/-! ## The pad of the part for the second signer -/
variable {F : Field₂} {M : EtaMac} (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
theorem offset_le (ns : ℕ) {i j : ℕ} (h : i < j) : Check.offset ns i + Check.count ns i ≤ Check.offset ns j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (Nat.le_add_right _ _)
theorem offset_five {ns : ℕ} (h : ns ≤ 751616) : Check.offset ns 5 ≤ 249 := by
  have := (Facts.sizes_counts ns h).2.2.2
  simp only [Check.draws] at this
  show Check.offset ns 4 + Check.count ns 4 ≤ 249
  omega
theorem seg_levels {L : ℕ} (ns a : ℕ) (h : a + 32 * Check.offset ns 5 ≤ L) :
    Seg L (Set.Ico a (a + 32 * Check.offset ns 5)) (fun f (y : Fin 5 → LevelVals F) =>
      ∀ i v, v.val < Check.count ns i.val → elemAt e f (a + 32 * (Check.offset ns i.val + v.val)) = y i v) 0 := by
  have one : ∀ u : Fin 5 × Fin 128, Seg L {x | u.2.val < Check.count ns u.1.val ∧
        x ∈ Set.Ico (a + 32 * (Check.offset ns u.1.val + u.2.val)) (a + 32 * (Check.offset ns u.1.val + u.2.val) + 32)}
      (fun f (y : F.E) => u.2.val < Check.count ns u.1.val → elemAt e f (a + 32 * (Check.offset ns u.1.val + u.2.val)) = y) 0 :=
    fun u => by
      by_cases hu : u.2.val < Check.count ns u.1.val
      · have := offset_le ns u.1.isLt
        refine Seg.congr (Seg.mono (seg_elem e (a + 32 * (Check.offset ns u.1.val + u.2.val)) (by omega)) (fun x hx => ?_) le_rfl)
          fun _ _ => by simp only [hu, forall_const, eq_comm]
        exact ⟨hu, hx⟩
      · exact (seg_free.mono (Set.empty_subset _) le_rfl).congr fun _ _ => by simp [hu]
  refine (((Seg.pi one fun u u' c => Set.disjoint_left.2 ?_).mono ?_ le_rfl).equiv (Equiv.curry _ _ _).symm).congr
    fun f y => ⟨fun r i v => r (i, v), fun r u => r u.1 u.2⟩
  · rintro x ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    rcases lt_trichotomy u.1.val u'.1.val with l | l | l
    · have := offset_le ns l; omega
    · rw [l] at h2 h3; exact c (Prod.ext (Fin.ext l) (Fin.ext (by omega)))
    · have := offset_le ns l; omega
  · intro x hx
    obtain ⟨u, h1, h2, h3⟩ := Set.mem_iUnion.1 hx
    have := offset_le ns u.1.isLt
    exact ⟨by omega, by omega⟩
theorem planShape_sum (rq : Request) : (planShape rq).sum = 5600 * rq.plan.fresh + 6144 * rq.plan.attempts.length := by
  have := Facts.lanes.1 rq _ _ (Facts.families_shaped (fun _ _ _ => ⟨fun _ => 0, fun _ => 0, 0⟩) 0 0 0 0).1
  rw [show planShape rq = _ from this, Facts.laneShape_sum, Facts.dealerShape_sums.1, Facts.dealerShape_sums.2]; ring
instance : Nonempty (PartOne F M) := ⟨(Classical.arbitrary (Seed F M)).padOne⟩
instance : Nonempty (PartTwo F M) := ⟨(Classical.arbitrary (Seed F M)).padTwo 0 0⟩
theorem near_padTwo {rq : Request} (ok : rq.plan.Ok) : Near (fun (x : Fin 772224 → Fin 256) (y : PartTwo F M) =>
    (padTwoOf e e' (ext x) (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)).restrict rq = y.restrict rq) 0 := by
  have hn : rq.plan.fresh ≤ 64 := ok.1
  have hK : rq.plan.attempts.length ≤ 64 := ok.2.2.1
  have cn : (toCount rq.plan.fresh).val = rq.plan.fresh := min_eq_left hn
  have cK : (toCount rq.plan.attempts.length).val = rq.plan.attempts.length := min_eq_left hK
  set n := rq.plan.fresh with en
  set K := rq.plan.attempts.length with eK
  have off := offset_five (ns := 5600 * n + 6144 * K) (by omega)
  have b1 : Side.bytes .nonce * n * (Side.n .nonce + Side.b .nonce) = 5600 * n := by
    show 160 * n * 35 = _; ring
  have b2 : Side.bytes .commit * K * (Side.n .commit + Side.b .commit) = 6144 * K := by
    show 192 * K * 32 = _; ring
  have s1 := seg_dealt (L := 772224) .nonce n 0 (by omega)
  have s2 := seg_dealt (L := 772224) .commit K (5600 * n) (by omega)
  have s3 := seg_levels (L := 772224) e (5600 * n + 6144 * K) (5600 * n + 6144 * K) (by omega)
  have s4 := seg_tail (L := 772224) e e' (5600 * n + 6144 * K + 32 * Check.offset (5600 * n + 6144 * K) 5) (by omega)
  rw [b1] at s1; rw [b2] at s2
  have all := (s1.prod s2 (by rw [Set.Ico_disjoint_Ico]; omega)).prod (s3.prod s4 (by rw [Set.Ico_disjoint_Ico]; omega))
    (by simp only [Set.disjoint_union_left, Set.disjoint_union_right, Set.Ico_disjoint_Ico]; omega)
  refine all.near.mono (fun x y r => ?_) le_rfl (by simp)
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := r
  unfold PartTwo.restrict padTwoOf
  simp only [cn, cK, planShape_sum, ← en, ← eK]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · funext k c l; simp only; split_ifs with d
    · exact r1 k c l d.1 (planeD_of _ d.2)
    · rfl
  · funext k c l; simp only; split_ifs with d
    · exact r2 k c l d.1 (planeD_of _ d.2)
    · rfl
  · funext i v; simp only; split_ifs with d
    · exact r3 i v d
    · rfl
  · simp only [r4]

/-! ## The record -/
variable (F M) in
/-- The value that one stream of a label gives. -/
abbrev Item : Label → Type
  | .nonce => NoncePiece | .attempt => AttemptPiece | .eta => Eta
  | .adder s => (Fin s.coords → Adder.Seed s.n) × (Fin s.coords → Adder.Seed s.n)
  | .salt | .linkMac | .request _ | .exchangeMac | .onlineMac => B32
  | .proofDealer | .proof _ => Stream F | .coins _ => Coins F | .coinKeys _ => CoinKeys F
  | .dealer => PartOne F M × (Fin 65 → Fin 65 → PartTwo F M)
  | .chi => Chi | .keyMasks => Fin 256 → Tag | .etaKey => M.F × M.F | .tagMasks => Tag × Tag
  | .pad _ => Unit
instance (l : Label) : Finite (Item F M l) := by cases l <;> infer_instance
instance (l : Label) : Nonempty (Item F M l) := by cases l <;> infer_instance
/-- The count of samplers on one stream of a label. -/
def Label.cost : Label → ℕ | .nonce | .coins _ | .chi | .keyMasks | .tagMasks => 1 | .attempt => 2 | _ => 0
/-- The stream gives the value, as far as a batch of the request reads it of piece `K`, and its samplers keep to the bytes read. -/
def Gave (K : Piece) (rq : Request) : (l : Label) → Flow → Item F M l → Prop
  | .nonce, f, y => belowQ.Fits f 0 1280 ∧ nonceOf f = y
  | .attempt, f, y => ((below 342 511).Fits f 0 1280 ∧ (below 18 31).Fits f ((below 342 511).place f 0 1280) 1536) ∧ attemptOf f = y
  | .eta, f, y => (fun j => ((f j.val).val : ZMod 16)) = y
  | .adder s, f, y => (K = 0 → ∀ c, HalfEq s.shape (planesAt s (planeA s) f 0 (Side.bytes s) c) (y.1 c)) ∧
      (K = 1 → ∀ c, MaskEq s.shape (planesAt s (planeB s) f 0 (Side.bytes s) c) (y.2 c))
  | .salt, f, y | .linkMac, f, y | .request _, f, y | .exchangeMac, f, y | .onlineMac, f, y => y = bitsAt f 0 256
  | .proofDealer, f, y | .proof _, f, y => y = fun j => elemAt e f (32 * j.val)
  | .coins _, f, y => (coin e).Fits f 32 5 ∧ coinsOf e f = y
  | .coinKeys _, f, y => y = (elemAt e f 0, fun k => elemAt e f (32 * (k.val + 1)))
  | .dealer, f, y => (K = 0 → y.1 = padOneOf e e' f) ∧ (K = 1 →
      (padTwoOf e e' f (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)).restrict rq =
        (y.2 (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)).restrict rq)
  | .chi, f, y => belowQ.Fits f 0 25344 ∧
      y = fun r => (fun j => residue f (2816 * r.val + j.val), fun j => residue f (2816 * r.val + 1280 + j.val))
  | .keyMasks, f, y => belowQ.Fits f 0 2304 ∧ y = fun k r => residue f (9 * k.val + r.val)
  | .etaKey, f, y => y = (elemAt e' f 0, elemAt e' f 32)
  | .tagMasks, f, y => belowQ.Fits f 0 18 ∧ y = (fun r => residue f r.val, fun r => residue f (9 + r.val))
  | .pad _, _, _ => True
theorem near_gave {K : Piece} {rq : Request} (ok : K = 1 → rq.plan.Ok) (l : Label) :
    Near (fun (x : Fin l.len → Fin 256) y => Gave e e' K rq l (ext x) y) (l.cost * Rd.eps) := by
  have b32 : Near (fun (x : Fin 32 → Fin 256) (y : B32) => y = bitsAt (ext x) 0 256) ((0 : ℕ) * Rd.eps) :=
    (seg_bits 0 32 rfl le_rfl).near.mono (fun _ _ r => r) le_rfl (by simp)
  have str : Near (fun (x : Fin (32 * 512) → Fin 256) (y : Stream F) => y = fun j => elemAt e (ext x) (32 * j.val))
      ((0 : ℕ) * Rd.eps) := (seg_elems e 0 512 (by omega)).near.mono (fun _ _ r => by simpa only [zero_add] using r) le_rfl (by simp)
  cases l with
  | nonce => exact near_nonce.mono (fun _ _ r => r) le_rfl (by simp [Label.cost])
  | attempt => exact near_attempt.mono (fun _ _ r => r) le_rfl (by simp [Label.cost])
  | eta => exact near_eta.mono (fun _ _ r => r) le_rfl (by simp)
  | adder s =>
    rcases piece_cases K with rfl | rfl | rfl
    · refine (near_pull (seg_planes (L := (Label.adder s).len) s (planes_A s) 0 1 0 one_pos (by cases s <;> decide)).near
        push_fst).mono (fun x y r => ⟨fun _ c => halfEq_of s fun l hl => ?_, fun c => absurd c (by decide)⟩) le_rfl (by simp)
      simpa only [mul_zero, add_zero, mul_one] using r c l hl
    · refine (near_pull (seg_planes (L := (Label.adder s).len) s (planes_B s) 0 1 0 one_pos (by cases s <;> decide)).near
        push_snd).mono (fun x y r => ⟨fun c => absurd c (by decide), fun _ c => maskEq_of s fun l hl => ?_⟩) le_rfl (by simp)
      simpa only [mul_zero, add_zero, mul_one] using r c l hl
    · exact near_free.mono (fun _ _ _ => ⟨fun c => absurd c (by decide), fun c => absurd c (by decide)⟩) le_rfl (by simp)
  | salt => exact b32
  | linkMac => exact b32
  | request i => exact b32
  | exchangeMac => exact b32
  | onlineMac => exact b32
  | proofDealer => exact str
  | proof i => exact str
  | coins i => exact (near_coins e).mono (fun _ _ r => r) le_rfl (by simp [Label.cost])
  | coinKeys i =>
    refine ((seg_elem (L := 32 * 6) e 0 (by omega)).pair (seg_elems e 32 5 (by omega)) (by omega) (by omega)).near.mono
      (fun x y r => r.trans ?_) le_rfl (by simp)
    simp only [mul_add, mul_one, add_comm 32]
    rfl
  | dealer =>
    rcases piece_cases K with rfl | rfl | rfl
    · exact (near_pull (seg_padOne (L := 772224) e e' (by omega)).near push_fst).mono
        (fun x y r => ⟨fun _ => r, fun c => absurd c (by decide)⟩) le_rfl (by simp)
    · exact (near_pull (near_padTwo e e' (ok rfl)) ((push_snd.comp (push_eval (toCount rq.plan.fresh))).comp
        (push_eval (toCount rq.plan.attempts.length)))).mono (fun x y r => ⟨fun c => absurd c (by decide), fun _ => r⟩) le_rfl (by simp)
    · exact near_free.mono (fun _ _ _ => ⟨fun c => absurd c (by decide), fun c => absurd c (by decide)⟩) le_rfl (by simp)
  | chi =>
    have := Seg.vec (L := 25344) (a := 0) (w := 2816) (n := 9) (t := fun r (f : ℕ → Fq) =>
      ((fun j => f (0 + 2816 * r + j.val), fun j => f (0 + 2816 * r + 1280 + j.val)) : (Fin 1280 → Fq) × (Fin 1536 → Fq)))
      fun r hr => (seg_run _ 1280 (by omega)).pair (seg_run _ 1536 (by omega)) (by omega) (by omega)
    simp only [zero_add] at this
    exact (near_residues (n := 25344) this).mono (fun _ _ r => r) le_rfl (by simp [Label.cost])
  | keyMasks =>
    have := Seg.vec (L := 2304) (a := 0) (w := 9) (n := 256) (t := fun k (f : ℕ → Fq) =>
      (fun r => f (0 + 9 * k + r.val) : Fin 9 → Fq)) fun k hk => seg_run _ 9 (by omega)
    simp only [zero_add] at this
    exact (near_residues (n := 2304) this).mono (fun _ _ r => r) le_rfl (by simp [Label.cost])
  | etaKey =>
    exact ((seg_elem (L := 64) e' 0 (by omega)).pair (seg_elem e' 32 (by omega)) (by omega) (by omega)).near.mono
      (fun _ _ r => r) le_rfl (by simp)
  | tagMasks =>
    have := (seg_run (V := Fq) (L := 18) 0 9 (by omega)).pair (seg_run 9 9 (by omega)) (by omega) (by omega)
    simp only [zero_add] at this
    exact (near_residues (n := 18) this).mono (fun _ _ r => r) le_rfl (by simp [Label.cost])
  | pad i => exact near_free.mono (fun _ _ _ => trivial) le_rfl (by simp)
/-- A stream: a label and an item. -/
abbrev Src := Σ l : Label, Fin l.items
/-- A seed as the values of its streams. -/
def unpack (v : Seed F M) : (x : Src) → Item F M x.1
  | ⟨.nonce, k⟩ => v.nonce k | ⟨.attempt, k⟩ => v.attempt k | ⟨.eta, k⟩ => v.eta k
  | ⟨.adder s, k⟩ => (v.halves s k, v.halvesB s k) | ⟨.salt, _⟩ => v.salt | ⟨.proofDealer, _⟩ => v.proofDealer
  | ⟨.coins i, _⟩ => v.coins i | ⟨.proof i, _⟩ => v.proof i | ⟨.coinKeys i, _⟩ => v.coinKeys i
  | ⟨.dealer, _⟩ => (v.padOne, v.padTwo) | ⟨.linkMac, _⟩ => v.linkMac | ⟨.request i, _⟩ => v.requestTag i
  | ⟨.exchangeMac, _⟩ => v.exchangeMac | ⟨.onlineMac, _⟩ => v.onlineMac | ⟨.chi, _⟩ => v.batchKey.1
  | ⟨.keyMasks, _⟩ => v.batchKey.2 | ⟨.etaKey, k⟩ => (v.attemptKey k).2.2
  | ⟨.tagMasks, k⟩ => ((v.attemptKey k).1, (v.attemptKey k).2.1) | ⟨.pad _, _⟩ => ()
/-- The only item of a label with one item. -/
abbrev only : Fin 1 := 0
/-- The seed with the given values of its streams. -/
def pack (w : (x : Src) → Item F M x.1) : Seed F M where
  nonce k := w ⟨.nonce, k⟩
  attempt k := w ⟨.attempt, k⟩
  eta k := w ⟨.eta, k⟩
  halves s k := (w ⟨.adder s, k⟩).1
  halvesB s k := (w ⟨.adder s, k⟩).2
  salt := w ⟨.salt, only⟩
  proofDealer := w ⟨.proofDealer, only⟩
  coins i := w ⟨.coins i, only⟩
  proof i := w ⟨.proof i, only⟩
  coinKeys i := w ⟨.coinKeys i, only⟩
  padOne := (w ⟨.dealer, only⟩).1
  padTwo := (w ⟨.dealer, only⟩).2
  linkMac := w ⟨.linkMac, only⟩
  requestTag i := w ⟨.request i, only⟩
  exchangeMac := w ⟨.exchangeMac, only⟩
  onlineMac := w ⟨.onlineMac, only⟩
  batchKey := (w ⟨.chi, only⟩, w ⟨.keyMasks, only⟩)
  attemptKey k := ((w ⟨.tagMasks, k⟩).1, (w ⟨.tagMasks, k⟩).2, w ⟨.etaKey, k⟩)
theorem push_unpack : Push (unpack (F := F) (M := M)) := by
  refine push_equiv ⟨unpack, pack, fun _ => rfl, fun w => funext fun x => ?_⟩
  obtain ⟨l, k⟩ := x
  cases l <;> first | rfl | (obtain rfl : k = only := Subsingleton.elim (α := Fin 1) _ _; rfl)
theorem streamsOf_eq (x : Place → Fin 256) (s : Src) :
    streamsOf x s.1 s.2.val = ext (x ∘ fun j : Fin s.1.len => (⟨s.1, s.2, j⟩ : Place)) := by
  funext i
  unfold streamsOf ext
  by_cases c : i < s.1.len
  · rw [dif_pos c, dif_pos ⟨s.2.isLt, c⟩]; rfl
  · rw [dif_neg c, dif_neg fun h => c h.2]
theorem cost_sum : ∑ s : Src, s.1.cost = 260 := by
  rw [Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  decide
/-- **One record.** -/
theorem near_record {K : Piece} {rq : Request} (ok : K = 1 → rq.plan.Ok) :
    Near (fun (x : Place → Fin 256) (v : Seed F M) => Within e (streamsOf x) ∧ Alike K rq (seedOf e e' (streamsOf x)) v)
      (260 * Rd.eps) := by
  have g := Gets.pi (ι := Src) (fun s => gets_part (u := fun j : Fin s.1.len => (⟨s.1, s.2, j⟩ : Place))
    (fun j j' h => congrArg Prod.snd (eq_of_heq (Sigma.mk.inj h).2)) (near_gave e e' ok s.1)) fun s s' c =>
      Set.disjoint_left.2 (by
        rintro _ ⟨j, rfl⟩ ⟨j', h⟩
        exact c (congrArg (fun p : Place => (⟨p.1, p.2.1⟩ : Src)) h).symm)
  refine (near_pull g.near push_unpack).mono (fun x v r => ?_) le_rfl (le_of_eq ?_)
  · simp only [← streamsOf_eq] at r
    generalize streamsOf x = str at r
    refine ⟨⟨fun k hk => ⟨(r ⟨.nonce, k, hk⟩).1, (r ⟨.attempt, k, hk⟩).1.1, (r ⟨.attempt, k, hk⟩).1.2, (r ⟨.tagMasks, k, hk⟩).1⟩,
      (r ⟨.chi, only⟩).1, (r ⟨.keyMasks, only⟩).1, fun i => (r ⟨.coins i, only⟩).1⟩,
      ⟨funext fun k => (r ⟨.nonce, k⟩).2, funext fun k => (r ⟨.attempt, k⟩).2, funext fun k => r ⟨.eta, k⟩,
        (r ⟨.salt, only⟩).symm, (r ⟨.proofDealer, only⟩).symm, funext fun i => (r ⟨.coins i, only⟩).2,
        funext fun i => (r ⟨.proof i, only⟩).symm, funext fun i => (r ⟨.coinKeys i, only⟩).symm, (r ⟨.linkMac, only⟩).symm,
        funext fun i => (r ⟨.request i, only⟩).symm, (r ⟨.exchangeMac, only⟩).symm, (r ⟨.onlineMac, only⟩).symm,
        Prod.ext (r ⟨.chi, only⟩).2.symm (r ⟨.keyMasks, only⟩).2.symm, funext fun k => ?_⟩,
      fun c s k => (r ⟨.adder s, k⟩).1 c, fun c s k => (r ⟨.adder s, k⟩).2 c, fun c => ((r ⟨.dealer, only⟩).1 c).symm,
      (r ⟨.dealer, only⟩).2⟩
    have a := (r ⟨.tagMasks, k⟩).2
    exact Prod.ext (congrArg Prod.fst a).symm (Prod.ext (congrArg Prod.snd a).symm (r ⟨.etaKey, k⟩).symm)
  · rw [← sum_mul, ← Nat.cast_sum, cost_sum]; rfl
end Nunatak.Engine.Labels
