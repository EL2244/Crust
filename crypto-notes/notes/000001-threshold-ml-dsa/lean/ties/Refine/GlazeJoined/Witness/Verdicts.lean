import Refine.GlazeJoined.Statement.Proofs
import Refine.GlazeJoined.Proof.Soft
import Refine.GlazeJoined.Proof.Arg.Bounds
import Refine.GlazeProof.Witness.Verifier
/-! # Both verifiers accept some proof -/
noncomputable section
namespace Refine.GlazeJoined.Witness
open Rust Classical Finset
open Common (Bytes)
open Mldsa (read)
open Glaze (F Flow Hash)
open Glaze.Argument (Reads many fresh bits element octet sample many_of fresh_of element_of sample_of matrix_zero)

/-! ## Reads of zeros -/

theorem softs_of {α : Type} (p : Soft α) (w : ℕ) (x : α) (n a : ℕ) (h : ∀ i < n, p (some (a + w * i)) = (x, some (a + w * i + w))) :
    softs n p (some a) = (.replicate n x, some (a + w * n)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [softs_succ, ih fun i hi => h i (by omega), h n (by omega), List.replicate_succ', mul_add, mul_one, add_assoc]
theorem soft_of {α : Type} {p : Reads α} {d x : α} {a b : ℕ} (h : p a = some (x, b)) : soft p d (some a) = (x, some b) := by
  simp [soft, h]
/-- The bits of B from a to b are there, and zero. -/
def Blank (B : Bytes) (a b : ℕ) : Prop := ∀ k w, a ≤ k → k + w ≤ b → bits B w k = some (0, k + w)
variable {B : Bytes} {a b : ℕ}
theorem Blank.number (h : Blank B a b) (w k : ℕ) (h1 : a ≤ k) (h2 : k + w ≤ b) : readN B w (some k) = (0, some (k + w)) := soft_of (h k w h1 h2)
theorem Blank.elements (h : Blank B a b) (n k : ℕ) (h1 : a ≤ k) (h2 : k + 44 * n ≤ b) : readF B n (some k) = (.replicate n 0, some (k + 44 * n)) :=
  softs_of _ 44 _ n k fun i hi => soft_of (by simpa using element_of (h (k + 44 * i) 44 (by omega) (by omega)) (by decide))
theorem Blank.octets (h : Blank B a b) (n k : ℕ) (h1 : a ≤ k) (h2 : k + 8 * n ≤ b) : readB B n (some k) = (zeros n, some (k + 8 * n)) :=
  softs_of _ 8 _ n k fun i hi => soft_of (by
    show (bits B 8 (k + 8 * i)).bind _ = _
    rw [h (k + 8 * i) 8 (by omega) (by omega)]; rfl)
theorem step_le {i n w : ℕ} (h : i < n) : w * i + w ≤ w * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h

/-! ## The streams -/

/-- After four zero bytes, candidate t of six bytes is (t + 1) 2^24, and candidate t of four bytes is t. -/
def pointFlow : Flow := fun j => if 4 ≤ j ∧ j % 6 = 1 then .ofNat 256 (j / 6) else 0
def placeFlow : Flow := fun j => if j % 4 = 0 then .ofNat 256 (j / 4 - 1) else 0
def plain : Hash := fun l _ => if l = "glaze-joined/points" then pointFlow else if l = "glaze-joined/positions" then placeFlow else 0
theorem distinct_of {α : Type} (p : Reads α) (keep : α → Prop) (w : ℕ) (g : ℕ → α) (n : ℕ)
    (h : ∀ i < n, p (4 + w * i) = some (g i, 4 + w * (i + 1))) (hk : ∀ i < n, keep (g i)) (hg : ∀ i < n, ∀ j < n, g i = g j → i = j) :
    distinct p keep n = some ((List.range n).map g) := by
  have run : ∀ m ≤ n, many m p 4 = some ((List.range m).map g, 4 + w * m) := fun m hm => many_of p w g m 4 fun i hi => h i (by omega)
  have fr : ∀ m ≤ n, fresh keep ((List.range m).map g) = (List.range m).map g := fun m hm =>
    fresh_of keep g m (fun i hi => hk i (by omega)) fun i hi j hj => hg i (by omega) j (by omega)
  have ex : ∃ m, ∃ q ∈ many m p 4, (fresh keep q.1).length = n := ⟨n, _, run n le_rfl, by simp [fr n le_rfl]⟩
  have : Nat.find ex = n := (Nat.find_eq_iff ex).2 ⟨⟨_, run n le_rfl, by simp [fr n le_rfl]⟩, fun m hm ⟨q, hq, e⟩ => by
    rw [run m hm.le, Option.mem_def, Option.some.injEq] at hq
    subst hq
    simp [fr m hm.le] at e
    omega⟩
  rw [distinct, dif_pos ex, this, run n le_rfl, Option.map_some, fr n le_rfl]
theorem points_drawn (S : Sizes) (h : S.points ≤ 6) : ∃ e, points S pointFlow = some e := by
  have val : ∀ t < 6, (((t + 1) * 2 ^ 24 : ℕ) : F).val = (t + 1) * 2 ^ 24 := Glaze.Argument.chosen_val
  have rd : ∀ i < 6, number (read pointFlow (4 + 6 * i) 6) = (i + 1) * 2 ^ 24 := by decide
  refine ⟨_, distinct_of _ _ 6 (fun t => (((t + 1) * 2 ^ 24 : ℕ) : F)) _ (fun i hi => sample_of _ _ _ (rd i (by omega)) (by rw [Glaze.P_eq]; omega))
    (fun i hi => by rw [val i (by omega)]; omega) fun i hi j hj e => ?_⟩
  have := congrArg ZMod.val e
  rw [val i (by omega), val j (by omega)] at this
  omega
theorem places_drawn (S : Sizes) (h : S.positions ≤ 26) : positions S placeFlow = some (List.range S.positions) := by
  have rd : ∀ i < 26, number (read placeFlow (4 + 4 * i) 4) % 2 ^ 14 = i := by decide
  rw [positions, distinct_of _ _ 4 id _ (fun i hi => by rw [rd i (by omega)]; rfl) (fun _ _ => trivial) fun _ _ _ _ e => e, Option.map_some,
    show 2 ^ 14 = S.positions + (2 ^ 14 - S.positions) by omega, Glaze.Argument.sorted]
theorem short_zero (n : ℕ) (l : String) (h1 : l ≠ "glaze-joined/points") (h2 : l ≠ "glaze-joined/positions") (x : Bytes) : short plain n l x = zeros n := by
  rw [short, plain, if_neg h1, if_neg h2]; simp [Mldsa.read, zeros]
theorem leads (n : ℕ) (h : n = 21 ∨ n = 26) (Z : Bytes) : (List.range 14).foldlM (fun s _ => Glaze.Argument.climb (fun _ _ => Z) s.1 s.2)
    ((List.range n).zipIdx.map (fun x => (x.1, Z)), .replicate (wanted (List.range n)).length Z) = some ([(0, Z)], []) := by
  have : (wanted (List.range 21)).length = 12 ∧ (wanted (List.range 26)).length = 11 := by decide +kernel
  rcases h with rfl | rfl
  · rw [this.1]; rfl
  · rw [this.2]; rfl

/-- The bits that check reads. -/
def span (S : Sizes) : ℕ := 44 * S.degree * S.mixes + 32 + 44 * (S.points * (S.columns - S.mixes)) + 44 * (S.points * S.layers * S.positions) + 32 +
  44 * (S.positions * (S.layers * 17)) + 8 * S.hash * (wanted (List.range S.positions)).length
theorem check_blank {S} (f : Fine S) (h : Blank B a b) (hb : a + span S ≤ b) (ctx pairs test off laws l T) (h1 : l ≠ "glaze-joined/points")
    (h2 : l ≠ "glaze-joined/positions") :
    check plain S ctx pairs (zeros S.hash) test off laws l T B (some a) = some (some ((wanted (List.range S.positions)).length, some (a + span S))) := by
  have bd := f.bounds
  obtain ⟨e, he⟩ := points_drawn S bd.points.2
  have n : S.positions = 21 ∨ S.positions = 26 := by rcases f with rfl | rfl | rfl | rfl <;> simp [narrow, wide]
  unfold span at *
  have r1 := softs_of (readF B S.degree) (44 * S.degree) _ S.mixes a fun i hi => h.elements _ _ (by omega) (by have := step_le (w := 44 * S.degree) hi; omega)
  obtain ⟨u, hu⟩ : ∃ u, u = 44 * S.degree * S.mixes := ⟨_, rfl⟩
  rw [← hu] at r1 hb ⊢
  have r2 := h.number 32 (a + u) (by omega) (by omega)
  have r3 := h.elements (S.points * (S.columns - S.mixes)) (a + u + 32) (by omega) (by omega)
  have r4 := h.elements (S.points * S.layers * S.positions) (a + u + 32 + 44 * (S.points * (S.columns - S.mixes))) (by omega) (by omega)
  have r5 := h.number 32 (a + u + 32 + 44 * (S.points * (S.columns - S.mixes)) + 44 * (S.points * S.layers * S.positions)) (by omega) (by omega)
  obtain ⟨v, hv⟩ : ∃ v, v = a + u + 32 + 44 * (S.points * (S.columns - S.mixes)) + 44 * (S.points * S.layers * S.positions) := ⟨_, rfl⟩
  rw [← hv] at r4 r5
  have r6 := h.elements (S.positions * (S.layers * 17)) (v + 32) (by omega) (by omega)
  have r7 := softs_of (readB B S.hash) (8 * S.hash) _ (wanted (List.range S.positions)).length (v + 32 + 44 * (S.positions * (S.layers * 17))) fun i hi =>
    h.octets _ _ (by omega) (by have := step_le (w := 8 * S.hash) hi; omega)
  have w1 : Works pointFlow 8 := by unfold Works; decide
  have w2 : Works placeFlow 14 := by unfold Works; decide
  have c1 : ∀ T n, counted plain l T "glaze-joined/points" n = pointFlow := fun _ _ => by rw [counted, plain, if_pos rfl]
  have c2 : ∀ T n, counted plain l T "glaze-joined/positions" n = placeFlow := fun _ _ => by
    rw [counted, plain, if_neg (by decide), if_pos rfl]
  obtain ⟨γ, t⟩ : ∃ γ, testChallenge plain S ctx (zeros S.hash) = some γ := by
    rw [testChallenge, plain, if_neg (by decide), if_neg (by decide), matrix_zero]; exact ⟨_, rfl⟩
  have lf : ∀ p x, treeLeaf plain S ctx p x = zeros S.hash := fun _ _ => short_zero _ _ (by decide) (by decide) _
  have nd : treeNode plain S = fun _ _ => zeros S.hash := by funext _ _; exact short_zero _ _ (by decide) (by decide) _
  simp only [check, bind, StateT.bind, pure, StateT.pure, r1, r2, r3, r4, r5, r6, r7, c1, c2, w1, w2, he, places_drawn S bd.positions.2, t, lf, nd,
    not_true, if_false, Option.bind_some, leads _ n, if_true, List.length_replicate]
  congr 4; omega

/-! ## The proofs -/

theorem mixes_zero (S laws l T) (h1 : l ≠ "glaze-joined/points") (h2 : l ≠ "glaze-joined/positions") : ∃ γ, combinations plain S laws l T = some γ := by
  rw [combinations, Glaze.Argument.challenges, plain, if_neg h1, if_neg h2, matrix_zero]; exact ⟨_, rfl⟩
theorem fold_some (c : ℤ) (j : ℕ) (l : List ℕ) (x : List ℤ) :
    ∃ y, l.foldlM (fun (p : List ℤ × ℕ) _ => some (p.1 ++ [c], p.2)) (x, j) = some (y, j) := by
  induction l generalizing x with
  | nil => exact ⟨_, rfl⟩
  | cons i l ih => exact ih _
theorem test_zero (L T) : ∃ G, testMatrix plain L T = some G := by
  have row : ∀ a, ∃ x, matrixRow 0 a = some (x, a + 1028) := fun a => by
    have z : ∀ i, number (read 0 i 4) = 0 := fun _ => by simp [Mldsa.read, number, Nat.ofDigits]
    simp only [matrixRow, z, Nat.zero_div, Nat.ofNat_pos, if_true, Option.elim_some, Option.map_some]
    exact fold_some _ _ _ _
  choose x hx using row
  rw [testMatrix, Glaze.Argument.challenges, plain, if_neg (by decide), if_neg (by decide),
    many_of _ 1028 (fun i => x (0 + 1028 * i)) _ 0 fun i _ => by rw [hx, mul_add, mul_one, add_assoc]]
  exact ⟨_, rfl⟩
theorem blank_zeros (n : ℕ) : Blank (zeros n) 0 (8 * n) ∧ number (zeros n) = 0 := by
  have z : number (zeros n) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [zeros, List.replicate_succ, number_cons, ← zeros, ih]; rfl
  exact ⟨fun k w _ h => by rw [bits, if_pos (by simpa [zeros] using h), z]; simp, z⟩
theorem key_accepts {L} (hL : L = narrow ∨ L = wide) : verifyKey plain L [] (zeros L.key.hash) [] [] 0 (zeros L.keyProof) = some true := by
  have f : Fine L.key := by rcases hL with rfl | rfl <;> simp [Fine]
  obtain ⟨h, z⟩ := blank_zeros L.keyProof
  have num : (8 * L.key.hash + 44 * (L.key.tests * L.key.span) + span L.key + 8 * ((L.key.mostNodes - (wanted (List.range L.key.positions)).length) * L.key.hash)
      + 7) / 8 = L.keyProof := by rcases hL with rfl | rfl <;> decide +kernel
  obtain ⟨γ, hγ⟩ := mixes_zero L.key (keyLaws [] 0) "glaze-joined/key-proof" (keyOpening [] (zeros L.key.hash) [] [] 0) (by decide) (by decide)
  have r1 := h.octets L.key.hash 0 le_rfl (by omega)
  have r2 := h.elements (L.key.tests * L.key.span) (0 + 8 * L.key.hash) (by omega) (by omega)
  have r3 := check_blank f (a := 0 + 8 * L.key.hash + 44 * (L.key.tests * L.key.span)) (fun k w _ => h k w (by omega)) (by omega) [] keyPairs
    (.replicate (L.key.tests * L.key.span) 0) 0 γ "glaze-joined/key-proof" (keyOpening [] (zeros L.key.hash) [] [] 0) (by decide) (by decide)
  have r4 := h.octets ((L.key.mostNodes - (wanted (List.range L.key.positions)).length) * L.key.hash)
    (0 + 8 * L.key.hash + 44 * (L.key.tests * L.key.span) + span L.key) (by omega) (by omega)
  have d : ∀ t, blockDigest plain L.key [] (zeros L.key.hash) t = zeros L.key.hash := fun _ => short_zero _ _ (by decide) (by decide) _
  rw [verifyKey, if_neg (by simp [zeros])]
  simp only [bind, StateT.bind, pure, StateT.pure, r1, r2, d, hγ, r3, ne_eq, not_true, if_false, Option.bind_some, Option.mem_def, Option.some.injEq,
    exists_eq_left', r4, decide_eq_true_iff]
  exact ⟨by simp [zeros], _, rfl, by simp only [zeros, List.length_replicate]; omega, by rw [z, Nat.zero_div]⟩

/-- Each of the n entries of z, from bit a on, holds 2^25. All else is zero. -/
def word (a n : ℕ) : ℕ := Nat.ofDigits (2 ^ 26) (.replicate n (2 ^ 25)) * 2 ^ a
theorem word_lt (a n : ℕ) : word a n < 2 ^ (a + 26 * n) := by
  have := Nat.ofDigits_lt_base_pow_length (b := 2 ^ 26) (l := .replicate n (2 ^ 25)) (by norm_num) (by simp)
  rw [List.length_replicate, ← pow_mul] at this
  rw [word, add_comm, pow_add]; exact Nat.mul_lt_mul_of_pos_right this (by positivity)
theorem score_verdict {L} (hL : L = narrow ∨ L = wide) (s : Input) (hs : s.Formed) (a e : ℕ) (ha : a = 8 * L.block.hash + 44 * (L.block.tests * L.block.span) +
    44 * 267 + 8 * 32 + 44 * L.rows) (he : e = a + 26 * L.rows + 44 * 133 + 215 + span L.block) (hB : number B = word a L.rows) (l1 : e ≤ 8 * B.length)
    (l2 : B.length ≤ L.mostProof) : ∃ y, verify plain L s B = some (if (e + 7) / 8 = B.length then some y else none) := by
  have f : Fine L.block := by rcases hL with rfl | rfl <;> simp [Fine]
  have top : ∀ k, a + 26 * L.rows ≤ k → number B / 2 ^ k = 0 := fun k hk =>
    Nat.div_eq_of_lt (hB ▸ (word_lt a _).trans_le (Nat.pow_le_pow_right (by norm_num) hk))
  have h0 : Blank B 0 a := fun k w _ h => by
    rw [bits, if_pos (by omega), hB, word, show a = a - k - w + w + k by omega, pow_add, pow_add, ← mul_assoc, ← mul_assoc,
      Nat.mul_div_cancel _ (by positivity), Nat.mul_mod_left]
  have h1 : Blank B (a + 26 * L.rows) e := fun k w h h' => by rw [bits, if_pos (by omega), top k h]; rfl
  have z := softs_of ((fun x : ℕ => (x : ℤ) - 2 ^ 25) <$> readN B 26 : Soft ℤ) 26 0 L.rows a fun i hi => by
    have : bits B 26 (a + 26 * i) = some (2 ^ 25, a + 26 * i + 26) := by
      rw [bits, if_pos (by omega), hB, word, pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity), pow_mul,
        Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by norm_num) _ (by simp), List.drop_replicate, show L.rows - i = L.rows - i - 1 + 1 by omega,
        List.replicate_succ, Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by norm_num)]
    show StateT.map _ _ _ = _
    simp only [StateT.map, readN, soft_of this, bind, pure]; norm_num
  have r1 := h0.octets L.block.hash 0 le_rfl (by omega)
  have r2 := h0.elements (L.block.tests * L.block.span) (0 + 8 * L.block.hash) (by omega) (by omega)
  have r3 := h0.elements 267 (0 + 8 * L.block.hash + 44 * (L.block.tests * L.block.span)) (by omega) (by omega)
  have r4 := h0.octets 32 (0 + 8 * L.block.hash + 44 * (L.block.tests * L.block.span) + 44 * 267) (by omega) (by omega)
  have r5 := h0.elements L.rows (0 + 8 * L.block.hash + 44 * (L.block.tests * L.block.span) + 44 * 267 + 8 * 32) (by omega) (by omega)
  rw [show 0 + 8 * L.block.hash + 44 * (L.block.tests * L.block.span) + 44 * 267 + 8 * 32 + 44 * L.rows = a by omega] at r5
  have r6 := h1.elements 133 (a + 26 * L.rows) le_rfl (by omega)
  have r7 := softs_of (readN B 1) 1 0 215 (a + 26 * L.rows + 44 * 133) fun i hi => h1.number _ _ (by omega) (by omega)
  obtain ⟨m, hm, m1, m2⟩ : ∃ m : Sent, readSent L B (some 0) = (m, some (a + 26 * L.rows + 44 * 133 + 1 * 215)) ∧ m.root = zeros L.block.hash ∧
      m.z = .replicate L.rows 0 := ⟨_, by simp only [readSent, bind, StateT.bind, pure, StateT.pure, r1, r2, r3, r4, r5, z, r6, r7]; rfl, rfl, rfl⟩
  obtain ⟨G, hG⟩ := test_zero L (withMask (opening plain L s m) m.masked)
  obtain ⟨γ, hγ⟩ := mixes_zero L.block (laws L s G m) "glaze-joined/proof" (closing plain L s m) (by decide) (by decide)
  have r8 := check_blank f (a := a + 26 * L.rows + 44 * 133 + 1 * 215) (fun k w _ => h1 k w (by omega)) (by omega) s.context L.pairs m.test m.offsets γ
    "glaze-joined/proof" (closing plain L s m) (by decide) (by decide)
  rw [← m1] at r8
  rw [verify, if_neg (by simp [hs, l2]), hm]
  dsimp only
  rw [if_neg (by rw [m2]; rcases hL with rfl | rfl <;> decide), hG]
  simp only [bind, Option.bind_some, hγ, r8, pure, Option.mem_def, Option.some.injEq, exists_eq_left', Ended]
  rw [show a + 26 * L.rows + 44 * 133 + 1 * 215 + span L.block = e by omega, top e (by omega)]
  exact ⟨_, if_congr (by simp) rfl rfl⟩

theorem both : ∀ L, L = narrow ∨ L = wide → ∃ H, (∃ s π y, verify H L s π = some (some y) ∧ verify H L s (π ++ [0]) = some none) ∧
    ∃ ctx d binding U t π, verifyKey H L ctx d binding U t π = some true ∧ verifyKey H L ctx d binding U t (π ++ [0]) = some false := by
  intro L hL
  refine ⟨plain, ?_, [], _, [], [], 0, _, key_accepts hL, if_pos (by simp [zeros])⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 257 * 257 := ⟨_, rfl⟩
  let s : Input := ⟨[], [], 0, ⟨1, 0, 1, 0, 1, 1⟩, Vector.replicate _ 0, .replicate n 0, (0, 0), [], [], 0, 0, 0⟩
  have hs : s.Formed := ⟨List.length_replicate.trans hn, by simp [s]⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 8 * L.block.hash + 44 * (L.block.tests * L.block.span) + 44 * 267 + 8 * 32 + 44 * L.rows := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = a + 26 * L.rows + 44 * 133 + 215 + span L.block := ⟨_, rfl⟩
  have room : (e + 7) / 8 + 1 ≤ L.mostProof := by rw [he, ha]; rcases hL with rfl | rfl <;> decide +kernel
  have v : number (le ((e + 7) / 8) (word a L.rows)) = word a L.rows := by
    rw [number_le, Nat.mod_eq_of_lt]
    rw [show 256 = 2 ^ 8 by norm_num, ← pow_mul]
    exact (word_lt ..).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨y, hy⟩ := score_verdict hL s hs a e ha he v (by simp; omega) (by simp; omega)
  obtain ⟨y', hy'⟩ := score_verdict (B := le ((e + 7) / 8) (word a L.rows) ++ [0]) hL s hs a e ha he
    (Eq.trans (by simp [number, Nat.ofDigits_append]) v) (by simp; omega) (by simpa using room)
  exact ⟨s, _, y, by rw [hy, if_pos (by simp)], by rw [hy', if_neg (by simp)]⟩

end Refine.GlazeJoined.Witness
