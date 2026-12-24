import Proof.Math.DsaSample
/-!
# The challenge as a list of offsets

The code follows the positions of the τ terms through the shuffle of Algorithm 29, and writes 256 − i for +Xⁱ, 512 − i for −Xⁱ.
-/
namespace PQ.Math.Dsa
open PQ.Spec PQ.Spec.Dsa PQ.Spec.Keccak
variable [Perm]

/-- The offsets from the bytes z, if they suffice. -/
def challenge (τ : Nat) (z : List Byte) : Option (List Nat) :=
  if (ballWalk τ z).1 = 256 then
    some ((ballWalk τ z).2.zipIdx.map fun e => 256 + 256 * (little (z.take 8) / 2 ^ e.2 % 2) - e.1)
  else none

/-- Coefficient j of the term with offset o. -/
def termAt (o j : Nat) : Int := if o + j = 256 then 1 else if o + j = 512 then -1 else 0

def ofOffsets (os : List Nat) : Poly := poly fun j => (os.map (termAt · j)).sum

/-- c has the signs σ n at the positions p[n], which are distinct and below i, and zeros elsewhere. -/
structure Terms (σ : Nat → Int) (c : Poly) (i : Nat) (p : List Nat) : Prop where
  nodup : p.Nodup
  below : ∀ t ∈ p, t < i
  sign : ∀ n t, p[n]? = some t → c.at t = σ n
  zero : ∀ j < 256, j ∉ p → c.at j = 0

omit [Perm] in
theorem at_put (w : Poly) {i : Nat} (h : i < 256) (v : Int) (j : Nat) : (w.put i v).at j = if j = i then v else w.at j := by
  simp only [Poly.at, Poly.put, Array.getD_eq_getD_getElem?, Vector.toArray_setIfInBounds, Array.getElem?_setIfInBounds,
    Vector.size_toArray, h, ite_true]
  by_cases e : i = j
  · simp [e]
  · simp [e, Ne.symm e]

omit [Perm] in
theorem at_zero (j : Nat) : (0 : Poly).at j = 0 := by
  by_cases h : j < 256
  · rw [at_eq _ h]; simp
  · simp [Poly.at, h]

omit [Perm] in
theorem Terms.step {σ c i p} (h : Terms σ c i p) (hi : i < 256) {j : Nat} (hj : j ≤ i) :
    Terms σ ((c.put i (c.at j)).put j (σ p.length)) (i + 1) (p.map (fun t => if t = j then i else t) ++ [j]) := by
  have hb := h.below
  have old {t} (ht : t ∈ p.map fun t => if t = j then i else t) : t ≠ j ∧ t ≤ i := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    have := hb u hu; split <;> omega
  refine ⟨?_, fun t ht => ?_, fun n t e => ?_, fun k hk hn => ?_⟩
  · refine List.nodup_append.2 ⟨?_, by simp, fun a ha b hb' => ?_⟩
    · refine List.Pairwise.map _ (fun a b => ?_) (List.Pairwise.and_mem.1 h.nodup)
      rintro ⟨ha, hb', ne⟩
      have := hb a ha; have := hb b hb'
      split <;> split <;> omega
    · cases List.mem_singleton.1 hb'; exact (old ha).1
  · rcases List.mem_append.1 ht with ht | ht
    · have := (old ht).2; omega
    · cases List.mem_singleton.1 ht; omega
  · rw [at_put _ (by omega), at_put _ hi]
    by_cases hn : n < p.length
    · rw [List.getElem?_append_left (by simpa using hn), List.getElem?_map, List.getElem?_eq_getElem hn] at e
      have s := h.sign n _ (List.getElem?_eq_getElem hn)
      have l := hb _ (List.getElem_mem hn)
      simp only [Option.map_some, Option.some.injEq] at e
      split at e
      · rename_i q; rw [ite_eq_right (by omega), ite_eq_left e.symm, ← q, s]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ← e, s]
    · rw [List.getElem?_append_right (by simpa using hn), List.length_map] at e
      have : n - p.length = 0 := by
        have := (List.getElem?_eq_some_iff.1 e).1; simpa using this
      rw [this] at e; cases e
      rw [ite_eq_left rfl, show n = p.length by omega]
  · simp only [List.mem_append, List.mem_map, List.mem_singleton, not_or, not_exists, not_and] at hn
    rw [at_put _ (by omega), ite_eq_right hn.2, at_put _ hi]
    split
    · rename_i q
      exact h.zero j (by omega) fun m => hn.1 j m (by simp [q])
    · exact h.zero k hk fun m => hn.1 k m (by simp [hn.2])

omit [Perm] in
theorem walk_done (p : List Nat) : ∀ z : List Byte, z.foldl ballStep (256, p) = (256, p)
  | [] => rfl
  | _ :: z => by rw [List.foldl_cons, ballStep, ite_eq_right (by simp), walk_done p z]

/-- The body of the loop of Algorithm 29. -/
def ballBody (x : Xof) (h : List Nat) (τ : Nat) (s : Poly × Nat) (i : Nat) : Option (Poly × Nat) := do
  let pos ← nextAtMost x i s.2
  pure ((s.1.put i (s.1.at (x.nat pos))).put (x.nat pos) ((-1) ^ h.getD (i + τ - 256) 0), pos + 1)

theorem sampleInBall_body (P : Params) (ρ : List Byte) : sampleInBall P ρ =
    ((List.range' (256 - P.τ) P.τ).foldlM (ballBody (.H ρ) (bytesToBits (take (Xof.H ρ).byte 8)) P.τ) (0, 8)).map (·.1) := by
  unfold sampleInBall
  rw [Option.map_eq_bind]; rfl

omit [Perm] in
theorem ball_loop (x : Xof) (h : List Nat) (τ : Nat) : ∀ (n pos k i : Nat) (c : Poly) (p : List Nat), i + k = 256 →
    p.length + 256 = i + τ → Terms (fun n => (-1) ^ h.getD n 0) c i p →
    ((bytesAt x.byte pos n).foldl ballStep (i, p)).1 = 256 →
    ∃ r, (List.range' i k).foldlM (ballBody x h τ) (c, pos) = some r ∧
      Terms (fun n => (-1) ^ h.getD n 0) r.1 256 ((bytesAt x.byte pos n).foldl ballStep (i, p)).2 ∧
      ((bytesAt x.byte pos n).foldl ballStep (i, p)).2.length = τ := by
  intro n
  induction n with
  | zero =>
    intro pos k i c p hk hp t e
    cases (show i = 256 from e)
    cases (show k = 0 by omega)
    exact ⟨_, rfl, t, by change p.length = τ; omega⟩
  | succ n ih =>
    intro pos k i c p hk hp t e
    cases k with
    | zero =>
      cases (show i = 256 from hk)
      rw [walk_done]; exact ⟨_, rfl, t, by change p.length = τ; omega⟩
    | succ k =>
      have cons : bytesAt x.byte pos (n + 1) = x.byte pos :: bytesAt x.byte (pos + 1) n := rfl
      rw [cons, List.foldl_cons, ballStep] at e ⊢
      by_cases hb : (x.byte pos).toNat ≤ i
      · rw [ite_eq_left ⟨by omega, hb⟩] at e ⊢
        have nx : nextAtMost x i pos = some pos := by rw [nextAtMost, ite_eq_right (by simp [Xof.nat]; omega)]
        rw [List.range'_succ, List.foldlM_cons, ballBody, nx, show i + τ - 256 = p.length by omega]
        exact ih (pos + 1) k (i + 1) _ _ (by omega) (by simp; omega) (t.step (by omega) hb) e
      · rw [ite_eq_right (fun c => hb c.2)] at e ⊢
        have nx : nextAtMost x i pos = nextAtMost x i (pos + 1) := by
          rw [nextAtMost, ite_eq_left (by simp [Xof.nat]; omega)]
        have := ih (pos + 1) (k + 1) i c p hk hp t e
        rw [List.range'_succ, List.foldlM_cons, ballBody] at this ⊢
        rw [nx]; exact this

omit [Perm] in
theorem sum_terms (s : Nat → Nat) (hs : ∀ n, s n < 2) {j : Nat} (hj : j < 256) : ∀ (p : List Nat) (k : Nat), p.Nodup → (∀ t ∈ p, t < 256) →
    let v := (((p.zipIdx k).map fun e => 256 + 256 * s e.2 - e.1).map (termAt · j)).sum
    (j ∉ p → v = 0) ∧ ∀ n, p[n]? = some j → v = (-1) ^ s (k + n)
  | [], _, _, _ => ⟨fun _ => rfl, fun _ h => nomatch h⟩
  | t :: p, k, nd, lt => by
    have ih := sum_terms s hs hj p (k + 1) (List.nodup_cons.1 nd).2 fun u hu => lt u (List.mem_cons_of_mem _ hu)
    have ht := lt t (List.mem_cons_self ..)
    have h2 := hs k
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons] at ih ⊢
    have off (ne : t ≠ j) : termAt (256 + 256 * s k - t) j = 0 := by
      rw [termAt, ite_eq_right (by omega), ite_eq_right (by omega)]
    refine ⟨fun h => ?_, fun n e => ?_⟩
    · rw [List.mem_cons, not_or] at h
      rw [ih.1 h.2, off (Ne.symm h.1)]; rfl
    · cases n with
      | zero =>
        cases e
        rw [ih.1 (List.nodup_cons.1 nd).1, termAt, Nat.add_zero]
        rcases (show s k = 0 ∨ s k = 1 by omega) with e | e <;> rw [e]
        · rw [ite_eq_left (by omega)]; rfl
        · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
      | succ n =>
        have e : p[n]? = some j := e
        have : t ≠ j := fun q => (List.nodup_cons.1 nd).1 (q ▸ List.mem_of_getElem? e)
        rw [ih.2 n e, off this, Int.zero_add, Nat.add_assoc, Nat.add_comm 1]

/-- Algorithm 29, from any prefix of the stream that suffices: τ offsets between 1 and 512 at distinct positions. -/
theorem sampleInBall_eq {P : Params} (hτ : P.τ ≤ 256) {ρ : List Byte} {n : Nat} {os : List Nat} (hn : 8 ≤ n)
    (h : challenge P.τ (take (shake256 ρ) n) = some os) :
    sampleInBall P ρ = some (ofOffsets os) ∧ os.length = P.τ ∧ (∀ o ∈ os, 1 ≤ o ∧ o ≤ 512) ∧
      (os.map fun o => (512 - o) % 256).Nodup := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have l8 : (bytesAt (shake256 ρ) 0 8).length = 8 := by simp [bytesAt]
  simp only [challenge, ballWalk, ← bytesAt_zero, bytesAt_add, List.drop_left' l8, List.take_left' l8, Nat.zero_add,
    Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨r, e, t, len⟩ := ball_loop (.H ρ) (bytesToBits (take (Xof.H ρ).byte 8)) P.τ m 8 P.τ (256 - P.τ) 0 [] (by omega)
    (by simp; omega) ⟨.nil, nofun, nofun, fun j _ _ => at_zero j⟩ h.1
  have hs (k : Nat) : little (bytesAt (shake256 ρ) 0 8) / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
  obtain ⟨-, rfl⟩ := h
  change Terms _ _ _ (List.foldl ballStep _ (bytesAt (shake256 ρ) 8 m)).2 at t
  change (List.foldl ballStep _ (bytesAt (shake256 ρ) 8 m)).2.length = _ at len
  generalize (List.foldl ballStep (256 - P.τ, []) (bytesAt (shake256 ρ) 8 m)).2 = p at *
  refine ⟨?_, by simpa using len, fun o ho => ?_, ?_⟩
  · have : sampleInBall P ρ = some r.1 := by
      rw [sampleInBall_body, e]; rfl
    refine this.trans (congrArg some (poly_ext fun j hj => ?_))
    have s := sum_terms _ hs hj p 0 t.nodup t.below
    rw [ofOffsets, at_poly _ hj]
    by_cases m : j ∈ p
    · obtain ⟨k, hk⟩ := List.getElem?_of_mem m
      rw [s.2 k hk, t.sign k j hk, bytesToBits_getD, Nat.zero_add, bytesAt_zero]; rfl
    · rw [s.1 m, t.zero j hj m]
  · obtain ⟨⟨u, k⟩, hu, rfl⟩ := List.mem_map.1 ho
    have := t.below u (List.fst_mem_of_mem_zipIdx hu)
    have := hs k
    simp only; omega
  · rw [List.map_map]
    have : p.zipIdx.map ((fun o => (512 - o) % 256) ∘ fun e => 256 + 256 * (little (bytesAt (shake256 ρ) 0 8) / 2 ^ e.2 % 2) - e.1) =
        p.zipIdx.map Prod.fst := List.map_congr_left fun ⟨u, k⟩ hu => by
      have := t.below u (List.fst_mem_of_mem_zipIdx hu)
      have := hs k
      simp only [Function.comp]; omega
    rw [this, List.zipIdx_map_fst]; exact t.nodup

/-- The premise is satisfiable. -/
example : challenge 2 [2, 0, 0, 0, 0, 0, 0, 0, 255, 7, 7] = some [1, 505] := by decide

end PQ.Math.Dsa
