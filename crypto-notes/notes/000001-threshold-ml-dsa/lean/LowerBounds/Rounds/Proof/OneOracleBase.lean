import LowerBounds.Rounds.Statement.OneOracle
import LowerBounds.Rounds.Proof.FreshRows
import Fips204.Proof.Forms
/-! The one oracle of SHAKE256, split into the hash values at points and all else; the digest input of a message; and a
table with the digests of drawn messages planted, which leaves a uniform table uniform where the set-up does not read
them. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204

variable {ℓ nb : ℕ} {L A : Type}

/-! ## Points -/

theorem asPoint_some {x : Input ℓ} {p : Str 64 × W1} (h : asPoint x = some p) : x.1 = p.1.1 ++ p.2.1 := by
  unfold asPoint at h
  split_ifs at h with hl
  obtain rfl := Option.some.inj h
  simp

theorem asPoint_pt (μ : Str 64) (w : W1) (h : (μ.1 ++ w.1).length ≤ ℓ) :
    asPoint (⟨μ.1 ++ w.1, h⟩ : Input ℓ) = some (μ, w) := by
  have hl : (μ.1 ++ w.1).length = 64 + w1Len ml65 := by simp [μ.2, w.2]
  unfold asPoint
  rw [dif_pos hl]
  congr 2
  · exact Subtype.ext (by simp [μ.2])
  · exact Subtype.ext (by simp [μ.2])

theorem asPoint_none {x : Input ℓ} (h : x.1.length ≠ 64 + w1Len ml65) : asPoint x = none := by
  unfold asPoint; rw [dif_neg h]

theorem w1Len65 : w1Len ml65 = 768 := by decide

/-! ## Answers -/

theorem first_splice {k : ℕ} (a : Answer nb) (y : Str k) (hk : k ≤ nb) : (a.splice y).first k = y := by
  refine List.Vector.ext fun i => ?_
  have h1 : i.1 < nb := by omega
  simp only [Answer.first, List.Vector.get_ofFn, stream, Answer.splice, dif_pos h1, dif_pos i.2]

theorem splice_first {k : ℕ} (a : Answer nb) : a.splice (a.first k) = a := by
  funext i
  simp only [Answer.splice, Answer.first]
  split_ifs with h
  · simp [List.Vector.get_ofFn, stream, i.2]
  · rfl

theorem splice_splice {k : ℕ} (a : Answer nb) (y y' : Str k) : (a.splice y).splice y' = a.splice y' := by
  funext i
  simp only [Answer.splice]
  split_ifs <;> rfl

/-! ## Merge -/

/-- The table whose hash values at points come from `H`, and all else from `Bk`. -/
def merge (Bk : Input ℓ → Answer nb) (H : Str 64 → W1 → Str 48) : Input ℓ → Answer nb := fun x =>
  match asPoint x with
  | some p => (Bk x).splice (H p.1 p.2)
  | none => Bk x

theorem run_expose (Bk : Input ℓ → Answer nb) (H : Str 64 → W1 → Str 48) :
    ∀ P : Tree L (Input ℓ) (Answer nb) A, (expose Bk P).run (uncurry H) = P.run (merge Bk H)
  | .ret _ => rfl
  | .ask l x k => by
    cases hx : asPoint x with
    | some p =>
      rw [expose, hx]
      simp only [Tree.run]
      rw [run_expose]
      simp [merge, hx, uncurry]
    | none =>
      rw [expose, hx]
      simp only [Tree.run]
      rw [run_expose]
      simp [merge, hx]

theorem tr_expose (Bk : Input ℓ → Answer nb) (H : Str 64 → W1 → Str 48) :
    ∀ P : Tree L (Input ℓ) (Answer nb) A, (expose Bk P).tr (uncurry H) =
      (P.tr (merge Bk H)).filterMap fun e => (asPoint e.1).map fun p => (p, e.2)
  | .ret _ => rfl
  | .ask l x k => by
    cases hx : asPoint x with
    | some p =>
      rw [expose, hx]
      simp only [Tree.tr]
      rw [tr_expose]
      simp [merge, hx, uncurry]
    | none =>
      rw [expose, hx]
      simp only [Tree.tr]
      rw [tr_expose]
      simp [merge, hx]

theorem tr_expose_length (Bk : Input ℓ → Answer nb) (H : Str 64 → W1 → Str 48) (P : Tree L (Input ℓ) (Answer nb) A) :
    ((expose Bk P).tr (uncurry H)).length ≤ (P.tr (merge Bk H)).length := by
  rw [tr_expose]; exact List.length_filterMap_le _ _

theorem run_call (O : Input ℓ → Answer nb) (x : Bytes) (h : x.length ≤ ℓ) : (call x).run O = O ⟨x, h⟩ := by
  simp [call, h, Tree.run]

theorem tr_call_length (O : Input ℓ → Answer nb) (x : Bytes) : ((call x).tr O).length ≤ 1 := by
  unfold call; split_ifs <;> simp [Tree.tr]

theorem points_merge (h832 : 832 ≤ ℓ) (h48 : 48 ≤ nb) (Bk : Input ℓ → Answer nb) (H : Str 64 → W1 → Str 48) :
    points (merge Bk H) = H := by
  funext μ w
  have hl : (μ.1 ++ w.1).length ≤ ℓ := by simp [μ.2, w.2, w1Len65]; omega
  simp only [points, run_call _ _ hl, merge, asPoint_pt μ w hl]
  exact first_splice _ _ h48

theorem merge_points (O : Input ℓ → Answer nb) : merge O (points O) = O := by
  funext x
  cases hx : asPoint x with
  | none => simp [merge, hx]
  | some p =>
    have e := asPoint_some hx
    have hl : (p.1.1 ++ p.2.1).length ≤ ℓ := e ▸ x.2
    have hxe : x = ⟨p.1.1 ++ p.2.1, hl⟩ := Subtype.ext e
    simp only [merge, hx, points, run_call _ _ hl, ← hxe]
    exact splice_first _

/-- A uniform table is the merge of two uniform tables. -/
theorem avg_merge (h832 : 832 ≤ ℓ) (h48 : 48 ≤ nb) (f : (Input ℓ → Answer nb) → ℝ) :
    avg f = avg fun Bk => avg fun H : Str 64 → W1 → Str 48 => f (merge Bk H) := by
  let Ψ : (Input ℓ → Answer nb) × (Str 64 → W1 → Str 48) → (Input ℓ → Answer nb) × (Str 64 → W1 → Str 48) :=
    fun p => (merge p.1 p.2, points p.1)
  have hΨ : Involutive Ψ := by
    rintro ⟨Bk, H⟩
    refine Prod.ext (funext fun x => ?_) (points_merge h832 h48 Bk H)
    cases hx : asPoint x with
    | none => simp [Ψ, merge, hx]
    | some p =>
      have e := asPoint_some hx
      have hl : (p.1.1 ++ p.2.1).length ≤ ℓ := e ▸ x.2
      have hxe : x = ⟨p.1.1 ++ p.2.1, hl⟩ := Subtype.ext e
      simp only [Ψ, merge, hx, splice_splice, points, run_call _ _ hl, ← hxe]
      exact splice_first _
  rw [← avg_prod fun p : (Input ℓ → Answer nb) × (Str 64 → W1 → Str 48) => f (merge p.1 p.2),
    ← avg_fst (β := Str 64 → W1 → Str 48) f]
  exact (avg_bij hΨ.bijective fun p => f p.1).symm

/-! ## Digests -/

/-- The input of the digest of `M`, given the key's hash `tr`. -/
def dInB (tr M : Str 64) : Bytes := tr.1 ++ [0, 0] ++ M.1
theorem dInB_length (tr M : Str 64) : (dInB tr M).length = 130 := by simp [dInB, tr.2, M.2]
theorem dInB_inj (tr : Str 64) : Injective (dInB tr) := fun _ _ h =>
  Subtype.ext (List.append_cancel_left (as := tr.1 ++ [0, 0]) h)

/-- The key's hash, by one call. -/
def trOf (O : Input ℓ → Answer nb) (pk : Pk) : Str 64 := ((call pk.1).run O).first 64

theorem digest_shake (h1952 : 1952 ≤ ℓ) (X₀ : Xof) (O : Input ℓ → Answer nb) (pk : Pk) (M : Str 64) :
    digest (shake X₀ O) pk M = ((call (dInB (trOf O pk) M)).run O).first 64 := by
  have hpk : pk.1.length ≤ ℓ := by rw [pk.2]; exact h1952
  have hd : (dInB (trOf O pk) M).length ≤ ℓ := by rw [dInB_length]; omega
  apply Subtype.ext
  have e1 : (shake X₀ O).h pk.1 64 = (trOf O pk).1 := by
    simp only [Xof.h, shake, dif_pos hpk, trOf, run_call _ _ hpk, Answer.first]
    rfl
  have e2 : (shake X₀ O).h pk.1 64 ++ (integerToBytes 0 1 ++ integerToBytes ([] : Bytes).length 1 ++ [] ++ M.1) =
      dInB (trOf O pk) M := by rw [e1]; simp [dInB, integerToBytes]
  simp only [digest, digestOf, e2]
  simp only [Xof.h, shake, dif_pos hd, run_call _ _ hd, Answer.first]
  rfl

/-! ## Planted digests -/

/-- The table `O` with the digest of each message `Ms i` under the key `pk` set to `ν i`. -/
def plant {ι : Type} (O : Input ℓ → Answer nb) (pk : Pk) (Ms ν : ι → Str 64) : Input ℓ → Answer nb := fun x =>
  if h : ∃ i, dInB (trOf O pk) (Ms i) = x.1 then (O x).splice (ν h.choose) else O x

theorem plant_of_ne {ι : Type} (O : Input ℓ → Answer nb) (pk : Pk) (Ms ν : ι → Str 64) (x : Input ℓ)
    (h : x.1.length ≠ 130) : plant O pk Ms ν x = O x := by
  unfold plant
  rw [dif_neg]
  rintro ⟨i, hi⟩
  exact h (hi ▸ dInB_length _ _)

theorem trOf_plant {ι : Type} (O : Input ℓ → Answer nb) (pk pk' : Pk) (Ms ν : ι → Str 64) :
    trOf (plant O pk Ms ν) pk' = trOf O pk' := by
  unfold trOf call
  split_ifs with h
  · simp only [Tree.run]
    rw [plant_of_ne _ _ _ _ _ (by simp [pk'.2])]
  · rfl

theorem plant_at {ι : Type} (O : Input ℓ → Answer nb) (pk : Pk) (Ms ν : ι → Str 64) (hM : Injective Ms) (i : ι)
    (x : Input ℓ) (hx : x.1 = dInB (trOf O pk) (Ms i)) : plant O pk Ms ν x = (O x).splice (ν i) := by
  unfold plant
  have h : ∃ j, dInB (trOf O pk) (Ms j) = x.1 := ⟨i, hx.symm⟩
  rw [dif_pos h]
  have : h.choose = i := hM (dInB_inj _ (h.choose_spec.trans hx))
  rw [this]

theorem digest_plant (h1952 : 1952 ≤ ℓ) (h64 : 64 ≤ nb) (X₀ : Xof) {ι : Type} (O : Input ℓ → Answer nb) (pk : Pk)
    (Ms ν : ι → Str 64) (hM : Injective Ms) (i : ι) : digest (shake X₀ (plant O pk Ms ν)) pk (Ms i) = ν i := by
  rw [digest_shake h1952, trOf_plant]
  have hd : (dInB (trOf O pk) (Ms i)).length ≤ ℓ := by rw [dInB_length]; omega
  rw [run_call _ _ hd, plant_at O pk Ms ν hM i _ rfl]
  exact first_splice _ _ h64

theorem plant_merge {ι : Type} (Bk : Input ℓ → Answer nb) (H : Str 64 → W1 → Str 48) (pk : Pk) (Ms ν : ι → Str 64) :
    plant (merge Bk H) pk Ms ν = merge (plant Bk pk Ms ν) H := by
  have htr : trOf (merge Bk H) pk = trOf Bk pk := by
    unfold trOf call
    split_ifs with h
    · simp only [Tree.run, merge]
      rw [asPoint_none (by simp [pk.2, w1Len65])]
    · rfl
  funext x
  by_cases hl : x.1.length = 130
  · have hp : asPoint x = none := asPoint_none (by rw [hl, w1Len65]; decide)
    simp only [plant, htr, merge, hp]
  · rw [plant_of_ne _ _ _ _ _ hl]
    cases hx : asPoint x with
    | none => simp [merge, hx, plant_of_ne _ _ _ _ _ hl]
    | some p => simp [merge, hx, plant_of_ne _ _ _ _ _ hl]

/-- **Planting digests keeps a uniform table uniform.** Let a run read the points `reads O` of the table and give the key
`pkOf O`, both fixed by the values at those points. Where the run reads no digest input of a drawn message, the table
with the digests planted from uniform values is as likely as the table itself. -/
theorem avg_plant {ι : Type} [Fintype ι] (h1952 : 1952 ≤ ℓ) (h64 : 64 ≤ nb) (pkOf : (Input ℓ → Answer nb) → Pk)
    (reads : (Input ℓ → Answer nb) → List (Input ℓ))
    (hread : ∀ O O', (∀ x ∈ reads O, O x = O' x) → pkOf O = pkOf O' ∧ reads O = reads O')
    (Ms : ι → Str 64) (hM : Injective Ms) (E : (Input ℓ → Answer nb) → Prop) :
    let good : (Input ℓ → Answer nb) → Prop := fun O => ∀ x ∈ reads O, ∀ i, x.1 ≠ dInB (trOf O (pkOf O)) (Ms i)
    avg (fun O => ind (good O ∧ E O)) =
      avg fun O => avg fun ν : ι → Str 64 => ind (good O ∧ E (plant O (pkOf O) Ms ν)) := by
  intro good
  have h130 : 130 ≤ ℓ := by omega
  let val : (Input ℓ → Answer nb) → Pk → ι → Str 64 := fun O pk i =>
    (O ⟨dInB (trOf O pk) (Ms i), by rw [dInB_length]; exact h130⟩).first 64
  -- On a good table the planted table is good, with the same key and the same reads.
  have keep : ∀ O ν, good O → pkOf (plant O (pkOf O) Ms ν) = pkOf O ∧ reads (plant O (pkOf O) Ms ν) = reads O := by
    intro O ν hg
    have := hread O (plant O (pkOf O) Ms ν) fun x hx => by
      unfold plant
      rw [dif_neg]
      rintro ⟨i, hi⟩
      exact hg x hx i hi.symm
    exact ⟨this.1.symm, this.2.symm⟩
  have good_plant : ∀ O ν, good O → good (plant O (pkOf O) Ms ν) := by
    intro O ν hg x hx i
    obtain ⟨k1, k2⟩ := keep O ν hg
    rw [k1, trOf_plant]
    rw [k2] at hx
    exact hg x hx i
  let Ψ : (Input ℓ → Answer nb) × (ι → Str 64) → (Input ℓ → Answer nb) × (ι → Str 64) := fun p =>
    if good p.1 then (plant p.1 (pkOf p.1) Ms p.2, val p.1 (pkOf p.1)) else p
  have hΨ : Involutive Ψ := by
    rintro ⟨O, ν⟩
    by_cases hg : good O
    · have hg' := good_plant O ν hg
      obtain ⟨k1, -⟩ := keep O ν hg
      simp only [Ψ, if_pos hg, if_pos hg', k1]
      refine Prod.ext (funext fun x => ?_) (funext fun i => ?_)
      · simp only [plant, trOf_plant]
        split_ifs with h1
        · rw [splice_splice]
          have e := h1.choose_spec
          have hx : x = ⟨dInB (trOf O (pkOf O)) (Ms h1.choose), by rw [dInB_length]; exact h130⟩ :=
            Subtype.ext e.symm
          simp only [val]
          rw [← hx]
          exact splice_first _
        · rfl
      · simp only [val, trOf_plant]
        rw [plant_at O (pkOf O) Ms ν hM i _ rfl]
        exact first_splice _ _ h64
    · simp [Ψ, hg]
  have step : avg (fun p : (Input ℓ → Answer nb) × (ι → Str 64) => ind (good p.1 ∧ E p.1)) =
      avg (fun p : (Input ℓ → Answer nb) × (ι → Str 64) => ind (good (Ψ p).1 ∧ E (Ψ p).1)) :=
    (avg_bij hΨ.bijective fun p => ind (good p.1 ∧ E p.1)).symm
  rw [← avg_fst (β := ι → Str 64) fun O => ind (good O ∧ E O), step, avg_prod]
  refine congrArg avg (funext fun O => congrArg avg (funext fun ν => ?_))
  by_cases hg : good O
  · simp only [Ψ, if_pos hg]
    exact ind_congr ⟨fun h => ⟨hg, h.2⟩, fun h => ⟨good_plant O ν hg, h.2⟩⟩
  · simp only [Ψ, if_neg hg]
    rw [ind_neg (fun h => hg h.1), ind_neg (fun h => hg h.1)]

/-- Messages named by a uniform function at distinct digests are uniform. -/
theorem avg_named {ι : Type} [Fintype ι] [DecidableEq ι] (ν : ι → Str 64) (hν : Injective ν)
    (f : (ι → Str 64) → ℝ) : avg (fun Fm : Str 64 → Str 64 => f (Fm ∘ ν)) = avg f := by
  rw [avg_extend hν]
  have e : ∀ (Fm : Str 64 → Str 64) (T : ι → Str 64), extend ν T Fm ∘ ν = T :=
    fun Fm T => funext fun i => hν.extend_apply T Fm i
  simp only [e]
  exact avg_const _

end LowerBounds.Rounds
