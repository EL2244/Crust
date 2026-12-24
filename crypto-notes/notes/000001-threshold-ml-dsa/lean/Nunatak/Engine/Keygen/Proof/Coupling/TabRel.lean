import Nunatak.Engine.Keygen.Proof.Coupling.Reads
/-! # The relation between the tables of the two games

The tables agree on the oracles' points, the pair keys and the keyed hashes. At each name of a run the honest pair's
records are both missing, or both drawn and matched, and then the digests under the honest pair's keys agree at the inputs
that the honest parties give them in each game. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type}
variable (F : Str32 → Name → Yb × KRec G) (c : Party)

/-- The digests that the honest parties make under a key of the honest pair. -/
inductive Idx
  | stmt (q : Fin 3) | level (q : Fin 3) (i : Fin 5) | held | hash | echo (i : Party) (s : Str64) (ρ : Rho) (t : Vec 6 Fq)
/-- The name of the key of such a digest. -/
def Ctx.name (x : Ctx G) : Idx → KName
  | .stmt q => saltName q (x.delta q) | .level q _ => saltName q (x.delta q) | .held => .lab .held
  | .hash => .lab .hashSalt | .echo i .. => .lab (.echo i)
/-- The proof of the signer whose digest of the dealing is under a key of the honest pair. -/
def Ctx.heldProof (x : Ctx G) : Fin 3 := if c = x.roles 2 then 1 else 2
theorem Ctx.heldProof_eq (x : Ctx G) {q : Fin 3} (h0 : q ≠ 0) (h : x.lacker (PState.firstPair q) = c) :
    x.heldProof c = q := by
  subst h
  rcases role_cases q with rfl | rfl | rfl
  · exact absurd rfl h0
  · exact if_pos rfl
  · exact if_neg fun e => absurd (x.roles.injective e) (by decide)
/-- Its input, at the record `v`. -/
def Ctx.input (x : Ctx G) (s : Str64) (v : Plain G) : Idx → HashIn G
  | .stmt q => .statement s q (x.stmt F c v q) | .level q i => .level s q i.succ (x.levels F c v q i)
  | .held => .held (x.dealtOf F c v (x.heldProof c)) | .hash => .pieceHash (x.hidden F c v)
  | .echo _ s' ρ t => .echo s' ρ t (x.hidden F c v)
theorem idx_inj (x : Ctx G) (s : Str64) (v : Plain G) {i j : Idx} (h1 : x.name i = x.name j)
    (h2 : x.input F c s v i = x.input F c s v j) : i = j := by
  cases i <;> cases j <;> simp_all [Ctx.name, Ctx.input]

/-- The points on which both tables agree. -/
def Pt.Shared : Pt G κ → Prop
  | .pub _ => True | .pair .. => True | .macRho .. => True | .macT .. => True | _ => False
/-- The marks, which the relation does not read. -/
def Pt.Mark : Pt G κ → Prop
  | .keys .. => True | .salt .. => True | _ => False

variable (x : ℕ → Ctx G) (T T' : Table G κ Yb)
/-- No record is drawn at the name `s` of run `k`. -/
structure Fresh (k : ℕ) (s : Str64) : Prop where
  left : T (.vals k s) = none
  right : T' (.vals k s) = none
  key : T' (.key k s) = none
  dig : ∀ n h, T (.dig k s n h) = none ∧ T' (.dig k s n h) = none
/-- The records `v` and `v'` and the key `a` are drawn at the name `s` of run `k`. -/
structure Drawn (k : ℕ) (s : Str64) (v v' : Plain G) (a : Rho × Pair) : Prop where
  left : T (.vals k s) = some v
  right : T' (.vals k s) = some v'
  key : T' (.key k s) = some a
/-- The relation between the tables. -/
structure TabRel : Prop where
  same : ∀ z : Pt G κ, z.Shared → T z = T' z
  batch : ∀ k y, T (.batch k ((x k).sid (c + 1)) y) = T' (.idealBatch k y)
  node : ∀ s h a, T (.pub (.chain s h)) = some a → ¬ Check.IsNode G.nodes a.2.2
  recs : ∀ k s, Fresh T T' k s ∨ ∃ v v' a, Drawn T T' k s v v' a ∧ (x k).Match F c v v' a ∧
    ∀ i, T (.dig k s ((x k).name i) ((x k).input F c s v i)) = T' (.dig k s ((x k).name i) ((x k).input F c s v' i))

variable {F c x T T'}
theorem TabRel.pub (R : TabRel F c x T T') (y : Call G κ) : T (.pub y) = T' (.pub y) := R.same _ trivial
theorem Drawn.mono {k s v v' a} {U U' : Table G κ Yb} (d : Drawn T T' k s v v' a) (e : Extends T U) (e' : Extends T' U') :
    Drawn U U' k s v v' a := ⟨e _ _ d.left, e' _ _ d.right, e' _ _ d.key⟩
theorem TabRel.at (R : TabRel F c x T T') {k s v v' a} (d : Drawn T T' k s v v' a) : (x k).Match F c v v' a ∧
    ∀ i, T (.dig k s ((x k).name i) ((x k).input F c s v i)) = T' (.dig k s ((x k).name i) ((x k).input F c s v' i)) := by
  rcases R.recs k s with f | ⟨w, w', b, d', h⟩
  · have := f.left; rw [d.left] at this; cases this
  · obtain rfl : w = v := Option.some.inj (d'.left.symm.trans d.left)
    obtain rfl : w' = v' := Option.some.inj (d'.right.symm.trans d.right)
    obtain rfl : b = a := Option.some.inj (d'.key.symm.trans d.key)
    exact h
theorem TabRel.drawn (R : TabRel F c x T T') {k s} (h : T (.vals k s) ≠ none) : ∃ v v' a, Drawn T T' k s v v' a := by
  rcases R.recs k s with f | ⟨w, w', b, d', -⟩
  · exact absurd f.left h
  · exact ⟨w, w', b, d'⟩

/-- The relation reads the tables at these points alone. -/
theorem TabRel.congr (R : TabRel F c x T T') {U U' : Table G κ Yb} (same : ∀ z : Pt G κ, z.Shared → U z = U' z)
    (node : ∀ s h a, U (.pub (.chain s h)) = some a → ¬ Check.IsNode G.nodes a.2.2)
    (h : ∀ z : Pt G κ, ¬ z.Shared → ¬ z.Mark → U z = T z ∧ U' z = T' z) : TabRel F c x U U' := by
  refine ⟨same, fun k y => by rw [(h _ id id).1, (h _ id id).2, R.batch], node, fun k s => ?_⟩
  rcases R.recs k s with f | ⟨v, v', a, d, m, e⟩
  · exact Or.inl ⟨(h _ id id).1.trans f.left, (h _ id id).2.trans f.right, (h _ id id).2.trans f.key,
      fun n y => ⟨(h _ id id).1.trans (f.dig n y).1, (h _ id id).2.trans (f.dig n y).2⟩⟩
  · exact Or.inr ⟨v, v', a, ⟨(h _ id id).1.trans d.left, (h _ id id).2.trans d.right, (h _ id id).2.trans d.key⟩, m,
      fun i => by rw [(h _ id id).1, (h _ id id).2, e]⟩

theorem TabRel.shared (R : TabRel F c x T T') {z : Pt G κ} (hz : z.Shared) (w : z.Val Yb)
    (hw : ∀ s h a, update T z (some w) (.pub (.chain s h)) = some a → ¬ Check.IsNode G.nodes a.2.2) :
    TabRel F c x (update T z (some w)) (update T' z (some w)) :=
  R.congr (fun y hy => by by_cases e : y = z; exacts [by subst e; simp, by simp [update_of_ne e, R.same y hy]]) hw
    fun y h _ => by have : y ≠ z := fun e => h (e ▸ hz); simp [update_of_ne this]
theorem TabRel.mark_left (R : TabRel F c x T T') {z : Pt G κ} (hz : z.Mark) (w : z.Val Yb) :
    TabRel F c x (update T z (some w)) T' := by
  have : ∀ y : Pt G κ, ¬ y.Mark → update T z (some w) y = T y := fun y h => update_of_ne (by rintro rfl; exact h hz) _ _
  exact R.congr (fun y hy => by rw [this y (by cases y <;> simp_all [Pt.Shared, Pt.Mark]), R.same y hy])
    (fun s h a => by rw [this _ id]; exact R.node s h a) fun y _ h => ⟨this y h, rfl⟩
theorem TabRel.mark_right (R : TabRel F c x T T') {z : Pt G κ} (hz : z.Mark) (w : z.Val Yb) :
    TabRel F c x T (update T' z (some w)) := by
  have : ∀ y : Pt G κ, ¬ y.Mark → update T' z (some w) y = T' y := fun y h => update_of_ne (by rintro rfl; exact h hz) _ _
  exact R.congr (fun y hy => by rw [this y (by cases y <;> simp_all [Pt.Shared, Pt.Mark]), R.same y hy]) R.node
    fun y _ h => ⟨rfl, this y h⟩

theorem TabRel.dig (R : TabRel F c x T T') {k s v v' a} (d : Drawn T T' k s v v' a) (i : Idx) (g : Str64) :
    TabRel F c x (update T (.dig k s ((x k).name i) ((x k).input F c s v i)) (some g))
      (update T' (.dig k s ((x k).name i) ((x k).input F c s v' i)) (some g)) := by
  refine ⟨fun z hz => ?_, fun k y => by simpa using R.batch k y, fun s h a => by simpa using R.node s h a, fun k' s' => ?_⟩
  · cases z <;> first | exact hz.elim | simpa using R.same _ hz
  by_cases e : k' = k ∧ s' = s
  · obtain ⟨rfl, rfl⟩ := e
    refine Or.inr ⟨v, v', a, ⟨by simpa using d.left, by simpa using d.right, by simpa using d.key⟩, (R.at d).1, fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; simp
    · rw [update_of_ne (fun e => hj (idx_inj F c _ _ v (Pt.dig.inj e).2.2.1 (Pt.dig.inj e).2.2.2)),
        update_of_ne (fun e => hj (idx_inj F c _ _ v' (Pt.dig.inj e).2.2.1 (Pt.dig.inj e).2.2.2)), (R.at d).2]
  · have ne : ∀ n h n' h', (Pt.dig k' s' n h : Pt G κ) ≠ .dig k s n' h' := fun _ _ _ _ e' => e ⟨(Pt.dig.inj e').1, (Pt.dig.inj e').2.1⟩
    rcases R.recs k' s' with f | ⟨w, w', b, d', m, e'⟩
    · exact Or.inl ⟨by simpa using f.left, by simpa using f.right, by simpa using f.key,
        fun n h => by rw [update_of_ne (ne _ _ _ _), update_of_ne (ne _ _ _ _)]; exact f.dig n h⟩
    · exact Or.inr ⟨w, w', b, ⟨by simpa using d'.left, by simpa using d'.right, by simpa using d'.key⟩, m,
        fun j => by rw [update_of_ne (ne _ _ _ _), update_of_ne (ne _ _ _ _), e']⟩

theorem TabRel.batch_update (R : TabRel F c x T T') (k : ℕ) (y : Str64) (w : Yb) :
    TabRel F c x (update T (.batch k ((x k).sid (c + 1)) y) (some w)) (update T' (.idealBatch k y) (some w)) := by
  refine ⟨fun z hz => ?_, fun k' y' => ?_, fun s h a => by simpa using R.node s h a, fun k' s' => ?_⟩
  · cases z <;> first | exact hz.elim | simpa using R.same _ hz
  · by_cases e : k' = k ∧ y' = y
    · obtain ⟨rfl, rfl⟩ := e; simp
    · rw [update_of_ne (fun e' => e ⟨(Pt.batch.inj e').1, (Pt.batch.inj e').2.2⟩),
        update_of_ne (fun e' => e (Pt.idealBatch.inj e')), R.batch]
  · rcases R.recs k' s' with f | ⟨w, w', b, d', m, e'⟩
    · exact Or.inl ⟨by simpa using f.left, by simpa using f.right, by simpa using f.key, by simpa using f.dig⟩
    · exact Or.inr ⟨w, w', b, ⟨by simpa using d'.left, by simpa using d'.right, by simpa using d'.key⟩, m, by simpa using e'⟩

theorem TabRel.draw (R : TabRel F c x T T') {k s} (f : Fresh T T' k s) {v v' a} (m : (x k).Match F c v v' a) :
    TabRel F c x (update T (.vals k s) (some v)) (update (update T' (.vals k s) (some v')) (.key k s) (some a)) := by
  refine ⟨fun z hz => ?_, fun k y => by simpa using R.batch k y, fun s h a => by simpa using R.node s h a, fun k' s' => ?_⟩
  · cases z <;> first | exact hz.elim | simpa using R.same _ hz
  by_cases e : k' = k ∧ s' = s
  · obtain ⟨rfl, rfl⟩ := e
    exact Or.inr ⟨v, v', a, ⟨by simp, by simp, by simp⟩, m, fun i => by simp [f.dig]⟩
  · have n1 : (Pt.vals k' s' : Pt G κ) ≠ .vals k s := fun e' => e (Pt.vals.inj e')
    have n2 : (Pt.key k' s' : Pt G κ) ≠ .key k s := fun e' => e (Pt.key.inj e')
    rcases R.recs k' s' with f | ⟨w, w', b, d', m, e'⟩
    · exact Or.inl ⟨by simpa [n1] using f.left, by simpa [n1] using f.right, by simpa [n2] using f.key, by simpa using f.dig⟩
    · exact Or.inr ⟨w, w', b, ⟨by simpa [n1] using d'.left, by simpa [n1] using d'.right, by simpa [n2] using d'.key⟩, m,
        by simpa using e'⟩

/-- The digests and coins that the left table fixes are those that the right one fixes. -/
theorem TabRel.reads (R : TabRel F c x T T') (k : ℕ) (h : (x k).Reads F c T k) : (x k).Reads F c T' k := by
  intro q
  refine ⟨fun hq v' hv' => ?_, fun h0 => (h q).2 (h0.imp id fun h0 => ?_)⟩
  · rcases R.recs k ((x k).sid ((x k).roles q)) with f | ⟨v, w, a, d, m, e⟩
    · rw [f.right] at hv'; cases hv'
    obtain rfl : w = v' := Option.some.inj (d.right.symm.trans hv')
    have r := (h q).1 hq v d.left
    have hc : ∀ s y, lookChain T' s y = lookChain T s y := fun s y => by rw [lookChain, lookChain, R.pub]
    have hl : ∀ K, (x k).lacker K ≠ c → (x k).rcd F c v K = (x k).rcd F c w K := fun K hK => by
      simp [Ctx.rcd, Ctx.val, hK]
    have hcase : (x k).lacker (PState.secondPair q) ≠ c → (x k).lacker (PState.firstPair q) = c := fun h2 => by
      have : ∀ (r : Roles) (q : Fin 3) (c : Party), r q ≠ c → r (lacking (PState.secondPair q)) ≠ c →
          r (lacking (PState.firstPair q)) = c := fun r q c => by
        obtain ⟨a, rfl⟩ := r.surjective c
        simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]; revert q a; decide
      exact this _ _ _ hq h2
    have hd : ∀ i, (i = .stmt q ∨ ∃ j, i = .level q j) → (x k).lookDig c T' k ((x k).sid ((x k).roles q)) q
        ((x k).input F c ((x k).sid ((x k).roles q)) w i) =
        (x k).lookDig c T k ((x k).sid ((x k).roles q)) q ((x k).input F c ((x k).sid ((x k).roles q)) v i) := fun i hi => by
      unfold Ctx.lookDig look
      split_ifs with h2
      · have := (e i).symm; rcases hi with rfl | ⟨j, rfl⟩ <;> exact this
      · obtain ⟨m1, m2, -⟩ := m.second q hq (hcase h2)
        rw [← R.pub]; rcases hi with rfl | ⟨j, rfl⟩
        · rw [Ctx.input, Ctx.input, m1]
        · rw [Ctx.input, Ctx.input, m2]
    refine ⟨?_, by rw [r.salt, Ctx.lookSalt, Ctx.lookSalt, R.pub], r.g₀.trans (congrArg (·.getD 0) (hd (.stmt q) (Or.inl rfl)).symm),
      by rw [hc]; exact r.w, by rw [hc]; exact r.pre,
      fun i => (r.g i).trans (congrArg (·.getD 0) (hd (.level q i) (Or.inr ⟨i, rfl⟩)).symm), fun i => by rw [hc]; exact r.pts i⟩
    rw [r.delta]; split_ifs with h0
    · rfl
    congr 1
    unfold Ctx.lookHeld look
    split_ifs with h1
    · have := e .held
      have hq' := (x k).heldProof_eq c h0 h1
      rw [Ctx.name, Ctx.input, Ctx.input, hq'] at this; exact this
    · rw [R.pub]
      have hD : c = (x k).roles 0 := by
        have : ∀ (r : Roles) (q : Fin 3) (c : Party), q ≠ 0 → r q ≠ c → r (lacking (PState.firstPair q)) ≠ c → c = r 0 :=
          fun r q c => by
            obtain ⟨a, rfl⟩ := r.surjective c
            simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]; revert q a; decide
        exact this _ _ _ h0 hq h1
      have : (x k).dealtOf F c v q = (x k).dealtOf F c w q := by
        unfold Ctx.dealtOf Ctx.o₂
        rw [if_pos hD, if_pos hD, hl 0 (by rw [hD]; simp [Ctx.lacker])]
      rw [this]
  · rcases R.recs k ((x k).sid ((x k).roles q)) with f | ⟨v, w, a, d, -⟩
    · exact f.left
    · rw [d.right] at h0; cases h0

end Nunatak.Engine.Keygen.Couple
