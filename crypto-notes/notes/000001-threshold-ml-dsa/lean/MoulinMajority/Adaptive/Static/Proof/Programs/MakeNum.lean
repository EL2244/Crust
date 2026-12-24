-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.MakeNum`.
import MoulinMajority.Adaptive.Static.Proof.Programs.Rules
open Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {α β : Type}

theorem Program.Uses.map {p : Program Affine α} {f : α → β} {last : β → Prop} {s w cl pr : ℕ} {m : Bool → ℕ}
    (h : p.Uses (fun a => last (f a)) s w cl pr m) : (f <$> p).Uses last s w cl pr m := by
  rw [flights_map_eq]
  have := Uses.bind (f := fun a => done (f a)) (last := last) (s₂ := 0) (cl₂ := 0) (pr₂ := 0)
    (m₂ := 0) (h.mono le_rfl le_rfl le_rfl le_rfl (fun _ => le_rfl) fun a ha => ha)
  simpa using this
theorem uses_masked {kept : Bool} {n : ℕ} {p : Pairs Affine} {v : ℕ → Affine} {last : (ℕ → Affine) → Prop}
    (h : ∀ r : ℕ → Affine, last r) :
    (maskedOpen kept n p v).Uses last 1 n n (n * p.length) (fun b => if some kept = some b then n else 0) :=
  Program.Uses.map (uses_claims fun _ => h _)
theorem uses_tell {n : ℕ} {p : Pairs Affine} {v : ℕ → Affine} {last : (ℕ → Fp) → Prop} (h : ∀ r : ℕ → Fp, last r) :
    (reveal n p v).Uses last 1 n n (n * p.length) 0 := by
  have := Program.Uses.map (f := fun r i => (r i).1) (last := last) (uses_claims (mask := none) (n := n) (p := p) (v := v)
    fun _ => h _)
  exact this.mono le_rfl le_rfl le_rfl le_rfl (fun b => by simp) fun _ x => x
theorem uses_times {n : ℕ} {x y : ℕ → Affine} {last : (ℕ → Affine) → Prop} (h : ∀ r : ℕ → Affine, last r) :
    (mulShared n x y).Uses last 1 n n n (fun b => if b then 0 else n) :=
  (uses_masked (kept := false) (p := [(x, y)]) (v := 0) h).mono le_rfl le_rfl le_rfl (by simp) (fun b => by cases b <;> simp)
    fun _ x => x
def lenAfter : ℕ → ℕ → ℕ | 0, L => L | r + 1, L => lenAfter r ((L + 1) / 2)
def roundsCost : ℕ → ℕ → ℕ | 0, _ => 0 | r + 1, L => (L - 1) + roundsCost r ((L + 1) / 2)
theorem roundsCost_22 : roundsCost 5 22 = 39 ∧ roundsCost 4 22 = 38 ∧ roundsCost 5 23 = 41 := by decide
theorem uses_paired {g : ℕ} {b : ℕ → Affine} {last : (ℕ → Affine) → Prop} (h : ∀ r, last r) :
    (paired g b).Uses last 1 g g g (fun b => if b then 0 else g) := uses_times h
theorem uses_good {n : ℕ} {lt : ℕ → Affine} {last : (ℕ → Fp) → Prop} (h : ∀ y, last y) :
    (revealBits n lt).Uses last 1 n n 0 0 := by
  have key := Program.Uses.bind (s₂ := 0) (cl₂ := 0) (pr₂ := 0) (m₂ := 0)
    (f := fun y : ℕ → Fp => (need (∀ i < n, y i = 0 ∨ y i = 1) : Program Affine Unit).bind fun _ => pure y)
    (last := last) (uses_tell (n := n) (p := []) (v := lt) fun y => ?_)
  · simpa [revealBits, flights_bind_eq] using key
  · unfold need
    split_ifs
    · exact h y
    · exact trivial
theorem uses_round : ∀ l : List (Affine × Affine), (mergeRound l).Uses (fun l' => l'.length = (l.length + 1) / 2) 1 (l.length - 1)
    (l.length - 1) (l.length - 1) (fun b => if b then 0 else l.length - 1)
  | [] => by show ([] : List (Affine × Affine)).length = (([] : List (Affine × Affine)).length + 1) / 2; rfl
  | [x] => by show [x].length = ([x].length + 1) / 2; simp
  | x :: y :: l => by
    obtain ⟨c, hc, hcl⟩ : ∃ c, (if l = [] then 1 else 2) = c ∧ c + (l.length - 1) = l.length + 1 := by
      by_cases e : l = []
      · exact ⟨1, by simp [e], by simp [e]⟩
      · exact ⟨2, by simp [e], by have := List.length_pos_iff.2 e; omega⟩
    have ih := uses_round l
    have ht := uses_times (n := c) (x := fun _ => x.2) (y := fun i => if i = 0 then y.1 else y.2)
      (last := fun _ => True) fun _ => trivial
    have hp := Program.Uses.par ht ih
    rw [mergeRound, hc]
    apply Program.Uses.map
    refine hp.mono le_rfl ?_ ?_ ?_ ?_ ?_
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
    · intro b; cases b <;> simp only [Pi.add_apply, Bool.false_eq_true, if_false, if_true, List.length_cons] <;> omega
    · rintro z ⟨-, hz⟩
      simp only [List.length_cons, hz]
      omega
theorem uses_rounds : ∀ (r : ℕ) (l : List (Affine × Affine)), (mergeRounds r l).Uses (fun l' => l'.length = lenAfter r l.length) r
    (l.length - 1) (roundsCost r l.length) (roundsCost r l.length) (fun b => if b then 0 else roundsCost r l.length)
  | 0, l => by show l.length = lenAfter 0 l.length; rfl
  | r + 1, l => by
    have h1 := (uses_round l).mono (s' := 1) (w' := l.length - 1) le_rfl le_rfl le_rfl le_rfl (fun _ => le_rfl)
      (last' := fun l' => (mergeRounds r l').Uses (fun l'' => l''.length = lenAfter (r + 1) l.length) r (l.length - 1)
        (roundsCost r ((l.length + 1) / 2)) (roundsCost r ((l.length + 1) / 2))
        (fun b => if b then 0 else roundsCost r ((l.length + 1) / 2))) fun l' hl' => by
      have := uses_rounds r l'
      rw [hl'] at this
      exact this.mono le_rfl (by omega) le_rfl le_rfl (fun _ => le_rfl) fun _ h => h
    have h2 := Program.Uses.bind h1
    show ((mergeRound l).bind (mergeRounds r)).Uses _ _ _ _ _ _
    refine h2.mono (by omega) le_rfl le_rfl le_rfl ?_ fun _ h => h
    intro b; cases b <;> simp [roundsCost]
theorem uses_less (x : Num Affine) (k : ℕ) {last : Affine → Prop} (h : ∀ z, last z) : (x.less k).Uses last 5 (x.g - 1)
    (roundsCost 5 x.g) (roundsCost 5 x.g) (fun b => if b then 0 else roundsCost 5 x.g) := by
  have hl : (x.segments k).length = x.g := by simp [Num.segments]
  have := uses_rounds 5 (x.segments k)
  rw [hl] at this
  exact Program.Uses.map (this.mono le_rfl le_rfl le_rfl le_rfl (fun _ => le_rfl) fun _ _ => h _)

theorem Program.Reads.map {p : Program Affine α} {f : α → β} {last : Submodule Fp Affine → Submodule Fp Affine → β → Prop}
    {A B : Submodule Fp Affine} (h : p.Reads (fun C D a => last C D (f a)) A B) : (f <$> p).Reads last A B :=
  reads_map_iff.2 h
theorem reads_masked {kept : Bool} {n : ℕ} {p : Pairs Affine} {v : ℕ → Affine} {A B : Submodule Fp Affine}
    {last : Submodule Fp Affine → Submodule Fp Affine → (ℕ → Affine) → Prop} (hv : ∀ i < n, v i ∈ A ∧ ∀ x ∈ p, x.1 i ∈ A ∧ x.2 i ∈ A)
    (h : ∀ (C D : Submodule Fp Affine) (r : ℕ → Affine), A ≤ C → B ≤ D → (∀ i, r i ∈ C) → (kept → ∀ i, r i ∈ D) → last C D r) :
    (maskedOpen kept n p v).Reads last A B := by
  refine Program.Reads.map (reads_claims hv fun C D r hC hD h0 hr => h C D _ hC hD (fun i => ?_) fun hk i => ?_)
  · by_cases hi : i < n
    · exact (hr i hi).2.1 (by simp)
    · simp [h0 i (by omega)]
  · by_cases hi : i < n
    · exact (hr i hi).2.2 (by simp [hk])
    · simp [h0 i (by omega)]
theorem reads_tell {n : ℕ} {p : Pairs Affine} {v : ℕ → Affine} {A B : Submodule Fp Affine}
    {last : Submodule Fp Affine → Submodule Fp Affine → (ℕ → Fp) → Prop} (hv : ∀ i < n, v i ∈ A ∧ ∀ x ∈ p, x.1 i ∈ A ∧ x.2 i ∈ A)
    (h : ∀ (C D : Submodule Fp Affine) (y : ℕ → Fp), A ≤ C → B ≤ D → last C D y) : (reveal n p v).Reads last A B :=
  Program.Reads.map (reads_claims hv fun C D _ hC hD _ _ => h C D _ hC hD)
theorem reads_times {n : ℕ} {x y : ℕ → Affine} {A B : Submodule Fp Affine}
    {last : Submodule Fp Affine → Submodule Fp Affine → (ℕ → Affine) → Prop} (hv : ∀ i < n, x i ∈ A ∧ y i ∈ A)
    (h : ∀ (C D : Submodule Fp Affine) (r : ℕ → Affine), A ≤ C → B ≤ D → (∀ i, r i ∈ C) → last C D r) :
    (mulShared n x y).Reads last A B :=
  reads_masked (fun i hi => ⟨A.zero_mem, fun z hz => by simp at hz; subst hz; exact hv i hi⟩)
    fun C D r hC hD hr _ => h C D r hC hD hr
theorem reads_good {n : ℕ} {lt : ℕ → Affine} {A B : Submodule Fp Affine} {last : Submodule Fp Affine → Submodule Fp Affine → (ℕ → Fp) → Prop}
    (hv : ∀ i < n, lt i ∈ A) (h : ∀ (C D : Submodule Fp Affine) (y : ℕ → Fp), A ≤ C → B ≤ D → last C D y) :
    (revealBits n lt).Reads last A B := by
  show ((reveal n [] lt).bind fun y => (need (∀ i < n, y i = 0 ∨ y i = 1)).bind fun _ => pure y).Reads last A B
  refine Program.Reads.bind (reads_tell (fun i hi => ⟨hv i hi, by simp⟩) fun C D y hC hD => ?_)
  unfold need
  split
  · exact h C D y hC hD
  · trivial
theorem reads_round {A B : Submodule Fp Affine} : ∀ (l : List (Affine × Affine)), (∀ z ∈ l, z.1 ∈ A ∧ z.2 ∈ A) →
    (mergeRound l).Reads (fun C _ l' => ∀ z ∈ l', z.1 ∈ C ∧ z.2 ∈ C) A B
  | [], hl => by show ∀ z ∈ ([] : List (Affine × Affine)), z.1 ∈ A ∧ z.2 ∈ A; exact hl
  | [x], hl => by show ∀ z ∈ [x], z.1 ∈ A ∧ z.2 ∈ A; exact hl
  | x :: y :: l, hl => by
    have hx := hl x (by simp); have hy := hl y (by simp)
    have ht := reads_times (n := if l = [] then 1 else 2) (x := fun _ => x.2) (y := fun i => if i = 0 then y.1 else y.2)
      (A := A) (B := B) (last := fun C _ r => A ≤ C ∧ ∀ i, r i ∈ C) (fun i _ => ⟨hx.2, by split_ifs <;> simp [hy]⟩)
      fun C D r hC _ hr => ⟨hC, hr⟩
    have hr := reads_round (A := A) (B := B) l fun z hz => hl z (by simp [hz])
    have hp := Program.Reads.par ht hr (fun _ _ _ _ _ hC _ h => ⟨h.1.trans hC, fun i => hC (h.2 i)⟩)
      (fun _ _ _ _ _ hC _ h z hz => ⟨hC (h z hz).1, hC (h z hz).2⟩)
    rw [mergeRound]
    refine Program.Reads.map (hp.mono le_rfl le_rfl fun C D C' D' z hC _ hz => ?_)
    intro w hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ⟨C'.add_mem (hC (hz.1.1 hx.1)) (hC (hz.1.2 0)), hC (hz.1.2 1)⟩
    · exact ⟨hC (hz.2 w hw).1, hC (hz.2 w hw).2⟩
theorem reads_rounds {A B : Submodule Fp Affine} : ∀ (r : ℕ) {l : List (Affine × Affine)}, (∀ z ∈ l, z.1 ∈ A ∧ z.2 ∈ A) →
    (mergeRounds r l).Reads (fun C _ l' => ∀ z ∈ l', z.1 ∈ C ∧ z.2 ∈ C) A B
  | 0, l, hl => by show ∀ z ∈ l, z.1 ∈ A ∧ z.2 ∈ A; exact hl
  | r + 1, l, hl => by
    show ((mergeRound l).bind (mergeRounds r)).Reads _ A B
    exact Program.Reads.bind ((reads_round l hl).mono le_rfl le_rfl fun C D C' D' l' hC _ h =>
      reads_rounds r fun z hz => ⟨hC (h z hz).1, hC (h z hz).2⟩)
theorem reads_less (x : Num Affine) (k : ℕ) {A B : Submodule Fp Affine} (h1 : (1 : Affine) ∈ A) (hb : ∀ i < 2 * x.g, x.bits i ∈ A)
    (hp : ∀ i < x.g, x.pairs i ∈ A) : (x.less k).Reads (fun C _ z => z ∈ C) A B := by
  have hs : ∀ z ∈ x.segments k, z.1 ∈ A ∧ z.2 ∈ A := by
    intro z hz
    simp only [Num.segments, List.mem_map, List.mem_reverse, List.mem_range] at hz
    obtain ⟨i, hi, rfl⟩ := hz
    have b0 := hb (2 * i) (by omega); have b1 := hb (2 * i + 1) (by omega); have p0 := hp i hi
    constructor <;> simp only [onDigit] <;>
      exact A.add_mem (A.add_mem (A.add_mem (A.smul_mem _ h1) (A.smul_mem _ b0)) (A.smul_mem _ b1)) (A.smul_mem _ p0)
  refine Program.Reads.map ((reads_rounds 5 hs).mono le_rfl le_rfl fun C D C' D' l hC _ h => ?_)
  cases l with
  | nil => exact C'.zero_mem
  | cons z l => exact hC (h z (by simp)).1

def roundV : List (Fp × Fp) → List (Fp × Fp)
  | x :: y :: l => (x.1 + x.2 * y.1, if l = [] then 0 else x.2 * y.2) :: roundV l
  | l => l
def progEvalPair (v : Dealt) (z : Affine × Affine) : Fp × Fp := (read v z.1, read v z.2)
def roundLens : ℕ → ℕ → List ℕ
  | 0, _ => []
  | r + 1, L => if L < 2 then [] else (L - 1) :: roundLens r ((L + 1) / 2)
theorem Program.Sem.map {v : Dealt} {p : Program Affine α} {f : α → β} {last : List (List Fp) → Prop → β → Prop}
    (h : p.Sem v fun ys P a => last ys P (f a)) : (f <$> p).Sem v last := by
  rw [flights_map_eq]
  refine Sem.bind (h.mono fun ys P P' a hP ha => ?_)
  show last (ys ++ []) (True ∧ P') (f a)
  have e : (True ∧ P') = P := propext (by simp [hP])
  rw [List.append_nil, e]; exact ha
theorem sem_masked {v : Dealt} {kept : Bool} {n : ℕ} {p : Pairs Affine} {w : ℕ → Affine}
    {last : List (List Fp) → Prop → (ℕ → Affine) → Prop}
    (h : ∀ (r : ℕ → Affine) (ys : List Fp) (X : Prop), X → ys.length = n →
      (∀ i < n, read v (r i) = (claimAt (some kept) p w i).truth v) → (∀ i ≥ n, r i = 0) → last [ys] X r) :
    (maskedOpen kept n p w).Sem v last :=
  Program.Sem.map (sem_claims fun r X h0 hm hX => h _ _ X (hX.2 fun _ _ e => absurd e (by simp)) (by simp)
    (fun i hi => (hm i hi).2 (by simp [claimAt])) fun i hi => by simp [h0 i hi])
theorem sem_tell {v : Dealt} {n : ℕ} {p : Pairs Affine} {w : ℕ → Affine} {last : List (List Fp) → Prop → (ℕ → Fp) → Prop}
    (h : ∀ (y : ℕ → Fp) (X : Prop), (X ↔ ∀ i < n, y i = (claimAt none p w i).truth v) → (∀ i ≥ n, y i = 0) →
      last [(List.range n).map y] X y) :
    (reveal n p w).Sem v last :=
  Program.Sem.map (sem_claims fun r X h0 _ hX => h (fun i => (r i).1) X (by simpa using hX) fun i hi => by simp [h0 i hi])
theorem sem_times {v : Dealt} {n : ℕ} {x y : ℕ → Affine} {last : List (List Fp) → Prop → (ℕ → Affine) → Prop}
    (h : ∀ (r : ℕ → Affine) (ys : List Fp) (X : Prop), X → ys.length = n →
      (∀ i < n, read v (r i) = read v (x i) * read v (y i)) → (∀ i ≥ n, r i = 0) → last [ys] X r) :
    (mulShared n x y).Sem v last :=
  sem_masked fun r ys X hX hl hr h0 => h r ys X hX hl (fun i hi => by
    rw [hr i hi]; simp [Relation.truth, claimAt, onPoints, read]) h0
theorem sem_good {v : Dealt} {n : ℕ} {lt : ℕ → Affine} {last : List (List Fp) → Prop → (ℕ → Fp) → Prop}
    (h : ∀ (y : ℕ → Fp) (X : Prop), (X ↔ ∀ i < n, y i = read v (lt i)) → (∀ i < n, y i = 0 ∨ y i = 1) → (∀ i ≥ n, y i = 0) →
      last [(List.range n).map y] X y) : (revealBits n lt).Sem v last := by
  show ((reveal n [] lt).bind fun y => (need (∀ i < n, y i = 0 ∨ y i = 1)).bind fun _ => pure y).Sem v last
  refine Program.Sem.bind (sem_tell fun y X hX h0 => ?_)
  unfold need
  split_ifs with hq
  · show last ([(List.range n).map y] ++ []) (True ∧ X) y
    rw [List.append_nil]
    exact h y _ (by rw [true_and, hX]; simp [Relation.truth, claimAt, onPoints]) hq h0
  · trivial
theorem roundV_length : ∀ l : List (Fp × Fp), (roundV l).length = (l.length + 1) / 2
  | [] => rfl
  | [_] => by simp [roundV]
  | x :: y :: l => by simp only [roundV, List.length_cons, roundV_length l]; omega
theorem roundLens_small : ∀ (r L : ℕ), L < 2 → roundLens r L = []
  | 0, _, _ => rfl
  | _ + 1, L, h => by simp [roundLens, h]
theorem progEvalPair_add (v : Dealt) (a b c : Affine) : progEvalPair v (a + b, c) = (read v a + read v b, read v c) := rfl
theorem sem_round {v : Dealt} : ∀ (l : List (Affine × Affine)) {last : List (List Fp) → Prop → List (Affine × Affine) → Prop},
    (∀ (l' : List (Affine × Affine)) (ys : List (List Fp)) (X : Prop), X →
      ys.map List.length = (if l.length < 2 then [] else [l.length - 1]) →
      l'.map (progEvalPair v) = roundV (l.map (progEvalPair v)) → last ys X l') → (mergeRound l).Sem v last
  | [], _, h => h [] [] True trivial rfl rfl
  | [x], _, h => h [x] [] True trivial rfl rfl
  | x :: y :: l, last, h => by
    obtain ⟨c, hc, hcl⟩ : ∃ c, (if l = [] then 1 else 2) = c ∧ c + (l.length - 1) = l.length + 1 := by
      by_cases e : l = []
      · exact ⟨1, by simp [e], by simp [e]⟩
      · exact ⟨2, by simp [e], by have := List.length_pos_iff.2 e; omega⟩
    have ht := sem_times (v := v) (n := c) (x := fun _ => x.2) (y := fun i => if i = 0 then y.1 else y.2)
      (last := fun ys P r => P ∧ ys.map List.length = [c] ∧ (∀ i < c, read v (r i) = read v x.2 * read v (if i = 0 then y.1 else y.2)) ∧
        ∀ i ≥ c, r i = 0) fun r ys X hX hl hr h0 => ⟨hX, by simp [hl], hr, h0⟩
    have hr := sem_round (v := v) l (last := fun ys P l' => P ∧ ys.map List.length = (if l.length < 2 then [] else [l.length - 1]) ∧
      l'.map (progEvalPair v) = roundV (l.map (progEvalPair v))) fun l' ys X hX hl he => ⟨hX, hl, he⟩
    rw [mergeRound, hc]
    refine Program.Sem.map ((Program.Sem.par ht hr).mono fun ys P P' z hP hz => ?_)
    obtain ⟨ys₁, ys₂, P₁, P₂, rfl, hP12, ⟨h1, hl1, hv1, h01⟩, ⟨h2, hl2, hv2⟩⟩ := hz
    refine h _ _ P' (hP.1 (hP12.2 ⟨h1, h2⟩)) ?_ ?_
    · obtain ⟨a, rfl⟩ : ∃ a, ys₁ = [a] := by
        match ys₁, hl1 with | [a], _ => exact ⟨a, rfl⟩
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl1
      simp only [List.length_cons]
      by_cases e : l.length < 2
      · have : ys₂ = [] := by
          rw [if_pos e] at hl2; exact List.map_eq_nil_iff.1 hl2
        subst this
        simp only [joinFlights, List.map_cons, List.map_nil, hl1]
        rw [if_neg (by omega)]; congr 2; omega
      · rw [if_neg e] at hl2
        obtain ⟨b, rfl⟩ : ∃ b, ys₂ = [b] := by
          rcases ys₂ with _ | ⟨b, _ | ⟨b', t⟩⟩
          · simp at hl2
          · exact ⟨b, rfl⟩
          · simp at hl2
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl2
        simp only [joinFlights, List.map_cons, List.map_nil, List.length_append, hl1, hl2]
        rw [if_neg (by omega)]; simp only [List.cons.injEq, and_true]; omega
    · show progEvalPair v (x.1 + z.1 0, z.1 1) :: z.2.map (progEvalPair v) = roundV (progEvalPair v x :: progEvalPair v y :: l.map (progEvalPair v))
      rw [roundV, hv2, progEvalPair_add]
      congr 1
      have hc0 : 0 < c := by by_cases e : l = [] <;> simp [e] at hc <;> omega
      have e0 := hv1 0 hc0
      simp only [if_true] at e0
      simp only [progEvalPair, Prod.mk.injEq]
      refine ⟨by rw [e0], ?_⟩
      by_cases e : l = []
      · subst e
        have : c = 1 := by simpa using hc.symm
        subst this
        rw [h01 1 le_rfl]; simp [read]
      · have : c = 2 := by simpa [e] using hc.symm
        subst this
        have h1' := hv1 1 (by norm_num)
        simp only [one_ne_zero, if_false] at h1'
        rw [h1']; simp [e]
theorem sem_rounds {v : Dealt} (r : ℕ) (l : List (Affine × Affine)) {last : List (List Fp) → Prop → List (Affine × Affine) → Prop}
    (h : ∀ (l' : List (Affine × Affine)) (ys : List (List Fp)) (X : Prop), X → ys.map List.length = roundLens r l.length →
      l'.map (progEvalPair v) = roundV^[r] (l.map (progEvalPair v)) → last ys X l') :
    (mergeRounds r l).Sem v last := by
  induction r generalizing l last with
  | zero => exact h l [] True trivial rfl rfl
  | succ r ih =>
    show ((mergeRound l).bind (mergeRounds r)).Sem v last
    refine Program.Sem.bind (sem_round l fun l' ys X hX hl he => ih l' fun l'' ys' X' hX' hl' he' => ?_)
    refine h l'' (ys ++ ys') (X' ∧ X) ⟨hX', hX⟩ ?_ ?_
    · have hlen : l'.length = (l.length + 1) / 2 := by
        have := congrArg List.length he; simpa [roundV_length] using this
      rw [List.map_append, hl, hl', hlen]
      by_cases e : l.length < 2
      · rw [if_pos e, roundLens_small _ _ (by omega), List.nil_append]; simp [roundLens, e]
      · simp [roundLens, e]
    · rw [he', he, Function.iterate_succ_apply]
theorem sem_less {v : Dealt} (x : Num Affine) (k : ℕ) {last : List (List Fp) → Prop → Affine → Prop}
    (h : ∀ (z : Affine) (ys : List (List Fp)) (X : Prop), X → ys.map List.length = roundLens 5 x.g →
      read v z = ((roundV^[5] ((x.segments k).map (progEvalPair v))).headD 0).1 → last ys X z) :
    (x.less k).Sem v last := by
  have hl : (x.segments k).length = x.g := by simp [Num.segments]
  refine Program.Sem.map (sem_rounds 5 _ fun l' ys X hX hlen he => h _ ys X hX (by rw [hlen, hl]) ?_)
  rw [← he]
  cases l' with
  | nil => simp [read]
  | cons z l' => rfl
end MoulinMajority.Adaptive
