import LowDegreePcd.ClosedStatements
/-! A format with long messages: three rounds, each over a chain of points, and an index point. -/
namespace LowDegreeOracle.Chains
open Finset Classical
noncomputable section

/-- types: position i of chain s, or inr 0 (the index), inr 1, 2, 3 (the rounds) -/
def Ty (n : ℕ) := (Fin 3 × Fin n) ⊕ Fin 4
variable {n : ℕ}
instance : Fintype (Ty n) := inferInstanceAs (Fintype ((Fin 3 × Fin n) ⊕ Fin 4))
theorem card_ty : Fintype.card (Ty n) = 3 * n + 4 := by
  show Fintype.card ((Fin 3 × Fin n) ⊕ Fin 4) = _
  simp
def rank : Ty n → ℕ ×ₗ ℕ
  | .inl a => toLex (a.1.1, n - a.2.1)
  | .inr r => toLex (r.1, 0)
theorem rank_inj : Function.Injective (rank (n := n)) := by
  rintro (⟨a, b⟩ | a) (⟨c, d⟩ | c) h <;> simp only [rank, toLex_inj, Prod.mk.injEq] at h
  · have := b.2; have := d.2
    obtain rfl : a = c := Fin.ext h.1
    obtain rfl : b = d := Fin.ext (by omega)
    rfl
  · have := b.2; omega
  · have := d.2; omega
  · rw [Fin.ext h.1]
instance : PartialOrder (Ty n) := PartialOrder.lift rank rank_inj

def pos : Ty n → Ty n → Option (Fin 3)
  | .inl a, .inl b => if a.1 = b.1 ∧ b.2.1 = a.2.1 + 1 then some 1 else none
  | .inl _, .inr _ => none
  | .inr r, .inl b => if r.1 = b.1.1 + 1 ∧ b.2.1 = 0 then some 2 else none
  | .inr r, .inr r' => if r.1 = r'.1 + 1 then some (if r'.1 = 0 then 1 else 0) else none
def rt (r : ℕ) : Ty n := .inr (if r = 0 then 1 else if r = 1 then 2 else 3)
def shape (n : ℕ) : Shape (Ty n) 3 where
  pos := pos
  pos_lt := by
    rintro (⟨a, b⟩ | a) (⟨c, d⟩ | c) k h <;> simp only [pos] at h <;> try split_ifs at h with e
    all_goals first
      | (cases h; done)
      | (show rank _ < rank _
         simp only [rank, Prod.Lex.toLex_lt_toLex]
         first
          | (have := d.2; obtain ⟨e1, e2⟩ := e; simp only at e1 e2; subst e1; omega)
          | omega
          | (simp only at e; omega))
  pos_inj := by
    rintro (⟨a, b⟩ | a) (⟨c, d⟩ | c) (⟨c', d'⟩ | c') k h h' <;> simp only [pos] at h h' <;>
      try split_ifs at h h' with e e'
    all_goals first
      | (cases h; done)
      | (cases h'; done)
      | (have := h.trans h'.symm; simp at this; done)
      | (congr 1; ext <;> simp_all <;> omega)
  kind t := match t with
    | .inl _ => .other
    | .inr r => if r = 0 then .other else if r = 1 then .first else .abs
  l _ := 2
  rt _ := rt
  rnd t := match t with
    | .inl _ => 0
    | .inr r => r.1 - 1
  rnd_rt _ r h := by interval_cases r <;> rfl
  prev t := match t with
    | .inl _ => t
    | .inr r => .inr (r - 1)
  prev_rt _ r h := by interval_cases r <;> rfl
  c0 := 0
  k0 _ := rfl
  kS _ r h := by interval_cases r <;> rfl
  chain _ r h := by interval_cases r <;> rfl

variable [NeZero n] {Dig Sym Y : Type*}
def ty (s : Fin 3) (i : ℕ) : Ty n := .inl (s, Fin.ofNat n i)
/-- the path from position i of chain s down j places -/
def pth (s : Fin 3) : ℕ → ℕ → List (Ty n × Fin 1)
  | _, 0 => []
  | i, j+1 => (ty s (i+1), 0) :: pth s (i+1) j
theorem pth_len (s) : ∀ j i, (pth (n := n) s i j).length = j
  | 0, _ => rfl
  | j+1, i => by simp [pth, pth_len s j]
/-- the chain that spells d from place i to place i + j -/
def ch (h : Call (Ty n) Dig Sym 0 3 → Dig) (pad : Dig) (s : Fin 3) (d : ℕ → Sym) : ℕ → ℕ → Call (Ty n) Dig Sym 0 3
  | 0, i => (ty s i, 0, fun _ => pad, d i)
  | j+1, i => (ty s i, 0, fun _ => h (ch h pad s d j (i+1)), d i)
theorem ch_ty (h : Call (Ty n) Dig Sym 0 3 → Dig) (pad s d j i) :
    (ch h pad s d j i).1 = ty s i ∧ (ch h pad s d j i).2.1 = 0 ∧ (ch h pad s d j i).2.2.2 = d i := by
  cases j <;> exact ⟨rfl, rfl, rfl⟩
/-- place i of a chain of k points -/
def node (h : Call (Ty n) Dig Sym 0 3 → Dig) (pad : Dig) (s : Fin 3) (d : ℕ → Sym) (k i : ℕ) := ch h pad s d (k - 1 - i) i

variable {τ : Y → Dig} {H : Call (Ty n) Dig Sym 0 3 → Y} {q : Db (Call (Ty n) Dig Sym 0 3) Y} {pad : Dig}
  {s : Fin 3} {d : ℕ → Sym} {k : ℕ}
theorem reach (hk : k ≤ n)
    (hq : ∀ i < k, q (node (fun w => τ (H w)) pad s d k i) = some (H (node (fun w => τ (H w)) pad s d k i))) :
    ∀ t i, i + t < k → ((shape n).fmt 0 Sym τ).Reach q (node (fun w => τ (H w)) pad s d k i) (pth s i t)
      (node (fun w => τ (H w)) pad s d k (i + t))
  | 0, _, _ => .nil _
  | t+1, i, h => by
    have r := reach hk hq t (i+1) (by omega)
    rw [show i + 1 + t = i + (t+1) by omega] at r
    refine .cons ⟨τ (H (node (fun w => τ (H w)) pad s d k (i+1))), ?_,
      Prod.ext (ch_ty ..).1 (ch_ty ..).2.1, _, hq _ (by omega), rfl⟩ r
    unfold node
    rw [show k - 1 - i = (k - 1 - (i+1)) + 1 by omega]
    have a : i % n = i := Nat.mod_eq_of_lt (by omega)
    have b : (i+1) % n = i+1 := Nat.mod_eq_of_lt (by omega)
    simp [Shape.fmt, shape, ch, pos, ty, Fin.ofNat, a, b]

/-- the part of a message under the root of chain s -/
def sub (s : Fin 3) (m : Word (Ty n × Fin 1) Sym) : Word (Ty n × Fin 1) Sym := fun p => m ((ty s 0, 0) :: p)
/-- what a verifier opens under a round: its data x and the first k places of chain s -/
def opened (x : Sym) (s : Fin 3) (d : ℕ → Sym) (k : ℕ) : Word (Ty n × Fin 1) Sym := fun p =>
  if p = [] then some x else
    if p.length ≤ k ∧ p = (ty s 0, 0) :: pth s 0 (p.length - 1) then some (d (p.length - 1)) else none
theorem sub_opened (x : Sym) {j} (hj : j < k) : sub s (opened (n := n) x s d k) (pth s 0 j) = some (d j) := by
  simp [sub, opened, pth_len, Nat.succ_le_of_lt hj]
/-- the head of round s+1: slot 0 holds a, slot 1 holds a', slot 2 the root of chain s -/
def cell (h : Call (Ty n) Dig Sym 0 3 → Dig) (pad : Dig) (s : Fin 3) (d : ℕ → Sym) (k : ℕ) (a a' : Dig) (x : Sym) :
    Call (Ty n) Dig Sym 0 3 := (rt s.1, 0, ![a, a', h (node h pad s d k 0)], x)
theorem under (hk : k ≤ n)
    (hq : ∀ i < k, q (node (fun w => τ (H w)) pad s d k i) = some (H (node (fun w => τ (H w)) pad s d k i)))
    (a a' x) : ((shape n).fmt 0 Sym τ).Under q (opened x s d k) (cell (fun w => τ (H w)) pad s d k a a' x) := by
  intro p y e
  unfold opened at e
  split_ifs at e with c c'
  · cases e; subst c; exact ⟨_, .nil _, rfl⟩
  · cases e
    have l : 0 < p.length := List.length_pos_iff.2 c
    have r := reach hk hq (p.length - 1) 0 (by omega)
    rw [show 0 + (p.length - 1) = p.length - 1 by omega] at r
    refine ⟨node (fun w => τ (H w)) pad s d k (p.length - 1), ?_, (ch_ty ..).2.2⟩
    generalize p.length - 1 = j at r c' ⊢
    rw [c'.2]
    refine .cons ⟨τ (H (node (fun w => τ (H w)) pad s d k 0)), ?_,
      Prod.ext (ch_ty ..).1 (ch_ty ..).2.1, _, hq _ (by omega), rfl⟩ r
    fin_cases s <;> simp [Shape.fmt, shape, cell, pos, ty, rt]

/-- the first k places of chain s spell e a -/
def Has {α} (s : Fin 3) (e : α ↪ (Fin k → Sym)) (v : Word (Ty n × Fin 1) Sym) (a : α) : Prop :=
  ∀ j : Fin k, v (pth s 0 j) = some (e a j)
def dec {α} (s : Fin 3) (e : α ↪ (Fin k → Sym)) (v : Word (Ty n × Fin 1) Sym) : Option α :=
  if h : ∃ a, Has s e v a then some h.choose else none
theorem Has.dec {α} {e : α ↪ (Fin k → Sym)} {v : Word (Ty n × Fin 1) Sym} {a} (h : Has s e v a) : dec s e v = some a := by
  have ex : ∃ a, Has s e v a := ⟨a, h⟩
  unfold Chains.dec
  rw [dif_pos ex]
  exact congrArg some (e.injective (funext fun j => Option.some.inj ((ex.choose_spec j).symm.trans (h j))))
theorem Has.mono {α} {s'} {e : α ↪ (Fin k → Sym)} {v v' : Word (Ty n × Fin 1) Sym} {a} (h : Has s e (sub s' v) a)
    (m : v.Sub v') : Has s e (sub s' v') a := fun j => m _ _ (h j)
/-- e a as a sequence -/
def seq {α} (e : α ↪ (Fin k → Sym)) (a : α) (d0 : Sym) (j : ℕ) : Sym := if h : j < k then e a ⟨j, h⟩ else d0
theorem has_opened {α} (e : α ↪ (Fin k → Sym)) (a : α) (x d0 : Sym) :
    Has s e (sub s (opened (n := n) x s (seq e a d0) k)) a := fun j => by
  rw [sub_opened x j.2, seq, dif_pos j.2]
end
end LowDegreeOracle.Chains
