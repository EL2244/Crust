import Pingo.Game.Wire.Steps

/-! # Pingo: the folding of an honest prover on a table -/
noncomputable section
namespace Pingo.Game.Prove
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}

/-- The folding of `n` levels from level `l` on, with its coins read from the table and the masks `μ` by level. -/
def foldOn (g : Table Γ) (μ : ℕ → F × F) : (n l : ℕ) → Dig → (X Y : ℕ → F) → Folding.Shown F n × ℕ × Dig
  | 0, l, h, X, _ => (⟨Fin.elim0, Fin.elim0, X 0⟩, l, h)
  | n + 1, l, h, X, Y =>
    let v := Folding.sent (2 ^ n) X Y (μ l)
    let a : Dig × F := g (.level l h v)
    let t := foldOn g μ n (l + 1) a.1 (Folding.halve (2 ^ n) a.2 X) (Folding.halve (2 ^ n) a.2 Y)
    (t.1.cons v a.2, t.2)

theorem fold_fixed {β : Type} (g : Table Γ) (μ : ℕ → F × F) (n l : ℕ) (h : Dig) (X Y : ℕ → F)
    (k : _ → Common.Prog (Ora Γ) Ora.Ans β) :
    fixed g ((Folding.fold n X Y fun i : Fin n => μ (l + i)).serve (Folding.chain (S := Γ.shape)) (l, h) >>= k) =
      fixed g (k (foldOn g μ n l h X Y)) := by
  induction n generalizing l h X Y with
  | zero => rfl
  | succ n ih =>
    have e : (Fin.tail fun i : Fin (n + 1) => μ (l + i)) = fun i : Fin n => μ (l + 1 + i) := by
      funext i; simp only [Fin.tail, Fin.val_succ]; congr 1; omega
    simp only [Folding.fold, e, serve_seq, serve_call, serve_pure, bind_assoc, pure_bind, Folding.chain, bind_map_left]
    exact ih _ _ _ _ _

/-- The masks of the levels, by number. -/
def levelAt (μ : Option (Fin 9 × Bool) → F) (l : ℕ) : F × F := if h : l < 9 then levels μ ⟨l, h⟩ else 0
theorem levelAt_eq (μ : Option (Fin 9 × Bool) → F) : levels μ = fun i : Fin 9 => levelAt μ (0 + i) := by
  funext i; simp [levelAt]

/-- The coins of a folding with the answers that follow them. -/
def coinsOf {n : ℕ} (t : Folding.Shown F n) : List (F × (F × F ⊕ F)) :=
  List.ofFn fun i : Fin n => (t.s i, if e : i.val + 1 < n then .inl (t.v ⟨_, e⟩) else .inr t.x)
theorem coinsOf_one (v : F × F) (s : F) (t : Folding.Shown F 0) : coinsOf (t.cons v s) = [(s, .inr t.x)] := rfl
theorem coinsOf_cons {n : ℕ} (v : F × F) (s : F) (t : Folding.Shown F (n + 1)) :
    coinsOf (t.cons v s) = (s, .inl (t.v 0)) :: coinsOf t := by
  rw [coinsOf, List.ofFn_succ]
  refine congrArg₂ _ rfl (congrArg List.ofFn (funext fun i => ?_))
  simp only [Folding.Shown.cons, Fin.cons_succ, Fin.val_succ, Nat.add_lt_add_iff_right]
  split
  · rfl
  · rfl

/-- The record holds the calls of the levels of `t`, from level `l` and the digest `h` on. -/
def Levels (L : Rec Γ) {n : ℕ} (l : ℕ) (h : Dig) (t : Folding.Shown F n) : Prop :=
  ∃ d : Fin (n + 1) → Dig, d 0 = h ∧ ∀ i : Fin n, L.Has (.level (l + i) (d i.castSucc) (t.v i)) (d i.succ, t.s i)
theorem Levels.cons {L : Rec Γ} {n l : ℕ} {h h' : Dig} {v : F × F} {s : F} {t : Folding.Shown F n}
    (a : L.Has (.level l h v) (h', s)) (b : Levels L (l + 1) h' t) : Levels L l h (t.cons v s) := by
  obtain ⟨d, rfl, b⟩ := b
  refine ⟨Fin.cons h d, rfl, fun i => ?_⟩
  refine Fin.cases a (fun i => ?_) i
  have := b i
  rw [show l + 1 + i.val = l + i.succ.val by simp only [Fin.val_succ]; omega] at this
  exact this

/-! ## Turns and masks -/
theorem turn_used {Y : Layout Γ} {b : Serial} (hb : b < Y.blocks) (j : Place Γ) : Y.Uses (turnOf j b) := by
  have p : 0 < Γ.turns := by unfold Family.turns; split; exacts [one_pos, j.pos]
  exact ⟨(Nat.mod_le _ _).trans_lt (Nat.mod_lt _ p), ((Nat.mod_le _ _).trans (Nat.mod_le _ _)).trans_lt hb⟩
theorem turn_active {b : Serial} {j : Place Γ} (a : Γ.Active b j) : Γ.Active (turnOf j b) j := by
  obtain ⟨a, e⟩ := a
  have p : 0 < Γ.turns ∧ Γ.turns ≤ Γ.row.T := by unfold Family.turns; split; exacts [⟨one_pos, j.pos⟩, ⟨j.pos, le_rfl⟩]
  refine ⟨a, Eq.trans (Fin.ext ?_) e⟩
  simp only [Family.seat, turnOf]
  rw [Nat.mod_eq_of_lt ((Nat.mod_lt b.val p.1).trans_le p.2), Nat.mod_mod]

theorem entries_leaf {r : Row} {P : Relation.Public} {κ ϱ n u} {x : Leaf → ℤ} {val : Shared ℤ}
    (e : (⟨κ, fun t => x (.dir t), x .u, ϱ, n, u⟩ : Squares.Secrets).entries r P = some val) : val.leaf = x := by
  unfold Squares.Secrets.entries at e
  split at e
  · cases e; funext y; cases y <;> rfl
  · cases e
end Pingo.Game.Prove
