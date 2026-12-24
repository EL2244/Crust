import Aggregate.Counted.Proof.Planted.WholeTree
import Aggregate.Counted.Witness.LayersWon
import Aggregate.Counted.Witness.Planted
/-! # Witnesses for a forger that is a program -/
noncomputable section
namespace Aggregate.Planted.Joined.Witness
open Classical Common Cost Form
open Cost.Data (code)

/-- The code that reads the stream at `β` and then writes `y`, both held as constants. -/
def reads (X : Setting) (U : ℕ) (β : X.Place) (y : X.Y) : Code :=
  .comp (quote (code y)) (.comp .ask (quote (code (.inl (.inr β) : Move X U))))
/-- In a library with no tolls it stays within its steps and meets caps with one read, and it fails them with one step or no read.
A code that calls the private oracle is within no bound. -/
def Programs : Prop := ∀ (X : Setting) U (E : Library) κ c s v β y, X.Fits κ c s v → (∀ u, E.toll u = 0) →
  let t := (code (.inl (.inr β) : Move X U)).size; let o := (code y).size
  (Within X U E (reads X U β y) κ (2 * t + 2 * o + 2) ∧ Capped (ran X U E (reads X U β y) κ y) ⟨0, 0, 1, 0, t, o, 0, 0⟩ ∧
    ¬ Capped (ran X U E (reads X U β y) κ y) ⟨0, 0, 0, 0, t, o, 0, 0⟩) ∧ ¬ Within X U E (reads X U β y) κ 1 ∧ ∀ j g, ¬ Within X U E (.keep j) κ g

theorem leaf {α : Type} {P : α → Prop} : ∀ {p : Closed α}, Leaves P p → ∃ a, P a
  | .ret a, h => ⟨a, h⟩ | .draw l _, h => let ⟨b, _⟩ := l.support_nonempty; leaf (h b) | .ask x _, _ => x.elim
theorem programs : Programs := fun X U E κ c s _ β y fits free => by
  have : Inj X.Y := ⟨fits.codes.2.2.2.1⟩
  set x : Move X U := .inl (.inr β)
  have go (v : Val) : run E (reads X U β y) v =
      .ask (.inl (code x)) fun _ => .ret (code y, (code x).size + (code x).size + 1 + (code y).size + 1) := by
    simp only [reads, run, run_quote]; rfl
  have hc : Codes (Move X U) (code x) := ⟨x, rfl⟩
  have pick : hc.choose = x := by
    have e := hc.choose_spec
    rcases h : hc.choose with ((z | z) | z) <;> rw [h] at e
    · exact absurd (Val.num.inj (Val.pair.inj (Val.pair.inj e).2).1) (by decide)
    · exact congrArg (fun z => (.inl (.inr z) : Move X U)) (fits.short.2.1.1 (Val.pair.inj (Val.pair.inj e).2).2)
    · exact absurd (Val.num.inj (Val.pair.inj e).1) (by decide)
  have played (i) (hi : ∀ u, (code (i.1 u)).size ≤ κ) : ran X U E (reads X U β y) κ y i = .ask x fun _ => .ret y := by
    rw [ran, if_pos hi, go, moves, dif_pos hc]
    have (z : Move X U) (e : z = x) : (.ask z fun r => if (code r).size ≤ κ then moves κ y (.ret (code y,
        (code x).size + (code x).size + 1 + (code y).size + 1)) else .ret y : Prog _ (Reply X U) X.Y) = .ask x fun _ => .ret y := by
      subst e; exact congrArg _ (funext fun _ => by rw [moves, decode_code, ite_self])
    exact this _ pick
  obtain ⟨k, hk⟩ := leaf fits.keys
  have hi : ∀ u : Fin U, (code (((fun _ => k.1, choice X.F.inhabited) : (Fin U → X.Γ.PK) × X.F.Salt).1 u)).size ≤ κ := fun _ => (le_pair hk).1
  refine ⟨⟨fun i _ => ?_, fun i => ?_, fun h => ?_⟩, fun h => ?_, fun j g h => ?_⟩
  · unfold Pays
    rw [go]
    exact ⟨⟨le_rfl, fun _ => trivial⟩, hc, fun _ _ _ _ => ⟨by rw [free]; dsimp only; omega, ⟨y, rfl⟩, by rw [free]; dsimp only; omega⟩⟩
  · by_cases short : ∀ u, (code (i.1 u)).size ≤ κ
    swap
    · rw [ran, if_neg short]; exact ⟨trivial, trivial, trivial, trivial, le_rfl, fun _ => trivial, trivial, trivial⟩
    rw [played i short]
    exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨(Nat.one_mul _).le, fun _ => trivial⟩,
      fun _ => le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨(Nat.zero_mul _).le, fun _ => trivial⟩⟩
  · have := (h (fun _ => k.1, choice X.F.inhabited)).2.1
    rw [played _ hi] at this
    exact Nat.not_succ_le_zero 0 this.1
  · have := (h _ hi).2
    unfold Pays at this
    rw [go] at this
    have := (this.2 x rfl (choice X.D.inhabited) (fits.short.2.2.1.2 _)).1
    dsimp only at this; omega
  · exact Nat.not_succ_le_zero 0 (h _ hi).1.1

/-- An output that lists one key: `rest` is its fixed tail, `coin` draws the format's fair bit and writes it as the weight, and `outOf` has weight `n`. -/
def rest : Val := code ((0, Reader.cut [], [], []) : Iop.KeyLists.Salt × Iop.CompileOuter.Words Reader.Nw × Bytes × Bytes)
@[inherit_doc rest] def coin : Code := .pair (.pair (.pair (.num 1) (.draw 13)) (.num 0)) (quote rest)
@[inherit_doc rest] def outOf (i : Grown) (n : ℕ) : (treeSetting i).Y := ([([], n)], 0, Reader.cut [], [], [])
theorem coded (i : Grown) (n : ℕ) : code (outOf i n) = .pair (.pair (.pair (.num 1) (.num n)) (.num 0)) rest := rfl
theorem go (E : Library) (v : Val) : run E coin v = .draw (E.law 13 v) fun b =>
    .ret (.pair (.pair (.pair (.num 1) b) (.num 0)) rest, 2 + (E.fee 13 v + 1) + 1 + 1 + 1 + rest.size + 1) := by
  simp only [coin, run, run_quote]; rfl
theorem atTop {Γ : Scheme} {Place : Type} {D : DigestScheme Place} {F : Form Γ D} {S : Descent.Shape} {Named : Type} [Data Place]
    [Nonempty Place] [Data F.List'] [Data F.Salt] [Data D.Entry] [Data D.Trapdoor] [Nonempty D.Trapdoor] (M : Costed.Format F S Named) (v : Val) :
    (∀ b ∈ (M.library.law M.top v).support, ∃ j : Fin 2, Val.num j = b) ∧ M.library.fee M.top v = 1 := by
  constructor <;> simp only [Costed.Format.library, Nat.lt_irrefl, if_false, if_true]
  intro b hb
  obtain ⟨n, hn, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  obtain ⟨j, -, hj⟩ := (PMF.mem_support_bind_iff ..).1 hn
  exact ⟨j, congrArg _ ((PMF.mem_support_pure_iff ..).1 hj).symm⟩
/-- It keeps its steps and meets caps in the tree's lending format, since the caps range over possible draws alone. -/
def Coins : Prop := ∀ (i : Grown) lose fair (U : ℕ),
    Within (treeSetting i) U (lending i lose fair).library coin (2 ^ 20) (2 * rest.size + 20) ∧
    Capped (ran (treeSetting i) U (lending i lose fair).library coin (2 ^ 20) (outOf i 0)) ⟨0, 0, 0, 0, 0, rest.size + 10, 0, 0⟩
theorem coins : Coins := fun i lose fair U => by
  have : Inj (treeSetting i).Y := ⟨(Layers.tree_fits i).codes.2.2.2.1⟩
  refine ⟨fun v _ => ?_, fun v => ?_⟩
  · unfold Pays
    rw [go]
    refine ⟨fun _ => trivial, fun b hb => ?_⟩
    obtain ⟨j, rfl⟩ := (atTop (lending i lose fair) (code v)).1 b hb
    have fee : (lending i lose fair).library.fee 13 (code v) = 1 := (atTop (lending i lose fair) _).2
    have hj : (j : ℕ).size ≤ 1 := Nat.size_le.2 (by have := j.2; omega)
    refine ⟨by dsimp only; rw [fee]; omega, ⟨outOf i j, rfl⟩, ?_⟩
    dsimp only
    rw [fee]
    simp only [Val.size, Nat.size_zero, Nat.size_one]
    omega
  · have small (n : ℕ) (hn : n.size ≤ 1) : (code (outOf i n)).size ≤ rest.size + 10 := by
      rw [coded]; simp only [Val.size, Nat.size_zero, Nat.size_one]; omega
    unfold ran
    split_ifs
    · rw [go]
      refine ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => trivial, fun w => ?_, fun _ _ => trivial, fun _ => trivial,
        fun _ => trivial⟩
      obtain ⟨j, e⟩ := (atTop (lending i lose fair) (code v)).1 w.1 w.2
      have hj : (j : ℕ).size ≤ 1 := Nat.size_le.2 (by have := j.2; omega)
      change (code (decode (α := (treeSetting i).Y) (.pair (.pair (.pair (.num 1) w.1) (.num 0)) rest))).size ≤ _
      rw [← e, ← coded i, decode_code]; exact small j hj
    · exact ⟨trivial, trivial, trivial, trivial, small 0 (by simp), fun _ => trivial, trivial, trivial⟩
/-- The run with no cut at long keys and replies. -/
def uncut {X : Setting} {U : ℕ} (y : X.Y) : Run (Val × ℕ) → Prog (Planted.Move X U) (Planted.Reply X U) X.Y
  | .ret r => .ret (decode r.1)
  | .draw l k => .draw (onSupport l) fun a => uncut y (k a.1)
  | .ask (.inl v) k => if h : Codes (Planted.Move X U) v then .ask h.choose fun r => uncut y (k (code r)) else .ret y
  | .ask (.inr _) _ => .ret y
theorem cuts {X : Setting} {U : ℕ} (κ : ℕ) (y : X.Y) : ∀ p, moves (U := U) κ y p = Forgers.Witness.cut κ y (uncut y p)
  | .ret _ => rfl
  | .draw l k => by
    rw [moves, uncut, Forgers.Witness.cut]; exact congrArg _ (funext fun a => cuts κ y (k a.1))
  | .ask (.inl v) k => by
    rw [moves, uncut]
    split_ifs with h
    · exact congrArg _ (funext fun r => by rw [cuts κ y])
    · rfl
  | .ask (.inr _) _ => rfl
/-- The cut loses no win. -/
def Uncut : Prop := ∀ (X : Setting) U κ c s v, X.Fits κ c s v → ∀ E a y, advantage (reader (ran X U E a κ y)).whole.machine =
    advantage (reader fun i => uncut (U := U) y (Cost.run E a (code i))).whole.machine
theorem uncutSame : Uncut := fun X U κ c s v fits E a y => by
  have e : ran X U E a κ y = Planted.Witness.trim κ y fun i => uncut (U := U) y (Cost.run E a (code i)) := by
    funext i
    simp only [ran, Planted.Witness.trim, fits.short.2.2.2.1.2 i.2, and_true, cuts]
  rw [e]; exact (Planted.Witness.trimmed X κ c s v fits U _ y).1
/-- At zero matrices, a code that registers one list and writes a constant stays within its steps, meets caps and wins the game
of tree Moraine on the wire with a chance above 0. The term lists here are empty and are not shown to pass their tests. -/
def CodeWins : Prop := ∃ i : Grown, i.Plain ∧ ∀ E : Library, (∀ u, E.toll u = 0) → ∃ a y g x, let X := treeSetting i
  Within X 1 E a (2 ^ 20) g ∧ Capped (ran X 1 E a (2 ^ 20) y) x ∧ 0 < advantage (reader (ran X 1 E a (2 ^ 20) y)).whole.machine
theorem codeWins : CodeWins := by
  obtain ⟨G, f, h⟩ := Layers.Witness.tree_won
  let i : Grown := ⟨G, 1, f, fun R D x π => if Flat.plain.game.system.sys.ST D then 0 else
    (Grown.check ⟨G, 1, f, fun _ _ _ _ => 0, Forgers.priced, 1024⟩).extract R D x π, Forgers.priced, 1024⟩
  refine ⟨i, ⟨rfl, rfl, rfl⟩, fun E free => ?_⟩
  obtain ⟨l, y, win⟩ := (h i.e).2
  have fits := Layers.tree_fits i
  generalize treeSetting i = X at *
  have : Inj X.Y := ⟨fits.codes.2.2.2.1⟩
  have : Inj X.F.List' := ⟨fits.codes.2.2.2.2⟩
  have : Inj X.Place := ⟨fits.short.2.1.1⟩
  have : Inj X.F.proof.In := ⟨fits.short.2.2.2.2⟩
  set x : Move X 1 := .inl (.inl (.inr (.inr l)))
  let a : Code := .comp (quote (code y)) (.comp .ask (quote (code x)))
  have go (v : Val) : run E a v = .ask (.inl (code x)) fun _ => .ret (code y, (code x).size + (code x).size + 1 + (code y).size + 1) := by
    simp only [a, run, run_quote]; rfl
  have hc : Codes (Move X 1) (code x) := ⟨x, rfl⟩
  have played (j) (hj : ∀ u, (code (j.1 u)).size ≤ 2 ^ 20) : ran X 1 E a (2 ^ 20) y j = .ask x fun _ => .ret y := by
    rw [ran, if_pos hj, go, moves, dif_pos hc]
    have (z : Move X 1) (e : z = x) : (.ask z fun r => if (code r).size ≤ 2 ^ 20 then moves (2 ^ 20) y (.ret (code y,
        (code x).size + (code x).size + 1 + (code y).size + 1)) else .ret y : Prog _ (Reply X 1) X.Y) = .ask x fun _ => .ret y := by
      subst e; exact congrArg _ (funext fun _ => by rw [moves, decode_code, ite_self])
    exact this _ (Inj.out hc.choose_spec)
  refine ⟨a, y, 2 * (code x).size + 2 * (code y).size + 2, ⟨0, 0, 0, 0, (code x).size, (code y).size, 1, 0⟩, fun j _ => ?_, fun j => ?_,
    win _ played⟩
  · unfold Pays
    rw [go]
    exact ⟨⟨le_rfl, fun _ => trivial⟩, hc, fun _ _ _ _ => ⟨by rw [free]; dsimp only; omega, ⟨y, rfl⟩, by rw [free]; dsimp only; omega⟩⟩
  · by_cases short : ∀ u, (code (j.1 u)).size ≤ 2 ^ 20
    swap
    · rw [ran, if_neg short]; exact ⟨trivial, trivial, trivial, trivial, le_rfl, fun _ => trivial, trivial, trivial⟩
    rw [played j short]
    exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨(Nat.one_mul _).le, fun _ => trivial⟩,
      fun _ => le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨(Nat.zero_mul _).le, fun _ => trivial⟩⟩
end Aggregate.Planted.Joined.Witness
