import Freshet.Dealing.Proof.Rows
import Freshet.Dealing.Proof.Trace
import Freshet.Dealing.Proof.Bad
/-! # Rows are consistent in the lazy game

The lazy game (`Statement.Lazy`) takes a corrupt dealer's rows from its submission through the game's own step `give`,
which reads the same header digest, weights and root as the real game; an honest dealer's rows at every honest party are
the points of the rows that the lazy game drew, or all 0 before the draw. So the proof of `RowsConsistent` carries over:
the lazy run makes at most `3Q` marked calls (a corrupt dealer's header digest, weights or root), the table's potential
`Psi` of `Proof.Rows` rises by at most `delta` at each, and false rows under a held deal leave a bad table. -/
noncomputable section
open Finset Function
open scoped BigOperators ENNReal
namespace Freshet.Dealing
open Common Classical

variable {G : Setting}

/-! ## Marked calls of programs with the lazy game's state -/
namespace LCalls
/-- A program with the lazy game's state makes at most `n` marked calls from every state. -/
def C {α : Type} (m : LM G α) (n : ℕ) : Prop := ∀ st, (m.run st).Calls marked n

theorem mono {α : Type} {m : LM G α} {a b : ℕ} (h : C m a) (hab : a ≤ b) : C m b := fun st => (h st).mono hab
theorem pure' {α : Type} (x : α) (n : ℕ) : C (pure x : LM G α) n := fun st => Prog.Calls.pure _ _
theorem bind {α β : Type} {m : LM G α} {f : α → LM G β} {a b : ℕ} (hm : C m a) (hf : ∀ x, C (f x) b) :
    C (m >>= f) (a + b) := fun st => by
  show ((m.run st) >>= fun p => (f p.1).run p.2).Calls marked (a + b)
  exact Prog.Calls.bind (hm st) fun p => hf p.1 p.2
theorem bind0 {α β : Type} {m : LM G α} {f : α → LM G β} {b : ℕ} (hm : C m 0) (hf : ∀ x, C (f x) b) :
    C (m >>= f) b := by simpa using bind hm hf
theorem get0 (n : ℕ) : C (get : LM G (LState G)) n := fun st => Prog.Calls.pure _ _
theorem modify0 (f : LState G → LState G) (n : ℕ) : C (modify f : LM G Unit) n := fun st => Prog.Calls.pure _ _
theorem lift_sample {α : Type} (p : PMF α) (n : ℕ) : C (StateT.lift (sample p) : LM G α) n := fun st =>
  Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
theorem hidRead0 (i : HidIdx G) : (hidRead i).Calls marked 0 := by
  cases i <;> simp only [hidRead]
  · exact read_calls0 (by simp [marked])
  · split
    · exact read_calls0 (by simp [marked])
    · exact Prog.Calls.pure _ _
  · exact Dealing.bind0 (read_calls0 (by simp [marked])) fun _ => Prog.Calls.pure _ _
  · exact read_calls0 (by simp [marked])
theorem hid0 (i : HidIdx G) (n : ℕ) : C (hid i) n := fun st => by
  show (hid i st).Calls marked n
  unfold hid
  split
  · exact Prog.Calls.pure _ _
  · exact (Prog.Calls.map (hidRead0 i)).mono (Nat.zero_le _)
theorem lWrite0 (z : Point G) (v : z.Ans) (n : ℕ) : C (lWrite z v) n := modify0 _ n
theorem ite {α : Type} {c : Prop} [Decidable c] {m m' : LM G α} {n : ℕ} (h : C m n) (h' : C m' n) :
    C (if c then m else m') n := by split <;> assumption
theorem forM0 {α : Type} (l : List α) (f : α → LM G Unit) (hf : ∀ x, C (f x) 0) : C (l.forM f) 0 := by
  induction l with
  | nil => exact pure' () 0
  | cons x xs ih => simpa using bind0 (hf x) fun _ => ih
theorem foldlM0 {α β : Type} (l : List α) (f : β → α → LM G β) (hf : ∀ b x, C (f b x) 0) (b : β) :
    C (l.foldlM f b) 0 := by
  induction l generalizing b with
  | nil => exact pure' b 0
  | cons x xs ih => simpa using bind0 (hf b x) fun b' => ih b'
/-- A read of the lazy game makes at most the one call of the point, if it is not its own. -/
theorem lRead_calls (z : Point G) : C (lRead z) (marked z).toNat := fun st => by
  show (lRead z st).Calls marked _
  unfold lRead
  split
  · split
    · exact Prog.Calls.pure _ _
    · exact Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
  · exact Prog.Calls.map (Prog.Calls.call _)
theorem lRead0 {z : Point G} (h : marked z = false) (n : ℕ) : C (lRead z) n :=
  mono (lRead_calls z) (by simp [h])
/-- The game's own steps, run in the lazy game, make no more marked calls than in the game. -/
theorem lRun_calls {α : Type} {p : O G α} {n : ℕ} (hp : p.Calls marked n) : C (lRun p) n := fun st => by
  unfold lRun
  refine (Prog.Calls.serve (o := marked) (o' := marked) (k := 1) ?_ hp st).mono (by simp)
  intro z st'
  cases z <;> first
    | exact Prog.Calls.pure _ _
    | exact (lRead_calls _ st').mono (by simp)
end LCalls

namespace LCalls


theorem sync0 (κ : Fin G.U) (n : ℕ) : C (sync (G := G) κ) n := modify0 _ n
theorem lAct_calls (κ : Fin G.U) (a : Rho × Mat) (l : Party G) (hl : l ∉ G.C) (x : Ask G) :
    C (lAct κ a l x) (3 * x.isGive.toNat) := by
  unfold lAct
  refine bind0 (sync0 κ 0) fun _ => bind0 (get0 0) fun st => ?_
  simpa using bind (lRun_calls (act_calls st.s κ l hl a x)) fun r => bind0 (modify0 _ 0) fun _ => pure' _ 0
theorem ensureLot0 (κ : Fin G.U) (A : Mat) (i : Party G) (b : Lot G) : C (ensureLot κ A i b) 0 := by
  unfold ensureLot; repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
theorem ensureMaster0 (κ : Fin G.U) (A : Mat) (i : Party G) : C (ensureMaster κ A i) 0 := by
  unfold ensureMaster; repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
  all_goals first | exact ensureLot0 _ _ _ _ | exact ensureLot0 _ _ _ _ _ | repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
theorem ensureRows0 (κ : Fin G.U) (i : Party G) : C (ensureRows κ i) 0 := by
  unfold ensureRows; repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
theorem ensureAllRows0 (κ : Fin G.U) : C (ensureAllRows (G := G) κ) 0 := by
  unfold ensureAllRows; repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
  all_goals first | exact ensureRows0 _ _ | exact ensureRows0 _ _ _ | repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
theorem ensurePlaces0 (κ : Fin G.U) (a : Rho × Mat) (π : Plan G) (w : Fin G.K ⊕ Fin G.V) :
    C (ensurePlaces κ a π w) 0 := by
  unfold ensurePlaces; repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
  all_goals first | exact ensureLot0 _ _ _ _ | exact ensureLot0 _ _ _ _ _ | repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
theorem ensureWhole0 (κ : Fin G.U) (a : Rho × Mat) (π : Plan G) (w : Fin G.K ⊕ Fin G.V) :
    C (ensureWhole κ a π w) 0 := by
  unfold ensureWhole; repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
  all_goals first | exact ensureLot0 _ _ _ _ | exact ensureLot0 _ _ _ _ _ | exact ensurePlaces0 _ _ _ _ | exact ensurePlaces0 _ _ _ _ _ | repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
theorem ensureKeysAll0 (κ : Fin G.U) (a : Rho × Mat) : C (ensureKeysAll (G := G) κ a) 0 := by
  unfold ensureKeysAll; repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
  all_goals first | exact ensureWhole0 _ _ _ _ | exact ensureWhole0 _ _ _ _ _ | repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
theorem ensureNoncesAll0 (κ : Fin G.U) (a : Rho × Mat) : C (ensureNoncesAll (G := G) κ a) 0 := by
  unfold ensureNoncesAll; repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
  all_goals first | exact ensureLot0 _ _ _ _ | exact ensureLot0 _ _ _ _ _ | exact ensurePlaces0 _ _ _ _ | exact ensurePlaces0 _ _ _ _ _ | repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
theorem ensureSession0 (κ : Fin G.U) : C (ensureSession (G := G) κ) 0 := by
  unfold ensureSession; repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
  all_goals first | exact ensureAllRows0 _ | exact ensureAllRows0 _ _ | exact sync0 _ _ | exact sync0 _ _ _ | repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
theorem showSpare0 (κ : Fin G.U) (a : Rho × Mat) (i : Party G) (b : Lot G) (acc : Party G → Lot G → Option (Pair × Op × Op)) :
    C (showSpare κ a i b acc) 0 := by
  unfold showSpare; repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
  all_goals first | exact ensureLot0 _ _ _ _ | exact ensureLot0 _ _ _ _ _ | repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
theorem drawHolding0 : C (drawHolding (G := G)) 0 := by
  unfold drawHolding; repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
theorem drawSent0 (κ : Fin G.U) (l : Party G) (hl : l ∉ G.C) : C (drawSent κ l) 0 := by
  unfold drawSent; repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
  all_goals first | exact drawHolding0 | exact drawHolding0 _ | repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
end LCalls

namespace LCalls
theorem lazyAct_calls (κ : Fin G.U) (a : Rho × Mat) (l : Party G) (hl : l ∉ G.C) (x : Ask G) :
    C (lazyAct κ a l x) (3 * x.isGive.toNat) := by
  cases x with
  | deal =>
    simp only [lazyAct, Ask.isGive, Bool.toNat_false, mul_zero]
    refine bind0 (get0 0) fun st => ite (pure' _ _) ?_
    exact bind0 (drawSent0 κ l hl) fun _ => bind0 (modify0 _ 0) fun _ => pure' _ _
  | take i =>
    simp only [lazyAct, Ask.isGive, Bool.toNat_false, mul_zero]
    refine bind0 (get0 0) fun st => ite ?_ ?_
    · simpa [Ask.isGive] using lAct_calls κ a l hl (.take i)
    · repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
  | spares =>
    simp only [lazyAct, Ask.isGive, Bool.toNat_false, mul_zero]
    refine bind0 (ensureSession0 κ) fun _ => ?_
    repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
    all_goals first | exact showSpare0 _ _ _ _ _ | exact showSpare0 _ _ _ _ _ _ | repeat (first | exact pure' _ _ | exact get0 _ | exact modify0 _ _ | exact lift_sample _ _ | exact hid0 _ _ | exact lWrite0 _ _ _ | exact lRead0 (by simp [marked, *]) _ | apply bind0 | apply ite | apply forM0 | apply foldlM0 | split | intro _)
  | openKeys =>
    simp only [lazyAct, Ask.isGive, Bool.toNat_false, mul_zero]
    exact bind0 (ensureSession0 κ) fun _ => bind0 (ensureKeysAll0 κ a) fun _ => by
      simpa [Ask.isGive] using lAct_calls κ a l hl .openKeys
  | key k ops =>
    simp only [lazyAct, Ask.isGive, Bool.toNat_false, mul_zero]
    exact bind0 (ensureSession0 κ) fun _ => bind0 (ensureKeysAll0 κ a) fun _ => by
      simpa [Ask.isGive] using lAct_calls κ a l hl (.key k ops)
  | openMasters =>
    simp only [lazyAct, Ask.isGive, Bool.toNat_false, mul_zero]
    refine bind0 (ensureSession0 κ) fun _ => bind0 (ensureKeysAll0 κ a) fun _ => bind0 (ensureNoncesAll0 κ a) fun _ =>
      bind0 (get0 0) fun st => ?_
    have hA : C (lAct κ a l .openMasters) 0 := by simpa [Ask.isGive] using lAct_calls κ a l hl .openMasters
    have hA' : C (lAct κ a l .openMasters >>= fun r => pure r) 0 := by simpa using hA
    split
    · split
      · exact bind0 (forM0 _ _ fun i => ite (ensureMaster0 _ _ _) (pure' _ _)) fun _ => hA
      · first | exact bind0 (pure' _ _) fun _ => hA | exact hA | (unfold lAct at hA; simpa [sync] using hA)
    · first | exact bind0 (pure' _ _) fun _ => hA | exact hA | (unfold lAct at hA; simpa [sync] using hA)
  | table e ex =>
    simp only [lazyAct, Ask.isGive, Bool.toNat_false, mul_zero]
    exact bind0 (ensureSession0 κ) fun _ => bind0 (ensureKeysAll0 κ a) fun _ => bind0 (ensureNoncesAll0 κ a) fun _ => by
      simpa [Ask.isGive] using lAct_calls κ a l hl (.table e ex)
  | columns j =>
    simp only [lazyAct, Ask.isGive, Bool.toNat_false, mul_zero]
    exact bind0 (ensureSession0 κ) fun _ => by simpa [Ask.isGive] using lAct_calls κ a l hl (.columns j)
  | decode ss vs =>
    simp only [lazyAct, Ask.isGive, Bool.toNat_false, mul_zero]
    exact bind0 (ensureSession0 κ) fun _ => by simpa [Ask.isGive] using lAct_calls κ a l hl (.decode ss vs)
  | notarize v M =>
    simp only [lazyAct, Ask.isGive, Bool.toNat_false, mul_zero]
    exact bind0 (ensureSession0 κ) fun _ => by simpa [Ask.isGive] using lAct_calls κ a l hl (.notarize v M)
  | finalize v M φ ls cs =>
    simp only [lazyAct, Ask.isGive, Bool.toNat_false, mul_zero]
    exact bind0 (ensureSession0 κ) fun _ => bind0 (ensureKeysAll0 κ a) fun _ => bind0 (ensureNoncesAll0 κ a)
      fun _ => by simpa [Ask.isGive] using lAct_calls κ a l hl (.finalize v M φ ls cs)
  | give i => simpa [lazyAct] using lAct_calls κ a l hl (.give i)
  | echoDeal d => simpa [lazyAct] using lAct_calls κ a l hl (.echoDeal d)
  | echoPlan π => simpa [lazyAct] using lAct_calls κ a l hl (.echoPlan π)
  | vouch k => simpa [lazyAct] using lAct_calls κ a l hl (.vouch k)

/-- The lazy game's host makes at most three marked calls for a move that the bound counts, and none for another. -/
theorem lHost_calls (a : Rho × Mat) (sk : Party G → G.Γ.SK) (x : Move G) (st : LState G) :
    (lHost a sk x st).Calls marked (3 * (Move.isDealing x).toNat) := by
  cases x with
  | call z =>
    have hb := call_bound (G := G) z
    cases z <;> simp only [lHost] <;> first
      | exact Prog.Calls.pure _ _
      | exact Prog.Calls.ite (Prog.Calls.map ((lRead_calls _ st).mono (by simpa [bmarked] using hb)))
          (Prog.Calls.pure _ _)
      | exact Prog.Calls.map ((lRead_calls _ st).mono (by simpa [bmarked] using hb))
  | submit κ i sub => exact Prog.Calls.pure _ _
  | ask κ l x =>
    simp only [lHost]
    split
    · exact Prog.Calls.pure _ _
    · rename_i hl
      refine (lazyAct_calls κ a l hl x st).mono ?_
      cases x <;> simp [Ask.isGive, Move.isDealing]
  | sign i m =>
    simp only [lHost]
    refine Prog.Calls.ite (Prog.Calls.map ?_) (Prog.Calls.pure _ _)
    exact (via_h_calls0 (G.Γ.sign (sk i) m)).mono (Nat.zero_le _)
end LCalls

namespace LCalls
theorem lHostT_calls (a : Rho × Mat) (sk : Party G → G.Γ.SK) (x : Move G) (st : LState G × Trace G) :
    (lHostT a sk x st).Calls marked (3 * (Move.isDealing x).toNat) :=
  Prog.Calls.map (lHost_calls a sk x st.1)

/-- The lazy run, as the chance of an event reads it. -/
def lazyRun (𝒜 : Adversary G) : O G (LEndingT G) := do lPlayT (← sample (unif (Rho × Mat))) 𝒜

/-- **The lazy run makes at most `3Q` marked calls.** -/
theorem lazy_calls (𝒜 : Adversary G) (Q : ℕ) (hQ : ∀ i, (𝒜 i).Calls Move.isDealing Q) :
    (lazyRun 𝒜).Calls marked (3 * Q) := by
  unfold lazyRun lPlayT
  refine Prog.Calls.sample_bind fun a => ?_
  refine Prog.Calls.bind_le (a := 0) (b := 3 * Q) (each0 fun _ => via_h_calls0 _) (fun k => ?_) (by simp)
  refine Prog.Calls.bind_le (a := 3 * Q) (b := 0) ?_ (fun r => Dealing.bind0 (passes_calls _ _ _) fun _ => Prog.Calls.pure _ _)
    (by simp)
  have hs := Prog.Calls.serve (o := Move.isDealing) (o' := marked) (k := 3) (h := lHostT a fun i => (k i).2)
    (fun x s => lHostT_calls a _ x s) (hQ (a, fun i => (k i).1)) ((LState.empty, []) : LState G × Trace G)
  simpa using hs
end LCalls


/-! ## The invariant of the lazy run -/
/-- **The invariant.** An honest party echoed a deal only with each counted dealer found good, and a corrupt dealer found
good at an honest party dealt it what it holds under a header digest, weights and root that the table records, and its
test passed (`Took`). It reads the processes of the preparation's state alone. -/
structure LJ (st : LState G) (T : Table G) : Prop where
  echo : ∀ κ j d, j ∉ G.C → (st.s.proc κ j).deal = some d →
    ∀ i ∈ d.counted, ∃ h, (st.s.proc κ j).got i = some (d.hd i, d.cm i, h, true)
  corrupt : ∀ κ j b hd cm h, j ∉ G.C → b ∈ G.C → (st.s.proc κ j).got b = some (hd, cm, h, true) → Took T κ b j hd cm h

namespace LJ
theorem grows {st : LState G} {T T' : Table G} (h : LJ st T) (hg : TabGrows T T') : LJ st T' :=
  ⟨h.echo, fun κ j b hd cm hh hj hb e => (h.corrupt κ j b hd cm hh hj hb e).grows hg⟩
theorem congr {st st' : LState G} {T : Table G} (h : LJ st T) (hp : st'.s.proc = st.s.proc) : LJ st' T := by
  refine ⟨?_, ?_⟩
  · rw [hp]; exact h.echo
  · rw [hp]; exact h.corrupt
end LJ

/-- A property of the lazy state and the table that every run of a program keeps. -/
def LPres (P : LState G → Table G → Prop) {α : Type} (m : LM G α) : Prop :=
  ∀ st T, P st T → ∀ r ∈ (lawWith (ro Point.law) (m.run st) T).support, P r.1.2 r.2

namespace LPres
variable {P : LState G → Table G → Prop}
theorem pure' {α : Type} (x : α) : LPres P (pure x : LM G α) := by
  intro st T h r hr
  have : r = ((x, st), T) := mem_lawWith_pure.1 hr
  subst this; exact h
theorem bind {α β : Type} {m : LM G α} {f : α → LM G β} (hm : LPres P m) (hf : ∀ x, LPres P (f x)) :
    LPres P (m >>= f) := by
  intro st T h r hr
  have hr' : r ∈ (lawWith (ro Point.law) ((m.run st) >>= fun p => (f p.1).run p.2) T).support := hr
  rw [mem_lawWith_seq] at hr'
  obtain ⟨x, hx, hr'⟩ := hr'
  exact hf x.1.1 x.1.2 x.2 (hm st T h x hx) r hr'
theorem get' : LPres P (get : LM G (LState G)) := by
  intro st T h r hr
  have : r = ((st, st), T) := mem_lawWith_pure.1 hr
  subst this; exact h
theorem modify' {f : LState G → LState G} (hf : ∀ st T, P st T → P (f st) T) : LPres P (modify f : LM G Unit) := by
  intro st T h r hr
  have : r = (((), f st), T) := mem_lawWith_pure.1 hr
  subst this; exact hf st T h
theorem ite {α : Type} {c : Prop} [Decidable c] {m m' : LM G α} (h : LPres P m) (h' : LPres P m') :
    LPres P (if c then m else m') := by split <;> assumption
theorem lift_sample {α : Type} (p : PMF α) : LPres P (StateT.lift (sample p) : LM G α) := by
  intro st T h r hr
  have hr' : r ∈ (lawWith (ro Point.law) (sample p >>= fun a => pure (a, st)) T).support := hr
  rw [mem_lawWith_seq] at hr'
  obtain ⟨x, hx, hr'⟩ := hr'
  rw [mem_lawWith_sample] at hx
  have : r = ((x.1, st), x.2) := mem_lawWith_pure.1 hr'
  subst this; rw [hx.2]; exact h
theorem forM' {α : Type} (l : List α) (f : α → LM G Unit) (hf : ∀ x, LPres P (f x)) : LPres P (l.forM f) := by
  induction l with
  | nil => exact pure' ()
  | cons x xs ih => simpa using bind (hf x) fun _ => ih
theorem foldlM' {α β : Type} (l : List α) (f : β → α → LM G β) (hf : ∀ b x, LPres P (f b x)) (b : β) :
    LPres P (l.foldlM f b) := by
  induction l generalizing b with
  | nil => exact pure' b
  | cons x xs ih => simpa using bind (hf b x) fun b' => ih b'
/-- A modification that keeps the processes keeps the invariant. -/
theorem modify_keep {f : LState G → LState G} (hs : ∀ st, (f st).s.proc = st.s.proc) : LPres LJ (modify f : LM G Unit) :=
  modify' fun st T h => h.congr (hs st)
theorem lWrite' (z : Point G) (v : z.Ans) : LPres LJ (lWrite z v) := modify_keep fun _ => rfl
/-- A program whose runs keep the state and grow the table keeps the invariant. -/
theorem of_still {α : Type} {m : LM G α}
    (h : ∀ st T, ∀ r ∈ (lawWith (ro Point.law) (m.run st) T).support, r.1.2.s.proc = st.s.proc ∧ TabGrows T r.2) :
    LPres LJ m := fun st T hj r hr => by
  obtain ⟨e1, e2⟩ := h st T r hr
  exact (hj.grows e2).congr e1
theorem lRead' (z : Point G) : LPres LJ (lRead z) := by
  refine of_still fun st T r hr => ?_
  have hr' : r ∈ (lawWith (ro Point.law) (lRead z st) T).support := hr
  unfold lRead at hr'
  split at hr'
  · split at hr'
    · have := mem_lawWith_pure.1 hr'; subst this; exact ⟨rfl, grows_refl T⟩
    · rw [mem_lawWith_seq] at hr'
      obtain ⟨x, hx, hr'⟩ := hr'
      rw [mem_lawWith_sample] at hx
      have := mem_lawWith_pure.1 hr'; subst this
      rw [hx.2]; exact ⟨rfl, grows_refl T⟩
  · rw [mem_lawWith_map] at hr'
    obtain ⟨x, hx, e⟩ := hr'
    subst e
    rw [read, lawWith_call] at hx
    exact ⟨rfl, ro_grows z T x hx⟩
theorem hid' (i : HidIdx G) : LPres LJ (hid i) := by
  refine of_still fun st T r hr => ?_
  have hr' : r ∈ (lawWith (ro Point.law) (hid i st) T).support := hr
  unfold hid at hr'
  split at hr'
  · have := mem_lawWith_pure.1 hr'; subst this; exact ⟨rfl, grows_refl T⟩
  · rw [mem_lawWith_map] at hr'
    obtain ⟨x, hx, e⟩ := hr'
    subst e
    exact ⟨rfl, lawWith_ro_grows _ T x hx⟩
/-- Bringing the records up to date keeps the invariant: it changes honest dealers' holdings alone. -/
theorem sync' (κ : Fin G.U) : LPres LJ (sync (G := G) κ) := by
  unfold sync
  refine modify' fun st T h => ⟨fun κ' j d hj hd i hi => ?_, fun κ' j b hd cm hh hj hb e => ?_⟩
  · by_cases e1 : κ' = κ
    · subst e1
      simp only [update_self] at hd ⊢
      obtain ⟨h0, e0⟩ := h.echo κ' j d hj hd i hi
      by_cases hiC : i ∈ G.C
      · exact ⟨h0, by simp [hiC, e0]⟩
      · exact ⟨holdingAt κ' st i j, by simp [hiC, e0]⟩
    · simp only [update_of_ne e1] at hd ⊢
      exact h.echo κ' j d hj hd i hi
  · by_cases e1 : κ' = κ
    · subst e1
      simp only [update_self, hb, not_true_eq_false, if_false] at e
      exact h.corrupt κ' j b hd cm hh hj hb e
    · simp only [update_of_ne e1] at e
      exact h.corrupt κ' j b hd cm hh hj hb e

/-- A property kept by every run from one state. -/
def At (P : LState G → Table G → Prop) (s0 : LState G) {α : Type} (m : LM G α) : Prop :=
  ∀ T, P s0 T → ∀ r ∈ (lawWith (ro Point.law) (m.run s0) T).support, P r.1.2 r.2
theorem bind_get {α : Type} {k : LState G → LM G α} (hk : ∀ s0, At P s0 (k s0)) : LPres P (get >>= k) := by
  intro st T h r hr
  have hr' : r ∈ (lawWith (ro Point.law) ((k st).run st) T).support := hr
  exact hk st T h r hr'
theorem At.of {s0 : LState G} {α : Type} {m : LM G α} (h : LPres P m) : At P s0 m := fun T hs r hr => h s0 T hs r hr
theorem At.modify_bind {s0 : LState G} {α : Type} {f : LState G → LState G} {k : Unit → LM G α}
    (hk : ∀ T, P s0 T → ∀ r ∈ (lawWith (ro Point.law) ((k ()).run (f s0)) T).support, P r.1.2 r.2) :
    At P s0 ((modify f : LM G Unit) >>= k) := by
  intro T h r hr
  have hr' : r ∈ (lawWith (ro Point.law) ((k ()).run (f s0)) T).support := hr
  exact hk T h r hr'

theorem ensureLot' (κ : Fin G.U) (A : Mat) (i : Party G) (b : Lot G) : LPres LJ (ensureLot κ A i b) := by
  unfold ensureLot; repeat (first | with_reducible exact pure' _ | with_reducible exact get' | with_reducible exact hid' _ | with_reducible exact lift_sample _ | with_reducible exact lWrite' _ _ | with_reducible exact lRead' _ | with_reducible exact sync' _ | with_reducible exact modify_keep (fun _ => rfl) | with_reducible exact ensureLot' _ _ _ _ | with_reducible exact ensurePlaces' _ _ _ _ | with_reducible exact ensureWhole' _ _ _ _ | with_reducible exact ensureMaster' _ _ _ | with_reducible exact ensureRows' _ _ | with_reducible exact ensureAllRows' _ | with_reducible exact showSpare' _ _ _ _ _ | with_reducible exact drawHolding' | with_reducible apply bind | with_reducible apply ite | with_reducible apply forM' | with_reducible apply foldlM' | split | intro _)
theorem ensureMaster' (κ : Fin G.U) (A : Mat) (i : Party G) : LPres LJ (ensureMaster κ A i) := by
  unfold ensureMaster; repeat (first | with_reducible exact pure' _ | with_reducible exact get' | with_reducible exact hid' _ | with_reducible exact lift_sample _ | with_reducible exact lWrite' _ _ | with_reducible exact lRead' _ | with_reducible exact sync' _ | with_reducible exact modify_keep (fun _ => rfl) | with_reducible exact ensureLot' _ _ _ _ | with_reducible exact ensurePlaces' _ _ _ _ | with_reducible exact ensureWhole' _ _ _ _ | with_reducible exact ensureMaster' _ _ _ | with_reducible exact ensureRows' _ _ | with_reducible exact ensureAllRows' _ | with_reducible exact showSpare' _ _ _ _ _ | with_reducible exact drawHolding' | with_reducible apply bind | with_reducible apply ite | with_reducible apply forM' | with_reducible apply foldlM' | split | intro _)
theorem ensurePlaces' (κ : Fin G.U) (a : Rho × Mat) (π : Plan G) (w : Fin G.K ⊕ Fin G.V) :
    LPres LJ (ensurePlaces κ a π w) := by
  unfold ensurePlaces; repeat (first | with_reducible exact pure' _ | with_reducible exact get' | with_reducible exact hid' _ | with_reducible exact lift_sample _ | with_reducible exact lWrite' _ _ | with_reducible exact lRead' _ | with_reducible exact sync' _ | with_reducible exact modify_keep (fun _ => rfl) | with_reducible exact ensureLot' _ _ _ _ | with_reducible exact ensurePlaces' _ _ _ _ | with_reducible exact ensureWhole' _ _ _ _ | with_reducible exact ensureMaster' _ _ _ | with_reducible exact ensureRows' _ _ | with_reducible exact ensureAllRows' _ | with_reducible exact showSpare' _ _ _ _ _ | with_reducible exact drawHolding' | with_reducible apply bind | with_reducible apply ite | with_reducible apply forM' | with_reducible apply foldlM' | split | intro _)
theorem ensureWhole' (κ : Fin G.U) (a : Rho × Mat) (π : Plan G) (w : Fin G.K ⊕ Fin G.V) :
    LPres LJ (ensureWhole κ a π w) := by
  unfold ensureWhole; repeat (first | with_reducible exact pure' _ | with_reducible exact get' | with_reducible exact hid' _ | with_reducible exact lift_sample _ | with_reducible exact lWrite' _ _ | with_reducible exact lRead' _ | with_reducible exact sync' _ | with_reducible exact modify_keep (fun _ => rfl) | with_reducible exact ensureLot' _ _ _ _ | with_reducible exact ensurePlaces' _ _ _ _ | with_reducible exact ensureWhole' _ _ _ _ | with_reducible exact ensureMaster' _ _ _ | with_reducible exact ensureRows' _ _ | with_reducible exact ensureAllRows' _ | with_reducible exact showSpare' _ _ _ _ _ | with_reducible exact drawHolding' | with_reducible apply bind | with_reducible apply ite | with_reducible apply forM' | with_reducible apply foldlM' | split | intro _)
theorem ensureKeysAll' (κ : Fin G.U) (a : Rho × Mat) : LPres LJ (ensureKeysAll (G := G) κ a) := by
  unfold ensureKeysAll; repeat (first | with_reducible exact pure' _ | with_reducible exact get' | with_reducible exact hid' _ | with_reducible exact lift_sample _ | with_reducible exact lWrite' _ _ | with_reducible exact lRead' _ | with_reducible exact sync' _ | with_reducible exact modify_keep (fun _ => rfl) | with_reducible exact ensureLot' _ _ _ _ | with_reducible exact ensurePlaces' _ _ _ _ | with_reducible exact ensureWhole' _ _ _ _ | with_reducible exact ensureMaster' _ _ _ | with_reducible exact ensureRows' _ _ | with_reducible exact ensureAllRows' _ | with_reducible exact showSpare' _ _ _ _ _ | with_reducible exact drawHolding' | with_reducible apply bind | with_reducible apply ite | with_reducible apply forM' | with_reducible apply foldlM' | split | intro _)
theorem ensureNoncesAll' (κ : Fin G.U) (a : Rho × Mat) : LPres LJ (ensureNoncesAll (G := G) κ a) := by
  unfold ensureNoncesAll; repeat (first | with_reducible exact pure' _ | with_reducible exact get' | with_reducible exact hid' _ | with_reducible exact lift_sample _ | with_reducible exact lWrite' _ _ | with_reducible exact lRead' _ | with_reducible exact sync' _ | with_reducible exact modify_keep (fun _ => rfl) | with_reducible exact ensureLot' _ _ _ _ | with_reducible exact ensurePlaces' _ _ _ _ | with_reducible exact ensureWhole' _ _ _ _ | with_reducible exact ensureMaster' _ _ _ | with_reducible exact ensureRows' _ _ | with_reducible exact ensureAllRows' _ | with_reducible exact showSpare' _ _ _ _ _ | with_reducible exact drawHolding' | with_reducible apply bind | with_reducible apply ite | with_reducible apply forM' | with_reducible apply foldlM' | split | intro _)
theorem ensureRows' (κ : Fin G.U) (i : Party G) : LPres LJ (ensureRows κ i) := by
  unfold ensureRows; repeat (first | with_reducible exact pure' _ | with_reducible exact get' | with_reducible exact hid' _ | with_reducible exact lift_sample _ | with_reducible exact lWrite' _ _ | with_reducible exact lRead' _ | with_reducible exact sync' _ | with_reducible exact modify_keep (fun _ => rfl) | with_reducible exact ensureLot' _ _ _ _ | with_reducible exact ensurePlaces' _ _ _ _ | with_reducible exact ensureWhole' _ _ _ _ | with_reducible exact ensureMaster' _ _ _ | with_reducible exact ensureRows' _ _ | with_reducible exact ensureAllRows' _ | with_reducible exact showSpare' _ _ _ _ _ | with_reducible exact drawHolding' | with_reducible apply bind | with_reducible apply ite | with_reducible apply forM' | with_reducible apply foldlM' | split | intro _)
theorem ensureAllRows' (κ : Fin G.U) : LPres LJ (ensureAllRows (G := G) κ) := by
  unfold ensureAllRows; repeat (first | with_reducible exact pure' _ | with_reducible exact get' | with_reducible exact hid' _ | with_reducible exact lift_sample _ | with_reducible exact lWrite' _ _ | with_reducible exact lRead' _ | with_reducible exact sync' _ | with_reducible exact modify_keep (fun _ => rfl) | with_reducible exact ensureLot' _ _ _ _ | with_reducible exact ensurePlaces' _ _ _ _ | with_reducible exact ensureWhole' _ _ _ _ | with_reducible exact ensureMaster' _ _ _ | with_reducible exact ensureRows' _ _ | with_reducible exact ensureAllRows' _ | with_reducible exact showSpare' _ _ _ _ _ | with_reducible exact drawHolding' | with_reducible apply bind | with_reducible apply ite | with_reducible apply forM' | with_reducible apply foldlM' | split | intro _)
theorem ensureSession' (κ : Fin G.U) : LPres LJ (ensureSession (G := G) κ) := by
  unfold ensureSession; repeat (first | with_reducible exact pure' _ | with_reducible exact get' | with_reducible exact hid' _ | with_reducible exact lift_sample _ | with_reducible exact lWrite' _ _ | with_reducible exact lRead' _ | with_reducible exact sync' _ | with_reducible exact modify_keep (fun _ => rfl) | with_reducible exact ensureLot' _ _ _ _ | with_reducible exact ensurePlaces' _ _ _ _ | with_reducible exact ensureWhole' _ _ _ _ | with_reducible exact ensureMaster' _ _ _ | with_reducible exact ensureRows' _ _ | with_reducible exact ensureAllRows' _ | with_reducible exact showSpare' _ _ _ _ _ | with_reducible exact drawHolding' | with_reducible apply bind | with_reducible apply ite | with_reducible apply forM' | with_reducible apply foldlM' | split | intro _)
theorem showSpare' (κ : Fin G.U) (a : Rho × Mat) (i : Party G) (b : Lot G)
    (acc : Party G → Lot G → Option (Pair × Op × Op)) : LPres LJ (showSpare κ a i b acc) := by
  unfold showSpare; repeat (first | with_reducible exact pure' _ | with_reducible exact get' | with_reducible exact hid' _ | with_reducible exact lift_sample _ | with_reducible exact lWrite' _ _ | with_reducible exact lRead' _ | with_reducible exact sync' _ | with_reducible exact modify_keep (fun _ => rfl) | with_reducible exact ensureLot' _ _ _ _ | with_reducible exact ensurePlaces' _ _ _ _ | with_reducible exact ensureWhole' _ _ _ _ | with_reducible exact ensureMaster' _ _ _ | with_reducible exact ensureRows' _ _ | with_reducible exact ensureAllRows' _ | with_reducible exact showSpare' _ _ _ _ _ | with_reducible exact drawHolding' | with_reducible apply bind | with_reducible apply ite | with_reducible apply forM' | with_reducible apply foldlM' | split | intro _)
theorem drawHolding' : LPres LJ (drawHolding (G := G)) := by
  unfold drawHolding; repeat (first | with_reducible exact pure' _ | with_reducible exact get' | with_reducible exact hid' _ | with_reducible exact lift_sample _ | with_reducible exact lWrite' _ _ | with_reducible exact lRead' _ | with_reducible exact sync' _ | with_reducible exact modify_keep (fun _ => rfl) | with_reducible exact ensureLot' _ _ _ _ | with_reducible exact ensurePlaces' _ _ _ _ | with_reducible exact ensureWhole' _ _ _ _ | with_reducible exact ensureMaster' _ _ _ | with_reducible exact ensureRows' _ _ | with_reducible exact ensureAllRows' _ | with_reducible exact showSpare' _ _ _ _ _ | with_reducible exact drawHolding' | with_reducible apply bind | with_reducible apply ite | with_reducible apply forM' | with_reducible apply foldlM' | split | intro _)
theorem drawSent' (κ : Fin G.U) (l : Party G) : LPres LJ (drawSent κ l) := by
  unfold drawSent; repeat (first | with_reducible exact pure' _ | with_reducible exact get' | with_reducible exact hid' _ | with_reducible exact lift_sample _ | with_reducible exact lWrite' _ _ | with_reducible exact lRead' _ | with_reducible exact sync' _ | with_reducible exact modify_keep (fun _ => rfl) | with_reducible exact ensureLot' _ _ _ _ | with_reducible exact ensurePlaces' _ _ _ _ | with_reducible exact ensureWhole' _ _ _ _ | with_reducible exact ensureMaster' _ _ _ | with_reducible exact ensureRows' _ _ | with_reducible exact ensureAllRows' _ | with_reducible exact showSpare' _ _ _ _ _ | with_reducible exact drawHolding' | with_reducible apply bind | with_reducible apply ite | with_reducible apply forM' | with_reducible apply foldlM' | split | intro _)
end LPres

/-! ## The game's steps under the lazy game -/
/-- The game's own steps, run by the lazy game, keep its processes and only grow the table. -/
theorem lRun_keeps {α : Type} (p : O G α) (st : LState G) (T : Table G) :
    ∀ r ∈ (lawWith (ro Point.law) ((lRun p).run st) T).support, r.1.2.s = st.s ∧ TabGrows T r.2 := by
  intro r hr
  have hr' : r ∈ (lawWith (ro Point.law) (p.serve (fun z st => match z with
      | .coins κ i => pure (⟨fun _ => (0, 0), fun _ _ => 0, fun _ _ => 0, (0, 0), (st.rows κ i).getD fun _ _ _ => 0,
          fun _ => (0, 0), fun _ => (0, 0)⟩, st)
      | z => (lRead z).run st) st) T).support := hr
  refine lawWith_serve_inv (Inv := fun (u : LState G) (t : Table G) => u.s = st.s ∧ TabGrows T t) ?_ p
    ⟨rfl, grows_refl T⟩ r hr'
  intro z u t hu w hw
  cases z with
  | coins κ i =>
    have := mem_lawWith_pure.1 hw
    subst this; exact hu
  | _ =>
    all_goals
      have hw' : w ∈ (lawWith (ro Point.law) (lRead _ u) t).support := hw
      unfold lRead at hw'
      split at hw'
      · split at hw'
        · have := mem_lawWith_pure.1 hw'; subst this; exact hu
        · rw [mem_lawWith_seq] at hw'
          obtain ⟨x, hx, hw'⟩ := hw'
          rw [mem_lawWith_sample] at hx
          have := mem_lawWith_pure.1 hw'; subst this
          rw [hx.2]; exact hu
      · rw [mem_lawWith_map] at hw'
        obtain ⟨x, hx, e⟩ := hw'
        subst e
        rw [read, lawWith_call] at hx
        exact ⟨hu.1, grows_trans hu.2 (ro_grows _ t x hx)⟩

theorem lRun_leaves {α : Type} {P : α → Prop} {p : O G α} (hp : Leaves P p) (st : LState G) (T : Table G) :
    ∀ r ∈ (lawWith (ro Point.law) ((lRun p).run st) T).support, P r.1.1 := by
  have : ∀ (p : O G α), Leaves P p → ∀ st, Leaves (fun r : α × LState G => P r.1) ((lRun p).run st) := by
    intro p
    induction p with
    | ret a => intro hp st; exact hp
    | draw d k ih => intro hp st; exact fun b => ih b (hp b) st
    | ask x k ih =>
      intro hp st
      exact leaves_bind_any fun r => ih r.1 (hp r.1) r.2
  exact lawWith_leaves (this p hp st) T

/-- Calls that the lazy game answers from its own table or its state: its own points and the honest dealers' coins. -/
def ownOrCoins : Point G → Bool
  | .coins .. | .commit .. | .draw .. | .list .. => true
  | .root _ i l .. => decide (i ∉ G.C ∧ l ∉ G.C)
  | _ => false
/-- The lazy game's answer to a call of one of the game's steps. -/
def lHostOf (z : Point G) (st : LState G) : O G (z.Ans × LState G) := match z with
  | .coins κ i => pure (⟨fun _ => (0, 0), fun _ _ => 0, fun _ _ => 0, (0, 0), (st.rows κ i).getD fun _ _ _ => 0,
      fun _ => (0, 0), fun _ => (0, 0)⟩, st)
  | z => (lRead z).run st
theorem lRun_eq {α : Type} (p : O G α) (st : LState G) : (lRun p).run st = p.serve lHostOf st := rfl
theorem lHostOf_still {z : Point G} (hz : ownOrCoins z = false) (st : LState G) :
    lHostOf z st = (·, st) <$> read z := by
  cases z
  all_goals first
    | (simp [ownOrCoins] at hz; done)
    | (show lRead _ st = _; unfold lRead; rw [if_neg (by simp_all [Point.Own, ownOrCoins])]; try rfl)
/-- A step of the game that calls neither the lazy game's own points nor the coins runs in the lazy game as it is. -/
theorem lRun_still {α : Type} (p : O G α) (hp : p.Calls ownOrCoins 0) (st : LState G) :
    (lRun p).run st = (·, st) <$> p := by
  rw [lRun_eq]
  induction p with
  | ret a => rfl
  | draw d k ih =>
    show (Prog.draw d fun b => (k b).serve lHostOf st) = _
    simp only [fun b => ih b (hp b)]
    rfl
  | ask x k ih =>
    obtain ⟨hx, hk⟩ := hp
    have hx' : ownOrCoins x = false := by simpa using hx
    show (lHostOf x st).bind (fun r => (k r.1).serve lHostOf r.2) = _
    rw [lHostOf_still hx' st]
    show Prog.ask x (fun v => (k v).serve lHostOf st) = Prog.ask x (fun v => (·, st) <$> k v)
    exact congrArg _ (funext fun v => ih v ((hk v).mono (by simp)))

/-- The request `give` calls neither the lazy game's own points nor the coins. -/
theorem act_give_still (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (i : Party G) :
    (act s κ l a (.give i)).Calls ownOrCoins 0 := by
  rw [act.eq_3]
  split
  · split
    · rename_i sub _ hc
      refine Prog.Calls.bind_le (a := 0) (b := 0) (Prog.Calls.call_zero (by simp [ownOrCoins]) 0) (fun _ => ?_) (by simp)
      refine Prog.Calls.bind_le (a := 0) (b := 0) (Prog.Calls.call_zero (by simp [ownOrCoins]) 0) (fun _ => ?_) (by simp)
      refine Prog.Calls.bind_le (a := 0) (b := 0) ?_ (fun _ => Prog.Calls.pure _ _) (by simp)
      unfold rootOf
      refine Prog.Calls.bind_le (a := 0) (b := 0) (Prog.Calls.call_zero (by simp [ownOrCoins]) 0) (fun _ => ?_) (by simp)
      exact Prog.Calls.call_zero (by simp [ownOrCoins, hc.1]) 0
    · exact Prog.Calls.pure _ _
  · exact Prog.Calls.pure _ _

/-! ## The game's steps keep the invariant -/
/-- The state of `p` as the invariant reads it. -/
theorem hproc_put (s : State G) (κ : Fin G.U) (l : Party G) (p : Process G) (κ' : Fin G.U) (j : Party G) :
    (s.put κ l p).proc κ' j = if κ' = κ ∧ j = l then p else s.proc κ' j := by
  unfold State.put
  by_cases h1 : κ' = κ
  · subst h1
    by_cases h2 : j = l
    · subst h2; simp
    · simp [update_of_ne h2, h2]
  · simp [update_of_ne h1, h1]

theorem lj_keeps {st st1 : LState G} {T T1 : Table G} (h : LJ st T) (hg : TabGrows T T1) {s' : State G}
    (hk : Keeps st.s s') : LJ { st1 with s := s' } T1 := by
  have h1 := h.grows hg
  obtain ⟨hp⟩ := hk
  refine ⟨fun κ j d hj hd i hi => ?_, fun κ j b hd cm hh hj hb e => ?_⟩
  · rw [(hp κ j).1] at hd; rw [(hp κ j).2]; exact h1.echo κ j d hj hd i hi
  · rw [(hp κ j).2] at e
    exact h1.corrupt κ j b hd cm hh hj hb e

/-- An entry added at a dealer that an honest party had not taken keeps the invariant, if the table records what a good
entry of a corrupt dealer needs. -/
theorem lj_add_got {st : LState G} {T : Table G} (h : LJ st T) (κ : Fin G.U) (l i : Party G)
    (hnone : (st.s.proc κ l).got i = none) (e : (Dig × Scores G) × (Lot G → Dig) × Holding G × Bool)
    (h3 : i ∈ G.C → e.2.2.2 = true → Took T κ i l e.1 e.2.1 e.2.2.1) (st' : LState G)
    (hs : st'.s = st.s.put κ l { st.s.proc κ l with got := update (st.s.proc κ l).got i (some e) }) : LJ st' T := by
  refine ⟨fun κ' j d hj hd => ?_, fun κ' j b hd cm hh hj hb e' => ?_⟩
  · rw [hs, hproc_put] at hd ⊢
    split_ifs at hd ⊢ with hc
    · obtain ⟨rfl, rfl⟩ := hc
      intro i' hi'
      obtain ⟨h0, hh0⟩ := h.echo κ' j d hj hd i' hi'
      by_cases e2 : i' = i
      · subst e2; rw [hnone] at hh0; exact absurd hh0 (by simp)
      · exact ⟨h0, by simp [update_of_ne e2, hh0]⟩
    · exact h.echo κ' j d hj hd
  · rw [hs, hproc_put] at e'
    split_ifs at e' with hc
    · obtain ⟨rfl, rfl⟩ := hc
      by_cases e2 : b = i
      · subst e2
        simp only [update_self, Option.some.injEq] at e'
        subst e'
        exact h3 hb rfl
      · simp only [update_of_ne e2] at e'
        exact h.corrupt κ' j b hd cm hh hj hb e'
    · exact h.corrupt κ' j b hd cm hh hj hb e'

/-- **A request give keeps the invariant.** -/
theorem lj_give {st : LState G} {T : Table G} (h : LJ st T) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (i : Party G) :
    ∀ r ∈ (lawWith (ro Point.law) ((lRun (act st.s κ l a (.give i))).run st) T).support,
      LJ { r.1.2 with s := r.1.1.2 } r.2 := by
  intro r hr
  rw [lRun_still _ (act_give_still st.s κ l a i), mem_lawWith_map] at hr
  obtain ⟨x, hx, rfl⟩ := hr
  show LJ { st with s := x.1.2 } x.2
  rw [act.eq_3] at hx
  split at hx
  · rename_i sub hsub
    split at hx
    · rename_i hcond
      obtain ⟨hd, T1, h1, g1, hx⟩ := mem_read_bind hx
      obtain ⟨w, T2, h2, g2, hx⟩ := mem_read_bind hx
      rw [mem_lawWith_seq] at hx
      obtain ⟨r3, hr3, hx⟩ := hx
      unfold rootOf at hr3
      obtain ⟨salt, T4, h4, g4, hr3⟩ := mem_read_bind hr3
      rw [read, lawWith_call] at hr3
      have h5 : r3.2 (.root κ i l salt (sub.held l) (sub.masks l)) = some r3.1 := by
        rw [(mem_ro Point.law hr3).1, update_self]
      have g5 := ro_grows (.root κ i l salt (sub.held l) (sub.masks l)) T4 r3 hr3
      rw [mem_lawWith_pure] at hx
      subst hx
      refine lj_add_got (h.grows (grows_trans g1 (grows_trans g2 (grows_trans g4 g5)))) κ l i hcond.2 _
        (fun _ hgood => ?_) _ rfl
      simp only [decide_eq_true_eq] at hgood
      exact ⟨sub.bodies, (sub.listed, sub.extra), sub.roots, sub.masks l, (grows_trans g2 (grows_trans g4 g5)) _ _ h1,
        ⟨w, (grows_trans g4 g5) _ _ h2, hgood.2⟩, salt, h5.trans (congrArg some hgood.1)⟩
    · rw [mem_lawWith_pure] at hx
      subst hx
      exact h.congr rfl
  · rw [mem_lawWith_pure] at hx
    subst hx
    exact h.congr rfl

/-- A deal echoed with each counted dealer found good keeps the invariant. -/
theorem lj_set_deal {st : LState G} {T : Table G} (h : LJ st T) (κ : Fin G.U) (l : Party G) (d : Deal G)
    (hd : ∀ i ∈ d.counted, ∃ hh, (st.s.proc κ l).got i = some (d.hd i, d.cm i, hh, true)) :
    LJ { st with s := st.s.put κ l { st.s.proc κ l with deal := some d } } T := by
  refine ⟨fun κ' j d' hj hd' => ?_, fun κ' j b hd' cm hh hj hb e' => ?_⟩
  · simp only [hproc_put] at hd' ⊢
    split_ifs at hd' ⊢ with hc
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [Option.some.injEq] at hd'
      subst hd'
      exact hd
    · exact h.echo κ' j d' hj hd'
  · simp only [hproc_put] at e'
    split_ifs at e' with hc
    · obtain ⟨rfl, rfl⟩ := hc; exact h.corrupt κ' j b hd' cm hh hj hb e'
    · exact h.corrupt κ' j b hd' cm hh hj hb e'

/-- **A step of the game, run in the lazy game, keeps the invariant**, but a take of an honest dealer, which the lazy game
does itself. -/
theorem lj_act {st : LState G} {T : Table G} (h : LJ st T) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (x : Ask G)
    (hx : ∀ i, x = .take i → i ∈ G.C) :
    ∀ r ∈ (lawWith (ro Point.law) ((lRun (act st.s κ l a x)).run st) T).support, LJ { r.1.2 with s := r.1.1.2 } r.2 := by
  intro r hr
  obtain ⟨-, hg⟩ := lRun_keeps _ st T r hr
  have viaKeeps : Leaves (fun r' => Keeps st.s r'.2) (act st.s κ l a x) → LJ { r.1.2 with s := r.1.1.2 } r.2 :=
    fun hk => lj_keeps h hg (lRun_leaves hk st T r hr)
  cases x with
  | give i => exact lj_give h κ l a i r hr
  | take i =>
    have hi := hx i rfl
    refine viaKeeps ?_
    rw [act.eq_2]
    split
    · rename_i hc; exact absurd hi hc.1
    · exact keeps_refl _
  | echoDeal d =>
    rw [lRun_still _ (by rw [act.eq_4]; exact Prog.Calls.pure _ _), mem_lawWith_map] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    rw [act.eq_4, mem_lawWith_pure] at hy
    subst hy
    show LJ { st with s := _ } T
    split
    · rename_i hc; exact lj_set_deal h κ l d hc.2.2
    · exact h.congr rfl
  | deal => exact viaKeeps (act_keeps_deal _ _ _ _)
  | spares => exact viaKeeps (act_keeps_spares _ _ _ _)
  | echoPlan π => exact viaKeeps (act_keeps_echoPlan _ _ _ _ _)
  | openKeys => exact viaKeeps (act_keeps_openKeys _ _ _ _)
  | key k ops => exact viaKeeps (act_keeps_key _ _ _ _ _ _)
  | vouch k => exact viaKeeps (act_keeps_vouch _ _ _ _ _)
  | openMasters => exact viaKeeps (act_keeps_openMasters _ _ _ _)
  | table e => exact viaKeeps (act_keeps_table _ _ _ _ _ _)
  | columns j => exact viaKeeps (act_keeps_columns _ _ _ _ _)
  | decode ss vs => exact viaKeeps (act_keeps_decode _ _ _ _ _ _)
  | notarize v M => exact viaKeeps (act_keeps_notarize _ _ _ _ _ _)
  | finalize v M φ ls cs => exact viaKeeps (act_keeps_finalize _ _ _ _ _ _ _ _ _)

/-- **A step run by `lAct`** keeps the invariant. -/
theorem lAct_pres (κ : Fin G.U) (a : Rho × Mat) (l : Party G) (x : Ask G) (hx : ∀ i, x = .take i → i ∈ G.C) :
    LPres LJ (lAct κ a l x) := by
  unfold lAct
  refine LPres.bind (LPres.sync' κ) fun _ => ?_
  intro s0 T h r hr
  have hr' : r ∈ (lawWith (ro Point.law) ((lRun (act s0.s κ l a x)).run s0 >>= fun p =>
      ((modify fun st => { st with s := p.1.2 } : LM G Unit) >>= fun _ => pure p.1.1).run p.2) T).support := hr
  rw [mem_lawWith_seq] at hr'
  obtain ⟨y, hy, hr'⟩ := hr'
  have e : r = ((y.1.1.1, { y.1.2 with s := y.1.1.2 }), y.2) := mem_lawWith_pure.1 hr'
  subst e
  exact lj_act h κ l a x hx y hy

/-- **A step of an honest party in the lazy game keeps the invariant.** -/
theorem lazyAct_pres (κ : Fin G.U) (a : Rho × Mat) (l : Party G) (x : Ask G) : LPres LJ (lazyAct κ a l x) := by
  have noTake : ∀ y : Ask G, (∀ i, y ≠ .take i) → ∀ i, y = .take i → i ∈ G.C := fun y hy i e => absurd e (hy i)
  have lA : ∀ y : Ask G, (∀ i, y ≠ .take i) → LPres LJ (lAct κ a l y) := fun y hy => lAct_pres κ a l y (noTake y hy)
  cases x with
  | deal =>
    unfold lazyAct
    refine LPres.bind LPres.get' fun st => LPres.ite (LPres.pure' _) ?_
    exact LPres.bind (LPres.drawSent' κ l) fun snt => LPres.bind (LPres.modify_keep fun _ => rfl) fun _ => LPres.pure' _
  | take i =>
    unfold lazyAct
    refine LPres.bind_get fun s0 => ?_
    split
    · rename_i hi; exact LPres.At.of (lAct_pres κ a l (.take i) fun j e => by cases e; exact hi)
    · rename_i hi
      split
      · rename_i snt hsnt
        dsimp only
        split
        · rename_i hc
          refine LPres.At.modify_bind fun T h r hr => ?_
          have e := mem_lawWith_pure.1 hr
          subst e
          exact lj_add_got h κ l i hc.2 _ (fun hiC => absurd hiC hi) _ rfl
        · exact LPres.At.of (LPres.pure' _)
      · exact LPres.At.of (LPres.pure' _)
  | spares =>
    unfold lazyAct
    refine LPres.bind (LPres.ensureSession' κ) fun _ => LPres.bind LPres.get' fun st => ?_
    split
    · refine LPres.ite (LPres.bind (LPres.foldlM' _ _ (fun acc i => LPres.foldlM' _ _
        (fun acc b => LPres.ite (LPres.showSpare' _ _ _ _ _) (LPres.pure' _)) acc) _) fun _ => LPres.pure' _)
        (LPres.pure' _)
    · exact LPres.pure' _
  | openKeys =>
    exact LPres.bind (LPres.ensureSession' κ) fun _ => LPres.bind (LPres.ensureKeysAll' κ a) fun _ =>
      lA .openKeys fun _ => by simp
  | key k ops =>
    exact LPres.bind (LPres.ensureSession' κ) fun _ => LPres.bind (LPres.ensureKeysAll' κ a) fun _ =>
      lA (.key k ops) fun _ => by simp
  | openMasters =>
    refine LPres.bind (LPres.ensureSession' κ) fun _ => LPres.bind (LPres.ensureKeysAll' κ a) fun _ =>
      LPres.bind (LPres.ensureNoncesAll' κ a) fun _ => LPres.bind LPres.get' fun st => ?_
    have hA := lA .openMasters fun _ => by simp
    split
    · split
      · exact LPres.bind (LPres.forM' _ _ fun i => LPres.ite (LPres.ensureMaster' _ _ _) (LPres.pure' _)) fun _ => hA
      · first | exact LPres.bind (LPres.pure' _) fun _ => hA | exact hA
    · first | exact LPres.bind (LPres.pure' _) fun _ => hA | exact hA
  | table e ex =>
    exact LPres.bind (LPres.ensureSession' κ) fun _ => LPres.bind (LPres.ensureKeysAll' κ a) fun _ =>
      LPres.bind (LPres.ensureNoncesAll' κ a) fun _ => lA (.table e ex) fun _ => by simp
  | columns j => exact LPres.bind (LPres.ensureSession' κ) fun _ => lA (.columns j) fun _ => by simp
  | decode ss vs => exact LPres.bind (LPres.ensureSession' κ) fun _ => lA (.decode ss vs) fun _ => by simp
  | notarize v M => exact LPres.bind (LPres.ensureSession' κ) fun _ => lA (.notarize v M) fun _ => by simp
  | finalize v M φ ls cs =>
    exact LPres.bind (LPres.ensureSession' κ) fun _ => LPres.bind (LPres.ensureKeysAll' κ a) fun _ =>
      LPres.bind (LPres.ensureNoncesAll' κ a) fun _ => lA (.finalize v M φ ls cs) fun _ => by simp
  | give i => exact lA (.give i) fun _ => by simp
  | echoDeal d => exact lA (.echoDeal d) fun _ => by simp
  | echoPlan π => exact lA (.echoPlan π) fun _ => by simp
  | vouch k => exact lA (.vouch k) fun _ => by simp

/-! ## The invariant over the lazy run -/
theorem lHost_inv (a : Rho × Mat) (sk : Party G → G.Γ.SK) (x : Move G) (st : LState G) (T : Table G) (h : LJ st T) :
    ∀ r ∈ (lawWith (ro Point.law) (lHost a sk x st) T).support, LJ r.1.2 r.2 := by
  intro r hr
  cases x with
  | call z =>
    cases z <;> simp only [lHost] at hr
    all_goals first
      | (rw [mem_lawWith_pure] at hr; subst hr; exact h)
      | (split at hr
         · rw [mem_lawWith_map] at hr
           obtain ⟨y, hy, rfl⟩ := hr
           exact LPres.lRead' _ st T h y hy
         · rw [mem_lawWith_pure] at hr; subst hr; exact h)
      | (rw [mem_lawWith_map] at hr
         obtain ⟨y, hy, rfl⟩ := hr
         exact LPres.lRead' _ st T h y hy)
  | submit κ i sub =>
    simp only [lHost, mem_lawWith_pure] at hr
    subst hr
    split
    · exact h.congr rfl
    · exact h
  | ask κ l x =>
    simp only [lHost] at hr
    split at hr
    · rw [mem_lawWith_pure] at hr; subst hr; exact h
    · exact lazyAct_pres κ a l x st T h r hr
  | sign i m =>
    simp only [lHost] at hr
    split at hr
    · rw [mem_lawWith_map] at hr
      obtain ⟨y, hy, rfl⟩ := hr
      exact h.grows (lawWith_ro_grows _ T y hy)
    · rw [mem_lawWith_pure] at hr; subst hr; exact h

theorem lj_empty (T : Table G) : LJ (LState.empty : LState G) T := by
  refine ⟨fun κ j d _ h => ?_, fun κ j b hd cm h _ _ e => ?_⟩ <;> simp [LState.empty, State.empty, Process.empty] at *

/-- **At the end of each lazy run** the invariant holds between the last state and the final table. -/
theorem lazy_J (𝒜 : Adversary G) :
    ∀ r ∈ (lawWith (ro Point.law) (LCalls.lazyRun 𝒜) (fun _ => none)).support,
      LJ r.1.last r.2 ∧ r.1.toEnding.s = r.1.last.s := by
  intro r hr
  unfold LCalls.lazyRun at hr
  rw [mem_lawWith_seq] at hr
  obtain ⟨r0, -, hr⟩ := hr
  unfold lPlayT at hr
  rw [mem_lawWith_seq] at hr
  obtain ⟨r1, -, hr⟩ := hr
  rw [mem_lawWith_seq] at hr
  obtain ⟨r2, hr2, hr⟩ := hr
  rw [mem_lawWith_seq] at hr
  obtain ⟨r3, hr3, hr⟩ := hr
  rw [mem_lawWith_pure] at hr
  subst hr
  have hJ2 : LJ r2.1.2.1 r2.2 :=
    lawWith_serve_inv (Inv := fun (u : LState G × Trace G) t => LJ u.1 t)
      (fun x u t hu w hw => by
        rw [lHostT, mem_lawWith_map] at hw
        obtain ⟨y, hy, rfl⟩ := hw
        exact lHost_inv r0.1 _ x u.1 t hu y hy) _ (lj_empty _) r2 hr2
  exact ⟨hJ2.grows (lawWith_ro_grows _ _ r3 hr3), rfl⟩

/-- **False rows of a corrupt base dealer leave a bad or colliding table** at the end of a lazy run. -/
theorem lazy_falseRows (hG : G.Valid) (e : Ending G) (st : LState G) (hs : e.s = st.s) (T : Table G) (hJ : LJ st T)
    (hF : e.FalseRowsC) : Bad T ∨ Coll T := by
  obtain ⟨κ, l, d, -, b, hb, hbC, v, k, hfalse⟩ := hF
  rw [hs] at hfalse
  exact falseRows_corrupt hG hJ.echo hJ.corrupt hb hbC hfalse

/-- **False rows are rare in the lazy run** (`Proof.Bad.LazyRows`). -/
theorem lazyRows : LazyRows := by
  intro G fit 𝒜 Q hQ
  have hG : G.Valid := fit.1
  have hcalls : Law.Calls marked (LCalls.lazyRun 𝒜) (3 * Q) := (LCalls.lazy_calls 𝒜 Q hQ).law
  have hmean := mean_psi_le hG (3 * Q) (LCalls.lazyRun 𝒜) hcalls
  have key : lazy Point.law ((fun e : LEndingT G => e.toEnding.FalseRowsC) <$> LCalls.lazyRun 𝒜) (fun _ => none) True ≤
      ((3 * Q : ℕ) : ℝ≥0∞) * delta G (3 * Q) := by
    rw [← mean_ind_true (lazy Point.law ((fun e : LEndingT G => e.toEnding.FalseRowsC) <$> LCalls.lazyRun 𝒜)
      (fun _ => none)), lazy_eq_lawWith, mean_map]
    show mean (lawWith (ro Point.law) ((fun e : LEndingT G => e.toEnding.FalseRowsC) <$> LCalls.lazyRun 𝒜)
      (fun _ => none)) (fun a => ind a.1) ≤ _
    rw [mean_lawWith_map]
    refine le_trans (mean_mono _ fun r hr => ?_) hmean
    unfold Psi
    obtain ⟨hJ, hs⟩ := lazy_J 𝒜 r hr
    exact ind_mono fun hF => lazy_falseRows hG r.1.toEnding r.1.last hs r.2 hJ hF
  have hq : (Common.q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show Common.q ≠ 0 by decide)
  have h2q : (2 / (Common.q : ℝ≥0∞)) ≠ ⊤ := ENNReal.div_ne_top (by simp) hq
  have hfin : ((3 * Q : ℕ) : ℝ≥0∞) * delta G (3 * Q) ≠ ⊤ := by
    unfold delta
    refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
      (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top h2q), ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)⟩)
  unfold lazyChanceT
  refine (ENNReal.toReal_mono hfin key).trans (le_of_eq ?_)
  unfold delta
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top h2q))
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow]
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  push_cast
  ring

end Freshet.Dealing
