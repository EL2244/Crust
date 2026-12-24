import NistP.Kernel.Floors
import NistP.Kernel.For.Key
import NistP.Small.Check.Stub
namespace NistP.Kernel
open Isa.Kernel
open Isa Isa.Sym Flat

/-- Not trusted: the stubs return, and store constants from r10 and zeros from rax. -/
def toForget (p : Isa.Core.Program) : Trie Nat := (p.code.zipIdx.drop ((p.labels.find? (·.1.startsWith "stub_")).map (·.2)).get!).foldl (init := .nil) fun t (i, k) =>
  match i.mn, i.ops with
  | .s .ret, _ => t.set k 0
  | .s .repStosq, _ => t.set k 1
  | .s .mov, [_, .r 10 64] => t.set k 1024
  | _, _ => t

theorem ordered_rule {p : Isa.Core.Program} {g' g t n k l code ms D S H ps L bs K w u y} (hg : g' = g)
    (hc : Trie.ofList p.code = code) (hm : code.meanings = ms) (hw : Flat.wordsOf p.data = D) (hs : startB g = S) (_ : Hint (toForget p) H)
    (_ : Hint (stepsUntil (fun x => (slowB H .nil code ms D (light p.data g 64 8) Isa.Core.Instr.isLfence x).map (·.1)) (·.1.done) (S, (true, false), 0)) t)
    (_ : Hint (visitsB H code ms D (light p.data g 64 8) Isa.Core.Instr.isLfence t (S, (true, false), 0)) ps) (hl : ps.foldl (addB code ms D (light p.data g 1 0) Isa.Core.Instr.isLfence) .nil = L)
    (_ : Hint (findBlocks H L code ms D (light p.data g 64 8) Isa.Core.Instr.isLfence t (S, (true, false), 0)).1 bs) (hk : List.foldl (addBlock L) .nil bs = K) (h0 : g.mx.isNone = true)
    (_ : Hint (stepsUntil (stepC K H L code ms D (light p.data g 1 0) Isa.Core.Instr.isLfence) (fun _ => false) (((S, (true, false), 0), 0, []), 0)) n)
    (h : iter (stepC K H L code ms D (light p.data g 1 0) Isa.Core.Instr.isLfence) n (((S, (true, false), 0), 0, []), 0) = some w)
    (_ : Hint (stepsUntil (stepB H .nil code ms D (light p.data g 64 8) Isa.Core.Instr.isLfence) (·.1.1.calls.isEmpty) (w.1.1, 0, [])) k)
    (h8 : iter (stepB H .nil code ms D (light p.data g 64 8) Isa.Core.Instr.isLfence) k (w.1.1, 0, []) = some u)
    (h24 : iter (stepB H .nil code ms D (light p.data g 64 24) Isa.Core.Instr.isLfence) k (w.1.1, 0, []) = some u)
    (h40 : iter (stepB H .nil code ms D (light p.data g 64 40) Isa.Core.Instr.isLfence) k (w.1.1, 0, []) = some u)
    (h56 : iter (stepB H .nil code ms D (light p.data g 64 56) Isa.Core.Instr.isLfence) k (w.1.1, 0, []) = some u)
    (_ : Hint (stepsUntil (stepC K H L code ms D (light p.data g 1 0) Isa.Core.Instr.isLfence) (·.1.1.1.done) ((u.1, 0, []), 0)) l)
    (h' : iter (stepC K H L code ms D (light p.data g 1 0) Isa.Core.Instr.isLfence) l ((u.1, 0, []), 0) = some y) (hn : Nat.ble (y.2 + k + w.2) 100000000 = true) (hf : finalT g y.1.1.1 = true) :
    Small.Stub.ordered p g' = true := by
  subst hg
  simp only [Small.Stub.ordered, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨floor_rule hc hm hw hs hl hk h0 h h8 h' hn hf, floor_rule hc hm hw hs hl hk h0 h h24 h' hn hf, floor_rule hc hm hw hs hl hk h0 h h40 h' hn hf, floor_rule hc hm hw hs hl hk h0 h h56 h' hn hf⟩

open Lean Meta in
/-- The rule is taken at once: compiled code would run four times to tell the cost. -/
initialize handlers.modify (·.insert ``Small.Stub.ordered fun prove g _ => do
  for h in ← withReducible <| g.applyConst ``ordered_rule { newGoals := .all } do
    if ← isProp (← h.getType) then prove h
  return true)

open Lean Meta in
/-- The table of the data of the machine is made once (Small/X86/StubWords). -/
initialize handlers.modify (·.insert ``Flat.wordsOf fun _ g _ => do
  let h := `NistP.Small.X86.words_eq
  unless (← getEnv).contains h do return false
  let some (_, e, v) := (← instantiateMVars (← g.getType)).eq? | return false
  let some (_, e', w) := (← getConstInfo h).type.eq? | return false
  unless v.isMVar && (← isDefEq e.appArg! e'.appArg!) do return false
  v.mvarId!.assign w
  g.assign (← mkExpectedTypeHint (mkConst h) (← mkEq e w))
  return true)

/-- Not trusted: `reached` from several entries. -/
def reachedFrom (p : Isa.Core.Program) (l : List Nat) : Nat := (Isa.Core.reachFrom p.code.toArray l (.replicate p.code.length false)).foldr (fun b m => 2 * m + b.toNat) 1

def closedStep (T : Trie Isa.Core.Instr) (M k : Nat) : Option Nat := bif (T.get k).all (closedAt M k) then Flat.force (k + 1) some else none

theorem closed_all {T M} : ∀ {n k m}, iter (closedStep T M) n k = some m → ∀ i, k ≤ i → i < k + n → (T.get i).all (closedAt M i) = true
  | 0, _, _, _, _, _, _ => by omega
  | n + 1, k, m, h, i, a, b => by
    simp only [iter, closedStep, Flat.force_eq] at h
    cases c : (T.get k).all (closedAt M k) <;> rw [c] at h
    · cases h
    · exact if e : i = k then e ▸ c else closed_all h i (by omega) (by omega)

/-- What all stubs reach is gone through once. -/
theorem orders_of {p : Isa.Core.Program} {name g T M n} (t : T = Trie.ofList p.code) (c : iter (closedStep T M) n 0 = some n ∧ (T.get n).isNone = true) (o : Small.Stub.ordered p g = true)
    (h : (g.stack % 16 == 0 && g.stack < 2 ^ 32 && g.args.length ≤ 6 && p.labels.lookup name == some g.entry && M.testBit g.entry) = true) : Small.Stub.orders p name g = true := by
  simp only [Small.Stub.orders, Bool.and_eq_true] at h ⊢
  refine ⟨⟨⟨h.1.1, o⟩, h.1.2⟩, ?_⟩
  subst t
  have hM : ∀ i x, p.code.toArray[i]? = some x → closedAt M i x = true := fun i x hx => by
    have l : p.code.length ≤ n := by simpa using c.2
    have := closed_all c.1 i (Nat.zero_le _) (by have := (Array.getElem?_eq_some_iff.1 hx).1; simp at this; omega)
    rwa [Trie.get_ofList, show p.code[i]? = some x by simpa using hx] at this
  simp only [Isa.Core.Program.forSecrets, Array.all_eq_true', Bool.not_eq_true', Bool.and_eq_false_imp]
  intro x hx hs
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hx
  simp only [Array.size_zip, Nat.lt_min] at hi
  simp only [Array.getElem_zip] at hs ⊢
  have := reachFrom_sub hM [g.entry] (p.code.toArray.map fun _ => false) (by simpa using h.2) (by simp) i (by rw [Array.getElem?_eq_getElem hi.2, hs])
  have c := hM i _ (Array.getElem?_eq_getElem hi.1)
  simp only [closedAt, this, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at c
  exact c.1

open Lean Meta in
/-- The comparison with the calling convention on tables, also where the buffers are short: the frame is long. -/
initialize handlers.modify (·.insert ``abiCheck fun _ g e => do
  let some (_, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  unless e.getAppNumArgs == 6 do return false
  for a in e.getAppArgs do
    unless ← isValue a do if (← unsafe costOf (← inferType a) a).2 > 2000 then return false
  let h ← mkFreshExprMVar (← mkEq (mkAppN (mkConst ``abiB) e.getAppArgs) v)
  unsafe kernelRfl h.mvarId!
  g.assign (← mkEqTrans (← mkEqSymm (← e.getAppArgs.foldlM (fun h a => do mkCongrFun h a) (mkConst ``abiB_eq))) (← instantiateMVars h))
  return true)

end NistP.Kernel
