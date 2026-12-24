import Sylvanite.Spec.Code.Pw.Stores
import Sylvanite.Spec.Math.Final.TransferRefine
/-!
Games played by the functions of code/pw. Each call of the adversary runs on a fresh uniform tape.
The outcome `none` means that a function panicked, did not terminate, or reported a failure of the host.
-/
open Aeneas Aeneas.Std sylvanite_pw PMF

namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final Final.Model

/-- Code that runs on a host with state `η`. -/
abbrev Run (η : Type) := StateT η Option

namespace Run
variable {η ρ K St SK : Type}

def res : Res ρ → Option (Except Err ρ) := resV id
/-- A function that takes the host. -/
def call (x : η → Result (Res ρ × η)) : Run η (Except Err ρ) := fun h =>
  (Code.value (x h)).bind fun o => (res o.1).map (·, o.2)
/-- One that does not, with and without errors. -/
def eval (x : Result (Res ρ)) : Run η (Except Err ρ) := fun h => (Code.value x).bind fun r => (res r).map (·, h)
def val (x : Result ρ) : Run η ρ := fun h => (Code.value x).map (·, h)
/-- A call of the scheme that code/pw does not make itself: making, loading and exporting keys. -/
def ask (ans : ∀ q : Call K St SK, η → q.Ans × η) (q : OQ K St SK) : Run η (OR q) := fun h => some (ans (.oprf q) h)
/-- Keeps the list of evaluations, for the host `logging`. -/
def logs {β L : Type} (r : Run (η × L) β) (l : L) : Run η (β × L) := fun h =>
  (r (h, l)).map fun o => ((o.1, o.2.2), o.2.1)

variable {β Leak : Type}
/-- The shortest length of tape that the run never uses up. -/
noncomputable def need (r : Run (Bytes × List Leak) β) (l : List Leak) : ℕ :=
  sInf {m | ∀ t : Bytes, t.length = m → ∀ o ∈ r (t, l), o.2.1 ≠ []}
noncomputable def draw (r : Run (Bytes × List Leak) β) (l : List Leak) : PMF (Option (β × List Leak)) :=
  (bytes (r.need l)).map fun t => (r (t, l)).map fun o => (o.1, o.2.2)
end Run

/-- Strings, numbers and lists as machine values, if they fit. -/
abbrev buf := Coins.buf
def str (b : Bytes) : Str := (buf b).deref
def u32 (n : ℕ) : U32 := ⟨BitVec.ofNat _ n⟩
def u64 (n : ℕ) : U64 := ⟨BitVec.ofNat _ n⟩
def vecOf {T : Type} (l : List T) : alloc.vec.Vec T := if h : l.length ≤ Usize.max then .from l h else .new T
def named {K : Type} (k : Key K) : host.Named K := ⟨buf k.1, k.2⟩

/-- The host that lists the reference, tag and request of each evaluation that returns a response. -/
def logging {η K St SK : Type} (I : host.Host η K St SK) :
    host.Host (η × List (Bytes × Bytes × Bytes)) K St (Key SK) where
  rand h n := do let (r, h') ← I.rand h.1 n; .ok (r, h', h.2)
  hard h c s y := do let (r, h') ← I.hard h.1 c s y; .ok (r, h', h.2)
  shape h kref := I.shape h.1 kref
  blind h k t x := do let (r, h') ← I.blind h.1 k t x; .ok (r, h', h.2)
  finalize h st b := do let (r, h') ← I.finalize h.1 st b; .ok (r, h', h.2)
  evaluate h k t b := do
    let (r, h') ← I.evaluate h.1 k.2 t b
    .ok (r, h', if r.isSome then (k.1, sV t, sV b) :: h.2 else h.2)

/-- A game whose oracles run code. A step first tosses the game's own coins. Calls that are not `small` are
refused before they reach the code. -/
structure CodeGame (η G : Type) (RG : G → Type) (α : Type) where
  σ : Type
  init : Run η σ
  step : ∀ q : G, σ → PMF (Run η (RG q × σ))
  tick : ℕ → σ → σ
  judge : α → σ → Bool
  small : G → Prop
  refuse : ∀ q, RG q

variable {Leak G α : Type} {RG : G → Type} {M : Model Bytes H}

open Classical in
noncomputable def CodeGame.oracle (g : CodeGame (Bytes × List Leak) G RG α) :
    ∀ q : (M.E ⊕ Bytes) ⊕ (G ⊕ Unit), Option (g.σ × List Leak) →
      M.Prog (SumR (SumR M.RE H) (SumR RG fun _ => List Leak) q × Option (g.σ × List Leak))
  | .inl q, s => (·, s.map (Prod.map (g.tick (Sum.elim M.cost (fun _ => 1) q)) id)) <$> Comp.ask q
  | .inr (.inl q), none => pure (g.refuse q, none)
  | .inr (.inl q), some s => if ¬ g.small q then pure (g.refuse q, some s) else
    (fun o => (o.elim (g.refuse q) (·.1.1), o.map fun o => (o.1.2, o.2))) <$>
      Comp.coin ((g.step q s.1).bind (·.draw s.2))
  | .inr (.inr _), s => pure ((s.map Prod.snd).getD [], s)

noncomputable def CodeGame.play (g : CodeGame (Bytes × List Leak) G RG α) (A : Adv M Leak G RG α) :
    PMF (Option Bool) :=
  M.run do
    let s ← Comp.coin (g.init.draw [])
    (fun o => o.2.map fun s => g.judge o.1 s.1) <$> A.sim (R' := SumR M.RE H) g.oracle s

open Classical in
/-- The adversary that answers its oversized calls itself. -/
noncomputable def CodeGame.clip {η} (g : CodeGame η G RG α) (A : Adv M Leak G RG α) : Adv M Leak G RG α :=
  A.subst fun
    | .inr (.inl q) => if g.small q then Comp.ask (R := SumR (SumR M.RE H) (SumR RG fun _ => List Leak)) (.inr (.inl q))
      else pure (g.refuse q)
    | q => Comp.ask q

end Sylvanite.Impl.Pw
