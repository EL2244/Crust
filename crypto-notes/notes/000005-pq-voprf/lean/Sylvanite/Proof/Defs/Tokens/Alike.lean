import Sylvanite.Proof.Defs.Tokens.SameKey
/-! What clients do alike: showing a stored token, the choice of key and address, and the number of tries. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Tok.Runs
open machine Impl Impl.Tok

/-- The wallet `b` can be read and holds a live token of an earlier period for the cell of the operation. -/
def Fitting (c : accept.Config) (o : Run) (b : alloc.vec.Vec U8) : Prop :=
  ∃ w digest ext, b.length ≤ 2 ^ 24 ∧ record.read_wallet b.deref = .ok (some w) ∧ w.version.val + 1 < 2 ^ 64 ∧
    Chose c o digest ext ∧ ∃ x ∈ w.held.val, Live c o.now x ∧ x.ends.val < till c o ∧
      bytesV x.token.digest.val = digest ∧ str x.extensions = ext

/-- An object that has not yet looked for a token (`shown` is false) and whose wallet holds a fitting one reads the
wallet, replaces it and shows a token (`ShowOk` says which), whatever its history. -/
def Direct : Prop := ∀ c o field origin now o₁ b, Reach c o → o.mem.shown = false →
  o.move c (.begin 0#u8 field origin now) = some o₁ → Fitting c o₁ b →
  o₁.act = .Read 2#u8 ∧ ∃ o₂ new o₃ h, o₁.move c (.got (.Bytes b)) = some o₂ ∧ o₂.act = .Swap 2#u8 b new ∧
    o₂.move c (.got (.Flag true)) = some o₃ ∧ o₃.act = .Header h

/-- With consistent lists (`Keys.Common`), two refills in one period that have accepted their lists, at readings more
than `lag` before the end of the next period, have the same key, or both have none. With the same settings for the
address, any two requests go to the same one. -/
def SameChoice : Prop :=
  ∀ w lag k Read S c l i o c' l' i' o', Keys.Common w lag k Read S → User c l k Read i → User c' l' k Read i' →
    Visits c l i o → Visits c' l' i' o' →
    (∀ p p', o.pos = .DueSwap p → o'.pos = .DueSwap p' → begun (c i) o = begun (c' i') o' → (c i).period = (c' i').period →
      max o.now.val o'.now.val + lag < till (c i) o → p.key = p'.key) ∧
    ∀ u f b n u' f' b' n', o.act = .Post u f b n → o'.act = .Post u' f' b' n' → (c i).base = (c' i').base →
      (c i).request_url = (c' i').request_url → u = u'

/-- Objects of one configuration over an honest record 0, which a swap replaces only if it names the stored value. A
swap that fails may have taken place. The list holds the cell and the start of the period of each swap that took
place, newest first. Reads and all other answers are arbitrary. -/
inductive Tries (c : accept.Config) : (ℕ → Run) → Bytes → List (List U8 × ℕ) → Prop
  | init {m} (b) : accept.config_ok c = .ok true → memory = .ok m → Tries c (fun _ => { mem := m }) b []
  | move {s b l i mv o} : Tries c s b l → (s i).move c mv = some o →
      (∀ old new, (s i).act = .Swap 0#u8 old new → mv ≠ .got (.Flag true)) → Tries c (Function.update s i o) b l
  | swap {s b l i old new ev o} : Tries c s b l → (s i).act = .Swap 0#u8 old new → str old = b →
      (s i).move c (.got ev) = some o → Tries c (Function.update s i o) (str new) (((s i).field.val, begun c (s i)) :: l)

/-- If the swaps for a cell take place in the order of their periods, it is noted once in a period. An operation
requests only after such a swap (`OncePerPeriod`) and posts once (`OneTry`). The order fails if a clock steps back across
a boundary, or if a refill stalls across one before its read while another goes on. -/
def OneTryEach : Prop := ∀ c s b l cell, Tries c s b l → let m := l.filter (·.1 = cell)
  m.Pairwise (fun later earlier => earlier.2 ≤ later.2) → (∀ x ∈ m, x.2 + 1 < 2 ^ 64) → m.Nodup

end Sylvanite.Tok.Runs
