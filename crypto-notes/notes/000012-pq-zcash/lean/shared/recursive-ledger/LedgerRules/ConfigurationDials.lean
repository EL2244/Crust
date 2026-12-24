import LedgerRules.AuthorityQuorumRows
import LedgerRules.WireForms
import LedgerRules.QuadHistorySlot
import LedgerRules.VirtualLockStep
/-! A configuration names every dial and slot. No check can be switched off: Par.off keeps its default. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits
/-- age = 0: no virtual kind, else a virtual kind with that life and depth dv; dQuad = 0: the plain history with K reads, else a history of that depth with m ports, K rows;
    two = 1: the window keeps both words of an action, else one; ts = 1: the history files use a hash other than BLAKE3, and ka is a chaining value; r = 0: au is the key; sc = 1, 2, 3: one of the three tree signers, else the signature row -/
structure Cfg where
  (net C lgE L lag dI room dH maxN pid branch one D pend own win age dv two K dQuad m ts r d sc : Nat)
deriving Repr
namespace Cfg
def keys : List (String × Nat) := [("net", 1), ("C", 3), ("lgE", 12), ("L", 512), ("lag", 0), ("dI", 25), ("room", 65536), ("dH", 32), ("maxN", 4095), ("pid", 0), ("branch", 1), ("one", 1), ("D", 0), ("pend", 0), ("own", 1), ("win", 0), ("age", 0), ("dv", 3), ("two", 1), ("K", 0), ("dQuad", 0), ("m", 3), ("ts", 0), ("r", 1), ("d", 0), ("sc", 0)]
/-- key=value,..; an unknown or repeated key, or a value that is no number, is refused -/
def read (s : String) : Option Cfg := do
  let q ← ((s.splitOn ",").filter (· ≠ "")).mapM fun x => match x.splitOn "=" with | [k, v] => v.toNat?.map (k, ·) | _ => none
  guard (q.all (fun x => (keys.lookup x.1).isSome && x.2 < 2 ^ 64) && (q.map (·.1)).eraseDups.length = q.length)
  match keys.map fun k => (q.lookup k.1).getD k.2 with
  | [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, r, s, t, u, v, w, x, y, z, z'] => some ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, r, s, t, u, v, w, x, y, z, z'⟩
  | _ => none
variable (c : Cfg)
def vt : Virt := if c.age = 0 then .empty else virtLock (.ofNat c.age) c.dv
def P : Par :=
  { C := c.C, lgE := c.lgE, L := c.L, lag := c.lag, dI := c.dI, room := c.room, dH := c.dH, maxN := c.maxN, pid := .ofNat c.pid, branch := .ofNat c.branch
    one := c.one == 1, D := c.D, pend := c.pend == 1, own := c.own == 1, win := .ofNat c.win, vt := c.vt }
def HsP (P : Par) : Hist := if c.dQuad = 0 then hGap P (c.two == 1) c.K else hQuad P (c.two == 1) (c.ts == 1) c.dQuad c.m c.K
def Hs : Hist := c.HsP c.P
def Au : Auth := if c.r = 0 then box else quorum c.r c.d
abbrev nt : UInt64 := .ofNat c.net
abbrev chid : W4 := c.P.chid c.nt
def ok : Bool := let P := c.P; decide ((0 < P.C ∧ P.C ≤ 60) ∧ (P.lgE ≤ P.dH ∧ P.dH ≤ 62) ∧ ((P.dI ≤ 64 ∧ c.r < 56 ∧ (c.ts = 1 → c.dQuad ≠ 0 ∧ P.dH ≤ P.lgE + 24)) ∧ (c.two = 1 → c.lag = 0)) ∧ 0 < P.lgE) &&
  decide ((P.L < P.E ∧ P.lag + 1 < P.E) ∧ ((P.maxN + 2) * P.MAX.toNat < 2 ^ 64 ∧ P.maxN < 2 ^ 16) ∧ 2 * P.maxN + 1 ≤ P.room ∧ P.room ≤ 2 ^ P.dI)
theorem ok_P (h : c.ok = true) : c.P.Ok := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨fun _ => rfl, h.1.1, h.2.1.1, h.1.2.1, h.2.2.1, h.2.2.2, h.1.2.2.2, h.2.1.2⟩
end Cfg
end CompiledCircuits
