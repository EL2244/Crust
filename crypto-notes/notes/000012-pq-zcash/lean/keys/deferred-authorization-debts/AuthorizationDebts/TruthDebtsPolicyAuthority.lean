import AuthorizationDebts.StepsAndDeletableChecks
import LedgerRules.RecursiveStatement
/-! What is true. K = debts still owed, Sg = paid row words, Sr = roots made at b = 1 (none in the live world). -/
namespace LedgerRules.RecursiveRows.WideDebts
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.RecursiveRows.RecursiveSoundness
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (d : Nat) (alg : U) (X : Box W) (us : List (Step W)) (D : Cs W) (Sg Sr : W → Prop)
/-- dr(e): H_ra outputs reached from e through sn calls -/
inductive Dr (w : W) : W → Prop
  | here {ws} : (1051, ws) ∈ D → w = o.H 1051 ws → Dr w w
  | l {p q} : (tsn, [p, q]) ∈ D → Dr w p → Dr w (sn o p q)
  | r {p q} : (tsn, [p, q]) ∈ D → Dr w q → Dr w (sn o p q)
/-- K + dr(e) -/
def add (K : W → Prop) (e : W) : W → Prop := fun w => K w ∨ Dr o D w e
/-- reached from a root in Sr, whose anchor is a, every debt on the way in K + Sg -/
inductive Rch (K : W → Prop) (a : W) : W → Prop
  | root {t} : (DomainTagNumber.it, [t, a]) ∈ D → Sr (it o t a) → Rch K a t
  | l (g) {p q} : (tg g, [p, q]) ∈ D → Rch K a (o.H (tg g) [p, q]) → Rch K a p
  | r (g) {p q} : (tg g, [p, q]) ∈ D → Rch K a (o.H (tg g) [p, q]) → Rch K a q
  | wk {p q} : (1055, [p, q]) ∈ D → Rch K a (wk o p q) → Rch K a q
  | bw {x e} : (1052, [x, e]) ∈ D → Rch K a (bw o x e) → (∀ w, Dr o D w e → K w ∨ Sg w) → Rch K a x
/-- b lies under a by lifts of the derivation, or is 0 -/
def Up (a b : W) : Prop := b = zero o ∨ ∃ ls ⊆ lifts us, unlift o P a ls = some b
def Rc (K : W → Prop) (a t : W) : Prop := ∃ b, Up o P us a b ∧ Rch o D Sg Sr K b t
/-- a place counts by a hash row, or by a link whose kw is in K + Sg -/
def Cnt (K : W → Prop) (m : W) (r : Rb W) : Prop := X.sg (r.key (val o)) m ∨
  ∃ pk ak w2 kd s t, r.ws = [pk, o.H 203 [ak, w2]] ∧ X.lrel ak kd ∧
  [(203, [ak, w2]), (1053, [s, m]), (1057, [o.H 1053 [s, m], t]), (1051, [o.H 1057 [o.H 1053 [s, m], t], kd])] ⊆ D ∧ let k := o.H 1051 [o.H 1057 [o.H 1053 [s, m], t], kd]; K k ∨ Sg k
/-- the ok word (need, last) on (m, au): started from au's t (or from a reached ok word), one counted place a step -/
inductive OkT (K : W → Prop) (m au : W) : U → U → Prop
  | start {t kr hv} : polC o d alg t kr hv ∈ D → au = hc o (polC o d alg t kr hv) → 1 ≤ t → OkT K m au t 0
  | rch {a n l} : okC o n l m au ∈ D → Rch o D Sg Sr K a (hc o (okC o n l m au)) → OkT K m au n l
  | step {t kr hv n l r} : OkT K m au n l → polC o d alg t kr hv ∈ D → au = hc o (polC o d alg t kr hv) → r.shape = (2, 0, 0, d) → (r.under (val o) kr).2.ok → rowC o [r] ⊆ D →
      Cnt o X D Sg K m r → 1 ≤ n → l ≤ r.place (val o) → OkT K m au (n - 1) (r.place (val o) + 1)
  | la {n l} : OkT K m au n l → OkT K m au n (0 - 1)
/-- El_K under the anchor a -/
inductive El : (W → Prop) → W → W → Prop
  | z {K a} : El K a (zero o)
  | v {K a x w ls} : .v x w ∈ us → ls ⊆ lifts us → unlift o P a ls = some x.anc → El K a (x.D (val o))
  | s {K a y w l} : .s y w ∈ us → OkT o d alg X D Sg Sr K (w.msg (val o) P y) w.au 0 l → El K a (itemS (val o) y)
  | sn (g) {K a p q} : El K a p → El K a q → (tg g, [p, q]) ∈ D → El K a (o.H (tg g) [p, q])
  | ok {K a n l m au} : okC o n l m au ∈ D → OkT o d alg X D Sg Sr K m au n l → El K a (hc o (okC o n l m au))
  | dr {K a ws} : (1051, ws) ∈ D → Sg (o.H 1051 ws) → El K a (o.H 1051 ws)
  | bw {K a x e} : (1052, [x, e]) ∈ D → El (add o D K e) a x → El K a (bw o x e)
  | wk {K a p l} : (1055, [p, (chain o p l).1]) ∈ D → (chain o p l).2 ⊆ D → (∀ y ∈ l, El K a y.1) → El K a (wk o p (chain o p l).1)
  | wr {K a p q} : (1055, [p, q]) ∈ D → Rc o P us D Sg Sr K a q → El K a (wk o p q)
  | rc {K a t} : Rc o P us D Sg Sr K a t → El K a t
abbrev no : W → Prop := fun _ => False
/-- a true root -/
def Tru (r : W) : Prop := r = zero o ∨ Sr r ∨ ∃ t a, r = it o t a ∧ (DomainTagNumber.it, [t, a]) ∈ D ∧ El o P d alg X us D Sg Sr no a t
/-- row words of D whose (f, kd) has Q -/
def Paid (Q : W → W → Prop) (k : W) : Prop := ∃ t kd, (1051, [t, kd]) ∈ D ∧ k = o.H 1051 [t, kd] ∧ Q t kd
/-! Accounts: a member is (pk, ak if kind W, w); the second word of its leaf is a call under the tag that the prototype's devices use, H_201(w) for kind H and H_203(ak, w) for kind W -/
abbrev Mem (W : Type) := W × Option W × W
def Mem.sndC (m : Mem W) : Safe.Call W := match m.2.1 with | some ak => (203, [ak, m.2.2]) | none => (201, [m.2.2])
structure Pol (W : Type) where
  t : U
  ms : List (Mem W)
  hv : W
  op : Mem W → Bool      -- the leaf's second word is opened; else the third word is that word itself and the place is bad
def Pol.quo (p : Pol W) : Quo W := ⟨p.t, p.ms.map fun m => (m.1, if p.op m then hc o m.sndC else m.2.2), p.hv⟩
def Pol.calls (p : Pol W) : Cs W := polQ o d alg (p.quo o) ++ (p.ms.filter p.op).map Mem.sndC
/-- max(1, t) distinct places are bad or have Q -/
def Pol.Met (p : Pol W) (Q : Mem W → Prop) : Prop := ∃ s : List Nat, s.Nodup ∧ s ≠ [] ∧ p.t.toNat ≤ s.length ∧ ∀ i ∈ s, ∃ m, p.ms[i]? = some m ∧ (p.op m → Q m)
/-- a hash row under pk on g, or (kind W) L on the member's ak and Q (R or Ver) on one kd, at f = H_tv(H_tu(salt, g), t) -/
def Appr (Q : W → W → Prop) (g : W) (m : Mem W) : Prop := X.sg m.1 g ∨
  ∃ ak kd s t, m.2.1 = some ak ∧ X.lrel ak kd ∧ [(1053, [s, g]), (1057, [o.H 1053 [s, g], t])] ⊆ D ∧ Q (o.H 1057 [o.H 1053 [s, g], t]) kd
def Auth (Q : W → W → Prop) (x : W × W) : Prop := ∀ p : Pol W, p.calls o d alg ⊆ D → (p.quo o).au o d alg = x.1 → p.Met (Appr o X D Q x.2)
/-- V has a leaf joined by lifts; S has a box witness whose (au, message) has Auth -/
def HeldC (Hs : Hist) (Q : W → W → Prop) : Fact W → Prop
  | .s y => ∃ w, .s y w ∈ us ∧ (R o P Hs box (.s y) (.s w)).isSome ∧ Auth o d alg X D Q (w.au, w.msg (val o) P y)
  | f => Held o P Hs box us f
end LedgerRules.RecursiveRows.WideDebts
