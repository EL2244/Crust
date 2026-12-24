import LedgerRules.CachedHistory
/-! Chains. One plain tagged hash: p(w + 1) = H_tj(g_w, p(w)); the index is the position. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.Jn
open Safe PrunedWindows CachedHistory
variable {W : Type} [DecidableEq W] (o : Ops W) (d : Nat) (D : List (Call W))
def tj : Nat := 1045
def dj (a g : W) : Call W := (tj, [g, a])
/-- a run of the service child, read down from link c and digest x; lo and i at its last row -/
inductive Srv (lo : U) (i : W) : W → W → Prop
  | one {c x g} {r : Row W U Bool} : r.OkLink o d g c → r.Pass o d → rowCQuad o d r ⊆ D → dj i g ∈ D → lo = r.n (val o) 0 → x = hc o (dj i g) → Srv lo i c x
  | more {c x a g} {r : Row W U Bool} : r.OkLink o d g c → r.Pass o d → rowCQuad o d r ⊆ D → dj a g ∈ D → x = hc o (dj a g) → Srv lo i (r.w (val o) 0) a → Srv lo i c x
/-- words with Q, chained from i at lo up to a digest at w -/
inductive Ch (Q : W → Nat → Prop) (lo : Nat) (i : W) : Nat → W → Prop
  | bot : Ch Q lo i lo i
  | up {w a g} : Ch Q lo i w a → Q g w → dj a g ∈ D → Ch Q lo i (w+1) (hc o (dj a g))
variable {o d D} {Q Q' : W → Nat → Prop} {te m lo lo' : Nat} {a b x : W}
theorem Srv.mono {D' lo i c k} (h : Srv o d D lo i c k) (s : D ⊆ D') : Srv o d D' lo i c k := by
  induction h with
  | one a b c m e f => exact .one a b (List.Subset.trans c s) (s m) e f
  | more a b c m e _ ih => exact .more a b (List.Subset.trans c s) (s m) e ih
theorem Ch.le (h : Ch o D Q lo a te x) : lo ≤ te := by induction h <;> omega
/-- Joining: no key, no collision term -/
theorem Ch.join (l : Ch o D Q lo a m b) (u : Ch o D Q m b te x) : Ch o D Q lo a te x := by
  induction u with | bot => exact l | up _ q c ih => exact .up ih q c
/-- Binding: two chains with one digest at te hold the same words down to the higher start -/
theorem Ch.meet (nc : NC o.H (zero o) D) (s : Ch o D Q lo a te x) : Ch o D Q' lo' b te x → ∀ w, lo ≤ w → lo' ≤ w → w < te → ∃ g, Q g w ∧ Q' g w := by
  induction s with
  | bot => exact fun _ _ _ _ _ => by omega
  | @up w _ g s q c ih =>
    intro v y p p' r; generalize e : hc o _ = z at v
    cases v with
    | bot => omega
    | up v q' c' =>
      have z := (nc.args c c' e).2; simp only [List.cons.injEq] at z
      exact if f : y = w then f ▸ ⟨g, q, z.1 ▸ q'⟩ else ih (z.2.1 ▸ v) y p p' (by omega)
theorem Srv.ch {files n0 lo i c x} (ho : Gap.Ord o.lt) (hn : Safe.NumInj o) (en : Ends o) (nc : NC o.H (zero o) D) (c2 : filesCQuad o false files n0 ⊆ D) (h : Srv o d D lo i c x) :
    ∀ n ≤ n0, c = chQuad o false files n → ∃ w, lo = .ofNat w ∧ Ch o D (Gp o files) w i n x := by
  induction h with
  | one k p c m a b => intro n le e; obtain ⟨w, rfl, _, x, y, g⟩ := row_at ho hn en nc c2 le c p (e ▸ k); exact ⟨w, a.trans x, b ▸ .up .bot g m⟩
  | more k p c m b _ ih => intro n le e; obtain ⟨w, rfl, z, _, y, g⟩ := row_at ho hn en nc c2 le c p (e ▸ k); exact (ih w (by omega) z).imp fun _ t => ⟨t.1, b ▸ .up t.2 g m⟩
end LedgerRules.ChainCircuits.Jn
