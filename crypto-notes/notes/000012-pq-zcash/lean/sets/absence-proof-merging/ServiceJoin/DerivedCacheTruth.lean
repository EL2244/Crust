import ServiceJoin.JoinRelations
import LedgerRules.CachedRowBackend
/-! Join: truth of derived caches; the premise Sem of the ledger's ends. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Jn
open Safe PrunedWindows CachedHistory
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {d dp m : Nat} {D : List (Safe.Call W)} (ho : Gap.Ord o.lt) (hn : Safe.NumInj o) (en : Ends o) (nc : NC o.H (zero o) D)
  {vs as} (c : RecursiveRows.Ctx o P d m dp D vs as)
include nc c
theorem low {a0 a} (k : Can o P as a) (l : Lifts o P D a0 a) : a0 = zero o ∨ Can o P as a0 := let ⟨hP, ⟨_, _, _, an⟩, aD, _⟩ := c; Classical.or_iff_not_imp_left.2 (k.low hP nc an aD l)
include ho hn en
/-- a derived cache is true at anchor 0 and at any anchor of the chain -/
theorem Der.tr {r} (h : Der o P true d dp D r) : let Cn := fun a => a = zero o ∨ Can o P as a; ∀ {a0 a t}, cr a0 a t ∈ D → r = hc o (cr a0 a t) → Cn a → Cn a0 ∧ Tr o P true D (setOf P false vs) (3 + dp) t := by
  have ⟨hP, ⟨_, _, rn, an⟩, aD, fD, eD, _⟩ := c
  intro Cn
  induction h with
  | @hs e rt hr sp a0 t u l f m =>
    intro _ _ _ m' q k; cases (nc.args m m' q).2
    replace k := k.resolve_left (ancOf_eq hP e rt hr sp ▸ nc.ne u)
    refine ⟨low nc c k l, ?_⟩
    obtain ⟨x, le, lt, rfl, rfl⟩ := k.opn hP hn nc rn an aD u
    exact f.tr hn nc eD nofun fun _ => Own.tru hP ho hn en nc (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by omega) (by have := hP.d; omega))) fun _ y => fD (filesCQuad_mono o le y)
  | st f m => intro _ _ _ m' q k; cases (nc.args m m' q).2; exact ⟨k, f.tr hn nc eD nofun nofun⟩
  | up _ _ mn mo e e' f m i1 i2 =>
    intro _ _ _ m' q k; cases (nc.args m m' q).2
    have j1 := i1 mn rfl k; have j2 := i2 mo rfl (by obtain e | e | e := e <;> rw [e]; exacts [k, j1.1, .inl rfl])
    exact ⟨by obtain e | e := e' <;> rw [e]; exacts [k, j2.1], f.tr hn nc eD (by rintro _ (rfl | rfl); exacts [j1.2, j2.2]) nofun⟩
/-- val over extended, merged and bound segments: Nf of each port's key is absent from files lo..e-1 -/
theorem Val.sem {a e ports} (v : Val o P true d dp D a e ports) : RecursiveRows.Sem o P vs as a e ports := fun k r i b w p q =>
  let ⟨_, _, t, dr, mc, lf, u⟩ := v; let ⟨lo, le, y⟩ := u r i b
  (Fr.tr (S := (· = t)) (G := fun _ => False) hn nc c.2.2.2.2.1 (fun _ s => s ▸ (dr.tr ho hn en nc c mc rfl (low nc c k lf)).2) nofun (.get (f := .lf (un lo e _)) (List.cons_subset.2 ⟨y.1, nofun⟩) (Fr.under y rfl)) : Span ..) w (Nat.le_trans (UInt64.le_iff_toNat_le.1 le) p) q
end LedgerRules.ChainCircuits.Jn
#print axioms LedgerRules.ChainCircuits.Jn.Val.sem
