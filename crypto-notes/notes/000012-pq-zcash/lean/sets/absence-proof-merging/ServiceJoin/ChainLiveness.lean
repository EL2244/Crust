import ServiceJoin.DerivedCacheTruth
import ServiceJoin.AnchorLiveness
/-! Join, completeness of chains: the honest digests, a service run of n + 1 rows from lo to lo + n + 1 for any words that miss the files. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.Jn
open Safe PrunedWindows CachedHistory
variable {W : Type} [DecidableEq W] (o : Ops W) (d : Nat) (D : List (Safe.Call W))
/-- p(w) from the seed s over the words g -/
def dig (s : W) (g : Nat → W) : Nat → W | 0 => s | w+1 => CachedHistory.hc o (dj (dig s g w) (g w))
/-- Srv with its number of rows -/
inductive SrvR (lo : U) (i : W) : Nat → W → W → Prop
  | one {c x g} {r : Row W U Bool} : r.OkLink o d g c → r.Pass o d → rowCQuad o d r ⊆ D → dj i g ∈ D → lo = r.n (val o) 0 → x = CachedHistory.hc o (dj i g) → SrvR lo i 1 c x
  | more {n c x a g} {r : Row W U Bool} : r.OkLink o d g c → r.Pass o d → rowCQuad o d r ⊆ D → dj a g ∈ D → x = CachedHistory.hc o (dj a g) → SrvR lo i n (r.w (val o) 0) a → SrvR lo i (n+1) c x
variable {o d D} {s : W} {g : Nat → W}
theorem SrvR.srv {lo i n c x} (h : SrvR o d D lo i n c x) : Srv o d D lo i c x := by
  induction h with | one a b c e f g => exact .one a b c e f g | more a b c e f _ i => exact .more a b c e f i
theorem ch_live {Q lo} : ∀ n, (∀ w, lo ≤ w → w < lo + n → Q (g w) w) → Evt (Ch o · Q lo (dig o s g lo) (lo + n) (dig o s g (lo + n)))
  | 0, _ => ⟨[], fun _ _ => .bot⟩
  | n+1, h => ((ch_live n fun w a b => h w a (by omega)).and (Evt.mem _)).mp fun _ a => .up a.1 (h (lo + n) (by omega) (by omega)) a.2
theorem srv_live {files lo} (ho : Gap.Ord o.lt) (fit : ∀ y, (files y).length / 3 < 4^(d+1)) : ∀ n, (∀ w, lo ≤ w → w < lo + (n+1) → Gp o files (g w) w) →
    Evt (SrvR o d · (.ofNat lo) (dig o s g lo) (n+1) (chQuad o false files (lo + (n+1))) (dig o s g (lo + (n+1)))) := by
  have row : ∀ w, Gp o files (g w) w → ∃ r : Row W U Bool, r.OkLink o d (g w) (chQuad o false files (w+1)) ∧ r.Pass o d ∧ r.w (val o) 0 = chQuad o false files w ∧ r.n (val o) 0 = .ofNat w := fun w ⟨b1, b2, b3⟩ =>
    have q := seqQuad_find o ho b3 _ _ (fun m => b1 ((sortW_perm o _).mem_iff.1 m)) b2
    have ⟨_, r2, r3, r4⟩ := mkRowQuad_ok o d 8 (c := chQuad o false files w) (ka := g w) (w := .ofNat w) (lo := .ofNat w) (go := true) (ex := none) (List.takeWhile_sublist _).length_le (by rw [length_sortW]; exact fit w) q.1 q.2
    ⟨_, by rw [chQuad]; exact r3, r4, r2, rfl⟩
  intro n h
  induction n with
  | zero => obtain ⟨r, a, b, -, e⟩ := row lo (h _ (by omega) (by omega)); exact ((Evt.sub _).and (Evt.mem _)).mp fun _ z => .one a b z.1 z.2 e.symm rfl
  | succ n ih =>
    obtain ⟨r, a, b, c, -⟩ := row (lo + (n+1)) (h _ (by omega) (by omega))
    exact ((Evt.sub _).and ((Evt.mem _).and (ih fun w a b => h w a (by omega)))).mp fun _ z => .more a b z.1 z.2.1 rfl (c ▸ z.2.2)
end LedgerRules.ChainCircuits.Jn
