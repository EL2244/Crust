import LedgerRules.NodeKernelForm
import LedgerRules.AggregationGame
import LedgerRules.SafeMeets
import LedgerRules.TermOrder
/-! Traces for game agg. One deposit is mined; m + 1 more are proved, m of them merged; a stranger lifts and merges the two packs. -/
namespace LedgerRules.ChainCircuits.Fast
open List
variable {c : Core Term}
def scr (m : Nat) : List (Move c) := (range (m + 2)).flatMap (fun i =>
  [.plan 0 0 0 { ins := [], outs := [(.acct (0, 1), 5, 0)], pub := -5, cap := 0, chg := .acct (0, 0), ext := { coin := 512 * i + 1 } } 0,
   .join i [] [], .press i [], .prove i 0 0 0 0 []]) ++ [.agg 0 0 .merge (range m), .mine 0 [m + 1]]
abbrev env := symEnv [(0, 0), (0, 1)] [] Term.lt
theorem ord : StrictTotal Term.lt := ⟨Term.slt_irrefl, Term.slt_trans, fun a b => by
  have := Term.slt_total a b; unfold Term.lt; cases h : a.slt b <;> cases g : b.slt a <;> simp_all⟩
/-- packs u, v are honest, apart and of one index above block t, in a world that is fair in both modes; f gets the depth of the lift -/
def pair (w : World c) (t u v : Nat) (f : Nat → Bool) : Bool := (w.nodes[t]?).any fun n => (w.pack? u).any fun k => (w.pack? v).any fun k' =>
  let ep (i : Nat) := (w.nodes[i]?).map (tagEpoch c)
  [Mode.fresh, .any].all (fun mde => fair mde w && apart env w t u v) && u != v && k.hon && k'.hon && (k'.anchor :: k.was ++ k'.was).all (ep · == ep k.anchor) &&
    (n.path.findIdx? fun i => ep i == ep k.anchor).any f
theorem won_of {w : World c} {t u v sl} (h : pair w t u v (!aggOkG sl env w t u v ·) = true) (mde) : wonAgg sl mde env w = true := by
  simp only [pair, Option.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨n, hn, k, hk, k', hk', ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := h
  have a := Bool.and_eq_true_iff.1 (all_eq_true.1 a mde (by cases mde <;> decide))
  refine Bool.and_eq_true_iff.2 ⟨a.1, any_eq_true.2 ⟨(n, t), mem_zipIdx_iff_getElem?.2 hn, any_eq_true.2 ⟨(k, u), mem_packL.2 hk, any_eq_true.2 ⟨(k', v), mem_packL.2 hk', ?_⟩⟩⟩⟩
  simp only [a.2, b, c, d, e, (Option.any_eq_true _ _).2 f, Bool.and_self, Bool.or_true]
theorem ok_mono {w : World c} {t u v dp sl sl'} (m : ∀ k a, sl k a = true → sl' k a = true) (h : aggOkG sl env w t u v dp = true) : aggOkG sl' env w t u v dp = true := by
  simp only [aggOkG, Option.any_eq_true, Bool.and_eq_true] at *
  obtain ⟨x, r, ⟨⟨⟨a, k, b, s⟩, d⟩, e⟩, f⟩ := h
  exact ⟨x, r, ⟨⟨⟨a, k, b, m _ _ s⟩, d⟩, e⟩, f⟩
/-- the size clause, waived above j parts -/
def upTo (pc : c.Pack → Nat) (j : Nat) (k : c.Pack) (all : List (Doc Term)) : Bool := slim (c := c) env (c.docPack k) all || j < pc k
def lose (c : Core Term) (pc : c.Pack → Nat) : Bool := (run env (World.start c) (scr 15)).any fun w => pair w 1 17 15 (!aggOkG (upTo pc 16) env w 1 17 15 ·)
theorem lose_read {pc} (h : lose c pc = true) (mde) : ∃ ms w, run env (World.start c) ms = some w ∧ win mde env w .agg = true ∧ wonAgg (upTo pc 16) mde env w = true := by
  obtain ⟨w, r, h⟩ := (Option.any_eq_true _ _).1 h
  refine ⟨_, w, r, (agg_eq ..).trans (won_of (t := 1) (u := 17) (v := 15) ?_ mde), won_of h mde⟩
  simp only [pair, Option.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  obtain ⟨n, hn, k, hk, k', hk', a, dp, e, f⟩ := h
  exact ⟨n, hn, k, hk, k', hk', a, dp, e, Bool.eq_false_iff.2 fun g => Bool.eq_false_iff.1 f (ok_mono (fun _ _ s => Bool.or_eq_true_iff.2 (.inl s)) g)⟩
def parts (k : Pack Term × List (Piece Term)) : Nat := k.2.length
/-- agg is lost, and still lost when the size clause is waived above 16 leaves -/
def Lost16 (P : Par) (Hs : Hist) (em : Bool) : Prop := ∀ mde, ¬ Meets (node P Hs em none) mde .agg ∧
  ∃ ms w, run env (World.start (node P Hs em none Term symOps)) ms = some w ∧ wonAgg (upTo (c := node P Hs em none Term symOps) parts 16) mde env w = true
abbrev fastN (P Hs em) := profF symOps (srt symOps) (coreF symOps P em Hs (srt symOps) (Rf symOps P Hs))
theorem lost_of {P Hs em} (law : Law symOps P Hs) (h : lose (fastN P Hs em) parts = true) : Lost16 P Hs em := fun mde => by
  unfold fastN at h; rw [srt_eq, Rf_eq _ P Hs law] at h
  obtain ⟨ms, w, r, a, b⟩ := lose_read (c := node P Hs em none Term symOps) h mde
  exact ⟨fun q => Bool.eq_false_iff.1 ((solo_iff fun _ => rfl).2 q _ _ _ _ w ord r) a, ms, w, r, b⟩
/-- not idle: the same run, aggOk holds on the pair -/
def keep (c : Core Term) (m : Nat) : Bool := (run env (World.start c) (scr m)).any fun w => pair w 1 (m + 2) m (aggOk env w 1 (m + 2) m)
end LedgerRules.ChainCircuits.Fast
