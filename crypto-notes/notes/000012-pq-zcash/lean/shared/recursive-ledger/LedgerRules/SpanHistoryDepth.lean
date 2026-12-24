import RecursiveNode.HashSignerHeightEnd
/-! The recursive design's list D on bytes, and the depth of the history files from the space in the rows. -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows List
variable (net : UInt64) (chid pk : W4) (Kp : List U → W4)
/-- a BLAKE3 call, or a well-formed history call -/
def domD (a : Safe.Call W4) : Prop := ((a.1 < 64 ∨ 68 < a.1) ∧ a.1 < 2 ^ 64) ∨ WfQuad a.1 a.2
def encD (a : Safe.Call W4) : List W4 ⊕ List U := if a.1 < 64 ∨ 68 < a.1 then .inl (b3in net chid a) else .inr (lanesQuad pk a.1 a.2)
/-- Q, or the finder on D gives two distinct inputs with one value (BLAKE3, Kp, or one of each) or a zero value -/
def BrkD (D : Cs W4) (Q : Prop) : Prop := let o := opsQuadK net chid pk Kp; OrBreak (Sum.elim ByteBridge.hash Kp) (encD net chid pk) o.H (zero o) D ([] : List Unit) (fun _ => []) Q
variable {net chid pk Kp}
theorem brkD {D Q} (d : ∀ a ∈ D, domD a) (h : NC (opsQuadK net chid pk Kp).H (zero (opsQuadK net chid pk Kp)) D → Q) : BrkD net chid pk Kp D Q := by
  have w : ∀ {t xs}, WfQuad t xs → ¬ (t < 64 ∨ 68 < t) := fun h => by cases h <;> decide
  refine (orBad fun n => h (n.mono (subset_append_left ..))).enc domD (fun a => ?_) (fun a b x y e => ?_) d nofun
  · rintro (x | x); · rw [encD, if_pos x.1]; exact opsQuad_other _ _ _ _ x.1 _
    rw [encD, if_neg (w x)]; exact (Safe.readsQuad net chid pk Kp).g a x
  obtain x | x := x <;> obtain y | y := y
  · rw [encD, encD, if_pos x.1, if_pos y.1] at e; have := input_inj x.2 y.2 (congrArg (·.flatMap w4.enc) (Sum.inl.inj e)); exact Prod.ext this.2.2.2.1 this.2.2.2.2
  · rw [encD, encD, if_pos x.1, if_neg (w y)] at e; cases e
  · rw [encD, encD, if_neg (w x), if_pos y.1] at e; cases e
  · rw [encD, encD, if_neg (w x), if_neg (w y)] at e; exact (Safe.readsQuad net chid pk Kp).inj a b x y (Sum.inr.inj e)
variable {P : Par} {a : Nat} {v : Nat → Dial} {k : DialOk P v} {Ln ch s} (h : NodeO (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp a k).sch Ln ch s)
include h
theorem dom_all {dp as D0 β} {Q : List β} {e : β → Ev W4} {Pt : β → Par} {p : β → Pack W4} {st : β → List (StStep W4)} (d : ∀ c ∈ D0, domD c) : let o := opsQuadK net chid pk Kp; let vs := viewsM o P (ch.map (Fam.mb o))
    ∀ c ∈ ((range (3 + dp)).map fun j => ca (emp o j) (emp o j)) ++ (ancsC o P as ++ filesCQuad o false (setOf P false vs) (P.x vs.length)) ++ (Q.flatMap (fun y => (e y).own o (Pt y) 4094 (p y) ++ (st y).flatMap (·.calls o a 1)) ++ D0), domD c := by
  intro o vs
  have t : ∀ {l : Cs W4}, T2 l → ∀ c ∈ l, domD c := fun u c m => .inl (by have := u c m; omega)
  refine forall_mem_append.2 ⟨forall_mem_append.2 ⟨forall_mem_map.2 fun _ _ => .inl (by simp [ca]), forall_mem_append.2 ⟨fun c m => .inl ?_, fun c m => .inr ?_⟩⟩,
    forall_mem_append.2 ⟨forall_mem_flatMap.2 fun _ _ => forall_mem_append.2 ⟨t own_t2, forall_mem_flatMap.2 fun s _ => t (st_t2 s)⟩, d⟩⟩
  · have := (show Tg (ancsC o P as) by unfold ancsC LedgerRules.ChainCircuits.ancC rootCalls tag; tg) c m; unfold ledgerTag at this; omega
  have sp := h.split.1.spec (Fam.sch_ok _) P ((v 0).h P)
  have rm : _ < 2 ^ P.dH := sp.n ▸ sp.room
  refine calls_wf' net chid pk Kp (d := 0) (rs := []) ?_ nofun c (mem_append_left _ m)
  refine Nat.div_le_of_le_mul (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_le_of_lt (by simp only [vs, o]; omega) rm)) ?_)
  show _ ≤ 2 ^ P.lgE * 2 ^ 24
  rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by have := k.base.2; omega)
theorem fitD {d} (wd : ∀ t, (v t).p.room ≤ wideQuad P false d) (y) : (setOf P false (viewsM (opsQuadK net chid pk Kp) P (ch.map (Fam.mb (opsQuadK net chid pk Kp)))) y).length / 3 < 4 ^ (d + 1) := by
  obtain ⟨⟨_, _, r, -⟩, -⟩ := node_ctx (k := k) h 0
  obtain ⟨_, r', -⟩ := runQuad_hist (two := false) _ (k.each 0).1 nofun r
  exact file_fits (P := upP P (v 0).par) _ (k.each 0).1 (run_inv _ false (k.each 0).1 r') (h.split.1.wide (Fam.sch_ok _) fun t _ => wd t) y
end LedgerRules.RecursiveRows.RecursiveSoundness
