import LedgerRules.HonestLogTableDecode
/-! The child's closed instance: on the log of the honest provers' real calls (the one log of the recursive design's instance, in the child's bundles) the good event AllK holds. -/
set_option linter.deprecated false
namespace CompiledCircuits.HistoryLog
open TowerField TowerProofs TowerProofs.ChildLayoutSteps CompiledCircuits.MaskedVerifierText RecursiveGate RecursiveGate.HonestCodewords LedgerRules.ChainCircuits List
open CompiledCircuits.HiddenChild hiding In
open CompiledCircuits.HiddenVerifierText (Bd On)
local notation "ψ" => RecursiveVerifier.ProductDecider.φ
theorem hold_ok {L} (h : hold L = true) : L.Holds := by
  have e : memo (RecursiveGate.par L.R fun n => tab 512 (L.T n)) L = L := by
    unfold memo; congr 1; funext n a; split; swap; rfl
    rw [Array.getD_eq_getD_getElem? (i := n), par_get, if_pos (And.left ‹_›), Option.getD_some, tab_get _ _ (And.right ‹_›)]
  simp only [hold, e, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at h
  refine L.chk_holds (Bool.and_eq_true_iff.2 ⟨all_eq_true.2 fun i m => ?_, h.2⟩)
  have m := mem_range.1 m
  have := of_decide_eq_true (all_eq_true.1 (h.1 _ (Array.mem_of_getElem? ((par_get _ _ (i % 16)).trans (if_pos (by omega))))) (i / 16) (mem_range.2 (by omega)))
  rw [Nat.div_add_mod] at this; exact this m
variable {σ s : ℕ → K}
theorem look_eq : ∀ {b : Bd} {c}, On σ b → (b.lookup c).isSome = true → σ c = look b c
  | y :: b, c, o, h => by
    unfold look at *; rw [lookup_cons] at h ⊢; split at h
    exacts [(beq_iff_eq.1 ‹_›).symm ▸ o _ (.head _), look_eq (fun e m => o e (.tail _ m)) h]
def Ag (σ s : ℕ → K) (r : List ChildOpening.Ro) : Prop := ∀ x ∈ r, ∀ c ∈ x.1 ++ range' (256 * x.2.b + 180) 4, σ c = s c
theorem cvX_eq {r} (h : Ag σ s r) : ChildOpening.cvs σ r = (cvX s r).map ψ := by
  rw [cvX, map_map]; exact map_congr_left fun x m => by rw [MaskedVerifierText.cw, map_congr_left fun c u => h x m c (mem_append_right _ u)]; rfl
theorem rcX_eq : ∀ l C r, Ag σ s r → ChildOpening.rcd σ (C.map (·.map ψ)) l r = ((rcX s C l r).1.map (·.map ψ), (rcX s C l r).2)
  | f :: l, C, _ :: _ :: r, h => by
    have h : Ag σ s r := fun x m => h x (.tail _ (.tail _ m))
    rw [ChildOpening.rcd, rcX, ← rcX_eq l _ _ fun x m => h x (mem_of_mem_drop m), cvX_eq fun x m => h x (mem_of_mem_take m), map_append]; rfl
  | _, _, [], _ => by simp only [ChildOpening.rcd, rcX]; rfl
  | [], _, x :: _, h | _ :: _, _, [x], h => congrArg (Prod.mk _) (map_congr_left fun c u => h x (.head _) c (mem_append_left _ u))
variable {E : Array Cx} {find : UInt64 → ℕ} {pk : W4} {P : List Pf}
theorem one_ok {t p a D cl} (H : Lst E find D cl) (h : oneB E find pk t p = true) (b : bndX t.sp p.c.reverse ⊆ a) (o : On σ a) : let x := (pc t).map σ
    ∃ f, DecU [HiddenFolds.s1, HiddenFolds.s2] HiddenFolds.s0 64 8 54 ((rts (hf t) (p.c.map zc)).mapIdx ((hf t).fmt.tab D ())) (x, ChildOpening.recOf σ (rounds t.sp [])) f ∧ (ChildWeights.tabOf 14 pk x ((RH pk).W f)).Holds := by
  simp only [oneB, Bool.and_eq_true, decide_eq_true_eq, all_eq_true, forall_mem_append] at h
  obtain ⟨⟨⟨⟨-, u, v⟩, m⟩, d⟩, k⟩ := h; replace o : On σ _ := fun e m => o e (b m)
  have g : Ag σ _ ((rounds t.sp []).drop 370) := fun x m c n => look_eq o (v c (mem_flatMap.2 ⟨x, m, n⟩))
  rw [map_congr_left fun c n => look_eq o (u c n), ChildOpening.recOf, cvX_eq (r := HiddenChild.sl ..) fun x m => g x (mem_of_mem_drop (mem_of_mem_take m))]
  erw [rcX_eq _ [_] _ fun x m => g x (mem_of_mem_drop m)]
  exact ⟨_, decB_ok H d m, tab_eq pk _ ▸ hold_ok k⟩
attribute [local irreducible] text zs MaskedVerifierText.go okS checkAsk MaskedVerifierText.check ChildOpening.okH OmPolyForm.omOk ChildOpening.recOf DecU in
/-- The instance -/
theorem allK (k : okAll (HiddenChild.chid pk) = true) (o : OmPolyForm.omOk (HiddenChild.SP pk) = true) (h : allB E find pk P = true) {F G} (s : Same (Calls F E find) G) : Cfg.AllK pk G := fun h3 => ⟨fun z y y' ⟨c, a, b⟩ ⟨c', a', b'⟩ => by cases s.2.1 _ _ _ a a'; exact b.symm.trans b', fun w x => by
  obtain ⟨l, h⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨cl, H⟩ := lst_of s l
  have c := checkAsk_sound h3; have e := c.2.2 w x.1 x.2.2
  obtain ⟨a, y, z⟩ := MaskedVerifierText.rows_ex (fun _ _ _ _ _ _ y z => (if_pos ⟨rfl, by omega⟩).mp y) c.1 x.1 x.2.1 x.2.2 fun _ => e.1
  obtain ⟨tr, n⟩ := z.acc (fn H) [] default rfl rfl fun _ => .start
  simp only [allT, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem, all_eq_true, any_eq_true] at h
  obtain ⟨p, m, r, b⟩ := run_listed H h.1.1 h.1.2 (fun p m => by have := h.2 p m; simp only [oneB, Bool.and_eq_true] at this; exact this.1.1.1.1) n
  obtain ⟨f, d, u⟩ := one_ok H (h.2 p m) b y.1
  exact ⟨e.2, (fol k o e.1).1, f, ⟨tr, a, n, y.1, by rwa [DecW, Fmt.tabs, r]⟩, fun _ => u⟩⟩
#print axioms allK
end CompiledCircuits.HistoryLog
