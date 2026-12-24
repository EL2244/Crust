import LedgerRules.SlotPrivacyNotions
import LedgerRules.RunsInStep
/-! The model slot hGap meets PLaw under every order, given P.Ok, and P.lag = 0 when two is true. -/
namespace LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Criterion LedgerRules.Criterion.TwoOrders List
variable {P : Par} {two : Bool} {R : Nat}
theorem nrm_hGap : nrm P (hGap P two R) = hGap P two R := by krfl
theorem designH_hGap : designH P (hGap P two R) = design P two R := by unfold designH; rw [nrm_hGap]; rfl
def hGap_lawGap (hP : P.Ok) (hl : two = true → P.lag = 0) : Law1 P (hGap P two R) fun _ => True where
  sound o ho hn := hGap_sound o two hP R ho hn hl
  pub := hGap_pub two R
  nat := hGap_nat P two R
  doc := Laws.hGapdoc P two R
  map := mapWin
  map_doc f s := by simp only [hGap, mapWin, n_fr, dmap_list, dmap_ws, map_cons, map_nil]
  map_init f := by simp [hGap, mapWin, mapFr, Fr.new]
  step_nat h s t v := step_nat h two s t v
  root_nat h s := froot_nat h _ _
  step_perm l s t v v' s1 g e := by
    obtain ⟨u, a, _⟩ := bind_ok.1 e
    obtain ⟨x, y⟩ := (file_all hP).1 ⟨u, a⟩
    obtain ⟨u', z⟩ := (file_all hP).2 ⟨fun d m => x d (g.symm.subset m), g.pairwise y fun k d n q => k d q.1 ⟨n, q.2⟩⟩
    exact ⟨_, bind_ok.2 ⟨u', z, rfl⟩⟩
  step_re g s t v a h := by
    show (v.pairs.foldlM _ _ >>= _) = (v.pairs.foldlM _ _ >>= _)
    cases e : v.pairs.foldlM (Win.file P two t) s with
    | error => rfl
    | ok u =>
      have := (winQ.1 (fileQ e h a)).1
      show Except.ok _ = Except.ok _
      rw [file_re g this.1, file_re g this.2.1]; krfl
  chk_re g c hr x ps _ h := chk_re g c hr x ps h
  chk_mono h a := chk_mono hP h a
  build_re g c _ ho _ _ _ _ _ h e := build_re g c ho h e
  build_ok {_ _ o} ho hn _ _ _ _ r l b e _ := (hGap_law o two hP R ho hn hl).build_ok r l b e (run_wide r)
def hGap_plaw (hP : P.Ok) (hl : two = true → P.lag = 0) : PLaw P (hGap P two R) fun _ => True := cast (by rw [PLaw, nrm_hGap]) (hGap_lawGap hP hl)
theorem countO_all {D mde A L} : CountO D (fun _ => True) mde A L ↔ Count D mde A L := by
  simp only [CountO, Count, FrO, Fr, true_and, true_imp_iff]
end LedgerRules.PassiveSlot
