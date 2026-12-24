import RecursiveGate.WideRootExec
import RecursiveGate.RootCheck
import RecursiveGate.ChildClaims
import RecursiveGate.WideChild
/-! The root check for wide ids: the wide text with its evaluator is a verifier, so verify_ok and vf_ok hold for it. -/
set_option linter.deprecated false
open Finset
namespace RecursiveGate.RootCheck
open TowerProofs TowerField CompiledCircuits RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.ProductDecider
open LedgerRules.BackendDecider (Fs)
variable {k b : ByteArray}
theorem v1W_eq (h : kOk k = true) {N : Fr FF HiddenFolds.Cl} {lt} (e : ∀ q < 3, ∀ r < 16384, Mt k (fun _ => .empty) (q + 3) (r % 64 * 256 + r / 64) = N.Mb q r) (a) {g w v : Fs} (lg : g.size = lt + 15) (lw : w.size = 8) (lv : v.size = 64) :
    φ (v1W k a g w v) = ∑ c ∈ range 64, mle (ls w) (fun j => (wf N lt).M (φ a) (ls g) (j + 256 * c)) * φ v[c]! := by
  rw [← w1W_ip (g := 14) (b := 6) (s := 5) (by omega) e _ (by rwa [ls_len]) (by rwa [ls_len]), ip4 14 6 5 (eqT _) (trunc 64 _) (eqT _) fun q => List.getD _ q 0, v1W, eqF_eq, valK_eq h (g := 14) (n := 6 + 8) (by omega)]
  refine sum_congr rfl fun q m => congrArg₂ _ (by rw [← ls_get]; simp [ls, φ_mul, φ_1, φ_0, pow_two]) (sum_congr rfl fun x c => congrArg₂ _ ?_ (congrArg₂ _ (if_pos (mem_range.1 m)).symm (funext fun y => ?_)))
  · rw [φ_eq, List.reverse_drop, ls_len, lg, show lt + 15 - (lt + 1) = 14 by omega]; simp [ls, List.drop_take, List.take_take]
  · rw [φ_eq, trunc]; split; rfl; rw [φ_hi (by omega)]
theorem wide_ok {R : RecursiveGate.Rg} {i w} (q : R.sh i = .inr w) (o : w.ok) (ko : kOk R.k = true ∧ kwOk R.k = true) (kk dm) : (wide R.k (textW kk (NodeText.sp w.s dm) (lq w.l0) (w.ls.map lq)) w.s.nb).Ok R i := ⟨by rw [Rg.s, q]; rfl, fun h B r hx z m d a b c => by
  have u := ver_wM (dm := dm) R (natOk (B := B) hx kk) o a b (c ▸ q) {} z
  unfold wide textW nm run cells at *; dsimp only at *; generalize M.run _ {} = y at *; rw [List.map_map] at *
  refine ⟨u, ?_⟩
  obtain ⟨-, ⟨⟨e1, -⟩, e2, -, e4, -⟩, ⟨e5, -⟩, -⟩ := u
  erw [c] at e1 e2 e4 e5; obtain ⟨-, l2, -, l4⟩ := pt_len _ (S := R.sh i) (q ▸ o); have t : (R.sh i).isRight := q ▸ rfl
  rw [v1W_eq ko.1 (N := R.fr i) (fun j u x v => by rw [Mt_wide ko.2 u v _ w (fun _ _ _ => []) []]; simp only [Rg.kl, q, Sum.elim_inr]) _ ((fs_len ..).trans ((len_vs _).symm.trans ((congrArg _ e2).trans (l4 t).1)))
    ((fs_len ..).trans ((len_vs _).symm.trans ((congrArg _ e4).trans l2))) ((fs_len ..).trans (fn_of e5).1), if_pos t, φ_fE, ls_fs, ls_fs, e1, e2, e4]
  exact sum_congr rfl fun j l => congrArg _ ((fs_get ..).trans ((congrFun (fn_of e5).2 j).trans (if_pos (mem_range.1 l))))⟩
#print axioms wide_ok
end RecursiveGate.RootCheck
