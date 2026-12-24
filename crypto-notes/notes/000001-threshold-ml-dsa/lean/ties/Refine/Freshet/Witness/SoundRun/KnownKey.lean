import Refine.Freshet.Witness.SoundRun.Voters
import Refine.Freshet.Proof.Carry.Win
import Refine.Nilas.Witness.Control
/-! # A known key wins by a finalization -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Result Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas.Code (value sigOf keyOf sig_zero)
open ShortLived.Witness (zeroAt accepts_zero)
open _root_.Freshet

variable [Lock] {Y : Setting}
/-- The verifier of the game takes a signature under the key vector 0, on each table. -/
theorem accepts_known (T : Y.Table) (a : Rho × Mat) (M : Bytes) :
    Accepts T a (PK.of a 0).encode M (Fips204.encodeSig (zeroAt (fun y => T (.h y)) a (Nilas.formatted [] M))) := by
  obtain ⟨s1, s2, s3⟩ := sig_zero (ct := (zeroAt (fun y => (T (.h y) : Out)) a (Nilas.formatted [] M)).ct) (by rw [zeroAt]; exact length_take48 _)
  refine ⟨s1, s2, ?_⟩
  rw [Win.keyOf_encode, show sigOf (Fips204.encodeSig (zeroAt (fun y => (T (.h y) : Out)) a (Nilas.formatted [] M))) =
    zeroAt (fun y => (T (.h y) : Out)) a (Nilas.formatted [] M) from s3]
  exact accepts_zero (fun _ => rfl) a _
end Refine.Freshet.Whole

namespace Refine.Freshet.Whole.Trio
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas.Code (value value_ok)
open Refine.RangeKeys.Spec (zeros)
open Refine.RangeKeys.Witness (zeros_len nil_nil Reach reach_pure slice_of)
variable [Lock] {s : State trio} {l : Fin 4}

theorem view0 (x : Bytes) : trio.view (M0 ++ x) = 0 := by
  have v (κ) : ((shapeOf (trio.sh κ)).terms []).viewOf (M0 ++ x) >>= ((shapeOf (trio.sh κ)).terms []).place = .ok 0 := by
    rw [show trio.sh κ = sh0 from rfl, shape0, Terms.viewOf, if_neg (by
      rintro (c | c | c)
      · simp [M0, Prepare.Witness.one, Shape.terms] at c; omega
      · exact c rfl
      · exact c rfl)]; rfl
  have e : ∃ e : Fin trio.U × ℕ, let τ := (shapeOf (trio.sh e.1)).terms []; τ.viewOf (M0 ++ x) >>= τ.place = .ok e.2 := ⟨(κ0, 0), v _⟩
  rw [Setting.view, dif_pos e]
  exact Except.ok.inj (e.choose_spec.symm.trans (v _))

theorem knownKeyWins : KnownKeyWins := fun hw => by
  obtain ⟨grp, out, s7, G, l7, b7, h⟩ := opened hw
  have hg := G.group
  obtain ⟨x, hx, k⟩ := h 0 (by decide)
  obtain ⟨s8, τ, u, l8, b, -, f, -, ⟨-, a4, -⟩, a5⟩ := vouch_step G b7 (by decide) hx k
  replace a4 : s8.votes = [] := a4.trans (silent l7 fun l hl _ _ c => let ⟨_, d, _⟩ := h l hl; nomatch d.symm.trans c).1
  have mk := marked (l7.trans l8)
  have none (c : s8.fooled ∨ s8.finals ≠ []) : False := let ⟨_, d, _⟩ := mk.1 c; List.not_mem_nil (a4 ▸ d)
  have none8 : s8.finals = [] := not_not.1 fun c => none (.inr c)
  obtain ⟨xs, run⟩ := l7.trans l8
  have l : key0.length = 1952 := by simp [key0]
  obtain ⟨zc, e1, fit⟩ := small hw (Code.cardBytes key0) (by rw [Code.card_length l]; omega)
  obtain ⟨r, er, hr⟩ := spec_imp_exists (((@cards loud ⟨4⟩ (calls loud) grp.setting ⟨hw, runs0, hg.setting⟩).1 _ (short fit)).2 grp.members 2#usize
    (hg.members ▸ Trio.fit0))
  have check : g0.m.Check loud ⟨4⟩ (vouchBody g0.m (zeros 64) (Code.oneView key0)) 2 (listHead ⟨4⟩ (.range' 1 2) ++ zeros (3309 * 2)) := by
    refine ⟨_, Code.signers_first (by omega) (zeros_len _), by decide, fun j hj => ?_⟩
    rw [show (List.range' 1 2)[j]! = j + 1 by interval_cases j <;> rfl]
    exact signed0 (by omega) (by omega) _ (by rw [signature, Refine.RangeKeys.cut_length]; omega)
  rw [e1, checkCard, Code.card_read l seed_exists.choose_spec, ok_bind, hg.members] at hr
  dsimp only at hr
  rw [Code.card_list l, if_pos (by exact check)] at hr
  rcases r with c | _
  swap; · cases hr
  have ec : cardedOf c = ⟨zeros 64, Code.oneView key0⟩ := (Except.ok.inj hr.1).symm
  obtain ⟨M, hM, -⟩ := small hw M0 (by simp [M0])
  have acc := accepts_known (Y := trio) T0 a0 (zeros 48 ++ M0)
  generalize Fips204.encodeSig _ = σ at acc
  obtain ⟨fin, hf⟩ := slice_of hw (zeros 48 ++ σ) (by rw [List.length_append, acc.1, zeros_len]; norm_num)
  have val : @card.Carded.check (trio.X (based trio a0)) grp.setting grp.members 2#usize zc = ok (.Ok c) := by rw [based0]; exact er
  have g8 : s8.group = some grp := b.group
  have takes : (cardedOf c).Takes (Accepts T0 a0) (bytes M.val) (bytes fin.val) := by
    rw [ec, hM, hf]
    refine ⟨0, by rw [Terms.viewOf, if_neg (by rintro (c | c | c) <;> first | exact c rfl | simp [M0, Code.oneView] at c)]; rfl,
      by rw [List.length_append, acc.1, zeros_len], ?_⟩
    rw [List.take_left' (zeros_len 48), List.drop_left' (zeros_len 48), show (Code.oneView key0).keyFor 0 = key0 from Code.key_first l,
      show key0 = (PK.of a0 0).encode from (show (PK.of (ρ0, 0) 0).encode = _ from Prepare.Witness.key_zero).symm]
    exact acc
  have win : Short zc.val ∧ ∃ grp ∈ s8.group, match value (@card.Carded.check (trio.X (based trio a0)) grp.setting grp.members 2#usize zc) with
      | .none => True
      | some (.Err _) => False
      | some (.Ok c) => let c := cardedOf c; (∃ κ, c.terms.note = (shapeOf (trio.sh κ)).note) ∧ (c.tab ++ c.terms.bytes ∉ s8.vouched ∨
          c.Takes (Accepts T0 a0) (bytes M.val) (bytes fin.val) ∧ (Finset.univ.filter fun i => i ∉ trio.C ∧
            (i, c.terms.keyFor (trio.view (bytes M.val)), bytes M.val) ∈ s8.finals).card < trio.s.n - 2 * trio.s.f) := by
    refine ⟨short fit, grp, g8, ?_⟩
    rw [value_ok val]
    refine ⟨⟨κ0, by rw [ec, shape0]; rfl⟩, .inr ⟨takes, ?_⟩⟩
    rw [none8, Finset.filter_eq_empty_iff.2 fun i _ hi => List.not_mem_nil hi.2]
    exact (by decide : 0 < 4 - 2 * ((4 - 1) / 3))
  refine ⟨trio, T0, a0, k0, xs ++ [], s8, ⟨2#usize, zc, M, fin⟩, trio_ok hw, k0_drawn, (run [] _ (reach_pure _)).fixed, b.sound, b.whole, none8, a4,
    fun c => none (.inl c), fun c => mk.2 c b.tried, b.fair, ⟨grp, g8, c, val, ?_, by rw [ec]; rw [f.tab, f.terms] at a5; exact a5, takes⟩, ?_⟩
  · rw [ec, hM, ← List.append_nil M0, view0]
    exact (Code.key_first l).trans (show (PK.of (ρ0, 0) 0).encode = _ from Prepare.Witness.key_zero).symm
  unfold Forged
  repeat first | exact win | refine .inr ?_

end Refine.Freshet.Whole.Trio
