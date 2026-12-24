import MoulinProg.KEngD
import MoulinProg.KEngR
/-! The two engines. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical

theorem small_of {R : Par} (up : ¬ R.pk) (ok : R.Ok) : esK R < 2 ^ 30 ∧ mxK R < 2 ^ 28 := by
  have G := geo up ok; have l := G.len
  have c := counts up ok
  refine ⟨Nat.lt_of_le_of_lt (Nat.sub_le ..) ?_, ?_⟩
  · have y := lay R
    have : oE R ≤ oC R + chkSec R.M2 := by unfold oE; split <;> omega
    unfold chkSec at this; omega
  · have w : 2 ≤ R.wd := by omega
    have a1 := ndeal_le (c := R.cntP false) w; have a2 := ndeal_le (c := R.cntP true) w
    have a3 := ndeal_le (c := R.cntQ false) w; have a4 := ndeal_le (c := R.cntQ true) w
    have b1 := Nat.mul_le_mul (show R.D.length - R.f - 1 ≤ 128 by omega)
      (show 6 * ndeal (R.cntP false) R.wd + 3 * ndeal (R.cntQ false) R.wd ≤ 150000 by omega)
    have b3 := Nat.mul_le_mul (show R.places.length - R.f - 1 ≤ 256 by omega)
      (show 6 * ndeal (R.cntP true) R.wd + 3 * ndeal (R.cntQ true) R.wd ≤ 20000 by omega)
    unfold mxK
    omega
theorem squares_le {R : Par} (kb : KB R) (ok : R.Ok) : lenP (R.sumLen 1).1 ≤ mxK R := by
  have m : 200000 ≤ mxK R := Nat.le_max_left ..
  obtain ⟨l, k⟩ := lensK (kb.key ok) ok
  unfold Par.sumLen
  rw [if_neg kb.ene, if_neg kb.eup, k, l, if_pos (by omega)]
  show lenP 13778 ≤ _
  unfold lenP; omega
theorem first_of (O : Oracle) {o : Ops} (hO : Tied O o) {R : Par} {i rid v key px sx res hd ks} (up : ¬ R.pk) (hh : HdrK R i hd px sx)
    (hk : Keys o R i rid v.s key hd ks) (h1 : res.size = 4) (h2 : rd res 0 ≤ 40000) {St : Vec → Vec → Prop} (h : ∀ a b, St a b) :
    j_firstK.Does O [] [px, sx, res, hd, ks] fun _ out => HdrK R i hd (out 0) (out 1) ∧ St (out 0) (out 1) ∧
      Wrote (R.send v key i []) [] (rd res 0) (mxK R) hd (out 1) (out 2) :=
  (firstK_spec O hO up hh hk h1 h2).mono fun _ _ ⟨a, b, c⟩ => ⟨hh.kkeep (by rw [a]) (a ▸ hh.bpx) b.1 b.2.1 (Nat.le_refl _), h _ _, c⟩
noncomputable def engK : Engine KB j_sizeK j_planK j_firstK j_nextK where
  ep _ := 384
  es := esK
  mx := mxK
  St o R i s _ k tr px sx := StK o R i s k tr px sx
  small _ kb ok := ⟨by decide, (small_of kb.eup ok).1, (small_of kb.eup ok).2, fun _ => squares_le kb ok⟩
  size_spec O _ _ _ _ kb ok h1 hh := sizeK_spec O kb.eup ok hh h1
  plan_spec O _ _ _ _ _ _ kb ok hh h1 h2 h3 := planK_spec O kb.eup ok hh h1 h2 h3
  frame _ _ _ _ _ _ _ _ _ _ _ _ hh S a b c d := have w := HdrK.words hh
    S.keep hh.ok ⟨a, fun n _ e => c n (by omega)⟩ ⟨b, fun n e e' => d n e (by omega)⟩
  first_spec O _ hO R _ _ _ _ _ _ _ _ _ _ kb hh hk h1 h2 _ _ := first_of O hO kb.eup hh hk h1 h2 fun _ _ =>
    have k : 1 ≤ R.k := by have := kb.ek_eq hh.ok; omega
    ⟨kb, nofun, nofun, fun e => absurd e (by simp; omega), fun e => absurd e (by simp; omega)⟩
  next_spec O _ hO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ kb hh hk S ht h9 L h1 h0 hρ e1 e2 e3 hdi :=
    nextK_spec O hO kb hh hk S ht h9 L h1 h0 hρ e1 e2 e3 hdi
noncomputable def engR : Engine (fun R => R.kind = .reshare) j_sizeK j_planK j_firstK j_nextR where
  ep _ := 384
  es := esK
  mx := mxK
  St _ R i s _ _ tr px sx := StR R i s tr px sx
  small R hr ok := ⟨by decide, (small_of (resh_up hr) ok).1, (small_of (resh_up hr) ok).2, fun _ => by
    unfold Par.sumLen; rw [if_pos hr]; exact Nat.zero_le _⟩
  size_spec O _ _ _ _ hr ok h1 hh := sizeK_spec O (resh_up hr) ok hh h1
  plan_spec O _ _ _ _ _ _ hr ok hh h1 h2 h3 := planK_spec O (resh_up hr) ok hh h1 h2 h3
  frame _ _ _ _ _ _ _ _ _ _ _ _ hh S a b c d := have w := HdrK.words hh
    S.keep ⟨a, fun n _ e => c n (by omega)⟩ ⟨b, fun n e e' => d n e (by omega)⟩
  first_spec O _ hO _ _ _ _ _ _ _ _ _ _ _ hr hh hk h1 h2 _ _ := first_of O hO (resh_up hr) hh hk h1 h2 fun _ _ => ⟨nofun, nofun, nofun⟩
  next_spec O _ hO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr hh hk S ht h9 L h1 h0 hρ e1 e2 e3 _ :=
    nextR_spec O hO hr hh hk S ht h9 L h1 h0 (by rw [size_of_toList hρ]; simp [rhoBytes, tab]) e1 e2 e3
end Threshold.JPf
