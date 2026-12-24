import Model.PP.CoreSend
import Model.PP.CoreOut
import Model.PP.CoreOpen
import Model.PP.CoreFill
namespace E2E.PP
open Lean.Grind MM Fields Classical
open E2E.PE (mem_hon)

theorem coins_ok {R : Par} (h : R.Ok) (k : R.pk) {t : RunSt} {c0 : List Common} (S : Struct R t c0) : CoinsOk R c0 := by
  have len : ∀ r, r ≤ 16 → (c0.take r).length = r := fun r hr => by rw [List.length_take, S.len]; omega
  exact ⟨((S.tests 10 (by omega)).1.2.1 (len 10 (by omega))).2.2,
    fun j h1 h2 => ((S.tests 14 (by omega)).1.2.2.2.1 (len 14 (by omega))).2 j h1 ((Φ_eq h k c0).2 ▸ h2)⟩

theorem mvW_eq (R : Par) (sW : Id → Nat → FP) (b b' : Nat → FP) (j : Id) (n : Nat) :
    mvW R sW b b' j n = sW j n + (b' n - b n) * ell ptP R.cOld (ptP j) := rfl

theorem coreSpec {R : Par} (h : R.Ok) (k : R.pk) : StCore R := fun t c0 S =>
  have O := openSpec h k
  have C := coins_ok h k S
  (fillSpec h k c0 C).elim fun F => ⟨{
    Tg := Tg R c0
    fillS := F.fillS
    fillW := F.fillW
    fillQ := F.fillQ
    fillS_low := F.fillS_low
    fillW_low := F.fillW_low
    fillQ_low := F.fillQ_low
    fill_target := F.fill_target
    target_unique := fun _ _ _ _ _ _ _ T T' l1 l2 l3 =>
      have u := F.unique _ _ _ _ _ _ _ _ _ T T' l1 l2 l3
      ⟨funext fun n => funext fun g => if c : n < Packed.Lay.nS R.task + 8 ∧ g < R.kap then u.1 n g c.1 c.2
          else (if_neg c).trans (if_neg c).symm,
        funext fun n => if c : n < Packed.Lay.nW R.task + 8 then u.2.1 n c else (if_neg c).trans (if_neg c).symm,
        funext fun n => if c : n < R.task.n2 then u.2.2 n c else (if_neg c).trans (if_neg c).symm⟩
    ret := ret_same
    core := core R t c0
    core_far := core_far
    core_inj := fun a' b' c' ω₁ ω₂ _ _ e1 e2 e3 _ N => core_inj a' b' c' ω₁ ω₂ e1 e2 e3 N
    core_sh := fun _ _ _ _ _ g T N => ⟨fun _ hn _ hj => (sh_W h k g O T N (hon_sub hj) hn).trans (mvW_eq ..),
      fun _ hn _ hj => sh_Q h k g O T N (hon_sub hj) hn⟩
    core_good := fun _ _ _ _ _ g T N => core_good h k g O T N
    core_send := fun _ _ _ _ _ g T N => core_send h k g O T N S C.1
    core_peek := fun _ _ _ _ _ g T N => core_peek h k g O T N
    out_fit := fun _ g => out_fit h k g
    out_move := fun _ _ _ _ _ g T N _ hi =>
      out_move h k (fun _ hn => (sh_W h k g O T N (hon_sub hi) hn).trans (mvW_eq ..)) fun _ hn => sh_Q h k g O T N (hon_sub hi) hn }⟩

end E2E.PP
