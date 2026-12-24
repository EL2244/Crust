import Model.PH.HeldV
import Model.SK.Cuts
import Model.PH.Mild
/-! Only disputes make notes. -/
namespace E2E.SR
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO
variable {K : Kem1}

theorem nonote_step (U : Setup) (cap : Caps) (E : Env) (np : Nat) (named : Bool) (s : RWorld K) {q : RCmd K} (h : q.isHear = false) :
    AllQ NoNote (rstep U cap E np named s q) := Hw.nt_step np named q h
theorem disk_step (U : Setup) (cap : Caps) (E : Env) (np : Nat) (named : Bool) (s : RWorld K) (q : RCmd K) :
    SK.All (fun r => ∀ p, ∀ d ∈ s.disk p, d ∈ r.2.disk p) (rctrl U cap E np named s q) :=
  (SK.L.rctrl_all U cap E np named s q).mono fun r h p d m => by
    have e : (s.wake q).disk = s.disk := by cases q <;> rfl
    exact h.grow.disk p (e ▸ m)
open SK.F SK.T in
theorem held_mild (U : Setup) : Mild U (finHeld (K := K) U) 1 := fun E o s => by
  have ln : (twins U o.1 s).length ≤ 1 := by
    cases e : twins U o.1 s with
    | nil => exact Nat.zero_le _
    | cons a l => rw [← e, (mem_twins (e ▸ List.mem_cons_self)).1]; exact Nat.le_refl _
  have fb : ∀ cd m md (h : BH K), (∀ e ∈ twins U o.1 s, Kd m h e.1 .pair ∧ Kd m h e.2 .pair) →
      FB cd U m md (fun _ _ => True) (finHeld U E o s) h 0 0 (32768 * 1) := fun cd m md h k =>
    (fb_hashP _).bind fun _ _ g0 _ => (((FB.each' (e := 0) (c := 0) (g := 4) ln fun _ g e he =>
      ((fb_runHash (((k e he).1.ext g0).ext g)).map fun _ _ _ _ => trivial).bind fun _ _ g' (_ : True) =>
        ((fb_runHash ((((k e he).2.ext g0).ext g).ext g')).map fun _ _ _ _ => trivial).map fun _ _ _ (_ : True) => trivial).map
      fun _ _ _ _ => trivial).map fun _ _ _ (_ : True) => trivial).mono fun _ => by cases md <;> decide
  refine ⟨(nt_hashP _).bind fun _ => ((nt_each (fun _ => ((nt_runHash ..).map _).bind fun _ => ((nt_runHash ..).map _).map _) _).map _).map _,
    (ne_hashP _).bind fun _ => ((ne_each (fun _ => ((ne_runHash ..).map _).bind fun _ => ((ne_runHash ..).map _).map _) _).map _).map _,
    (fb ⟨fun _ => [], fun _ => 0, fun _ => rfl, fun _ => Nat.zero_le _, fun _ _ x => nomatch x⟩ False true [] fun _ _ => ⟨nofun, nofun⟩).budgets.1,
    fun cd m md h w => fb cd m md h fun e he => ?_⟩
  obtain ⟨-, x, a, y, b, c, rfl⟩ := mem_twins he
  have k : o.1.j ∈ (U.com o.1.d).parties := List.mem_filter.2 ⟨List.mem_finRange o.1.j, decide_eq_true c.2.1⟩
  exact ⟨w.disk _ x a _ k c.2.2.1, w.disk _ y b _ k c.2.2.1⟩
theorem held_budget (U : Setup) {f : RCmd K → Nat} {m : Nat} (h : ∀ p n y, f (.hear p n y) = m) (o) : Budget f (askHeld U o) (3 * m) :=
  ⟨by rw [h]; omega, fun _ => ⟨by rw [h, h]; omega, fun _ => ⟨by rw [h, h, h]; omega, fun _ => trivial⟩⟩⟩
end E2E.SR
