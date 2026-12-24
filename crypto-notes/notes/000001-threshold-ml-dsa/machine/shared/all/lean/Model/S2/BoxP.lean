import Model.S2.BoxE
import Model.S2.BoxP3
namespace E2E.S2.Bx
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2
set_option linter.unusedSectionVars false
variable {K : Kem1} {R : OReg K} {zs : List (Call K)} {cd : Codec} {nk cm : Nat}
variable {q : BQ K} {f : BA K → TT R} {h : BH K} {Ψ : Fam R} {r : RS K}
open Pl

theorem FR_fn (T : TT R) (h : BH K) (Ψ : Fam R) : FnN (Nf (univ Big) zs Ψ) (FR zs cd nk cm T h Ψ) :=
  ⟨fun r r' s => (Wf_congr _ Ψ s.ro).trans
      (E_congr _ fun g => PV_congr (· ∈ zs) T h (setRo r []) (setRo r' []) _ _ _ (same_strip (r := r) (r' := r') s) rfl),
   fun _ => Wf_nonneg _ _ _, fun _ => Wf_le _ _ _⟩
theorem FR_unfair (hf : ¬ Fair cd h q) : FR zs cd nk cm (.ask q f) h Ψ r = 0 := Pl.FR_unfair hf
theorem FR_out {x : Call K} (hx : x ∈ rds r.1 q) (hz : x ∉ zs) : FR zs cd nk cm (.ask q f) h Ψ r = 0 := by
  by_cases hf : Fair cd h q
  · exact (E_congr _ fun g => (PV_step (· ∈ zs) hf).trans (asks_out _ _ _ _ _ (reads_asks r.1 q) x hx hz)).trans (E_zero _)
  · exact Pl.FR_unfair hf
theorem FR_cut (T : TT R) {x : Call K} (hx : look r.1.ro x = none) : FR zs cd nk cm T h Ψ r =
    Skel.lsum (univ Big) fun b => FR zs cd nk cm T h (cut (fun g => g x) b Ψ) (setRo r ((x, b) :: r.1.ro)) :=
  Wf_cut full_big _ Ψ hx
theorem FR_rows (hn : zs.Nodup) {e : Rat} (he : 0 < e) (T : TT R) (l : List (Call K)) (hz : ∀ x ∈ l, look r.1.ro x = none → x ∈ zs) :
    FR zs cd nk cm T h Ψ r ≤ (1 + e) * (lazyAll l r.1.ro).E (fun t => FR zs cd nk cm T h Ψ (setRo r t)) +
      (1 + e⁻¹) * Skel.lsum zs fun x => if x ∈ l ∧ look r.1.ro x = none then Dx (univ Big) zs x Ψ else 0 := Wf_lazyAll hn he _ Ψ l _ hz
theorem FR_fill (hn : zs.Nodup) {e : Rat} (he : 0 < e) : FR zs cd nk cm (.ask q f) h Ψ r ≤ (1 + e) ^ (rds r.1 q).length *
    (stepF zs cd nk cm q f h Ψ r + (1 + e⁻¹) * Skel.lsum (rds r.1 q) fun x => if look r.1.ro x = none ∧ x ∈ zs then Dx (univ Big) zs x Ψ else 0) :=
  Pl.FR_fill hn he
theorem FR_peek_some {x : Call K} {b : Big} (hx : look r.1.ro x = some b) :
    FR zs cd nk cm (.ask (.ro x) f) h Ψ r ≤ FR zs cd nk cm (f (.big b)) ((.ro x, .big b) :: h) Ψ r :=
  E_mono _ fun g => by
    have := PV_ro (zs := zs) (cd := cd) (nk := nk) (cm := cm) (f := f) (h := h) (r := r) (Q.over r.1.ro g) (Ψ g) x
    rw [show Q.over r.1.ro g x = b by unfold Q.over; rw [hx]; rfl] at this
    exact this
theorem FR_peek_none {x : Call K} (hx : look r.1.ro x = none) : FR zs cd nk cm (.ask (.ro x) f) h Ψ r ≤
    Skel.lsum (univ Big) fun b => FR zs cd nk cm (f (.big b)) ((.ro x, .big b) :: h) (cut (fun g => g x) b Ψ) r := by
  refine Rat.le_trans (E_mono _ fun g => ?_) (le_of_eq' (E_cut full_big.nodup (fun g : Call K → Big => g x) (fun g => full_big.all _) _
    (fun b g v => ev (Q.over r.1.ro g) ind (plainT cd nk cm (f (.big b)) false (· ∈ zs) ((.ro x, .big b) :: h) (setRo r [])) v)
    (fun _ _ => ev_zero _ _ _) Ψ))
  have := PV_ro (zs := zs) (cd := cd) (nk := nk) (cm := cm) (f := f) (h := h) (r := r) (Q.over r.1.ro g) (Ψ g) x
  rw [show Q.over r.1.ro g x = g x by unfold Q.over; rw [hx]; rfl] at this
  exact this
theorem FR_ret (x : Bool) : FR zs cd nk cm (.ret x : TT R) h Ψ r = Nf (univ Big) zs Ψ * ind x := Wf_ret x Ψ _
theorem FR_coin {β : Type} (d : Dist β) (k : β → TT R) : FR zs cd nk cm (.coin d k) h Ψ r = d.E fun b => FR zs cd nk cm (k b) h Ψ r :=
  Wf_coin d (fun b => plainT cd nk cm (k b) false (· ∈ zs) h (setRo r [])) Ψ _
theorem FR_meas {β : Type} (I : Ins R β) (k : β → TT R) :
    FR zs cd nk cm (.meas I k) h Ψ r = Skel.lsum I.l fun o => FR zs cd nk cm (k o) h (fun t => R.app (I.M o) (Ψ t)) r :=
  Wf_meas I (fun o => plainT cd nk cm (k o) false (· ∈ zs) h (setRo r [])) Ψ _
theorem FR_qry {e : Rat} (he : 0 < e) (u t' : Tab K) (T : TT R) : FR zs cd nk cm (.qry u T) h Ψ r ≤
    (1 + e) * FR zs cd nk cm T h (fun t => R.orc (Q.over u (Q.over t' t)) (Ψ t)) r + (1 + e⁻¹) *
      (4 * (tabs (univ Big) R.y0 zs).E fun t => Skel.lsum R.uB fun b =>
        (if look r.1.ro (R.pt b) = look t' (R.pt b) then 0 else 1) * (Ψ t b * Ψ t b)) := by
  have a : FR zs cd nk cm (.qry u T) h Ψ r = Wf (univ Big) zs (.qry u (plainT cd nk cm T false (· ∈ zs) h (setRo r []))) Ψ r.1.ro :=
    E_congr _ fun g => (PV_qry (· ∈ zs) u T).trans (by rw [show (setRo r []).1.ro = [] from rfl, over_nil]; rfl)
  rw [a]; exact Wf_qry he _ Ψ u _ t'

end E2E.S2.Bx
