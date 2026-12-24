import Model.S2.BoxE2
namespace E2E.S2.Bx
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2
set_option linter.unusedSectionVars false
variable {K : Kem1} {R : OReg K} {zs : List (Call K)}
variable {Ψ : Fam R}

theorem Wf_lazyAll (hn : zs.Nodup) {e : Rat} (he : 0 < e) (G : QP R (Call K) Big Bool) (Ψ : Fam R) (l : List (Call K)) (t : Tab K)
    (hz : ∀ x ∈ l, look t x = none → x ∈ zs) : Wf (univ Big) zs G Ψ t ≤ (1 + e) * (lazyAll l t).E (fun t' => Wf (univ Big) zs G Ψ t') +
      (1 + e⁻¹) * Skel.lsum zs fun x => if x ∈ l ∧ look t x = none then Dx (univ Big) zs x Ψ else 0 :=
  E.Wf_lazyAll hn he G Ψ l t hz
theorem Dx_meas {β : Type} (I : Ins R β) (x : Call K) :
    Skel.lsum I.l (fun o => Dx (univ Big) zs x fun g => R.app (I.M o) (Ψ g)) ≤ Dx (univ Big) zs x Ψ :=
  E.Dx_meas I x
theorem Dx_cut_ne {x z : Call K} (h : z ≠ x) :
    Skel.lsum (univ Big) (fun b => Dx (univ Big) zs z (cut (fun g => g x) b Ψ)) ≤ Dx (univ Big) zs z Ψ :=
  E.Dx_cut_ne h
theorem Dx_cut_self (hn : zs.Nodup) {x : Call K} (hx : x ∈ zs) :
    Skel.lsum (univ Big) (fun b => Dx (univ Big) zs x (cut (fun g => g x) b Ψ)) ≤ Dx (univ Big) zs x Ψ + 4 * Nf (univ Big) zs Ψ :=
  E.Dx_cut_self hn hx
theorem Dx_qry (hn : zs.Nodup) (u t : Tab K) {x : Call K} (hx : x ∈ zs) :
    Dx (univ Big) zs x (fun g => R.orc (Q.over u (Q.over t g)) (Ψ g)) ≤
      Dx (univ Big) zs x Ψ + 4 * (tabs (univ Big) R.y0 zs).E fun g => R.nrm (msk x (Ψ g)) :=
  E.Dx_qry hn u t hx
theorem msk_out {x : Call K} (hx : x ∉ R.pts) (v : R.V) : R.nrm (msk x v) = 0 :=
  E.msk_out hx v
theorem pt_mem (b : R.B) : R.pt b ∈ R.pts :=
  E.pt_mem b
theorem Dx_const (x : Call K) (v : R.V) : Dx (univ Big) zs x (fun _ => v) = 0 :=
  E.Dx_const x v
theorem Dn_read (hn : zs.Nodup) (t : Tab K) (x : Call K) :
    Skel.lsum (univ Big) (fun b => Dn (univ Big) zs t (cut (fun g => g x) b Ψ)) ≤ Dn (univ Big) zs t Ψ + 4 * Nf (univ Big) zs Ψ :=
  E.Dn_read hn t x
theorem Dn_qry' (hn : zs.Nodup) (u t t' : Tab K) :
    Dn (univ Big) zs t (fun g => R.orc (Q.over u (Q.over t' g)) (Ψ g)) ≤ Dn (univ Big) zs t Ψ + 4 * Nf (univ Big) zs Ψ :=
  E.Dn_qry' hn u t t'

end E2E.S2.Bx
