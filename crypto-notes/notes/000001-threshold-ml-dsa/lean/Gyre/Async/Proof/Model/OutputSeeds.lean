import Gyre.Async.Proof.Model.OutputTrue

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Output

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A}

theorem d_lt_honest {r : Committee P} (h : c.committeeOk r = true) :
    r.d < r.n - r.f ∧ r.n - r.f ≤ (r.ps.filter fun p => !c.cor p).length := by
  obtain ⟨-, hf, ht, htn, -, hc⟩ := committeeOk_spec c h
  have hl := List.length_eq_length_filter_add (l := r.ps) c.cor
  unfold Committee.d Committee.a
  unfold Committee.n at *
  omega

theorem held_committeeOk (H : Hyps c σ) {o : Out P A} (hheld : σ.Had (.holds o)) : c.committeeOk o.body.committee = true := by
  obtain ⟨hJ, hro, -, -, x, hx, -, -, -, acks, -, -, -, hfix, -, -, -⟩ := H.shown o hheld
  obtain ⟨-, hk, -⟩ := held_log H.inv (show σ.Had (.held (.fix o.sid acks)) from ⟨x, hx, hfix⟩)
  exact hro ▸ (H.joinedOk o.sid hJ).2.1 hk

theorem seeds_fix (H : Hyps c σ) : c.SeedsFixKey Faults.none σ := by
  intro hBits o hheld
  have hok := held_committeeOk H hheld
  obtain ⟨hgen, -, ys, hys, hkey, sh, ⟨hpoly, hpass⟩, hread⟩ := held_true H hBits _ o rfl hheld
  refine ⟨(d_lt_honest hok).1, (d_lt_honest hok).2, hgen, ys, hys, hkey, sh, fun j p hj hc => ⟨hread j p hj hc,
    hpass j (party'_mem (show o.sid.hd.target.party j = some p from (H.shown o hheld).2.1 ▸ hj))⟩, fun js hjs hlen _ k hk => ?_⟩
  simp only [positionSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hjs
  obtain ⟨-, -, -, -, hN, -⟩ := committeeOk_spec c hok
  rw [interp_of_isPoly c.I hjs.1 (fun l hl => by have := (hjs.2 l hl).2; omega) (hpoly k hk).1 hlen 0]
  exact (hpoly k hk).2

end Output

namespace Ctx

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

theorem noLuck_seedsFixKey (c : Ctx K A P) (hS : c.Always c.HeldShown) (hJ : c.Always c.JoinedOk)
    (hD : c.Always State.OneDecision) (hF : c.AlwaysNoLuck (c.OneFamily Faults.none))
    (hT : c.AlwaysNoLuck (c.DecodedTrue Faults.none)) : c.AlwaysNoLuck (c.SeedsFixKey Faults.none) :=
  fun hG σ hR hL => Output.seeds_fix
    ⟨hG, Output.inv_reach c hR, hS hG σ hR, hJ hG σ hR, hD hG σ hR, hF hG σ hR hL, hT hG σ hR hL⟩

end Ctx

end Gyre.Async
