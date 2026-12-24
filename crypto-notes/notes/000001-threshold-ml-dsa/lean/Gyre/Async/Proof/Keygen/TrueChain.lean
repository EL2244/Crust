import Gyre.Async.Proof.Model.OutputTrue
import Gyre.Async.Proof.Model.WholeGameMem
namespace Gyre.Async.Coupling.Chain
open Gyre.Async.Output
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A} {s : Sid P A} {st : Step}

theorem run_one (hU : c.UsedPrescribed .none σ) (hst : st.needs = some .fix) {run pub} (h : σ.Had (.used s st run pub)) :
    run = 1 ∧ c.Prescribed .none σ s st pub := by
  rcases hU s st run pub h with h | ⟨-, ⟨-, hm⟩, -⟩
  · exact h
  · cases st <;> first | cases hm | cases hst
theorem used_of_opened (hR : c.Reachable .none σ) (hU : c.UsedPrescribed .none σ) (hst : st.needs = some .fix) {xs}
    (h : σ.Had (.opened s st xs)) : ∃ pub, σ.Had (.used s st 1 pub) := by
  obtain ⟨x, hx, hm⟩ := h
  rcases (Whole.Mem.inv_reach c σ hR x hx).ok _ hm with ⟨pub, k⟩ | ⟨pub, k⟩
  · exact ⟨pub, x, hx, k⟩
  · cases (run_one hU hst ⟨x, hx, k⟩).1
omit [CommRing A] [DecidableEq A] [DecidableEq P] in
theorem origin_src (s : Sid P A) : s.origin.src = [] := by
  unfold Sid.origin
  split
  · rename_i h; exact List.getLast?_eq_none_iff.1 h
  · rfl
omit [CommRing A] [DecidableEq A] [DecidableEq P] in
theorem origin_origin (s : Sid P A) : s.origin.origin = s.origin := by
  generalize hg : s.origin = g
  have := hg ▸ origin_src s
  simp [Sid.origin, this]
theorem started (H : Hyps c σ) (hR : c.Reachable .none σ) (hU : c.UsedPrescribed .none σ) : ∀ (n : ℕ) (o : Out P A),
    o.sid.src.length = n → σ.Had (.holds o) → (∃ pub, σ.Had (.used o.sid.origin .coms 1 pub)) ∧
      (o.body.key.isSome → ∃ s' pub, σ.Had (.used s' .rho 1 pub) ∧ s'.origin = o.sid.origin) := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro o hn ho
  obtain ⟨hJ, -, hk, -, x, hx, -, -, -, acks, cs, rho, pb, -, hc, hb, e⟩ := H.shown o ho
  cases hsrc : o.sid.src with
  | nil =>
    have : o.sid.origin = o.sid := by simp [Sid.origin, hsrc]
    rw [this]
    exact ⟨used_of_opened hR hU rfl ⟨x, hx, hc⟩, fun h => absurd hsrc (hk.1 h)⟩
  | cons y rest =>
    have ho' := out_cons hsrc
    obtain ⟨h1, h2⟩ := ih rest.length (by rw [← hn, hsrc]; simp) _ rfl ((H.joinedOk _ hJ).2.2.2.1 _ ho')
    rw [← origin_of_out ho'] at h1 h2
    refine ⟨h1, fun h => ?_⟩
    by_cases hf : o.sid.fromBlank = true
    · obtain ⟨pub, hp⟩ := used_of_opened hR hU (st := .rho) rfl ⟨x, hx, (hb hf).1⟩
      exact ⟨_, pub, hp, rfl⟩
    · rw [e, mkOut_key, if_neg hf, Sid.key, ho'] at h
      exact h2 h
theorem values_coms (H : Hyps c σ) {ys pub} (hys : c.ValuesAre .none σ s ys) (hp : c.Prescribed .none σ s .coms pub) {k}
    (hk : k < s.chunks') : ys k = c.newVal s (c.shapeOn .none s pub) pub.vals (trueWires c .none s pub.deal) k := by
  obtain ⟨pg, hg, e⟩ := hys
  rw [e k, if_pos hk, presc_shape hg, presc_wires hg, presc_shape hp, presc_deal H.oneDec hp hg,
    presc_vals H.good H.oneDec hp hg (Or.inr rfl)]
theorem rho_read (hG : c.Good) (hb : s.fromBlank = true) {pub} (hP : c.Prescribed .none σ s .pub pub) :
    (Step.rho, valsAt pub.vals .rho) ∈ pub.vals ∧
      valsAt pub.vals .rho = padded s.f (c.omegaOn fun k => trueWires c .none s pub.deal (.key k)) := by
  have hm : Step.rho ∈ pub.vals.map (·.1) := by
    rw [presc_reads hP (by simp [Step.needs])]
    exact hG.pub_reads s _ hb
  have := Opening.valsAt_mem hm
  exact ⟨this, trueOpen_rho (hP.2.2.2.1 _ this)⟩
theorem blank_of (hst : st = .rho ∨ st = .pub) {pub} (hP : c.Prescribed .none σ s st pub) : s.fromBlank = true := by
  have h := hP.2.2.2.2.1
  rw [Ctx.hasStep_none, decide_eq_true_eq] at h
  by_contra hb
  rcases hst with rfl | rfl <;> cases hk : s.hd.kind <;> simp [Ctx.steps, hk, hb] at h
end Gyre.Async.Coupling.Chain
