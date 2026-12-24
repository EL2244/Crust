import Gyre.Async.Proof.Fields.MapStepNamed
import Gyre.Async.Proof.Keys.MapStepIn
import Gyre.Async.Proof.Keys.Stage
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Whole Gyre.Async.Game Classical
open Gyre.Async.Fallback (dealtOf pubM dealsM)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Θ Θ₂ : One L} {E : Env L} {ω : Ω I} {σ : State ℕ (V L)}
variable {s : Sd L} {D : Stmts ℕ (V L)} {k j : ℕ} {pub : Pub ℕ (V L)} {dg : Digest ℕ (V L)} {pf : Proof ℕ (V L)}

theorem cor_of_not_pair {i : ℕ} (hi : i ∈ s.positions) (h : ¬ (s.party i).any (!E.p.cor ·) = true) :
    (s.party i).any E.p.cor = true := by
  obtain ⟨q, hq⟩ : ∃ q, s.party i = some q := Basic.party_of_position hi
  simpa [hq] using h
theorem heldAt (hE : E.Fit) (h : Inside E ω σ) (hD : σ.Had (.held (.deal s 1 D))) : HeldAt E ω σ s D := by
  have hG := (Env.good (ω := ω) hE).1
  obtain ⟨hj, hr, hc, ha⟩ := Checks.held_deal hG (from_of_reach h.reach) hD
  refine ⟨?_, hj, hr, E.dims _, ha, hc, (h.ranges hE hj).tau, fun k j pf hp => ?_⟩
  swap
  · unfold proofOf at hp
    split_ifs at hp with e
    exact Option.some.inj hp ▸ Checks.proof_digest σ (from_of_reach h.reach) e.choose_spec
  have e : ∃ D, σ.Had (.held (.deal s 1 D)) := ⟨D, hD⟩
  rw [heldOf, dif_pos e]
  exact congrArg some (Entry.deal.inj (Ctx.always_oneDecisionF _ hG σ (from_of_reach h.reach) _ _ e.choose_spec hD rfl)).2.2
theorem HeldAt.eta (h : HeldAt E ω σ s D) : 0 < ((E.c ω).shape .none s 1 D).eta := by
  obtain ⟨h1, x, hx, h2, -⟩ := h.allowed
  have := (Finset.mem_Icc.1 (Finset.mem_product.1 hx).1).1
  omega
theorem pre_lt {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {c : Ctx K A P}
    {s : Sid P A} {pub : Pub P A} {k : ℕ} (hs : c.hasStep .none s pub (.pre k) = true) :
    k < c.circ.npre s (c.shapeOn .none s pub) := by
  rw [Ctx.hasStep_none, decide_eq_true_eq] at hs
  rcases hs with hs | hs
  · rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨k', h1, h2⟩ := List.mem_map.1 hs
      cases h2
      exact List.mem_range.1 h1
    · split at hs
      · simp at hs
      · split at hs <;> simp at hs
      · simp at hs
  · cases hs.1
theorem step_at (hE : E.Fit) (h : Inside E ω σ) (hn : (E.c ω).NoLuck σ) (hu : σ.Had (.used s (.pre k) 1 pub))
    (hm : (E.c ω).modeOn .none s pub (.pre k) = .mul) :
    pub.deals = [pub.deal] ∧ σ.Had (.held (.deal s 1 pub.deal)) ∧ pubOf σ s k = some pub ∧
      k < E.p.counts.nsteps s ∧ E.p.counts.isMul s k = true := by
  have hG := (Env.good (ω := ω) hE).1
  have hp := Checks.used_presc hG (from_of_reach h.reach) hn hu
  obtain ⟨D, hD⟩ := List.length_eq_one_iff.1 hp.1
  have e1 : pub.deals = [pub.deal] := by simp [Pub.deal, hD]
  refine ⟨e1, hp.2.1.1 0 _ (by rw [e1]; rfl), ?_, (c_fits E ω).steps s ((E.c ω).shapeOn .none s pub) k (pre_lt (c := E.c ω) hp.2.2.2.2.1) hm⟩
  · have e : ∃ pub, σ.Had (.used s (.pre k) 1 pub) := ⟨pub, hu⟩
    rw [pubOf, dif_pos e]
    exact congrArg some (Opening.presc_unique hG (Ctx.always_oneDecisionF _ hG σ (from_of_reach h.reach))
      (Checks.used_presc hG (from_of_reach h.reach) hn e.choose_spec) hp)
theorem digOf_eq (hE : E.Fit) (h : Inside E ω σ) (hd : σ.Had (.digestHeld dg)) (hs : dg.sid = s) (ht : dg.st = .pre k) :
    digOf σ s k = some dg := by
  have e : ∃ dg, σ.Had (.digestHeld dg) ∧ dg.sid = s ∧ dg.st = .pre k := ⟨dg, hd, hs, ht⟩
  rw [digOf, dif_pos e]
  exact congrArg some (Checks.one_digest (Env.good hE).1 (from_of_reach h.reach) e.choose_spec.1 hd (e.choose_spec.2.1.trans hs.symm)
    (e.choose_spec.2.2.trans ht.symm))
theorem proofOf_eq (hE : E.Fit) (h : Inside E ω σ) (hn : (E.c ω).NoLuck σ)
    (hp : σ.Had (.proved s (.pre k) 1 j pf) ∨ σ.Had (.proofHeld s (.pre k) 1 j pf)) : proofOf σ s k j = some pf := by
  have e : ∃ pf, σ.Had (.proved s (.pre k) 1 j pf) ∨ σ.Had (.proofHeld s (.pre k) 1 j pf) := ⟨pf, hp⟩
  rw [proofOf, dif_pos e]
  exact congrArg some (Checks.one_proof (Env.good hE).1 (from_of_reach h.reach) hn e.choose_spec hp)
theorem proved_true (hE : E.Fit) (h : Inside E ω σ) (hn : (E.c ω).NoLuck σ) (hu : σ.Had (.used s (.pre k) 1 pub))
    (hp : σ.Had (.proved s (.pre k) 1 j pf)) : (E.c ω).honest s j = true ∧ j ∈ s.members ∧ proofOf σ s k j = some pf ∧
      ∃ dg, digOf σ s k = some dg ∧ dg.sid = s ∧
        pf = (E.c ω).checkOn .none s pub (.pre k) j dg ((E.c ω).truePt s j) := by
  obtain ⟨h1, h2, dg, h3, h4, h5, h6⟩ := Checks.proved_check (Env.good hE).1 (from_of_reach h.reach) hn hu hp
  exact ⟨h1, h2, proofOf_eq hE h hn (.inl hp), dg, digOf_eq hE h h3 h4 h5, h4, h6⟩
theorem held_proof (hE : E.Fit) (h : Inside E ω σ) (hn : (E.c ω).NoLuck σ) (hu : σ.Had (.used s (.pre k) 1 pub))
    (hp : σ.Had (.proofHeld s (.pre k) 1 j pf)) : j ∈ s.members ∧ ((E.c ω).shapeOn .none s pub).proved = true ∧
      proofOf σ s k j = some pf ∧ (∃ dg, digOf σ s k = some dg ∧ dg.sid = s ∧ pf.dg = some dg) ∧
      ((E.c ω).honest s j = true → σ.Had (.proved s (.pre k) 1 j pf)) := by
  obtain ⟨h1, h2, ⟨dg, h3, h4, h5, h6⟩, h7⟩ := Checks.held_check (Env.good hE).1 (from_of_reach h.reach) hn hu hp
  exact ⟨h1, h2, proofOf_eq hE h hn (.inr hp), ⟨dg, digOf_eq hE h h3 h4 h5, h4, h6⟩, h7⟩
theorem pads_spec (v i l : ℕ) : (i ∈ E.zeros s ∨ l ∈ E.zeros s → E.pads ω Θ s pub k v i l = 0) ∧
    E.pads ω Θ s pub k v i l ∈ Set.range (algebraMap Fq (V L)) := by
  simp only [Env.pads]
  split
  · rename_i h
    exact ⟨h.choose_spec.1 v i l, h.choose_spec.2.1 v i l⟩
  · exact ⟨fun _ => rfl, 0, map_zero _⟩
end Gyre.Async.Coupling
