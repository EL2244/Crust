import Gyre.Async.Proof.Fallback.MapStepPad
import Gyre.Async.Proof.Keys.MapStepFacts
import Gyre.Async.Proof.Keys.MapTab
import Gyre.Async.Proof.Signing.MapStepFacts
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Whole Gyre.Async.Game Classical
open Gyre.Async.Fallback (dealtOf pubM dealsM)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Θ Θ₂ : One L} {E : Env L} {ω : Ω I}
variable {s : Sd L} {k j : ℕ} {pub : Pub ℕ (V L)}

theorem own_part (p : Game.Setup L) (w : Public) (τ τ' : Place (V L) → V L) (υ : MulCall (V L) → V L) (π : PadName L → V L)
    (circ : Circ Fq (V L) ℕ) (b i l : ℕ) (key : V L) (st : Step) (v : ℕ) :
    (p.own w τ τ' υ π circ).strm s b i l key (.part st v) = p.draw (if p.pair s i l then
      τ' (.stream s b i l 0 (.part st v)) else τ (.stream s b i l key (.part st v))) (.part st v) :=
  (if_neg fun h => nomatch h.2).trans rfl
theorem nsteps_le (p : Game.Setup L) (s : Sd L) : p.counts.nsteps s ≤ 11 := by
  simp only [Setup.counts, Game.Setup.sizes, Plan.mldsa]
  cases s.hd.kind <;> simp
theorem pad_moved {a : Foe L} {n : ℕ} (hE : E.Fit) (hp : Plain a) (hS : Enough E I a) (hF : Fine E ω a n)
    (hu : (realAt E ω a n).st.Had (.used s (.pre k) 1 pub)) (hm : (E.c ω).modeOn .none s pub (.pre k) = .mul)
    (circ : Circ Fq (V L) ℕ) {i l v : ℕ} (hi : i ∈ Ctx.dealersOn .none s pub) (hl : l ∈ Ctx.dealersOn .none s pub)
    (hil : i ≠ l) (hv : v < 64 * 88901) :
    (E.p.own E.u (Φ E a n ω).τ (Φ E a n ω).τ' (Φ E a n ω).υ (Φ E a n ω).π circ).strm s 1 i l ((E.c ω).trueKey .none s pub.deal i l) (.part (.pre k) v) =
      (E.c ω).strm s 1 i l ((E.c ω).trueKey .none s pub.deal i l) (.part (.pre k) v) + E.pads ω (E.oneAt a n ω) s pub k v i l := by
  have h := inside (ω := ω) (a := a) hE n
  have hG := (Env.good (ω := ω) hE).1
  obtain ⟨-, hD, hpub, hk, -⟩ := step_at hE h hF.luck hu hm
  have real (key : V L) (u : Use) : (E.c ω).strm s 1 i l key u = E.p.draw (ω.τ (.stream s 1 i l
    (if E.p.pair s i l then key + diag (ω.τ (.offset s 1 i l) 0) else key) u)) u := rfl
  have mi := Calc.dealer_member hi
  have ml := Calc.dealer_member hl
  rw [own_part, real]
  by_cases hpr : E.p.pair s i l
  · obtain ⟨x, hx, ks, H, sh, h1, h2, hkey, hH⟩ := Fallback.counted_key' hG (from_of_reach h.reach) hD hi (hpr i (by simp)) ml hil.symm
    have hd : DealtBy (realAt E ω a n).st s i ks H := ⟨x, hx, ⟨sh, h1⟩, h2⟩
    have hb : H.b = 1 := Opening.counted_b (Values.mem_of_lookup hH)
    have hU : Usable (E.c ω) s H (.part (.pre k) v) := ⟨Output.counted_prev (Values.mem_of_lookup hH), ⟨k, hk.trans_le (nsteps_le ..), rfl⟩, hv⟩
    have hT : Traded E ω (realAt E ω a n).st s 1 i l (.part (.pre k) v) :=
      ⟨⟨(ks, H), by rw [← hb]; exact dealtOf_eq hE h hd, hU⟩, hpr, ml, hil.symm⟩
    have hin := (hS.2 ω n).1 s i ks H hd l (List.mem_of_mem_filter ml) 0 _ hU
    rw [hb] at hin
    have e : (Φ E a n ω).τ' (.stream s 1 i l 0 (.part (.pre k) v)) =
        ω.τ (.stream s 1 i l (hid ω.τ s 1 i l) (.part (.pre k) v)) + E.pads ω (E.oneAt a n ω) s pub k v i l := by
      refine (copy_traded hT hin fun c => ?_).trans ?_
      · simp only [rawOf, Plan.move, Env.plan, Plan.preNo, hpub]
        obtain ⟨y, hy⟩ := (pads_spec (E := E) (ω := ω) (Θ := E.oneAt a n ω) (s := s) (pub := pub) (k := k) v i l).2
        rw [← hy]
        exact algebraMap_mem _ y
      simp only [rawOf, Plan.move, Env.plan, Plan.preNo, hpub]
    rw [if_pos hpr, if_pos hpr, e, draw_part _ _ _ _ (pads_spec v i l).2, hkey, (h.dealt s i ks H hd).1, hb]
    rfl
  · rw [if_neg hpr, if_neg hpr, linked_rest hE hp hS hF _ fun s' b' i' l' u hp' e => by
        obtain ⟨rfl, -, rfl, rfl, -⟩ := Place.stream.inj e
        exact hpr hp',
      (pads_spec v i l).1 ?_, add_zero]
    by_contra hz
    refine hpr fun z hz' => by_contra fun hn => hz ?_
    rcases List.mem_cons.1 hz' with rfl | hz'
    · exact .inl (List.mem_append_left _ (List.mem_filter.2 ⟨List.mem_of_mem_filter mi,
        cor_of_not_pair (List.mem_of_mem_filter mi) hn⟩))
    · obtain rfl := List.mem_singleton.1 hz'
      exact .inr (List.mem_append_left _ (List.mem_filter.2 ⟨List.mem_of_mem_filter ml,
        cor_of_not_pair (List.mem_of_mem_filter ml) hn⟩))
end Gyre.Async.Coupling
