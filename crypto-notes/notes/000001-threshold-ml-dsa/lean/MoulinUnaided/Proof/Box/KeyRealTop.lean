import MoulinUnaided.Proof.Box.KeyReal
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
namespace KeyReal
variable {G : Setup} {O : Table} {t : Fam G}

theorem fooling_first {s : State G} {gh} {x : Call G} (h : s.Fooling O gh x) :
    ∃ r j d dw a, x = .net r j (.sums d dw a) ∧ s.Leads r j ∧ (s.place r j).stage.Waits := by
  unfold State.Fooling at h
  split at h
  · obtain ⟨u, hu, hl, γ, -, h⟩ := h
    refine ⟨_, _, _, _, _, rfl, ⟨u, hu, hl⟩, ?_⟩
    split at h
    · next e => rw [e]; trivial
    · next e => rw [e]; trivial
    · exact h.elim
  · exact h.elim
theorem coin_step {ρ v F} (i : t.Inv) (ih : After F) :
    avg (unif (Draws G)) (fun n => avg (logged O (.toss ρ v) (t.at n)) F) ≤ t.pot := by
  refine plain_step i ih rfl (fun n => ?_) ?_ fun _ => id
  · rw [answer, answer, State.toss, State.toss, show (t.s.recast (t.casts n)).tosses = t.s.tosses from rfl]
    split_ifs
    · rw [fixed_map, fixed_map, PMF.map_comp]; rfl
    · exact (twins_pure (O := O) wrote_refl).1
  · rw [answer, State.toss]
    split_ifs
    · exact sure_map fun _ _ => ⟨id, rfl, rfl, fun _ _ => id, fun _ _ a b => ⟨a, b⟩⟩
    · exact sure_pure (calm_refl _)
theorem each_step (make : KeygenGives) (hand : ReshareGives) (ok : G.Ok) (good : Good O) (x : Call G) {F} (i : t.Inv) (ih : After F) :
    avg (unif (Draws G)) (fun n => avg (logged O x (t.at n)) F) ≤ t.pot := by
  by_cases h1 : ∃ N, x = .keygen N
  · obtain ⟨N, rfl⟩ := h1; exact make_step make ok i ih
  by_cases h2 : ∃ P k N, x = .reshare P k N
  · obtain ⟨P, k, N, rfl⟩ := h2; exact hand_step hand ok i ih
  by_cases h3 : ∃ ρ v, x = .toss ρ v
  · obtain ⟨ρ, v, rfl⟩ := h3; exact coin_step i ih
  by_cases h4 : ∃ r j d dw a, x = .net r j (.sums d dw a) ∧ t.s.Leads r j ∧ (t.s.place r j).stage.Waits
  · obtain ⟨r, j, d, dw, a, rfl, ⟨u, hu, hl⟩, w⟩ := h4
    have hu' : t.s.runs[r]? = some u := hu
    cases hs : (t.s.place r j).stage with
    | made move tee =>
      refine first_step ok good i ih hu hl w (fun ω => .lines ((omegaLines (t.f r j ω move).ω).sent j u) none)
        (fun ω => ⟨.sums d dw a :: (t.s.place r j).seen, .sums (omegaLines (t.f r j ω move).ω) 0
          (.rho (shifted a.1 0) a.2 (t.f r j ω move).tie tee)⟩) (fun _ => id) 0 (fun n => ?_) fun n gh => ?_
      · simp only [State.step, Fam.at, State.recast, hs, Stage.recast, Fam.casts]
      · simp only [State.Fooling, Fam.at, State.recast, hs, Stage.recast, hu', hl, Option.mem_def, Option.some.injEq,
          exists_eq_left', true_and]
    | resharing key move =>
      refine first_step ok good i ih hu hl w (fun ω => .lines ((omegaLines (t.f r j ω move).ω).sent j u) none)
        (fun ω => ⟨.sums d dw a :: (t.s.place r j).seen, .sums (omegaLines (t.f r j ω move).ω) (key.sigma d)
          (.weights d (shifted a.1 d.v.s.1) a.2 (t.f r j ω move).tie)⟩) (fun _ => id) d.v.s.1 (fun n => ?_) fun n gh => ?_
      · simp only [State.step, Fam.at, State.recast, hs, Stage.recast, Fam.casts]
      · simp only [State.Fooling, Fam.at, State.recast, hs, Stage.recast, hu', hl, Option.mem_def, Option.some.injEq,
          exists_eq_left', true_and]
    | _ => rw [hs] at w; exact w.elim
  have tw (n) := twins_plain (O := O) (s := t.s) (g := t.casts n) x (fun ρ v e => h3 ⟨ρ, v, e⟩) (fun N e => h1 ⟨N, e⟩)
    (fun P k N e => h2 ⟨P, k, N, e⟩) fun r j d dw a e => by
      by_cases w : (t.s.place r j).stage.Waits
      · refine congrArg (PartyRun.mk _) ?_
        rw [Fam.casts, i.other r j fun l => h4 ⟨r, j, d, dw, a, e, l, w⟩, recast_id]
      · exact member_still w
  refine plain_step i ih ?_ (fun n => (tw n).1) (fun o e => ((tw 0).2 o e).1) fun n f => ?_
  · cases x <;> first | rfl | exact absurd ⟨_, rfl⟩ h1 | exact absurd ⟨_, _, _, rfl⟩ h2
  · obtain ⟨r, j, d, dw, a, e, l, w⟩ := fooling_first f
    exact h4 ⟨r, j, d, dw, a, e, l, (recast_waits ..).1 w⟩
end KeyReal
open MoulinUnaided.Box.KeyReal

theorem fooled (make : KeygenGives) (hand : ReshareGives) : Fooled := fun G O A ok good => by
  let t : Fam G := ⟨.init, fun _ _ _ => id, fun _ _ => none, False, ∅⟩
  have := mixed (unif (Draws G)) (h := logged O) (fin := fun (_ : Unit) s => if s.2.fooled then 1 else 0) Fam.at Fam.Inv Fam.pot
    (fun _ _ _ => mean_le _ fun _ _ => le_self_add) (fun x _ _ i ih => each_step make hand ok good x i ih) (A ()) t
    ⟨⟨rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, fun _ _ _ w => w.elim, fun _ _ _ => rfl⟩
  refine (mean_const ..).symm.trans_le (this.trans_eq ?_)
  rw [Fam.pot, if_neg id, zero_add]
  exact congrArg (· * _) ((congrArg Nat.cast (by simp [t, State.init])).trans (Nat.cast_add G.R G.Rh))
end MoulinUnaided.Box
