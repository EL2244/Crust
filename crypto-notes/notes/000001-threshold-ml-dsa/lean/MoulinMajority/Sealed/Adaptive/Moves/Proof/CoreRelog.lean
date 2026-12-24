import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFrame
/-! # The relation reads of a step its mark and its stored share, and not its input or its word -/
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type} {W : Gear G}
variable {i : Party G} {run : ℕ} {x x' : Order G} {y : Said G} {u : Word G} {L L' : Log (layered W)}
theorem ages_relog {a a' : Command (types G Unit) ⊕ Order G} (j rid) :
    ages (L.add (.step i run a y [])) j rid = ages (L.add (.step i run a' { y with word := u } [])) j rid := by
  obtain ⟨_, _, _ | ⟨t, r, n⟩, _, _⟩ := y <;> rfl
theorem corrupt_relog {a a' : Command (types G Unit) ⊕ Order G} {y' : Said G} (j) :
    (L.add (.step i run a y [])).Corrupt j ↔ (L.add (.step i run a' y' [])).Corrupt j := by
  simp [Log.Corrupt, Log.add]
theorem ran_relog {a a' : Command (types G Unit) ⊕ Order G} {t rid} (h : Ran (L.add (.step i run a y [])) t rid) :
    Ran (L.add (.step i run a' { y with word := u } [])) t rid := by
  obtain ⟨j, r, c, z, n, notes, m, e⟩ := h
  rcases List.mem_cons.1 m with q | m
  · cases q; exact ⟨_, _, _, _, n, [], .head _, e⟩
  · exact ⟨j, r, c, z, n, notes, .tail _ m, e⟩
theorem stored_relog {a a' : Command (types G Unit) ⊕ Order G} {key} (h : Stored (L.add (.step i run a y [])) key) :
    Stored (L.add (.step i run a' { y with word := u } [])) key := by
  obtain ⟨j, r, c, z, notes, m, e⟩ := h
  rcases List.mem_cons.1 m with q | m
  · cases q; exact ⟨_, _, _, _, [], .head _, e⟩
  · exact ⟨j, r, c, z, notes, .tail _ m, e⟩
theorem budget_relog {a a' : Command (types G Unit) ⊕ Order G} (h : Budget (L.add (.step i run a { y with word := u } []))) :
    Budget (L.add (.step i run a' y [])) := by
  refine ⟨by simpa only [corrupt_relog (a := a') (a' := a) (y := y) (y' := { y with word := u })] using h.1, fun t rid r => ?_⟩
  obtain ⟨g, mg, c, nd⟩ := h.2 t rid (ran_relog r)
  exact ⟨g, mg, fun v => c ((corrupt_relog g).1 v), ages_relog (a := a') (a' := a) (u := u) g rid ▸ nd⟩
theorem caps_relog {a a' : Command (types G Unit) ⊕ Order G} (h : Caps (L.add (.step i run a { y with word := u } []))) : Caps (L.add (.step i run a' y [])) :=
  ⟨(Set.ncard_le_ncard (by rintro _ ⟨ρ, r⟩; exact ⟨ρ, ran_relog r⟩) (Set.toFinite _)).trans h.1,
    (Set.ncard_le_ncard (by rintro _ ⟨S, key, ρ, r⟩; exact ⟨S, key, ρ, ran_relog r⟩) (Set.toFinite _)).trans h.2⟩
theorem Both.Inv.relog {g dS s} {B : Books W} {d z sh us f o K m}
    (h : Both.Inv ⟨g, ⟨L.add (.step i run (.inr x) y []), dS⟩, s, { B with log := L'.add (.step i run (.inr x) y []) }, d, z, sh, us, f, o, K⟩ m) :
    Both.Inv ⟨g, ⟨L.add (.step i run (.inr x') { y with word := u } []), dS⟩, s, { B with log := L'.add (.step i run (.inr x') { y with word := u } []) }, d, z, sh, us, f, o, K⟩ m := by
  obtain ⟨st, nm, so, sl, rc, tg, ph, rn, pr⟩ := h
  have did {j r} (d : ∃ n, (L.add (.step i run (.inr x) y [])).Started j n (.sign r)) :
      ∃ n, (L.add (.step i run (.inr x') { y with word := u } [])).Started j n (.sign r) := by
    obtain ⟨n, d⟩ := d; refine ⟨n, ?_⟩
    simpa [Log.Started, Log.add] using d
  have eL : L = L' := by
    have := st.log
    obtain ⟨p, e⟩ := L; obtain ⟨p', e'⟩ := L'
    simp only [Log.add, Log.mk.injEq, List.cons.injEq, true_and] at this
    rw [this.1, this.2]
  subst eL
  refine ⟨{ st with log := rfl, bad := fun j => (corrupt_relog j).trans (st.bad j),
                    armed := fun j => ⟨(st.armed j).1, fun r m => did ((st.armed j).2 r m)⟩,
                    signed := fun τ m S key K ts msg past e ne => ⟨stored_relog (st.signed τ m S key K ts msg past e ne).1, did (st.signed τ m S key K ts msg past e ne).2⟩ },
    { nm with }, { so with made := fun j hj z m => ⟨stored_relog (so.made j hj z m).1, (so.made j hj z m).2⟩, logged := fun j r c z n key m e => ?_ },
    { sl with }, ?_, { tg with }, ?_, { rn with base := ?_, roots := fun rid t root e => let ⟨a, b, c, q⟩ := rn.roots rid t root e; ⟨a, b, ran_relog c, q⟩ }, ?_⟩
  · rcases List.mem_cons.1 m with q | m
    · cases q; exact so.logged _ _ _ _ _ key (.head _) e
    · exact so.logged j r c z n key (.tail _ m) e
  · obtain ⟨_, _, _ | ⟨t, r, n⟩, _, _⟩ := y <;> exact { rc with }
  · refine { ph with opened := fun j v₀ o th H a ts msg b s => ?_ }
    obtain ⟨p₁, p₂⟩ := ph.opened j v₀ o th H a ts msg b s
    refine ⟨fun S key K e => did (p₁ S key K e), ?_⟩
    obtain ⟨_, _, _ | ⟨t, r, n⟩, _, _⟩ := y <;> exact p₂
  · exact rn.base
  · obtain ⟨_, _, _ | ⟨t, r, n⟩, _, _⟩ := y <;> exact pr
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
