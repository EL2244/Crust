import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreRel
/-! # The relation reads neither the order nor the word of a logged step -/
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {i : Party G} {run : ℕ} {x x' : Order G V} {y y' : Word G} {k : Option (Task G × Dig × ℕ)} {L L' : Log (layered D)}
theorem ages_relog {a a' : Command (types G V) ⊕ Order G V} (j rid) :
    ages (L.add (.step i run a (y, k) [])) j rid = ages (L.add (.step i run a' (y', k) [])) j rid := by
  rcases k with _ | ⟨t, r, n⟩ <;> rfl
theorem corrupt_relog {a a' : Command (types G V) ⊕ Order G V} (j) :
    (L.add (.step i run a (y, k) [])).Corrupt j ↔ (L.add (.step i run a' (y', k) [])).Corrupt j := by
  simp [Log.Corrupt, Log.add]
theorem budget_relog {a a' : Command (types G V) ⊕ Order G V} (h : Budget (L.add (.step i run a (y, k) []))) :
    Budget (L.add (.step i run a' (y', k) [])) := by
  refine ⟨by simpa only [corrupt_relog (a := a') (a' := a) (y := y') (y' := y)] using h.1, fun j r c w t rid n notes m => ?_⟩
  replace h := h.2
  have back {g} (u : OnBytes.Good (L.add (.step i run a (y, k) [])) g rid) : OnBytes.Good (L.add (.step i run a' (y', k) [])) g rid :=
    ⟨fun v => u.1 ((corrupt_relog g).1 v), ages_relog (a := a) (y := y) g rid ▸ u.2⟩
  rcases List.mem_cons.1 m with e | m
  · cases e
    obtain ⟨g, mg, u⟩ := h _ _ a y t rid n [] (.head _)
    exact ⟨g, mg, back u⟩
  · obtain ⟨g, mg, u⟩ := h j r c w t rid n notes (.tail _ m)
    exact ⟨g, mg, back u⟩
theorem Both.Inv.relog {g recs dS s} {B : Books D} {z u f o m}
    (h : Both.Inv ⟨g, ⟨L.add (.step i run (.inr x) (y, k) []), recs, dS⟩, s, { B with log := L'.add (.step i run (.inr x) (y, k) []) }, z, u, f, o⟩ m) :
    Both.Inv ⟨g, ⟨L.add (.step i run (.inr x') (y', k) []), recs, dS⟩, s, { B with log := L'.add (.step i run (.inr x') (y', k) []) }, z, u, f, o⟩ m := by
  obtain ⟨st, sl, rc, tg, ph, rn, pr⟩ := h
  have did {j r} (d : ∃ n, (L.add (.step i run (.inr x) (y, k) [])).Started j n (.sign r)) :
      ∃ n, (L.add (.step i run (.inr x') (y', k) [])).Started j n (.sign r) := by
    obtain ⟨n, d⟩ := d; refine ⟨n, ?_⟩
    simpa [Log.Started, Log.add] using d
  have eL : L = L' := by
    have := st.log
    obtain ⟨p, e⟩ := L; obtain ⟨p', e'⟩ := L'
    simp only [Log.add, Log.mk.injEq, List.cons.injEq, true_and] at this
    rw [this.1, this.2]
  subst eL
  refine ⟨{ st with log := rfl, bad := fun j => (corrupt_relog j).trans (st.bad j), mute := fun j r c n => st.mute j r c ?_,
                    armed := fun j => ⟨(st.armed j).1, fun r m => did ((st.armed j).2 r m)⟩,
                    signed := fun τ m S key K ts msg past e ne => ⟨(st.signed τ m S key K ts msg past e ne).1, did (st.signed τ m S key K ts msg past e ne).2⟩ },
    { sl with }, ?_, { tg with }, ?_, { rn with marked := fun rid t root e => ?_ }, ?_⟩
  · obtain ⟨a, b, l, u, v⟩ := n
    rcases List.mem_cons.1 u with e | u
    · cases e; cases v
    · exact ⟨a, b, l, .tail _ u, v⟩
  · rcases k with _ | ⟨t, r, n⟩ <;> exact { rc with }
  · refine { ph with opened := fun j v₀ t x th H a ts msg b s => ?_ }
    obtain ⟨p₁, p₂⟩ := ph.opened j v₀ t x th H a ts msg b s
    refine ⟨fun S key K e => did (p₁ S key K e), ?_⟩
    rcases k with _ | ⟨t, r, n⟩ <;> exact p₂
  · obtain ⟨j, r, c, w, n, l, u⟩ := rn.marked rid t root e
    rcases List.mem_cons.1 u with e | u
    · cases e; exact ⟨_, _, _, _, _, _, .head _⟩
    · exact ⟨j, r, c, w, n, l, .tail _ u⟩
  · rcases k with _ | ⟨t, r, n⟩ <;> exact pr
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
