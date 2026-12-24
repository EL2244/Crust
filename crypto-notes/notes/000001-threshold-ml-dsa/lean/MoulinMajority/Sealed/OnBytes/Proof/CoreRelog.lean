import MoulinMajority.Sealed.OnBytes.Proof.CoreRel
/-! # The relation reads neither the order nor the word of a logged step -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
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
    Budget (L.add (.step i run a' (y', k) [])) := fun j r c w t rid n notes m => by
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
    { sl with }, ?_, { tg with }, ?_, { rn with }, ?_⟩
  · obtain ⟨a, b, l, u, v⟩ := n
    rcases List.mem_cons.1 u with e | u
    · cases e; cases v
    · exact ⟨a, b, l, .tail _ u, v⟩
  · rcases k with _ | ⟨t, r, n⟩ <;> exact { rc with }
  · refine { ph with opened := fun j v₀ t x th H a ts msg b s => ?_ }
    obtain ⟨p₁, p₂⟩ := ph.opened j v₀ t x th H a ts msg b s
    refine ⟨fun S key K e => did (p₁ S key K e), ?_⟩
    rcases k with _ | ⟨t, r, n⟩ <;> exact p₂
  · rcases k with _ | ⟨t, r, n⟩ <;> exact pr
end MoulinMajority.Sealed.OnBytes.Core
