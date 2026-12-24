import Refine.Freshet.Statement.Prepare.Labels
import Refine.Freshet.Proof.Carry.Agree
/-! # Each use of G reads its own label -/
noncomputable section
namespace Refine.Freshet.Whole
open Common Spec Prepare Oracle
open Refine.Nilas (label)

theorem under_of {l l' : List String} {α : Type} {f : Oracles → α} (h : ∀ O O', Agree O O' l' → f O = f O') (e : l' = l := by decide +kernel) : Under l f :=
  fun _ _ _ _ c => h _ _ ⟨fun s hs x => let ⟨a, b, d⟩ := c s (e ▸ hs); ⟨congrFun a x, congrFun b x, congrFun (congrFun d x)⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
theorem labels : Labels := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro _ U
  have form {O O' : Oracles} (a : draw O = draw O') (b : commit O = commit O') (c : Prepare.cover O = Prepare.cover O') : Prepare.form O = Prepare.form O' := by
    delta Prepare.form; rw [a, b, c]
  have dr {O O' : Oracles} {S} (h : Agree O O' S) (m : "freshet/draw" ∈ S) : draw O = draw O' := by delta draw; rw [h.bytes _ m, h.vals _ m]
  have co {O O' : Oracles} {S} (h : Agree O O' S) (m : "freshet/cover" ∈ S) : Prepare.cover O = Prepare.cover O' := by delta Prepare.cover; rw [h.bits _ m]
  have li {O O' : Oracles} {S} (h : Agree O O' S) (m : "freshet/listed" ∈ S) : listed O = listed O' := by delta listed; rw [h.bytes _ m]
  exact ⟨under_of (l' := ["freshet/once"]) fun _ _ h => h.onceSeed, under_of (l' := ["freshet/ek"]) fun _ _ h => h.keyDig,
    under_of (l' := ["freshet/session"]) fun _ _ h => by delta sessionId; rw [h.bytes "freshet/session"],
    under_of (l' := ["freshet/join"]) fun _ _ h => by delta joinBody; rw [h.bytes "freshet/join"],
    under_of (l' := ["freshet/commit"]) fun _ _ h => h.commit, under_of (l' := ["freshet/cover"]) fun _ _ h => co h (by decide),
    under_of (l' := ["freshet/listed"]) fun _ _ h => li h (by decide), under_of (l' := ["freshet/stream"]) fun _ _ h => h.stream,
    under_of (l' := ["freshet/link"]) fun _ _ h => h.link, under_of (l' := ["freshet/sieve"]) fun _ _ h => h.sieve,
    under_of (l' := ["freshet/echo"]) fun _ _ h => h.echoTag, under_of (l' := ["freshet/stamp"]) fun _ _ h => h.stamp,
    under_of (l' := ["freshet/column"]) fun _ _ h => h.columnPad, under_of (l' := ["freshet/leaf"]) fun _ _ h => by delta leaf; rw [h.bytes "freshet/leaf"],
    under_of (l' := ["freshet/root"]) fun _ _ h => h.root, under_of (l' := ["freshet/digests"]) fun _ _ h => h.digestsDig,
    under_of (l' := ["freshet/back"]) fun _ _ h => h.backDig, under_of (l' := ["freshet/parcel"]) fun _ _ h => h.parcelDig,
    under_of (l' := ["freshet/header"]) fun _ _ h => h.headerDig, under_of (l' := ["freshet/deal"]) fun _ _ h => h.dealDig,
    under_of (l' := ["freshet/plan"]) fun _ _ h => h.planDig, under_of (l' := ["freshet/spins"]) fun _ _ h => h.spin,
    under_of (l' := ["freshet/coins"]) fun _ _ h => h.coins, under_of (l' := ["freshet/draw"]) fun _ _ h => dr h (by decide),
    under_of (l' := ["freshet/spares"]) fun _ _ h => h.sort, under_of (l' := ["freshet/weights"]) fun _ _ h => h.testWeights,
    under_of (l' := ["freshet/grain"]) fun _ _ h => h.salted, under_of (l' := ["freshet/spot"]) fun _ _ h => h.spotSums,
    under_of (l' := ["freshet/table"]) fun _ _ h => h.readTable, under_of (l' := ["freshet/members"]) fun _ _ h => h.newMembers,
    under_of (l' := ["freshet/digest"]) fun _ _ h => by delta Spec.digest; rw [h.bytes "freshet/digest"],
    under_of (l' := ["freshet/multipliers"]) fun _ _ h => by delta multiplier; rw [h.vals "freshet/multipliers"],
    under_of (l' := ["freshet/spice"]) fun _ _ h => h.spice, under_of (l' := ["freshet/tag"]) fun _ _ h => by delta Spec.tag; rw [h.bytes "freshet/tag"],
    under_of (l' := ["freshet/check"]) fun _ _ h => by funext d i y; simp only [check, if_true, h.bytes "freshet/check"],
    under_of (l' := ["freshet/key"]) fun _ _ h => by funext d i y; simp only [check, one_ne_zero, if_false, h.bytes "freshet/key"],
    under_of (l' := ["freshet/salt"]) fun _ _ h => by delta salt; rw [h.bytes "freshet/salt"],
    under_of (l' := ["freshet/pad"]) fun _ _ h => by delta pad; rw [h.vals "freshet/pad"],
    under_of (l' := ["freshet/ek", "freshet/session", "freshet/join", "freshet/kem"]) fun _ _ h => h.join,
    under_of (l' := ["freshet/ek", "freshet/join", "freshet/commit", "freshet/cover", "freshet/listed", "freshet/stream", "freshet/draw", "freshet/request",
      "freshet/dealer"]) fun _ _ h => by
      delta Joined.draw Dealing.new
      rw [h.admit, h.sealAll, h.stream, h.bytes "freshet/request", h.bytes "freshet/dealer", h.vals "freshet/dealer", li h (by decide),
        form (dr h (by decide)) h.commit (co h (by decide))]⟩

end Refine.Freshet.Whole
