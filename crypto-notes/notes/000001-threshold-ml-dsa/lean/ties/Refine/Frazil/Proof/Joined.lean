import Refine.Frazil.Proof.Joined.Accept.Keygen
import Refine.Frazil.Proof.Joined.Coordinator
import Refine.Frazil.Proof.Joined.Dense.States
import Refine.Frazil.Proof.Joined.Flows
import Refine.Frazil.Proof.Joined.Key.Makes
import Refine.Frazil.Proof.Joined.OnPlan
import Refine.Frazil.Proof.Joined.Party
/-! # The claims on joined calls, from the claims of the engine -/
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP frazil
variable [X : Ext] (E : Engine)
include E
theorem plans : Plans := plans_of (laysGuarded E)
theorem keyPlansOn : KeyPlans := fun W p t cv => spec_mono (Key.plannedOn_ok E larger W p t cv) fun _ h G l e =>
  let ⟨_, t, a, b, c⟩ := h G l e
  ⟨⟨t, c.parties.1, c.parties.2.1, c.closed.2, a, b, c.closed.1, c.seals⟩, c.named, c.rounds⟩
theorem takes : Accepts := fun W _ _ b => ⟨fun a => Key.planned_accepts E W a b, fun a n _ v => batch_accepts E W v a n b⟩
theorem acceptsOn (W : SeedEngine.Words64) (p t) (a : Eleven p) (n : Naming p → namedSet p ≠ 0) (b : Serves t p) :
    ∀ o without, Admits p o → ∃ x, batch.Layout.new p t o without = .ok (.Ok x) := (takes E W p t b).2 a n
/-- The two claims on programs under Listed rows, on the first script of key generation. -/
theorem keyPlans (W : SeedEngine.Words64) (p t) :
    Keygen.planned p t ⦃ r => ∀ G l, r = .Ok (G, l) → Ruled p t (everyone p) G ∧ KeyNamed p l G ∧ 15 ≤ G.rounds.val.length ⦄ := by
  by_cases c : Listed p ∧ Serves t p
  · rw [← Keygen.Proof.plannedOn_old fun _ => c.1]; exact keyPlansOn E W p t fun _ => c.1.onAllSets
  · rw [Keygen.planned, if_neg c]; exact .ret fun _ _ e => by cases e
theorem accepts (W : SeedEngine.Words64) (p t) (a : Listed p) (b : Serves t p) : (∃ x, Keygen.planned p t = .ok (.Ok x)) ∧
    ∀ o without, Admits p o → ∃ x, batch.Layout.new p t o without = .ok (.Ok x) :=
  ⟨Keygen.Proof.plannedOn_old (fun _ => a) t ▸ (takes E W p t b).1 a.onAllSets, acceptsOn E W p t a.eleven (absurd · a.bare.naming) b⟩
theorem follows : Follows := fun aes A Al => ⟨fun k hk => ⟨fun sh B hs on => on_plan E aes A Al sh k B hs hk on, fun K => key_plan E aes A Al k K hk⟩,
  fun _ hk => ⟨fun _ _ hs on => reaches_follows E A Al hs hk on (laysOut E), fun _ => Key.makes_follows E A Al hk⟩, fun _ h => let l := Key.hosted_leads E A.words h
    ⟨l.fixed.1, l.fixed.2, fun G m => ⟨(l.plan G m).2.2, (l.plan G m).1⟩,
      fun v m => let ⟨G, x, a, _, b, _, d⟩ := l.relay v m; ⟨G, x, ⟨d, a⟩, b⟩⟩⟩
theorem wets : Wets := Dry.wets_of E
  (fun _ A Al _ _ _ hs hk on h => let ⟨_, i⟩ := reaches_inv E A Al hs hk on (laysOut E) h; ⟨i.runs.fixed.1 ▸ i.lays.closed.2, i.runs.seals.1⟩)
  fun _ A Al _ _ hk h r m => let ⟨_, o⟩ := (Key.makes_inv E A Al hk h).run r m; ⟨o.runs.fixed.1 ▸ o.lays.closed.2, o.runs.seals.1⟩
theorem all : Plans ∧ KeyPlans ∧ Accepts ∧ Flows ∧ RunsOn ∧ LeadsOn ∧ MakesOn ∧ Follows ∧ Wets :=
  ⟨plans E, keyPlansOn E, takes E, flows E (laysOut E), runsOn E (flows E (laysOut E)), leadsOn E (plans E), Key.makesOn E larger, follows E, wets E⟩

end Refine.Frazil.Joined
