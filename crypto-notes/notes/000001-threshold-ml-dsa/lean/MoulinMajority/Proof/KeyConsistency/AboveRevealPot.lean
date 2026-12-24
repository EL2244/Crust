import MoulinMajority.Proof.Invariants.Grow
import MoulinMajority.Proof.KeyConsistency.AboveRevealSame
import MoulinMajority.Proof.KeyConsistency.StepWorldStay
import MoulinMajority.Proof.Simulation.ShapeDigest
noncomputable section
namespace MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles}
namespace Key

theorem tags_step (x : Move G) (z : Upst G) :
    ∀ r ∈ (upStep0 g x z).support, r.2.2.1.tags = z.2.1.tags ∨ ∃ τ, r.2.2.1.tags = τ :: z.2.1.tags := by
  intro r hr
  by_cases hx : ∃ y, x = .online y
  · obtain ⟨y, rfl⟩ := hx
    obtain ⟨-, -, ht⟩ := after_step (g := g) World.ideal0 y z.1 z.2 r hr
    rcases ht with e | ⟨D, e, -, ht⟩
    · exact .inl e
    · exact .inr ⟨_, ht⟩
  · obtain ⟨ht, -⟩ := early_step (g := g) World.ideal0 x (fun y e => hx ⟨y, e⟩) z.1 z.2 r hr
    rcases ht with e | ⟨τ, e, -⟩
    · exact .inl e
    · exact .inr ⟨τ, e⟩
theorem firstTag_stays {s s' : State G} (h : s'.tags = s.tags ∨ ∃ τ, s'.tags = τ :: s.tags) {I : SessionId G} {d : Transcript G}
    (hd : s.firstTag I = some d) : s'.firstTag I = some d := by
  rcases h with e | ⟨τ, e⟩
  · simp only [State.firstTag, e] at hd ⊢; exact hd
  · rw [firstTag_cons e, hd]; rfl
theorem keyNo_prefix {z z' : Upst G} (h : z.1.committed <+: z'.1.committed) {no : ℕ} (hno : no ≤ z.1.committed.length) :
    z'.keyNo no = z.keyNo no := by
  obtain ⟨l, e⟩ := h
  unfold Upst.keyNo
  rw [← e, List.take_append_of_le_length hno]
theorem tots_grows (passed : AllCommitted) (planned : Planned) (ok : G.Ok) {w w' : World G} (hw : w.Sane Task.plan)
    (hw' : w'.Sane Task.plan) (gr : w.Grows w') {I : SessionId G} (hI : I ∈ w.committed.map (·.1)) (hk : I.1.slots = 0)
    {d : Transcript G} (hd : d.sid = some I) : w'.tots d = w.tots d := by
  unfold World.tots secretOf
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ∈ d.task.parties \ G.corrupt := by
    rw [List.mem_toFinset] at hj
    exact (Finset.mem_sort _).1 (List.mem_of_mem_take hj)
  rw [SW.keepAt_grows passed planned ok hw hw' gr hI hk hd (by rw [SW.rid_task hd]; exact hj')]
theorem prefix_get {l l' : List (SessionId G × (Party G → OutputShares))} (h : l <+: l') {no : ℕ} {y : SessionId G × (Party G → OutputShares)}
    (hp : l[no]? = some y) : l'[no]? = some y := by
  obtain ⟨t, e⟩ := h
  rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hp).1, hp]
theorem famKeeps_pot (keeps : Keeps) (planned : Planned) (passed : AllCommitted) (ok : G.Ok) (x : Move G) (z : Upst G)
    (hz : Upst.Inv g z) (hnr : ¬ Reveals g x z) : ∀ r ∈ (upStep0 g x z).support, r.2.pot g G.maxKeys ≤ z.pot g G.maxKeys := by
  intro r hr
  have k := keeps G Task.plan ok (planned G ok)
  have mv := k.2.2 (later G g) _ x z r hr
  have sane' : r.2.1.Sane Task.plan := k.2.1 x _ _ hz.1 mv
  have gr : z.1.Grows r.2.1 := grows_move ok (planned G ok) hz.1 mv
  have tg := tags_step (g := g) x z r hr
  have listed (m : ℕ) : r.2.Listed m ↔ z.Listed m := by
    constructor
    · intro h
      by_contra h'
      exact hnr ⟨m, h', r, hr, h⟩
    · rintro ⟨no, I, v, hp, hk, hmk, hft⟩
      have hlen : no < z.1.committed.length := (List.getElem?_eq_some_iff.1 hp).1
      refine ⟨no, I, v, prefix_get gr.passed hp, ?_, hmk, ?_⟩
      · rw [keyNo_prefix gr.passed hlen.le, hk]
      · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hft
        rw [firstTag_stays tg hd]; rfl
  have fooled (m : ℕ) (hF : r.2.Fooled g m) : z.Fooled g m := by
    have hL := (listed m).1 (fooled_listed hF)
    obtain ⟨no, I, v, d, hp, hk, hmk, hft, rest⟩ := hF
    obtain ⟨no', I', v', hp', hk', hmk', hft'⟩ := hL
    have hlen' : no' < z.1.committed.length := (List.getElem?_eq_some_iff.1 hp').1
    have hp'r := prefix_get gr.passed hp'
    have e : no = no' := keyNo_inj (z := r.2) hp hp'r hmk hmk'
      (hk.trans ((keyNo_prefix gr.passed hlen'.le).trans hk').symm)
    subst e
    rw [hp'r, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.1 hft'
    have e2 := firstTag_stays tg hd'
    rw [hft, Option.some.injEq] at e2
    subst e2
    have hI : I' ∈ z.1.committed.map (·.1) := List.mem_map.2 ⟨(I', v'), List.mem_of_getElem? hp', rfl⟩
    have ht := tots_grows passed planned ok hz.1 sane' gr hI
      (Task.plain_of_make (make_of_matches hmk').choose_spec) (firstTag_rid hd')
    refine ⟨no, I', v', d, hp', hk', hmk', hd', ?_⟩
    rw [← ht]
    exact rest
  have card : ((range G.maxKeys).filter fun m => ¬ r.2.Listed m) = ((range G.maxKeys).filter fun m => ¬ z.Listed m) := by
    ext m
    simp only [mem_filter, listed m]
  unfold Upst.pot
  rw [card]
  refine add_le_add ?_ le_rfl
  by_cases h1 : ∃ m, r.2.Fooled g m
  · obtain ⟨m, hm⟩ := h1
    have h2 : ∃ m, z.Fooled g m := ⟨m, fooled m hm⟩
    simp [h2, show ∃ m, r.2.Fooled g m from ⟨m, hm⟩]
  · simp [h1]
end Key
end MoulinMajority
