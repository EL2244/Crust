import Moulin.Proof.Engine.RunCap
import MoulinUnaided.Proof.Shared.RunBase
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared
open Classical Finset
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {μ : Mode F} {w : World G}
private theorem opened (h : Reach ρ S μ w) (hμ : ∀ s, μ.Opening ρ s) : w.Opened := by
  induction h with
  | empty => exact opened_empty
  | step hr hm ih => exact ih.moves hr.sane (hμ _) hm.base
private theorem late (h : Reach ρ S μ w) (hμ : ∀ s, μ.Opening ρ s) {a : Run G} (ha : a ∈ w.runs) {k}
    (hw : a.wait = some (some .four, k)) : 2 ≤ a.dg.2.length := by
  have ho := opened h hμ
  by_contra hl
  rcases Nat.lt_or_ge a.dg.2.length 1 with h0 | h1
  · have := (ho.zero a ha _ k hw (List.eq_nil_of_length_eq_zero (by omega))).1; simp at this
  · have := ho.one a ha _ k hw (by omega); simp at this
theorem Reach.counted (h : Reach ρ S μ w) (hμ : ∀ s, μ.Opening ρ s) (h4 : ∀ s, μ.Once ρ s) : w.Counted := by
  induction h with
  | empty => exact ⟨nofun, nofun, nofun⟩
  | @step x w w' hw hm ih =>
    have hs := hm.sane hw.sane
    have drop {c a} : (w.drop c a).Counted := ih.of_runs rfl fun b hb hb' => by
      rcases List.mem_or_eq_of_mem_set hb with hb | rfl
      exacts [hb, by simp at hb']
    cases hm with
    | stay => exact ih
    | refuse => exact drop
    | audit => exact drop
    | pass => exact ih.of_runs rfl fun _ h _ => h
    | four _ _ _ h => exact ih.of_runs h.frame.2.1 fun _ h' _ => h.frame.1 ▸ h'
    | @start _ j t x y hS _ hn =>
      have hp : Fours (μ.steps ρ (S t) w.runs.length j t x).run (if t.to.isSome then 1 else 0) ∧
          ∃ o, Opens j o (μ.steps ρ (S t) w.runs.length j t x) := by
        unfold Mode.steps
        split
        · exact ⟨h4 _ _ t j x (hw.ok t hS.1), _, hμ _ _ t j x⟩
        split
        · exact ⟨fours_member (scene ρ (S t) t) j x (hw.ok t hS.1), _, opens_member _ j x⟩
        next hj =>
          have : t.to.isSome := by
            have := (mem_union.1 (mem_sdiff.1 hS.2.1).1).resolve_left hj
            cases ht : t.to <;> simp_all [Task.new]
          exact ⟨(if_pos this).symm ▸ fours_newcomer j _, _, opens_newcomer j _⟩
      refine World.Counted.after (w := w.push _) (ih.of_runs rfl fun a ha hw => ?_) (by simp [World.push]) hs hn ?_ ?_ ?_
      · exact (List.mem_append.1 ha).resolve_right fun h => by rw [List.mem_singleton.1 h] at hw; cases hw
      · have := hp.1; split at this; exacts [this, this.succ]
      · rintro (⟨τ, hm, e1, -, e3⟩ | hto)
        · exact (ih.late τ hm e1 (List.getLast?_eq_none_iff.1 (rid_last e3).2)).elim
        · simpa only [show t.to = none from hto, Option.isSome_none, Bool.false_eq_true, if_false] using hp.1
      · rintro - m k rfl
        obtain ⟨_, ho⟩ := hp.2
        obtain h | ⟨_, _, h, h', -⟩ := ho _ hn <;> cases h
        simp [h']
    | @reply _ c a e k r held off g w1 y ha hk hA hf hn =>
      obtain ⟨e1, e2, -⟩ := fourth_if hf
      have hl := (ih.left a (List.mem_of_getElem? ha) e k hk).2
      refine World.Counted.after (w := w1) (ih.of_runs e2 fun _ h _ => e1 ▸ h) (e1 ▸ (List.getElem?_eq_some_iff.1 ha).1) hs hn
        (hl _).1 (fun hS => (hl _).2 ?_) nofun
      rcases hS with ⟨τ, hm, e3, e4, e5⟩ | hto
      · rw [e2] at hm
        obtain ⟨e6, e7⟩ := rid_last e5
        by_cases hd : a.dg.2 = []
        · obtain ⟨b, hb, e8, -, e9⟩ := hw.sane.tags τ hm
          obtain ⟨c', hc'⟩ := List.getElem?_of_mem hb
          have hr : b.dg.2.getLast? = some r := by
            rw [getLast?_of_suffix e9 (ih.late τ hm e3), e7]; simp [World.heard, hd]
          have := (hw.sane.nonce c' b hc' r hr).1
          rw [e8, e4, show (w1.heard μ a e r off).party = a.party from rfl, (hA.1 hd).1] at this
          cases this; cases ha.symm.trans hc'; simp [hd] at hr
        · refine .inl ⟨τ, hm, e3, e4, e5.trans ?_⟩
          obtain ⟨r', l, hl⟩ := List.exists_cons_of_ne_nil hd
          simp [Digest.rid, World.heard, hl, List.getLast?_cons_cons]
      · exact .inr hto
theorem Reach.ripe_reply (hG : G.Ok) (h : Reach ρ S μ w) (hμ : ∀ s, μ.Opening ρ s) (h4 : ∀ s, μ.Once ρ s) {c : ℕ} {a : Run G} {k r}
    (ha : w.runs[c]? = some a) (hw : a.wait = some (some .four, k)) (hr : w.Admits c a (some .four) r) : w.Ripe a.dg := by
  have hm := List.mem_of_getElem? ha
  obtain ⟨r, ht⟩ := Option.isSome_iff_exists.1 (((h.counted hμ h4).left a hm _ k hw).1 rfl)
  refine ⟨?_, (hr.2 _ rfl).near, ((opened h hμ).late a hm (late h hμ hm hw)).near⟩
  rw [Task.new, ht]
  exact honest_of_quorum hG subset_rfl ((h.sane.seat a hm).1.1 r ht)
theorem Reach.fours (hG : G.Ok) (h : Reach ρ S μ w) (hμ : ∀ s, μ.Opening ρ s) (h4 : ∀ s, μ.Once ρ s) :
    (w.fours.map (·.1)).Nodup ∧ ∀ d ∈ w.fours.map (·.1), w.Ripe d ∧ d.near = d := by
  induction h with
  | empty => exact ⟨.nil, nofun⟩
  | @step x w w' hw hm ih =>
    have key {l : List (Digest G × Coin)} (e : w'.fours = l) (h : (l.map (·.1)).Nodup ∧ ∀ d ∈ l.map (·.1), w.Ripe d ∧ d.near = d) :
        (w'.fours.map (·.1)).Nodup ∧ ∀ d ∈ w'.fours.map (·.1), w'.Ripe d ∧ d.near = d := e ▸ ⟨h.1, fun d hd =>
      ⟨⟨(h.2 d hd).1.1, nearTagged_of_suffix hm.grows.tags (h.2 d hd).1.2.1, nearTagged_of_suffix hm.grows.tags (h.2 d hd).1.2.2⟩,
        (h.2 d hd).2⟩⟩
    have four {d g w1} (hd : w.Ripe d) (hf : w.Fourth d g w1) :
        (w1.fours.map (·.1)).Nodup ∧ ∀ d ∈ w1.fours.map (·.1), w.Ripe d ∧ d.near = d := by
      rcases hf with ⟨-, rfl⟩ | ⟨hn, rfl⟩
      · exact ih
      · exact ⟨List.nodup_cons.2 ⟨not_mem_of_lookup hn, ih.1⟩, List.forall_mem_cons.2 ⟨⟨hd.near, d.near_near⟩, ih.2⟩⟩
    have after (w1 : World G) c a y : (w1.after μ c a y).2.fours = w1.fours := by
      obtain ⟨_, _, e, -⟩ := after_wait (μ := μ) w1 c a y; rw [e]
    cases hm with
    | four h0 h1 h2 hf => exact key rfl (four ⟨h0, h1.near, h2⟩ hf)
    | start => exact key (after ..) ih
    | reply ha hk hA hf =>
      refine key (after ..) ?_
      split at hf
      next he => subst he; exact four (hw.ripe_reply hG hμ h4 ha hk hA) hf
      next => exact hf.2 ▸ ih
    | _ => exact key rfl ih
theorem Reach.fours_lt_coin (hG : G.Ok) (h : Reach ρ S μ w) (hμ : ∀ s, μ.Opening ρ s) (h4 : ∀ s, μ.Once ρ s) {d : Digest G}
    (h0 : (d.1.new \ G.C).Nonempty) (ht : w.NearTagged .four d) (h1 : w.NearTagged .one d.rid)
    (hn : w.fours.lookup d.near = none) : w.fours.length < G.R := by
  simpa [Nat.succ_le_iff] using ripe_le hG h.sane (h.counted hμ h4)
    (List.nodup_cons.2 ⟨not_mem_of_lookup hn, (h.fours hG hμ h4).1⟩)
    (List.forall_mem_cons.2 ⟨⟨World.Ripe.near ⟨h0, ht, h1⟩, d.near_near⟩, (h.fours hG hμ h4).2⟩)
theorem hybrid_shape (π : Moulin.Engine.Task G → Trapdoor G) (i : ℕ) (back) :
    (∀ s, (hybrid (F := F) ρ S π i none back).Opening ρ s) ∧ ∀ s, (hybrid (F := F) ρ S π i none back).Once ρ s :=
  ⟨fun _ _ _ j x => opens_member _ j x, fun s _ t j x h => fours_member (scene ρ s t) j x h⟩
end MoulinUnaided.Engine.Shared
