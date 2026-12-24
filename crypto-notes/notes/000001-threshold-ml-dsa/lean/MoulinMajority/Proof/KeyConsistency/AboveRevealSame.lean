import MoulinMajority.Proof.KeyConsistency.AboveRevealMove
import MoulinMajority.Proof.KeyConsistency.AboveRevealRare
import MoulinMajority.Proof.Packed.UpKey
noncomputable section
namespace MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles}
namespace Key

private theorem rid_task {d : Transcript G} {I : SessionId G} (hd : d.sid = some I) : I.1 = d.task := by
  unfold Transcript.sid at hd
  cases h : d.past.getLast? <;> simp [h] at hd
  rw [← hd]
theorem rid_upto (d : Transcript G) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ d.past.length) : (d.upto n).sid = d.sid := by
  simp only [Transcript.sid, Transcript.upto, List.getLast?_drop]
  split_ifs <;> first | omega | rfl
theorem tags_passed {z : Upst G} {ds : List (Due G)} (hw : Well z.1 g z.2.1 ds) :
    ∀ τ ∈ z.2.1.tags, (∃ ρ, τ.2.1.task = .keygen ρ) →
      ∃ (no : ℕ) (I : SessionId G) (v : Party G → OutputShares), z.1.committed[no]? = some (I, v) ∧ τ.2.1.sid = some I := by
  intro τ hτ ⟨ρ, hρ⟩
  obtain ⟨a, -, C, hC, -, -, hR, -⟩ := hw.tidy.tags τ hτ
  have hu := hR.under
  simp only [World.crowds, List.getElem?_mapIdx, Option.mem_def, Option.map_eq_some_iff] at hC
  obtain ⟨D, hD, rfl⟩ := hC
  obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.1 hw.owes
  have hn : a.own.1 < ds.length := (List.getElem?_eq_some_iff.1 hD).1
  have hn' : a.own.1 < z.1.committed.length := hlen ▸ hn
  obtain ⟨hr, hp⟩ := hall a.own.1 hn hn'
  refine ⟨a.own.1, (z.1.committed.get ⟨a.own.1, hn'⟩).1, (z.1.committed.get ⟨a.own.1, hn'⟩).2, by simp, ?_⟩
  have hb : ds.get ⟨a.own.1, hn⟩ = D := by simpa [List.get_eq_getElem] using (List.getElem?_eq_some_iff.1 hD).2
  rw [hb] at hr hp
  obtain ⟨h1, h2⟩ := hu
  simp only [Crowd.len, Nat.add_sub_cancel] at h1 h2
  rw [Transcript.after_of_make ((congrArg Transcript.task h2).symm.trans hρ)] at h1 h2
  rw [← rid_upto τ.2.1 (n := D.base.past.length) hp.long.1 (by omega), h2]
  exact hr
theorem firstTag_cons {s s' : State G} {τ : Tag G} (h : s'.tags = τ :: s.tags) (I : SessionId G) :
    s'.firstTag I = (s.firstTag I).or (if τ.2.1.sid = some I then some τ.2.1 else none) := by
  simp only [State.firstTag, h, List.reverse_cons, List.find?_append]
  cases e : s.tags.reverse.find? (fun y => decide (y.2.1.sid = some I)) <;> split_ifs <;> simp_all
theorem firstTag_rid {s : State G} {I : SessionId G} {d : Transcript G} (h : s.firstTag I = some d) : d.sid = some I := by
  simp only [State.firstTag, Option.map_eq_some_iff] at h
  obtain ⟨τ, hτ, rfl⟩ := h
  simpa using List.find?_some hτ
theorem idx_unique {l : List (SessionId G × (Party G → OutputShares))} (nd : (l.map (·.1)).Nodup) {no no' : ℕ} {I : SessionId G}
    {v v' : Party G → OutputShares} (h : l[no]? = some (I, v)) (h' : l[no']? = some (I, v')) : no = no' := by
  have a := List.getElem?_eq_some_iff.1 h
  have b := List.getElem?_eq_some_iff.1 h'
  refine (nd.getElem_inj_iff (i := no) (j := no') (hi := by simpa using a.1) (hj := by simpa using b.1)).1 ?_
  simp [a.2, b.2]
theorem lookup_some {l : List (SessionId G × (Party G → OutputShares))} {no : ℕ} {I : SessionId G} {v : Party G → OutputShares}
    (h : l[no]? = some (I, v)) : l.lookup I ≠ none := by
  intro e
  simp only [List.lookup_eq_none_iff] at e
  have := e (I, v) (List.mem_of_getElem? h)
  simp_all
theorem newDig_plant (z : Upst G) (a : ℕ → Omega) (y : OnlineMove G) : newDig (z.plant a).2.1 y = newDig z.2.1 y := by
  cases y <;> simp [newDig, runs_plant, List.getElem?_map] <;> rfl
theorem reveal_after {x : Move G} {z : Upst G} {m : ℕ} (hz : Upst.Inv g z) (hl : z.2.2 = false)
    (h : RevealsAt g x z m) : ∃ y, x = .online y := by
  by_contra hx0
  have hx : ∀ y, x ≠ .online y := fun y e => hx0 ⟨y, e⟩
  obtain ⟨hm0, r, hr, no, I, v, hp, hk, hmk, hft⟩ := h
  obtain ⟨ht, hpass⟩ := early_step (g := g) World.ideal0 x hx z.1 z.2 r hr
  have cl : z.Clauses g := hz.2.2.resolve_left (by simp [hl])
  obtain ⟨ds, hw⟩ := cl.well
  have make_not_batch (τ : Tag G) (hb : τ.2.1.task matches .batch ..) (hτ : τ.2.1.sid = some I) : False := by
    have := (rid_task hτ).symm
    rw [← this] at hmk
    revert hb hmk; cases τ.2.1.task <;> simp
  have old : (z.2.1.firstTag I).isSome := by
    rcases ht with e | ⟨τ, e, hb⟩
    · have : r.2.2.1.firstTag I = z.2.1.firstTag I := by simp only [State.firstTag, e]
      rwa [← this]
    · rw [firstTag_cons e] at hft
      cases e' : z.2.1.firstTag I with
      | some d => rfl
      | none =>
        rw [e'] at hft
        split_ifs at hft with hτ
        · exact (make_not_batch τ hb hτ).elim
        · simp at hft
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 old
  have hn : no < z.1.committed.length ∨ no = z.1.committed.length ∧ z.1.committed.lookup I = none := by
    rcases hpass with e | ⟨I', v', hlk, e⟩
    · left; rw [← e]; exact (List.getElem?_eq_some_iff.1 hp).1
    · have hl2 := (List.getElem?_eq_some_iff.1 hp).1
      rw [e, List.length_append, List.length_singleton] at hl2
      by_cases hlt : no < z.1.committed.length
      · exact .inl hlt
      · right
        have hno : no = z.1.committed.length := by omega
        refine ⟨hno, ?_⟩
        rw [e, hno, List.getElem?_append_right le_rfl, Nat.sub_self] at hp
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hp
        rw [← hp.1]; exact hlk
  rcases hn with hlt | ⟨-, hlk⟩
  ·
    have hp' : z.1.committed[no]? = some (I, v) := by
      rcases hpass with e | ⟨I', v', -, e⟩
      · rwa [e] at hp
      · rwa [e, List.getElem?_append_left hlt] at hp
    have hk' : z.keyNo no = m := by
      rw [← hk]
      unfold Upst.keyNo
      rcases hpass with e | ⟨I', v', -, e⟩
      · rw [e]
      · rw [e, List.take_append_of_le_length (le_of_lt hlt)]
    exact hm0 ⟨no, I, v, hp', hk', hmk, old⟩
  ·
    obtain ⟨τ, hτ, hτI⟩ : ∃ τ ∈ z.2.1.tags, τ.2.1.sid = some I := by
      simp only [State.firstTag, Option.map_eq_some_iff] at hd
      obtain ⟨τ, hτ, rfl⟩ := hd
      exact ⟨τ, List.mem_reverse.1 (List.mem_of_find?_eq_some hτ), by simpa using List.find?_some hτ⟩
    obtain ⟨no2, I2, v2, hp2, hr2⟩ := tags_passed hw τ hτ (rid_task hτI ▸ make_of_matches hmk)
    rw [hτI, Option.some.injEq] at hr2
    subst hr2
    exact lookup_some hp2 hlk
theorem revealed_rid {y : OnlineMove G} {z : Upst G} {m : ℕ} (h : RevealsAt g (.online y) z m) :
    ∃ no I v, z.1.committed[no]? = some (I, v) ∧ z.keyNo no = m ∧ (I.1 matches .keygen _) ∧ z.2.1.firstTag I = none ∧
      ∃ D, newDig z.2.1 y = some D ∧ D.sid = some I := by
  obtain ⟨hm0, r, hr, no, I, v, hp, hk, hmk, hft⟩ := h
  obtain ⟨hw, -, ht⟩ := after_step (g := g) World.ideal0 y z.1 z.2 r hr
  have hp' : z.1.committed[no]? = some (I, v) := hw ▸ hp
  have hk' : z.keyNo no = m := by rw [← hk]; unfold Upst.keyNo; rw [hw]
  have hnone : z.2.1.firstTag I = none := by
    cases e : z.2.1.firstTag I with
    | none => rfl
    | some d => exact absurd ⟨no, I, v, hp', hk', hmk, by simp [e]⟩ hm0
  refine ⟨no, I, v, hp', hk', hmk, hnone, ?_⟩
  rcases ht with e | ⟨D, ev, hD, e⟩
  · have : r.2.2.1.firstTag I = z.2.1.firstTag I := by simp only [State.firstTag, e]
    rw [this, hnone] at hft; simp at hft
  · refine ⟨D, hD, ?_⟩
    rw [firstTag_cons e, hnone] at hft
    split_ifs at hft with hτ
    · exact hτ
    · simp at hft
theorem reveal_same {x : Move G} {z : Upst G} {m : ℕ} (hz : Upst.Inv g z) (hl : z.2.2 = false)
    (h : RevealsAt g x z m) (a : ℕ → Omega) : upStep g x (z.plant a) = upStep0 g x (z.plant a) := by
  obtain ⟨y, rfl⟩ := reveal_after hz hl h
  rfl
theorem reveal_one {x : Move G} {z : Upst G} {m m' : ℕ} (hz : Upst.Inv g z) (hl : z.2.2 = false)
    (h : RevealsAt g x z m) (h' : RevealsAt g x z m' ∨ Changed g x z m') : m' = m := by
  obtain ⟨y, rfl⟩ := reveal_after hz hl h
  obtain ⟨no, I, v, hp, hk, -, -, D, hD, hDr⟩ := revealed_rid h
  have nd := hz.1.passed.1
  rcases h' with h' | ⟨r, hr, no', hc⟩
  · obtain ⟨no', I', v', hp', hk', -, -, D', hD', hDr'⟩ := revealed_rid h'
    rw [hD, Option.some.injEq] at hD'
    subst hD'
    rw [hDr, Option.some.injEq] at hDr'
    subst hDr'
    rw [← hk', ← hk, idx_unique nd hp hp']
  · obtain ⟨hw, -, ht⟩ := after_step (g := g) World.ideal y z.1 z.2 r hr
    have keyNo_eq : r.2.keyNo no' = z.keyNo no' := by unfold Upst.keyNo; rw [hw]
    have pend (I' : SessionId G) (v' : Party G → OutputShares) (e' : z.1.committed[no']? = some (I', v'))
        (h0 : z.2.1.firstTag I' = none) (h1 : r.2.2.1.firstTag I' ≠ none) : I' = I := by
      rcases ht with e | ⟨D', ev, hD', e⟩
      · exact absurd (by simp only [State.firstTag, e] at h1 ⊢; exact h0) h1
      · rw [hD, Option.some.injEq] at hD'
        subst hD'
        rw [firstTag_cons e, h0] at h1
        split_ifs at h1 with hτ
        · rw [hDr, Option.some.injEq] at hτ; exact hτ.symm
        · simp at h1
    rcases hc with ⟨hk', ⟨⟨I', v', e', hm'⟩, hpz⟩, hno⟩ | ⟨hk', hno, ⟨⟨I', v', e', hm'⟩, hpr⟩⟩
    · have hpr : ¬ r.2.Pending no' := fun hp => hno ⟨⟨I', v', hw ▸ e', hm'⟩, hp⟩
      simp only [Upst.Pending, not_forall] at hpr
      obtain ⟨I'', v'', e'', hne⟩ := hpr
      rw [hw, e', Option.some.injEq, Prod.mk.injEq] at e''
      obtain ⟨rfl, rfl⟩ := e''
      have := pend I' v' e' (hpz I' v' e') hne
      subst this
      rw [← hk', ← hk, idx_unique nd hp e']
    · exfalso
      have hpz : ¬ z.Pending no' := fun hp => hno ⟨⟨I', v', hw ▸ e', hm'⟩, hp⟩
      simp only [Upst.Pending, not_forall] at hpz
      obtain ⟨I'', v'', e'', hne⟩ := hpz
      have := hpr I'' v'' (hw ▸ e'')
      rcases ht with e | ⟨D', ev, -, e⟩
      · simp only [State.firstTag, e] at this; exact hne this
      · rw [firstTag_cons e] at this
        cases e2 : z.2.1.firstTag I'' with
        | none => exact hne e2
        | some d => rw [e2] at this; simp at this
theorem reveal_shape : RevealShape G g := by
  intro x z m hz hl h
  obtain ⟨y, rfl⟩ := reveal_after hz hl h
  obtain ⟨no, I, v, hp, hk, hmk, hnone, D, hD, hDr⟩ := revealed_rid h
  refine ⟨no, I, v, D, hp, hk, hmk, hDr, fun a r hr => ?_⟩
  obtain ⟨hw, -, ht⟩ := after_step (g := g) World.ideal y (z.plant a).1 (z.plant a).2 r hr
  refine ⟨hw, fun d' hd' => ?_⟩
  have hn' : (z.plant a).2.1.firstTag I = none := hnone
  rcases ht with e | ⟨D', ev, hD', e⟩
  · have : r.2.2.1.firstTag I = (z.plant a).2.1.firstTag I := by simp only [State.firstTag, e]
    rw [this, hn'] at hd'; simp at hd'
  · rw [newDig_plant, hD, Option.some.injEq] at hD'
    subst hD'
    rw [firstTag_cons e, hn'] at hd'
    split_ifs at hd' <;> simp_all
end Key
structure MovesRest (G : Setup) (g : Oracles) : Prop where
  commutes : ∀ (x : Move G) z (a n : ℕ → Omega) m, Upst.Inv g z → z.2.2 = false → RevealsAt g x z m →
    (∀ m', Changed g x z m' → n m' = 0) →
    upStep g x ((z.plant a).plant n) = (upStep g x (z.plant a)).map fun r => (r.1, r.2.plant n)
  kept : ∀ (x : Move G) z (a : ℕ → Omega), Upst.Inv g z → (∀ m, a m ≠ 0 → RevealsAt g x z m) →
    ∀ r ∈ (upStep0 g x (z.plant a)).support, Upst.Inv g r.2
  listed : ∀ (x : Move G) z (a : ℕ → Omega) m, Upst.Inv g z → z.2.2 = false → RevealsAt g x z m →
    ∀ r ∈ (upStep g x (z.plant a)).support, ∀ m',
    (r.2.Listed m' ↔ z.Listed m' ∨ RevealsAt g x z m') ∧ (z.Listed m' → (r.2.Fooled g m' ↔ z.Fooled g m'))
  settled : ∀ (x : Move G) z (a : ℕ → Omega) m, Upst.Inv g z → z.2.2 = false → RevealsAt g x z m →
    ∀ r ∈ (upStep g x (z.plant a)).support,
    ∀ n n' : ℕ → Omega, (∀ m', m' ≠ m → n m' = n' m') → r.2.plant n = r.2.plant n'
open MoulinMajority.Key in
theorem famReveal_rest (ok : G.Ok) (good : G.maxKeys = 0 ∨ Up.Good g) (lost : UpLost G g) (rest : MovesRest G g) :
    FamReveal G g (Upst.Inv g) :=
  famReveal ok good lost ⟨fun _ _ a _ hz hl h => reveal_same hz hl h a, rest.commutes, rest.kept,
    fun _ _ _ _ hz hl h h' => reveal_one hz hl h h', rest.listed, rest.settled⟩ reveal_shape
end MoulinMajority
