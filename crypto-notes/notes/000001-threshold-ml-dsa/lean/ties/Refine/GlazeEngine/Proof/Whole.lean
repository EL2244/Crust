import Refine.GlazeEngine.Proof.Relay
import Refine.GlazeEngine.Proof.Session
import Refine.GlazeEngine.Proof.Box
import Refine.GlazeEngine.Proof.Honest
import Refine.GlazeEngine.Proof.Forms
/-! # The drivers on an honest network -/
noncomputable section
namespace Refine.GlazeEngine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_engine
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request
open Refine.Glaze (cshake keyOf coinsOf)
open Relay

/-- A start that passes has a ready string, and it passes alike where nothing is asked of the string. -/
theorem start_ready {ε ω H O ready κ a y seed} {z : Party (Pooling ε ω) × Bytes} (h : Pooling.party H O ready κ a y seed = .ok z) :
    ready ∧ Pooling.party H O True κ a y seed = .ok z := by
  have r : ready := (Truly.checked h).1.2.2.2.2.2.2.2.2.2
  exact ⟨r, eq_true r ▸ h⟩
theorem Network.Ended.congr {ε ω} {N : Network ε ω} {G id coins coins' given} (h : N.Ended G id coins given)
    (e : ∀ j < N.a.set.length, coins' j = coins j) : N.Ended G id coins' given :=
  ⟨fun j hj => e j hj ▸ h.1 j hj, fun τ c x hc => h.2 τ c x fun j hj => e j hj ▸ hc j hj⟩
theorem ended_of {α β} {R : α → β → Prop} {x y} (h : Ends R (.Ok x) y) : ∃ z, y = .ok z ∧ R x z := by
  cases y; exacts [h.elim, ⟨_, rfl, h⟩]

theorem returns [glaze_engine.Ext] : Returns := fun w c q members n G D at' id coins ready e => by
  intro a En
  rw [wholePool] at e
  obtain ⟨x | _, ex, e⟩ := ran e
  swap; · cases ok_injective e
  obtain ⟨s, es, e⟩ := ran e
  rcases el : s.mapM passed with _ | l <;> rw [el] at e
  · cases ok_injective e
  have asked := ((requests w).2 q).2
  split_ifs at asked with pl
  swap; · cases ok_injective (ex.symm.trans (asked.2.2 _ _).1)
  obtain ⟨p, ep, -⟩ := asked
  have len : members.length = a.set.length := by rw [← show _ = a.set from ready.ids, List.length_map]
  have two : 2 ≤ a.set.length := pl.1
  have nodup : a.set.Nodup := (List.isChain_iff_pairwise.1 pl.2.2.1).imp ne_of_lt
  have count : a.indices.length = members.length := by rw [Ask.indices, List.length_map, len]
  have idAt j (hj : j < members.length) : a.set[j]! = members[j].1.id.val := by
    rw [← show _ = a.set from ready.ids, getElem!_pos _ _ (by simpa using hj), List.getElem_map]
  have place j (hj : j < members.length) : a.set.idxOf members[j].1.id.val = j := by
    rw [← idAt j hj, getElem!_pos a.set j (len ▸ hj), nodup.idxOf_getElem]
  let run := run a.model G Met.read
  let Fit := Stocks c p.layout (some (a.seed cshake)) a.indices
  have seat j (hj : j < members.length) : (∀ s, ∀ f ∈ (En j).fields s members.length, f.dst ≠ .new) ∧ ∃ Is,
      (Fit → PartyRuns Is lattice (pooling cshake calls (En j) run) c ∧
        CoordinatorMeets (·.channel) Is (code lattice) calls (pooling cshake calls (En j) run) c (bytes ·.val = ·)) ∧
      (∀ y : Slice U8, pool.Pool.party lattice c members[j].1 q y members[j].2 ⦃ r =>
        Ends (fun x z => PartyIs (·.channel) Is x.1 (some z.1) ∧ bytes x.2.val = z.2) r
          (Pooling.party cshake calls Fit (keyOf members[j].1) a (bytes y.val) (bytes members[j].2.val)) ⦄) ∧
      (j = 0 → pool.Pool.coordinator lattice q ⦃ r =>
        Ends (fun x z => CoordinatorIs (·.channel) Is x.1 z.1 ∧ bytes x.2.val = z.2) r (Pooling.coordinator cshake a) ⦄) := by
    obtain ⟨B, hB, go⟩ := boxed w q p ep ready.far G D (at' j) _ (ready.seats j hj)
    obtain ⟨Is, h1, h2, h3⟩ := pools w _ _ _ lattice _ _ q p B _ ep go rfl rfl
    refine ⟨fun s f hf => ?_, Is, fun fit => ?_, fun y => h2 c _ y _ fun _ => (place j hj).symm, h3⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (count ▸ hf)
      rw [((B.shape s).2 i _ (List.getElem?_eq_getElem hi)).2.1]; nofun
    · have := h1 c
      dsimp only at this
      rw [unguarded _ fit] at this
      exact ⟨this.1 (hB c ready.string), this.2⟩
  have : Nonempty (Party (Pooling (Engine.Held G) (Stream → Moulin.Engine.Form × Fp)) × Bytes) :=
    ⟨⟨a.channel cshake 0 (fun _ => []) true, ⟨a, none, .empty, .start, (none, []), .nonces⟩, ⟨[], []⟩⟩, []⟩
  have dst := fun j hj => (seat j hj).1
  choose! Is meet start lead using fun j hj => (seat j hj).2
  have led := lead 0 (by omega) rfl
  rw [ex, spec_ok] at led
  obtain ⟨⟨C, task⟩, eC, hC, ht⟩ := ended_of led
  obtain ⟨ls, hs⟩ := same_at (ran_all es)
  obtain ⟨ll, hl⟩ := same_at (some_all el)
  have began j (hj : j < members.length) : ∃ z, Pooling.party cshake calls Fit (keyOf members[j].1) a task (bytes members[j].2.val) = .ok z ∧
      PartyIs (·.channel) (Is j) (l[j]'(by omega)).1 (some z.1) ∧ bytes (l[j]'(by omega)).2.val = z.2 := by
    have h := meets (start j hj _) (hs j (by omega) hj).symm
    have := hl j (by omega) (by omega)
    rw [deref_val, show bytes x.2.val = task from ht] at h
    generalize s[j]'(by omega) = r at h this
    cases r <;> cases this
    exact ended_of h
  choose! z hz hp hy using began
  have fit : Fit := (start_ready (hz 0 (by omega))).1
  have opened : Open members.length C := by
    cases (Truly.checked eC).2
    exact ⟨rfl, _, rfl, rfl, count, reads (by simp [nonces, plain])⟩
  have parties : C.ch.parties = ⟨false, a.indices, 0⟩ := by cases (Truly.checked eC).2; rfl
  obtain ⟨out, relay, lc, made⟩ := follows (m := members.length) (S := fun j => pooling cshake calls (En j) run) (meet 0 (by omega) fit).2
    (fun j hj => even (dst j hj)) (even (dst 0 (by omega))) (fun j hj p st y r h er => by
      have := (meet j hj fit).1 p st y h
      dsimp only at this
      split_ifs at this
      · simp [Glaze.Runs, er] at this
      · simpa only [Glaze.Runs, er, spec_ok] using this) n _ _ _ (fun j => some (z j).1) (fun j => (z j).2) _ (by simp; omega) (by simp; omega)
    (fun j hj => by simpa using hp j (by simp at hj; omega)) (fun j hj => by simpa using hy j (by simp at hj; omega)) hC opened e
  let at'' (i : ℕ) := members.getD (a.set.idxOf i) (members[0]'(by omega))
  have back j (hj : j < members.length) : at'' members[j].1.id.val = members[j] := by
    simp only [at'', place j hj]; exact List.getD_eq_getElem _ _ hj
  let N : Network _ _ := ⟨a, fun i => keyOf (at'' i).1, fun i => bytes (at'' i).2.val, En, En 0, fun j => (z j).1, fun j => (z j).2, C, task⟩
  have shape := forms a.model G D (at' 0) _ ⟨false, a.indices, 0⟩ calls pl.2.2.2.2.2 (ready.seats 0 (by omega)) rfl
  have member i (hi : i ∈ a.set.toFinset) : ∃ j, ∃ hj : j < members.length, i = members[j].1.id.val := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hi)
    exact ⟨j, len ▸ hj, by rw [← idAt j (len ▸ hj), getElem!_pos a.set j hj]⟩
  have starts : N.Starts cshake calls := by
    refine ⟨⟨parties ▸ shape.1, fun j _ => (len ▸ count) ▸ shape.2 _⟩, fun i hi k hk => ?_, eC, fun j hj => ?_⟩
    · obtain ⟨i, h₁, rfl⟩ := member i hi
      obtain ⟨k, h₂, rfl⟩ := member k hk
      simp only [N, back i h₁, back k h₂]
      exact ready.pairs _ (List.getElem_mem _) _ (List.getElem_mem _)
    · simp only [N, idAt j (len ▸ hj), back j (len ▸ hj)]
      exact ⟨rfl, (start_ready (hz j (len ▸ hj))).2⟩
  obtain ⟨n', ends⟩ := poolEnds _ _ cshake calls G Met.read N starts
  rcases fuel n n' _ _ _ relay with r | r <;> rw [show N.relay cshake calls G Met.read n' = _ from r] at ends
  swap; · simp [Passes, Tested] at ends
  obtain ⟨-, got, given, h1, h2⟩ := ends
  have each j (hj : j < coins.length) : got j = some (coinsOf coins[j]) ∧ ∀ y ∈ coins[j].shares.val, Glaze.CoinWords y := by
    obtain ⟨u, eu, hu⟩ := made j hj
    cases eu.symm.trans (h1 j (by show j < a.set.length; omega))
    exact hu
  refine ⟨N, out, given, rfl, rfl, rfl, fun y hy => ?_, starts, relay, lc, fun j hj => ⟨?_, (each j hj).2⟩, h2.congr fun j hj => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    simp only [N, back j hj, and_self]
  · rw [← (each j hj).1]; exact h1 j (by show j < a.set.length; omega)
  · have hj : j < coins.length := by have : j < a.set.length := hj; omega
    rw [(each j hj).1, List.getElem?_eq_getElem hj]; rfl
end Refine.GlazeEngine
