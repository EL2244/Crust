import Gyre.Records.Proof.InvTest
/-! # Records, links to newcomers and gifts under the invariant -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice pick)
open Gyre.Keyed (Key closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {τ : Type} {z : Seeds p.N π} {ρ : Reader z τ} {enc : Text p π → Bytes} {s : State p π} {t t' : τ}

/-- A record that passes its check lists, for each honest member, a key that the member has drawn for the purpose. -/
theorem checkRecord_runs (g : Good ρ enc s t) {u R links ok} (run : ρ.Runs (checkRecord enc u R links) t ok t') (h : ok) :
    s.seeds.Covers u R := by
  obtain ⟨v, r, rfl⟩ := run.map
  refine ⟨h.1, h.2.1, h.2.2.1, fun l hl hc => ?_⟩
  obtain ⟨a, b, -, e, l2⟩ := r.each l
  exact g.signed l (.link u (R.keys l)) ((Quiet.each fun _ => Quiet.signedBy ..).old r
    (l2.2 _ _ (e.le.2 _ _ (e.signedBy (h.2.2.2 l hl) hc))))
/-- A giver reaches the members of the new committee, and the honest ones on links. -/
theorem reach_runs (g : Good ρ enc s t) {n : ℕ} {x} (hx : s.procs[n]? = some x) {old R r} (hj : x.job = .reshare old R r)
    {τ' : Type} {ρ' : Reader z τ'} {links t₁ t₂} (run : ρ'.Runs (reach s.seeds x R) t₁ (some links) t₂) (j) :
    ((links j).isSome ↔ j ∈ R.com.members) ∧ ∀ e ∈ links j, j ∉ p.C → secret z (R.keys j) e.1 = some e.2 := by
  have f := g.procs n x hx
  obtain ⟨v, r, e⟩ := run.map
  split at e
  · cases e
  next all =>
  obtain rfl : links = v := Option.some.inj e
  obtain ⟨a, b, -, e, -⟩ := r.each j
  by_cases hm : j ∈ R.com.members
  · refine ⟨⟨fun _ => hm, fun _ => Option.isSome_iff_ne_none.2 fun h => all ⟨j, hm, h⟩⟩, fun c hc hh => ?_⟩
    rw [if_pos hm] at e
    have cov := (f.fresh ((some old, R.label, R.com), R) (by rw [hj]; rfl)).2.2.2 j hm hh
    exact g.linkTo_runs cov (.inr (by rw [hj]; rfl)) e c hc
  · rw [if_neg hm] at e
    simp [e.pure.1, hm]
/-- The parcels carry the ciphertexts of the links, and the giver signs them and nothing else. -/
theorem hand_runs {x : Proc p π} {sid V links share o} (run : ρ.Runs (hand enc x sid V links share) t o t') :
    (∀ j, (o.parcels j).map (·.1) = (links j).map (·.1)) ∧
      ∀ i m, ρ.Signed t' i m → ρ.Signed t i m ∨ i = x.party ∧ m = enc (.gift sid V o.parcels) := by
  obtain ⟨a, t₁, r1, run⟩ := run.bind
  obtain ⟨σ, t₂, r2, run⟩ := run.bind
  obtain ⟨rfl, rfl⟩ := run.pure
  refine ⟨fun j => ?_, fun i m h => (r2.sign i m h).imp_left
    ((Quiet.each fun _ => Quiet.elim (.pure _) fun _ => (Quiet.ask _).map _).old r1)⟩
  obtain ⟨u, u', -, e, -⟩ := r1.each j
  cases hl : links j with
  | none => rw [hl] at e; exact congrArg (Option.map _) e.pure.1
  | some c => rw [hl] at e; obtain ⟨y, -, e⟩ := e.map; exact congrArg (Option.map _) e
/-- A vector is read only from a member of the old committee whose signature on the parcels holds. -/
theorem gather_runs {b j} {sid : Batch p π} {V gifts got} (run : ρ.Runs (gather enc b j sid V gifts) t got t') (i) (h : (got i).isSome) :
    i ∈ sid.1.com.members ∧ ∃ a σ, gifts i = some (a, σ) ∧ (a j).isSome ∧ (i ∉ p.C → ρ.Signed t i (enc (.gift sid V a))) := by
  have q := fun i m => (Quiet.gather enc b j sid V gifts).old run (i := i) (m := m)
  rw [gather_eq] at run
  obtain ⟨u, u', -, e, l⟩ := run.each i
  have le := e.le
  rcases hg : gifts i with _ | ⟨a, σ⟩ <;> rw [hg] at e
  · simp [e.pure.1] at h
  obtain ⟨ok, v, r1, e⟩ := e.bind
  rcases e.ite with ⟨c, e⟩ | ⟨-, e⟩
  · refine ⟨c.1, a, σ, rfl, ?_, fun hi => q _ _ (l.2 _ _ (le.2 _ _ (r1.signedBy c.2 hi)))⟩
    cases ha : a j with
    | none => dsimp only at e; rw [ha] at e; simp [e.pure.1] at h
    | some w => rfl
  · simp [e.pure.1] at h
/-- What the checks of a newcomer give. An honest giver whose vector is read has sent its shares in this batch. -/
theorem arrive_runs (g : Good ρ enc s t) {j} {sid : Batch p π} {V links gifts got}
    (run : ρ.Runs (arrive enc s.seeds j sid V links gifts) t (some got) t') :
    ∃ old R r, ∃ b : Slot π, sid.1 = .reshare old R r ∧ s.seeds[b.val]? = some (j, (some old, R.label, R.com), R.keys j) ∧ j ∉ p.C ∧
      j ∈ R.com.members ∧ old.record.com.Ok ∧ old.record.com.Fit ∧ s.seeds.Covers (some old, R.label, R.com) R ∧
      ∀ i, (got i).isSome → i ∈ old.record.com.members ∧ ∃ a σ, gifts i = some (a, σ) ∧ (a j).isSome ∧
        (i ∉ p.C → Sourced z s i (.gift sid V a)) := by
  obtain ⟨_ | _ | ⟨old, R, r⟩, M⟩ := sid
  · cases run.pure.1
  · cases run.pure.1
  rw [arrive_reshare] at run
  cases hb : s.seeds.slot (· = (j, (some old, R.label, R.com), R.keys j)) with
  | none => rw [hb] at run; cases run.pure.1
  | some b =>
    rw [hb] at run
    obtain ⟨ok, u, r1, run⟩ := run.bind
    rcases run.ite with ⟨c, run⟩ | ⟨-, run⟩
    · obtain ⟨v, r2, e⟩ := run.map
      obtain rfl : got = v := Option.some.inj e
      have sl := Drawn.slot_eq hb
      refine ⟨old, R, r, b, rfl, sl, (g.seeds _ _ sl).1, c.1, c.2.1, c.2.2.1, checkRecord_runs g r1 c.2.2.2, fun i hi => ?_⟩
      obtain ⟨a1, a, σ, a2, a3, a4⟩ := gather_runs r2 i hi
      exact ⟨a1, a, σ, a2, a3, fun h => g.signed i _ ((Quiet.checkRecord ..).old r1 (a4 h))⟩
    · cases run.pure.1
theorem pick_large {c : Committee p} {J : Finset (Party p)} {v x} (h : pick c J v = some x) : 2 * c.f + 1 ≤ J.card := by
  obtain ⟨G, hG, -⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨a, b⟩ := Finset.mem_powersetCard.1 (Finset.mem_filter.1 (Finset.mem_toList.1 (List.mem_of_head? hG))).1
  have := Finset.card_le_card a
  omega
/-- A pick that succeeds in a fit committee has an honest giver. -/
theorem pick_honest {c : Committee p} (fit : c.Fit) {J : Finset (Party p)} (hJ : J ⊆ c.members) {v x} (h : pick c J v = some x) :
    ∃ i ∈ J, i ∉ p.C := by
  by_contra no
  push Not at no
  have := (Finset.card_le_card fun i hi => Finset.mem_inter.2 ⟨no i hi, hJ hi⟩).trans fit
  have := pick_large h
  omega
/-- A newcomer that stores a share has read an honest giver, which holds the old sharing. -/
theorem arrive_giver (g : Good ρ enc s t) {j} {sid : Batch p π} {V links gifts got}
    (run : ρ.Runs (arrive enc s.seeds j sid V links gifts) t (some got) t') {old R r} (hs : sid.1 = .reshare old R r) {w v}
    (h : pick old.record.com {i | (got i).isSome} w = some v) :
    ∃ i ∉ p.C, (got i).isSome ∧ (s.stored i old).isSome ∧ ∃ y ∈ s.dealer sid i, .shares V [] ∈ y.2.said := by
  obtain ⟨old', R', r', b, e, -, -, -, -, fit, -, all⟩ := arrive_runs g run
  cases hs.symm.trans e
  obtain ⟨i, hi, hc⟩ := pick_honest fit (fun i hi => (all i (Finset.mem_filter.1 hi).2).1) h
  obtain ⟨-, a, σ, -, -, src⟩ := all i (Finset.mem_filter.1 hi).2
  obtain ⟨⟨n, y⟩, h1, h2, -⟩ := src hc
  obtain ⟨-, a2, a3, a4, -⟩ := State.dealer_iff.1 h1
  exact ⟨i, hc, (Finset.mem_filter.1 hi).2, a3 ▸ (g.procs n y a2).holds old (by rw [a4, hs]; rfl), _, h1, h2⟩
/-- The share that a newcomer stores meets the invariant. -/
theorem arrive_held (g : Good ρ enc s t) {j} {sid : Batch p π} {V links gifts got}
    (run : ρ.Runs (arrive enc s.seeds j sid V links gifts) t (some got) t') {old R r} (hs : sid.1 = .reshare old R r) {w v}
    (h : pick old.record.com {i | (got i).isSome} w = some v) (u) : OnDisk s (j, .moved old R r sid.2 V, u) := by
  obtain ⟨i, -, -, st, -⟩ := arrive_giver g run hs h
  obtain ⟨old', R', r', b, e, sl, hj, hm, -, -, cov, -⟩ := arrive_runs g run
  cases hs.symm.trans e
  refine ⟨hj, hm, cov, fun d h1 h2 => ?_⟩
  rcases Nat.lt_or_eq_of_le (show d ≤ old.depth + 1 from h2) with h3 | rfl
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 st
    exact (g.disk _ (stored_mem hk)).depth d h1 (Nat.le_of_lt_succ h3)
  · exact ⟨_, List.mem_of_getElem? sl, rfl⟩
/-- The name that a newcomer stores is short enough to translate. -/
theorem arrive_depth (g : Good ρ enc s t) {j} {sid : Batch p π} {V links gifts got}
    (run : ρ.Runs (arrive enc s.seeds j sid V links gifts) t (some got) t') {old R r} (hs : sid.1 = .reshare old R r) {w v}
    (h : pick old.record.com {i | (got i).isSome} w = some v) : old.depth < π.slots :=
  g.depth_held (arrive_held g run hs h v)
end Gyre.Records
