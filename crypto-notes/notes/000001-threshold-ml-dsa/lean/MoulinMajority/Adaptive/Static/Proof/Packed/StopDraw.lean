-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.StopDraw`.
import MoulinMajority.Adaptive.Static.Proof.Soundness.DrawShape
open MoulinMajority.Adaptive.Packed
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan} {w : World G}

theorem Stop.shift_packed {c : ℕ} {a : PrepRun G} {r : Broadcast G} {p : Private G} {I : SessionId G}
    {K : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} (hC : a.party ∈ a.transcript.task.parties \ G.corrupt)
    (hrid : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I) (hl : w.tables.lookup I = none)
    (hkey : ∀ j ∈ a.transcript.task.parties \ G.corrupt, j ≠ a.party → (MoulinMajority.Adaptive.heard a r p a.own.2).own.1.named j = none)
    {shift : Vals →ₗ[Twin] Table G} (hsh : Halt.KeptShift a.transcript.task shift) {v : ℕ} {e : Vals} (he : Halt.Hidden a.transcript.task v e) (T : Table G) :
    let s : Outgoing G (PartyState G) := { body := fun o => { deal := fun b => entry a.transcript.task a.party o b, toCoordinator := toldCovers a.transcript.task a.party o } }
    let W (T : Table G) : World G := { w with tables := (I, T) :: w.tables }; let a' := MoulinMajority.Adaptive.heard a r p a.own.2
    (W (T + shift e)).flown c a' s K = ((W T).flown c a' s K).bump I (shift e) ∧
      s.body ((W (T + shift e)).own a') = s.body ((W T).own a') := by
  intro s W a'
  let S : SessionView G := ⟨a.transcript.task, a.transcript.task.plan, fun j => if j = a.party then a'.own else (⟨fun _ => none, 0, ∅⟩, 0)⟩
  have hown : ∀ T' : Table G, (W T').own a' = S.holds T' a.party := by
    intro T'
    have hr' : a'.transcript.sid = some I := hrid
    simp only [W, World.own, SessionView.holds, S, hr', Option.bind_some, List.lookup, beq_self_eq_true, Option.getD_some]
    rfl
  have hkeyed : S.Keyed a.transcript.task.parties a.transcript.task.parties := by
    intro i hi j hj hij
    simp only [S]
    by_cases hia : i = a.party <;> by_cases hja : j = a.party
    · exact absurd (hia.trans hja.symm) hij
    · subst hia
      simp only [if_neg hja]
      exact ⟨hkey j hj hja, by simp⟩
    · subst hja
      simp only [if_neg hia]
      exact ⟨by simp, hkey i hi hia⟩
    · simp only [if_neg hia, if_neg hja]
      exact ⟨by simp, by simp⟩
  have key := hsh.2 S hkeyed T v e he a.party hC
  have hbody : s.body ((W (T + shift e)).own a') = s.body ((W T).own a') := by
    simp only [s, hown, key.entry, key.told]
  have htab : w.tables.map (fun y => if y.1 = I then (y.1, y.2 + shift e) else y) = w.tables := by
    refine (List.map_congr_left fun y hy => if_neg fun e => ?_).trans (List.map_id _)
    exact Stop.lookup_ne_none' (List.mem_map.2 ⟨y, hy, e⟩) hl
  refine ⟨?_, hbody⟩
  simp only [World.flown, hbody]
  simp only [W, World.bump, List.map_cons, htab, if_true]
theorem Stop.drawShape (keeps : Keeps) {U : Above G} {aim : Aim G} {k : ℕ} {x : Move G} {z : World G × U.σ}
    (hG : G.Ok) (hρ : Fitting ρ) (hz : z.1.Sane ρ) (hk : z.1.ridAt k = none) : Stop.DrawShape ρ U aim k x z := by
  by_cases hex : ∃ r ∈ (Stop.host ρ U aim x z).support, ∃ I, r.2.1.ridAt k = some I
  swap
  · exact .inl fun r hr h => hex ⟨r, hr, h⟩
  right
  obtain ⟨r0, hr0, I0, hI0⟩ := hex
  have hm := (keeps G ρ hG hρ).2.2 U _ x z r0 hr0
  rcases Stop.moves_tables hm with ht | ⟨c, r, p, a, kk, I, T0, rfl, hc, hh, hI, hl, ht⟩
  · exfalso
    have e : r0.2.1.ridAt k = z.1.ridAt k := by
      simp only [World.ridAt]
      rw [show r0.2.1.tables = z.1.tables from ht]
    rw [e, hk] at hI0
    cases hI0
  have hlen : k = z.1.tables.length := by
    have h1 := Stop.ridAt_none_le hk
    have h2 := Stop.ridAt_some_lt hI0
    rw [show r0.2.1.tables = (I, T0) :: z.1.tables from ht, List.length_cons] at h2
    omega
  subst hlen
  have h0 : a.transcript.past = [] := by
    by_contra hne
    have hrid : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = a.transcript.sid := Stop.rid_append [r] hne
    exact Stop.lookup_ne_none' (Stop.mem_tables hz.toTidy hc hne (hrid ▸ hI)) hl
  have hIt : I.1 = a.transcript.task := Stop.task_of_rid (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hI
  have hOk : a.transcript.task.Ok := ((hz.runs c a hc).task).1
  obtain ⟨s, K, rfl, hs⟩ : ∃ s K, kk = .send s K ∧ s = if a.transcript.task.slots = 0 then
      { body := fun o => { deal := fun b => (ρ a.transcript.task).entry a.transcript.task a.party o b } } else
      { body := fun o => { deal := fun b => entry a.transcript.task a.party o b, toCoordinator := toldCovers a.transcript.task a.party o } } := by
    by_cases hk : a.transcript.task.slots = 0
    · obtain ⟨K, e⟩ := Stop.first_reply hz hc h0 hh hk
      exact ⟨_, K, e, (if_pos hk).symm⟩
    · obtain ⟨K, e⟩ := Stop.first_step hz hc h0 hh (Stop.member_packed _ _ _ hk)
      exact ⟨_, K, e, (if_neg hk).symm⟩
  refine ⟨I, _, _, Stop.law_first hc h0 hh hI hl, hIt ▸ hOk, fun T => ⟨Stop.ridAt_top (J := (I, T)) (l := z.1.tables) rfl,
    by simp [World.flown], fun v b => Stop.no_lister_draw hz h0 hl T v b⟩, ?_⟩
  by_cases hnew : I.1.receivers = ∅
  swap
  · exact .inl hnew
  by_cases hdead : ∃ j ∈ a.transcript.task.parties \ G.corrupt, j ≠ a.party ∧ (MoulinMajority.Adaptive.heard a r p a.own.2).own.1.named j ≠ none
  · refine .inr (.inl fun T => ?_)
    obtain ⟨j, hj, hja, hnm⟩ := hdead
    have hcl : c < z.1.runs.length := (List.getElem?_eq_some_iff.1 hc).1
    exact ⟨_, List.mem_of_getElem? (List.getElem?_set_self hcl), hI, .inr ⟨hIt ▸ hnew, j, hj, hja, hnm⟩⟩
  have hkey : ∀ j ∈ a.transcript.task.parties \ G.corrupt, j ≠ a.party → (MoulinMajority.Adaptive.heard a r p a.own.2).own.1.named j = none := fun j hj hja => by
    by_contra hne
    exact hdead ⟨j, hj, hja, hne⟩
  have hseat := ((hz.runs c a hc).task).2
  by_cases hk : a.transcript.task.slots = 0
  · rw [if_pos hk] at hs
    subst hs
    exact .inr (.inr (.inl ⟨hIt ▸ hk, fun shift hsh δ T => Stop.shift_draw hρ hOk hk (hIt ▸ hnew) (Finset.mem_sdiff.1 hseat).2 hIt hI hl
      hkey shift hsh δ T⟩))
  · rw [if_neg hk] at hs
    subst hs
    rw [Task.new_packed hk, Finset.union_empty] at hseat
    refine .inr (.inr (.inr ⟨hIt ▸ hk, fun shift hsh v e he T => ?_⟩))
    have := Stop.shift_packed (w := z.1) (c := c) (K := K) hseat hI hl hkey (hIt ▸ hsh) (hIt ▸ he) T
    exact ⟨this.1, congrArg Response.sent this.2⟩
end MoulinMajority.Adaptive
