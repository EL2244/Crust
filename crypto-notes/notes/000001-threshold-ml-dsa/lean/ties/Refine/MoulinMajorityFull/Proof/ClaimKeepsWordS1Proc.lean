import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordS1Base
import Refine.MoulinMajorityFull.Proof.ClaimTie
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {B W : Type} {k : Kit G} {X : Tables}

theorem grantsAre_restart {h h' : Party G} (hne : h' ≠ h) {gs : List (Grant G)} {n : ℕ} {q : ApprovalsQ}
    (hg : GrantsAre X h' gs n q) : GrantsAre X h' (gs.filter (·.host ≠ h)) n q := by
  refine hg.congr ?_
  rw [List.filter_filter]
  refine List.filter_congr fun g _ => ?_
  by_cases e : g.host = h' <;> simp [e, hne]
theorem approvedTied_restart {hist hist' : List Point} {d : Hosts G} {h h' : Party G} (hne : h' ≠ h) {p : Proc G}
    {q : SignerQ B W} (hA : ApprovedTied X hist d h' p q) (hh : ∀ z ∈ hist, z ∈ hist') :
    ApprovedTied X hist' (restartOf k d h) h' p q :=
  { hA with
    duty := fun nm m => by rw [hA.duty]; simp [restartOf, List.mem_filter, hne]
    seen := fun x hx => hh _ (hA.seen x hx) }
theorem trace_restart {d : Hosts G} {h : Party G} {c : ℕ} {τ : Trace G} (hτ : d.traces[c]? = some τ)
    (hne : k.host τ.party ≠ h) : (restartOf k d h).traces[c]? = some τ := by
  simp [restartOf, List.getElem?_map, hτ, hne]
theorem readyTied_restart {pq : QParts B W} {d : Hosts G} {os : OnState G} {h : Party G} {p : Proc G} {q : SignerQ B W}
    (hr : ReadyTied X pq d os p q) (hhost : ∀ b rd, p.ready.lookup b = some rd → k.host rd.party ≠ h) :
    ReadyTied X pq (restartOf k d h) os p q := by
  refine ⟨fun b rb hb => ?_, hr.2⟩
  obtain ⟨rd, e1, e2, e3, e4, τ, hτ, e5⟩ := hr.1 b rb hb
  exact ⟨rd, e1, e2, e3, e4, τ, trace_restart hτ (by rw [e5.2.2.1]; exact hhost b rd e1), e5⟩

theorem committeeBy_held {hist : List Point} {ws : List (ℕ × Bytes)} {s : St G} {d : Hosts G}
    (hR : CommitteesTied X hist ws s d) {ro : Bytes} (hro : ∃ x ∈ s.committees, x.2.1 = ro) :
    ∃ ρ, s.committeeBy (X.hashed "cohort" [ro]) = some (ρ, ro) := by
  obtain ⟨x, hx, rfl⟩ := hro
  have e : x.2.2 = X.hashed "cohort" [x.2.1] := hR.hashes x hx
  cases hf : s.committees.find? (·.2.2 = X.hashed "cohort" [x.2.1]) with
  | none => exact absurd (List.find?_eq_none.1 hf x hx) (by simp [e])
  | some x' =>
    have hx' : x' = x := hR.inj x' (List.mem_of_find?_eq_some hf) x hx (by simpa [e] using List.find?_some hf)
    exact ⟨x.1, by rw [St.committeeBy, hf, hx']; rfl⟩
theorem committeeBy_laid {hist : List Point} {ws : List (ℕ × Bytes)} {s : St G} {d : Hosts G}
    (hR : CommitteesTied X hist ws s d) (y : Bytes) (ρ : ℕ) (dr : Bytes) (e : s.committeeBy y = some (ρ, dr)) :
    ∀ n, 1 ≤ n → n ≤ committeeSize dr → ∃ j, partyAt (G := G) ρ n = some j := by
  obtain ⟨x, hx, ex⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ex
  exact hR.laid x (List.mem_of_find?_eq_some hx)
theorem partyTie_spawn {hist : List Point} {ws : List (ℕ × Bytes)} {s : St G} {d : Hosts G} {h : Party G}
    (hR : CommitteesTied X hist ws s d) {box : Box} (hD : DiskTied k X s d h box.disk) {seed : Dig}
    (hek : (X.K.gen seed).1 = s.pk h) {ro : Bytes} (hro : ∃ x ∈ s.committees, x.2.1 = ro) (hedge : Bytes) (c : ℕ) :
    PartyTie X (s.spawned h ro hedge c) h (spawnProc ro hedge c)
      (SignerQ.fresh (B := B) (W := W) X (freshHost seed hedge c box) ro).party := by
  have hek' : (freshHost seed hedge c box).ek X = s.pk h := hek
  refine ⟨rfl, rfl, hek', rfl, fun nm y _ _ => ⟨rfl, fun _ _ e => by cases e⟩, fun nm y _ _ => ⟨rfl, fun _ _ e => by cases e⟩,
    fun y nm l1 l2 => ?_, fun y nm r b hl e => ?_, committeeBy_held hR hro,
    fun y ρ dr e => committeeBy_laid hR y ρ dr e⟩
  · have u := hD.keyShares y nm l1 l2
    rw [← hek'] at u; exact u
  · have u := hD.committees y nm r b
    rw [← hek'] at u; exact u hl e
theorem procTied_spawn {pq : QParts B W} {K : Kem} {hist : List Point} {ws : List (ℕ × Bytes)} {s : St G}
    {d : Hosts G} {os : OnState G} {h : Party G} (hR : CommitteesTied X hist ws s d) {box : Box}
    (hD : DiskTied k X s d h box.disk) {seed : Dig} (hek : (X.K.gen seed).1 = s.pk h) {ro : Bytes}
    (hro : ∃ x ∈ s.committees, x.2.1 = ro) (hedge : Bytes) (c : ℕ) (hseed : seed = os.2.2.1 h) :
    ProcTied pq K X (s.spawned h ro hedge c) (restartOf k d h) os h (spawnProc ro hedge c)
      (SignerQ.fresh X (freshHost seed hedge c box) ro) where
  mem := partyTie_spawn hR hD hek hro hedge c
  grants := ⟨0, Nat.le_refl _, GrantsAre.start X d.grants⟩
  runs := fun _ _ _ _ hw => by cases hw
  number := rfl
  started := rfl
  closed := fun e he => by cases he
  cleared := fun e => by cases e
  nodup := List.nodup_nil
  fresh := fun e he => by cases he
  qcalls := rfl
  traced := fun e he => by cases he
  seeded := ⟨hseed, rfl⟩
  startedLe := Nat.zero_le _
  owners := fun e he => by cases he
  rounds := fun e he => by cases he
  joinRep := fun nm y e _ he => by simp [spawnProc] at he
  keyed := by
    refine ⟨?_, fun g hg hh _ => ?_⟩
    · show List.length _ = 0
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro g hg
      simp only [restartOf, List.mem_filter, decide_eq_true_eq] at hg
      simp [hg.2]
    · simp only [restartOf, List.mem_filter, decide_eq_true_eq] at hg
      exact absurd hh hg.2
theorem approvedTied_spawn (hist : List Point) (d : Hosts G) (h : Party G) (host : Host) (ro hedge : Bytes) (c : ℕ) :
    ApprovedTied X hist (restartOf k d h) h (spawnProc ro hedge c) (SignerQ.fresh (B := B) (W := W) X host ro) where
  names := fun x hx => by cases hx
  pairs := fun x hx => by cases hx
  held := fun a v hv => by cases hv
  party := fun a => rfl
  duty := fun nm m => by simp [spawnProc, restartOf, List.mem_filter]
  seen := fun x hx => by cases hx
  inj := fun x hx => by cases hx
  phases := fun r a hw => by cases hw
  lens := fun x hx => by cases hx
  size := Nat.le_refl _
  phasesHeld := fun r a hw => by cases hw
  runsOnline := fun e he => by cases he
theorem readyTied_spawn (pq : QParts B W) (d : Hosts G) (os : OnState G) (host : Host) (ro hedge : Bytes) (c : ℕ) :
    ReadyTied X pq d os (spawnProc ro hedge c) (SignerQ.fresh X host ro) :=
  ⟨fun _ _ hb => (by cases hb), fun _ _ _ hb => (by cases hb)⟩
theorem takes_spawn (host : Host) {ro : Bytes} (hr : Words.committeeTakes X ro) :
    (SignerQ.fresh (B := B) (W := W) X host ro).Takes X :=
  ⟨hr, fun _ _ he => (by cases he), fun _ _ he => (by cases he)⟩
theorem procTied_restart {pq : QParts B W} {K : Kem} {s : St G} {d : Hosts G} {os : OnState G} {h h' : Party G}
    (hne : h' ≠ h) {p : Proc G} {q : SignerQ B W} (hpt : ProcTied pq K X s d os h' p q)
    (hhost : ∀ e ∈ p.runs, k.host e.2.party = h') (ro hedge : Bytes) (c : ℕ) :
    ProcTied pq K X (s.spawned h ro hedge c) (restartOf k d h) os h' p q :=
  { hpt with
    mem := { hpt.mem with committee := hpt.mem.committee }
    grants := let ⟨n, hn, hg⟩ := hpt.grants; ⟨n, hn, grantsAre_restart hne hg⟩
    joinRep := fun nm y e hl he g hg hgh hgj hgn hgy =>
      hpt.joinRep nm y e hl he g (by simp only [restartOf, List.mem_filter] at hg; exact hg.1) hgh hgj hgn hgy
    traced := fun e he hw =>
      let ⟨τ, hτ, u⟩ := hpt.traced e he hw
      ⟨τ, trace_restart hτ (by rw [u.2.1, hhost e he]; exact hne), u⟩
    keyed := by
      have he : ((d.grants.filter (·.host ≠ h)).filter fun g => g.host = h' ∧ g.r.name = []) =
          d.grants.filter fun g => g.host = h' ∧ g.r.name = [] := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro g _
        by_cases hg : g.host = h' <;> simp [hg, hne]
      refine ⟨?_, fun g hg hh hn => ?_⟩
      · show List.length ((d.grants.filter (·.host ≠ h)).filter _) = _
        rw [he]; exact hpt.keyed.1
      · simp only [restartOf, List.mem_filter] at hg
        exact hpt.keyed.2 g hg.1 hh hn }
end Refine.MoulinMajorityFull
