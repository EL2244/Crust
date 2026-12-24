import Refine.MoulinMajorityFull.Proof.ClaimTieReports
import Refine.MoulinMajorityFull.Proof.KeyShareBytes
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.Simulation.ShapeDigest
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {k : Kit G} {X : Tables}

theorem heard_report {rn : RunOf G} (h : rn.Reports) (cm pr : Bytes) : (rn.heard X cm pr).report = rn.report := by
  obtain ⟨h1, h2⟩ := h
  have h5 : rn.kind ≠ 5 := by omega
  have hf : rn.kind = 1 → rn.round = 28 := fun u => by rw [h2, storesAt, if_pos u]
  unfold RunOf.heard RunOf.keyed
  rw [if_neg h5]
  dsimp only
  rw [if_neg (fun u => by have := hf u.1; omega), if_neg (fun u => by have := hf u.1; omega)]
  rfl
theorem rec_report_reads {P : Program G} {w : World P X} {h a r} (hr : w.HoldsShare k h a r) : (r.report X).Reads := by
  obtain ⟨-, -, b, -, hs⟩ := hr
  obtain ⟨f, -⟩ := savedIn_eq_some.1 hs
  exact ⟨by simp [Saved.report, Tables.hashed], f.called, f.origin⟩
theorem reportsNamed_report {P : Program G} {w w' : World P X} {os os' : OnState G} {d d' : Hosts G} {rn : RunOf G}
    (hold : ReportsNamed k os d w) (hrn : RunNamed os d rn) (hR : rn.Reports) (hreads : rn.report.Reads) (e : Logged G)
    (hl : w'.log = e :: w.log) (he : e.shown = .report rn.report.write) (hh : k.host rn.party = e.host)
    (hrep : ∀ key, AwaitsKey os rn.c key → (rn.party, key) ∈ os'.1.2.2.2.reports) (hw : os'.1.1.stored = os.1.1.stored)
    (hs : ∀ x ∈ os.1.2.2.2.reports, x ∈ os'.1.2.2.2.reports) (hd : d'.disk = d.disk) : ReportsNamed k os' d' w' := by
  intro e' he' rb rep h1 h2
  rw [hl] at he'
  rcases List.mem_cons.1 he' with rfl | hm
  · rw [he] at h1
    obtain rfl : rn.report.write = rb := by injection h1
    rw [reportIn_eq_some.2 ⟨hreads, rfl⟩] at h2
    obtain rfl := Option.some_inj.1 h2
    obtain ⟨key, keys, a, b, c, g⟩ := hrn.2.2 hR
    exact ⟨rn.party, key, keys, hh, hw ▸ b, hrep key a, hd ▸ c, hw ▸ g⟩
  · exact hold.mono (w' := w) (fun _ u => hw ▸ u) hs (fun _ u => hd ▸ u) (fun _ u => Or.inl u) e' hm rb rep h1 h2
theorem named_kept_fields (rn : RunOf G) (cm pr m : Bytes) (t : MoulinMajority.Task G) :
    let r' := (rn.heard X cm pr).kept t m
    r'.kind = rn.kind ∧ r'.origin = rn.origin ∧ r'.c = rn.c ∧ r'.party = rn.party ∧
      (rn.kind = 1 ∨ rn.kind = 4 → r'.round = rn.round + 1) ∧ (rn.Stores → r'.named = (rn.heard X cm pr).transcript) := by
  intro r'
  have hh : (rn.heard X cm pr).kind = rn.kind ∧ (rn.heard X cm pr).round = rn.round ∧ (rn.heard X cm pr).origin = rn.origin ∧
      (rn.heard X cm pr).c = rn.c ∧ (rn.heard X cm pr).party = rn.party := by
    unfold RunOf.heard RunOf.keyed; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hh
  have hst : (rn.heard X cm pr).Stores ↔ rn.Stores := by unfold RunOf.Stores; rw [h1, h2]
  simp only [r']
  unfold RunOf.kept
  by_cases a : (rn.heard X cm pr).Stores
  · rw [if_pos a]; exact ⟨h1, h3, h4, h5, fun _ => by rw [h2], fun _ => rfl⟩
  · rw [if_neg a]
    split_ifs with b c
    · exact ⟨h1, h3, h4, h5, fun u => by rw [h1] at b; omega, fun u => absurd (hst.2 u) a⟩
    · exact ⟨by rw [h1], by rw [h3], by rw [h4], by rw [h5], fun _ => by rw [h2], fun u => absurd (hst.2 u) a⟩
    · exact ⟨h1, h3, h4, h5, fun _ => by rw [h2], fun u => absurd (hst.2 u) a⟩

theorem runNamed_kept {os os' : OnState G} {d d' : Hosts G} {rn : RunOf G} (h : RunNamed os d rn) (cm pr m : Bytes)
    (t : MoulinMajority.Task G) {l : Link G} (hl : os.1.1.links[rn.c]? = some l) (hl' : ∀ l', os'.1.1.links[rn.c]? = some l' → l'.task = l.task)
    (hw : ∀ y ∈ os.1.1.stored, y ∈ os'.1.1.stored)
    (hst : rn.Stores → ∃ key keys, AwaitsKey os' rn.c key ∧ KeepsOf l.task key ∧
      (rn.party, (rn.heard X cm pr).transcript, key, keys) ∈ os'.1.1.stored ∧ (rn.party, ((rn.heard X cm pr).kept t m).report) ∈ d'.disk) :
    RunNamed os' d' ((rn.heard X cm pr).kept t m) := by
  obtain ⟨a, b, c, e, f, g⟩ := named_kept_fields (X := X) rn cm pr m t
  obtain ⟨h1, h4, -⟩ := h
  refine ⟨fun u => by rw [b]; exact h1 (a ▸ u), fun u l' v => ?_, fun u => ?_⟩
  · obtain ⟨S, key, ρ, x, y, hy, z⟩ := h4 (a ▸ u) l hl
    exact ⟨S, key, ρ, (hl' l' (c ▸ v)).trans x, y, hw y hy, by rw [b]; exact z⟩
  · have hs : rn.Stores := by
      obtain ⟨u1, u2⟩ := u
      rw [a] at u1; rw [a, f u1] at u2
      exact ⟨u1, by omega⟩
    obtain ⟨key, keys, x1, x2, x3, x4⟩ := hst hs
    refine ⟨key, keys, by rw [c]; exact x1, by rw [e, g hs]; exact x3, by rw [e]; exact x4, fun v => ?_⟩
    rw [b] at v ⊢
    obtain ⟨S, key0, ρ, x, y, hy, z1, z2⟩ := h4 (hs.1.resolve_left fun u1 => v (h1 u1)) l hl
    exact ⟨y, hw y hy, z1, by rw [z2]; exact (x2 S key0 ρ x).symm⟩
end Refine.MoulinMajorityFull
