import Refine.MoulinMajorityFull.Proof.JoinFrameSpec
import Refine.MoulinMajorityFull.Proof.JoinLinkedSpec
import MoulinMajority.Model.Bytes.Names
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup}

abbrev NamesMatch (os : OnState G) : Prop := ByteMove.Matches os.1.1 (os.1.2.2.2.stored.map fun y => (y.1, y.2.1))
def ReportsNamed (k : Kit G) {P : Program G} {X : Tables} (os : OnState G) (d : Hosts G) (w : World P X) : Prop :=
  ∀ e ∈ w.log, ∀ rb rep, e.shown = .report rb → reportIn rb = some rep → ∃ j key keys, k.host j = e.host ∧
    (j, rep.name, key, keys) ∈ os.1.1.stored ∧ (j, key) ∈ os.1.2.2.2.reports ∧ (j, rep) ∈ d.disk ∧
    (rep.origin ≠ [] → ∃ y ∈ os.1.1.stored, y.2.1 = rep.origin ∧ y.2.2.1.keyNo = key.keyNo)
def AwaitsKey (s : OnState G) (c : ℕ) (key : KeyInfo) : Prop := ∃ l e a k', s.1.1.links[c]? = some l ∧ l.runBelow = .inr e ∧
  s.1.2.2.2.runs[e]? = some a ∧ a.wait = some k' ∧ Reports key k'
def RunNamed (os : OnState G) (d : Hosts G) (r : RunOf G) : Prop :=
  (r.kind = 1 → r.origin = []) ∧
  (r.kind = 4 → ∀ l, os.1.1.links[r.c]? = some l →
    ∃ S key ρ, l.task = .reshare S key ρ ∧ ∃ y ∈ os.1.1.stored, y.2.1 = r.origin ∧ y.2.2.1 = key) ∧
  (r.Reports → ∃ key keys, AwaitsKey os r.c key ∧ (r.party, r.named, key, keys) ∈ os.1.1.stored ∧ (r.party, r.report) ∈ d.disk ∧
    (r.origin ≠ [] → ∃ y ∈ os.1.1.stored, y.2.1 = r.origin ∧ y.2.2.1.keyNo = key.keyNo))

variable {k : Kit G} {P : Program G} {X : Tables} {os os' : OnState G} {d d' : Hosts G} {w w' : World P X}
theorem ReportsNamed.mono (h : ReportsNamed k os d w) (hw : ∀ y ∈ os.1.1.stored, y ∈ os'.1.1.stored)
    (hs : ∀ x ∈ os.1.2.2.2.reports, x ∈ os'.1.2.2.2.reports) (hd : ∀ y ∈ d.disk, y ∈ d'.disk)
    (hl : ∀ e ∈ w'.log, e ∈ w.log ∨ ∀ rb, e.shown ≠ .report rb) : ReportsNamed k os' d' w' := by
  intro e he rb rep h1 h2
  rcases hl e he with he | he
  · obtain ⟨j, key, keys, a, b, c, f, g⟩ := h e he rb rep h1 h2
    exact ⟨j, key, keys, a, hw _ b, hs _ c, hd _ f, fun u => let ⟨y, hy, v⟩ := g u; ⟨y, hw y hy, v⟩⟩
  · exact absurd h1 (he rb)
theorem ReportsNamed.cons (h : ReportsNamed k os d w) (e : Logged G) (hl : w'.log = e :: w.log)
    (he : ∀ rb, e.shown ≠ .report rb) (hd : d'.disk = d.disk := by rfl) : ReportsNamed k os d' w' :=
  h.mono (fun _ u => u) (fun _ u => u) (fun _ u => hd ▸ u) fun e' he' => by
    rw [hl] at he'
    rcases List.mem_cons.1 he' with rfl | u
    exacts [Or.inr he, Or.inl u]
theorem RunNamed.mono {r : RunOf G} (h : RunNamed os d r) (hl : os'.1.1.links[r.c]? = os.1.1.links[r.c]?)
    (ha : ∀ key, AwaitsKey os r.c key → AwaitsKey os' r.c key) (hw : ∀ y ∈ os.1.1.stored, y ∈ os'.1.1.stored)
    (hd : ∀ y ∈ d.disk, y ∈ d'.disk) : RunNamed os' d' r := by
  obtain ⟨h1, h4, hr⟩ := h
  refine ⟨h1, fun u l e => ?_, fun u => ?_⟩
  · obtain ⟨S, key, ρ, a, y, hy, b⟩ := h4 u l (hl ▸ e)
    exact ⟨S, key, ρ, a, y, hw y hy, b⟩
  · obtain ⟨key, keys, a, b, c, g⟩ := hr u
    exact ⟨key, keys, ha key a, hw _ b, hd _ c, fun v => let ⟨y, hy, x⟩ := g v; ⟨y, hw y hy, x⟩⟩
theorem RunNamed.framed {r : RunOf G} {o : Option ℕ} (h : RunNamed os d r) (hF : Framed o os os') (hc : o ≠ some r.c)
    (hlt : r.c < os.1.1.links.length) (hw : ∀ y ∈ os.1.1.stored, y ∈ os'.1.1.stored) (hd : ∀ y ∈ d.disk, y ∈ d'.disk) :
    RunNamed os' d' r :=
  h.mono (by rw [List.getElem?_eq_getElem hlt]; exact (hF.links r.c _ hc (List.getElem?_eq_getElem hlt)).1)
    (fun _ ⟨l, e, a, k', h1, h2, h3, h4⟩ => let u := hF.links r.c l hc h1; ⟨l, e, a, k', u.1, h2, (u.2.2 e h2).trans h3, h4⟩) hw hd
end Refine.MoulinMajorityFull
