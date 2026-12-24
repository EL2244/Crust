import MoulinHelped.Adaptive.Proof.WrapBase
import MoulinHelped.Adaptive.Proof.WrapLazy
/-! # Moves that end waits, name streams or add a run keep the relation -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {w w' v v' : World G} {a a' b b₂ : PrepRun G} {c : ℕ} {slots : List ℕ} {h : Held G} {F₂ : Finset (Party G)}

section
variable {z z' : Stand G × τ} {m m' : Mind G} {y y' : World G × Held G × τ} {x : Act G} {ρ : x.Reply}
theorem flagged_pure (h1 : K.lazy g C x z = PMF.pure (ρ, z')) (hc : z'.1.w.committed = z.1.w.committed) :
    flagged (K.lazy g C) x (z, false) = PMF.pure (ρ, z', false) := by
  have : ¬ z.1.Spoils z'.1 := fun e => by have := e.1; rw [hc] at this; exact lt_irrefl _ this
  rw [flagged, h1, PMF.pure_map]
  simp [this]
/-- Both sides make one sure step and stay related. -/
theorem pair_good (S : Set K g C) (good : Good K C z m y) (h1 : K.lazy g C x z = PMF.pure (ρ, z')) (hc : z'.1.w.committed = z.1.w.committed)
    (h2 : lawWith (K.static g C) (play g C x m) y = PMF.pure (some (ρ, m'), y')) (h3 : z'.1.Sane → Good K C z' m' y') :
    Pair (Fits K C) (flagged (K.lazy g C) x (z, false)) (lawWith (K.static g C) (play g C x m) y) := by
  rw [flagged_pure h1 hc, h2]
  exact Pair.pure (.inr ⟨m', rfl, rfl, h3 (lazy_sane S.fit x good.sane.1 (ρ, z') (by rw [h1]; simp))⟩)
/-- The static adversary gives up, and the game with falls pays nothing. -/
theorem pair_dead (h1 : K.lazy g C x z = PMF.pure (ρ, z')) (hc : z'.1.w.committed = z.1.w.committed)
    (h2 : lawWith (K.static g C) (play g C x m) y = PMF.pure (none, y')) (h3 : ¬ z'.1.fallen ⊆ C ∨ ¬ CappedAt C z'.1) :
    Pair (Fits K C) (flagged (K.lazy g C) x (z, false)) (lawWith (K.static g C) (play g C x m) y) := by
  rw [flagged_pure h1 hc, h2]
  exact Pair.pure (.inl ⟨.inr h3, .inl rfl⟩)
end

/-- The run b₂ is b, but it may have stopped waiting. -/
def Faded (b b₂ : PrepRun G) : Prop := b₂ = { b with wait := b₂.wait } ∧ (b₂.wait = b.wait ∨ b₂.wait = none)
theorem Faded.refl (b : PrepRun G) : Faded b b := ⟨rfl, .inl rfl⟩
theorem Faded.party (e : Faded b b₂) : b₂.party = b.party := by rw [e.1]
theorem Faded.transcript (e : Faded b b₂) : b₂.transcript = b.transcript := by rw [e.1]
theorem Faded.own (e : Faded b b₂) : b₂.own = b.own := by rw [e.1]
theorem Faded.result (e : Faded b b₂) : b₂.result = b.result := by rw [e.1]
theorem Faded.waits (e : Faded b b₂) (h : b₂.wait.isSome) : b₂.wait = b.wait := e.2.elim id fun q => by simp [q] at h
theorem Faded.idle (e : Faded b b₂) (h : b.wait = none) : b₂.wait = none := e.2.elim (·.trans h) id
theorem Twin.fade (t : Twin b a') (e : Faded b b₂) : Twin b₂ a' := by
  refine ⟨by rw [e.1]; exact t.same, fun h => ?_, fun s k hs => t.stays s k ?_⟩
  · have := e.waits h
    rw [this] at h ⊢; exact t.waits h
  · simpa only [steps, e.party, e.transcript] using hs
theorem Early.fade (t : Early b a') (e : Faded b b₂) : Early b₂ a' :=
  ⟨by rw [e.party, e.transcript]; exact t.party, by rw [e.own]; exact t.named, fun h => by rw [e.own]; exact t.own (e.waits h ▸ h)⟩
/-- All runs fade, seen with the streams at C named. -/
structure Fades (C F F₂ : Finset (Party G)) (w v : World G) : Prop where
  same : v.tags = w.tags ∧ v.tables = w.tables ∧ v.committed = w.committed ∧ v.runs.length = w.runs.length
  runs : ∀ (c : ℕ) a b, w.runs[c]? = some a → v.runs[c]? = some b → Faded (w.freeze F C a) (v.freeze F₂ C b)
theorem Fades.back (e : Fades C F F₂ w v) (hc : v.runs[c]? = some b) : ∃ a, w.runs[c]? = some a ∧ Faded (w.freeze F C a) (v.freeze F₂ C b) :=
  have l := e.same.2.2.2 ▸ (List.getElem?_eq_some_iff.1 hc).1
  ⟨_, List.getElem?_eq_getElem l, e.runs c _ b (List.getElem?_eq_getElem l) hc⟩
theorem Fades.forth (e : Fades C F F₂ w v) (hc : w.runs[c]? = some a) : ∃ b, v.runs[c]? = some b ∧ Faded (w.freeze F C a) (v.freeze F₂ C b) :=
  have l := e.same.2.2.2.symm ▸ (List.getElem?_eq_some_iff.1 hc).1
  ⟨_, List.getElem?_eq_getElem l, e.runs c a _ hc (List.getElem?_eq_getElem l)⟩
theorem Fades.read (e : Fades C F F₂ w v) (I) : Read C v I ↔ Read C w I := by
  constructor
  · rintro ⟨b, hb, h1, h2⟩
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hb
    obtain ⟨a, ha, f⟩ := e.back hc
    exact ⟨a, List.mem_of_getElem? ha, (show b.party = a.party from f.party) ▸ h1, (show b.transcript = a.transcript from f.transcript) ▸ h2⟩
  · rintro ⟨a, ha, h1, h2⟩
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
    obtain ⟨b, hb, f⟩ := e.forth hc
    exact ⟨b, List.mem_of_getElem? hb, (show b.party = a.party from f.party).symm ▸ h1,
      (show b.transcript = a.transcript from f.transcript).symm ▸ h2⟩
theorem Near.fade (N : Near C F w w' slots) (e : Fades C F F₂ w v) : Near C F₂ v w' slots := by
  obtain ⟨e1, e2, e3, e4⟩ := e.same
  refine ⟨N.len.trans e4.symm, e1 ▸ N.tags, e3 ▸ N.committed, fun I hI => e2 ▸ N.read I ((e.read I).1 hI),
    fun I hI => N.unread I (mt (e.read I).2 hI), fun c b hb a' hc' => ?_⟩
  obtain ⟨a, ha, f⟩ := e.back hb
  have p : b.party = a.party := f.party
  rw [p]
  split_ifs with h1 h2
  exacts [N.dummy ha hc' h1, (N.early ha hc' h1 h2).fade f, (N.twin ha hc' h1 h2).fade f]
/-- The buffer stays, if runs keep their parties, transcripts and results, and the static runs behind its entries stay. -/
theorem Buffer.move (B : Buffer C w w' slots h) (hv : v.committed = w.committed)
    (forth : ∀ (c : ℕ) a, w.runs[c]? = some a → ∃ b, v.runs[c]? = some b ∧ b.party = a.party ∧ b.transcript = a.transcript ∧ b.result = a.result ∧
      (a.wait = none → b.wait = none))
    (hv' : v'.committed = w'.committed ∧ v'.tables = w'.tables) (stay : ∀ c ∈ slots, ∀ a', w'.runs[c]? = some a' → v'.runs[c]? = some a') :
    Buffer C v v' slots h := by
  refine ⟨B.len, fun i c hi => ?_, fun I hI => ?_⟩
  · obtain ⟨a, a', κ, I, s⟩ := B.slot i c hi
    obtain ⟨b, hb, p1, -, -, p4⟩ := forth c a s.run.1
    refine ⟨b, a', κ, I, ⟨hb, stay c (List.mem_of_getElem? hi) a' s.run.2.1, p1 ▸ s.run.2.2⟩, s.kept, ?_, fun u => p4 (s.used u), ?_⟩
    · rw [s.entry]; simp only [World.entryAt, World.own, hv'.1, hv'.2]
    · obtain ⟨d, hd, q⟩ := s.mate
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hd
      obtain ⟨d', hd', -, p2, p3, -⟩ := forth n d hn
      exact ⟨d', List.mem_of_getElem? hd', by rwa [p2, p3]⟩
  · obtain ⟨c, hc, q⟩ := B.cover I (hv ▸ hI)
    obtain ⟨a, ha, q⟩ := Option.bind_eq_some_iff.1 q
    obtain ⟨b, hb, -, p2, -⟩ := forth c a ha
    exact ⟨c, hc, by rw [hb, Option.bind_some, p2, q]⟩
theorem Buffer.fade (B : Buffer C w w' slots h) (e : Fades C F F₂ w v) : Buffer C v w' slots h :=
  B.move e.same.2.2.1 (fun _ _ ha => (e.forth ha).imp fun _ q => ⟨q.1, q.2.party, q.2.transcript, q.2.result, q.2.idle⟩) ⟨rfl, rfl⟩ fun _ _ _ q => q
/-- Run c stops waiting. -/
theorem fades_set (hc : w.runs[c]? = some a) : Fades C F F w { w with runs := w.runs.set c { a with wait := none } } := by
  refine ⟨⟨rfl, rfl, rfl, List.length_set⟩, fun n x y hx hy => ?_⟩
  by_cases e : c = n
  · subst e
    obtain rfl : x = a := Option.some.inj (hx.symm.trans hc)
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1] at hy
    obtain rfl := Option.some.inj hy
    exact ⟨rfl, .inr rfl⟩
  · rw [List.getElem?_set_ne e, hx] at hy
    obtain rfl := Option.some.inj hy
    exact Faded.refl _
theorem veilW_set : veilW C { w with runs := w.runs.set c a } = { veilW C w with runs := (veilW C w).runs.set c (veilP C a) } := by
  simp only [veilW, List.map_set]
theorem veilP_idle : veilP C { a with wait := none } = { veilP C a with wait := none } := by
  unfold veilP; split_ifs <;> rfl
/-- The relation after run c has stopped waiting, with no move in the static game. -/
theorem Good.stop {z : Stand G × τ} {m : Mind G} {y} (good : Good K C z m y) (hc : z.1.w.runs[c]? = some a)
    (sane : Stand.Sane { z.1 with w := { z.1.w with runs := z.1.w.runs.set c { a with wait := none } } }) :
    Good K C ({ z.1 with w := { z.1.w with runs := z.1.w.runs.set c { a with wait := none } } }, z.2)
      { m with z := { m.z with w := { m.z.w with runs := m.z.w.runs.set c { veilP C a with wait := none } } } } y :=
  ⟨by rw [good.mind]; simp only [veil, veilW_set, veilP_idle], good.same, ⟨sane, good.sane.2⟩, good.near.fade (fades_set hc),
    good.buffer.fade (fades_set (F := z.1.fallen) hc), good.far, good.homes, good.lost⟩
/-- A run behind an entry of the buffer has sent the echo on which parties commit. -/
theorem Good.locked (S : Set K g C) {z : Stand G × τ} {m : Mind G} {y} (good : Good K C z m y) (hc : z.1.w.runs[c]? = some a) (hs : c ∈ m.slots) :
    a.Locked := by
  let _ := Bad.of z.1.fallen
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hs
  obtain ⟨a₀, a', κ, I, s⟩ := good.buffer.slot i c hi
  obtain rfl : a₀ = a := Option.some.inj (s.run.1.symm.trans hc)
  obtain ⟨b, hb, kept, sid, -⟩ := s.mate
  have tidy := good.sane.1.tidy
  have f := tidy.runs c a₀ hc
  have e : a₀.transcript.sid = some I := (good.near.like hc s.run.2.1 s.run.2.2).2.2.1.symm.trans s.kept.2
  have task {d : Transcript G} (h : d.sid = some I) : d.task = I.1 := by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  have past : a₀.transcript.past ≠ [] := fun q => by simp [Transcript.sid, q] at e
  obtain ⟨d, mate⟩ := World.TidyF.locked (j := a₀.party) (good.sane.1.toTidy.ok S.fit) tidy hb kept (by
    rw [Task.honest, task sid, ← task e, corrupt_of]
    exact mem_sdiff.2 ⟨f.task.2, fun q => s.run.2.2 (good.sane.2 q)⟩)
  have : z.1.w.peerRun b.transcript a₀.party = some a₀ := by
    rw [← (f.mate past).1]; simp only [World.peerRun, sid, e]
  obtain rfl : d = a₀ := Option.some.inj (mate.mate.symm.trans this)
  exact mate.locked
end MoulinHelped.Adaptive.Wrap
