import MoulinHelped.Adaptive.Proof.WrapBase
import MoulinHelped.Adaptive.Proof.WrapForm
/-! # The relation after a change of one run -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {w w' w₂ w₂' : World G} {a a' a₂ a₂' : PrepRun G} {c : ℕ} {slots slots₂ : List ℕ} {h : Held G}

/-- Run c changes in both games, and the streams that have been read stay. -/
structure Reset (C : Finset (Party G)) (w w' w₂ w₂' : World G) (c : ℕ) (a a' a₂ a₂' : PrepRun G) : Prop where
  old : w.runs[c]? = some a ∧ w'.runs[c]? = some a'
  runs : w₂.runs = w.runs.set c a₂ ∧ w₂'.runs = w'.runs.set c a₂'
  party : a₂.party = a.party
  sid : a.transcript.past ≠ [] → a₂.transcript.sid = a.transcript.sid
  tables : ∀ I, Read C w I → w₂.tables.lookup I = w.tables.lookup I ∧ w₂'.tables.lookup I = w'.tables.lookup I

theorem past_of_sid {d : Transcript G} {I} (h : d.sid = some I) : d.past ≠ [] := by
  intro e; simp [Transcript.sid, e] at h
theorem own_tables (e : ∀ I ∈ a.transcript.sid, w₂.tables.lookup I = w.tables.lookup I) : ownAt F w₂ a = ownAt F w a := by
  simp only [World.own]
  rcases hI : a.transcript.sid with _ | I
  · rfl
  · simp only [Option.bind_some, e I hI]
theorem freeze_tables (e : ∀ I ∈ a.transcript.sid, w₂.tables.lookup I = w.tables.lookup I) : w₂.freeze F C a = w.freeze F C a := by
  have := own_tables (F := F) e
  simp only [World.freeze]
  rw [show @World.own (Bad.of F) G w₂ a = @World.own (Bad.of F) G w a from this]
theorem entry_tables {I κ} (e : ∀ I ∈ a.transcript.sid, w₂.tables.lookup I = w.tables.lookup I) (e' : w₂.committed = w.committed) :
    @World.entryAt (Bad.of F) G w₂ I a κ = @World.entryAt (Bad.of F) G w I a κ := by
  have := own_tables (F := F) e
  simp only [World.entryAt, e']
  rw [show @World.own (Bad.of F) G w₂ a = @World.own (Bad.of F) G w a from this]
theorem set_same {α : Type} {l : List α} {x : α} (h : l[c]? = some x) : l.set c x = l := by
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.set_getElem_self hc
theorem get_set {α : Type} {l : List α} {x y : α} (h : l[c]? = some x) : (l.set c y)[c]? = some y :=
  List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1
section
variable (R : Reset C w w' w₂ w₂' c a a' a₂ a₂')
include R
theorem Reset.new : w₂.runs[c]? = some a₂ ∧ w₂'.runs[c]? = some a₂' := ⟨R.runs.1 ▸ get_set R.old.1, R.runs.2 ▸ get_set R.old.2⟩
theorem Reset.other {d : ℕ} (hd : d ≠ c) : w₂.runs[d]? = w.runs[d]? ∧ w₂'.runs[d]? = w'.runs[d]? :=
  ⟨R.runs.1 ▸ List.getElem?_set_ne hd.symm, R.runs.2 ▸ List.getElem?_set_ne hd.symm⟩
theorem Reset.read {I} (h : Read C w I) : Read C w₂ I := by
  obtain ⟨x, hx, o, e⟩ := h
  obtain ⟨d, hd⟩ := List.mem_iff_getElem?.1 hx
  by_cases hc : d = c
  · subst hc
    obtain rfl : x = a := Option.some.inj (hd.symm.trans R.old.1)
    exact ⟨a₂, List.mem_of_getElem? R.new.1, R.party ▸ o, (R.sid (past_of_sid e)).trans e⟩
  · exact ⟨x, List.mem_of_getElem? ((R.other hc).1.trans hd), o, e⟩
/-- A session is read after the change if it was read before, or if the new run reads it. -/
theorem Reset.read_inv {I} (h : Read C w₂ I) : Read C w I ∨ a.party ∉ C ∧ a₂.transcript.sid = some I := by
  obtain ⟨x, hx, o, e⟩ := h
  obtain ⟨d, hd⟩ := List.mem_iff_getElem?.1 hx
  by_cases hc : d = c
  · subst hc
    obtain rfl : x = a₂ := Option.some.inj (hd.symm.trans R.new.1)
    exact .inr ⟨R.party ▸ o, e⟩
  · exact .inl ⟨x, List.mem_of_getElem? ((R.other hc).1.symm.trans hd), o, e⟩
theorem Reset.near (N : Near C F w w' slots) (tags : w₂'.tags = w₂.tags.filter (·.1 ∉ C)) (committed : w₂'.committed = w₂.committed)
    (read : ∀ I, ¬ Read C w I → Read C w₂ I → ∃ T ∈ w₂.tables.lookup I, ∃ T' ∈ w₂'.tables.lookup I, T = merge C T T')
    (unread : ∀ I, ¬ Read C w₂ I → w₂'.tables.lookup I = none) (hs : ∀ d ≠ c, d ∈ slots₂ ↔ d ∈ slots)
    (run : if a₂.party ∈ C then a₂'.transcript.past = [] ∧ ¬ leads C a₂'.transcript.task a₂'.party
      else if c ∈ slots₂ then Early (w₂.freeze F C a₂) a₂' else Twin (w₂.freeze F C a₂) a₂') : Near C F w₂ w₂' slots₂ where
  len := by rw [R.runs.1, R.runs.2, List.length_set, List.length_set, N.len]
  tags := tags
  committed := committed
  read I hI := by
    by_cases h : Read C w I
    · rw [(R.tables I h).1, (R.tables I h).2]; exact N.read I h
    · exact read I h hI
  unread := unread
  runs d x hx x' hx' := by
    by_cases hc : d = c
    · subst hc
      obtain rfl : x = a₂ := Option.some.inj (hx.symm.trans R.new.1)
      obtain rfl : x' = a₂' := Option.some.inj (hx'.symm.trans R.new.2)
      exact run
    · have e := (R.other hc).1.symm.trans hx
      have := N.runs d x e x' ((R.other hc).2.symm.trans hx')
      by_cases hC : x.party ∈ C
      · rwa [if_pos hC] at this ⊢
      · rw [if_neg hC] at this ⊢
        rw [freeze_tables (w := w) fun I hI => (R.tables I ⟨x, List.mem_of_getElem? e, hC, hI⟩).1]
        simpa only [hs d hc] using this
theorem Reset.mem {b : PrepRun G} (kept : a.result ≠ none → a₂.result = a.result ∧ a₂.transcript = a.transcript) (hb : b ∈ w.runs)
    (hr : b.result ≠ none) : ∃ b' ∈ w₂.runs, b'.result = b.result ∧ b'.transcript = b.transcript := by
  obtain ⟨d, hd⟩ := List.mem_iff_getElem?.1 hb
  by_cases hc : d = c
  · subst hc
    obtain rfl : b = a := Option.some.inj (hd.symm.trans R.old.1)
    exact ⟨a₂, List.mem_of_getElem? R.new.1, kept hr⟩
  · exact ⟨b, List.mem_of_getElem? ((R.other hc).1.trans hd), rfl, rfl⟩
theorem Reset.buffer (N : Near C F w w' slots) (B : Buffer C w w' slots h) (committed : w₂.committed = w.committed ∧ w₂'.committed = w'.committed)
    (early : c ∈ slots → a₂' = a' ∧ a₂.wait = none) (kept : a.result ≠ none → a₂.result = a.result ∧ a₂.transcript = a.transcript) :
    Buffer C w₂ w₂' slots h where
  len := B.len
  slot i d hd := by
    obtain ⟨x, x', κ, I, s⟩ := B.slot i d hd
    have rd : Read C w I := ⟨x, List.mem_of_getElem? s.run.1, s.run.2.2, (N.like s.run.1 s.run.2.1 s.run.2.2).2.2.1.symm.trans s.kept.2⟩
    have en : h.buf[i]? = some (@World.entryAt (Bad.of C) G w₂' I x' κ).trim := by
      rw [entry_tables (w := w') (fun J hJ => by obtain rfl : J = I := Option.some.inj (hJ.symm.trans s.kept.2); exact (R.tables J rd).2) committed.2]
      exact s.entry
    obtain ⟨b, hb, e1, e2, e3⟩ := s.mate
    obtain ⟨b', hb', u, v⟩ := R.mem kept hb (by simp [e1])
    have mt : ∃ b ∈ w₂.runs, b.result = some κ ∧ b.transcript.sid = some I ∧ b.transcript.past.tail = x'.transcript.past.tail :=
      ⟨b', hb', u.trans e1, v ▸ e2, v ▸ e3⟩
    by_cases hc : d = c
    · subst hc
      obtain rfl : x = a := Option.some.inj (s.run.1.symm.trans R.old.1)
      obtain rfl : x' = a' := Option.some.inj (s.run.2.1.symm.trans R.old.2)
      obtain ⟨e, e'⟩ := early (List.mem_of_getElem? hd)
      exact ⟨a₂, x', κ, I, ⟨R.new.1, e ▸ R.new.2, R.party ▸ s.run.2.2⟩, s.kept, en, fun _ => e', mt⟩
    · exact ⟨x, x', κ, I, ⟨(R.other hc).1.trans s.run.1, (R.other hc).2.trans s.run.2.1, s.run.2.2⟩, s.kept, en, s.used, mt⟩
  cover I hI := by
    obtain ⟨d, hd, e⟩ := B.cover I (committed.1 ▸ hI)
    refine ⟨d, hd, ?_⟩
    by_cases hc : d = c
    · subst hc
      rw [R.old.1, Option.bind_some] at e
      rw [R.new.1, Option.bind_some, R.sid (past_of_sid e), e]
    · rw [(R.other hc).1, e]
end
theorem not_spoils {z z' : Stand G} (e : z'.w.committed = z.w.committed) : ¬ z.Spoils z' := fun h => by
  have := h.1; rw [e] at this; exact lt_irrefl _ this
/-- Only the state before the commit point has changed. -/
theorem Good.world {z : Stand G × τ} {b b₂ : Mind G} {y : World G × Held G × τ} (good : Good K C z b y) (mind : b₂.z = { b.z with w := veilW C w₂ })
    (sane : Stand.Sane { z.1 with w := w₂ }) (near : Near C z.1.fallen w₂ w₂' b₂.slots) (buffer : Buffer C w₂ w₂' b₂.slots y.2.1)
    (e : w₂.committed = z.1.w.committed) : Good K C ({ z.1 with w := w₂ }, z.2) b₂ (w₂', y.2) where
  mind := by rw [mind, good.mind]; rfl
  same := good.same
  sane := ⟨sane, good.sane.2⟩
  near := near
  buffer := buffer
  far := good.far
  homes := by have := good.homes; rwa [tasks, ← e] at this
  lost := good.lost
theorem veilW_put (x : PrepRun G) : veilW C { w with runs := w.runs.set c x } = { veilW C w with runs := (veilW C w).runs.set c (veilP C x) } := by
  simp only [veilW, List.map_set]
end MoulinHelped.Adaptive.Wrap
