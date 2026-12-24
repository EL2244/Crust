import Graupel.Keygen.Links.Proof.Own.Plan
import Graupel.Keygen.Links.Proof.Own.Pass
import Graupel.Keygen.Links.Proof.Tracks
/-! # The tags that the reduction records are those that the parties test, and the rows handed over are their own -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Probed
open Common Moulin.Engine Classical Finset Function
variable {G : Setup} {J : Joint G} {ρ : Rules G} {S : Run G → Prop} {N : ℕ → Option (Party G → ℕ ⊕ ℕ)} {l : List (Run G)} {v : Store J}
  {last : ℕ → Option (List Key)} {c : ℕ} {a : Run G} (I : Known S N l v last)
theorem between_fst (i j : Party G) (d : Digest G) : (between i j d).1 = d.1 := by
  unfold between Digest.near; split_ifs; rfl; split <;> rfl
theorem between_bare {d : Digest G} (h : Bare d.1) (e : d.2.map bare = d.2) (i j) : between i j d = d := by
  rw [between, if_pos (by simp [h.2]), e]
include I
theorem Known.place (e : a ∈ l[c]?) (d : a.dg.2 ≠ []) : (nameOf a.dg).1 = a.dg.1 ∧ (nameOf a.dg).2 ∈ N c ∧ (nameOf a.dg).2 a.party = .inl c := by
  obtain ⟨ns, n, x⟩ := I.name c a e d
  obtain ⟨_, e', o⟩ := I.own c ns n
  cases Option.mem_unique e e'
  rw [x]; exact ⟨rfl, n, o⟩
/-- A last tag on a digest comes from a run that passed its check on this digest. -/
theorem Known.maker (hS : Sounds ρ S) {i j} {d : Digest G} (h : Bare d.1) (e : d.2.map bare = d.2) (t : tagAt v i (lastIn j i d) ≠ none) :
    ∃ c : ℕ, ∃ b ∈ l[c]?, b.party = j ∧ b.dg = d ∧ b.kept.isSome := by
  rw [tagAt, cell_eq] at t
  obtain ⟨c, b, m, k, z⟩ := (I.source _ _ (mt (fun q => by rw [q]; rfl) t)).2.2.2 rfl
  simp only [lastIn, Prod.mk.injEq, true_and, and_true] at z
  obtain ⟨rfl, z⟩ := z
  have h' : Bare b.dg.1 := by rw [← between_fst b.party i b.dg, ← z, between_fst]; exact h
  rw [between_bare h e, between_bare h' (hS.bare (I.sound c b m) h')] at z
  exact ⟨c, b, m, rfl, z.symm, k⟩
theorem Known.pair (hS : Sounds ρ S) (e : a ∈ l[c]?) (h : Bare a.dg.1) (k : a.kept.isSome) {j} (n : j ≠ a.party) (o : j ∉ G.C) :
    tagAt v a.party (lastIn j a.party a.dg) = plainAt v (lastIn j a.party a.dg) := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 k
  exact (I.clear c a e (hS.kept (I.sound c a e) h k hk).1 j (by simp [h.2, n]) o).symm.at ..
theorem Known.long (hS : Sounds ρ S) (e : a ∈ l[c]?) (h : Bare a.dg.1) (k : a.kept.isSome) : a.dg.2 ≠ [] := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 k
  exact List.ne_nil_of_length_pos (by have := (hS.kept (I.sound c a e) h k hk).1; omega)
theorem Known.find (e : a ∈ l[c]?) (d : a.dg.2 ≠ []) : World.run ⟨l, [], [], []⟩ a.dg a.party = some a := by
  rcases h : World.run ⟨l, [], [], []⟩ a.dg a.party with _ | b
  · simpa using List.find?_eq_none.1 h a (List.mem_of_getElem? e)
  obtain ⟨k, m⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some h)
  have p : b.party = a.party ∧ b.dg = a.dg := by simpa using List.find?_some h
  have := (I.place m (p.2 ▸ d)).2.2
  rw [p.1, p.2, (I.place e d).2.2] at this
  cases this; exact m.symm.trans e
end MoulinUnaided.EngineWire.Probed

namespace Graupel.Keygen.Links.Own
open Classical Finset Function Common Common.Threshold Whole
open Moulin.Engine (Crs scene)
open MoulinUnaided MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Probed
open Program (rest rules Sized)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {n : ℕ} {S : Moulin.Engine.Run (Program.setup T N C R) → Prop}
  {w : EngineWire.Whole J.engine} {v : Store J} {ν : Notes J} {c : ℕ} {a : Moulin.Engine.Run (Program.setup T N C R)}
/-- Each honest party has passed its check on the replies l of the session s. -/
def Full (runs : List (Moulin.Engine.Run (Program.setup T N C R))) (s : Name (Program.setup T N C R))
    (l : List (Moulin.Engine.Common (Program.setup T N C R))) : Prop :=
  ∀ j ∉ (Program.setup T N C R).C, ∃ c, s.2 j = .inl c ∧ ∃ a ∈ runs[c]?, a.party = j ∧ a.dg = (s.1, l) ∧ a.kept.isSome
variable (hS : Sounds (rules T N C R n) S) (I : Known S w.2.1.nonces w.2.2.1.runs v ν.final) (A : ν.b.Agrees w)
include hS I A
theorem tag_of_run (e : a ∈ w.2.2.1.runs[c]?) (h : Bare a.dg.1) (k : a.kept.isSome) {i} (o : i ≠ a.party) (hi : i ∉ (Program.setup T N C R).C) :
    ∃ t, ν.tag (nameOf a.dg) a.dg.2 i a.party = some t ∧ plainAt v (lastIn a.party i a.dg) = some t := by
  obtain ⟨p₁, p₂, p₃⟩ := I.place e (I.long hS e h k)
  obtain ⟨ts, m⟩ := Option.isSome_iff_exists.1 ((I.final c a e h).1.2 k)
  obtain ⟨t, x, y⟩ := (I.final c a e h).2 ts m i o hi
  refine ⟨t, ?_, x⟩
  simp only [Notes.tag, if_neg (hS.honest (I.sound c a e)), p₃, Sum.getLeft?_inl, m, Option.bind_eq_bind, Option.bind_some]
  rw [if_pos ⟨by rw [p₁]; exact A.found e, A.2.1 ▸ p₂, ((A.2.2.2.2 c a e).2 (.inr k)).1.symm⟩, y]
omit hS in
theorem run_of_tag {s : J.late.Name} {l i j t} (h : Bare s.1) (o : j ∉ (Program.setup T N C R).C) (e : ν.tag s l i j = some t) :
    ∃ c, s.2 j = .inl c ∧ ∃ b ∈ w.2.2.1.runs[c]?, b.party = j ∧ b.dg = (s.1, l) ∧ b.kept.isSome := by
  simp only [Notes.tag, if_neg o, Option.bind_eq_bind, Option.bind_eq_some_iff, Sum.getLeft?_eq_some_iff] at e
  obtain ⟨c, x, ts, m, e⟩ := e
  split_ifs at e with q
  obtain ⟨q₁, -, q₃⟩ := q
  rw [A.2.2.1, List.getElem?_map, Option.map_eq_some_iff] at q₁
  obtain ⟨b, r, p⟩ := q₁
  obtain ⟨p', p⟩ := Prod.mk.inj p
  have k := (I.final c b r (p ▸ h)).1.1 (by simp [m])
  exact ⟨c, x, b, r, p', Prod.ext p (((A.2.2.2.2 c b r).2 (.inr k)).1.trans q₃), k⟩
/-- The reduction's test of a tag is that of the party. -/
theorem tag_iff (e : a ∈ w.2.2.1.runs[c]?) (h : Bare a.dg.1) (k : a.kept.isSome) (tags) {j} (o : j ≠ a.party) :
    ν.tag (nameOf a.dg) a.dg.2 a.party j = some (tags j) ↔ Finds w.2.2.2.1.1 v a.party a.dg tags j := by
  have p := (I.place e (I.long hS e h k)).1
  have hi := hS.honest (I.sound c a e)
  unfold Finds
  split_ifs with q
  · rw [Notes.tag, if_pos q, A.1, p, Option.some.injEq]
  rw [I.pair hS e h k o q]
  have key {c : ℕ} {b} (m : b ∈ w.2.2.1.runs[c]?) (x : b.party = j) (y : b.dg = a.dg) (z : b.kept.isSome) :
      ν.tag (nameOf a.dg) a.dg.2 a.party j = plainAt v (lastIn j a.party a.dg) := by
    obtain ⟨t, u, u'⟩ := tag_of_run hS I A m (y ▸ h) z (x ▸ o.symm) hi
    rw [x, y] at u u'; rw [u, u']
  refine ⟨fun u => ?_, fun u => ?_⟩
  · obtain ⟨_, -, b, m, x, y, z⟩ := run_of_tag I A (p ▸ h) q u
    rw [← key m x (by rw [y, p]) z, u]
  · obtain ⟨_, b, m, x, y, z⟩ := I.maker hS h (hS.bare (I.sound c a e) h) (i := a.party) (j := j) (by rw [I.pair hS e h k o q, u]; nofun)
    rw [key m x y z, u]
theorem full_of_tags (e : a ∈ w.2.2.1.runs[c]?) (h : Bare a.dg.1) (k : a.kept.isSome) {tags : Fin N → Key}
    (t : ∀ j ∈ univ.erase a.party, ν.tag (nameOf a.dg) a.dg.2 a.party j = some (tags j)) : Full w.2.2.1.runs (nameOf a.dg) a.dg.2 := fun j o => by
  obtain ⟨p₁, -, p₃⟩ := I.place e (I.long hS e h k)
  by_cases q : j = a.party
  · exact ⟨c, q ▸ p₃, a, e, q.symm, by rw [p₁], k⟩
  · exact run_of_tag I A (p₁ ▸ h) o (t j (by simp [q]))
/-- In a full session each party finds the recorded tags. -/
theorem fits_of_full (e : a ∈ w.2.2.1.runs[c]?) (h : Bare a.dg.1) (k : a.kept.isSome) (f : Full w.2.2.1.runs (nameOf a.dg) a.dg.2) {j}
    (o : j ≠ a.party) : Finds w.2.2.2.1.1 v a.party a.dg (fun j => (ν.tag (nameOf a.dg) a.dg.2 a.party j).getD 0) j := by
  rw [← tag_iff hS I A e h k _ o]
  by_cases q : j ∈ (Program.setup T N C R).C
  · rw [Notes.tag, if_pos q]; rfl
  obtain ⟨_, -, b, m, rfl, y, z⟩ := f j q
  rw [(I.place e (I.long hS e h k)).1] at y
  obtain ⟨t, u, -⟩ := tag_of_run hS I A m (y ▸ h) z o.symm (hS.honest (I.sound c a e))
  rw [show b.dg = a.dg from y] at u
  rw [u]; rfl
omit A in
theorem entry_rows (s) (e : a ∈ w.2.2.1.runs[c]?) (h : Bare a.dg.1) (k : a.kept.isSome) :
    ∃ o, Moulin.Engine.World.entry (rules T N C R n) s ⟨w.2.2.1.runs, [], [], []⟩ a = some o ∧ o.t = a.dg.1 ∧ ∀ c' : ℕ, ∀ b ∈ w.2.2.1.runs[c']?,
      b.dg = a.dg → b.kept.isSome → Program.held (Program.unlisted ((Engine.honestPart o).shares b.party)) = rows n s b := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 k
  obtain ⟨-, y, z⟩ := hS.kept (I.sound c a e) h k hk
  obtain ⟨out, y⟩ := Option.isSome_iff_exists.1 y
  refine ⟨_, by simp only [Moulin.Engine.World.entry, hk, y, Option.bind_eq_bind, Option.bind_some]; rfl, rfl, fun c' b m d q => ?_⟩
  have := I.find m (I.long hS m (d ▸ h) q)
  obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 q
  rw [d] at this
  simp only [Engine.honestPart, rows, this, hk', (z b (I.sound c' b m) d k' hk').trans y, d, Option.bind_some, Option.map_some, Option.elim_some]
  rw [if_pos (by simpa [h.2] using hS.honest (I.sound c' b m))]
end Graupel.Keygen.Links.Own
