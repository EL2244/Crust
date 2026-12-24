import Block.Active.Proof.Apart.Code
/-! # What the guard knows of the runs -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire.Apart
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function
variable {G : Setup} {Γ : Suite G}

abbrev Nonces (G : Setup) := ℕ → Option (Party G → ℕ ⊕ ℕ)
abbrev peers (a : Run G) : Finset (Party G) := (a.dg.1.old ∪ a.dg.1.new).erase a.party
structure RunOk (N : Nonces G) (T : Sides G) (moved : ℕ → Prop) (c : ℕ) (a : Run G) : Prop where
  waits : Waits a.dg.2.length a
  kept : a.dg.2 = [] → a.kept = none
  name : a.dg.2 ≠ [] → ∃ ns, N c = some ns ∧ nameOf a.dg = (a.dg.1, ns)
  moved : a.wait ≠ none → (moved c ↔ a.dg.2 ≠ [])
  clear : 2 ≤ a.dg.2.length → ∀ j ∈ peers a, j ∉ G.C → T.read a.party (keyFor (nameOf a.dg) a.party j) ∧ ¬ T.cut a.party (keyFor (nameOf a.dg) a.party j)
structure Knows (N : Nonces G) (l : List (Run G)) (T : Sides G) (U : Own Γ) (w : Guard G) : Prop where
  cut : w.cut = T.cut
  runs : w.runs = l.map fun a => (a.party, a.dg.1)
  nonces : w.nonces = N
  own : ∀ c ns, N c = some ns → ∃ a, l[c]? = some a ∧ ns a.party = .inl c
  lt : ∀ c, w.moved c → c < l.length
  run : ∀ c a, l[c]? = some a → RunOk N T w.moved c a
  fresh : ∀ i x, U (i, x) ≠ none → ∃ c, w.moved c ∧ (nameIn x).2 i = .inl c
variable {N : Nonces G} {l : List (Run G)} {T T' : Sides G} {U U' : Own Γ} {w : Guard G} {c : ℕ} {a b : Run G} (I : Knows N l T U w)
include I
theorem Knows.grow (q : Grow T T') : Knows N l T' U w :=
  ⟨I.cut.trans q.1.symm, I.runs, I.nonces, I.own, I.lt, fun c a e => let R := I.run c a e
    ⟨R.waits, R.kept, R.name, R.moved, fun n j m h => ⟨q.2.2 _ _ (R.clear n j m h).1, q.1 ▸ (R.clear n j m h).2⟩⟩, I.fresh⟩
theorem Knows.more (p : Cut G) (h : ¬ (T.more p).late) : Knows N l (T.more p) U { w with cut := w.cut ⊔ p } :=
  ⟨congrArg (· ⊔ p) I.cut, I.runs, I.nonces, I.own, I.lt, fun c a e => let R := I.run c a e
    ⟨R.waits, R.kept, R.name, R.moved, fun n j m q => ⟨(R.clear n j m q).1, fun o => o.elim (R.clear n j m q).2
      fun o => h (.inr ⟨_, _, o, (R.clear n j m q).1⟩)⟩⟩, I.fresh⟩
theorem Knows.alone (e : l[c]? = some a) {ns} (n : N c = some ns) {j} : w.alone c j ↔ j ∈ peers a ∧ Cuts T (a.dg.1, ns) a.party j := by
  simp only [Guard.alone, I.runs, I.nonces, I.cut, List.getElem?_map, e, n, Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left',
    mem_sdiff, Cuts, and_assoc]
theorem Knows.found {j} (h : w.alone c j) : ∃ a ns, l[c]? = some a ∧ N c = some ns := by
  obtain ⟨y, -, ns, n, -⟩ := h
  obtain ⟨a, e, -⟩ := I.own c ns (I.nonces ▸ n)
  exact ⟨a, ns, e, I.nonces ▸ n⟩
theorem Knows.start (d : a.dg.2 = []) (k : a.kept = none) (q : Waits 0 a) :
    Knows N (l ++ [a]) T U { w with runs := w.runs ++ [(a.party, a.dg.1)] } := by
  refine ⟨I.cut, by simp [I.runs], I.nonces, fun c ns n => (I.own c ns n).imp fun _ e =>
    ⟨(List.getElem?_append_left (List.getElem?_eq_some_iff.1 e.1).1).trans e.1, e.2⟩, fun c m => (I.lt c m).trans (by simp), fun c b e => ?_, I.fresh⟩
  rcases lt_or_ge c l.length with o | o
  · exact I.run c b ((List.getElem?_append_left o).symm.trans e)
  · rw [List.getElem?_append_right o, List.getElem?_singleton] at e
    split_ifs at e; cases e
    exact ⟨d ▸ q, fun _ => k, fun n => absurd d n, fun _ => ⟨fun m => absurd (I.lt c m) (by omega), fun n => absurd d n⟩, fun n => by simp [d] at n⟩
theorem Knows.begin (e : l[c]? = some a) (n : N c = none) {ns} (o : ns a.party = .inl c) :
    Knows (update N c (some ns)) l T U { w with nonces := update w.nonces c (some ns) } := by
  refine ⟨I.cut, I.runs, by rw [I.nonces], fun c' ns' q => ?_, I.lt, fun c' b q => ?_, I.fresh⟩
  · by_cases h : c' = c
    · subst h; rw [update_self] at q; cases q; exact ⟨a, e, o⟩
    · exact I.own c' ns' ((update_of_ne h ..).symm.trans q)
  · have R := I.run c' b q
    exact ⟨R.waits, R.kept, fun d => (R.name d).imp fun _ h => ⟨(update_of_ne (fun q => by cases (q ▸ h.1).symm.trans n) ..).trans h.1, h.2⟩, R.moved, R.clear⟩
/-- Run `c` took the reply `r`. -/
theorem Knows.step (e : l[c]? = some a) {ns r} (n : N c = some ns) (hr : a.dg.2 = [] → r.nonces = ns) (p : b.party = a.party)
    (d : b.dg = (a.dg.1, r :: a.dg.2)) (q : Waits (a.dg.2.length + 1) b) {m : Prop} (hm : ¬ m → b.wait = none)
    (one : a.dg.2.length = 1 → ∀ j ∈ peers a, j ∉ G.C → T.read a.party (keyFor (nameOf a.dg) a.party j) ∧ ¬ T.cut a.party (keyFor (nameOf a.dg) a.party j))
    (u : ∀ y, U' y ≠ none → U y ≠ none ∨ m ∧ y.1 = a.party ∧ nameIn y.2 = nameOf b.dg) {moved : ℕ → Prop} (mv : ∀ k, moved k ↔ w.moved k ∨ m ∧ k = c) :
    Knows N (l.set c b) T U' { w with moved := moved } := by
  have R := I.run c a e
  have lt := (List.getElem?_eq_some_iff.1 e).1
  have name : nameOf b.dg = (a.dg.1, ns) := by
    rw [d]
    rcases h : a.dg.2 with _ | ⟨x, y⟩
    · exact congrArg (a.dg.1, ·) (hr h)
    · obtain ⟨_, n', e'⟩ := R.name (by simp [h])
      cases n.symm.trans n'
      simpa only [nameOf, h, List.getLast?_cons_cons] using e'
  obtain ⟨_, e', o⟩ := I.own c ns n
  cases e.symm.trans e'
  refine ⟨I.cut, ?_, I.nonces, fun c' ns' h => ?_, fun k h => ?_, fun c' a' h => ?_, fun i x h => ?_⟩
  · rw [I.runs, List.map_set, p, d]
    refine List.ext_getElem? fun x => ?_
    by_cases h : c = x
    · subst h; rw [List.getElem?_set_self (by simpa using lt), List.getElem?_map, e]; rfl
    · exact (List.getElem?_set_ne h).symm
  · obtain ⟨a', h₁, h₂⟩ := I.own c' ns' h
    by_cases x : c = c'
    · subst x; cases e.symm.trans h₁; exact ⟨b, List.getElem?_set_self lt, p ▸ h₂⟩
    · exact ⟨a', (List.getElem?_set_ne x).trans h₁, h₂⟩
  · rw [List.length_set]; exact ((mv k).1 h).elim (I.lt k) fun h => h.2 ▸ lt
  · by_cases x : c = c'
    · subst x
      cases (List.getElem?_set_self lt).symm.trans h
      have ne : b.dg.2 ≠ [] := by rw [d]; exact List.cons_ne_nil _ _
      refine ⟨by rw [d]; exact q, fun h => absurd h ne, fun _ => ⟨ns, n, by rw [name, d]⟩,
        fun h => ⟨fun _ => ne, fun _ => (mv c).2 (.inr ⟨by_contra fun z => h (hm z), rfl⟩)⟩, fun h j hj hc => ?_⟩
      have len : 1 ≤ a.dg.2.length := by rw [d] at h; simpa using h
      obtain ⟨_, n', e'⟩ := R.name (List.ne_nil_of_length_pos len)
      cases n.symm.trans n'
      rw [name, ← e', p]
      have hj : j ∈ peers a := by simpa only [peers, d, p] using hj
      rcases len.eq_or_lt with z | z
      exacts [one z.symm j hj hc, R.clear z j hj hc]
    · have R' := I.run c' a' ((List.getElem?_set_ne x).symm.trans h)
      exact ⟨R'.waits, R'.kept, R'.name, fun z => ((mv c').trans (or_iff_left fun y => x y.2.symm)).trans (R'.moved z), R'.clear⟩
  · rcases u _ h with h | ⟨z, rfl, h⟩
    · exact (I.fresh i x h).imp fun k h => ⟨(mv k).2 (.inl h.1), h.2⟩
    · exact ⟨c, (mv c).2 (.inr ⟨z, rfl⟩), by rw [show nameIn x = _ from h, name]; exact o⟩
theorem Knows.unused (e : l[c]? = some a) {ns} (n : N c = some ns) (m : ¬ w.moved c) {x} (h : nameIn x = (a.dg.1, ns)) : U (a.party, x) = none := by
  obtain ⟨_, e', o⟩ := I.own c ns n
  cases e.symm.trans e'
  by_contra q
  obtain ⟨k, z, y⟩ := I.fresh _ _ q
  rw [h] at y
  cases o.symm.trans y
  exact m z
end MoulinBlock.EngineWire.Apart
