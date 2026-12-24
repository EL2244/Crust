import Moulin.Proof.Majority.Link.FirmScribeKept
import Moulin.Proof.Majority.Link.FirmSpec
import MoulinUnaided.Proof.Box.EndLeaves
open MoulinUnaided.Box
noncomputable section
namespace Moulin.Proof.Real.Firm.Scribe
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.FirmUp (Book Plea Entry taken)
open Moulin.Proof.Box (X)
open MoulinUnaided.Box.KeepWave (led_iff)
variable {G : Setup} {s : State G} {n : Notes G} {F : ℕ → Run G → Prop} {l : Book} {c : ℕ}

theorem yields_inRun {P : Option Msg × State G → Prop} {r f} (h0 : P (none, s))
    (h : ∀ u, s.runs[r]? = some u → Yields (fun o => ∀ z ∈ o, P (some z.1, z.2)) (f u)) : Yields P (s.inRun r f) := by
  refine .map ?_
  cases e : s.runs[r]? with
  | none => exact h0
  | some u => exact (h u e).mono fun o y => by cases o; exacts [h0, y _ rfl]
theorem yields_inWave {P : Option Msg × State G → Prop} {f} (h0 : P (none, s)) (h : ∀ u a, s.requests[c]? = some a →
    s.runs[a.run]? = some u → Yields (fun o => ∀ z ∈ o, P (some z.1, z.2)) (f u a)) : Yields P (s.inRequest c f) := by
  unfold State.inRequest
  cases e : s.requests[c]? with
  | none => exact h0
  | some a => exact yields_inRun h0 fun u hu => h u a e hu
theorem some_ite {α : Type} {P : α → Prop} {e : Prop} {_ : Decidable e} {v : α} (h : P v) :
    ∀ z ∈ (if e then some v else none), P z := by split_ifs; exacts [on_some h, nofun]
def Quiet : Call G → Prop
  | .keygen _ | .batch .. | .reshare .. | .turn _ (.two _) | .turn _ (.four _) => False
  | _ => True
theorem after_took (k : Then G) (yq) : poolAfter (k.took yq) = poolAfter k := by cases k <;> rfl
theorem no_pool {τ} {st : Stage G} (h : poolOf st = none) : Pooled τ st := fun p e => by rw [h] at e; cases e
variable (K : Kept s n F l)
include K
theorem Kept.step {r u} (hu : s.runs[r]? = some u) (j x) : Yields (fun o => ∀ z ∈ o, Kept z.2 n F l) (s.step r j u x) := by
  have hp := K.pools r j
  unfold State.step
  dsimp only
  split <;> try rw [‹(s.place r j).stage = _›] at hp
  · exact .pure (on_some (K.put (by exact no_pool rfl) rfl rfl rfl))
  · exact .pure (on_some (K.put hp rfl rfl rfl))
  · exact .pure (on_some (K.put (by exact no_pool rfl) rfl rfl rfl))
  · exact .pure (on_some (K.put (by exact fun p e => hp p ((after_took ..).symm.trans e)) rfl rfl rfl))
  · exact .pure (some_ite (K.put hp rfl rfl rfl))
  · next k _ =>
    split_ifs
    · cases k with
      | rho => exact fun _ _ => on_some (K.put (by exact no_pool rfl) rfl rfl rfl)
      | weights => exact fun _ => on_some (K.put (by exact no_pool rfl) rfl rfl rfl)
      | serve => exact on_some (K.put hp rfl rfl rfl)
      | tee => exact some_ite (K.put (by exact no_pool rfl) rfl rfl rfl)
      | tie => exact some_ite (K.put (by exact no_pool rfl) rfl rfl rfl)
    · exact .pure nofun
  · exact .pure (some_ite (K.put (by exact no_pool rfl) rfl rfl rfl))
  · next d dw pool _ _ _ =>
    have lt : r < s.runs.length := (List.getElem?_eq_some_iff.1 hu).1
    unfold State.begin
    dsimp only
    split_ifs <;> first | exact .pure nofun | skip
    all_goals
      rename_i ts _ _ h
      refine .any fun mu => .pure (on_some ((K.put (r := r) (j := j) (s' := s.put r j _) ?_ rfl rfl rfl).append rfl rfl rfl
        ⟨lt, rfl, trivial, fun i t e => ?_, fun i => ?_⟩))
      · intro p e; cases e; intro i t e
        dsimp only at e
        split_ifs at e
        exacts [(nomatch e), hp _ rfl i t e]
      · dsimp only at e
        split_ifs at e
        exacts [hp _ rfl i t e, nomatch e]
      · simp only [Request.took]
        split_ifs with hi
        exacts [iff_of_true (h.2.1 i hi) hi, iff_of_false nofun hi]
  · exact .pure (on_some (K.put (by exact fun p e => by cases e; exact fun i => hp _ rfl i) rfl rfl rfl))
  · exact .pure nofun
theorem Kept.follow (r j u L) : Yields (fun o => ∀ z ∈ o, Kept z.2 n F l) (s.follow r j u L) := by
  unfold State.follow
  split
  · split_ifs
    · exact .any fun _ => .pure (on_some (K.put (by exact no_pool rfl) rfl rfl rfl))
    · exact .pure nofun
  · exact .pure (some_ite (K.put (by exact no_pool rfl) rfl rfl rfl))
  · exact .pure nofun
theorem Kept.quiet {x : Call G} (hx : Quiet x) : Yields (fun r => Kept r.2 n F l) (MoulinUnaided.Box.answer x s) := by
  cases x with
  | keygen | batch | reshare => exact hx.elim
  | ora z => exact .map (.all fun _ => K)
  | look => exact K
  | toss ρ v => simp only [MoulinUnaided.Box.answer, State.toss]; split_ifs; exacts [.map (.all fun _ => K.same rfl rfl rfl), K]
  | net r j x => exact yields_inRun (P := fun r => Kept r.2 n F l) K fun u hu => K.step hu j x
  | relay r j L => exact yields_inRun (P := fun r => Kept r.2 n F l) K fun u _ => K.follow r j u L
  | unpad c =>
    refine yields_inWave (P := fun r => Kept r.2 n F l) K fun u a ha _ => .pure ?_
    have := (K.waves a (List.mem_of_getElem? ha)).2
    unfold State.unpad
    split <;> first | exact some_ite (K.set ha rfl rfl rfl ⟨rfl, rfl⟩ this fun h => ⟨h, fun _ => rfl⟩) | exact nofun
  | turn c y =>
    refine yields_inWave (P := fun r => Kept r.2 n F l) K fun u a ha _ => ?_
    have := (K.waves a (List.mem_of_getElem? ha)).2
    unfold State.turn
    dsimp only
    split
    · exact hx.elim
    · next y ts ht =>
      simp only [Shaped, ht] at this
      obtain ⟨⟨y', e⟩, h⟩ := this
      exact .pure (on_some (K.set ha rfl rfl rfl ⟨rfl, rfl⟩ ⟨⟨y', y, congrArg _ e⟩, fun i hi => by
        rw [Option.isSome_map]; exact h i hi⟩ fun _ => ⟨nofun, fun _ => rfl⟩))
    · exact hx.elim
    · exact .pure nofun
theorem Kept.atWave {a} (ha : s.requests[c]? = some a) : AtWave a.seen ↔ ∃ ts, a.attempts = .two ts := by
  have := (K.waves a (List.mem_of_getElem? ha)).2
  unfold Shaped at this
  split at this <;> rename_i e <;> rw [e]
  · exact iff_of_true this.2.1 ⟨_, rfl⟩
  · obtain ⟨⟨y, h⟩, -⟩ := this; rw [h]; exact iff_of_false id nofun
  · obtain ⟨⟨y, y', h⟩, -⟩ := this; rw [h]; exact iff_of_false id nofun
  · exact iff_of_false this.1 nofun
theorem Kept.atThree {a} (ha : s.requests[c]? = some a) : AtThree a.seen ↔ ∃ ts, a.attempts = .four ts := by
  have := (K.waves a (List.mem_of_getElem? ha)).2
  unfold Shaped at this
  split at this <;> rename_i e <;> rw [e]
  · refine iff_of_false (fun h => ?_) nofun
    have h' := this.2.1
    generalize a.seen = L at h h'
    rcases L with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> first | exact h | exact h'
  · obtain ⟨⟨y, h⟩, -⟩ := this; rw [h]; exact iff_of_false id nofun
  · obtain ⟨⟨y, y', h⟩, -⟩ := this; rw [h]; exact iff_of_true trivial ⟨_, rfl⟩
  · exact iff_of_false this.2 nofun
theorem Kept.two (y) : let l' := adds (.up ⟨.turn c (.two y), trivial⟩) s l
    Yields (fun r => Kept r.2 (if ∃ a ∈ s.requests[c]?, AtWave a.seen then { n with order := n.order ++ [c] } else n) F l' ∧
      (r.1 = none → l' = l)) (MoulinUnaided.Box.answer (.turn c (.two y)) s) := by
  intro l'
  by_cases h : ∃ a ∈ s.requests[c]?, ∃ ts, a.attempts = .two ts
  · obtain ⟨a, ha, ts, ht⟩ := h
    rw [if_pos ⟨a, ha, (K.atWave ha).2 ⟨ts, ht⟩⟩]
    obtain ⟨lt, sh⟩ := K.waves a (List.mem_of_getElem? ha)
    simp only [Shaped, ht] at sh
    have hu := List.getElem?_eq_getElem lt
    generalize s.runs[a.run] = u at hu
    have nF : ¬ F c u := fun f => by
      obtain ⟨a', ha', h⟩ := K.turned c (.inr ⟨u, f⟩)
      exact h ts (Option.some.inj (ha.symm.trans ha') ▸ ht)
    have fin {s' : State G} {b : Request G} (hr : s'.runs = s.runs) (hw : s'.requests = s.requests.set c b) (hm : s'.place = s.place)
        (e : b.party = a.party ∧ b.run = a.run) (hb : Shaped (n.ties a.run a.party) b) (ht' : ∀ ts, b.attempts ≠ .two ts)
        (e' : b.start = a.start ∧ b.A = a.A ∧ b.mu = a.mu ∧ b.m = a.m ∧ b.W = y) :
        Kept s' { n with order := n.order ++ [c] } F l' := by
      have new : s'.requests[c]? = some b := by rw [hw, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1]
      have := (K.set ha hr hw hm e hb fun h => (h ts ht).elim).ordered ⟨b, new, ht'⟩
      refine (?_ : _ = l') ▸ this
      have ha : s.requests[c]? = some a := ha
      simp only [l', adds, State.led, new, ha, hr, e.1, e.2, hu, Option.bind_some]
      split_ifs
      · simp only [ht, Option.elim, sheet, taken, Request.took, e.1, e.2, e', nF, false_and, decide_false]
        refine congrArg (l ++ List.filterMap · _) (funext fun i => ?_)
        cases hi : ts i with
        | none => exact if_neg fun z => by have := (sh.2.2.2 i).2 z; rw [hi] at this; cases this
        | some t => rw [← sh.2.2.1 i t hi]; exact if_pos ((sh.2.2.2 i).1 (by rw [hi]; rfl))
      · exact List.append_nil l
    have ha : s.requests[c]? = some a := ha
    simp only [MoulinUnaided.Box.answer, State.inRequest, ha, Option.elim, State.inRun, hu, State.turn, ht]
    refine .map (.any fun picks => .pure ?_)
    split_ifs
    · exact ⟨fin rfl rfl rfl ⟨rfl, rfl⟩ ⟨id, id⟩ nofun ⟨rfl, rfl, rfl, rfl, rfl⟩, nofun⟩
    · refine ⟨fin rfl rfl rfl ⟨rfl, rfl⟩ ⟨⟨y, congrArg _ sh.1⟩, fun i hi => ?_⟩ nofun ⟨rfl, rfl, rfl, rfl, rfl⟩, nofun⟩
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ((sh.2.2.2 i).2 hi)
      simp only [ht, Option.bind_some, Option.isSome_map]
  · have e : l' = l := by
      simp only [l', adds]
      split
      · next u a hl => split; exacts [(h ⟨a, (led_iff.1 hl).1, _, ‹_›⟩).elim, rfl]
      · rfl
    rw [if_neg fun ⟨a, ha, w⟩ => h ⟨a, ha, (K.atWave ha).1 w⟩, e]
    refine yields_inWave (P := fun r => Kept r.2 n F l ∧ (r.1 = none → l = l)) ⟨K, fun _ => rfl⟩ fun u a ha _ => ?_
    unfold State.turn
    dsimp only
    split <;> first | exact (h ⟨a, ha, _, ‹_›⟩).elim | contradiction | exact .pure nofun
theorem Kept.four (y) (B : Run G → Request G → Prop) {l'} (h1 : ∀ u a ts, s.led c = some (u, a) → a.attempts = .four ts →
      l' = if B u a then l.map fun e => if e.c = c ∧ (ts e.i).isSome then { e with counted := true } else e else l)
    (h2 : (∀ u a ts, s.led c = some (u, a) → a.attempts ≠ .four ts) → l' = l) :
    Yields (fun r => Kept r.2 n (fun k u => F k u ∨ k = c ∧ ∃ a ∈ s.requests[c]?, AtThree a.seen ∧ B u a) l' ∧
      (r.1 = none → l' = l)) (MoulinUnaided.Box.answer (.turn c (.four y)) s) := by
  by_cases h : ∃ a ∈ s.requests[c]?, ∃ ts, a.attempts = .four ts
  · obtain ⟨a, ha, ts, ht⟩ := h
    have ha : s.requests[c]? = some a := ha
    obtain ⟨lt, sh⟩ := K.waves a (List.mem_of_getElem? ha)
    simp only [Shaped, ht] at sh
    have hu := List.getElem?_eq_getElem lt
    generalize s.runs[a.run] = u at hu
    have K' := K.counted (c := c) ⟨a, ha, by rw [ht]; nofun⟩ (fun u => ∃ a ∈ s.requests[c]?, AtThree a.seen ∧ B u a)
      (fun e => (ts e.i).isSome) (l' := l') (fun u' a' hl => ?_) fun hl => h2 fun _ _ _ e => by rw [hl] at e; cases e
    · simp only [MoulinUnaided.Box.answer, State.inRequest, ha, Option.elim, State.inRun, hu, State.turn, ht]
      rw [← ha]
      exact ⟨K'.set ha rfl rfl rfl ⟨rfl, rfl⟩ ⟨id, id⟩ fun _ => ⟨nofun, fun _ => rfl⟩, nofun⟩
    · obtain rfl : a = a' := Option.some.inj (ha.symm.trans (led_iff.1 hl).1)
      refine ⟨fun e he => ?_, (h1 u' a ts hl ht).trans ?_⟩
      · obtain ⟨i, -, he⟩ := List.mem_filterMap.1 he
        split_ifs at he with hi
        cases he; exact sh.2 i hi
      · have : (∃ a ∈ s.requests[c]?, AtThree a.seen ∧ B u' a) ↔ B u' a := by
          simp only [ha, Option.mem_def, Option.some.injEq, exists_eq_left', (K.atThree ha).2 ⟨ts, ht⟩, true_and]
        simp only [this]
        congr; funext e; congr
  · have e := h2 fun u a ts hl ht => h ⟨a, (led_iff.1 hl).1, ts, ht⟩
    have f : (fun k u => F k u ∨ k = c ∧ ∃ a ∈ s.requests[c]?, AtThree a.seen ∧ B u a) = F := funext₂ fun k u =>
      propext (or_iff_left fun ⟨_, a, ha, w, _⟩ => h ⟨a, ha, (K.atThree ha).1 w⟩)
    rw [f, e]
    refine yields_inWave (P := fun r => Kept r.2 n F l ∧ (r.1 = none → l = l)) ⟨K, fun _ => rfl⟩ fun u a ha _ => ?_
    unfold State.turn
    dsimp only
    split <;> first | exact (h ⟨a, ha, _, ‹_›⟩).elim | contradiction | exact .pure nofun
end Moulin.Proof.Real.Firm.Scribe
