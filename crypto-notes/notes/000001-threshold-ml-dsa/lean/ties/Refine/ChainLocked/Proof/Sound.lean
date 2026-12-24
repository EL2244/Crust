import Refine.ChainLocked.Proof.Sound.Gather
/-! # All that the node forms or knows passes rule 4 -/
noncomputable section
namespace Refine.ChainLocked
open Common Rust Spec Classical
open _root_.Consensus (Suite Proposal Digest quorum)
open Refine.Chain (Listed SignedBy encodeList)
open Refine.Freshet Refine.Freshet.Spec Refine.Freshet.Progress Refine.Maps
variable [Lock] {S : Suite} {O : Oracles} {C : Scope} {enc : Proposal → Bytes} {p : Proposal}

variable (S O C enc p) in
def WorkOk (w : Work) : Prop := GatherOk S O C enc p w.g ∧ EnvOk S O C enc w.env
variable (S O C enc) in
def StateOk (x : State) : Prop := ∀ y ∈ x.gathers, ∀ g ∈ y.2, ∃ p, GatherOk S O C enc p g

theorem chosen_at {g : Gather} {who : List ℕ} {i : ℕ} {σ : Bytes} (h : (g.chosen who)[i]? = some (some σ)) :
    i + 1 ∈ who ∧ g.signed[i]? = some (some σ) := by
  simp only [Gather.chosen, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, e⟩ := h
  simp only [Function.comp, Nat.zero_add] at e
  split_ifs at e with m
  exact ⟨m, e ▸ ha⟩

theorem WorkOk.salted (hC : Scope.Ok C) {w : Work} (h : WorkOk S O C enc p w) (view : ℕ) (order : List ℕ) :
    WorkOk S O C enc p (w.salted S O C view order).2 ∧ (w.salted S O C view order).2.g.kind = w.g.kind ∧
      ∀ c ∈ (w.salted S O C view order).1, Passes S O C p false c := by
  obtain ⟨hg, he⟩ := h
  have r := hg.rows
  have kept : RowsOk S O C w.g.message (w.g.rows.open O C.s order).2 w.g.signed := by
    obtain ⟨e1, e2, e3⟩ := open_keeps (O := O) (s := C.s) w.g.rows.tally order
    exact ⟨r.tab, e1.trans r.lock, e2.trans r.dig, open_settled r.settled order, e3 ▸ r.ballots, r.len, r.long,
      fun i b hb => r.signed i b (by rwa [Tally.ballot, ← e3])⟩
  unfold Work.salted
  generalize e : w.g.rows.open O C.s order = y at kept
  obtain ⟨_ | ⟨head, who⟩, rows⟩ := y
  · exact ⟨⟨⟨hg.message, kept, hg.kind⟩, he⟩, rfl, by simp⟩
  obtain ⟨eh, c, read, named⟩ := open_reads (r.tab ▸ hC.2.2.1) r.lock (r.tab ▸ r.dig) r.settled e
  have signs : ∀ i ∈ who, ∃ σ, w.g.signed[i - 1]? = some (some σ) ∧ SignedBy S C.K C.d (c.body O i) (i - 1) σ := fun i hi => by
    obtain ⟨one, b, hb, eb⟩ := named i hi
    obtain ⟨σ, a, s⟩ := r.signed (i - 1) b (by rwa [Nat.sub_add_cancel one])
    exact ⟨σ, a, by rw [eb, r.tab]; exact s⟩
  have fixed : Gather.fixed S O C { w.g with rows } head who = some c.accept := by
    rw [Gather.fixed, toOption_eq.2 read, Option.filter_some, if_pos, Option.map_some]
    refine decide_eq_true fun i hi => ?_
    obtain ⟨σ, a, s⟩ := signs i (List.mem_of_mem_take hi)
    exact ⟨σ, by rw [List.getElem!_eq_getElem?_getD, a]; rfl, s⟩
  dsimp only
  rw [fixed]
  cases q : quorumList (Gather.chosen { w.g with rows } who) with
  | none => exact ⟨⟨⟨hg.message, kept, hg.kind⟩, he⟩, rfl, by simp⟩
  | some l =>
    have len : (Gather.chosen { w.g with rows } who).length = C.s.n := by simp [Gather.chosen, r.len]
    obtain ⟨d, listed, at'⟩ := quorumList_listed (by rw [len]; exact hC.1.2.trans (by norm_num)) (fun σ hσ => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hσ
      exact r.long σ (List.mem_of_getElem? (chosen_at hi).2)) q
    have opened : C.opened S O w.g.message l (head.drop 64) = some (head, c.accept) := by
      rw [r.tab] at eh
      refine opened_iff.2 ⟨c, eh ▸ read, ⟨d, by rw [len] at listed; exact listed, fun x hx => ?_⟩, by rw [← eh]⟩
      obtain ⟨m, a⟩ := chosen_at (at' x hx)
      obtain ⟨σ, b, s⟩ := signs _ m
      rw [Nat.add_sub_cancel] at b s
      obtain rfl : σ = x.2 := by have := b.symm.trans a; simpa using this
      exact s
    refine ⟨⟨⟨hg.message, kept, hg.kind⟩, he.open view (k := ⟨_, _, _⟩) opened⟩, rfl, fun x hx => ?_⟩
    cases hx
    exact ⟨rfl, by rw [← hg.message, opened]; rfl⟩

theorem WorkOk.signed (hO : Refine.Nilas.IsReal O.toRange.toOracles) (hC : Scope.Ok C) {w : Work} (h : WorkOk S O C enc p w)
    (view : ℕ) (order : List ℕ) : WorkOk S O C enc p (w.signed O C view order).2 ∧
      (w.signed O C view order).2.g.kind = w.g.kind ∧ ∀ c ∈ (w.signed O C view order).1, Passes S O C p true c := by
  obtain ⟨hg, he⟩ := h
  unfold Work.signed
  split
  · rename_i T head o hT ho
    obtain ⟨l, hl⟩ := he.openedOn ho
    obtain ⟨-, m, salt⟩ := opened_parts hl
    obtain ⟨ok, -, tab, terms⟩ := hC.2.2.2 T hT
    have := verifies' O w.g.shares T o C.coins order
    generalize w.g.shares.assemble O T o C.coins order = y at this
    obtain ⟨_ | ⟨fin, missed⟩, shares⟩ := y
    · exact ⟨⟨⟨hg.message, hg.rows, hg.kind⟩, he⟩, rfl, by simp⟩
    refine ⟨⟨⟨hg.message, hg.rows, hg.kind⟩, he⟩, rfl, fun x hx => ?_⟩
    cases hx
    have := this fin missed hO ok salt rfl
    rw [tab, terms] at this
    exact ⟨rfl, by rw [← hg.message, ← show o.message = _ from m]; exact this⟩
  · exact ⟨⟨hg, he⟩, rfl, by simp⟩

theorem WorkOk.close {k : Bool} (r : Option Cert × Work) (key : WorkOk S O C enc p r.2 ∧ ∀ c ∈ r.1, Passes S O C p k c) :
    let unseen := r.1.map fun c => (if k then 2 else 0) :: (enc p ++ c.bytes)
    WorkOk S O C enc p ⟨r.2.g.set k { r.2.g.kind k with done := r.1, unseen }, r.2.strikes,
      { r.2.env with out := r.2.env.out ++ unseen.toList }⟩ := by
  have told : ∀ m ∈ r.1.map fun c => (if k then 2 else 0) :: (enc p ++ c.bytes), Told S O C enc m := fun m hm => by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hm
    exact ⟨p, k, c, rfl, key.2 c hc⟩
  refine ⟨key.1.1.set ⟨(key.1.1.kind k).plain, key.2, told⟩, key.1.2.fault, fun m hm => ?_, key.1.2.notes⟩
  exact (List.mem_append.1 hm).elim (key.1.2.out m) fun a => told m (Option.mem_toList.1 a)
theorem WorkOk.make (hO : Refine.Nilas.IsReal O.toRange.toOracles) (hC : Scope.Ok C) {w : Work} (h : WorkOk S O C enc p w)
    (view : ℕ) (order : List ℕ) (k : Bool) : WorkOk S O C enc p (w.make S O C view order (enc p) k) := by
  unfold Work.make
  split
  · exact h
  refine WorkOk.close _ ?_
  split
  · rename_i l q
    have v := (h.1.kind k).plain
    obtain ⟨d, listed, at'⟩ := quorumList_listed (by rw [v.1]; exact hC.1.2.trans (by norm_num)) (fun σ hσ => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hσ
      exact (v.2 i σ hi).1) q
    refine ⟨h, fun c hc => ?_⟩
    cases hc
    exact ⟨d, by rw [hC.2.1, ← v.1]; exact listed, fun x hx => (v.2 _ _ (at' x hx)).2⟩
  · cases k
    · exact ⟨(h.salted hC view order).1, (h.salted hC view order).2.2⟩
    · exact ⟨(h.signed hO hC view order).1, (h.signed hO hC view order).2.2⟩

variable {x : State} {e : Env} {view : ℕ}
theorem StateOk.held (h : StateOk S O C enc x) : ∀ g ∈ x.held view, ∃ p, GatherOk S O C enc p g := fun g hg => by
  unfold State.held at hg
  cases f : look x.gathers view with
  | none => simp [f] at hg
  | some l => exact h _ (mem_of_look (k := view) f) g (by simpa [f] using hg)
theorem StateOk.find (h : StateOk S O C enc x) {g} (hg : x.find view (message C.d p) = some g) : GatherOk S O C enc p g := by
  obtain ⟨r, hr⟩ := h.held g (List.mem_of_find?_eq_some hg)
  have : g.message = message C.d p := by simpa using List.find?_some hg
  exact message_inj (hr.message.symm.trans this) ▸ hr
theorem StateOk.put (h : StateOk S O C enc x) {l : List (ℕ × List Gather)} (hl : l ⊆ x.gathers) {m : List Gather} {s}
    (hm : ∀ g ∈ m, ∃ p, GatherOk S O C enc p g) : StateOk S O C enc ⟨Maps.put l view m, s⟩ := fun y hy =>
  (mem_put.1 hy).elim (fun a => a ▸ hm) fun a => h y (hl a.1)
theorem StateOk.write (h : StateOk S O C enc x) {g} (hg : GatherOk S O C enc p g) : StateOk S O C enc (x.write view g) :=
  h.put (fun _ a => a) fun z hz => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    split_ifs
    · exact ⟨p, hg⟩
    · exact h.held y hy
theorem StateOk.admit (h : StateOk S O C enc x) {y} (hy : x.admit O C view (message C.d p) = some y) :
    StateOk S O C enc y.1 ∧ GatherOk S O C enc p y.2 := by
  simp only [State.admit] at hy
  split at hy
  · cases hy
  cases hy
  have g : GatherOk S O C enc p ((x.find view (message C.d p)).getD (.new O C (message C.d p))) := by
    cases f : x.find view (message C.d p) with
    | none => exact .new
    | some g => exact h.find f
  refine ⟨h.put (by split <;> simp [List.tail_subset]) fun z hz => ?_, g⟩
  split at hz
  · exact h.held z hz
  · rcases List.mem_append.1 hz with a | a
    · exact h.held z (List.mem_of_mem_take a)
    · exact ⟨p, List.mem_singleton.1 a ▸ g⟩
variable (S O C enc) in
def AllOk (x : State × Env) : Prop := StateOk S O C enc x.1 ∧ EnvOk S O C enc x.2
theorem AllOk.settle (h : AllOk S O C enc (x, e)) : AllOk S O C enc (x.settle e view) :=
  ⟨fun y hy => h.1 y (List.mem_of_mem_filter hy), h.2.settle view⟩
theorem AllOk.form (hO : Refine.Nilas.IsReal O.toRange.toOracles) (hC : Scope.Ok C) (h : AllOk S O C enc (x, e)) :
    AllOk S O C enc (x.form S O C e view (message C.d p) (enc p)) := by
  unfold State.form
  split
  · exact h
  · rename_i g hg
    have w := ((show WorkOk S O C enc p ⟨g, x.strikes, e⟩ from ⟨h.1.find (Option.filter_eq_some_iff.1 hg).1, h.2⟩).make hO hC view
      (order x.strikes) false).make hO hC view (order x.strikes) true
    have y := And.intro (h.1.write (view := view) w.1) w.2
    dsimp only
    split
    · exact AllOk.settle y
    · exact y

theorem AllOk.run (hO : Refine.Nilas.IsReal O.toRange.toOracles) (hC : Scope.Ok C) {x : State × Env} (h : AllOk S O C enc x)
    {c : Call} (hc : c.Fair S O C) : AllOk S O C enc (c.run S O C enc x) := by
  obtain ⟨x, e⟩ := x
  cases c with
  | hold p k votes =>
    simp only [Call.run, State.hold]
    split
    · exact h
    · rename_i y g hy
      obtain ⟨a, b⟩ := h.1.admit hy
      refine AllOk.form hO hC ⟨a.write (p := p) ?_, h.2⟩
      refine List.foldlRecOn (motive := fun r : List ℕ × Gather => GatherOk S O C enc p r.2) _ _ b fun r hr v hv => ?_
      obtain ⟨z, hz⟩ := hc v hv
      exact hr.add hz
  | passed p k c =>
    simp only [Call.run, State.passed]
    split
    · exact h
    have he : EnvOk S O C enc ⟨(C.opens S O k (message C.d p) c).elim e.notes fun o =>
        Notes.open e.notes p.view ⟨message C.d p, o.1, o.2⟩, e.out, e.fault, e.now⟩ := by
      cases f : C.opens S O k (message C.d p) c with
      | none => exact h.2
      | some o =>
        cases c <;> simp only [Scope.opens] at f <;> try cases f
        split_ifs at f
        rename_i l poly _
        refine EnvOk.open h.2 _ (l := l) ?_
        rw [show o.1 = _ from (opened_parts f).1, List.drop_left' hC.2.2.1, f, ← (opened_parts f).1]
    have hy : StateOk S O C enc ((x.admit O C p.view (message C.d p)).elim x fun y => y.1.write p.view
        (y.2.set k { y.2.kind k with done := (y.2.kind k).done.or (some c), unseen := none })) := by
      cases f : x.admit O C p.view (message C.d p) with
      | none => exact h.1
      | some y =>
        obtain ⟨a, b⟩ := h.1.admit f
        refine a.write (b.set ⟨(b.kind k).plain, fun d hd => ?_, by simp⟩)
        cases q : (y.2.kind k).done with
        | none => rw [q] at hd; cases hd; exact hc
        | some z => rw [q] at hd; cases hd; exact (b.kind k).done _ q
    split
    · exact AllOk.settle ⟨hy, he⟩
    · exact AllOk.form hO hC ⟨hy, he⟩
  | knows p k c =>
    refine ⟨?_, h.2⟩
    simp only [Call.run, State.knows]
    split
    · exact h.1
    · rename_i g hg
      have b := h.1.find (Option.filter_eq_some_iff.1 hg).1
      exact h.1.write (b.set ⟨(b.kind k).plain, (b.kind k).done, by simp⟩)
  | again =>
    refine ⟨h.1, h.2.fault, fun m hm => (List.mem_append.1 hm).elim (h.2.out m) fun a => ?_, h.2.notes⟩
    simp only [List.mem_flatMap, List.mem_append, Option.mem_toList] at a
    obtain ⟨y, hy, g, hg, a⟩ := a
    obtain ⟨p, b⟩ := h.1 y hy g hg
    exact a.elim ((b.kind false).unseen m) ((b.kind true).unseen m)
  | voting view skips patience => exact ⟨h.1, h.2.fault, h.2.out, h.2.notes⟩
  | clock now => exact ⟨h.1, h.2.fault, h.2.out, h.2.notes⟩

theorem sound (S O) : Sound S O := by
  intro C enc calls hO hC fair x
  have h : AllOk S O C enc x := List.foldlRecOn (motive := AllOk S O C enc) _ _
    ⟨fun _ hy => (nomatch hy), rfl, fun _ hm => (nomatch hm), fun _ _ hk => nomatch hk⟩ fun y hy c hc => hy.run hO hC (fair c hc)
  refine ⟨h.2.fault, h.2.out, fun p k c hk => ?_, fun view M o ho => h.2.openedOn ho⟩
  simp only [State.knows] at hk
  split at hk
  · cases hk
  · rename_i g hg
    obtain ⟨a, b⟩ := Option.filter_eq_some_iff.1 hg
    exact ((h.1.find a).kind k).done c (of_decide_eq_true b)

end Refine.ChainLocked
