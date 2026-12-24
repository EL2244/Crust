import Refine.SeedEngine.Statement.After
import Refine.SeedEngine.Proof.Full.AddsCalls
import Refine.SeedEngine.Proof.Full.Runs.Stages
/-! # The places and blinds of a check have their rings and counts -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word ruled vec snoc Makes most need wire addNode addShown bare addStep addLine told head vec_val snoc_val word_val)
open Code
variable {c d e : Program} {m n : ℕ}

/-- Q holds all places and wires of P with their rings and counts. -/
structure Holds (P Q : Plan) : Prop where
  terms : Q.terms = P.terms
  lengths : P.lines.val.length ≤ Q.lines.val.length ∧ P.regions.val.length ≤ Q.regions.val.length ∧ P.nodes.val.length ≤ Q.nodes.val.length
  rooms : ∀ p r k, HasRoom P p r k → HasRoom Q p r k
  wires : ∀ w r k, IsWire P w r k → IsWire Q w r k
theorem Adds.holds (a : Adds c d m) : Holds c.plan d.plan := by
  refine ⟨a.fixed.1, ⟨a.lines.2.1, a.regions.1, a.lists.1.length_le⟩, fun p r k h => ?_, fun w r k h => ?_⟩
  · have e : step d.plan p = step c.plan p := Build.getElem!_prefix a.lists.2.1 h.1
    exact ⟨h.1.trans_le a.lists.2.1.length_le, e ▸ h.2⟩
  · have e : node d.plan w = node c.plan w := Build.getElem!_prefix a.lists.1 h.1
    exact ⟨h.1.trans_le a.lists.1.length_le, e ▸ h.2⟩
theorem Holds.ring {P Q : Plan} (h : Holds P Q) {f : Folds} (x : DueOk P f) : DueOk Q f := by
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ := x
  exact ⟨x1, fun i hi => (x2 i hi).trans_le h.lengths.1, x3, fun l hl => h.rooms _ _ _ (x4 l hl), fun a ha => ⟨(x5 a ha).1, h.rooms _ _ _ (x5 a ha).2⟩,
    x6, x7, h.terms ▸ x8, fun w hw => h.terms ▸ h.wires _ _ _ (x9 w hw)⟩
/-- Each step of a list leaves a fact that later steps keep. -/
theorem mapM_each {α β : Type} (f : α → Makes β) (k : ℕ) (J : Plan → Prop) (Q : α → β → Plan → Prop)
    (hJ : ∀ P P', Holds P P' → J P → J P') (hQ : ∀ x y P P', Holds P P' → Q x y P → Q x y P') (l : List α)
    (hf : ∀ x ∈ l, ∀ d m, Under d m → m + k < 2 ^ 32 → J d.plan → Adds d (f x d).2 (m + k) ∧ Q x (f x d).1 (f x d).2.plan) :
    ∀ d m, Under d m → m + l.length * k < 2 ^ 32 → J d.plan → Adds d (l.mapM (m := Makes) f d).2 (m + l.length * k) ∧
      List.Forall₂ (fun x y => Q x y (l.mapM (m := Makes) f d).2.plan) l (l.mapM (m := Makes) f d).1 := by
  induction l with
  | nil => exact fun d m u _ _ => ⟨(Adds.refl u).mono (by omega), .nil⟩
  | cons x l ih =>
    intro d m u h j
    rw [List.length_cons, Nat.succ_mul] at h ⊢
    obtain ⟨a, q⟩ := hf x List.mem_cons_self d m u (by omega) j
    obtain ⟨b, r⟩ := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) _ _ a.under (by omega) (hJ _ _ a.holds j)
    rw [mapM_cons']
    exact ⟨(a.trans b).mono (by omega), .cons (hQ _ _ _ _ b.holds q) r⟩
theorem room_last (s : Step) (v : alloc.vec.Vec Step) (P : Plan) (hv : P.steps = snoc v s) (h : v.val.length + 1 < 2 ^ 32) :
    HasRoom P (word v.val.length).val s.ring s.count.val := by
  have e : step P v.val.length = s := by unfold step; rw [hv, snoc_val _ h, Build.getElem!_snoc]
  rw [word_val (by omega)]
  exact ⟨by rw [hv, snoc_val _ h]; simp, by rw [e], by rw [e]⟩
theorem room_step (s : Step) (d : Program) (h : d.plan.steps.val.length + 1 < 2 ^ 32) :
    HasRoom (addStep s d).2.plan (word d.plan.steps.val.length).val s.ring s.count.val := room_last s _ _ rfl h
theorem apart_wire (u : Under d m) (hm : m + 1 < 2 ^ 32) (x ring count slot copy) :
    IsWire (apart x ring count slot copy d).2.plan (apart x ring count slot copy d).1.val ring count.val := by
  have l := u.1
  have e : (apart x ring count slot copy d).2.plan.nodes.val = d.plan.nodes.val ++ [_] := snoc_val _ (by show d.plan.nodes.val.length + 1 < _; omega)
  rw [show (apart x ring count slot copy d).1.val = d.plan.nodes.val.length from word_val (by show d.plan.nodes.val.length < _; omega)]
  unfold IsWire node
  rw [e, Build.getElem!_snoc]
  exact ⟨by simp, rfl, rfl⟩
theorem nats_words {l : List ℕ} (h : ∀ x ∈ l, x < 2 ^ 32) (hl : l.length < 2 ^ 32) : nats (vec (l.map word)).val = l := by
  rw [vec_val (by simpa using hl), nats, List.map_map]
  exact (List.map_congr_left fun x hx => word_val (h x hx)).trans (List.map_id _)
theorem counts_small (P among after R) : ∀ b ∈ counts P among after R, 2 ≤ b ∧ b ≤ 8 := by
  unfold counts; split
  · exact least_small _ _
  · exact (eights_small ..).2
theorem counts_folds {P : Plan} {among after R} (h : counts P among after R ≠ []) : P.parties.folds = true := by
  by_contra e
  have : eights P among R = [] := by unfold eights; exact if_neg fun x => e x.1
  exact h (by unfold counts; rw [if_neg fun x => x.2 this, this])

theorem maskedIn_room (u : Under d m) (hm : m + 1 < 2 ^ 32) (s : Step) (family known also) :
    HasRoom (maskedIn s family known also d).2.plan (word d.plan.steps.val.length).val s.ring s.count.val := by
  have e : (drawnIn .Mask family s.ring s.count also false d).2.plan.steps = d.plan.steps := rfl
  unfold maskedIn
  generalize drawnIn .Mask family s.ring s.count also false d = a at *
  have l := u.2.1
  rw [← e] at l ⊢
  dsimp only
  exact room_step _ _ (by exact (Nat.succ_le_succ l).trans_lt hm)
theorem levels_ok (u : Under d m) (ring U) {l : List ℕ} (weighed : ℕ) (hl : l.length ≤ 66) (hm : m + 13200 < 2 ^ 32) :
    List.Forall₂ (fun b p => b.1 ≤ 8 → HasRoom (levels ring U l weighed d).2.plan p.val ring (2 * b.1 - 2)) l.zipIdx
      (levels ring U l weighed d).1 :=
  (mapM_each (fun b : ℕ × ℕ => level ring U b.1 (weighed + 1 + b.2)) 200 (fun _ => True)
    (fun b p Q => b.1 ≤ 8 → HasRoom Q p.val ring (2 * b.1 - 2)) (fun _ _ _ _ => trivial) (fun _ _ _ _ h q z => h.rooms _ _ _ (q z)) l.zipIdx
    (fun b _ d m u hm _ => ⟨(Adds.refl u).maskedIn _ _ _ _ hm, fun z => by
      have := maskedIn_room u (by omega) (bare (word (weighed + 1 + b.2)) .Kept ring (word (2 * b.1 - 2)) U) .All 0#u32 0#u32
      rwa [show (bare (word (weighed + 1 + b.2)) .Kept ring (word (2 * b.1 - 2)) U).count.val = 2 * b.1 - 2 from word_val (by omega)] at this⟩)
    d m u (by simp; omega) trivial).2
theorem last_ok (u : Under d m) (hm : m + 1 < 2 ^ 32) (ring U l round) :
    (∀ a ∈ (lastMask ring U l round d).1, l ≠ [] ∧ HasRoom (lastMask ring U l round d).2.plan a.2.val ring 1) ∧
      ((lastMask ring U l round d).1.isSome ↔ l ≠ []) := by
  unfold lastMask; split
  · simp [*]
  · refine ⟨?_, by simp [*]⟩
    rintro _ ⟨⟩
    have e : (drawn .Mask .All ring 1#usize false d).2.plan.steps = d.plan.steps := rfl
    generalize drawn .Mask .All ring 1#usize false d = a at *
    exact ⟨‹_›, room_last { bare (word round) .Open ring 1#usize U with «public» := _ } a.2.plan.steps _ rfl (by have := u.2.1; rw [e]; omega)⟩
theorem copies_ok (u : Under d m) (hm : m + 1280 < 2 ^ 32) (p : ℕ → Prop) (ring count copy) (w : Wire) {k : ℕ} (hk : k ≤ 16)
    (hw : IsWire d.plan w.val ring count.val) :
    let b := (List.range' 1 k).mapM (m := Makes) (fun s => if p s then apart .Blind ring count (word s) copy else pure w) d
    b.1.length = k ∧ ∀ x ∈ b.1, IsWire b.2.plan x.val ring count.val := by
  have q := (mapM_each (fun s => if p s then apart .Blind ring count (word s) copy else pure w) 80 (fun Q => IsWire Q w.val ring count.val)
    (fun _ w Q => IsWire Q w.val ring count.val) (fun _ _ h j => h.wires _ _ _ j) (fun _ _ _ _ h q => h.wires _ _ _ q) (List.range' 1 k)
    (fun s _ d m u hm j => by
      split
      · exact ⟨(Adds.refl u).apart _ _ _ _ _ hm, apart_wire u (by omega) ..⟩
      · exact ⟨(Adds.refl u).mono (by omega), j⟩) d m u (by simp; omega) hw).2
  refine ⟨by simpa using q.length_eq.symm, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact q.get (i := i) (q.length_eq ▸ hi) hi

theorem folds_ok {P : Plan} {among : List ℕ} {R} (hR : R ∈ rings) (u : Under d m) (hm : m + 15000 < 2 ^ 32) (h : singles P among R < 2 ^ 32)
    (ht : d.plan.terms = P.terms) (hv : Valid P.terms) (ha : among.length ≤ m ∧ ∀ i ∈ among, i < d.plan.lines.val.length)
    (hl : linesOf P among R ≠ []) (hf : P.parties.folds = true → P.terms.slots.val = 1) (after : ℕ) :
    DueOk (folds P among after R d).2.plan (folds P among after R d).1 := by
  have len := counts_length h after
  have sm := counts_small P among after R
  have fo := @counts_folds P among after R
  have ul := u.2.2.2.1
  obtain ⟨v1, v2, v3, -, v5, v6, -⟩ := hv
  unfold folds
  generalize counts P among after R = l at *
  dsimp only
  generalize (if l = [] then verdictRound P among after - 1 else openRound P among after - 1 - l.length) = weighed
  have a1 := (Adds.refl u).levels R.2.1 P.parties.preparers l weighed (by omega)
  have q1 := levels_ok u R.2.1 P.parties.preparers weighed len (by omega)
  generalize levels R.2.1 P.parties.preparers l weighed d = places at *
  have u1 := a1.under.mono (show _ ≤ m + 13200 by omega)
  have a2 := (Adds.refl u1).lastMask R.2.1 P.parties.preparers l (openRound P among after) (by omega)
  have q2 := last_ok u1 (by omega) R.2.1 P.parties.preparers l (openRound P among after)
  generalize lastMask R.2.1 P.parties.preparers l (openRound P among after) places.2 = last at *
  have tv : (word ((if l = [] then 1 else 2) * P.terms.n.val)).val = (if l = [] then 1 else 2) * P.terms.n.val := word_val (by split <;> omega)
  have tw : (word (if l = [] then 1 else 2)).val = if l = [] then 1 else 2 := word_val (by split <;> omega)
  generalize word ((if l = [] then 1 else 2) * P.terms.n.val) = count at *
  have a3 := (Adds.refl a2.under).apart .Blind R.2.1 count 0#usize none (by omega)
  have q3 := apart_wire a2.under (by omega) .Blind R.2.1 count 0#usize none
  generalize apart .Blind R.2.1 count 0#usize none last.2 = a at *
  have a4 := (Adds.refl a3.under).copies (Uses P among R) R.2.1 count (some (word last.2.plan.regions.val.length)) a.1 (P.terms.slots.val - 1)
    (by omega) (by omega)
  obtain ⟨bl, q4⟩ := copies_ok a3.under (by omega) (Uses P among R) R.2.1 count (some (word last.2.plan.regions.val.length)) a.1
    (k := P.terms.slots.val - 1) (by omega) q3
  generalize (List.range' 1 (P.terms.slots.val - 1)).mapM (m := Makes) _ a.2 = b at *
  have pl : places.1.length = l.length := by simpa using q1.length_eq.symm
  have bt : b.2.plan.terms = P.terms := a4.fixed.1.trans (a3.fixed.1.trans (a2.fixed.1.trans (a1.fixed.1.trans ht)))
  have all := ((a1.trans a2).trans a3).trans a4
  have sub (r : Ring) : ∀ i ∈ linesIn P among r, i < d.plan.lines.val.length := fun i hi => ha.2 i (List.mem_filter.1 hi).1
  have wd (r : Ring) : nats (vec ((linesIn P among r).map word)).val = linesIn P among r :=
    nats_words (fun i hi => by have := sub r i hi; omega) (by have := List.length_filter_le (fun i => decide ((line P i).ring = r)) among; unfold linesIn; omega)
  have lv : (vec (l.map word)).val = l.map word := vec_val (by simp; omega)
  have ln : nats (vec (l.map word)).val = l := nats_words (fun x hx => by have := sm x hx; omega) (by omega)
  have pv : (vec places.1).val = places.1 := vec_val (by omega)
  have bv : (vec b.1).val = b.1 := vec_val (by omega)
  refine ⟨?_, fun i hi => ?_, by simp [lv, pv, pl], fun k hk => ?_, fun x hx => ⟨by simpa [lv] using (q2.1 x hx).1, ?_⟩, by rw [tw]; split <;> omega, ?_,
    by rw [bv, bt]; omega, fun w hw => ?_⟩
  · simp only [rings, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl <;> simp [CheckRing]
  · simp only [Check.order, wd, List.mem_append] at hi
    exact (hi.elim (sub _ i) (sub _ i)).trans_le all.lines.2.1
  · have hk : k < l.length := by simpa [lv] using hk
    have := q1.get (i := k) (by simpa using hk) (by omega)
    simp only [List.get_eq_getElem, List.getElem_zipIdx] at this
    have z := ((a2.trans a3).trans a4).holds.rooms _ _ _ (this (sm _ (List.getElem_mem hk)).2)
    simp only [Check.blocks, ln, pv]
    rw [getElem!_pos l k hk, getElem!_pos (nats places.1) k (by simp [nats]; omega)]
    simpa [nats] using z
  · exact (a3.trans a4).holds.rooms _ _ _ (q2.1 x hx).2
  · simp only [Check.testedCount, Check.order, wd, tw, bv, bl]
    by_cases z : l = []
    · rw [if_neg (fun y => q2.2.1 y z), if_neg (show ¬ linesIn P among R.1 ++ linesIn P among R.2.1 = [] from hl), if_pos z, Nat.one_mul]
    · rw [if_pos (q2.2.2 z), if_neg z, hf (fo z)]
  · rw [tw, bt, ← tv]
    rcases List.mem_cons.1 hw with rfl | hw
    · exact a4.holds.wires _ _ _ q3
    · exact q4 w (bv ▸ hw)

end Refine.SeedEngine.Batch.Full
