import Refine.GlazeSamples.Proof.Setup.Joins.Cuts
import Refine.GlazeSamples.Proof.Setup.Party
/-! # The messages of a party -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeSamples.Setup.Meets
open GlazeLasting hiding check_eq Store Loaded IsStore IsLoaded keyed_spec dealt_spec digit_spec
open GlazeLasting.Setup hiding RequestIs ShapeIs End EndIs RunIs turnBytes linked Own OwnIs First Second FirstIs SecondIs KeptIs Awaited Stages fields_spec handed_spec near_spec sums_spec dealt_by_spec transfers_spec places_spec trees_spec turn_spec linked_spec linked_le shape_grows partner_spec per_pair_spec handed_for_spec base_val wide_val deal_val tie_lanes_val squared_val layout_spec listed_one triangle_spec first_group_spec hashes test
open Shape.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open Common (Bytes)
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open Glaze (Runs text)
open Finset
open Transfers (End EndIs)

theorem slice_of (y : Bytes) (h : y.length < 2 ^ 32) : ∃ s : Slice U8, bytes s.val = y := by
  have := usize_big
  refine ⟨.from (y.map fun b => ⟨BitVec.ofFin b⟩) (by rw [List.length_map]; omega), ?_⟩
  rw [Slice.from_val, bytes, List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)
theorem sealed_length (π sid dg o r) (m : Bytes) : (sealed π sid dg o r m).length = m.length + 32 := by
  simp [sealed, GlazeLasting.Setup.padded, linkTag, MoulinUnaided.Wire.xor, Mldsa.read]
theorem tested_of {α} {x : Except glaze_lasting.error.Abort α} {z} (h : (tested x).run = some (.ok z)) : x = .ok z := by cases x <;> cases h; rfl
theorem owed_to {α} {x : Option α} {z} (h : (owed x).run = some (.ok z)) : x = some z := by cases x <;> cases h; rfl
theorem drawn_of {α} {x : Option α} {z} (h : (drawn x).run = some (.ok z)) : x = some z := by cases x <;> cases h; rfl

section
variable [moulin_core.Ext] {ε ω : Type} {G : Trees.Grown} {K : Keys.Fns}
/-- All but the three lists by partner stay, and the ends of the partners after k. -/
def Left (k : ℕ) (r s : Run ε ω) : Prop := s = { r with ends := s.ends, proving := s.proving, holding := s.holding } ∧ ∀ j, k < j → s.ends[j]? = r.ends[j]?
theorem toward_whole {r : Run ε ω} {k round turn z} (e : (r.toward G K k round turn).run = some (.ok z))
    (lens : ∀ key x, r.key = some key → r.ends[k]? = some x → ∀ out, (x.turn G key (round - 11) turn).1 = .ok out →
      out.length = Shape.turn round (Grows r.π.place (partner r.π.place k)) ∧ (round = proves (Grows r.π.place (partner r.π.place k)) →
      ∀ st o y, (x.turn G key (round - 11) turn).2.sending = some st → r.mine = some o → K.commit o r.ch.sid key r.π.place (partner r.π.place k) st = .ok y → y.2.1.length = Shape.keys)) :
    Whole round r.π.place (partner r.π.place k) z.1 ∧ Left k r z.2 := by
  unfold Run.toward at e
  obtain ⟨key, e0, e⟩ := go_ok e
  dsimp only at e
  cases ex : r.ends[k]? with
  | none => rw [ex] at e; cases e
  | some x =>
  simp only [ex] at e
  obtain ⟨out, e1, e⟩ := go_ok e
  obtain ⟨lo, lk⟩ := lens key x (owed_to e0) ex out (tested_of e1)
  have set (v) (j) (hj : k < j) : (r.ends.set k v)[j]? = r.ends[j]? := List.getElem?_set_ne (by omega)
  split at e
  · next c =>
    obtain ⟨st, e2, e⟩ := go_ok e
    obtain ⟨o, e3, e⟩ := go_ok e
    obtain ⟨⟨part, y, cs⟩, e4, e⟩ := go_ok e
    obtain ⟨_, e5, e⟩ := go_ok e
    cases e
    have ly := lk c st o _ (owed_to e2) (owed_to e3) (tested_of e4)
    have few := need_of e5
    have big : Shape.linked round r.π.place (partner r.π.place k) = out.length + Shape.keys + 32 := by
      rw [linked_eq, inner, if_pos c, if_pos (by rw [keys_eq]; omega), lo]
    refine ⟨?_, rfl, set _⟩
    dsimp only at ly few ⊢
    rw [Whole, if_pos c, if_neg (by omega), List.take_left' (by simp), number_le, Nat.mod_eq_of_lt (by omega), big]
    simp only [List.length_append, sealed_length, ly]
    simp; omega
  · next c =>
    cases e
    refine ⟨?_, rfl, set _⟩
    dsimp only
    rw [Whole, if_neg c, List.nil_append]
    split
    · next z => simp [z]
    · next z => rw [sealed_length, lo]; rw [linked_eq, inner, if_neg c] at z ⊢; split_ifs at z ⊢ <;> omega
theorem each_whole {r : Run ε ω} {step} {round} (I : ℕ → Run ε ω → Prop) (f : ∀ k s z, k < r.ask.N - 1 → I k s → (step s k : Go _).run = some (.ok z) →
    Whole round r.π.place (partner r.π.place k) z.1 ∧ I (k + 1) z.2) (h : I 0 r) {out z} (e : (r.each out step).run = some (.ok z)) :
    I (r.ask.N - 1) z.2 ∧ ∃ g : ℕ → Bytes, z.1 = out ++ (List.range (r.ask.N - 1)).flatMap g ∧ ∀ k < r.ask.N - 1, Whole round r.π.place (partner r.π.place k) (g k) := by
  unfold Run.each at e
  generalize r.ask.N - 1 = n at *
  induction n generalizing z with
  | zero => cases e; exact ⟨h, fun _ => [], by simp, nofun⟩
  | succ n ih =>
    rw [List.range_succ, List.foldlM_append] at e
    obtain ⟨u, e1, e⟩ := go_ok e
    obtain ⟨i, g, eg, w⟩ := ih (fun k s z hk => f k s z (by omega)) e1
    rw [List.foldlM_cons, ← bind_pure_comp, bind_assoc] at e
    obtain ⟨v, e2, e⟩ := go_ok e
    cases e
    obtain ⟨w', i'⟩ := f n _ v (by omega) i e2
    refine ⟨i', Function.update g n v.1, ?_, fun k hk => ?_⟩
    · rw [flat_succ, Function.update_self, List.flatMap_congr (g := g) fun k hk => Function.update_of_ne (by have := List.mem_range.1 hk; omega) .., ← List.append_assoc, ← eg]
    · by_cases c : k = n
      · rw [c, Function.update_self]; exact w'
      · rw [Function.update_of_ne c]; exact w k (by omega)
end

section
variable [X : glaze_lasting_samples.Ext] {G : Trees.Grown} {K : Keys.Fns} [Transfers.Laws G] [Keys.Laws K] {ε ω : Type}
/-- Values of the code stand behind what the steps from partner k on read. -/
structure Lite (r₀ : Run ε ω) (k : ℕ) (r : Run ε ω) : Prop where
  same : r.π = r₀.π ∧ r.round = r₀.round ∧ r.ask = r₀.ask
  (key : ∀ key, r.key = some key → ∃ d, DrawsIs d key) (mine : ∀ o, r.mine = some o → ∃ m, Keys.OwnIs m o)
  (sid : ∃ a : Std.Array U8 64#usize, bytes a.val = r.ch.sid) (shape : (∃ s, ShapeIs s r.ask) ∧ r.π.place < r.ask.N)
  ends : ∀ j, k ≤ j → ∀ e, r.ends[j]? = some e → (∃ p, EndIs p e) ∧ e.own = r.π.place ∧ e.partner = partner r.π.place j
theorem Lite.left {r₀ r s : Run ε ω} {k} (h : Lite r₀ k r) (l : Left k r s) : Lite r₀ (k + 1) s := by
  obtain ⟨e, l⟩ := l
  refine ⟨by rw [e]; exact h.same, by rw [e]; exact h.key, by rw [e]; exact h.mine, by rw [e]; exact h.sid, by rw [e]; exact h.shape, fun j hj x hx => ?_⟩
  rw [l j (by omega)] at hx
  rw [show s.π = r.π by rw [e]]; exact h.ends j (by omega) x hx
theorem Lite.toward {r₀ r : Run ε ω} {k round turn z} (h : Lite r₀ k r) (hk : k < r₀.ask.N - 1) (hr : 11 ≤ round ∧ round ≤ 18) (ht : List.length turn < 2 ^ 32)
    (e : (r.toward G K k round turn).run = some (.ok z)) : Whole round r₀.π.place (partner r₀.π.place k) z.1 ∧ Lite r₀ (k + 1) z.2 := by
  have big := big32
  refine (toward_whole e fun key x ek ex out eo => ?_).imp (h.same.1 ▸ id) h.left
  obtain ⟨d, hd⟩ := h.key key ek
  obtain ⟨⟨p, hp⟩, e3, e4⟩ := h.ends k le_rfl x ex
  obtain ⟨y, rfl⟩ := slice_of turn ht
  obtain ⟨⟨u, p1⟩, -, -, t2, t3⟩ := spec_imp_exists (Transfers.Laws.turn (O := G) (Usize.ofNatCore (round - 11) (by scalar_tac)) y hp hd)
  simp only [Usize.ofNatCore_val_eq] at t2 t3
  refine ⟨by rw [t3 _ eo, turn_eq hr, e3, e4], fun _ st o v es eo' ec => ?_⟩
  obtain ⟨m, hm⟩ := h.mine o eo'
  obtain ⟨a, ha⟩ := h.sid
  obtain ⟨⟨s, hs⟩, lt⟩ := h.shape
  have h32 : r.ask.N ≤ 32 := hs.2.2.2.2.2.2
  have jl : partner r.π.place k < r.ask.N := GlazeLasting.Setup.partner_lt (N := r.ask.N) (h.same.2.2 ▸ hk)
  have sd := t2.sending
  rw [es] at sd
  obtain ⟨-, b⟩ | ⟨w, _, -, b, hw, lw⟩ := rel_cases sd <;> cases b
  obtain ⟨t, ht⟩ := slice_of st (by omega)
  obtain ⟨⟨y', _⟩, -, g⟩ := spec_imp_exists (Keys.Laws.commit (K := K) a (Array.make 2#usize [Usize.ofNatCore r.π.place (by scalar_tac), Usize.ofNatCore (partner r.π.place k) (by scalar_tac)])
    t (alloc.vec.Vec.new U8) hs hm hd (by simp [Array.make]; omega) (by rw [Slice.length, ← bytes_length, ht, lw]) (by simp))
  simp only [two_get, Usize.ofNatCore_val_eq, ha, ht, ec] at g
  cases y' <;> first | exact g.2.2.1 | exact False.elim g
theorem Lite.answer {r₀ r : Run ε ω} {k inner z} (h : Lite r₀ k r) (hk : k < r₀.ask.N - 1) (hr : 11 ≤ r₀.round ∧ r₀.round < 18)
    (e : (r.answer G K k inner).run = some (.ok z)) : Whole (r₀.round + 1) r₀.π.place (partner r₀.π.place k) z.1 ∧ Lite r₀ (k + 1) z.2 := by
  unfold Run.answer at e
  dsimp only at e
  have last {s : Run ε ω} {c g} (m : Lite r₀ k s) (e : (if s.round < 18 then s.toward G K k (s.round + 1) (List.take (Shape.turn c g) inner) else pure ([], s) : Go _).run = some (.ok z)) :
      Whole (r₀.round + 1) r₀.π.place (partner r₀.π.place k) z.1 ∧ Lite r₀ (k + 1) z.2 := by
    rw [m.same.2.1, if_pos hr.2] at e
    exact m.toward hk (by omega) (by have := turn_le c g; rw [List.length_take]; omega) e
  split at e
  swap
  · exact last h e
  cases ex : r.ends[k]? with
  | none => rw [ex] at e; cases e
  | some x =>
  simp only [ex] at e
  obtain ⟨p, -, e⟩ := go_ok e
  obtain ⟨v, -, e⟩ := go_ok e
  refine last (s := { r with ends := r.ends.set k { x with receiving := none }, holding := r.holding.set k (some v) }) ⟨h.same, h.key, h.mine, h.sid, h.shape, fun j hj y hy => ?_⟩ e
  by_cases c : j = k
  · subst c
    obtain ⟨⟨q, hq⟩, e3⟩ := h.ends j le_rfl x ex
    obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.1 ex
    dsimp only at hy
    rw [List.getElem?_set_self lt] at hy
    cases hy
    obtain ⟨u, -, -, hu⟩ := spec_imp_exists (Transfers.Laws.receiving (O := G) hq)
    exact ⟨⟨_, hu⟩, e3⟩
  · dsimp only at hy
    rw [List.getElem?_set_ne (Ne.symm c)] at hy
    exact h.ends j hj y hy
end

theorem sent_of {ε ω : Type} {t : Go (Bytes × Run ε ω)} {k m s} (h : ((fun x => (Step.send x.1, some { x.2 with round := k })) <$> t).run = some (.ok (.send m, s))) :
    ∃ z, t.run = some (.ok z) ∧ z.1 = m := by
  rw [← bind_pure_comp] at h
  obtain ⟨z, e, h⟩ := go_ok h
  cases h; exact ⟨z, e, rfl⟩
theorem heard {O} {ch : Chan} {R y l n} (h : (engined (ch.receive O R y)).run = some (.ok (l, n))) : n = ch.absorb O l := by
  replace h : ch.receive O R y = .ok (l, n) := by generalize ch.receive O R y = x at h; cases x <;> cases h; rfl
  unfold Chan.receive check at h
  split at h
  · dsimp only at h; split_ifs at h <;> cases h; rfl
  · cases h
theorem no_fields {ε ω : Type} (a : Ask) (En : Engine ε ω) {k} (hk : k = 11 ∨ 13 ≤ k ∧ k < 19) : Shape.fields a En k = [] := by
  rw [Shape.fields, if_neg (by omega), if_neg (by omega), if_neg (by omega), Ask.fields, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
theorem no_sums (d : Desk) (i) (h : 12 ≤ d.round) : ∑ k ∈ range (d.ask.N - 1), d.part i (partner i k) = 0 :=
  sum_eq_zero fun k _ => by rw [Desk.part, if_neg (by omega), Ask.summed, if_neg (by omega), if_neg (by omega)]

theorem take_round [moulin_core.Ext] {ε ω : Type} {O} {En : Engine ε ω} {plan G K} {r s : Run ε ω} {ready y m} (e : (r.take O En plan G K ready y).run = some (.ok (.send m, some s))) :
    s.round = r.round + 1 := by
  have one {t : Go (Bytes × Run ε ω)} (h : ((fun x => (Step.send x.1, some { x.2 with round := r.round + 1 })) <$> t).run = some (.ok (.send m, some s))) :
      s.round = r.round + 1 := by
    rw [← bind_pure_comp] at h
    obtain ⟨z, -, h⟩ := go_ok h
    cases h; rfl
  unfold Run.take at e
  dsimp only at e
  generalize spans r.ask r.round r.π.place y _ = sp at e
  rcases sp with _ | ⟨S, last⟩
  · cases e
  obtain ⟨_, -, e⟩ := go_ok e
  by_cases mid : 11 ≤ r.round ∧ r.round < 19 ∧ r.round ≠ 12
  · rw [if_pos mid] at e; exact one e
  rw [if_neg mid] at e
  obtain ⟨_, -, e⟩ := go_ok e
  split_ifs at e <;> try exact one e
  rw [← bind_pure_comp] at e
  obtain ⟨z, -, h⟩ := go_ok e
  cases h
theorem cut_plain (d : Desk) (i n) (x : Bytes) (l : x.length = n) (h : d.round < 10 ∨ 19 ≤ d.round) : Cut d i n x := by
  have p (g : Prop) : d.round ≠ proves g := by unfold proves; split <;> omega
  have a : ¬ (11 ≤ d.round ∧ d.round < 18) := by omega
  have := cut_of d i n x (fun _ => []) (by rw [sum_eq_zero fun k _ => by rw [Desk.part, if_neg (by omega), Ask.summed, if_neg (by omega), if_neg (by omega)], l]; rfl)
    fun k _ => by simp [Whole, Shape.linked, Shape.turn, p, ← and_assoc, a]
  rwa [show (List.range (d.ask.N - 1)).flatMap (fun _ => ([] : Bytes)) = [] by simp, List.append_nil] at this

attribute [local irreducible] Tie.Tossed in
theorem sends : Sends := by
  intro _ w64 G K _ _ _ _ _ _ _ _ _ _ _ _ toss E ε ω I En σ L B c r plan crs y m s d sg h st ready da dr e
  have hs := h.request.1
  have lt : r.π.place < r.ask.N := by have := h.pairs.1.1.2.2.2.2.1; rwa [h.pairs.1.2, List.length_range] at this
  by_cases out : r.round < 9 ∨ 18 ≤ r.round
  · have := take_runs (G := G) (K := K) (GlazeLasting.Setup.wide_of w64) toss sg h st crs ready y
    rw [e] at this
    obtain ⟨x, -, ⟨u, s', -, q, q0, q1, q2, q3⟩ | ⟨_, _, -, q, -⟩⟩ := spec_imp_exists this <;> cases q
    have rd := take_round e
    obtain ⟨i, -, hi⟩ := spec_imp_exists (Usize.add_spec (x := x.2.round) (y := 1#usize) (by have := big32; simp; omega))
    have h' := q3 i (by simpa using hi)
    have same : s'.ask = r.ask := by
      obtain ⟨⟨-, h1, h2, -⟩, h3⟩ := h.request; obtain ⟨⟨-, g1, g2, -⟩, g3⟩ := h'.request
      dsimp only at g1 g2 g3
      rw [q1] at g1 g2 g3
      cases e1 : s'.ask; cases e2 : r.ask; simp_all
    have pl : s'.ch.place = r.π.place := by
      rw [h.pairs.2.1]; exact (congrArg (·.place) h'.channel.2.2.1.1).trans (congrArg (·.place) h.channel.2.2.1.1).symm
    refine cut_plain d _ _ _ ?_ (by omega)
    rw [q0 (by omega), da, dr, same, rd, pl, h'.channel.2.2.2.1, h.channel.2.2.2.1, same]
  have r9 : 9 ≤ r.round := by omega
  have r18 : r.round < 18 := by omega
  obtain ⟨hc, hp, -, ps, first⟩ := h.channel
  have t0 : r.ch.task = none := by by_contra t; have := first t; omega
  have ab (l) : r.ch.absorb calls l = { r.ch with dg := l.digest calls r.ch.dg } := by simp only [Chan.absorb, t0]
  have mine : r.π.place ∈ r.ch.parties.places .signers := by rw [ps]; simp [Parties.places, Ask.indices, lt]
  have keyed : ∀ key, r.key = some key → ∃ d, DrawsIs d key := fun key e => by
    obtain ⟨-, b⟩ | ⟨u, v, -, b, g⟩ := rel_cases h.coins.2.2.2 <;> rw [e] at b <;> cases b; exact ⟨_, g⟩
  have owned' : ∀ o, r.mine = some o → ∃ m, Keys.OwnIs m o := fun o e => by
    obtain ⟨-, b⟩ | ⟨u, v, -, b, g⟩ := rel_cases h.share.2.2.1 <;> rw [e] at b <;> cases b; exact ⟨_, g⟩
  have close {head : Bytes} {g : ℕ → Bytes} {n} (l : head.length = n + ∑ k ∈ range (d.ask.N - 1), d.part r.π.place (partner r.π.place k))
      (w : ∀ k < r.ask.N - 1, Whole (r.round + 1) r.π.place (partner r.π.place k) (g k)) : Cut d r.π.place n (head ++ (List.range (r.ask.N - 1)).flatMap g) :=
    da ▸ cut_of d _ n head g l (by rw [da, dr]; exact w)
  have links {ch u before S z} (r11 : 11 ≤ r.round) (sid : ch.sid = r.ch.sid) (one : r.round = 11 → ch = r.ch)
      (e : (({ r with ch := ch, samples := u } : Run ε ω).onLinks calls En G K before (bytes y.val) S).run = some (.ok z)) :
      Cut d r.π.place (len ((Shape.fields d.ask En d.round).flatMap (·.sent r.ch.parties r.π.place))) z.1 := by
    have who := h.ends.2.2.1 ⟨r11, by omega⟩
    rw [others_eq lt, List.map_map] at who
    have ends (j) (x) (hx : r.ends[j]? = some x) : (∃ p, EndIs p x) ∧ x.own = r.π.place ∧ x.partner = partner r.π.place j := by
      obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.1 hx
      have := List.getElem_of_eq who (i := j) (by simpa using lj)
      simp only [List.getElem_map, List.getElem_range, Function.comp, Prod.mk.injEq] at this
      exact ⟨⟨_, h.ends.1.get (h.ends.1.length_eq ▸ lj) lj⟩, this⟩
    have tail {t : Run ε ω} {out x z} (m : Lite r 0 t) (e : (do
          let (out, r) ← t.each out fun r k => r.answer G K k (show List Bytes from x)[k]!
          pure (if r.round < 18 then (out, r) else { r with ends := [], samples := [] }.send calls En 19 [r.rnds.getD 0 []]) : Go _).run = some (.ok z)) :
        ∃ g : ℕ → Bytes, z.1 = out ++ (List.range (r.ask.N - 1)).flatMap g ∧ ∀ k < r.ask.N - 1, Whole (r.round + 1) r.π.place (partner r.π.place k) (g k) := by
      obtain ⟨⟨o, v⟩, e1, e⟩ := go_ok e
      obtain ⟨i, g, eg, w⟩ := each_whole (round := r.round + 1) (Lite r) (fun k s z hk i e => by
        rw [m.same.1]; exact i.answer (m.same.2.2 ▸ hk) ⟨r11, r18⟩ e) m e1
      cases e
      rw [m.same.2.2] at eg w; rw [m.same.1] at w
      exact ⟨g, by rw [if_pos (by rw [i.same.2.1]; exact r18)]; exact eg, w⟩
    unfold Run.onLinks at e
    dsimp only at e
    split at e
    swap
    · cases e
    next x _ =>
    split at e
    · next r11 =>
      obtain rfl := one r11
      obtain ⟨⟨out, t⟩, e1, e⟩ := go_ok e
      unfold Run.list at e1
      obtain ⟨sh, e2, e1⟩ := go_ok e1
      obtain ⟨key, e3, e1⟩ := go_ok e1
      obtain ⟨row, e4, e1⟩ := go_ok e1
      obtain ⟨vs, e5, e1⟩ := go_ok e1
      obtain ⟨⟨o, li⟩, e6, e1⟩ := go_ok e1
      cases e1
      obtain ⟨dr', hd⟩ := keyed key (owed_to e3)
      have l0 : r.share.length = 143360 := h.share.2.1 (by omega)
      have ls : sh.length = 143360 := by
        have hv := tested_of e2
        unfold GlazeLasting.Setup.dealt at hv
        split at hv <;> cases hv
        rw [addAt_length, l0]
      obtain ⟨-, b⟩ | ⟨R, _, -, b, hR⟩ := rel_cases h.kept.2 <;> rw [(owed_to e4 : r.row = _)] at b <;> cases b
      obtain ⟨⟨_, s2⟩, -, g2⟩ := spec_imp_exists (Share.Laws.dealt _ (Slice.from (y.val.take (r.ask.summed 11 r.π.place)) (by simp)) hs h.share.1 l0)
      rw [Slice.from_val, bytes_take, tested_of e2] at g2
      have V := Keys.Laws.values (K := K) c.channel.digest (Slice.from (s2.val.take 8192) (by simp)) h.pairs.1.1 hd (by rw [Slice.from_val]; exact g2.2.take _) (by simp [ls]) hR
      rw [show bytes c.channel.digest.val = r.ch.dg from hc.dg, drawn_of e5] at V
      obtain ⟨v, -, hv⟩ := spec_imp_exists V
      have O := Keys.Laws.own (K := K) c.channel.sid c.pairs.place v hs hd hv.1 hv.2
      rw [show bytes c.channel.sid.val = r.ch.sid from hc.sid, show c.pairs.place.val = r.π.place by rw [h.pairs.1.1.1], drawn_of e6] at O
      obtain ⟨mm, -, hm, -, e2'⟩ := spec_imp_exists O
      obtain ⟨g, eg, w⟩ := tail (t := { r with ch := r.ch.sent, waiting := ⟨Shape.fields r.ask En 12, [li]⟩, share := sh, mine := some o, samples := u })
        (out := r.ch.message calls ⟨Shape.fields r.ask En 12, [li]⟩) ⟨⟨rfl, rfl, rfl⟩, keyed, fun _ q => by cases q; exact ⟨_, hm⟩, ⟨_, hc.sid⟩, ⟨⟨_, hs⟩, lt⟩, fun j _ => ends j⟩ e
      rw [eg]
      refine close ?_ w
      rw [no_sums d _ (by omega), da, dr, r11, h.pairs.2.1]
      exact message_length hp (.cons (fun _ _ => by simp [plain, Field.sent, Field.entryOf, ← h.pairs.2.1, mine, show li.length = 151830 from e2']) .nil)
    · next n11 =>
      obtain ⟨g, eg, w⟩ := tail (t := { r with ch := ch, samples := u }) ⟨⟨rfl, rfl, rfl⟩, keyed, owned', ⟨_, hc.sid.trans sid.symm⟩, ⟨⟨_, hs⟩, lt⟩, fun j _ => ends j⟩ e
      rw [eg]
      exact close (by rw [no_sums d _ (by omega), dr, no_fields _ _ (by omega)]; rfl) w
  unfold Run.take at e
  dsimp only at e
  generalize len ((Shape.fields r.ask En r.round).flatMap (·.common r.ch.parties)) + _ = cut at e
  generalize spans r.ask r.round r.π.place (bytes y.val) _ = sp at e
  rcases sp with _ | ⟨S, last⟩
  · cases e
  obtain ⟨_, -, e⟩ := go_ok e
  by_cases mid : 11 ≤ r.round ∧ r.round < 19 ∧ r.round ≠ 12
  · rw [if_pos mid] at e
    obtain ⟨z, ez, rfl⟩ := sent_of e; replace e := ez; exact links (ch := r.ch) (u := r.samples) mid.1 rfl (fun _ => rfl) e
  rw [if_neg mid] at e
  obtain ⟨⟨l, ch⟩, got, e⟩ := go_ok e
  obtain rfl := heard got
  rw [ab] at e
  dsimp only at e
  rw [if_neg (by omega)] at e
  by_cases c9 : r.round = 9
  · rw [if_pos c9] at e
    obtain ⟨z, ez, rfl⟩ := sent_of e; replace e := ez
    unfold Run.handOver at e
    obtain ⟨a, b⟩ | ⟨k, Kp, -, b, hk⟩ := rel_cases h.kept.1
    · rw [b, owed_none] at e; cases e
    rw [owed_of b] at e
    obtain ⟨key, -, e⟩ := go_ok e
    obtain ⟨⟨u, rest⟩, e1, e⟩ := go_ok e
    obtain ⟨⟨v, ws⟩, e2, e⟩ := go_ok e
    cases e
    have l1 := handOver_exact lt hk.2.2.2.2 (drawn_of e1)
    have l2 := (lift_length (drawn_of e2)).1
    have l3 := h.tosses.2.2.2.2 (by omega)
    rw [hk.2.1] at l2
    dsimp only at l1 l2
    have p (g : Prop) : 10 ≠ proves g := by unfold proves; split <;> omega
    have := close (head := (Run.send calls En { r with ch := { r.ch with dg := l.digest calls r.ch.dg }, kept := none, rest := rest, w := ws, row := some Kp.row, commitments := [] } 10 [v, r.commitments]).1 ++ u)
      (g := fun _ => []) (n := len ((Shape.fields d.ask En d.round).flatMap (·.sent r.ch.parties r.π.place))) ?_ fun k _ => by simp [Whole, c9, Shape.linked, Shape.turn, p]
    · rwa [show (List.range (r.ask.N - 1)).flatMap (fun _ => ([] : Bytes)) = [] by simp, List.append_nil] at this
    simp only [Desk.part, dr, c9, da, Ask.summed, Run.send, List.length_append, l1, show Shape.fields r.ask En (9 + 1) = [.values 143360, commitments 2 .signers .signers] from rfl]
    simp [Chan.message, Field.values, commitments, plain, Field.sent, Field.entryOf, ← h.pairs.2.1, mine, l2, l3, len, Form.len, Form.mod, Form.bytes, bitsOf_P]
  rw [if_neg c9] at e
  by_cases c10 : r.round = 10
  swap
  · rw [if_neg c10, if_pos (by omega)] at e
    obtain ⟨z, ez, rfl⟩ := sent_of e; replace e := ez
    exact links (ch := { r.ch with dg := l.digest calls r.ch.dg }) (by omega) rfl (by omega) e
  rw [if_pos c10] at e
  obtain ⟨z, ez, rfl⟩ := sent_of e; replace e := ez
  unfold Run.deal at e
  obtain ⟨_, -, e⟩ := go_ok e
  obtain ⟨⟨out, sh⟩, e1, e⟩ := go_ok e
  obtain ⟨key, -, e⟩ := go_ok e
  obtain ⟨ends, e2, e⟩ := go_ok e
  have lx := deal_exact lt (drawn_of e1)
  have : Inhabited End := ⟨.start [] 0 0 [] []⟩
  have got := mapM_get (drawn_of e2)
  have p (g : Prop) : 11 ≠ proves g := by unfold proves; split <;> omega
  have one (k) (t : Run ε ω) (z) (hk : k < r.ask.N - 1) (i : t.π = r.π ∧ ∀ j, k ≤ j → t.ends[j]? = ends[j]?) (e : (t.toward G K k 11 []).run = some (.ok z)) :
      Whole 11 r.π.place (partner r.π.place k) z.1 ∧ z.2.π = r.π ∧ ∀ j, k + 1 ≤ j → z.2.ends[j]? = ends[j]? := by
    obtain ⟨i1, i2⟩ := i
    have := toward_whole e fun key' x _ ex o eo => ⟨?_, fun q => absurd q (p _)⟩
    · exact ⟨i1 ▸ this.1, by rw [this.2.1]; exact i1, fun j hj => (this.2.2 j (by omega)).trans (i2 j (by omega))⟩
    dsimp only at got
    have lo : (r.ask.others r.π.place).length = r.ask.N - 1 := others_length lt
    obtain ⟨v, -, ev⟩ := Option.map_eq_some_iff.1 (got.2 k (by omega))
    rw [i2 k le_rfl] at ex
    rw [List.getElem!_eq_getElem?_getD, ex, Option.getD_some, List.getElem_of_eq (others_eq lt), List.getElem_map, List.getElem_range] at ev
    subst ev
    rw [i1]
    unfold Transfers.End.turn at eo
    by_cases gr : Grows r.π.place (partner r.π.place k) <;>
      simp only [Transfers.End.start, Transfers.End.step, gr, need, Bind.bind, Except.bind, Pure.pure, Except.pure, GlazeLasting.Setup.due] at eo <;>
      simp [Shape.turn, gr] at eo ⊢
    · exact eo
    · split at eo <;> cases eo
      next q => split_ifs at q <;> cases q; simp [GlazeLasting.Setup.packMod_length]
  obtain ⟨-, g, eg, w⟩ := each_whole (round := 11) (fun k t => t.π = r.π ∧ ∀ j, k ≤ j → t.ends[j]? = ends[j]?) (r := _) (by exact one) (by exact ⟨rfl, fun _ _ => rfl⟩) e
  dsimp only at eg w
  rw [eg]
  refine close ?_ (c10 ▸ w)
  rw [dr, c10, no_fields _ _ (by omega), show out.length = _ from lx, (h.lifted.2.2 c10).2]
  simp [Desk.part, dr, c10, da, len]

end Refine.GlazeSamples.Setup.Meets
