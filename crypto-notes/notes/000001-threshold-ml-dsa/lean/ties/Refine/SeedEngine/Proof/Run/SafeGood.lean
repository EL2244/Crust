import Refine.SeedEngine.Proof.Run.SafeReply
/-! # The invariant of a run, and the needs that it meets -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Safe
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {me : ℕ} {m m' : Mem}

/-- The state of the link after d replies and c tests. -/
structure Links (P : Plan) (me : ℕ) (o : Option Linked) (d c : ℕ) : Prop where
  there : o.isSome = P.link.isSome
  early : ∀ y ∈ o, ∀ l ∈ P.link, d ≤ l.after.val → y.weights = []
  weights : ∀ y ∈ o, ∀ l ∈ P.link, l.after.val + 1 ≤ d → y.weights.length = P.ties.val.length
  before : ∀ y ∈ o, ∀ l ∈ P.link, c ≤ l.after.val + 3 → y.coin = none
  coin : (preparers P).testBit me → ∀ y ∈ o, ∀ l ∈ P.link, c = l.after.val + 4 → y.coin.isSome
  complete : (preparers P).testBit me → ∀ y ∈ o, ∀ l ∈ P.link, l.after.val + 2 ≤ c → Complete P y
/-- The claims and coins after d replies and c tests. -/
structure Checks (P : Plan) (me : ℕ) (n : ℕ) (coins : Bool) (d c : ℕ) : Prop where
  some : n ≠ 0 → (preparers P).testBit me ∧ P.weighed.val < c
  all : (preparers P).testBit me → P.weighed.val < c → n = P.folds.val.length
  coins : 1 ≤ d → coins
/-- What holds in all states. -/
def Core (x : Party) : Prop := RunOk x.plan ∧ FlowOk x.plan ∧ x.me ∈ allTargets x.plan ∧ x.done ≤ rounds x.plan
/-- What holds between the steps of a round, after c tests. -/
def At (x : Party) (c : ℕ) : Prop := Mems x.plan x.me x.mem x.done c c c ∧ Waits x.plan x.me x.mem x.waiting c ∧ Known x.plan x.me x.mem ∧
  Links x.plan x.me x.link x.done c ∧ Checks x.plan x.me x.claims.length x.coins.isSome x.done c
/-- What the caller may read up to the end. -/
structure Lasts (P : Plan) (me : ℕ) (m : Mem) (d : ℕ) : Prop where
  points : (preparers P).testBit me → ∀ w < P.own_wires.val, Free P w → Due P 0 d w →
    (node P w).ring ≠ .Bit ∨ (node P w).output = true → (m.points w).There
  values : ∀ w < P.own_wires.val, Free P w → IsDrawn P w → Knows P w me → (m.values w).There
  publics : ∀ p < P.steps.val.length, (step P p).round.val ≤ d → Stored (step P p) → ∀ u ∈ (step P p).public, (m.publics u.val).There
  known : Known P me m
/-- The invariant. -/
def Good (x : Party) : Prop := Core x ∧ match x.stage with
  | .Joined => x.done = 0 ∧ x.waiting = (List.range (rounds x.plan + 1)).map (waitsAt x.plan) ∧ x.link = none ∧ x.claims = [] ∧
      Bits x.plan x.mem ∧ Known x.plan x.me x.mem ∧ x.mem.stars = []
  | .Ready => At x x.done
  | .Sent => x.done < rounds x.plan ∧ At x (x.done + 1)
  | .Verdict | .Passed => Lasts x.plan x.me x.mem x.done
  | .Prepared => False
  | .Stopped => True
theorem good_stop {x : Party} (h : Core x) : Good x.stop := ⟨h, trivial⟩
theorem good_ends {α : Type} {e : Except Abort α} {x : Party} (h : Core x) (g : ∀ u, e = .ok u → Good x) : Good (Party.ends (e, x)).2 := by
  cases e with
  | ok u => exact g u rfl
  | error _ => exact good_stop h

theorem Mems.lasts {d c e s : ℕ} (h : Mems P me m d c e s) (k : Known P me m) (he : e ≤ Usize.max) : Lasts P me m d := by
  refine ⟨fun t w _ f du r => h.points t w f (du.imp_left fun t => by omega) (he.trans ?_),
    fun w _ f du kn => h.values w f (.inr (.inr du)) kn, h.publics, k⟩
  have := read_own f.1
  rwa [if_neg (by rintro ⟨a, b⟩; rcases r with r | r <;> simp_all)] at this
theorem Lasts.more {d : ℕ} (h : Lasts P me m d) (g : More m m') (k : Known P me m') : Lasts P me m' d :=
  ⟨fun t w a b c r => g.points w (h.points t w a b c r), fun w a b c r => g.values w (h.values w a b c r),
    fun p a b c u hu => g.publics _ (h.publics p a b c u hu), k⟩

/-! ## Facts on plans -/
theorem link_ok (h : RunOk P) {l : Link} (hl : l ∈ P.link) : LinkOk P := by
  have := h.link; rw [if_pos (by rw [show P.link = some l from hl]; rfl)] at this; exact this.1
theorem dealer_link {d : Dealer} (hd : d ∈ dealers P) : ∃ l, l ∈ P.link := by
  cases e : P.link with
  | none => simp [dealers, e] at hd
  | some l => exact ⟨l, rfl⟩
/-- The reply of a place that is no kept place or input of bits is there after its round. -/
theorem Mems.reply {d c e s p : ℕ} (h : Mems P me m d c e s) (hp : Framed P) {kind ring n} (i : IsPlace P p kind ring n)
    (hk : ∀ t, kind ≠ .Loose t) (hr : ring ≠ .Bit) (t : (step P p).round.val ≤ d) : (replyAt P m p).There := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S⟩ := hp.steps p i.1
  have : (step P p).public.isSome := by
    revert S; rw [i.2.1]
    cases kind <;> intro S
    · obtain ⟨-, -, -, a, o, u, -, -, h, -⟩ := S; simp [h]
    · exact S.2.2.2.2.2.2
    · obtain ⟨⟨a, o, u, -, -, h, -⟩, -⟩ := S; simp [h]
    · exact S.1.2.2
    · exact absurd rfl (hk _)
    · exact S.2.2.2.2
    · exact S.2.2.1.2.2
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 this
  simpa [replyAt, hu] using h.publics p i.1 t (fun c => hr (i.2.2.1 ▸ c.1)) u hu
theorem input_wires (hp : Framed P) {p j ring n} (i : IsPlace P p (.Input j) ring n) : ∃ a o, (step P p).mask = some a ∧ (step P p).out = some o := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S⟩ := hp.steps p i.1
  rw [i.2.1] at S
  obtain ⟨-, -, -, a, o, u, h1, h2, -⟩ := S
  exact ⟨a, o, h1, h2⟩
theorem due_of {w r c d : ℕ} (h : StandsBy P w r) (t : r < c) : Due P c d w := .inl (h.2.1.trans_lt t)
theorem source_drawn {w u} (h : DrawnFrom P w u) : IsDrawn P w := let ⟨G, a, e, _⟩ := h; ⟨G, a, e⟩
/-- The wire of a place of whole values or residues is there after its round. -/
theorem Mems.out {d c e s p : ℕ} (h : Mems P me m d c e s) (hp : Framed P) (t : (preparers P).testBit me) (he : e ≤ Usize.max)
    (hp' : p < P.steps.val.length) (hr : (step P p).ring ≠ .Bit) (hd : (step P p).round.val ≤ d) {o : Wire} (ho : o ∈ (step P p).out) :
    (m.points o.val).There := by
  have S := hp.steps p hp'
  obtain ⟨-, -, sh, re⟩ := out_facts S ho
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hout, -⟩ := S
  have w := hout o ho
  exact h.points t _ (free_of_shown hp w.1 sh) (.inr (.inl ⟨sh, re ▸ hd⟩))
    (he.trans (read_other w.1 (w.2.1 ▸ hr)))

/-! ## The needs of the link -/
theorem tie_not_bit (a : ℕ) : tieRing a ≠ .Bit := by unfold tieRing; split <;> simp
section
variable {d c e s : ℕ} (h : Mems P me m d c e s) (R : RunOk P) (F : FlowOk P) {l : Link} (hl : l ∈ P.link)
include h R F hl
theorem Mems.weigh (t : l.after.val + 1 ≤ d) : (replyAt P m (coinPlace P 0)).There :=
  h.reply R.plain ((link_ok R hl).link.2 0 (by omega)) (by simp) (by simp) (by rw [(F.link l hl).2.1]; exact t)
omit R in
theorem Mems.sums (t : l.after.val < c) : SumsNeeds P me m := by
  intro D hD e w hw
  obtain ⟨a, n, -⟩ := (F.link l hl).2.2.2.2 D hD
  rcases List.mem_append.1 hw with hw | hw
  · exact h.values _ (free_of (a w hw).1) (.inr (.inr (source_drawn (a w hw).2))) (e ▸ dealer_knows F hD _ (by simp [hw]))
  · exact h.values _ (free_of (n w hw)) (due_of (n w hw) t) (e ▸ dealer_knows F hD _ (by simp [leafWires, hw]))
theorem Mems.prove (t : l.after.val + 2 < c) (t' : d = l.after.val + 3) :
    (replyAt P m (coinPlace P 1)).There ∧ Own P me m fun d => listMask P d :: leafWires P d := by
  have L := link_ok R hl
  refine ⟨h.reply R.plain (L.link.2 1 (by omega)) (by simp) (by simp) (by rw [(F.link l hl).2.2.1]; omega), fun D hD e w hw => ?_⟩
  obtain ⟨-, -, n, -, -, r⟩ := (F.link l hl).2.2.2.2 D hD
  rcases List.mem_cons.1 hw with rfl | hw
  · obtain ⟨a, o, ha, -⟩ := input_wires R.plain (L.dealers D hD).list
    have k := dealer_knows F hD (listMask P D) (by simp)
    simp only [listMask, ha, Option.elim] at k ⊢
    exact (h.masks _ (L.dealers D hD).list.1 a ha (by omega) (.inl ((mask_kind R.plain (L.dealers D hD).list.1 ha).2.resolve_right fun t => by
      rw [(L.dealers D hD).list.2.2.1] at t; cases t.2))).2 (e ▸ k)
  · exact h.values _ (free_of (n w hw)) (due_of (n w hw) t) (e ▸ dealer_knows F hD _ (by simp [hw]))
theorem Mems.rows (W : Words64) (p : (preparers P).testBit me) (t : l.after.val + 2 < c) (t' : l.after.val + 4 ≤ d)
    (he : e ≤ l.after.val + 4) : ∀ D ∈ dealers P, (replyAt P m D.list.val).There ∧ 
      (∀ u ∈ D.sums.val, (replyAt P m u.gaps.val).There) ∧ ∀ w ∈ listWire P D :: leafWires P D, (m.points w).There := by
  intro D hD
  have L := link_ok R hl
  have O := L.dealers D hD
  obtain ⟨-, -, n, -, r', r⟩ := (F.link l hl).2.2.2.2 D hD
  refine ⟨h.reply R.plain O.list (by simp) (by simp) (by omega), 
    fun u hu => h.reply R.plain (O.sums u hu).2.1 (by simp) (by simp [tie_not_bit]) (by rw [r' u hu]; omega), fun w hw => ?_⟩
  rcases List.mem_cons.1 hw with rfl | hw
  · obtain ⟨a, o, -, ho⟩ := input_wires R.plain O.list
    have := (F.link l hl).1; have := F.weighed.2; have := rounds_lt W R.plain
    simpa only [listWire, ho, Option.elim] using h.out R.plain p (by omega) O.list.1 (by rw [O.list.2.2.1]; simp) (by omega) ho
  · exact h.points p _ (free_of (n w hw)) (due_of (n w hw) t) (he.trans (read_leaf L hl hD hw))
theorem Mems.gap (p : (preparers P).testBit me) (t : l.after.val < c) (t' : l.after.val + 2 ≤ d) (he : e ≤ Usize.max) :
    (∀ D ∈ dealers P, ∀ u ∈ D.sums.val, (m.points u.nu.val).There ∧ (replyAt P m u.gaps.val).There) ∧
      ∀ i < P.ties.val.length, ∀ w ∈ sides P i, (m.points w).There := by
  have L := link_ok R hl
  refine ⟨fun D hD u hu => ?_, fun i hi w hw => ?_⟩
  · have O := (L.dealers D hD).sums u hu
    obtain ⟨a, -, -, -, r', -⟩ := (F.link l hl).2.2.2.2 D hD
    obtain ⟨a, b⟩ := a _ (List.mem_map_of_mem hu)
    exact ⟨h.points p _ (free_of a) (.inr (.inr (source_drawn b))) (he.trans (read_other a.1 (O.1.2.1 ▸ tie_not_bit _))),
      h.reply R.plain O.2.1 (by simp) (by simp [tie_not_bit]) (by rw [r' u hu]; omega)⟩
  · have a := (F.link l hl).2.2.2.1 i hi w hw
    exact h.points p _ (free_of a) (due_of a t) (he.trans (read_other a.1 (((L.ties i hi).2 w hw).2 ▸ tie_not_bit _)))
end

/-! ## The needs of the check -/
theorem star_wires {ring c a b} (h : StarOk P ring c a b) : ∀ w ∈ [a, b], w < P.nodes.val.length ∧ (node P w).ring = ring ∧ ring ≠ .Bit := by
  obtain ⟨p, s, ⟨⟨n, r⟩, -, x⟩ | ⟨r | r, -, -, x⟩⟩ := h <;> simp [s.1, s.2.1, x.1, x.2.1, r]
theorem read_form {L : Line} (h : L ∈ P.lines.val) {ring c} (hs : ∀ a ∈ L.form.star, StarOk P ring c a.1.val a.2.val) {w : ℕ}
    (hw : w ∈ reads L.form ++ nats (beside L)) : P.weighed.val ≤ lastRead P w := by
  rw [reads, List.append_assoc] at hw
  rcases List.mem_append.1 hw with t | t
  · exact read_line h (List.mem_append_left _ t)
  rcases List.mem_append.1 t with t | t
  · obtain ⟨a, ha, t⟩ := List.mem_flatMap.1 t
    obtain ⟨a, b, c⟩ := star_wires (hs a (by simpa using ha)) w t
    exact le_trans (by scalar_tac) (read_other a (b ▸ c))
  · exact read_line h (List.mem_append_right _ t)
/-- The rules on a check ring. -/
theorem folds_facts (R : RunOk P) {f : Folds} (hf : f ∈ P.folds.val) : f.ring ≠ .Bit ∧
    (∀ i ∈ Check.order f, i < P.lines.val.length ∧
      ∀ a ∈ (line P i).form.star, StarOk P (line P i).ring (line P i).count.val a.1.val a.2.val) ∧
    (∀ w, Check.Factor P f w → (node P w).ring = .Bit → f = P.folds.val[0]!) ∧ f.levels.val.length = f.blocks.val.length ∧
    (∀ l < f.blocks.val.length, IsPlace P (nats f.levels.val)[l]! .Kept f.ring (2 * Check.blocks f l - 2) ∧
      (step P (nats f.levels.val)[l]!).round.val = P.weighed.val + 1 + l) ∧ (f.last = none → f.blocks.val = []) ∧
    ∀ a ∈ f.last, (node P a.1.val).ring = f.ring ∧ IsPlace P a.2.val .Open f.ring 1 ∧
      P.weighed.val + f.blocks.val.length < (step P a.2.val).round.val := by
  have hr : CheckRing f.ring := R.plain.rings_whole (List.mem_map.2 ⟨f, hf, rfl⟩)
  have star {T : Type} [CommRing T] {C : Check.Checks T} {i} (L : Check.RowOk C P (line P i)) :
      ∀ a ∈ (line P i).form.star, StarOk P (line P i).ring (line P i).count.val a.1.val a.2.val := by
    unfold Check.RowOk at L
    split at L
    · exact L.2.2.1.1
    · rw [L.2.2.2.1]; simp
  have factor {T : Type} [CommRing T] {C : Check.Checks T} {i} (L : Check.RowOk C P (line P i)) {p} (hp : p ∈ (line P i).form.products.val) {w}
      (hw : w = p.1.val ∨ w = p.2.val) : (node P w).ring = (line P i).ring := by
    unfold Check.RowOk at L
    split at L
    · refine (L.2.2.1.2.2 w ?_).2.1
      exact List.mem_append.2 (.inl (List.mem_flatMap.2 ⟨p, hp, by rcases hw with rfl | rfl <;> simp⟩))
    · rw [L.2.2.1] at hp; cases hp
  have key {T : Type} [CommRing T] (C : Check.Checks T) (O : Check.FoldsOk C P f) (e : C.whole = f.ring) :
      (∀ i ∈ Check.order f, i < P.lines.val.length ∧
        ∀ a ∈ (line P i).form.star, StarOk P (line P i).ring (line P i).count.val a.1.val a.2.val) ∧
      (∀ w, Check.Factor P f w → (node P w).ring = C.small) ∧
      f.levels.val.length = f.blocks.val.length ∧
      (∀ l < f.blocks.val.length, IsPlace P (nats f.levels.val)[l]! .Kept f.ring (2 * Check.blocks f l - 2) ∧
        (step P (nats f.levels.val)[l]!).round.val = P.weighed.val + 1 + l) ∧ (f.last = none → f.blocks.val = []) ∧
      ∀ a ∈ f.last, (node P a.1.val).ring = f.ring ∧ IsPlace P a.2.val .Open f.ring 1 ∧
        P.weighed.val + f.blocks.val.length < (step P a.2.val).round.val := by
    have we := O.levels.2.1 R.batch
    refine ⟨fun i hi => ⟨?_, star (O.lines i hi).2.2⟩, fun w ⟨i, hi, p, hp, hw⟩ => ?_, O.levels.1, fun l hl => ?_, fun n => ?_, fun a ha => ?_⟩
    · rw [Check.order, (O.all R.batch).1, (O.all R.batch).2] at hi
      rcases List.mem_append.1 hi with hi | hi <;> exact List.mem_range.1 (List.mem_filter.1 hi).1
    · have L := O.lines i (List.mem_append.2 (.inl hi))
      rw [(O.all R.batch).1] at hi
      exact (factor L.2.2 hp hw).trans (by simpa using (List.mem_filter.1 hi).2)
    · obtain ⟨⟨a, b, c, d, -⟩, r⟩ := O.levels.2.2 l hl
      exact ⟨⟨a, b, e ▸ c, d⟩, we ▸ r⟩
    · have := O.last; rwa [n] at this
    · have := O.last
      rw [show f.last = some a from ha] at this
      obtain ⟨-, w, ⟨a, b, c, d, -⟩, r⟩ := this
      exact ⟨e ▸ w.2.1, ⟨a, b, e ▸ c, d⟩, we ▸ r⟩
  have O := R.check.2 f (List.mem_append_left _ hf)
  rcases hr with r | r | ⟨n, r, -⟩ | r | r | r <;> simp only [r] at O
  · obtain ⟨a, -, c⟩ := key Check.checkK O r.symm
    refine ⟨by simp [r], a, fun _ _ _ => ?_, c⟩
    obtain ⟨n, -, -, s⟩ := R.plain.rings.2
    revert s hf
    generalize P.folds.val = l
    intro hf s
    cases l with
    | nil => cases hf
    | cons g t =>
      rcases List.mem_cons.1 hf with rfl | ht
      · rfl
      have m : Ring.K ∈ t.map (·.ring) := List.mem_map.2 ⟨f, ht, r⟩
      have := (List.Sublist.tail s).subset m
      simp at this
  · obtain ⟨a, b, c⟩ := key Check.checkF O r.symm
    exact ⟨by simp [r], a, fun w t e => (by rw [b w t] at e; cases e), c⟩
  · have wh : (Check.Wide.checkL n.val).whole = f.ring := by
      obtain ⟨n', -, a, s⟩ := R.plain.rings.2
      obtain rfl : n = n' := by simpa [r] using s.subset (List.mem_map.2 ⟨f, hf, rfl⟩)
      rw [r]; exact congrArg Ring.L (by injection zRing_self n (by omega))
    refine ⟨by simp [r], fun i hi => ⟨?_, star (O.lines i hi).2.2⟩, fun w ⟨i, hi, p, hp, hw⟩ e => ?_, O.levels.1, fun l hl => ?_, fun e => ?_,
      fun a ha => ?_⟩
    · rw [Check.order, O.small.1, O.small.2.2.1] at hi
      exact List.mem_range.1 (List.mem_filter.1 ((List.mem_append.1 hi).resolve_right (by simp [nats]))).1
    · have := factor (O.lines i (List.mem_append.2 (.inl hi))).2.2 hp hw
      rw [O.small.1] at hi
      obtain ⟨k, hk⟩ : ∃ k, (line P i).ring = .Z k := by simpa using (List.mem_filter.1 hi).2
      rw [e, hk] at this; cases this
    · obtain ⟨⟨a, b, c, d, -⟩, r⟩ := O.levels.2.2 l hl
      exact ⟨⟨a, b, wh ▸ c, d⟩, r⟩
    · have := O.ring.last; rwa [e] at this
    · obtain ⟨w, ⟨a, b, c, d, -⟩, r⟩ := O.last a ha
      exact ⟨w.2.1, ⟨a, b, wh ▸ c, d⟩, r⟩
  · obtain ⟨a, b, c⟩ := key Check.checkSix O.1 r.symm
    exact ⟨by simp [r], a, fun w t e => (by rw [b w t] at e; cases e), c⟩
  · obtain ⟨a, b, c⟩ := key Check.checkP O r.symm
    exact ⟨by simp [r], a, fun w t e => (by rw [b w t] at e; cases e), c⟩
  · obtain ⟨a, b, c⟩ := key Check.checkLarge O.1 r.symm
    exact ⟨by simp [r], a, fun w t e => (by rw [b w t] at e; cases e), c⟩
section
variable {d c e s : ℕ} (h : Mems P me m d c e s) (R : RunOk P) (F : FlowOk P) (p : (preparers P).testBit me) {f : Folds}
  (hf : f ∈ P.folds.val)
include h R F p hf
theorem Mems.groups {l : ℕ} (t : P.weighed.val < c) (he : e ≤ P.weighed.val + l + 1) (hm : e ≤ Usize.max) : Check.GroupsThere P f m l := by
  intro wa w fa
  obtain ⟨-, a, b, -⟩ := folds_facts R hf
  have ⟨i, hi, q, hq, hw⟩ := fa
  have L := line_mem (a i (List.mem_append.2 (.inl hi))).1
  have sb := (F.lines _ L).1 w (List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_flatMap.2
    ⟨q, hq, by rcases hw with rfl | rfl <;> simp⟩)))))))
  refine h.points p w (free_of sb) (due_of sb t) ?_
  by_cases r : (node P w).ring = .Bit
  · have := read_product L hq hw
    rw [← b w fa r, if_neg wa.1] at this
    rcases wa.2 with rfl | ⟨rfl, s⟩
    · omega
    · rw [s] at this; simp at this; omega
  · exact hm.trans (read_other sb.1 r)
omit F in
theorem Mems.kept {l : ℕ} (hl : l < f.levels.val.length) (t : P.weighed.val + 1 + l ≤ d) (hm : e ≤ Usize.max) : Check.KeptThere P f m l := by
  obtain ⟨r, -, -, n, b, -⟩ := folds_facts R hf
  obtain ⟨i, ro⟩ := b l (n ▸ hl)
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, S⟩ := R.plain.steps _ i.1
  rw [i.2.1] at S
  obtain ⟨⟨a, o, u, -, ho, -⟩, -⟩ := S
  simpa only [Check.KeptThere, Check.keptAt, ho, Option.elim] using
    h.out R.plain p hm i.1 (i.2.2.1 ▸ r) (ro ▸ t) ho
theorem Mems.lines (t : P.weighed.val < c) (t' : P.weighed.val ≤ d) (he : e ≤ P.weighed.val) : Check.RowsThere P f m := by
  obtain ⟨r, a, -, -, -, -, b⟩ := folds_facts R hf
  have all (i) (hi) (w) (hw) := h.points p w (free_of ((F.lines _ (line_mem (a i hi).1)).1 w hw))
    (due_of ((F.lines _ (line_mem (a i hi).1)).1 w hw) t) (he.trans (read_form (line_mem (a i hi).1) (a i hi).2 hw))
  have near (i) (hi) (x) (hx : x ∈ beside (line P i)) := all i hi _ (List.mem_append_right _ (List.mem_map_of_mem hx))
  refine ⟨fun i hi => ?_, fun x hx => ?_, fun i hi y hy x hx e => ?_, fun i hi => ⟨fun x hx => near i hi x (by simp [hx]), fun d hd => ?_⟩⟩
  rotate_right
  · have hd : (line P i).dot = some d := hd
    exact ⟨near i hi _ (by simp [hd]), near i hi _ (by simp [hd])⟩
  rotate_right
  · obtain ⟨n, c, ⟨q, s1, s2⟩, -, ey⟩ := h.stars y hy
    obtain ⟨q', t1, t2⟩ := (a i hi).2 x hx
    rw [e] at s1 s2 ey
    dsimp only at s1 s2 ey
    have r : (line P i).ring = .Z n := t1.2.1.symm.trans s1.2.1
    have pos := (R.plain.nodes _ s1.1).2.1
    obtain rfl : q = q' := Nat.eq_of_mul_eq_mul_left (show 0 < 256 by decide) (s1.2.2.symm.trans t1.2.2)
    obtain ⟨-, -, s2⟩ := s2.resolve_right (by simp)
    obtain ⟨-, -, t2⟩ := t2.resolve_right (by simp [r])
    rw [ey, r, Nat.eq_of_mul_eq_mul_left (show 0 < q by have := s1.2.2; omega) (s2.2.2.symm.trans t2.2.2)]
  · have L := line_mem (a i hi).1
    refine ⟨fun w hw => all i hi w (List.mem_append.2 (.inl hw)), fun x hx => near i hi x (by simp [show _ = some x from hx]), fun u hu => ?_⟩
    obtain ⟨s, hs, k, pu, ro⟩ := (F.lines _ L).2 u hu
    obtain ⟨q, hq, rfl⟩ := exists_step hs
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, S⟩ := R.plain.steps _ hq
    rw [k] at S
    exact h.publics q hq (ro.trans t') (fun c => by simp [S.1.1] at c) u pu
  · have sb := (F.folds f hf).1 x hx
    have : P.weighed.val ≤ Usize.max := by scalar_tac
    exact h.points p _ (free_of sb) (due_of sb (by omega)) ((he.trans this).trans (read_other sb.1 ((b x hx).1 ▸ r)))
omit F p in
theorem Mems.opened (t : rounds P ≤ d) : P.weighed.val ≤ rounds P → P.weighed.val + f.blocks.val.length ≤ d ∧ Check.OpenThere P f m := by
  obtain ⟨r, -, -, -, -, n, b⟩ := folds_facts R hf
  have ro (a) (ha : a ∈ f.last) : (step P a.2.val).round.val ≤ d := (R.plain.steps _ (b a ha).2.1.1).2.2.2.2.1.trans t
  refine fun w => ⟨?_, fun a ha => h.reply R.plain (b a ha).2.1 (by simp) r (ro a ha)⟩
  cases e : f.last with
  | none => rw [n e]; simp; omega
  | some a => have := (b a e).2.2; have := ro a e; omega
end

end Refine.SeedEngine.Batch.Proof.Safe
