import Refine.SeedEngine.Proof.OnSlots.Needs
/-! # Plans with parts and claims by slot: the invariant -/
noncomputable section
namespace Refine.SeedEngine.Batch.OnSlots.Proof.Stays
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe hiding Core Good Took Along Along.core me_lt good_stop good_ends form_at settle_good joined_fine fold_fine taken_fine
  take_fine weighRows_fine prepare_fine round_fine verdict_fine send_fine start_good good_lasts finish_good ready_of good_grows gift_good reached_good
variable {x y : Party} {aes : Cipher} {k : keys.Keys} {P : Plan} {me : ℕ} {m m' : Mem} {f : Folds}

/-- What holds in all states. -/
def Core (x : Party) : Prop := Runnable x.plan ∧ Flows x.plan ∧ x.me ∈ allTargets x.plan ∧ x.done ≤ rounds x.plan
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

theorem me_lt (h : Core x) : x.me < x.plan.terms.n.val := h.1.plain.target_lt h.2.2.1
/-- After an inner step of take. -/
def Took (a : Move Unit) : Prop := Core a.2 ∧ ∀ u, a.1 = .ok u → At a.2 a.2.done

theorem joined_fine (G : Good x) (s : x.stage = .Joined) (hk : x.On k) (reply : Bytes) : Fine (x.joined aes k reply) Took := by
  obtain ⟨C, G⟩ := G
  rw [s] at G
  obtain ⟨d, wa, li, cl, b, kn, st⟩ := G
  obtain ⟨R, F, -⟩ := id C
  have hj : k.me.val < x.plan.terms.n.val := hk.1 ▸ me_lt C
  have M := drawn_mems (aes := aes) R.plain F.toFlowOk hj b st x.rid
  have K := drawn_known F.toFlowOk aes .Mask x.rid hj (drawn_known F.toFlowOk aes .Source x.rid hj (hk.1 ▸ kn))
  rw [hk.1] at M K
  have ch : Checks x.plan x.me x.claims.length x.coins.isSome 0 0 := ⟨by simp [cl], fun _ t => by omega, fun t => by omega⟩
  unfold Party.joined
  split
  · exact .pure ⟨C, by simp⟩
  split
  · exact .pure ⟨C, by simp⟩
  dsimp only
  have none : ¬ x.plan.link.isSome := by simp [R.batch.2.1]
  rw [if_neg none]
  refine .pure ⟨C, fun _ _ => ?_⟩
  simp only [At, d, wa, li]
  exact ⟨M, first_waits, K, ⟨by simpa using none, by simp, by simp, by simp, by simp, by simp⟩, ch⟩

theorem fold_fine (W : Words64) {d : ℕ} (C : Core x) (e : x.done = d + 1) (M : Mems x.plan x.me x.mem (d + 1) (d + 1) (d + 1) (d + 1))
    {b} (K : Checks x.plan x.me x.claims.length b d (d + 1)) (t : Tape) : Fine (fold x t) fun a => a.2.1.length = x.claims.length := by
  have big : d + 1 ≤ Usize.max := by have := rounds_max W C.1.plain.toFramed; have := C.2.2.2; omega
  unfold fold
  refine .need (fun ne => ?_) (.draws fun a h => ?_)
  · obtain ⟨p, w⟩ := K.some (by simpa using ne)
    exact ⟨e ▸ w, fun f hf hl => ⟨groups_there M C.1 C.2.1 p hf w (by omega) big, kept_there M C.1 C.2.1 p hf hl (by omega) big⟩⟩
  · rw [foldlM_length _ _ _ _ _ h]
    · by_cases n : x.claims.length = 0
      · simp [n]
      · simp [K.all (K.some n).1 (K.some n).2]
    · intro a c b h
      split at h
      · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 h; simp
      · cases h; simp

theorem no_links (R : Runnable P) {o d c d' c'} (L : Links P me o d c) : Links P me o d' c' := by
  have e := R.batch.2.1
  exact ⟨L.there, by simp [e], by simp [e], by simp [e], by simp [e], by simp [e]⟩
theorem taken_fine (W : Words64) (G : Good x) (s : x.stage = .Sent) (reply : Bytes) : Fine (taken x reply) Took := by
  obtain ⟨C, G⟩ := G
  rw [s] at G
  obtain ⟨d, M, wa, kn, L, K⟩ := G
  obtain ⟨R, F, me, -⟩ := id C
  unfold taken
  dsimp only
  split
  · exact .pure ⟨C, by simp⟩
  split
  · rename_i c; exact .pure ⟨C, fun u e => absurd e c⟩
  rename_i ok
  have mem {p : ℕ} := R.plain.mem_places (r := x.done + 1) (by omega) d (p := p)
  have r := read_places R F d reply
    (fun p h a ha => (List.mem_append.1 ha).elim (fun ha => have ha : a ∈ (step x.plan p).mask := by simpa using ha
      (M.masks p (mem.1 h).1 a ha (by rw [(mem.1 h).2]; omega)
        ((F.masks p (mem.1 h).1 a ha).1.imp source_drawn fun t => (mem.1 h).2 ▸ t.2)).1) fun ha => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
          exact M.also p (mem.1 h).1 b hb (by rw [(mem.1 h).2]; omega)) _ le_rfl (not_not.1 ok)
  rw [List.take_length] at r
  have M' := M.read R.plain F.toFlowOk d le_rfl r
  generalize oracle _ _ = t
  let y : Party := { x with mem := (readAll x reply).mem, g := Refine.Mldsa.read t 0 64, done := x.done + 1 }
  have C' : Core y := ⟨R, F, me, d⟩
  refine (fold_fine (x := y) W C' rfl M' K t).bind fun a ha => .pure ⟨C', fun _ _ => ?_⟩
  exact ⟨M', wa.read F.toFlowOk r fun p h => (mem.1 h).2.le, fun w hw t => kn w hw (r.back w t), no_links R L, ha ▸ K.some, ha ▸ K.all, fun _ => rfl⟩

theorem take_fine (W : Words64) (G : Good x) (reply : Bytes) : Fine (take aes k x reply) fun a => Good a.2 := by
  have fin {a : Halts (Move Unit)} (h : Fine a Took) :
      Fine ((fun a : Move Unit => Party.ends (a.1, { a.2 with stage := .Ready })) <$> a) fun a => Good a.2 :=
    .map (h.mono fun a t => good_ends t.1 fun u e => ⟨t.1, t.2 u e⟩)
  unfold take
  split
  · rename_i c; exact fin (joined_fine G c.2 c.1 reply)
  split
  · rename_i c; exact fin (taken_fine W G c.2 reply)
  · exact fin (.pure ⟨G.1, by simp⟩)

theorem at_grows {c} (C : Core x) (h : At x c) (g : Grows x.plan x.me c x.mem m) : At { x with mem := m } c :=
  ⟨h.1.grows C.1.plain.toFramed g, h.2.1.more g.toMore, g.known h.2.2.1, h.2.2.2⟩
theorem form_at (C : Core x) (h : At x x.done) : At x.form x.done := by
  obtain ⟨M, wa, kn, r⟩ := h
  have lt : x.done < x.waiting.length := by rw [wa.1]; have := C.2.2.2; omega
  obtain ⟨g, h1, -, h3⟩ := form_pass (me := x.me) (σ := x.done) C.1.plain x.waiting[x.done]! (wa.2.1 _ (bang_mem lt)) x.mem [] M.bits
  refine ⟨M.grows C.1.plain.toFramed g, ⟨by simpa [Party.form] using wa.1, fun l hl w hw => ?_, fun w a b c d => ?_⟩, g.known kn, r⟩
  · rcases List.mem_or_eq_of_mem_set hl with hl | rfl
    · exact wa.2.1 l hl w hw
    · exact wa.2.1 _ (bang_mem lt) w ((h1 w hw).resolve_left (by simp))
  · rcases wa.2.2 w a b c d with t | t
    · by_cases e : (node x.plan w).ready.val = x.done
      · rw [e] at t
        refine (h3 w t).imp_left fun t => ?_
        show w ∈ (x.waiting.set x.done _)[(node x.plan w).ready.val]!
        rw [e, bang (by simpa using lt), List.getElem_set_self]; exact t
      · refine .inl ?_
        show w ∈ (x.waiting.set x.done _)[(node x.plan w).ready.val]!
        rwa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), ← List.getElem!_eq_getElem?_getD]
    · exact .inr ⟨g.points w t.1, fun k => g.values w (t.2 k)⟩
theorem settle_good (G : Good x) : Good x.settle.2 := by
  unfold Party.settle
  split
  · rename_i s
    obtain ⟨C, G⟩ := G
    refine good_ends C fun _ _ => ⟨C, ?_⟩
    rw [show x.form.stage = .Ready from s]; rw [s] at G
    exact form_at C G
  · exact good_ends G.1 (by simp)

theorem weighRows_fine (C : Core x) (M : Mems x.plan x.me x.mem x.done (x.done + 1) x.done x.done)
    (K : Checks x.plan x.me x.claims.length x.coins.isSome x.done x.done) (p : x.Prepares) (e : x.done = x.plan.weighed.val) :
    Fine (weighRows x) fun z => ∃ l c, z = { x with claims := l, coins := c } ∧ Checks x.plan x.me l.length c.isSome x.done (x.done + 1) := by
  unfold weighRows
  split
  · rename_i n
    have := K.coins (e ▸ C.2.1.weighed.1)
    simp [n] at this
  refine .need ⟨?_, fun f hf => rows_there M C.1 C.2.1 p hf (by omega) e.ge e.le⟩ ((Fine.draws
    (Q := fun a => a.1.length = x.plan.folds.val.length) fun a h => ?_).bind
    fun a h => .pure ⟨_, _, rfl, fun _ => ⟨p, by omega⟩, fun _ _ => h, fun _ => rfl⟩)
  · by_contra n
    have := (K.some (by simpa using n)).2
    omega
  · rw [foldlM_length' _ _ _ _ _ h]
    · simp
    · intro a c b h
      obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 h; simp

def Along (x y : Party) : Prop := y.plan = x.plan ∧ y.me = x.me ∧ y.done = x.done
theorem Along.core {y : Party} (h : Along x y) (C : Core x) : Core y := by
  unfold Core; rw [h.1, h.2.1, h.2.2]; exact C

theorem prepare_fine (W : Words64) (G : Good x) : Fine (prepare x) fun a => Along x a.2 ∧ (a.1 = .ok () → Set a.2) := by
  obtain ⟨C, G⟩ := G
  unfold prepare
  split
  · exact .pure ⟨⟨rfl, rfl, rfl⟩, by simp⟩
  rename_i s
  rw [not_not.1 s] at G
  have A := form_at C G
  have C' : Core x.form := C
  have al : Along x x.form := ⟨rfl, rfl, rfl⟩
  replace A : At x.form x.form.done := A
  generalize x.form = y at *
  dsimp only
  split
  · exact .pure ⟨al, by simp⟩
  rename_i em
  obtain ⟨em, co⟩ := not_or.1 em
  have big : y.done ≤ Usize.max := by have := rounds_max W C'.1.plain.toFramed; have := C'.2.2.2; omega
  obtain ⟨M, wa, kn, L, K⟩ := A
  have M' := M.close C'.1.plain wa (not_not.1 em) C'.2.2.2 (not_not.1 co)
  refine Fine.branch (Q := fun z : Party => ∃ l c, z = { y with claims := l, coins := c } ∧
    Checks y.plan y.me l.length c.isSome y.done (y.done + 1)) ?_ ?_
  · split
    · rename_i t
      exact weighRows_fine C' M' K t.1 t.2
    · rename_i t
      refine .pure ⟨y.claims, y.coins, rfl, fun n => ⟨(K.some n).1, (K.some n).2.trans (Nat.lt_succ_self _)⟩, fun p w => K.all p ?_, K.coins⟩
      have : y.done ≠ y.plan.weighed.val := fun e => t ⟨p, e⟩
      show y.plan.weighed.val < y.done
      omega
  rintro _ ⟨l, c, rfl, K'⟩
  refine .need (fun ne => ?_) (.pure ⟨al, fun _ => ?_⟩)
  · obtain ⟨p, w⟩ := K'.some (by simpa using ne)
    exact ⟨Nat.le_of_lt_succ w, fun f hf => groups_there (x := { y with claims := l, coins := c }) M' C'.1 C'.2.1 p hf w
      (by show y.done ≤ y.plan.weighed.val + (y.done - y.plan.weighed.val) + 1; omega) big⟩
  · exact ⟨M'.grows C'.1.plain (grows_handed _), wa.next.more (grows_handed (P := y.plan) (me := y.me) (σ := 0) _).toMore, kn, no_links C'.1 L, K'⟩

theorem round_fine (C : Core x) (S : Set x) (hd : x.done < rounds x.plan) : Fine (x.round k) fun b => ∃ h l st,
    b.2 = { x with mem := { x.mem with handed := h, stars := st }, lists := l } ∧
      ∀ u, b.1 = .ok u → Mems x.plan x.me { x.mem with handed := h, stars := st } x.done (x.done + 1) x.done (x.done + 1) := by
  obtain ⟨R, F, -⟩ := id C
  obtain ⟨M, -⟩ := S
  have mem {p : ℕ} := R.plain.mem_places (r := x.done + 1) (by omega) hd (p := p)
  unfold Party.round
  have read {p} (hp : p ∈ places x.plan (x.done + 1)) {f} (hf : f ∈ (step x.plan p).form) {w}
      (hw : w ∈ reads f ++ dotWires (step x.plan p) ++ nats (step x.plan p).parts.val) :
      Free x.plan w ∧ (node x.plan w).ready.val < x.done + 1 ∧ x.done ≤ lastRead x.plan w := by
    obtain ⟨hp, ro⟩ := mem.1 hp
    obtain ⟨le, L, hL, rfl, e1, e2, e3⟩ := F.forms _ (step_mem hp) f hf
    have hw' : w ∈ reads L.form ++ nats (Batch.Proof.Safe.beside L) := by
      simp only [dotWires, e3, ← e1, ← e2, nats, List.mem_append, List.mem_flatMap, List.mem_map, Option.elim] at hw ⊢
      rcases hw with (hw | ⟨d, hd, hw⟩) | ⟨a, ha, rfl⟩
      · exact .inl hw
      · rcases List.mem_cons.1 hw with rfl | hw
        · exact .inr ⟨_, .inr ⟨d, hd, by simp⟩, rfl⟩
        · exact .inr ⟨d.right.wire, .inr ⟨d, hd, by simp⟩, (List.mem_singleton.1 hw).symm⟩
      · exact .inr ⟨a, .inl (.inr ha), rfl⟩
    have ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, pa⟩, _, _, _, _, S, _⟩ := R.plain.steps p hp
    have := read_form hL (S _ hf).1.1 hw'
    refine ⟨free_of ((F.lines L hL).1 w hw'), ro ▸ (List.mem_append.1 hw).elim ((S _ hf).2.2 w) fun t => ?_, by omega⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 t
    exact (pa a ha).2.2.2.2.2
  have kept {p} (hp : p ∈ places x.plan (x.done + 1)) : ∀ a ∈ keptStar x.mem.points (step x.plan p), StarAt x.plan (x.done + 1) x.mem.points a := by
    unfold keptStar
    split
    swap
    · simp
    rename_i n a r e
    obtain ⟨f, hf, e⟩ := Option.bind_eq_some_iff.1 e
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, S, _⟩ := R.plain.steps p (mem.1 hp).1
    have ok := (S _ hf).1.1 a e
    simp only [List.mem_singleton, forall_eq]
    refine ⟨n, _, r ▸ ok, fun w hw => ?_, by rw [r]⟩
    have := read hp hf (w := w) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simpa [starWires, e] using hw))))
    exact ⟨this.1, ⟨n, (star_wires ok w hw).2.1.trans r⟩, this.2.1⟩
  refine .need ⟨fun p hp se f hf w hw => ?_, ?_⟩ ?_
  · obtain ⟨a, b, c⟩ := read hp hf hw
    exact M.points (R.plain.sender_prepares (mem.1 hp).1 se) w a (.inl b) c
  · have := M.few
    have : sentSteps x.plan x.done ≤ x.plan.steps.val.length := (List.length_filter_le ..).trans (by simp)
    have := Batch.Proof.cap_eq ▸ R.plain.lengths.2.1
    omega
  dsimp only
  split
  · exact .pure ⟨x.mem.handed, x.lists, x.mem.stars, rfl, by simp⟩
  rename_i ow
  refine (Fine.draws (Q := fun _ => True) fun _ _ => trivial).bind fun _ _ => ?_
  split
  swap
  · exact .dry
  refine .pure ⟨_, _, _, rfl, fun _ _ => ⟨M.points, fun w f du kn => ?_, M.masks, M.publics, ⟨M.bits.points, M.bits.values, M.bits.publics⟩,
    fun a ha => ?_, ?_, M.also⟩⟩
  rotate_left
  · simp only [List.mem_append, List.mem_flatMap, List.mem_map, packedStars] at ha
    rcases ha with (ha | ⟨_, ⟨p, hp, rfl⟩, ha⟩) | ⟨b, -, s, -, p, hp, ha⟩
    · exact (M.stars a ha).keep (Nat.le_succ _) fun _ _ _ _ => rfl
    · exact kept (List.mem_of_mem_filter hp) a ha
    · exact kept (List.mem_of_mem_filter hp) a ha
  · have a := flat_le (x.mine.map (step x.plan)) (keptStar x.mem.points) 1 fun s _ => star_le _ s
    have b : x.mine.length ≤ _ := List.length_filter_le ..
    have c : (packedStars x.plan x.mem (x.done + 1)).length ≤ 16 * (places x.plan (x.done + 1)).length * 42 := by
      refine (flat_le _ _ (16 * (places x.plan (x.done + 1)).length) fun b _ => ?_).trans (Nat.mul_le_mul_left _ ?_)
      · refine (flat_le _ _ (places x.plan (x.done + 1)).length fun s _ => ?_).trans ?_
        · exact (flat_le _ _ 1 fun p _ => star_le ..).trans (by simpa [packedIn] using List.length_filter_le ..)
        · rw [List.length_range, Nat.mul_comm]; exact Nat.mul_le_mul_right _ R.plain.slots_bounds.2
      · simpa [ringBundles] using (List.length_filter_le ..).trans (show (List.range 42).reverse.length ≤ 42 by simp)
    have := M.few
    simp only [List.length_append, List.length_map] at a ⊢
    rw [sent_succ R.plain hd]
    omega
  by_cases c : (node x.plan w).op = .Shown ∧ (node x.plan w).ready.val = x.done + 1
  swap
  · refine M.values w f ?_ kn
    rcases du with du | du | du
    · exact .inl du
    · exact .inr (.inl ⟨du.1, by have := du.2; have : _ ≠ _ := fun t => c ⟨du.1, t⟩; omega⟩)
    · exact .inr (.inr du)
  obtain ⟨p, hp, o, ho, rfl, kn'⟩ := shown_gained F.toFlowOk f.1 c.1
  obtain ⟨i, ki, ei⟩ := kn' _ (me_lt C) kn
  have ho' : (step x.plan p).out = some o := (List.mem_append.1 ho).elim (fun t => by simpa using t) fun t => by
    obtain ⟨a, ha, -⟩ := List.mem_map.1 t
    have := (also_facts R.plain hp ha).1
    rw [ki] at this; cases this
  have S := R.plain.steps p hp
  have pl : p ∈ places x.plan (x.done + 1) := mem.2 ⟨hp, by rw [← (out_facts S ho').2.2.2]; exact c.2⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, pk, -, S⟩ := S
  rw [ki] at S
  have := (not_not.1 fun t => ow ⟨p, pl, t⟩).2 (List.mem_filter.2 ⟨pl, by
    refine decide_eq_true ⟨by rw [Sends, S.2.1, ei]; simp, Option.eq_none_iff_forall_not_mem.2 fun a ha => ?_⟩
    have := (pk a ha).2.2.2.2.2
    simp [ki] at this⟩)
  simp only [ki] at this
  exact this o (by simp [ho'])

theorem verdict_fine (W : Words64) (C : Core x) (S : Set x) (hk : k.me.val = x.me) (hd : x.done = rounds x.plan) :
    Fine (verdict aes k x) fun b => Along x b.2 ∧ Lasts x.plan x.me b.2.mem x.done := by
  obtain ⟨R, F, -⟩ := id C
  obtain ⟨M, -, kn, L, K⟩ := S
  have big := rounds_max W R.plain.toFramed
  have la := M.lasts kn (by omega)
  unfold verdict
  by_cases p : x.Prepares
  swap
  · simp only [if_neg p]
    exact .need (fun t => absurd t p) ((Fine.draws (Q := fun _ => True) fun _ _ => trivial).bind fun _ _ =>
      (Fine.draws (Q := fun _ => True) fun _ _ => trivial).bind fun _ _ => .pure ⟨⟨rfl, rfl, rfl⟩,
        la.more ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩ kn⟩)
  simp only [if_pos p]
  have g := drawn_more (P := x.plan) (m := x.mem) aes k .Blind x.rid
  have w := F.weighed.2
  refine .need (fun _ => ⟨K.all p (by omega), fun f hf => ?_⟩)
    ((Fine.draws (Q := fun _ => True) fun _ _ => trivial).bind fun _ _ =>
      (Fine.draws (Q := fun _ => True) fun _ _ => trivial).bind fun _ _ => .pure ⟨⟨rfl, rfl, rfl⟩, la.more ⟨g.points, g.values, g.publics⟩ ?_⟩)
  · unfold TestsThere
    by_cases q : BySlot f
    · have o a (ha : a ∈ f.by_slot.val) := mems_opened M R.plain (facts_slot R F hf q ha f.split id) hd.ge w
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ q
      refine ⟨(o a ha).1, (if_pos q).mpr fun a ha => ⟨(o a ha).2, ?_, ?_⟩⟩
      exacts [(drawn_point aes k x.rid ((F.slots f hf q).2 a ha).2.2.1).there, (drawn_point aes k x.rid ((F.slots f hf q).2 a ha).2.2.2).there]
    · obtain ⟨a, b⟩ := mems_opened M R.plain (facts_one R F.toFlowOk hf q) hd.ge w
      exact ⟨a, (if_neg q).mpr ⟨b, fun u hu => (drawn_point aes k x.rid ((F.folds f hf).2 u hu)).there⟩⟩
  · exact hk ▸ drawn_known F.toFlowOk aes .Blind x.rid (hk ▸ me_lt C) (hk ▸ kn)

theorem send_fine (W : Words64) (G : Good x) : Fine (send aes k x) fun a => Good a.2 := by
  have big := rounds_max W G.1.1.plain.toFramed
  have le := G.1.2.2.2
  unfold send
  refine .map (Fine.mono (Q := fun a => Core a.2 ∧ ∀ u, a.1 = .ok u → Good a.2) ?_ fun a t => good_ends t.1 t.2)
  unfold message
  split
  · exact .pure ⟨G.1, by simp⟩
  rename_i hk
  replace hk := (not_not.1 hk).1
  rw [if_neg fun s : x.stage = .Prepared => by have := G.2; rw [s] at this; exact this]
  refine (prepare_fine W G).bind ?_
  rintro ⟨e, y⟩ ⟨al, S⟩
  have C := al.core G.1
  obtain ⟨e1, e2, e3⟩ := al
  dsimp only at e1 e2 e3 S C ⊢
  cases e with
  | error e => exact .pure ⟨C, by simp⟩
  | ok u =>
    replace S := S rfl
    rw [← e3, ← e1] at le
    rw [← e1] at big
    rw [← e1, ← e3]
    dsimp only
    by_cases d : y.done = rounds y.plan
    · simp only [if_pos d]
      refine (verdict_fine W C S (hk.trans e2.symm) d).bind fun b ⟨al, la⟩ => .pure ⟨al.core C, fun _ _ => ⟨al.core C, ?_⟩⟩
      show Lasts b.2.plan b.2.me (dropped y.plan y.done b.2.mem) b.2.done
      rw [al.1, al.2.1, al.2.2]; exact la.drop (by omega)
    · simp only [if_neg d]
      refine (round_fine C S (by omega)).bind ?_
      rintro ⟨e, z⟩ ⟨h, l, st, rfl, M⟩
      refine .pure ⟨C, fun u t => ⟨C, lt_of_le_of_ne le d, ?_⟩⟩
      exact ⟨(M u t).drop (by omega), (S.2.1.more (m' := { y.mem with handed := h, stars := st })
        ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩).drop, S.2.2.1, S.2.2.2⟩

theorem start_good {s q held out} (R : Runnable P) (F : Flows P) (e : start k s q held P = .ok (x, out)) : Good x := by
  unfold start at e
  split at e
  swap
  · cases e
  unfold Batch.start at e
  split at e
  swap
  · cases e
  rename_i c
  obtain ⟨⟨⟨-, -, -, -, -, me, -⟩, -⟩, -, p, o⟩ := c
  cases e
  have no {p : Prop} (t : Vec.none.There) : p := absurd rfl t
  refine ⟨⟨R, F, ?_, Nat.zero_le _⟩, rfl, rfl, rfl, rfl, ⟨fun _ _ => no, fun _ _ => no, fun _ _ => no⟩, fun _ _ => no, rfl⟩
  simp only [allTargets, Batch.Proof.mem_listed, preparers, p, o, Nat.testBit_or]
  simp only [targets, members, Finset.mem_union, Finset.mem_filter, Finset.mem_range] at me
  rcases me with me | me <;> simp [me]
theorem good_lasts (W : Words64) (G : Good x) (h : x.stage ≠ .Joined) (h' : x.stage ≠ .Stopped) : Lasts x.plan x.me x.mem x.done := by
  have := rounds_max W G.1.1.plain.toFramed
  have := G.1.2.2.2
  obtain ⟨C, G⟩ := G
  revert G h h'
  cases x.stage <;> intro h h' G
  · exact absurd rfl h
  · exact G.1.lasts G.2.2.1 (by omega)
  · exact G.elim
  · exact G.2.1.lasts G.2.2.2.1 (by omega)
  · exact G
  · exact G
  · exact absurd rfl h'
theorem finish_good (G : Good x) (reply : Bytes) : Good (x.finish reply).2 := by
  refine good_ends G.1 fun u e => ⟨G.1, ?_⟩
  have s : x.stage = .Verdict := by
    by_contra c; rw [if_pos c] at e; cases e
  have L := G.2
  rw [s] at L
  refine ⟨fun t w a f du r => ?_, fun w a f du r => ?_, L.publics, fun w hw t => L.known w hw ?_⟩
  · simpa only [if_neg (Nat.not_le.2 a)] using L.points t w a f du r
  · simpa only [if_neg (Nat.not_le.2 a)] using L.values w a f du r
  · dsimp only at t; split at t
    · exact absurd rfl t
    · exact t
theorem ready_of (G : Good x) {r} (u : x.Until r) : x.stage = .Ready ∧ At x x.done := by
  rcases u.1 with s | s <;> have := G.2 <;> rw [s] at this
  · exact ⟨s, this⟩
  · exact this.elim
theorem good_grows (G : Good x) {r m} (u : x.Until r) (g : Grows x.plan x.me x.done x.mem m) : Good { x with mem := m } := by
  obtain ⟨s, A⟩ := ready_of G u
  refine ⟨G.1, ?_⟩
  rw [show Party.stage { x with mem := m } = .Ready from s]
  exact at_grows G.1 A g
theorem gift_good (G : Good x) (g : Gift x y) : Good y := by
  cases g with
  | give w ring c d v h i t _ =>
    exact good_grows G h.2.2 (grows_points (by rintro ⟨_, _, e | e⟩ <;> rw [h.2.1] at e <;> cases e) t
      (fun r => isK_of_isVec (h.1.2.1.symm.trans r ▸ i) t) fun _ => h.2.2.2)
  | «show» p c d v h i t => exact good_grows G h.2.2 (grows_publics t fun _ => isK_of_isVec i t)
  | picks p l h => exact good_grows G h.2.2.2 (grows_publics (by simp [Vec.There]) fun r => by rw [h.2.1.2] at r; cases r)
  | enter w ring c d v h i t =>
    have : ∃ r, x.Until r := by
      have := h.2.2; split at this
      exacts [⟨_, this⟩, ⟨_, this⟩, ⟨_, this.2⟩, this.elim]
    exact good_grows G this.choose_spec (grows_values t (fun r => isK_of_isVec (h.1.2.1.symm.trans r ▸ i) t) h.2.1)
  | hand p ring c d v h i t => exact good_grows G h.2.2.2.1 (grows_handed _)
  | factors i l h =>
    obtain ⟨s, M, wa, kn, L, K⟩ := ready_of G h.1
    obtain ⟨l', hl, e⟩ := h.2.1
    refine ⟨G.1, ?_⟩
    rw [show (x.giveFactors _ _).stage = .Ready from s]
    refine ⟨M, wa, kn, ⟨by simpa [Party.giveFactors] using L.there, fun y h => ?_, fun y h => ?_, fun y h => ?_, fun p y h => ?_,
      fun p y h l b c => ?_⟩, K⟩
    iterate 4
      obtain ⟨y', a, rfl⟩ := Option.map_eq_some_iff.1 h
      first | exact L.early y' a | exact L.weights y' a | exact L.before y' a | exact L.coin p y' a
    obtain rfl : l = l' := Option.mem_unique b hl
    have : l.after.val + 2 ≤ x.done := c
    omega

theorem reached_good (W : Words64) (h : Reached aes x) : Good x := by
  induction h with
  | start k s q held P x out _ R F _ e => exact start_good R F e
  | take x k reply a _ _ e ih => exact (take_fine W ih _).2 a e
  | send x k a _ _ e ih => exact (send_fine W ih).2 a e
  | settle x _ ih => exact settle_good ih
  | finish x reply _ ih => exact finish_good ih _
  | stop x _ ih => exact good_stop ih.1
  | gift x x' _ g ih => exact gift_good ih g

end Refine.SeedEngine.Batch.OnSlots.Proof.Stays
