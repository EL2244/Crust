import Refine.SeedEngineFirm.Proof.Desk.Parts
/-! # The desk: the replies by place -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Proof.Codes Refine.SeedEngine.Batch.Proof.Relay
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Vectors
open Refine.SeedEngineFirm.Desk (Move naming sole partAt repliesAt shownAt)
variable {P : Plan} {r i k : ℕ} {M : List Bytes}

theorem added_spec {a : program.firm.Load} {l : Load} (h : IsLoad a l) : relay.firm.added P a ⦃ o =>
    (o = none ∧ InPoints P l) ∨ ∃ p, o = some p ∧ ¬ InPoints P l ∧ p.val = sole P l ⦄ := by
  obtain ⟨f1, -, -, f4⟩ := load_fields h
  unfold relay.firm.added
  unfold InPoints Load.Packed Load.Plain sole Load.places
  rw [← f4, ← f1]
  cases a.carry with
  | Packed s => exact (spec_ok _).2 (.inl ⟨rfl, .inl ⟨_, rfl⟩⟩)
  | Bare p => exact (spec_ok _).2 (.inl ⟨rfl, .inr (.inl ⟨_, rfl⟩)⟩)
  | List p => exact (spec_ok _).2 (.inr ⟨p, rfl, by simp [carryOf], rfl⟩)
  | Plain p =>
    refine spec_ite (fun c => ?_) fun c => (spec_ok _).2 (.inr ⟨p, rfl, by simp [carryOf, c], rfl⟩)
    rw [ne_of_eq _ (ringEq_eq a.ring .Bit), bind_tc_ok]
    exact spec_ite (fun d => (spec_ok _).2 (.inr ⟨p, rfl, by simpa [carryOf, c] using d, rfl⟩))
      fun d => (spec_ok _).2 (.inl ⟨rfl, .inr (.inr ⟨⟨_, rfl⟩, c, by simpa using d⟩)⟩)
/-- The notes of replies, by place. -/
def Notes (n : ℕ) (s : List (alloc.vec.Vec U8)) (F : ℕ → Bytes) : Prop := s.length = n ∧ ∀ p < n, (Rust.owned s)[p]! = F p
theorem Notes.set {n : ℕ} {s F} (h : Notes n s F) (p : ℕ) (b : alloc.vec.Vec U8) : Notes n (s.set p b) fun q => if p = q then bytes b.val else F q := by
  refine ⟨by simpa using h.1, fun q hq => ?_⟩
  have := h.2 q hq
  rw [owned_at (by simpa [h.1] using hq), List.getElem_set]
  rw [owned_at (h.1 ▸ hq)] at this
  split <;> simp [*]
/-- The write of a reply. -/
theorem note_spec {n : ℕ} {F} (s : Messages) (h : Notes n s.val F) (p : Usize) (hp : p.val < n) (b : alloc.vec.Vec U8)
    {β : Type} {f : Messages → Result β} {post : β → Prop}
    (hf : ∀ s' : Messages, Notes n s'.val (fun q => if p.val = q then bytes b.val else F q) → f s' ⦃ post ⦄) :
    (do let (v, back) ← Slice.index_mut_usize s p
        let s' ← Slice.update (back v) p b
        f s') ⦃ post ⦄ := by
  have lt : p.val < s.val.length := h.1 ▸ hp
  step as ⟨v, back, e1, e2⟩
  refine spec_bind (Slice.update_spec _ p b (by simpa [e2] using lt)) fun y hy => hf y ?_
  simpa [hy, e2] using h.set p.val b
theorem show_loop_spec {n : ℕ} {F} (o : alloc.vec.Vec (Usize × alloc.vec.Vec U8)) (s : Messages) {L : List (ℕ × Bytes)}
    (ho : o.val.map (fun e => (e.1.val, bytes e.2.val)) = L) (hL : ∀ a ∈ L, a.1 < n) (h : Notes n s.val F) :
    relay.firm.Relay.show_loop o s ⦃ s' => Notes n s'.val fun p => (L.find? (·.1 = p)).elim (F p) (·.2) ⦄ := by
  unfold relay.firm.Relay.show_loop
  refine loop.spec_decr_nat (fun x => x.1.val.length) (fun x => ∃ T, x.1.val.map (fun e => (e.1.val, bytes e.2.val)) ++ T = L ∧
    Notes n x.2.val fun p => (T.find? (·.1 = p)).elim (F p) (·.2)) _ _ _ ?_ ⟨[], by simpa using ho, h⟩
  rintro ⟨x, y⟩ ⟨T, e, g⟩
  simp only [relay.firm.Relay.show_loop.body]
  step as ⟨a, x', e1, e2⟩
  rcases x.val.eq_nil_or_concat with c | ⟨l, ⟨p, b⟩, c⟩
  · simp only [c] at e e1
    subst e1
    exact (spec_ok _).2 (e ▸ g)
  · simp only [c, List.concat_eq_append, List.getLast?_concat, List.dropLast_concat, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append] at e e1 e2
    subst e1
    refine note_spec y g p (hL (p.val, bytes b.val) (by simp [← e])) b (f := fun s => ok (ControlFlow.cont (x', s))) fun s' hs =>
      (spec_ok _).2 ⟨⟨_, by rw [e2]; exact e, hs.1, fun q hq => ?_⟩, by simp [e2, c]⟩
    rw [hs.2 q hq]
    by_cases d : p.val = q <;> simp [d]
theorem malformed_succ {j : ℕ} : Malformed P r M (k + 1) j ↔ Malformed P r M k j ∨ Spoilt P M r k j :=
  ⟨fun ⟨i, a, b⟩ => (Nat.lt_succ_iff_lt_or_eq.1 a).imp (fun c => ⟨i, c, b⟩) fun c : i = k => c ▸ b,
    fun c => c.elim (fun ⟨i, a, b⟩ => ⟨i, by omega, b⟩) fun b => ⟨k, by omega, b⟩⟩
/-- The state after the first k vectors. The notes count only if no part was malformed. -/
def Shown (P : Plan) (M : List Bytes) (r k : ℕ) (U : U32) (a : Slice Usize) (s : Messages) : Prop :=
  Marks P (allTargets P).length U.val (Malformed P r M k) ∧ AtTo P r k 0 a.val ∧
    ∃ F, Notes P.steps.val.length s.val F ∧ (U.val = 0 → F = shownTo P M r k)

variable (W : Words64) (B : Below) (h : FirmOk P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (c : relay.Relay) (hp : c.plan = P)
  (ht : nats c.targets.val = allTargets P) (m : Messages) (hm : m.val.length = (allTargets P).length)
include W B h h1 h2 hp ht hm
theorem show_spec (fit : ∀ j ∈ ranks P, ¬ Missized P r (Rust.owned m.val) j) (hi : i < (loads P r).length) {l : program.firm.Load}
    (hl : IsLoad l (loads P r)[i]!) (U : U32) (a : Slice Usize) (s : Messages) (g : Shown P (Rust.owned m.val) r i U a s) :
    relay.firm.Relay.show c (l, U) m a s ⦃ U' a' s' => Shown P (Rust.owned m.val) r (i + 1) U' a' s' ⦄ := by
  obtain ⟨g1, g2, F, g3, g4⟩ := g
  have rf := replies_facts (m := Rust.owned m.val) h.carried h1 h2 hi
  have next (V : U32) (hV : Marks P (allTargets P).length V.val (Spoilt P (Rust.owned m.val) r i)) :
      Marks P (allTargets P).length (U ||| V).val (Malformed P r (Rust.owned m.val) (i + 1)) := by
    rw [UScalar.val_or]; exact (g1.or hV).congr fun _ _ => malformed_succ.symm
  have zero (V : U32) (z : (U ||| V).val = 0) : U.val = 0 ∧ V.val = 0 := by rwa [UScalar.val_or, Nat.or_eq_zero_iff] at z
  have now (V : U32) (z : (U ||| V).val = 0) : (fun p => ((repliesAt P (Rust.owned m.val) r i).find? (·.1 = p)).elim (F p) (·.2)) =
      shownTo P (Rust.owned m.val) r (i + 1) := funext fun p => by rw [shownTo_succ h.carried h1 h2 hi, g4 (zero V z).1]
  unfold relay.firm.Relay.show
  dsimp only
  rw [hp]
  refine spec_bind (added_spec hl) ?_
  rintro _ (⟨rfl, n⟩ | ⟨p, rfl, n, e⟩)
  · refine spec_bind (elements_spec W B h h1 h2 c hp ht m hm fit hi hl n a g2) ?_
    rintro ⟨⟨sent, V⟩, a'⟩ ⟨q1, q2, q3⟩
    simp only [lift, bind_tc_ok]
    refine spec_ite (fun z => ?_) fun z => (spec_ok _).2 ⟨next V q2, q3, F, g3, fun y => (z (UScalar.eq_of_val_eq y)).elim⟩
    have z : (U ||| V).val = 0 := by rw [z]; rfl
    have all := q2.eq_zero.1 (zero V z).2
    have len : (partsTo P (Rust.owned m.val) r i (allTargets P).length).length = (listed (loads P r)[i]!.senders).length := by
      rw [← senders_listed h.carried h1 h2 hi, List.length_map]
      exact List.filterMap_length_eq_length.2 fun j hj => Option.isSome_iff_ne_none.2 fun y => all j (in_ranks.1 (mem_sendersAt.1 hj).1) ⟨hj, y⟩
    have op := ((B.vectors W P h.carried r h1 h2).1 l _ (load_mem hi) hl n).2.2.2.2 sent.deref _ len (by rw [deref_val]; exact q1)
    refine spec_bind op fun o ho => spec_bind (show_loop_spec o s (L := repliesAt P (Rust.owned m.val) r i) (ho.trans (if_pos n).symm)
      (fun x hx => (rf.2 x hx).1) g3) fun s' hs => (spec_ok _).2 ⟨next V q2, q3, _, hs, fun _ => now V z⟩
  · have lt : p.val < P.steps.val.length := e ▸ (summed_single h.carried h1 h2 (load_mem hi) n).1.place.1
    refine spec_bind (step_at p lt) fun t et => ?_
    refine spec_bind (summed_spec W h h1 h2 c ht m hm fit hi hl n t.count (by rw [et, e]) a g2) ?_
    rintro ⟨⟨b, V⟩, a'⟩ ⟨q1, q2, q3⟩
    dsimp only at q1 q2 q3 ⊢
    refine note_spec s g3 p lt b (f := fun s => do let i ← lift (U ||| V); ok (i, a', s)) fun s' hs => ?_
    rw [lift, bind_tc_ok]
    refine (spec_ok _).2 ⟨next V q2, q3, _, hs, fun z => (funext fun q => ?_).trans (now V z)⟩
    rw [q1, ← e, List.find?_cons]
    by_cases d : p.val = q <;> simp [d]
theorem show_all_spec (fit : ∀ j ∈ ranks P, ¬ Missized P r (Rust.owned m.val) j) (l : Slice program.firm.Load)
    (hl : List.Forall₂ IsLoad l.val (loads P r)) (a : Slice Usize) (s : Messages) (g : Shown P (Rust.owned m.val) r 0 0#u32 a s) :
    relay.firm.Relay.show_all c l m a s ⦃ U' a' s' => Shown P (Rust.owned m.val) r (loads P r).length U' a' s' ⦄ := by
  unfold relay.firm.Relay.show_all relay.firm.Relay.show_all_loop
  refine index_loop _ (fun k (x : Slice Usize × Messages × U32) => Shown P (Rust.owned m.val) r k x.2.2 x.1 x.2.1) _ _ _ _ (by simp) g ?_ ?_
  · rintro i it it' ⟨x, y, U⟩ hi e g
    have hi : i.val < l.val.length := by simpa using hi
    have hi' : i.val < (loads P r).length := hl.length_eq ▸ hi
    simp only [relay.firm.Relay.show_all_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step with show_spec W B h h1 h2 c hp ht m hm fit hi' (l := u)
      (by rw [hu, getElem!_pos (loads P r) _ hi']; exact (List.forall₂_iff_get.1 hl).2 _ hi hi') U x y g as ⟨U', a', s', q⟩
    exact ⟨_, rfl, q⟩
  · rintro it it' ⟨x, y, U⟩ e g
    simp only [relay.firm.Relay.show_all_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hl.length_eq] using g⟩
theorem missized_spec (hn : c.next.val = r) (l : Slice program.firm.Load) (hl : List.Forall₂ IsLoad l.val (loads P r)) (tail : Usize)
    (e : tail.val = (tails P r).1) :
    relay.firm.Relay.missized c l tail m ⦃ U => Marks P (allTargets P).length U.val (Missized P r (Rust.owned m.val)) ⦄ := by
  have lt : c.targets.val.length = (allTargets P).length := by rw [← ht, nats_length]
  subst hn
  unfold relay.firm.Relay.missized relay.firm.Relay.missized_loop
  refine index_loop _ (fun k (U : U32) => Marks P k U.val (Missized P c.next.val (Rust.owned m.val))) _ _ _ _ (by simp) .zero ?_ ?_
  · intro j it it' U hj q g
    have hj : j.val < c.targets.val.length := by simpa using hj
    obtain ⟨t1, t2⟩ := target_at ht hj
    simp only [relay.firm.Relay.missized_loop.body, q, bind_tc_ok, hp]
    step as ⟨u, hu⟩
    have u32 : u.val < 32 := hu ▸ t2
    refine spec_bind ((((B.loads W P h.laid).2.2 c.next h1 h2).2 l l.len hl (by simp)).1 u u32) fun z hz => ?_
    obtain ⟨y, -, hy⟩ := spec_imp_exists (((B.counts W P h.laid).2 c.next h2).2 h1 u u32)
    have : y.val ≤ Usize.max := by scalar_tac
    rw [show l.len.val = (loads P c.next.val).length by simpa using hl.length_eq] at hz
    rw [hy, sentFirm, ← hz, ← e] at this
    step as ⟨n, hn⟩
    step as ⟨v, hv⟩
    refine mark_flag _ ht j (lt ▸ hj) _ U g ?_ fun V hV => (spec_ok _).2 ⟨_, rfl, hV⟩
    rw [Missized, owned_at (by omega), bytes_length, sentFirm, ← t1, ← hu, ← hz, ← e, ← hv, ← hn]
    simp only [nums]
  · intro it it' U q g
    simp only [relay.firm.Relay.missized_loop.body, q, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lt] using g⟩
/-- shown refuses as the machine does, or gives the replies to all places and the starts of the tails. -/
theorem shown_spec (hn : c.next.val = r) (x : Desk) (hx : bytes c.desk.appended.val = x.more) : relay.firm.Relay.shown c m ⦃ o =>
    (∃ e b, o = .Err e ∧ Desk.round P x (Rust.owned m.val) r = (.error b, x) ∧ Answers (.Err e) (.error b)) ∨
    ∃ s a, o = .Ok (s, a) ∧ Good P r (Rust.owned m.val) ∧ appended P r ≤ x.more.length ∧
      Desk.round P x (Rust.owned m.val) r = ending P r (Rust.owned m.val) x ∧ Notes P.steps.val.length s.val (shownAt P (Rust.owned m.val) r) ∧
      AtTo P r (loads P r).length 0 a.val ⦄ := by
  have lt : c.targets.val.length = (allTargets P).length := by rw [← ht, nats_length]
  have L := B.loads W P h.laid
  unfold relay.firm.Relay.shown
  rw [hp, round_eq]
  refine spec_bind (L.2.2 c.next (hn ▸ h1) (hn ▸ h2)).1 fun l hl => ?_
  step with L.2.1 c.next as ⟨tail, _, e⟩
  rw [hn] at hl e
  have lm : c.desk.appended.val.length = x.more.length := by rw [← hx, bytes_length]
  refine spec_bind (Pₘ := fun b => (b = true ↔ 0 < appended P r ∧ appended P r ≠ x.more.length)) ?_ fun b hb => ?_
  · unfold relay.firm.Relay.lacks
    refine spec_bind ((B.reads c.plan).2.2.2.2.2 c.next).2.1 fun n e => ?_
    rw [hn, hp] at e
    exact spec_ite (fun d => (spec_ok _).2 (by simp only [nums, e, lm] at d ⊢; simp [d]))
      fun d => (spec_ok _).2 (by simp only [nums, e] at d; simp [d])
  refine spec_ite (fun d => (spec_ok _).2 (.inl ⟨_, _, rfl, if_pos (hb.1 d), trivial⟩)) fun d => ?_
  rw [if_neg (mt hb.2 d)]
  refine spec_bind (missized_spec W B h h1 h2 c hp ht m hm hn l.deref (by rwa [deref_val]) tail (congrArg Prod.fst e)) fun U hU =>
    spec_bind (named_spec hU) ?_
  rintro _ (⟨rfl, fit⟩ | ⟨rfl, q⟩)
  swap
  · simp only [fault_err, bind_tc_ok, fault_on]
    exact (spec_ok _).2 (.inl ⟨_, _, rfl, q _ _, rfl⟩)
  simp only [fault_ok, bind_tc_ok, naming_good fit, lift, alloc.vec.Vec.deref_mut]
  step with fromElem_spec core.clone.CloneUsize 0#usize rfl as ⟨a, ha⟩
  step with fromElem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) (alloc.vec.Vec.new U8) (vec_clone _) as ⟨s, hs⟩
  have start : Shown P (Rust.owned m.val) r 0 0#u32 a.slice s.slice := by
    refine ⟨Marks.none.congr fun _ _ => by simp [Malformed], ⟨(congrArg List.length ha).trans (by simp [lt]), fun u hu => ?_⟩, _,
      ⟨(congrArg List.length hs).trans (by simp), fun p hp => ?_⟩, fun _ => rfl⟩
    · have : a.slice.val = _ := ha
      rw [this] at hu ⊢
      rw [getElem!_pos _ u hu]; simp [loadAt]
    · have : s.slice.val = _ := hs
      rw [this, owned_at (by simpa using hp)]; simp [shownTo]
  step with show_all_spec W B h h1 h2 c hp ht m hm fit l.deref (by rwa [deref_val]) _ _ start as ⟨V, a', s', g⟩
  obtain ⟨g1, g2, F, g3, g4⟩ := g
  refine spec_bind (named_spec g1) ?_
  rintro _ (⟨rfl, good⟩ | ⟨rfl, q⟩)
  · simp only [fault_ok, bind_tc_ok]
    obtain rfl := g4 (g1.eq_zero.2 fun j hj => good j (in_ranks.2 hj))
    exact (spec_ok _).2 (.inr ⟨_, _, rfl, fun j hj => ⟨fit j hj, good j hj⟩, by have := mt hb.2 d; omega, naming_good good, g3, g2⟩)
  · simp only [fault_err, bind_tc_ok, fault_on]
    exact (spec_ok _).2 (.inl ⟨_, _, rfl, q _ _, rfl⟩)

end Refine.SeedEngineFirm.Proof.Desk
