import Refine.MoulinHelped.Proof.Coordinator.Images
import Refine.MoulinHelped.Proof.Coordinator.Keep
import Refine.MoulinHelped.Proof.Coordinator.ReplayStep
open Common Refine.Helped.Packed MoulinHelped MoulinHelped.ByteBlame
/-! # The reply of an early round -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {key : KeyInfo} {z : ℕ → Bytes} {t : MoulinHelped.Task G} {parts : List Bytes} {l : Link G} {m : Party G → ByteBlame.Parts G} {h : ByteBlame.RoundLog G}
  {r : Broadcast G} {u : Preparer} {fields : Slice wire.Field} {cuts : alloc.vec.Vec wire.Cut} {round : Usize}

/-- The steps of an early round after its tests. -/
def tail (X : Tables) (u : Preparer) (fields : Slice wire.Field) (cuts : alloc.vec.Vec wire.Cut) (round : Usize) :
    Result (core.result.Result wire.Reply coordinator.Failure × Preparer) := letI := X.ext; do
  let (o, d) ← packed.desk.Desk.give u.desk u.follower.early round cuts.deref
  match o with
  | none => Result.ok (.Err .Disclose, { u with desk := d })
  | some p =>
    let (clear, given) := p
    let (group2, d1, word) ←
      if round = 2#usize then do
        let i4 ← round - 2#usize
        let a ← Array.index_usize u.strings i4
        let a1 ← ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a
        let s3 ← Std.lift (Array.to_slice a1)
        let word1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
        Result.ok (u.task.group, d, word1)
      else if round = 3#usize then do
        let i4 ← round - 2#usize
        let a ← Array.index_usize u.strings i4
        let a1 ← ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a
        let s3 ← Std.lift (Array.to_slice a1)
        let word1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
        Result.ok (u.task.group, d, word1)
      else do
        let i4 ← if u.task.group.k = 0#usize then Result.ok 4#usize else Result.ok 7#usize
        let v7 ← if round = i4 then coordinator.Preparing.images (either X) { u with desk := d } else Result.ok clear
        Result.ok (u.task.group, d, v7)
    let s4 ← Std.lift (Array.to_slice (Array.make 1#usize [word]))
    let r ← wire.reply fields group2 cuts.deref s4 given.deref
    Result.ok (.Ok r, { u with task := { u.task with group := group2 }, desk := d1 })
/-- The code's fields are those of the link, under some names for the challenges. -/
def FieldsLike (l : Link G) (cs : List wire.Field) : Prop := ∃ p, FieldsAre { l with picks := p } cs
/-- What an early round reads of the state. -/
structure Round (X : Tables) (key : KeyInfo) (z : ℕ → Bytes) (t : MoulinHelped.Task G) (parts : List Bytes) (l : Link G) (h : ByteBlame.RoundLog G) (r : Broadcast G) (u : Preparer) : Prop where
  (batch : Road.Batch t) (sound : Sound t) (task : l.task = t) (n : l.n = h.length) (attempts : l.attempts = 0) (early : l.n < Road.lockAt t)
  (code : BatchTaskIs u.task t parts) (onKey : Moulin.PublicKeyIs u.on.key key.rho (X.ora (.a key.rho)) key.t)
  (strings : ∀ n, z n = (u.strings.val[n - 1]?.map (bytes ·.val)).getD [])
  (group : GroupIs u.follower.early.ch.group t) (own : BatchTaskIs u.follower.early.task t parts)
  (params : ClassReads u.follower.early.params (G.params t.committee)) (fields : FieldsLike l u.follower.early.ch.fields.val)
  (audit : 3 ≤ h.length → AuditIs u.follower.early.audit t (h[2]?.elim {} (·.2.2.2))) (last : h.length = 3 → r = h[2]?.elim {} (·.2.2.2))
  (coordinator : if t.slots = 0 then u.desk.layout = none ∧ u.desk.nonces.val = [] else CoordinatorIs u.desk t (typed t h))
theorem Round.fields_eq (R : Round X key z t parts l h r u) : l.fields = t.rounds.getD l.n [] := by rw [Link.fields, if_pos R.attempts, R.task]
theorem typed_two (h : ByteBlame.RoundLog G) : (typed t h).rounds[2]?.elim ({} : Broadcast G) (·.2.broadcast) = h[2]?.elim ({} : Broadcast G) (·.2.2.2) := by
  simp only [typed, List.getElem?_map]; cases h[2]? <;> rfl
theorem word_fits (R : Round X key z t parts l h r u) (m) : WordFits l (wordAt X key l h r (z l.n) m) := by
  intro f hf c x hx
  unfold wordAt
  dsimp only
  rw [R.task]
  obtain ⟨a, rfl⟩ | ⟨a, ⟨b, rfl⟩ | ⟨b, rfl⟩⟩ := (words R.batch R.early.le).2 f (R.fields_eq ▸ hf) c <;> obtain rfl := List.mem_singleton.1 hx
  · rw [if_pos a]
    refine ⟨0, _, rfl, ?_⟩
    have l2 : u.strings.val.length = 2 := by simp
    rw [R.strings, List.getElem?_eq_getElem (by omega)]; simp
  · rw [if_neg a, if_pos b]; exact fits_pack _ _
  · rw [if_neg a, if_neg b]; exact fits_pack _ _
theorem clear_at (hb : Road.Batch t) {n : ℕ} (hn : n ≤ Road.lockAt t) {e} (h : .clear e ∈ t.rounds.getD n []) : t.slots ≠ 0 ∧ n = 10 := by
  obtain ⟨S, key, K, T, rfl⟩ | ⟨S, key, K, k, w, T, rfl⟩ := kinds hb
  · change n ≤ 16 at hn
    interval_cases n <;> simp [Task.rounds, checkRounds] at h
  · change n ≤ 17 at hn
    interval_cases n <;> simp [Task.rounds, Task.slots] at h ⊢
theorem tail_spec (R : Round X key z t parts l h r u) (hr : round.val = h.length + 1) (hf : FieldsLike l fields.val) (hc : CutsAre l cuts.val m)
    (hd : 3 ≤ h.length → HoldsQ u.rounded.val (2816 * t.candidates) (MoulinMajority.ofQ ((typed t h).roundingSum t))) :
    tail X u fields cuts round ⦃ e => ∃ d, e.2 = { u with desk := d } ∧ let v := viewOn l h m (wordAt X key l h r (z l.n) m)
      if l.n = 2 ∧ ¬ (typed t h).SquaresOk t (fun j => (m j).body t j) then e.1 = .Err .Disclose else ∃ out, e.1 = .Ok out ∧ ReplyIs t out v ∧
        ∀ r', if t.slots = 0 then d.layout = none ∧ d.nonces.val = [] else CoordinatorIs d t (typed t (h ++ [(l, m, v, r')])) ⦄ := by
  obtain ⟨ht, hn⟩ : l.task = t ∧ l.n = h.length := ⟨R.task, R.n⟩
  subst ht
  have ok : ∀ p, RoundOk { l with picks := p } := fun _ => roundOk_session R.sound R.attempts (.inl (batch_new R.batch))
  have lk : Road.lockAt l.task ≤ 17 := by unfold Road.lockAt; split <;> omega
  have early := R.early
  have pk := (places R.batch).2.2.2.2 l.n early.le
  rw [← R.fields_eq] at pk
  have nw := batch_new R.batch
  unfold tail
  refine spec_bind (Pₘ := fun z' => if l.n = 2 ∧ ¬ (typed l.task h).SquaresOk l.task (fun j => (m j).body l.task j) then z'.1 = none else
    ∃ clear given, z'.1 = some (clear, given) ∧ (l.task.slots ≠ 0 → l.n = 10 →
      bytes clear.val = MoulinHelped.pack [(false, l.task.slots * Packed.openedIn l.task 11)] ((typed l.task h).clear l.task fun j => (m j).body l.task j)) ∧
      (∀ e, .packed e ∈ l.fields → owned given.val = l.task.partyList.map fun j => givenTo l ((typed l.task h).gives l.task (l.n + 1) fun j => (m j).body l.task j) j e) ∧
      ∀ y : Staged G, y.2.1 = m → if l.task.slots = 0 then z'.2.layout = none ∧ z'.2.nonces.val = [] else CoordinatorIs z'.2 l.task (typed l.task (h ++ [y]))) ?_ ?_
  · have D := R.coordinator
    by_cases k0 : l.task.slots = 0
    · rw [if_pos k0] at D
      simp only [packed.desk.Desk.give, D.1]
      refine (spec_ok _).2 ?_
      rw [if_neg fun x => x.2 fun g _ s hs => absurd hs (by omega)]
      exact ⟨_, _, rfl, fun x => absurd k0 x, fun e he => absurd k0 ((pk e).1 he).1, fun _ _ => by rw [if_pos k0]; exact D⟩
    rw [if_neg k0] at D
    obtain ⟨p, hp⟩ := R.fields
    refine spec_mono (Packed.give_spec D u.follower.early round (by simp [typed, hr]) (ok p) rfl (by simp [hr, hn]) R.attempts R.group (fun _ => hp) R.own R.params
      (fun x => typed_two h ▸ (AuditIs.lives (R.audit (by omega))).1) cuts.deref (m := m) (by rw [_root_.Rust.deref_val]; exact hc)) fun z' hz => ?_
    have e3 : round.val = 3 ↔ l.n = 2 := by omega
    simp only [e3] at hz
    split
    · rwa [if_pos ‹_›] at hz
    rw [if_neg ‹_›] at hz
    obtain ⟨clear, given, e1, e2, e3, e4⟩ := hz
    refine ⟨clear, given, e1, fun _ x => by rw [e2, if_pos (by omega)], fun e he => ?_, fun y ey => ?_⟩
    · obtain ⟨-, rfl, a, b⟩ := (pk e).1 he
      rw [if_pos (by omega), batch_parties R.batch, show round.val = l.n + 1 by omega] at e3
      rw [owned, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]; exact e3
    · exact e4 _ ⟨_, by rw [typed_snoc, ey]⟩
  rintro ⟨o, d⟩ hz
  rw [uncurry_apply_pair]
  dsimp only at hz
  by_cases sq : l.n = 2 ∧ ¬ (typed l.task h).SquaresOk l.task (fun j => (m j).body l.task j)
  · rw [if_pos sq] at hz; subst hz
    exact (spec_ok _).2 ⟨d, rfl, by rw [if_pos sq]⟩
  rw [if_neg sq] at hz
  obtain ⟨clear, given, rfl, c1, c2, c3⟩ := hz
  dsimp only
  refine spec_bind (Pₘ := fun y => y.1 = u.task.group ∧ y.2.1 = d ∧ ((∃ f ∈ l.fields, routeOf f = .Word) → bytes y.2.2.val = wordAt X key l h r (z l.n) m)) ?_ ?_
  · have str (c : l.n = 1 ∨ l.n = 2) : (do
        let i4 ← round - 2#usize
        let a ← Array.index_usize u.strings i4
        let a1 ← ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a
        let s3 ← Std.lift (Array.to_slice a1)
        let word1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
        Result.ok (u.task.group, d, word1)) ⦃ y => y.1 = u.task.group ∧ y.2.1 = d ∧
          ((∃ f ∈ l.fields, routeOf f = .Word) → bytes y.2.2.val = wordAt X key l h r (z l.n) m) ⦄ := by
      step as ⟨i, ei⟩
      step as ⟨a, ea⟩
      simp only [ct.open, Std.lift, bind_tc_ok]
      refine spec_bind (to_vec_spec _) fun v ev => (spec_ok _).2 ⟨rfl, rfl, fun _ => ?_⟩
      have l2 : u.strings.val.length = 2 := by simp
      rw [wordAt, if_pos c, R.strings, show l.n - 1 = i.val by omega, List.getElem?_eq_getElem (by omega), ev, ea]; simp
    split
    · exact str (.inl (by have := congrArg UScalar.val ‹round = _›; simp at this; omega))
    split
    · exact str (.inr (by have := congrArg UScalar.val ‹round = 3#usize›; simp at this; omega))
    have n2 : ¬ (l.n = 1 ∨ l.n = 2) := fun x => x.elim (fun x => ‹¬ round = 2#usize› (UScalar.eq_of_val_eq (by simp; omega)))
      fun x => ‹¬ round = 3#usize› (UScalar.eq_of_val_eq (by simp; omega))
    refine spec_bind (Pₘ := fun i => i.val = (if l.task.slots = 0 then 3 else 6) + 1) ?_ fun i ei => ?_
    · have := R.code.group.k
      split
      · exact (spec_ok _).2 (by rw [if_pos (by rw [← this, ‹u.task.group.k = _›]; rfl)]; rfl)
      · exact (spec_ok _).2 (by rw [if_neg (show ¬ l.task.slots = 0 from fun x => ‹¬ u.task.group.k = _› (UScalar.eq_of_val_eq (by rw [this, x]; rfl)))]; rfl)
    refine spec_bind (Pₘ := fun v => (∃ f ∈ l.fields, routeOf f = .Word) → bytes v.val = wordAt X key l h r (z l.n) m) ?_ fun v ev => (spec_ok _).2 ⟨rfl, rfl, ev⟩
    split
    · have at' : l.n = if l.task.slots = 0 then 3 else 6 := by have := congrArg UScalar.val ‹round = i›; omega
      have h3 : 3 ≤ h.length := by split at at' <;> omega
      have D := c3 (l, m, ({} : ByteBlame.View G), r) rfl
      have rr : l.task.slots = 0 → r = h[2]?.elim {} (·.2.2.2) := fun k0 => R.last (by rw [if_pos k0] at at'; omega)
      have two : (typed l.task (h ++ [(l, m, ({} : ByteBlame.View G), r)])).rounds[5]? = (typed l.task h).rounds[5]? ∨ l.task.slots = 0 := by
        by_cases k0 : l.task.slots = 0
        · exact .inr k0
        · rw [if_neg k0] at at'
          exact .inl (by rw [typed_snoc, List.getElem?_append_left (by simp [typed]; omega)])
      refine spec_mono (images_spec (s := { u with desk := d }) (h := h ++ [(l, m, ({} : ByteBlame.View G), r)]) R.sound (R.audit h3) (by rw [dy_snoc h3]; exact hd h3) D
        (fun k0 => by rw [if_neg k0] at at'; simp; omega) R.code.attempts R.onKey) fun v ev _ => ?_
      rw [ev, wordAt, if_neg n2, if_pos at', imagesOf_eq _ fun _ => by rw [typed_two, List.getElem?_append_left (by omega)], dy_snoc h3]
      by_cases k0 : l.task.slots = 0
      · simp only [k0, ne_eq, not_true, if_false, rr k0]
      · rw [if_neg k0] at at'
        simp only [k0, ne_eq, not_false_eq_true, if_true, RoundLog.word, RoundLog.read, dy_snoc h3, typed_snoc]
        rw [List.getElem?_append_left (by simp [typed]; omega), List.getElem?_append_left (by simp [typed]; omega),
          List.getElem?_append_left (by simp [typed]; omega)]
    · refine (spec_ok _).2 fun ⟨f, hf', c⟩ => ?_
      have ne : l.n ≠ if l.task.slots = 0 then 3 else 6 := fun x => ‹¬ round = i› (UScalar.eq_of_val_eq (by omega))
      obtain ⟨a, -⟩ | ⟨-, ⟨b, -⟩ | ⟨-, rfl⟩⟩ := (words R.batch early.le).2 f (R.fields_eq ▸ hf') c
      · exact absurd a n2
      · exact absurd b ne
      · obtain ⟨k0, n10⟩ := clear_at R.batch early.le (R.fields_eq ▸ hf')
        rw [wordAt, if_neg n2, if_neg ne, c1 k0 n10]
  rintro ⟨g, d', word⟩ ⟨rfl, rfl, ew⟩
  obtain ⟨p, hp⟩ := hf
  simp only [uncurry_apply_pair, Std.lift, bind_tc_ok]
  refine spec_bind (reply_spec (ok p) hp R.code.group (cuts := cuts.deref) (m := m) (by rw [_root_.Rust.deref_val]; exact hc)
    (word := wordAt X key l h r (z l.n) m) (given := (typed l.task h).gives l.task (l.n + 1) fun j => (m j).body l.task j)
    (fun x => ⟨by simp [owned, ew x], word_fits R m⟩) fun e he => ⟨nw, by rw [_root_.Rust.deref_val]; exact c2 e he⟩) fun out ho => ?_
  refine (spec_ok _).2 ⟨d', rfl, ?_⟩
  rw [if_neg sq]
  refine ⟨out, rfl, ?_, fun r' => c3 _ rfl⟩
  rw [viewOn, ← formedAll_eq (R.fields_eq ▸ (words R.batch early.le).1)]
  exact ho
end Refine.Helped.Coordinator
