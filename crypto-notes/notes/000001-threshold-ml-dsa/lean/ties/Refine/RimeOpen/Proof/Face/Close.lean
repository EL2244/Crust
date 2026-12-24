import Refine.RimeOpen.Proof.Face.Held
import Refine.RimeOpen.Proof.Face.After
/-! # open_link.rs: the order for two signers, the last calls, and calls under another key -/
noncomputable section
namespace Rime.Tie.OpenTie.Face
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding
open Common hiding fixed
open rime.judge (OpenSession)
open Rime.Tie.Sess (try_ok try_err spec_ite)
open rime.open_link (OpenSigner OpenCoordinator)
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {g : Group (G φ κ)} [X : rime.Ext] {J : OpenSession → Record φ κ → Prop}
  {y : group.Group} (hℓ : ℓ ∈ lines) (hX : Computes φ O) (hJ : Judges O g J y) (hy : dig y.gid = g.gid)
set_option linter.unusedSectionVars false
include hℓ hX hJ hy
omit hℓ hX hJ hy X in
theorem batch_cases (u : Table ℓ) : u.batch = none ∨ ∃ x, u.batch = some x := by cases u.batch <;> simp
omit hℓ hX hJ hy X in
theorem same_batch {k : OpenCoordinator} {b} (h : k.batch = b) : ({ k with batch := b } : OpenCoordinator) = k := by rw [← h]
omit hℓ hX hJ hy X in
theorem due_unique {u : Table ℓ} {own b i j q i' j' q'} (h : Due O g u own b i j q) (h' : Due O g u own b i' j' q') : i' = i ∧ j' = j ∧ q' = q := by
  obtain ⟨s, n, o, ⟨w, hw, -, e⟩, -⟩ := h
  obtain ⟨s', n', o', ⟨w', hw', -, e'⟩, -⟩ := h'
  obtain rfl : i' = i := Fin.ext (by omega)
  have : j' ∈ ({i', j} : Finset _) := by rw [← s, s']; simp
  obtain rfl : j' = j := by simpa [n'.symm] using this
  obtain rfl : w = w' := Option.mem_unique hw hw'
  rw [e] at e'
  exact ⟨rfl, rfl, (Wait.due.inj e').2.symm⟩
omit hℓ hX hJ hy X in
theorem turn_some {β : Type} {k k' : OpenCoordinator} {u : Table ℓ} {v x} {r : Res β} {P} (hb : u.batch = some x) (hf : u.Fits O g v.val) (h : P x) :
    Turn O g k u v r k' P := by
  unfold Turn
  rw [if_neg (by simp [hb, hf])]
  intro x' hx'
  rw [hb] at hx'
  cases hx'
  exact h
omit hℓ hX hJ hy X in
theorem turn_refused {β : Type} {k : OpenCoordinator} {u : Table ℓ} {v} {P} (h : u.batch = none ∨ ¬ u.Fits O g v.val) :
    Turn (β := β) O g k u v (.Err .Refused) k P := by
  unfold Turn
  rw [if_pos h]
  exact ⟨⟨_, rfl, rfl⟩, rfl⟩
theorem face_pair : ∀ k u (own : U16) (b : Slice U8), IsFace O g J k u → k.request_pair y own b ⦃ r k' =>
    ((∀ i j q, ¬ u.Early O g own (bytes b.val) i j q) → Refuses r .refused ∧ k' = k) ∧
    ∀ i j q, u.Early O g own (bytes b.val) i j q → ∀ x ∈ u.batch, ∃ q' c : Slice U8, bytes q'.val = q ∧ Room q'.length ∧ c.val = b.val.drop 64 ∧
      Inner (IsFace O g J) k' u (host.OpenSession.request_pair x y own q' c) r fun out x' => r = .Ok out ∧
        IsFace O g J k' { u with waits := some fun l => if l = i then .held (bytes c.val) else .due .Pair (bytes out.val), batch := some x' } ⦄ := by
  intro k u own b h
  unfold OpenCoordinator.request_pair
  refine spec_bind (early_spec hℓ h.desk own b) fun r ⟨h1, h2⟩ => ?_
  by_cases hd : ∀ i j q, ¬ Due O g u own (bytes b.val) i j q
  · rw [h1 (.inr hd)]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 ⟨fun _ => ⟨⟨_, rfl, rfl⟩, rfl⟩, fun i j q e => (hd i j q e.2).elim⟩
  simp only [not_forall, not_not] at hd
  obtain ⟨i, j, q, hd⟩ := hd
  obtain ⟨e, rfl, e1, e2, e3, e4, e5⟩ := h2 hy i j q hd
  refine try_ok _ _ ?_
  dsimp only
  obtain hb | ⟨x, hb⟩ := batch_cases u
  · have hk := h.batch.trans hb
    rw [show open_link.request_pair k.batch y own e.request.deref e.value.deref = ok (.Err .Refused, none) by rw [hk]; rfl, bind_tc_ok]
    simp only [Std.uncurry_apply_pair]
    rw [same_batch hk, failed_none hℓ h.desk hk, bind_tc_ok]
    exact (spec_ok _).2 ⟨fun _ => ⟨⟨_, rfl, rfl⟩, rfl⟩, fun i j q e => by have := e.1; rw [hb] at this; cases this⟩
  obtain ⟨t, hx, ht⟩ := h.inner x hb
  have lq : e.request.val.length = q.length := by rw [← e3, Rust.bytes_length]
  have room : Room e.request.deref.length := by unfold Room at e5 ⊢; simp only [Slice.length, deref_val]; omega
  obtain ⟨r, x', er, ⟨t', hx', ht'⟩, ho⟩ := pair_after hJ hx own e.request.deref e.value.deref room
  rw [show open_link.request_pair k.batch y own e.request.deref e.value.deref = ok (r, some x') by
    rw [h.batch, hb]; unfold open_link.request_pair; dsimp only; rw [er, bind_tc_ok]; rfl, bind_tc_ok]
  simp only [Std.uncurry_apply_pair]
  have close {r' : Res Text} {k'} (last : Inner (IsFace O g J) k' u (host.OpenSession.request_pair x y own e.request.deref e.value.deref) r' fun out x' => r' = .Ok out ∧
      IsFace O g J k' { u with waits := some fun l => if l = i then .held (bytes e.value.deref.val) else .due .Pair (bytes out.val), batch := some x' }) :
      ((∀ i j q, ¬ u.Early O g own (bytes b.val) i j q) → Refuses r' .refused ∧ k' = k) ∧
      ∀ i j q, u.Early O g own (bytes b.val) i j q → ∀ x ∈ u.batch, ∃ q' c : Slice U8, bytes q'.val = q ∧ Room q'.length ∧ c.val = b.val.drop 64 ∧
        Inner (IsFace O g J) k' u (host.OpenSession.request_pair x y own q' c) r' fun out x' => r' = .Ok out ∧
          IsFace O g J k' { u with waits := some fun l => if l = i then .held (bytes c.val) else .due .Pair (bytes out.val), batch := some x' } := by
    refine ⟨fun n => (n i j q ⟨by rw [hb]; rfl, hd⟩).elim, fun i' j' q' hd' x₁ h₁ => ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ := due_unique hd hd'.2
    rw [hb] at h₁
    cases h₁
    exact ⟨_, _, by rw [deref_val, e3], room, by rw [deref_val, e2], last⟩
  rcases r with out | a
  · have lo := ho out rfl
    rw [deref_val] at lo
    refine spec_bind (pair_spec hℓ hX h.desk hd e e1 out.deref ⟨fun z => by rw [deref_val] at z; rw [z, List.length_nil] at lo; omega, by
      unfold Room at e5 ⊢; simp only [Slice.length, deref_val]; omega⟩) fun d hd' => (spec_ok _).2 (close ⟨_, _, er, rfl, ?_⟩)
    rw [deref_val] at hd' ⊢
    exact ⟨hd'.with _ _, rfl, h.counts, fun z hz => by cases hz; exact ⟨t', hx', ht' ▸ ht⟩, fun z => (nomatch z), fun z => nomatch z⟩
  · refine spec_bind (failed_spec hℓ hJ (k := { k with batch := some x' }) h.desk h.counts rfl hx' (ht' ▸ ht) a) ?_
    rintro ⟨a', k'⟩ ⟨rfl, hf⟩
    exact (spec_ok _).2 (close ⟨_, _, er, rfl, hf⟩)
omit hℓ hX hJ hy X in
theorem slot_of {u : Table ℓ} {v : List Text} {f} (h : u.Lists v f) {j} (hj : j ∈ u.signers) : u.slot v j = f j := by
  have m : j ∈ listOf u.signers := by simp [hj]
  rw [Table.slot, entry, show owned v = _ from h, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf m]; rfl
omit hℓ hX hJ hy X in
theorem lists_slot {u : Table ℓ} {v : List Text} (h : v.length = u.signers.card) : u.Lists v (u.slot v) := by
  refine List.ext_getElem (by simp [owned, h]) fun m h1 h2 => ?_
  rw [List.getElem_map, Table.slot, entry, (listOf_nodup _).idxOf_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
omit hℓ hX hJ hy X in
theorem owned_inj {a b : List Text} (h : owned a = owned b) : a = b :=
  List.map_injective_iff.2 (fun x y e => alloc.vec.Vec.ext _ _ (Rust.bytes_injective e)) h
omit hℓ hX hJ hy X in
theorem lists_set {u : Table ℓ} {v : List Text} {f} (h : u.Lists v f) {m j} (hj : (listOf u.signers)[m]? = some j) (z : Text) :
    u.Lists (v.set m z) (Function.update f j (bytes z.val)) := by
  have hv : owned v = _ := h
  obtain ⟨hm, ej⟩ := List.getElem?_eq_some_iff.1 hj
  have l : v.length = (listOf u.signers).length := by simpa [owned] using congrArg List.length hv
  refine List.ext_getElem (by simp [owned, l]) fun a h1 h2 => ?_
  have ha : a < (listOf u.signers).length := by simpa using h2
  simp only [owned, List.getElem_map, List.getElem_set]
  split_ifs with c
  · subst c; rw [ej, Function.update_self]
  · rw [Function.update_of_ne fun e => c ((listOf_nodup _).getElem_inj_iff.1 (ej.trans e.symm))]
    have := congrArg (·[a]?) hv
    simp only [owned, List.getElem?_map, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem (l ▸ ha), Option.map_some, Option.some.injEq] at this
    exact this
omit hX hy in
theorem split_peer {k : OpenCoordinator} {u : Table ℓ} (h : IsDesk O g k.d u) (m : Usize) {j} (hj : (listOf u.signers)[m.val]? = some j) (s : Slice Text) {f}
    (hs : u.Lists s.val f) : OpenCoordinator.split k m s ⦃ r s' => if 0 < (f j).length ∧ (f j).length < 4867 then ∃ l : U16, l.val = j.val + 1 ∧ r = .Err (.Party l)
      else Gives r (fun z => bytes z.val = (f j).drop 4867) ∧ u.Lists s'.val (Function.update f j ((f j).take 4867)) ⦄ := by
  obtain ⟨hm, ej⟩ := List.getElem?_eq_some_iff.1 hj
  have hv : owned s.val = _ := hs
  have l : s.val.length = (listOf u.signers).length := by simpa [owned] using congrArg List.length hv
  unfold OpenCoordinator.split
  refine spec_ite (fun c => absurd hm (by scalar_tac)) fun _ => spec_bind (member_spec hℓ h m hj) fun p hp =>
    spec_bind (slice_index s m (by omega)) fun v ev => ?_
  have fj : bytes v.val = f j := by
    have := congrArg (·[m.val]?) hv
    simp only [owned, List.getElem?_map, hj, List.getElem?_eq_getElem (l ▸ hm), Option.map_some, Option.some.injEq] at this
    rw [ev, getElem!_pos _ _ (l ▸ hm), this]
  have lj : v.deref.length = (f j).length := by rw [← fj, Rust.bytes_length, Slice.length, deref_val]
  refine spec_bind (hJ.split p v.deref) fun r hr => ?_
  rw [lj] at hr
  split_ifs at hr with c
  · obtain ⟨a, rfl, ha⟩ := hr
    obtain ⟨p', rfl, e⟩ : ∃ p', a = .Party p' ∧ p'.val = p.val := by cases a <;> simp_all [why]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok, spec_ok]
    exact (if_pos c).mpr ⟨p', e.trans hp, rfl⟩
  obtain ⟨⟨value, rest⟩, rfl, h1, h2⟩ := hr
  refine try_ok _ _ ?_
  dsimp only
  step as ⟨w, back, ew, eb⟩
  refine spec_bind (Slice.update_spec _ m value (by rw [eb, Slice.length, Slice.set_val_eq, List.length_set]; omega)) fun s' es => (spec_ok _).2 ?_
  dsimp only [uncurry']
  rw [if_neg c]
  refine ⟨⟨_, rfl, by rw [← fj, ← Rust.bytes_drop, ← deref_val v, ← h2]⟩, ?_⟩
  rw [es, eb, Slice.set_val_eq, Slice.set_val_eq, List.set_set, ← fj, ← Rust.bytes_take, ← deref_val v, ← h1]
  exact lists_set hs hj value
theorem face_revealed : ∀ k u v, IsFace O g J k u → k.revealed y v ⦃ r k' => Turn O g k u v r k' fun x =>
    ((∀ j, ¬ u.Peer j) → ∃ w, u.Holds w (u.value v.val) ∧ Inner (IsFace O g J) k' u (OpenSession.revealed x y w) r fun out x' =>
      Gives r (·.val = out.val) ∧ IsFace O g J k' { u with waits := some fun j => .due .Sign (u.slot out.val j), batch := some x' }) ∧
    ∀ j, u.Peer j → let b := u.value v.val j
      if 0 < b.length ∧ b.length < 4867 then ∃ l : U16, l.val = j.val + 1 ∧ r = .Err (.Party l) ∧ Failed (IsFace O g J) k' u (.Party l) x else
      ∃ w, u.Holds w (Function.update (u.value v.val) j (b.take 4867)) ∧ Inner (IsFace O g J) k' u (OpenSession.revealed x y w) r fun out x' =>
        Gives r (fun z => u.Lists z.val (Function.update (u.slot out.val) j [])) ∧
        IsFace O g J k' { u with waits := some fun l => if l = j then .held (b.drop 4867) else .due .Sign (u.slot out.val l), batch := some x' } ⦄ := by
  intro k u v h
  unfold OpenCoordinator.revealed
  refine spec_bind (take_spec hℓ h.desk v) fun r hr => ?_
  by_cases hf : u.Fits O g v.val
  swap
  · rw [if_neg fun a => hf a.2] at hr
    subst hr
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 (turn_refused (.inr hf))
  rw [if_pos ⟨hy, hf⟩] at hr
  obtain ⟨w, rfl, hw⟩ := hr
  refine try_ok _ _ ?_
  dsimp only
  refine spec_bind (paired_spec hℓ h.desk) fun m ⟨m1, m2⟩ => ?_
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
  have card := signers_card hℓ h.desk.perm
  have size := line_sizes hℓ
  by_cases hp : ∀ j, ¬ u.Peer j
  · have lw : w.val.length = m.val := by
      rw [m1 hp]
      unfold Table.Holds at hw
      split_ifs at hw ⊢
      · simpa [owned, card] using congrArg List.length (show owned _ = _ from hw)
      · rw [deref_val] at hw; rw [hw]; rfl
    rw [show OpenCoordinator.split k m w.slice = ok (.Ok (alloc.vec.Vec.new U8), w.slice) by
      unfold OpenCoordinator.split; exact if_pos (show w.slice.len ≤ m from by have : w.slice.val.length = m.val := lw; scalar_tac), bind_tc_ok]
    simp only [Std.uncurry_apply_pair]
    obtain hb | ⟨x, hb⟩ := batch_cases u
    · have hk := h.batch.trans hb
      rw [show open_link.revealed k.batch y w.deref = ok (.Err .Refused, none) by rw [hk]; rfl, bind_tc_ok]
      simp only [Std.uncurry_apply_pair]
      rw [same_batch hk, failed_none hℓ h.desk hk, bind_tc_ok]
      exact (spec_ok _).2 (turn_refused (.inl hb))
    obtain ⟨t, hx, ht⟩ := h.inner x hb
    obtain ⟨r, x', er, ⟨t', hx', ht'⟩, ho⟩ := revealed_after hJ hx hℓ w.deref
    rw [show open_link.revealed k.batch y w.deref = ok (r, some x') by
      rw [h.batch, hb]; unfold open_link.revealed; dsimp only; rw [er, bind_tc_ok]; rfl, bind_tc_ok]
    simp only [Std.uncurry_apply_pair]
    rcases r with out | a
    · obtain ⟨-, lo, ro⟩ := ho out rfl
      refine spec_bind (ask_spec hℓ hX h.desk .Sign nofun out.deref (by rw [Slice.length, deref_val, lo]) (by rwa [deref_val])) fun d hd => ?_
      rw [deref_val] at hd
      rw [if_neg (by scalar_tac), bind_tc_ok]
      refine spec_bind (requests_spec hℓ hd rfl) fun z hz => (spec_ok _).2 (turn_some hb hf ⟨fun _ => ⟨_, hw, _, _, er, ⟨_, rfl, ?_⟩, ?_⟩, fun j hj => (hp j hj).elim⟩)
      · exact owned_inj (hz.trans (lists_slot (u := u) (lo.trans card.symm)).symm)
      · exact ⟨hd.with _ _, rfl, h.counts, fun z hz => by cases hz; exact ⟨t', hx', ht' ▸ ht⟩, fun z => (nomatch z), fun z => nomatch z⟩
    · refine spec_bind (failed_spec hℓ hJ (k := { k with batch := some x' }) h.desk h.counts rfl hx' (ht' ▸ ht) a) ?_
      rintro ⟨a', k'⟩ ⟨rfl, hf'⟩
      exact (spec_ok _).2 (turn_some hb hf ⟨fun _ => ⟨_, hw, _, _, er, rfl, hf'⟩, fun j hj => (hp j hj).elim⟩)
  simp only [not_forall, not_not] at hp
  obtain ⟨j, hj⟩ := hp
  obtain hb | ⟨x, hb⟩ := batch_cases u
  · exact (h.unpaired hb j hj).elim
  obtain ⟨t, hx, ht⟩ := h.inner x hb
  have some_waits : u.waits.isSome := by obtain ⟨-, w, hw, -⟩ := hj; rw [hw]; rfl
  have hl : u.Lists w.slice.val (u.value v.val) := by
    unfold Table.Holds at hw
    rwa [if_pos some_waits, deref_val] at hw
  have hm := m2 j hj
  refine spec_bind (split_peer hℓ hJ h.desk m hm w.slice hl) ?_
  rintro ⟨r, s⟩ hr
  dsimp only [uncurry'] at hr
  simp only [Std.uncurry_apply_pair]
  have alone {P : Fin ℓ.n → Prop} {Q : Prop} (p : P j) : ((∀ j, ¬ u.Peer j) → Q) ∧ ∀ j, u.Peer j → P j :=
    ⟨fun n => (n j hj).elim, fun j' hj' => h.desk.one j j' hj hj' ▸ p⟩
  split_ifs at hr with c
  · obtain ⟨l, el, rfl⟩ := hr
    refine spec_bind (failed_spec hℓ hJ h.desk h.counts (h.batch.trans hb) hx ht (.Party l)) ?_
    rintro ⟨a', k'⟩ ⟨rfl, hf'⟩
    exact (spec_ok _).2 (turn_some hb hf (alone ((if_pos c).mpr ⟨l, el, rfl, hf'⟩)))
  obtain ⟨⟨rest, rfl, er'⟩, hs⟩ := hr
  dsimp only
  have hs' : u.Holds (alloc.vec.Vec.mk s).deref (Function.update (u.value v.val) j ((u.value v.val j).take 4867)) := by
    unfold Table.Holds
    rw [if_pos some_waits, deref_val]
    exact hs
  obtain ⟨r, x', er, ⟨t', hx', ht'⟩, ho⟩ := revealed_after hJ hx hℓ (alloc.vec.Vec.mk s).deref
  rw [show open_link.revealed k.batch y (alloc.vec.Vec.mk s).deref = ok (r, some x') by
    rw [h.batch, hb]; unfold open_link.revealed; dsimp only; rw [er, bind_tc_ok]; rfl, bind_tc_ok]
  simp only [Std.uncurry_apply_pair]
  rcases r with out | a
  · obtain ⟨ls, lo, ro⟩ := ho out rfl
    refine spec_bind (ask_spec hℓ hX h.desk .Sign nofun out.deref (by rw [Slice.length, deref_val, lo]) (by rwa [deref_val])) fun d hd => ?_
    rw [deref_val] at hd
    have lt : m.val < (alloc.vec.Vec.mk s).val.length := by
      have := (List.getElem?_eq_some_iff.1 hm).1
      rw [listOf_length, card] at this
      rw [Slice.length, deref_val] at ls
      omega
    rw [if_pos (by scalar_tac)]
    refine spec_bind (hold_spec hℓ hd rfl m hm (by rintro ⟨-, _, ⟨⟩, _, ⟨⟩⟩) rest) fun d' hd' => ?_
    rw [er'] at hd'
    refine spec_bind (requests_spec hℓ hd' rfl) fun z hz => (spec_ok _).2 (turn_some hb hf (alone ((if_neg c).mpr ⟨_, hs', _, _, er, ⟨_, rfl, ?_⟩, ?_⟩)))
    · refine hz.trans (List.map_congr_left fun l _ => ?_)
      by_cases e : l = j
      · rw [if_pos e, e, Function.update_self]; rfl
      · rw [if_neg e, Function.update_of_ne e]; rfl
    · exact ⟨hd'.with _ _, rfl, h.counts, fun z hz => by cases hz; exact ⟨t', hx', ht' ▸ ht⟩, fun z => (nomatch z), fun z => nomatch z⟩
  · refine spec_bind (failed_spec hℓ hJ (k := { k with batch := some x' }) h.desk h.counts rfl hx' (ht' ▸ ht) a) ?_
    rintro ⟨a', k'⟩ ⟨rfl, hf'⟩
    exact (spec_ok _).2 (turn_some hb hf (alone ((if_neg c).mpr ⟨_, hs', _, _, er, rfl, hf'⟩)))
theorem face_signed : ∀ k u v, IsFace O g J k u → k.signed y v ⦃ r k' => Turn O g k u v r k' fun x => ∃ w, u.Holds w (u.value v.val) ∧
    Inner (IsFace O g J) k' u (OpenSession.signed x y w) r fun sig x' => r = .Ok sig ∧
      ∃ s, OpenSession.suspects x' = ok s ∧ Closed (IsFace O g J) k' (u.ended ∅ (if sig.isSome then ∅ else parts ℓ s)) x' ⦄ := by
  intro k u v h
  unfold OpenCoordinator.signed
  refine spec_bind (take_spec hℓ h.desk v) fun r hr => ?_
  by_cases hf : u.Fits O g v.val
  swap
  · rw [if_neg fun a => hf a.2] at hr
    subst hr
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 (turn_refused (.inr hf))
  rw [if_pos ⟨hy, hf⟩] at hr
  obtain ⟨w, rfl, hw⟩ := hr
  refine try_ok _ _ ?_
  dsimp only
  obtain hb | ⟨x, hb⟩ := batch_cases u
  · have hk := h.batch.trans hb
    rw [show open_link.signed k.batch y w.deref = ok (.Err .Refused, none) by rw [hk]; rfl, bind_tc_ok]
    simp only [Std.uncurry_apply_pair]
    rw [same_batch hk, failed_none hℓ h.desk hk, bind_tc_ok]
    exact (spec_ok _).2 (turn_refused (.inl hb))
  obtain ⟨t, hx, ht⟩ := h.inner x hb
  obtain ⟨r, x', er, t', hx', ht'⟩ := signed_after hJ hx w.deref
  rw [show open_link.signed k.batch y w.deref = ok (r, some x') by
    rw [h.batch, hb]; unfold open_link.signed; dsimp only; rw [er, bind_tc_ok]; rfl, bind_tc_ok]
  simp only [Std.uncurry_apply_pair]
  rcases r with sig | a
  · obtain ⟨s, es, hs⟩ := spec_imp_exists (hJ.suspects x' t' hx')
    have zero : (0#u16).val = setNo (∅ : Finset (Fin ℓ.n)) := by simp [setNo]
    have last (s' : U16) (P) (hP : s'.val = setNo P) (e : P = if sig.isSome then ∅ else parts ℓ s) :
        (do let d ← link.Desk.end k.d 0#u16 s'
            let k' ← OpenCoordinator.close { k with d, batch := some x' }
            ok ((.Ok sig : Res (Option Text)), k')) ⦃ r k' => Turn O g k u v r k' fun x => ∃ w, u.Holds w (u.value v.val) ∧
          Inner (IsFace O g J) k' u (OpenSession.signed x y w) r fun sig x' => r = .Ok sig ∧
            ∃ s, OpenSession.suspects x' = ok s ∧ Closed (IsFace O g J) k' (u.ended ∅ (if sig.isSome then ∅ else parts ℓ s)) x' ⦄ := by
      refine spec_bind (end_spec hℓ h.desk 0#u16 s' hP) fun d hd => ?_
      rw [parts_setNo zero, e] at hd
      refine spec_bind (close_spec hℓ hJ (k := { k with d, batch := some x' }) hd rfl rfl hx') fun k' hk' => (spec_ok _).2 ?_
      exact turn_some hb hf ⟨_, hw, _, _, er, rfl, s, es, hk'⟩
    refine spec_ite (fun c => last _ ∅ zero (if_pos c).symm) fun c => ?_
    rw [show open_link.suspects_of (some x') = ok s from es, bind_tc_ok]
    exact last s _ hs ((parts_setNo hs).symm.trans (if_neg c).symm)
  · refine spec_bind (failed_spec hℓ hJ (k := { k with batch := some x' }) h.desk h.counts rfl hx' (ht' ▸ ht) a) ?_
    rintro ⟨a', k'⟩ ⟨rfl, hf'⟩
    exact (spec_ok _).2 (turn_some hb hf ⟨_, hw, _, _, er, rfl, hf'⟩)
theorem face_foreign : ∀ k u (y' : group.Group) names v salts ctx msg aud own b, IsFace O g J k u → dig y'.gid ≠ g.gid →
    k.answers y' own b ⦃ a => a = false ⦄ ∧ k.offer y' names ⦃ r k' => Refuses r .refused ∧ k' = k ⦄ ∧
    k.begin y' v salts ⦃ r k' => Refuses r .refused ∧ k' = k ⦄ ∧ k.committed y' v ⦃ r k' => Refuses r .refused ∧ k' = k ⦄ ∧
    k.request_pair y' own b ⦃ r k' => Refuses r .refused ∧ k' = k ⦄ ∧ k.revealed y' v ⦃ r k' => Refuses r .refused ∧ k' = k ⦄ ∧
    k.signed y' v ⦃ r k' => Refuses r .refused ∧ k' = k ⦄ ∧
    k.reveal y' ctx msg aud ⦃ r k' => Refuses r .refused ∧ k' = k ⦄ := by
  intro k u y' names v salts ctx msg aud own b h hn
  have take : link.Desk.take k.d y' v = ok (.Err .Refused) := by
    obtain ⟨r, e, hr⟩ := spec_imp_exists (take_spec (y := y') hℓ h.desk v)
    rw [if_neg fun a => hn a.1] at hr
    rw [e, hr]
  have early : link.Desk.early k.d y' own b = ok (.Err .Refused) := by
    obtain ⟨r, e, hr, -⟩ := spec_imp_exists (early_spec (y := y') hℓ h.desk own b)
    rw [e, hr (.inl hn)]
  refine ⟨spec_mono (answers_spec hℓ h.desk own b) fun a ha => Bool.eq_false_iff.2 fun c => hn (ha.1 c).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold OpenCoordinator.offer
    refine spec_ite (fun _ => (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, rfl⟩) fun _ => ?_
    simp only [lift, bind_tc_ok]
    rw [offer_refused hℓ h.desk names _ _ (.inl hn), bind_tc_ok]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, rfl⟩
  · unfold OpenCoordinator.begin
    refine spec_ite (fun _ => (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, rfl⟩) fun _ => ?_
    rw [take, bind_tc_ok]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, rfl⟩
  · unfold OpenCoordinator.committed
    rw [take, bind_tc_ok]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, rfl⟩
  · unfold OpenCoordinator.request_pair
    rw [early, bind_tc_ok]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, rfl⟩
  · unfold OpenCoordinator.revealed
    rw [take, bind_tc_ok]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, rfl⟩
  · unfold OpenCoordinator.signed
    rw [take, bind_tc_ok]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, rfl⟩
  unfold OpenCoordinator.reveal
  obtain hb | ⟨x, hb⟩ := batch_cases u
  · have hk := h.batch.trans hb
    rw [show open_link.reveal k.batch y' ctx msg aud = ok (.Err .Refused, none) by rw [hk]; rfl, bind_tc_ok]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok, same_batch hk]
    exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, rfl⟩
  obtain ⟨t, hx, ht⟩ := h.inner x hb
  obtain ⟨⟨r, x'⟩, er, ⟨a, rfl, ha⟩, hx'⟩ := spec_imp_exists (hJ.foreign x t y' v ctx msg aud own b b hx hn).2.1
  rw [show open_link.reveal k.batch y' ctx msg aud = ok (.Err a, some x') by
    rw [h.batch, hb]; unfold open_link.reveal; dsimp only; rw [er, bind_tc_ok]; rfl, bind_tc_ok]
  refine try_err _ _ ?_
  dsimp only; rw [Sess.residual, bind_tc_ok]
  exact (spec_ok _).2 ⟨⟨_, rfl, ha⟩, by rw [reveal_still er, ← h.batch.trans hb]⟩
end Rime.Tie.OpenTie.Face
