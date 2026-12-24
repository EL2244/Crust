import Refine.MoulinHelped.Proof.Coordinator.Take
import Refine.MoulinHelped.Proof.Short.State
open MoulinMajority MoulinHelped MoulinHelped.ByteBlame
/-! # The sums over the senders of one field -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {l : Link G} {w : Words G} {S s : List (Party G)} {ms : Messages} {g : group.Group} {F : Form} {U : Finset (Party G)}

/-- The words of the parties s, and an empty message from each other party. -/
def alone (s : List (Party G)) (w : Words G) : Words G := fun j => if j ∈ s then w j else some []
theorem senders_spec {c : wire.Field} {f} (hc : FieldIs l c f) (hg : GroupIs g l.task) (h : Hears l.task ms w) :
    moulin_helped.coordinator.senders c g ms ⦃ v => Hears l.task v.deref (alone (f.senders l.task) w) ⦄ := by
  have sz := hg.sound.size_le
  unfold moulin_helped.coordinator.senders moulin_helped.coordinator.senders_loop
  refine spec_bind hg.size_spec fun n en => index_loop _ (fun k (v : alloc.vec.Vec (Option (alloc.vec.Vec U8))) =>
    v.val.map (·.map (bytes ·.val)) = ((partyList l.task).take k).map (alone (f.senders l.task) w)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' v hk e I
    have hk : k.val < (partyList l.task).length := by omega
    have lv : v.val.length = k.val := by simpa [hk.le] using congrArg List.length I
    have pl := hg.sound.placeOf_at hk
    have hw := h _ (List.getElem_mem hk)
    rw [show (l.task.partyList ++ l.task.receiverList).idxOf _ = k.val from pl] at hw
    have last {u : List (Option (alloc.vec.Vec U8))} (o) (eu : u = v.val ++ [o]) (eo : o.map (bytes ·.val) = alone (f.senders l.task) w (partyList l.task)[k.val]) :
        u.map (·.map (bytes ·.val)) = ((partyList l.task).take (k.val + 1)).map (alone (f.senders l.task) w) := by
      rw [eu, List.take_succ_eq_append_getElem hk, List.map_append, List.map_append, I, List.map_singleton, List.map_singleton, eo]
    simp only [moulin_helped.coordinator.senders_loop.body, e, bind_tc_ok]
    refine spec_bind (alloc.vec.Vec.push_spec v _ (by scalar_tac)) fun u eu => spec_bind (has_spec _ k) fun b eb => ?_
    rw [deref_val, hc.senders, ← pl, placeOf_mem (List.getElem_mem hk)] at eb
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, last _ eu (by rw [alone, if_neg (mt eb.2 ‹_›)]; rfl)⟩
    have m := eb.1 ‹_›
    have lu : k.val < u.val.length := by simp [eu, lv]
    have put (o) : (u.set k o).val = v.val ++ [o] := by simp [eu, ← lv]
    refine spec_bind (heard_eq ms k) ?_
    rintro ⟨y, c⟩ ⟨ey, ec⟩
    rw [← hw] at ey ec
    simp only [uncurry_apply_pair]
    split <;> rename_i z <;> step as ⟨_, back, _, eb'⟩ <;> refine ⟨_, rfl, last _ (eb' ▸ put _) ?_⟩ <;> rw [alone, if_pos m] <;>
      cases x : w (partyList l.task)[k.val] <;> simp_all
  · intro it it' v e I
    simp only [moulin_helped.coordinator.senders_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun j hj => ?_⟩
    rw [en, List.take_length] at I
    have := congrArg (·[placeOf l.task j]?) I
    simp only [List.getElem?_map, party_at hj, Option.map_some] at this
    rw [deref_val, show (l.task.partyList ++ l.task.receiverList).idxOf j = placeOf l.task j from rfl]
    cases x : v.val[placeOf l.task j]? <;> simp_all
/-- The parties U of a batch stand alone in a round. -/
theorem among_olds {t : MoulinHelped.Task G} (hb : ∃ S key K, t = .batch S key K) (hU : U ⊆ t.parties) : (t.among U).partyList = t.partyList.filter (· ∈ U) := by
  obtain ⟨S, key, K, rfl⟩ := hb
  exact List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm) (pairwise_sort _ _) ((pairwise_sort _ _).filter _)
    ((List.perm_ext_iff_of_nodup (sort_nodup _ _) ((sort_nodup _ _).filter _)).2 fun j => by simpa [Task.among, Task.partyList, Task.parties] using @hU j)
theorem formal_only (hb : ∃ S key K, l.task = .batch S key K) (hU : U ⊆ l.task.parties) (e : l.fields = [.sum s F]) (hs : s = l.task.partyList.filter (· ∈ U)) :
    formal l (alone s w) S = ByteBlame.sortMessages { l with task := l.task.among U } w (fun j d => (ByteBlame.parts l j d).isSome) S := by
  have bl (j d) : complainedOf { l with task := l.task.among U } j d S = complainedOf l j d S := by obtain ⟨_, _, _, c⟩ := hb; simp only [complainedOf, c]; rfl
  have pn (j) (hj : j ∉ s) : ByteBlame.parts l j [] ≠ none := by simp [ByteBlame.parts, e, sentForm, Field.senders, hj, cutBy, pieces]
  have m (j) (hj : j ∈ l.task.partyList) : j ∈ s ↔ j ∈ U := by simp [hs, hj]
  simp only [formal, ByteBlame.sortMessages, among_olds hb hU, bl, List.filter_filter, List.filterMap_filter, Finding.mk.injEq, and_true]
  refine ⟨List.filter_congr fun j hj => ?_, List.filterMap_congr fun j hj => ?_, List.filter_congr fun j hj => ?_⟩ <;>
    by_cases c : j ∈ s <;> simp [alone, c, ← m j hj, blamed_nil, pn]
theorem sumsOf_eq (e : l.fields = [.sum s F]) {j} (hj : j ∈ s) (h : Parted l j (cutAll l (alone s w) j)) :
    MoulinHelped.unpack F (entryOf (cutAll l (alone s w) j) 0) = sumsOf l w j := by
  have h0 : l.fields[0]? = some (.sum s F) := by rw [e]; rfl
  rw [← (h.entry_values h0 hj rfl).2, ← h.values h0 (q := fun | .sum _ f => some f | _ => none) rfl nofun]
  simp only [sumsOf, cutAll, alone, if_pos hj]
  rfl
theorem back_eq (T : Type) (a : coordinator.Failure) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
    T (core.convert.FromSame coordinator.Failure) (.Err a) = ok (.Err a) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
/-- A form with at most one vector in each field, mod P first. -/
def Paired (F : Form) (n : ℕ × ℕ) : Prop := F = [(false, n.1), (true, n.2)] ∨ F = [(true, n.2)] ∧ n.1 = 0 ∨ F = [(false, n.1)] ∧ n.2 = 0
theorem sums_spec (ok : RoundOk l) (hb : ∃ S key K, l.task = .batch S key K) (hU : U ⊆ l.task.parties) (e : l.fields = [.sum s F])
    (hs : s = l.task.partyList.filter (· ∈ U)) {n} (hF : Paired F n) {fields : Slice wire.Field} (hf : FieldsAre l fields.val) (hg : GroupIs g l.task)
    {set : Slice U8} (hS : SetIs set l.task S) (h : Hears l.task ms w) : moulin_helped.coordinator.sums fields g set ms ⦃ r =>
      let y := ByteBlame.sortMessages { l with task := l.task.among U } w (fun j d => (ByteBlame.parts l j d).isSome) S
      if y.Nonempty then ∃ f, r = .Err (.Found f) ∧ Tells l.task f y else ∃ b, r = .Ok b ∧ Short.Both b n (s.map (sumsOf l w)).sum ⦄ := by
  have h0 : l.fields[0]? = some (.sum s F) := by rw [e]; rfl
  have hw := ok.sound.max
  obtain ⟨l0, hc⟩ := forall₂_at hf h0
  unfold moulin_helped.coordinator.sums
  step as ⟨c, ec⟩
  replace hc : FieldIs l c (.sum s F) := ec ▸ hc
  refine spec_bind (senders_spec hc hg h) fun v hv => spec_bind (take_spec ok (by simp [e]) hf hg hS hv) fun r hr => ?_
  rw [show (Field.sum s F).senders l.task = s from rfl, formal_only hb hU e hs] at hr
  split_ifs at hr ⊢
  · obtain ⟨f, rfl, a⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, back_eq]
    exact (spec_ok _).2 ⟨f, rfl, a⟩
  obtain ⟨cuts, rfl, hc'⟩ := hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  have z : ∃ a : alloc.vec.Vec pack.Vector, c.entry.val[0]? = some a ∧ List.Forall₂ FormIs a.val F := by
    have := hc.entry; have ne := ok.sound.olds_pos.1
    match hx : c.entry.val, hy : partyList l.task, this with
    | _, [], _ => simp [partyList] at hy; simp [hy.1] at ne
    | a :: _, _ :: _, .cons u _ => exact ⟨a, rfl, by simpa [ShapesAre, entryShape, List.forall₂_map_right_iff, ShapeIs] using u⟩
  obtain ⟨a, ea, ha⟩ := z
  obtain ⟨la, ea⟩ := List.getElem?_eq_some_iff.1 ea
  step as ⟨form, ef⟩
  obtain rfl : form = a := ef.trans ea
  set Z := (s.map (sumsOf l w)).sum with eZ
  have sm := (ok.small _ (List.mem_of_getElem? h0) l.party).2.1
  rw [show entryShape l.task l.n l.party (.sum s F) = F.map .inl from rfl, shapeSize_inl] at sm
  have one {T : Type} {I : field.Scalar T} {b} {L : Laws I (modulus b)} (D : Side L b) {i : ℕ} {cnt} (hi : F[i]? = some (b, cnt)) {st : Usize}
      (hst : st.val = Form.size (F.take i)) {x} (hx : FormIs x (b, cnt)) :
      wire.sum I cuts.deref c.from.deref 0#usize st x ⦃ r => HoldsIn L b r.val cnt (skip (Form.span (F.take i)) Z) ⦄ := by
    refine spec_mono (sum_spec D ok (cuts := cuts.deref) (by rwa [deref_val]) h0 rfl (fun _ => rfl) (by rw [deref_val]; exact hc.senders)
      (n := 0) rfl hi hst hx) fun r hr => ?_
    rwa [show (Field.sum s F).senders l.task = s from rfl, List.map_congr_left fun j hj =>
      sumsOf_eq e hj (hc'.parted j ((ok.senders _ (List.mem_of_getElem? h0)).2 hj))] at hr
  have lp : moulin_helped.coordinator.sums_loop ⟨0#usize, form.len⟩ c.from cuts form (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize ⦃ b =>
      Short.Both b n Z ⦄ := by
    unfold moulin_helped.coordinator.sums_loop
    refine index_loop _ (fun k (b : alloc.vec.Vec U64 × alloc.vec.Vec U32 × Usize) => b.2.2.val = Form.size (F.take k) ∧
      Short.Both (b.1, b.2.1) (Form.span (F.take k)) Z) _ _ _ _ (by simp) ⟨rfl, ⟨rfl, nofun⟩, rfl, nofun⟩ ?_ ?_
    · rintro k it it' ⟨p, q, st⟩ hk ek ⟨I, Ip, Iq⟩
      have hk : k.val < F.length := by simpa [ha.length_eq] using hk
      obtain ⟨lk, hx⟩ := forall₂_at ha (List.getElem?_eq_getElem hk)
      have ap (A B : Form) : Form.size (A ++ B) = Form.size A + Form.size B := by simp only [Form.size, List.map_append, List.sum_append]
      have sz : Form.size (F.take (k.val + 1)) = Form.size (F.take k.val) + Form.size [F[k.val]] ∧ Form.size (F.take (k.val + 1)) ≤ Form.size F :=
        ⟨by rw [← ap, List.take_succ_eq_append_getElem hk], by
          conv_rhs => rw [← List.take_append_drop (k.val + 1) F, ap]
          exact Nat.le_add_right ..⟩
      simp only [moulin_helped.coordinator.sums_loop.body, ek, bind_tc_ok]
      step as ⟨x, ex⟩
      step as ⟨v0, e0⟩
      replace hx : FormIs x F[k.val] := ex ▸ hx
      have last (p' : alloc.vec.Vec U64) (q' : alloc.vec.Vec U32) (h' : Short.Both (p', q') (Form.span (F.take (k.val + 1))) Z) : (do
          let y ← form.index_usize k
          let i ← pack.Vector.len y
          let st' ← st + i
          Result.ok (cont (it', p', q', st')) : Result (ControlFlow _ (alloc.vec.Vec U64 × alloc.vec.Vec U32))) ⦃ r => ∃ b, r = cont (it', b) ∧
            b.2.2.val = Form.size (F.take (k.val + 1)) ∧ Short.Both (b.1, b.2.1) (Form.span (F.take (k.val + 1))) Z ⦄ := by
        step as ⟨y, ey⟩
        refine spec_bind (Bits.form_len_spec (x := F[k.val]) (by rw [ey, ← ex]; exact hx) (by omega)) fun i ei => ?_
        step as ⟨st', es⟩
        exact ⟨_, rfl, by dsimp only at I ⊢; omega, h'⟩
      rcases hk' : F[k.val] with ⟨b, cnt⟩
      rw [hk'] at hx
      have at' : F[k.val]? = some (b, cnt) := by rw [List.getElem?_eq_getElem hk, hk']
      have md : x.modulus = v0.modulus ↔ b = false := by
        rw [UScalar.eq_equiv, hx.2.2, e0.2.2]; cases b <;> simp [modulus]
      have sp : Form.span (F.take (k.val + 1)) = Form.span (F.take k.val) + span (b, cnt) ∧
          (if b then (Form.span (F.take k.val)).2 else (Form.span (F.take k.val)).1) = 0 := by
        rcases hF with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hk0 : k.val with _ | _ | _ <;> simp only [hk0] at at' <;>
          first | (cases at'; simp [Form.span, span]) | cases at'
      cases b
      · rw [if_pos (md.2 rfl), bind_assoc]
        step as ⟨y, ey⟩
        refine spec_bind (one side_p at' I (by rw [ey, ← ex]; exact hx)) fun p' hp => ?_
        refine last p' q ⟨?_, by simpa [sp.1, span] using Iq⟩
        have z : (Form.span (F.take k.val)).1 = 0 := sp.2
        rw [sp.1, show (Form.span (F.take k.val) + span (false, cnt)).1 = cnt by simp [span, z]]
        exact ((Short.holds_in (b := false)).2 hp).congr fun i _ => by simp only [skip, z, Nat.zero_add]; rfl
      · rw [if_neg (by simpa using md), bind_assoc]
        step as ⟨y, ey⟩
        refine spec_bind (one side_q at' I (by rw [ey, ← ex]; exact hx)) fun q' hq => ?_
        refine last p q' ⟨by simpa [sp.1, span] using Ip, ?_⟩
        have z : (Form.span (F.take k.val)).2 = 0 := sp.2
        rw [sp.1, show (Form.span (F.take k.val) + span (true, cnt)).2 = cnt by simp [span, z]]
        exact ((Short.holds_in (b := true)).2 hq).congr fun i _ => by simp only [skip, z, Nat.zero_add]; rfl
    · rintro it it' ⟨p, q, st⟩ ek ⟨-, I⟩
      simp only [moulin_helped.coordinator.sums_loop.body, ek, bind_tc_ok]
      rw [show form.len.val = F.length by simpa using ha.length_eq, List.take_length] at I
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rcases hF with rfl | ⟨rfl, c0⟩ | ⟨rfl, c0⟩
      exacts [by simpa [Form.span, span, Short.Both] using I, by simpa [Form.span, span, Short.Both, c0] using I,
        by simpa [Form.span, span, Short.Both, c0] using I]
  refine spec_bind lp ?_
  rintro ⟨p, q⟩ hb'
  simp only [uncurry_apply_pair, Moulin.secret_new, bind_tc_ok]
  exact (spec_ok _).2 ⟨_, rfl, hb'⟩
end Refine.Helped.Coordinator
