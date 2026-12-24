import Refine.SeedEngineFirm.Statement.Record
import Refine.SeedEngineFirm.Proof.Mirror.Named
import Refine.SeedEngineFirm.Proof.Account.Forms
import Refine.SeedEngine.Proof.Plan.Decode
/-! # The places of Open and their replies -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Common (Bytes)
namespace Record
variable {P : Plan}

def pairs (l : List (Usize × Place)) : List (ℕ × ℕ) := l.map fun a => (a.1.val, a.2.val)
/-- The places of some last masks whose replies are in after round r. -/
def opened (P : Plan) (r c : ℕ) (l : List program.firm.Last) : List (ℕ × ℕ) :=
  ((l.map (·.place.val)).filter fun p => (step P p).round.val ≤ r).map (c, ·)
theorem opened_length (r c l) : (opened P r c l).length ≤ l.length := by simpa [opened] using List.length_filter_le _ (l.map (·.place.val))
theorem opens_of_spec (lasts : Slice program.firm.Last) (c r : Usize) (out : alloc.vec.Vec _) (h : ∀ a ∈ lasts.val, a.place.val < P.steps.val.length)
    (ho : out.val.length + lasts.val.length ≤ Usize.max) :
    firm.account.record.opens_of P lasts c r out ⦃ o => pairs o.val = pairs out.val ++ opened P r.val c.val lasts.val ⦄ := by
  unfold firm.account.record.opens_of firm.account.record.opens_of_loop
  refine Batch.Proof.list_loop lasts.val _ (fun l (o : alloc.vec.Vec _) => pairs o.val = pairs out.val ++ opened P r.val c.val l) _ _ _ (by simp)
    (by simp [opened]) ?_ ?_
  · intro i it it' o hi e ho _
    have := opened_length (P := P) r.val c.val (lasts.val.take i.val)
    have := congrArg List.length ho
    simp only [pairs, List.length_map, List.length_append] at this
    have : (lasts.val.take i.val).length = i.val := by simp; omega
    simp only [firm.account.record.opens_of_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step with round_spec P a.place (h a (ha ▸ List.getElem_mem hi)) as ⟨k, hk⟩
    split
    · have : (step P a.place.val).round.val ≤ r.val := by scalar_tac
      step as ⟨o', ho'⟩
      exact ⟨_, rfl, by simp [ho', pairs, opened, ← ha, List.filter_append, this] at ho ⊢; simp [ho]⟩
    · have : ¬ (step P a.place.val).round.val ≤ r.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by simpa [opened, ← ha, List.filter_append, this] using ho⟩
  · intro it it' o e ho
    simp only [firm.account.record.opens_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩
theorem flat_le {α β : Type} {f : α → List β} {n : ℕ} {l : List α} (h : ∀ a ∈ l, (f a).length ≤ n) : (l.flatMap f).length ≤ n * l.length := by
  rw [List.length_flatMap, mul_comm, ← List.length_map (f := fun a => (f a).length)]
  exact List.sum_le_card_nsmul _ _ (List.forall_mem_map.2 h)
theorem opens_in_spec (tests : Slice program.firm.Test) (c r : Usize) (out : alloc.vec.Vec _)
    (h : ∀ t ∈ tests.val, t.lasts.val.length ≤ 32 ∧ ∀ a ∈ t.lasts.val, a.place.val < P.steps.val.length)
    (ho : out.val.length + 32 * tests.val.length ≤ Usize.max) : firm.account.record.opens_in P tests c r out ⦃ o =>
      pairs o.val = pairs out.val ++ tests.val.flatMap fun t => opened P r.val c.val t.lasts.val ⦄ := by
  unfold firm.account.record.opens_in firm.account.record.opens_in_loop
  refine Batch.Proof.list_loop tests.val _ (fun l (o : alloc.vec.Vec _) => pairs o.val = pairs out.val ++ l.flatMap fun t => opened P r.val c.val t.lasts.val)
    _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ho _
    have := flat_le (l := tests.val.take i.val) fun t m => (opened_length (P := P) r.val c.val _).trans (h t (List.mem_of_mem_take m)).1
    have := congrArg List.length ho
    simp only [pairs, List.length_map, List.length_append, List.length_take] at *
    simp only [firm.account.record.opens_in_loop.body, e, bind_tc_ok]
    step as ⟨t, ht⟩
    obtain ⟨t1, t2⟩ := h t (ht ▸ List.getElem_mem hi)
    step with opens_of_spec t.lasts.deref c r o (by simpa using t2) (by simp; omega) as ⟨o', ho'⟩
    exact ⟨_, rfl, by simp [pairs, ← ht] at ho' ⊢; simp [ho', ho]⟩
  · intro it it' o e ho
    simp only [firm.account.record.opens_in_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩
theorem checks_le (h : OpensOk P) (r) {l : List program.firm.Tallied} (hl : ∀ c ∈ l, c ∈ tallies P) :
    (l.zipIdx.flatMap fun c => c.1.tests.val.flatMap fun t => opened P r c.2 t.lasts.val).length ≤ 128 * l.length := by
  rw [← List.length_zipIdx (l := l) (i := 0)]
  refine flat_le fun c m => ?_
  have k := h.2 c.1 (hl _ (List.fst_mem_of_mem_zipIdx m))
  have := flat_le (l := c.1.tests.val) fun t m => (opened_length (P := P) r c.2 _).trans (k.2 t m).1
  omega
theorem opensBy_length (h : OpensOk P) (r) : (opensBy P r).length < 2 ^ 39 := by
  have := checks_le h r fun _ => id
  have := h.1
  rw [cap_eq] at this
  exact lt_of_le_of_lt ‹_ ≤ _› (by omega)
theorem opens_spec (W : Words64) (h : OpensOk P) (r : Usize) : firm.account.record.opens P r ⦃ o => pairs o.val = opensBy P r.val ⦄ := by
  have := umax W
  have := h.1
  rw [cap_eq] at this
  unfold firm.account.record.opens firm.account.record.opens_loop
  step with Mirror.tallies_spec P as ⟨all, hall⟩
  refine Batch.Proof.list_loop all.val _ (fun l (o : alloc.vec.Vec _) => pairs o.val =
    l.zipIdx.flatMap fun c => c.1.tests.val.flatMap fun t => opened P r.val c.2 t.lasts.val) _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' o hi e ho _
    have := checks_le h r.val (l := all.val.take i.val) fun c m => hall ▸ List.mem_of_mem_take m
    have := congrArg List.length ho
    have := congrArg List.length hall
    simp only [pairs, List.length_map, List.length_take] at *
    simp only [firm.account.record.opens_loop.body, e, bind_tc_ok]
    step as ⟨c, hc⟩
    obtain ⟨c1, c2⟩ := h.2 c (hall ▸ hc ▸ List.getElem_mem hi)
    step with opens_in_spec c.tests.deref i r o (by simpa using fun t m => ⟨(c2 t m).1, fun a m' => ((c2 t m).2 a m').1⟩) (by simp; omega) as ⟨o', ho'⟩
    exact ⟨_, rfl, by simp [pairs, ← hc, List.zipIdx_append, min_eq_left hi.le] at ho' ⊢; simp [ho', ho]⟩
  · intro it it' o e ho
    simp only [firm.account.record.opens_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ho, hall]; rfl⟩
theorem opens_mem (h : OpensOk P) {r a} (m : a ∈ opensBy P r) : a.2 < P.steps.val.length ∧ CheckRing (step P a.2).ring ∧ (step P a.2).ring ≠ .Six ∧
    ∀ u ∈ (step P a.2).public, IsShown P u.val (step P a.2).ring 1 := by
  simp only [opensBy, List.mem_flatMap, List.mem_map, List.mem_filter] at m
  obtain ⟨c, mc, t, mt, _, ⟨⟨x, mx, rfl⟩, -⟩, rfl⟩ := m
  exact ((h.2 _ (List.fst_mem_of_mem_zipIdx mc)).2 t mt).2 x mx

/-- put gives the byte form of one element of a check ring, or nothing. -/
theorem put_spec (W : Words64) {m ring d v} (out : alloc.vec.Vec U8) (h : IsVec m 1 ring 1 d v) (hr : CheckRing ring) (hs : ring ≠ .Six)
    (ho : out.val.length < 2 ^ 59) :
    firm.account.forms.put out ring d ⦃ r => bytes r.val = bytes out.val ++ encode 2 ring v ∧ (encode 2 ring v).length ≤ 1312 ⦄ := by
  by_cases t : v.There
  swap
  · obtain ⟨rfl, rfl⟩ := Terms.none_of h t
    have : encode 2 ring .none = [] := by
      rcases hr with rfl | rfl | ⟨n, rfl, -⟩ | rfl | rfl | rfl <;> simp [encode, Vec.ks, Vec.fs, Vec.ls, Vec.sixes, Vec.ts, Vec.large6s, pack, le]
    exact spec_mono (Account.put_none W out ring ho) fun r hr => by simp [this, hr]
  have len : (encode 2 ring v).length ≤ 1312 := by
    have := eachBytes_le (rings := [ring]) (by simpa using hr.ok)
    rw [(h.has t (by omega)).2.encode_length hr.ok]; simpa [eachBytes] using this
  unfold firm.account.forms.put
  rcases hr with rfl | rfl | ⟨n, rfl, n1, n2⟩ | rfl | rfl | rfl
  · obtain ⟨a, rfl, rfl, l⟩ := h.k t
    exact spec_mono (Account.put_k W out ho a.deref (by simp [l])) fun r e => ⟨by rw [e, deref_val]; rfl, len⟩
  · obtain ⟨a, rfl, rfl, l, g⟩ := h.f t
    exact spec_mono (Account.put_f W out ho a.deref (by simp [l]) (by rwa [deref_val])) fun r e => ⟨by rw [e, deref_val]; rfl, len⟩
  · obtain ⟨a, rfl, rfl, -, l, -⟩ := h.lam t
    simp only [firm.account.forms.width, bind_tc_ok]
    exact spec_mono (Account.put_l W out ho a.deref n (by simp [l]) n1 (by omega)) fun r e =>
      ⟨by rw [e, deref_val, encode, Vec.ls, map_readAt_self], len⟩
  · exact absurd rfl hs
  · obtain ⟨a, rfl, rfl, l, g⟩ := h.p26 t
    exact spec_mono (Account.put_p W out ho a.deref (by simp [l]) (by rwa [deref_val])) fun r e => ⟨by rw [e, deref_val], len⟩
  · obtain ⟨a, rfl, rfl, l, g⟩ := h.large6 t
    exact spec_mono (Account.put_large W out ho a.deref (by simp [l]) (by rwa [deref_val])) fun r e => ⟨by rw [e, deref_val], len⟩
theorem step_read {p : Usize} (h : p.val < P.steps.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Step) P.steps p = ok (step P p.val) := by
  obtain ⟨s, e, rfl⟩ := spec_imp_exists (step_at p h)
  rw [alloc.vec.Vec.index_slice_index]; exact e
theorem put_replies_spec (W : Words64) (h : OpensOk P) {r u} (all : Slice (Usize × Place)) (publics : Slice store.Data) (ha : pairs all.val = opensBy P r)
    (hu : Shows P publics.val u) : firm.account.record.put_replies P all publics ⦃ o => bytes o.val =
      (opensBy P r).flatMap fun a => (step P a.2).public.elim [] fun p => encode 2 (step P a.2).ring (u p.val) ⦄ := by
  have len := opensBy_length h r
  rw [← ha] at len ⊢
  unfold firm.account.record.put_replies firm.account.record.put_replies_loop
  refine Batch.Proof.list_loop all.val _ (fun l (o : alloc.vec.Vec U8) => o.val.length ≤ 1312 * l.length ∧ bytes o.val =
    (pairs l).flatMap fun a => (step P a.2).public.elim [] fun p => encode 2 (step P a.2).ring (u p.val)) _ _ _ (by simp) (by simp [pairs]) ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩ -
    simp only [firm.account.record.put_replies_loop.body, e, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec all i hi) ?_
    rintro ⟨c, p⟩ ep
    obtain ⟨k1, k2, k3, k4⟩ := opens_mem h (a := (c.val, p.val)) (by rw [← ha]; exact List.mem_map.2 ⟨_, List.getElem_mem hi, by rw [← ep]⟩)
    simp only [uncurry_apply_pair, step_read k1, bind_tc_ok, firm.account.record.put_reply, ← ep, pairs, List.map_append, List.flatMap_append,
      List.length_append, List.length_take, List.length_map] at *
    cases ez : (step P p.val).public with
    | none => simp only [bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, by simp; omega, by simp [ez, h2]⟩
    | some z =>
      obtain ⟨z1, z2, z3, z4⟩ := k4 z ez
      have hv := hu.at z1 z4
      have := hu.1
      rw [getElem!_pos publics.val _ (by omega), z2, z3] at hv
      simp only [bind_assoc]
      step as ⟨d, hd⟩
      step with put_spec W o (hd ▸ hv) k2 k3 (by omega) as ⟨o', e1, e2⟩
      refine ⟨_, rfl, ?_, by simp [ez, e1, h2]⟩
      rw [← bytes_length, e1, List.length_append, bytes_length]; simp; omega
  · rintro it it' o e ⟨-, ho⟩
    simp only [firm.account.record.put_replies_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩

/-- The vectors d hold the replies v to the places l. -/
def AreReplies (m : ℕ) (P : Plan) (l : List (ℕ × ℕ)) (d : List store.Data) (v : List Vec) : Prop := v.length = l.length ∧
  List.Forall₂ (fun d x => IsVec m 1 (step P x.1.2).ring 1 d x.2 ∧ x.2.There) d (l.zip v)
theorem element_spec (W : Words64) {m} (hm : Degree m) (ring : Ring) (b : Slice U8) (a : Usize) (hr : RingOk ring) (ha : a.val < 2 ^ 60) :
    firm.account.record.element ring b a ⦃ r => Matches (fun d v => IsVec m 1 ring 1 d v ∧ a.val + ringBytes ring 1 ≤ b.val.length) r (orElse .Malformed
      (if a.val + ringBytes ring 1 ≤ b.val.length then decode ring 1 (((bytes b.val).drop a.val).take (ringBytes ring 1)) else none)) ⦄ := by
  have := umax W
  have := eachBytes_le (rings := [ring]) (by simpa using hr)
  obtain ⟨n, e, hn⟩ := spec_imp_exists (ringBytes_spec W ring 1#usize hr (by decide))
  have hn : n.val = ringBytes ring 1 := hn
  simp only [eachBytes, List.map_singleton, List.sum_singleton, List.length_singleton] at this
  simp only [firm.account.record.element, e, bind_tc_ok]
  step as ⟨i, hi⟩
  split
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  · rw [if_pos (by scalar_tac)]
    step as ⟨j, hj⟩
    step as ⟨s, hs⟩
    refine spec_mono (decodes_holds W m ring 1#usize s hm hr (by decide)) fun r h => ?_
    rw [hs, List.slice, bytes_take, bytes_drop, hj, Nat.add_sub_cancel_left, hn] at h
    replace h : Matches (IsVec m 1 ring 1) r (orElse .Malformed (decode ring 1 _)) := h
    generalize decode ring _ _ = o at h ⊢
    cases r <;> cases o <;> first | exact h | exact ⟨h, by scalar_tac⟩
theorem replies_spec (W : Words64) {m} (hm : Degree m) (h : OpensOk P) (r : firm.account.record.Record) (c : Usize) (hr : r.views.val ≠ []) :
    firm.account.record.Record.replies r P c ⦃ x => Matches (fun d v => AreReplies m P ((opensBy P (logIn r).done).filter (·.1 = c.val)) d.val v) x
      (orElse .Malformed ((logIn r).replies P c.val)) ⦄ := by
  have := umax W
  have := List.length_pos_iff.2 hr
  unfold firm.account.record.Record.replies firm.account.record.Record.done
  step as ⟨n, hn⟩
  have hn : (logIn r).done = n.val := by simp [logIn, Log.done, hn]
  step with opens_spec W h n as ⟨all, ha⟩
  have len := opensBy_length h n.val
  have mem := fun a => opens_mem h (r := n.val) (a := a)
  simp only [Log.replies, hn, show (logIn r).opened = bytes r.opened.val from rfl, bytes_length]
  generalize opensBy P n.val = L at *
  have la : all.val.length = L.length := by simp [← ha, pairs]
  set rings := L.map fun a => (step P a.2).ring with hrings
  have bound : eachBytes rings ≤ 1312 * L.length := by
    simpa [hrings] using eachBytes_le (rings := rings) (List.forall_mem_map.2 fun a m => (mem a m).2.1.ok)
  refine spec_bind (Pₘ := fun x => match x with
    | .Ok y => y.2.val = eachBytes rings ∧ ∃ l, eachOf rings (bytes r.opened.val) = some l ∧
        AreReplies m P (L.filter (·.1 = c.val)) y.1.val (((L.zip l).filter (·.1.1 = c.val)).map (·.2))
    | .Err e => e = .Malformed ∧ (r.opened.val.length = eachBytes rings → eachOf rings (bytes r.opened.val) = none)) ?_ ?_
  · unfold firm.account.record.replied firm.account.record.replied_loop
    refine span_loop stepsSize _ (fun k (s : alloc.vec.Vec store.Data × Usize) => s.2.val = eachBytes (rings.take k) ∧ s.1.val.length ≤ k ∧
      ∃ l : List Vec, l.length = k ∧ eachOf rings (bytes r.opened.val) = (eachOf (rings.drop k) ((bytes r.opened.val).drop s.2.val)).map (l ++ ·) ∧
        AreReplies m P ((L.take k).filter (·.1 = c.val)) s.1.val ((((L.take k).zip l).filter (·.1.1 = c.val)).map (·.2))) _ _ _ _
      ⟨rfl, le_rfl, [], rfl, by simp, rfl, .nil⟩ ?_ ?_
    · rintro i it it' ⟨o, a⟩ - hi e ⟨k1, k0, l, k2, k3, k4, k5⟩
      have hi : i.val < all.val.length := by simpa using hi
      dsimp only at k0 k1 k3 k5
      simp only [firm.account.record.replied_loop.body, e, bind_tc_ok]
      refine spec_bind (Slice.index_usize_spec all.deref i (by simpa using hi)) ?_
      rintro ⟨c', p⟩ ep
      have el : L[i.val] = (c'.val, p.val) := by simp only [← ha, pairs, List.getElem_map]; simp only [deref_val] at ep; rw [← ep]
      obtain ⟨q1, q2, -⟩ := mem _ (el ▸ List.getElem_mem (la ▸ hi))
      have lr : i.val < rings.length := by simp [hrings]; omega
      have er : rings[i.val] = (step P p.val).ring := by simp [hrings, el]
      have up := eachBytes_take lr
      have := eachBytes_mono rings (i.val + 1)
      rw [List.drop_eq_getElem_cons lr, eachOf, er] at k3
      rw [er] at up
      simp only [uncurry_apply_pair, step_read q1, bind_tc_ok]
      refine spec_bind (element_spec W hm _ r.opened.deref a q2.ok (by omega)) fun x hx => ?_
      rw [deref_val] at hx
      rcases x with d | e'
      · split at hx
        swap
        · exact hx.elim
        cases ev : decode (step P p.val).ring 1 _ <;> rw [ev] at hx k3
        · exact hx.elim
        rename_i v
        have tv := (has_of_decode q2.ok ev).there
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        refine spec_bind (Pₘ := fun o' => o'.val = o.val ++ if c'.val = c.val then [d] else []) ?_ fun o' ho' => ?_
        · split
          · step as ⟨o', ho'⟩; rw [ho', if_pos (by scalar_tac)]
          · rw [spec_ok, if_neg (by scalar_tac), List.append_nil]
        step with ringBytes_spec W _ 1#usize q2.ok (by decide) as ⟨z, hz⟩
        have hz : z.val = ringBytes (step P p.val).ring 1 := hz
        step as ⟨a', ha'⟩
        refine .inl ⟨_, rfl, by dsimp only; omega, by rw [ho']; split <;> simp <;> omega, l ++ [v], by simp [k2], ?_, ?_⟩
        · rw [k3, ha', hz]; simp [Function.comp_def]
        · rw [List.take_succ_eq_append_getElem (la ▸ hi), el, List.zip_append (by simp; omega), ho']
          by_cases q : c'.val = c.val
          · simp only [List.filter_append, List.zip_cons_cons, List.zip_nil_right, List.filter_cons, q, decide_true, if_true, List.filter_nil,
              List.map_append, List.map_cons, List.map_nil]
            exact ⟨by simp [k4], by rw [List.zip_append k4.symm]; exact List.rel_append k5 (.cons ⟨hx.1, tv⟩ .nil)⟩
          · simpa [List.filter_append, q, AreReplies] using And.intro k4 k5
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
        split at hx
        · cases ev : decode (step P p.val).ring 1 _ <;> rw [ev] at hx k3
          · exact ⟨hx, fun _ => k3⟩
          · exact hx.elim
        · exact ⟨hx, fun _ => by omega⟩
    · rintro it it' ⟨o, a⟩ e ⟨k1, -, l, -, k3, k4⟩
      simp only [firm.account.record.replied_loop.body, e, bind_tc_ok]
      have : max (0#usize).val all.deref.len.val = L.length := by simp [la]
      rw [this] at k1 k3 k4
      rw [List.take_length] at k4
      rw [List.take_of_length_le (by simp [hrings])] at k1
      rw [List.drop_of_length_le (by simp [hrings])] at k3
      exact (spec_ok _).2 ⟨_, rfl, k1, l, by simpa [eachOf] using k3, k4⟩
  · rintro (⟨o, a⟩ | e) hx <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · obtain ⟨k1, l, k2, k3⟩ := hx
      split
      · rw [if_pos (by scalar_tac), k2]; exact (spec_ok _).2 k3
      · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
    · split
      · rw [hx.2 ‹_›]; exact (spec_ok _).2 hx.1
      · exact (spec_ok _).2 hx.1

end Record

end Refine.SeedEngineFirm.Proof
