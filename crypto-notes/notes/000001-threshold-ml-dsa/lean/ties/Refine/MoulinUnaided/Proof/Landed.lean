import Refine.MoulinUnaided.Proof.GatherTake
import Refine.MoulinUnaided.Proof.GatherReply
import Refine.MoulinUnaided.Proof.CoreField
import Refine.MoulinUnaided.Proof.Answers
/-! # src/channel.rs: rounds and replies -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust moulin_unaided moulin_mpc Classical
/-- The first k + 1 sums of leading numbers of ns. -/
def offsets (ns : List ℕ) (k : ℕ) : List ℕ := (List.range (k + 1)).map fun i => (ns.take i).sum
theorem scanl_eq : ∀ (ns : List ℕ) (a : ℕ), ns.scanl (· + ·) a = (List.range (ns.length + 1)).map fun i => a + (ns.take i).sum
  | [], a => by simp
  | n :: ns, a => by
    rw [List.scanl_cons, scanl_eq ns, List.length_cons, List.range_succ_eq_map (n := ns.length + 1), List.map_cons, List.map_map]
    simp [add_assoc]
theorem starts_eq (l : List Bytes) : starts l = offsets (l.map List.length) l.length := by simp [starts, offsets, scanl_eq]
theorem offsets_succ (ns k) : offsets ns (k + 1) = offsets ns k ++ [(ns.take (k + 1)).sum] := by
  simp [offsets, List.range_succ (n := k + 1)]
theorem offsets_get {v : List Usize} {ns k i} (h : nats v = offsets ns k) (hi : i ≤ k) :
    ∃ h : i < v.length, v[i].val = (ns.take i).sum := by
  have len : v.length = k + 1 := by simpa [nats, offsets] using congrArg List.length h
  exact ⟨by omega, by simpa [nats, offsets] using List.getElem_of_eq h (i := i) (by simp [nats]; omega)⟩
theorem cut_lengths : ∀ {ns : List ℕ} {y : Bytes}, ns.sum ≤ y.length → (cut ns y).map List.length = ns
  | [], _, _ => rfl
  | n :: ns, y, h => by
    simp only [List.sum_cons] at h
    simp only [cut, List.map_cons, List.length_take, min_eq_left (show n ≤ y.length by omega)]
    rw [cut_lengths (by simp; omega)]
theorem piece_flatten (l : List Bytes) (z : Bytes) (i : ℕ) :
    ((l.flatten ++ z).drop ((l.map List.length).take i).sum).take (l.getD i []).length = l.getD i [] := by
  conv_rhs => rw [← cut_flatten l z, cut_getD]
  congr 1
  by_cases h : i < l.length <;> simp [List.getD_eq_getElem?_getD, h]
theorem lengths_succ (l : List Bytes) (i : ℕ) :
    ((l.map List.length).take (i + 1)).sum = ((l.map List.length).take i).sum + (l.getD i []).length ∧
      ((l.map List.length).take (i + 1)).sum ≤ l.flatten.length := by
  refine ⟨?_, (sum_take_le ..).trans (by simp [List.length_flatten])⟩
  rw [sum_take_succ]
  by_cases h : i < l.length <;> simp [List.getD_eq_getElem?_getD, h]
theorem fields_sum {fl : List Field} {F : Field → ℕ} (few : fl.length ≤ 1024) (h : ∀ f ∈ fl, F f < 2 ^ 50) : (fl.map F).sum ≤ 2 ^ 60 := by
  have := List.sum_le_card_nsmul (fl.map F) (2 ^ 50) (by simpa using fun f hf => (h f hf).le)
  simp only [List.length_map, smul_eq_mul] at this; omega
/-- Bytes v cut at the places that a holds. -/
theorem between {v : alloc.vec.Vec U8} {a : alloc.vec.Vec Usize} {l : List Bytes} {z : Bytes} (hv : bytes v.val = l.flatten ++ z)
    (ha : nats a.val = starts l) {i : Usize} (hi : i.val < l.length) :
    (do let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) a i
        let j ← i + 1#usize
        let y ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) a j
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) v ⟨x, y⟩) ⦃ y => bytes y.val = l.getD i [] ⦄ := by
  rw [starts_eq] at ha
  obtain ⟨h1, e1⟩ := offsets_get ha hi.le
  obtain ⟨h2, e2⟩ := offsets_get ha (show i.val + 1 ≤ _ from hi)
  have := a.property
  have s := lengths_succ l i
  have vl : l.flatten.length ≤ v.val.length := by rw [← bytes_length, hv]; simp
  step as ⟨x, hx⟩
  step as ⟨j, hj⟩
  step as ⟨y, hy⟩
  have ex : x.val = ((l.map List.length).take i).sum := hx ▸ e1
  have ey : y.val = ((l.map List.length).take (i + 1)).sum := by simpa only [hy, hj] using e2
  refine spec_mono (vec_range v (by omega) (by omega)) fun r hr => ?_
  rw [hr, hv, ex, ey, s.1, Nat.add_sub_cancel_left, piece_flatten]
/-- The common bytes of the fields a that go to S alone, or of the others. -/
def towards (a : List Field) (c : List Bytes) (b : Bool) : Bytes := (Landed.mk a ⟨false, [], 0⟩ c [] none).toward b
theorem towards_cons (x a y c b) : towards (x :: a) (y :: c) b = (if x.dst = .signers ↔ b then y else []) ++ towards a c b := by
  unfold towards Landed.toward
  by_cases d : x.dst = .signers <;> cases b <;> simp [List.filter_cons, d]
theorem towards_step : ∀ {a : List Field} {d : List Bytes} {k} (hf : k < a.length) (hc : k < d.length) (b : Bool),
    towards (a.take (k + 1)) (d.take (k + 1)) b = towards (a.take k) (d.take k) b ++ if a[k].dst = .signers ↔ b then d[k] else []
  | x :: a, y :: c, 0, _, _, b => by rw [List.take_succ_cons, List.take_succ_cons, towards_cons]; simp [towards, Landed.toward]
  | x :: a, y :: c, k + 1, hf, hc, b => by
    simp only [List.take_succ_cons, towards_cons, towards_step (a := a) (d := c) (k := k) (by simpa using hf) (by simpa using hc) b]
    simp
theorem towards_le : ∀ (a : List Field) (c : List Bytes) (b), (towards a c b).length ≤ c.flatten.length
  | [], _, _ | _ :: _, [], _ => by simp [towards, Landed.toward]
  | x :: a, y :: c, b => by
    have := towards_le a c b
    rw [towards_cons, List.flatten_cons, List.length_append, List.length_append]
    split <;> (try simp only [List.length_nil]) <;> omega
theorem towards_all : ∀ {a : List Field} {c : List Bytes}, c.length = a.length → towards a c true = [] → towards a c false = c.flatten
  | [], [], _, _ => rfl
  | x :: a, y :: c, h, e => by
    rw [towards_cons, List.append_eq_nil_iff] at e
    rw [towards_cons, towards_all (by simpa using h) e.2]
    by_cases d : x.dst = .signers <;> simp_all
theorem flatten_take_le (c : List Bytes) (k) : (c.take k).flatten.length ≤ c.flatten.length := by
  conv_rhs => rw [← List.take_append_drop k c, List.flatten_append, List.length_append]
  omega
theorem digest_length (O : Calls) (s ps) : (O.digest s ps).length = 64 := by simp [Calls.digest]

variable [X : Ext] (w : Wide) {L : channel.Landed} {l : Landed} {O : Calls} {i j : Usize}
include w

theorem with_first_spec (fs : alloc.vec.Vec wire.Field) (d : alloc.vec.Vec (alloc.vec.Vec U8)) :
    channel.Round.with_first fs d ⦃ r => r.fields = fs ∧
      owned r.data.val = owned d.val ++ List.replicate (fs.val.length - d.val.length) [] ⦄ := by
  unfold channel.Round.with_first channel.Round.with_first_loop
  refine spec_bind (loop.spec_decr_nat (fun v : alloc.vec.Vec (alloc.vec.Vec U8) => fs.val.length - v.val.length)
    (fun v => d.val.length ≤ v.val.length ∧ (v.val.length ≤ fs.val.length ∨ v = d) ∧
      owned v.val = owned d.val ++ List.replicate (v.val.length - d.val.length) [])
    (fun v => owned v.val = owned d.val ++ List.replicate (fs.val.length - d.val.length) []) _ d ?_ ⟨le_rfl, .inr rfl, by simp⟩)
    fun v hv => (spec_ok _).2 ⟨rfl, hv⟩
  rintro v ⟨h1, h2, h3⟩
  have := fs.property
  simp only [channel.Round.with_first_loop.body]
  split
  · have lt : v.val.length < fs.val.length := by scalar_tac
    step as ⟨v', hv'⟩
    refine ⟨by simp [hv']; omega, .inl (by simp [hv']; omega), ?_, by simp [hv']; omega⟩
    rw [hv', List.length_append, List.length_singleton, show v.val.length + 1 - d.val.length = v.val.length - d.val.length + 1 by omega,
      List.replicate_succ', ← List.append_assoc, ← h3]
    simp [owned]
  · have ge : fs.val.length ≤ v.val.length := by scalar_tac
    refine (spec_ok _).2 ?_
    dsimp only
    rcases h2 with h2 | rfl
    · rw [h3, show v.val.length = fs.val.length by omega]
    · simp [Nat.sub_eq_zero_of_le ge]
/-- A reply that has passed the check of form. -/
theorem at_spec {fs : alloc.vec.Vec wire.Field} {p ps fl y} (hp : PartiesAre p ps) (hf : FieldsAre fs.val ps fl)
    (hl : land fl ps j.val y = some l) {c s : alloc.vec.Vec U8} (hc : bytes c.val = y.take c.val.length)
    (hn : c.val.length = (l.common.flatten ++ l.rest.getD []).length) (hs : bytes s.val = y.drop c.val.length) :
    channel.Landed.at fs p j c s ⦃ L => LandedIs L l ⦄ := by
  have forms := fun f hf' => Field.Fine.forms w hp.fine (hf.fine f hf') j.val
  have fl' := hf.size
  have few := hf.few
  have big := usize_big
  simp only [land, Option.ite_none_right_eq_some] at hl
  obtain ⟨⟨h1, -, h3⟩, hl⟩ := hl
  obtain rfl := Option.some.inj hl
  generalize hns : (fl.map fun f => len (if f.ReadBy ps j.val then f.common ps else [])) = ns at *
  generalize hms : (fl.map fun f => len (f.own ps j.val)) = ms at *
  have nsum : ns.sum ≤ 2 ^ 60 := hns ▸ fields_sum few fun f m => by have := (forms f m).2.2.1; split; exacts [this, by simp]
  have msum : ms.sum ≤ 2 ^ 60 := hms ▸ fields_sum few fun f m => (forms f m).2.2.2.1
  have front : len (fl.flatMap (fun f => if f.ReadBy ps j.val then f.common ps else []) ++ if ps.IsNew j.val then [.bytes 64] else []) =
      ns.sum + if ps.IsNew j.val then 64 else 0 := by rw [len_append, len_flatMap, hns]; split <;> simp
  rw [front] at h1 h3 hn ⊢
  have ol : (y.drop (ns.sum + if ps.IsNew j.val then 64 else 0)).length = ms.sum := by rw [h3.1, len_flatMap, hms]
  have cl : c.val.length = ns.sum + if ps.IsNew j.val then 64 else 0 := by
    rw [hn, flatten_cut]; split <;> simp_all <;> omega
  unfold channel.Landed.at channel.Landed.at_loop
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (run_loop _ (fun k (x : alloc.vec.Vec Usize × alloc.vec.Vec Usize) => nats x.1.val = offsets ns k ∧ nats x.2.val = offsets ms k)
    id (by simp) ⟨rfl, rfl⟩ (fun i it it' x _ hi e hx => ?_)
    fun it it' s e => by simp only [channel.Landed.at_loop.body, e, bind_tc_ok]; rfl) ?_
  · obtain ⟨A, B⟩ := x
    have hi' : i.val < fs.val.length := by simpa using hi
    have hi2 : i.val < fl.length := fl' ▸ hi'
    obtain ⟨a1, a2⟩ := offsets_get hx.1 le_rfl
    obtain ⟨b1, b2⟩ := offsets_get hx.2 le_rfl
    have al : A.val.length = i.val + 1 := by simpa [nats, offsets] using congrArg List.length hx.1
    have bl : B.val.length = i.val + 1 := by simpa [nats, offsets] using congrArg List.length hx.2
    dsimp only at a1 a2 b1 b2
    have mem := List.getElem_mem hi2
    have n1 := sum_take_succ ns i
    have n2 := sum_take_le ns (i + 1)
    have m1 := sum_take_succ ms i
    have m2 := sum_take_le ms (i + 1)
    have n3 : ns.getD i 0 = len (if fl[i.val].ReadBy ps j.val then fl[i.val].common ps else []) := by simp [← hns, hi2]
    have m3 : ms.getD i 0 = len (fl[i.val].own ps j.val) := by simp [← hms, hi2]
    simp only [channel.Landed.at_loop.body, e, bind_tc_ok]
    step as ⟨f, ef⟩
    have hfi : fieldOf f = fl[i.val] := ef ▸ hf.get hi'
    refine spec_bind (read_by_spec hp) fun b hb => ?_
    refine spec_bind (Pₘ := fun n : Usize => n.val = ns.getD i 0) ?_ fun n hn => ?_
    · rw [hfi] at hb
      split
      · rename_i yes
        step as ⟨f1, ef1⟩
        obtain rfl : f1 = f := ef1.trans ef.symm
        refine spec_bind (common_in_spec hp (hfi ▸ hf.fine _ mem)) fun u hu => ?_
        rw [hfi] at hu
        refine spec_mono (len_ok w (l := u.deref) (fun a ha => (forms _ mem).1 a (by rw [deref_val, hu] at ha; simp [ha]))
          (by have := (forms _ mem).2.2.1; rw [deref_val, hu]; omega)) fun n hn => ?_
        rw [hn, n3, if_pos (hb.1 yes), deref_val, hu]
      · rename_i no
        exact (spec_ok _).2 (by rw [n3, if_neg (mt hb.2 no)]; rfl)
    rw [Wide] at w
    step as ⟨a, ea⟩
    step as ⟨a', ea'⟩
    step as ⟨A', hA⟩
    step as ⟨b, eb⟩
    step as ⟨f1, ef1⟩
    obtain rfl : f1 = f := ef1.trans ef.symm
    refine spec_bind (private_in_spec hp (hfi ▸ hf.fine _ mem)) fun u hu => ?_
    rw [hfi] at hu
    refine spec_bind (len_ok w (l := u.deref) (fun a ha => (forms _ mem).1 a (by rw [deref_val, hu] at ha; simp [ha]))
      (by have := (forms _ mem).2.2.2.1; rw [deref_val, hu]; omega)) fun m hm => ?_
    rw [deref_val, hu, ← m3] at hm
    step as ⟨b', eb'⟩
    step as ⟨B', hB⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [offsets_succ, ← hx.1, hA, n1, ← a2, ← ea, ← hn, ← ea']; simp [nats]
    · rw [offsets_succ, ← hx.2, hB, m1, ← b2, ← eb, ← hm, ← eb']; simp [nats]
  · rintro ⟨A, B⟩ ⟨_, ⟨hA, hB⟩, rfl⟩
    refine spec_bind (is_new_spec hp j) fun b hb => (spec_ok _).2 ⟨hf, hp.eq, hp.fine, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hc, cl, flatten_cut]
      split
      · simp only [Nat.add_sub_cancel, Option.getD_some]
        conv_lhs => rw [← List.take_append_drop ns.sum (y.take _), List.take_take, min_eq_left (by omega)]
      · simp
    · rw [hs, cl, flatten_cut, ← ol, List.take_length]
    · rw [starts_eq, cut_lengths (by omega), length_cut, show ns.length = fs.val.length by simp [← hns, fl']]; simpa using hA
    · rw [starts_eq, cut_lengths ol.ge, length_cut, show ms.length = fs.val.length by simp [← hms, fl']]; simpa using hB
    · simp [← hns, ← hms]
    · by_cases n : ps.IsNew j.val
      · simp [n, hb]
      · simpa [n] using mt hb.1 n
    · intro z hz
      split at hz
      · rename_i n
        rw [if_pos n] at h1
        obtain rfl := Option.some.inj hz
        simp; omega
      · simp at hz
    · rw [flatten_cut]; exact (List.length_take_le ..).trans nsum
theorem whole_spec {fs : alloc.vec.Vec wire.Field} {p ps fl} (hp : PartiesAre p ps) (hf : FieldsAre fs.val ps fl)
    {c : alloc.vec.Vec U8} {cs : List Bytes} (hc : bytes c.val = cs.flatten)
    (hn : cs.map List.length = fl.map fun f => len (f.common ps)) :
    channel.Landed.whole fs p c ⦃ L => LandedIs L ⟨fl, ps, cs, fl.map fun _ => [], none⟩ ⦄ := by
  have forms := fun f hf' => Field.Fine.forms w hp.fine (hf.fine f hf') 0
  have fl' := hf.size
  have few := hf.few
  have big := usize_big
  have cl : cs.length = fl.length := by simpa using congrArg List.length hn
  generalize hns : (fl.map fun f => len (f.common ps)) = ns at hn
  have nsum : ns.sum ≤ 2 ^ 60 := hns ▸ fields_sum few fun f m => (forms f m).2.2.1
  unfold channel.Landed.whole channel.Landed.whole_loop
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (run_loop _ (fun k (x : alloc.vec.Vec Usize × alloc.vec.Vec Usize) =>
      nats x.1.val = offsets ns k ∧ nats x.2.val = List.replicate (k + 1) 0)
    id (by simp) ⟨rfl, rfl⟩ (fun i it it' x _ hi e hx => ?_)
    fun it it' s e => by simp only [channel.Landed.whole_loop.body, e, bind_tc_ok]; rfl) ?_
  · obtain ⟨A, B⟩ := x
    have hi' : i.val < fs.val.length := by simpa using hi
    have hi2 : i.val < fl.length := fl' ▸ hi'
    obtain ⟨a1, a2⟩ := offsets_get hx.1 le_rfl
    have al : A.val.length = i.val + 1 := by simpa [nats, offsets] using congrArg List.length hx.1
    have bl : B.val.length = i.val + 1 := by simpa [nats] using congrArg List.length hx.2
    dsimp only at a1 a2
    have mem := List.getElem_mem hi2
    have n1 := sum_take_succ ns i
    have n2 := sum_take_le ns (i + 1)
    have n3 : ns.getD i 0 = len (fl[i.val].common ps) := by simp [← hns, hi2]
    simp only [channel.Landed.whole_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨f, ef⟩
    have hfi : fieldOf f = fl[i.val] := ef ▸ hf.get hi'
    refine spec_bind (common_in_spec hp (hfi ▸ hf.fine _ mem)) fun u hu => ?_
    rw [hfi] at hu
    refine spec_bind (len_ok w (l := u.deref) (fun a ha => (forms _ mem).1 a (by rw [deref_val, hu] at ha; simp [ha]))
      (by have := (forms _ mem).2.2.1; rw [deref_val, hu]; omega)) fun n hn => ?_
    rw [deref_val, hu, ← n3] at hn
    rw [Wide] at w
    step as ⟨a', ea'⟩
    step as ⟨A', hA⟩
    step as ⟨B', hB⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [offsets_succ, ← hx.1, hA, n1, ← a2, ← ea, ← hn, ← ea']; simp [nats]
    · rw [List.replicate_succ', ← hx.2, hB]; simp [nats]
  · rintro ⟨A, B⟩ ⟨_, ⟨hA, hB⟩, rfl⟩
    refine spec_bind (Pₘ := fun s : alloc.vec.Vec U8 => s.val = []) (by
      simp [moulin_core.secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]) fun s hs =>
      (spec_ok _).2 ⟨hf, hp.eq, hp.fine, by simpa using hc, by simp [hs], ?_, ?_, by simp [cl], rfl, by simp, ?_⟩
    · rw [starts_eq, hn, cl]; simpa [fl'] using hA
    · rw [starts_eq]
      refine Eq.trans (by simpa [fl'] using hB) (List.ext_getElem (by simp [offsets]) fun k _ _ => ?_)
      simp [offsets, ← List.map_take]
    · show cs.flatten.length ≤ _
      rw [List.length_flatten, hn]; exact nsum
variable (h : LandedIs L l)
include h
theorem common_spec (hi : i.val < l.fields.length) : channel.Landed.impl.common L i ⦃ y => bytes y.val = l.common.getD i [] ⦄ :=
  between h.common h.common_at (h.counts.1 ▸ hi)
theorem private_spec (hi : i.val < l.fields.length) : channel.Landed.impl.private L i ⦃ y => bytes y.val = l.own.getD i [] ⦄ := by
  unfold channel.Landed.impl.private
  simp only [secret_deref, bind_tc_ok]
  exact between (z := []) (by simpa using h.own) h.own_at (h.counts.2 ▸ hi)
/-- The entry of a sender in a listed field that the reader has read. -/
theorem entry_spec {f} (hf : l.fields[i.val]? = some f) (hl : f.Lists)
    (hc : (l.common.getD i []).length = len (f.common l.parties)) (hj : j.val ∈ l.parties.places f.src) :
    channel.Landed.entry L i j ⦃ y => bytes y.val = l.entry i j ⦄ := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hf
  have hp : PartiesAre L.parties l.parties := ⟨h.parties, h.fine⟩
  have hi' : i.val < L.fields.val.length := h.fields.size ▸ hi
  have fine := h.fields.fine _ (List.getElem_mem hi)
  obtain ⟨a1, a2⟩ := offsets_get (starts_eq _ ▸ h.common_at) (show i.val ≤ _ from (h.counts.1 ▸ hi).le)
  have s := lengths_succ l.common i
  have short := h.short
  have vl : l.common.flatten.length ≤ L.common.val.length := by rw [← bytes_length, h.common]; simp
  unfold channel.Landed.entry
  step as ⟨f, ef⟩
  have hfi : fieldOf f = l.fields[i.val] := ef ▸ h.fields.get hi'
  rw [Landed.entry, hf]
  rw [← hfi] at hl hc hj fine ⊢
  generalize hns : ((l.parties.places (fieldOf f).src).map fun k => len ((fieldOf f).entryOf l.parties k)) = ns
  have total : (l.common.getD i []).length = ns.sum := by
    rw [hc, ← hns, ← len_flatMap, Field.common]
    unfold Field.Lists at hl; split at hl <;> simp_all
  step as ⟨t, et⟩
  have et' : t.val = ((l.common.map List.length).take i).sum := et ▸ a2
  refine spec_bind (places_spec hp f.from) ?_
  rintro ⟨a, b⟩ ⟨hab, -, hs⟩
  have src : sideOf f.from = (fieldOf f).src := rfl
  dsimp only at hab hs
  rw [src] at hs
  have mem := (mem_range_iff hs hab).1 hj
  have nth : ∀ m, a.val ≤ m → m < b.val → ns.getD (m - a.val) 0 = len ((fieldOf f).entryOf l.parties m) := fun m h1 h2 => by
    rw [← hns, hs, List.getD_eq_getElem _ _ (by simp; omega)]; simp [Nat.add_sub_cancel' h1]
  have size : ∀ (m : Usize) {β} {k : Usize → Result β} {Q}, (∀ n : Usize, n.val = len ((fieldOf f).entryOf l.parties m) → k n ⦃ Q ⦄) →
      (do let s ← wire.Field.entry_of f L.parties m; let n ← moulin_core.pack.len s; k n) ⦃ Q ⦄ := fun m _ _ _ hk =>
    spec_bind (entry_of_spec hp) fun s hs => spec_bind (len_ok w (fun v hv => sane_fine w ((fine.entrySize m).1 v (hs ▸ hv)))
      (by have := (fine.entrySize m).2; rw [hs]; omega)) fun n hn => hk n (hs ▸ hn)
  rw [Wide] at w
  unfold channel.Landed.entry_loop
  refine spec_bind (run_loop _ (fun m (x : Usize) => x.val = t.val + (ns.take (m - a.val)).sum) id mem.1 (by simp)
    (fun m it it' x h1 h2 e hx => ?_) fun it it' s e => by simp only [channel.Landed.entry_loop.body, e, bind_tc_ok]; rfl) ?_
  · simp only [channel.Landed.entry_loop.body, e, bind_tc_ok]
    refine size m fun n hn => ?_
    dsimp only at h1 h2 hx
    have n1 := sum_take_succ ns (m - a.val)
    have n2 := sum_take_le ns (m - a.val + 1)
    rw [nth m h1 (by omega), ← hn] at n1
    step as ⟨z, hz⟩
    exact ⟨_, rfl, by rw [show m.val + 1 - a.val = m.val - a.val + 1 by omega]; omega⟩
  · rintro x ⟨_, hx, rfl⟩
    refine size j fun n hn => ?_
    have n1 := sum_take_succ ns (j - a.val)
    have n2 := sum_take_le ns (j - a.val + 1)
    have n3 := nth j mem.1 mem.2
    rw [n3, ← hn] at n1
    step as ⟨z, hz⟩
    refine spec_mono (vec_range L.common (by omega) (by omega)) fun r hr => ?_
    have idx : (l.parties.places (fieldOf f).src).idxOf j.val = j.val - a.val := by
      rw [hs, ← List.Nodup.idxOf_getElem (List.nodup_range' (s := a.val) (n := b.val - a.val)) (j.val - a.val) (by simp; omega)]
      simp [Nat.add_sub_cancel' mem.1]
    rw [idx, hns, cut_getD, n3, ← hn, ← piece_flatten l.common (l.rest.getD []) i, ← h.common, hr, List.drop_take, List.take_take,
      List.drop_drop, ← et', ← hx, min_eq_left (by omega)]
    congr 1; omega
theorem values_p (hi : i.val < l.fields.length) (hc : (l.common.getD i []).length < 2 ^ 56) :
    channel.Landed.values moulin_core.field.Fp.Insts.Moulin_coreFieldScalar L i ⦃ v => Holding v.val (l.values P i) ⦄ := by
  unfold channel.Landed.values
  refine spec_bind (common_spec w h hi) fun s hs => ?_
  have sl : s.val.length < 2 ^ 56 := by rwa [← bytes_length, hs]
  refine spec_mono (read_into_p s (v := []) rfl (by rw [w]; omega) (by rw [w]; simp; omega)) fun v hv => ?_
  rwa [List.nil_append, hs] at hv
theorem thinned_spec (hO : Answers O) (hr : l.rest = none) : channel.Landed.thinned L ⦃ y => bytes y.val = l.thinned O ⦄ := by
  have fl := h.fields.size
  have short := h.short
  have lab : bytes labels.REST.val = purpose "rest" := by unfold labels.REST; rw [toStr_bytes _ (by decide)]; decide
  unfold channel.Landed.thinned channel.Landed.thinned_loop
  refine spec_bind (run_loop _ (fun k (x : alloc.vec.Vec U8 × alloc.vec.Vec U8) =>
      bytes x.1.val = towards (l.fields.take k) (l.common.take k) false ∧ bytes x.2.val = towards (l.fields.take k) (l.common.take k) true)
    id (by simp) ⟨rfl, rfl⟩ (fun i it it' x _ hi e hx => ?_)
    fun it it' s e => by simp only [channel.Landed.thinned_loop.body, e, bind_tc_ok]; rfl) ?_
  · obtain ⟨A, B⟩ := x
    have hi' : i.val < L.fields.val.length := by simpa using hi
    have hi2 : i.val < l.fields.length := fl ▸ hi'
    have hi3 : i.val < l.common.length := h.counts.1 ▸ hi2
    have room : ∀ b, (towards (l.fields.take (i + 1)) (l.common.take (i + 1)) b).length ≤ Usize.max := fun b =>
      (towards_le ..).trans ((flatten_take_le ..).trans (by rw [w]; omega))
    simp only [towards_step hi2 hi3] at room ⊢
    simp only [channel.Landed.thinned_loop.body, e, bind_tc_ok]
    step as ⟨f, ef⟩
    have hfi : fieldOf f = l.fields[i.val] := ef ▸ h.fields.get hi'
    refine spec_bind (Pₘ := fun b : Bool => b = true ↔ l.fields[i.val].dst = .signers) ?_ fun b hb => ?_
    · rw [← hfi]
      show _ ⦃ b => b = true ↔ sideOf f.to = .signers ⦄
      cases f.to <;> simp [parties.Side.Insts.CoreCmpPartialEqSide.eq, read_discriminant, parties.Side.read_discriminant, sideOf]
    split
    all_goals
      rename_i c
      refine spec_bind (common_spec w h hi2) fun s hs => ?_
      rw [List.getD_eq_getElem _ _ hi3] at hs
    · have := room true
      rw [if_pos (by simpa using hb.1 c), ← hx.2, ← hs, List.length_append, bytes_length, bytes_length] at this
      refine spec_bind (extend_spec B s this) fun B' hB => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · simpa [hb.1 c] using hx.1
      · simp [hb.1 c, hB, hs, ← hx.2]
    · have := room false
      rw [if_pos (by simpa using mt hb.2 c), ← hx.1, ← hs, List.length_append, bytes_length, bytes_length] at this
      refine spec_bind (extend_spec A s this) fun A' hA => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · simp [mt hb.2 c, hA, hs, ← hx.1]
      · simpa [mt hb.2 c] using hx.2
  · rintro ⟨A, B⟩ ⟨_, ⟨hA, hB⟩, rfl⟩
    rw [List.take_of_length_le (by simp [fl]), List.take_of_length_le (by simp [fl, h.counts.1])] at hA hB
    simp only [Std.lift, bind_tc_ok, id, Std.uncurry_apply_pair]
    refine spec_bind (hO.hash _ _) fun d hd => ?_
    have al : A.val.length ≤ _ := bytes_length A.val ▸ hA ▸ towards_le l.fields l.common false
    have dl : d.to_slice.val.length = 64 := by simp
    refine spec_mono (extend_spec A d.to_slice (by rw [w]; omega)) fun y hy => ?_
    rw [hy, bytes_append, hA, to_slice_val, hd, lab, Landed.thinned, Landed.restHash, hr]
    simp [parts, hB, Calls.digest, towards, Landed.toward]
/-- A new party has read nothing of the fields that go to S alone. -/
theorem digest_spec (hO : Answers O) (d : Array U8 64#usize) (hr : l.rest ≠ none → l.parties.reshare ∧ l.toward true = []) :
    channel.Landed.digest L d ⦃ y => bytes y.val = l.digest O (bytes d.val) ⦄ := by
  have lab : bytes labels.VIEW.val = purpose "view" := by unfold labels.VIEW; rw [toStr_bytes _ (by decide)]; decide
  have kind : l.parties.reshare = decide (L.parties.kind = .Reshare) := by rw [← h.parties]; rfl
  unfold channel.Landed.digest
  rw [ne_of_eq (c := l.parties.reshare) _ (by
    rw [kind]; cases L.parties.kind <;>
      simp [task.Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, task.Kind.read_discriminant])]
  simp only [Std.lift, bind_tc_ok]
  split
  · rename_i no
    have no' : l.parties.reshare = false := by simpa using no
    have rest : l.rest = none := by by_contra c; simp [(hr c).1] at no'
    refine spec_mono (hO.hash _ _) fun y hy => ?_
    rw [hy, lab, Landed.digest, no']
    simp [parts, h.common, rest, Calls.digest]
  · rename_i yes
    have yes' : l.parties.reshare = true := by simpa using yes
    refine spec_bind (Pₘ := fun t : alloc.vec.Vec U8 => bytes t.val = l.thinned O) ?_ fun t ht => ?_
    · split
      · rename_i thin
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (h.thin ▸ thin)
        refine spec_mono (to_vec_spec _) fun t ht => ?_
        rw [ht, deref_val, h.common, Landed.thinned, Landed.restHash, hz, ← towards_all h.counts.1 (hr (by simp [hz])).2]; rfl
      · rename_i thin
        exact thinned_spec w h hO (by simpa [h.thin] using thin)
    have rl : (l.restHash O).length = 64 := by
      unfold Landed.restHash
      cases e : l.rest with
      | none => exact digest_length ..
      | some z => exact h.rest z e
    have tl : t.val.length = (l.toward false).length + 64 := by rw [← bytes_length, ht, Landed.thinned, List.length_append, rl]
    step as ⟨c, hc⟩
    step as ⟨s1, h1, _⟩
    step as ⟨s2, h2, _⟩
    have ec : c.val = (l.toward false).length := by scalar_tac
    refine spec_mono (hO.hash _ _) fun y hy => ?_
    rw [hy, lab, Landed.digest, yes']
    simp [parts, h1, h2, List.slice, bytes_take, bytes_drop, ht, ec, Landed.thinned, Calls.digest]
end Refine.MoulinUnaided.Wire
