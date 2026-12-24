import Refine.Gyre.Proof.StepApi
import Gyre.Party.Statement.Coordinator
import Refine.Gyre.Proof.Deal
import Refine.Gyre.Proof.Work
import Refine.Gyre.Proof.Links
/-! # A member up to its test: hellos, the list, the dealing, the test and objections -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre Classical
variable [X : Ext] {O : Party.Oracles}

@[step] theorem hello_statement_spec (hA : Answers O) (t : Array U8 64#usize) (i : U32) (head : Slice U8)
    (hh : head.val.length < 2 ^ 31) :
    member.hello_statement t i head ⦃ d => bytes d.val = Party.helloText O (bytes t.val) i.val (bytes head.val) ⦄ := by
  unfold member.hello_statement
  have big := @usize_big
  step*
  · rw [bytes1_post, bytes_post, s_post]; simp; omega
  · rw [d_post, deref_val, bytes2_post, bytes1_post, bytes_post, s_post, of_hello_val]
    simp [Party.helloText, i_post, cast_byte]
@[step] theorem hello_head_spec (hA : Answers O) : member.HELLO_HEAD ⦃ n => n.val = 1632 ⦄ := by
  unfold member.HELLO_HEAD
  step*
@[step] theorem hello_bytes_spec (hA : Answers O) : member.HELLO_BYTES ⦃ n => n.val = 6259 ⦄ := by
  unfold member.HELLO_BYTES
  have sb : task.ID_SIG_BYTES.val = 4627 := by unfold task.ID_SIG_BYTES; rfl
  step*
@[step] theorem hello_holds_spec (hA : Answers O) (c : task.Committee) (hk : Keyed c) (t : Array U8 64#usize) (i : U32)
    (hi : Entry c i.val) (bs : Slice U8) (at' : Usize) (h : at'.val + 6259 ≤ bs.val.length) :
    member.hello_holds c t i bs at' ⦃ r => r = true ↔ O.validKey (Party.cut (bytes bs.val) (at'.val + 64) 1568) ∧
      (committee c).signed O i.val "gyre/hello" (Party.helloText O (bytes t.val) i.val (Party.cut (bytes bs.val) at'.val 1632))
        (Party.cut (bytes bs.val) (at'.val + 1632) 4627) ⦄ := by
  unfold member.hello_holds
  have big := @usize_big
  step*
  all_goals try (simp only [Slice.length] at *; omega)
  all_goals
    have e1 : bytes s1.val = Party.cut (bytes bs.val) (at'.val + 64) 1568 := by
      rw [s1_post, show i4.val = i2.val + 1568 by omega, i2_post, cut_slice]
    have e0 : bytes s.val = Party.cut (bytes bs.val) at'.val 1632 := by
      rw [s_post, show i1.val = at'.val + 1632 by omega, cut_slice]
    rw [e1] at b_post; rw [e0] at what_post
  · have e2 : bytes s2.val = Party.cut (bytes bs.val) (at'.val + 1632) 4627 := by
      rw [s2_post, show i8.val = i6.val + 4627 by omega, i6_post, i5_post, cut_slice]
    rw [r_post, e2, what_post, hello_bytes]
    simp only [Party.Committee.signed, committee]
    exact ⟨fun h => ⟨b_post.1 (by assumption), h⟩, fun h => h.2⟩
  · simp only [Bool.false_eq_true, false_iff, not_and]
    intro hv; exact absurd (b_post.2 hv) (by simp_all)
theorem parties_count {b : Bytes} {i : ℕ} {within l : List ℕ} (h : Party.parties b i within = some l) :
    (b.getD i 0).val = l.length := by
  unfold Party.parties at h
  dsimp only at h
  split_ifs at h with hc
  cases h
  exact hc.2.1.symm
theorem objections_some {c : Party.Committee} {within : List ℕ} {b : Bytes} {i : ℕ} {l : List (ℕ × ℕ)}
    (h : Party.objections O c within b i = some l) :
    l.length = (b.length - i) / 4629 ∧ i ≤ b.length ∧ ∀ a ∈ l, a.1 < 256 ∧ a.2 < 256 ∧ a.1 ∈ within ∧ a.2 ∈ within := by
  unfold Party.objections at h
  dsimp only at h
  split_ifs at h with hc
  cases h
  refine ⟨by simp [Party.sigBytes], hc.1, ?_⟩
  intro a ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
  have := hc.2.2.2 r hr
  exact ⟨(r.getD 0 0).isLt, (r.getD 1 0).isLt, this.2.1, this.2.2.1⟩
theorem cut_of_cut (b : Bytes) (i n j k : ℕ) (h : j + k ≤ n) : Party.cut (Party.cut b i n) j k = Party.cut b (i + j) k := by
  simp only [Party.cut, List.drop_take, List.take_take, List.drop_drop]
  rw [min_eq_left (by omega), Nat.add_comm]
/-- The hello of the listed party number `k` holds. -/
def HelloAt (O : Party.Oracles) (c : Party.Committee) (nm : Bytes) (L : List ℕ) (bs : Bytes) (k : ℕ) : Prop :=
  let at' := 1 + L.length + k * 6259
  O.validKey (Party.cut bs (at' + 64) 1568) ∧
    c.signed O (L.getD k 0) "gyre/hello" (Party.helloText O nm (L.getD k 0) (Party.cut bs at' 1632)) (Party.cut bs (at' + 1632) 4627)
theorem cut_take (b : Bytes) (i n k : ℕ) (h : k ≤ n) : (Party.cut b i n).take k = Party.cut b i k := by
  simp only [Party.cut, List.take_take, min_eq_left h]
theorem cut_drop (b : Bytes) (i n k : ℕ) : (Party.cut b i n).drop k = Party.cut b (i + k) (n - k) := by
  simp only [Party.cut, List.drop_take, List.drop_drop, Nat.add_comm]
theorem shape_of_loop_spec (hA : Answers O) (c : task.Committee) (hk : Keyed c) (bs : Slice U8) (nm : Array U8 64#usize)
    (val : alloc.vec.Vec U32) (hval : ∀ j ∈ val.val, Entry c j.val) (m : Usize) (hm : m.val = val.val.length)
    (hb : 1 + m.val + m.val * 6259 ≤ bs.val.length) (hbs : bs.val.length < 2 ^ 32) (sp : alloc.vec.Vec U8) (hsp : sp.val = []) :
    member.shape_of_loop ⟨0#usize, m⟩ c bs nm val m sp ⦃ r =>
      let P := HelloAt O (committee c) (bytes nm.val) (nats val.val) (bytes bs.val)
      bytes r.val = ((List.range m.val).filter fun j => decide (P j)).flatMap (fun k => Party.cut (bytes bs.val) (1 + m.val + k * 6259 + 64) 1568) ∧
        r.val.length = 1568 * ((List.range m.val).filter fun j => decide (P j)).length ⦄ := by
  unfold member.shape_of_loop
  have big := @usize_big
  have lm : (nats val.val).length = m.val := by simp [hm]
  let P := HelloAt O (committee c) (bytes nm.val) (nats val.val) (bytes bs.val)
  refine index_loop _ (fun k (s : alloc.vec.Vec U8) =>
      bytes s.val = ((List.range k).filter fun j => decide (P j)).flatMap (fun j => Party.cut (bytes bs.val) (1 + m.val + j * 6259 + 64) 1568) ∧
        s.val.length = 1568 * ((List.range k).filter fun j => decide (P j)).length ∧ ((List.range k).filter fun j => decide (P j)).length ≤ k) _ _ _ _ (by simp)
    (by simp [hsp]) ?_ ?_
  · rintro k it it' sp hk' e ⟨h1, h2, h3⟩
    simp only [member.shape_of_loop.body, e, bind_tc_ok]
    have hkm : k.val < val.val.length := by omega
    have hvk : Entry c val.val[k.val].val := hval _ (List.getElem_mem hkm)
    step*
    · have hat : «at».val = 1 + m.val + k.val * 6259 := by rw [at_post, i_post, i2_post, i1_post]
      have e3 : (nats val.val).getD k.val 0 = i3.val := by rw [i3_post]; simp [nats, List.getD_eq_getElem?_getD, hkm]
      have hP : P k.val := by
        have := b_post.1 (by assumption)
        simp only [P, HelloAt, lm, e3]
        rw [← hat]; exact this
      have es : bytes s.val = Party.cut (bytes bs.val) (1 + m.val + k.val * 6259 + 64) 1568 := by
        rw [s_post, show i6.val = i4.val + 1568 by omega, i4_post, hat, cut_slice]
      have ls : s.val.length = 1568 := by simp only [Slice.length] at s_post1; omega
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · rw [spare1_post, bytes_append, h1, es, List.range_succ, List.filter_append, List.flatMap_append]
        simp [hP]
      · rw [spare1_post, List.length_append, h2, ls, List.range_succ, List.filter_append]
        simp [hP]; ring
      · rw [List.range_succ, List.filter_append]; simp [hP]; omega
    · have hat : «at».val = 1 + m.val + k.val * 6259 := by rw [at_post, i_post, i2_post, i1_post]
      have e3 : (nats val.val).getD k.val 0 = i3.val := by rw [i3_post]; simp [nats, List.getD_eq_getElem?_getD, hkm]
      have hP : ¬ P k.val := by
        intro hp
        simp only [P, HelloAt, lm, e3] at hp
        rw [← hat] at hp
        exact (by assumption : ¬ b = true) (b_post.2 hp)
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · rw [h1, List.range_succ, List.filter_append, List.flatMap_append]; simp [hP]
      · rw [h2, List.range_succ, List.filter_append]; simp [hP]
      · rw [List.range_succ, List.filter_append]; simp [hP]; omega
  · rintro it it' s e ⟨h1, h2, -⟩
    simp only [member.shape_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
theorem helloAt_iff (c : Party.Committee) (nm : Bytes) (L : List ℕ) (bs : Bytes) (k : ℕ) :
    HelloAt O c nm L bs k ↔
      (O.validKey (Party.cut (Party.cut bs (1 + L.length + k * (Party.helloHead + Party.sigBytes)) (Party.helloHead + Party.sigBytes))
          64 Party.kemBytes) ∧
        c.signed O (L.getD k 0) "gyre/hello" (Party.helloText O nm (L.getD k 0)
          (List.take Party.helloHead (Party.cut bs (1 + L.length + k * (Party.helloHead + Party.sigBytes)) (Party.helloHead + Party.sigBytes))))
          (List.drop Party.helloHead (Party.cut bs (1 + L.length + k * (Party.helloHead + Party.sigBytes)) (Party.helloHead + Party.sigBytes)))) := by
  simp only [HelloAt, Party.helloHead, Party.sigBytes, Party.kemBytes]
  rw [cut_of_cut _ _ _ _ _ (by norm_num), cut_take _ _ _ _ (by norm_num), cut_drop]
theorem batchOf_none {m : Party.Task} {L : List ℕ} {bs : Bytes} (hL : Party.parties bs 0 m.who.all = some L)
    (h : ∀ objs, Party.objections O m.who L bs (1 + L.length * 6260) = some objs →
      ¬ (m.who.T ≤ L.length ∧ L.length ≤ m.who.T + m.who.f ∧ ∀ k < L.length, HelloAt O m.who (m.name O) L bs k)) :
    Party.batchOf O m bs = none := by
  simp only [Party.batchOf, hL, Option.bind_eq_bind]
  dsimp only [Option.bind]
  cases hob : Party.objections O m.who L bs (1 + L.length * (1 + (Party.helloHead + Party.sigBytes))) with
  | none => rfl
  | some objs =>
    dsimp only [Option.bind]
    rw [if_neg]
    intro hc
    refine h objs hob ⟨hc.1, hc.2.1, fun k hk => (helloAt_iff _ _ _ _ _).2 (hc.2.2 k hk)⟩
theorem batchOf_some {m : Party.Task} {L : List ℕ} {bs : Bytes} {objs : List (ℕ × ℕ)} (hL : Party.parties bs 0 m.who.all = some L)
    (hob : Party.objections O m.who L bs (1 + L.length * 6260) = some objs)
    (hc : m.who.T ≤ L.length ∧ L.length ≤ m.who.T + m.who.f ∧ ∀ k < L.length, HelloAt O m.who (m.name O) L bs k) :
    Party.batchOf O m bs = some ⟨O.digest 13 (m.name O ++ bs.take (1 + L.length) ++ Party.heads bs (1 + L.length) L.length 1632 6259 ++
      Party.heads bs (1 + L.length * 6260) objs.length 2 4629), L,
      (List.range L.length).map (fun k => Party.cut bs (1 + L.length + k * 6259 + 64) 1568), objs, m.who.f, m.rows L.length + 16⟩ := by
  simp only [Party.batchOf, hL, Option.bind_eq_bind]
  dsimp only [Option.bind]
  rw [show (1 + L.length * (1 + (Party.helloHead + Party.sigBytes))) = 1 + L.length * 6260 by rfl, hob]
  dsimp only [Option.bind]
  rw [if_pos ⟨hc.1, hc.2.1, fun k hk => (helloAt_iff _ _ _ _ _).1 (hc.2.2 k hk)⟩]
  congr 1
  simp only [Party.Batch.mk.injEq, true_and, and_true, Party.helloHead, Party.sigBytes, Party.kemBytes]
  refine List.map_congr_left fun k _ => ?_
  rw [cut_of_cut _ _ _ _ _ (by norm_num)]
theorem heads_length_le (b : Bytes) (i n keep size : ℕ) : (Party.heads b i n keep size).length ≤ n * keep := by
  induction n with
  | zero => simp [Party.heads]
  | succ n ih =>
    have e : Party.heads b i (n + 1) keep size = Party.heads b i n keep size ++ Party.cut b (i + n * size) keep := by
      simp [Party.heads, List.range_succ, List.flatMap_append]
    rw [e, List.length_append, Nat.succ_mul]
    have : (Party.cut b (i + n * size) keep).length ≤ keep := by simp [Party.cut]
    omega
/-- What a list that a member accepts gives. -/
structure Accepted (m : Party.Task) (B : Party.Batch) : Prop where
  (sane : Sane B) (f : B.f = m.who.f) (within : ∀ i ∈ B.listed, i ∈ m.who.all)
  (count : m.who.T ≤ B.listed.length ∧ B.listed.length ≤ m.who.T + m.who.f) (len : B.len = m.rows B.listed.length + 16)
  (objections : ∀ a ∈ B.objections, a.1 ∈ B.listed ∧ a.2 ∈ B.listed)
  (spare : B.spare.length = B.listed.length ∧ ∀ k ∈ B.spare, k.length = 1568)
theorem batchOf_listed {m : Party.Task} {b : Bytes} {B : Party.Batch} (hv : m.Valid O) (h : Party.batchOf O m b = some B) :
    Accepted m B := by
  cases hL : Party.parties b 0 m.who.all with
  | none => simp [Party.batchOf, hL] at h
  | some L =>
  cases hob : Party.objections O m.who L b (1 + L.length * 6260) with
  | none => rw [batchOf_none hL (fun objs h' => by rw [hob] at h'; cases h')] at h; cases h
  | some objs =>
  by_cases hc : m.who.T ≤ L.length ∧ L.length ≤ m.who.T + m.who.f ∧ ∀ k < L.length, HelloAt O m.who (m.name O) L b k
  · rw [batchOf_some hL hob hc] at h
    cases h
    obtain ⟨h0, hrise, hin⟩ := parties_some hL
    obtain ⟨olen, ole, obound⟩ := objections_some hob
    have hw := hv.1
    have hall : ∀ i ∈ L, 1 ≤ i ∧ i ≤ 128 := fun i hi => by
      have := (hin i hi).2; simp [Party.Committee.all, Party.upTo] at this; have := hw.2.2.2.1; omega
    have hT := hc.1
    have h2f := hw.2.1
    have hr := rows_le m hv L.length fun _ => by omega
    refine ⟨⟨hrise, hall, hw.1, ?_, Nat.le_add_left _ _, hr⟩, rfl, fun i hi => (hin i hi).2, ⟨hc.1, hc.2.1⟩, rfl, fun a ha => ⟨(obound a ha).2.2.1, (obound a ha).2.2.2⟩,
      ⟨by simp, ?_⟩⟩
    · show 2 * m.who.f + 1 ≤ L.length; omega
    intro y hy
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
    have := List.mem_range.1 hk
    have hk6 : (k + 1) * 6259 ≤ L.length * 6259 := Nat.mul_le_mul_right _ this
    simp only [Party.cut, List.length_take, List.length_drop]
    omega
  · rw [batchOf_none hL (fun objs _ hc' => hc hc')] at h; cases h
@[step] theorem shape_of_spec (hw : Words64) (hA : Answers O) (x : task.Task) (m : Party.Task) (hx : TaskIs x m) (hv : m.Valid O)
    (b : Slice U8) (hb : b.val.length < 2 ^ 32) :
    member.shape_of x b ⦃ r => Option.Rel BatchIs r (Party.batchOf O m (bytes b.val)) ⦄ := by
  unfold member.shape_of
  have big := @usize_big
  have hk : Keyed x.committee := Keyed.of_valid (hx.who ▸ hv.1)
  have ht : ∀ c ∈ x.target, Keyed c := fun c hc => Keyed.of_valid (hv.2.2.1 _ (by rw [hx.target]; exact Option.mem_map_of_mem _ hc)).1
  have hs := hx.small.1
  step as ⟨nm, enm⟩
  step as ⟨v, ev⟩
  step as ⟨o, eo⟩
  simp only [deref_val, ev, ← hx.who] at eo
  cases o with
  | none =>
    simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    simp only [Option.map_none] at eo
    simp [Party.batchOf, ← eo, Option.Rel]
  | some val =>
  simp only [branch_some, bind_tc_ok]
  simp only [Option.map_some] at eo
  obtain ⟨h0, hrise, hin⟩ := parties_some eo.symm
  have hcount := parties_count eo.symm
  have hlen := parties_len eo.symm
  have hnd : (nats val.val).Nodup := hrise.imp (ne_of_lt)
  have h128 : (nats val.val).length ≤ x.committee.keys.val.length := by
    have hsub : (nats val.val).toFinset ⊆ Finset.Icc 1 x.committee.keys.val.length := by
      intro a ha
      have := (hin a (List.mem_toFinset.1 ha)).2
      rw [hx.who] at this
      simp [Party.Committee.all, Party.upTo, committee, strings] at this ⊢
      omega
    rw [← List.toFinset_card_of_nodup hnd]
    simpa using Finset.card_le_card hsub
  have hk128 := hk.few
  have lv : val.val.length = (nats val.val).length := by simp
  have eT : m.who.T = x.committee.t.val := by rw [hx.who]; rfl
  have eF : m.who.f = x.committee.f.val := by rw [hx.who]; rfl
  step as ⟨i1, ei1⟩
  step as ⟨i2, ei2⟩
  step as ⟨i3, ei3⟩
  step as ⟨en, een⟩
  have hent : ∀ j ∈ val.val, Entry x.committee j.val := by
    intro j hj
    have := (hin j.val (by simp only [nats, List.mem_map]; exact ⟨j, hj, rfl⟩)).2
    rw [hx.who] at this
    simp [Party.Committee.all, Party.upTo, committee, strings] at this
    exact ⟨this.1, by omega⟩
  have lL : (nats val.val).length = val.val.length := by simp
  have hen : en.val = 1 + val.val.length * 6260 := by rw [een, ei3, ei2, ei1]; simp
  split
  · rename_i hlt
    refine (spec_ok _).2 ?_
    rw [batchOf_none eo.symm fun objs _ hc => by simp only [alloc.vec.Vec.len, UScalar.lt_equiv] at hlt; rw [eT, lL] at hc; simp at hlt; omega]
    exact Option.Rel.none
  step as ⟨i4, ei4⟩
  split
  · rename_i hgt
    refine (spec_ok _).2 ?_
    rw [batchOf_none eo.symm fun objs _ hc => by
      simp only [alloc.vec.Vec.len, UScalar.lt_equiv, gt_iff_lt] at hgt; rw [eT, eF, lL] at hc; simp at hgt; omega]
    exact Option.Rel.none
  split
  · rename_i hshort
    refine (spec_ok _).2 ?_
    rw [batchOf_none eo.symm fun objs hob _ => by
      have := (objections_some hob).2.1; simp [Slice.len] at hshort this; omega]
    exact Option.Rel.none
  rename_i hend
  have hmax := links_max hw
  have hend' : 1 + val.val.length * 6260 ≤ b.val.length := by simp [Slice.len] at hend; omega
  refine spec_bind (objections_at_spec x.committee val.deref b en (by simpa using hent) hk hA) fun o1 eo1 => ?_
  simp only [deref_val, ← hx.who] at eo1
  rw [hen, ← lL] at eo1
  cases o1 with
  | none =>
    simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    rw [batchOf_none eo.symm fun objs hob _ => by rw [hob] at eo1; simp at eo1]
    exact Option.Rel.none
  | some codes =>
  simp only [branch_some, bind_tc_ok]
  obtain ⟨objs, hob, ecodes⟩ : ∃ objs, Party.objections O m.who (nats val.val) (bytes b.val) (1 + (nats val.val).length * 6260) =
      some objs ∧ nats codes.val = objs.map fun a => 256 * a.1 + a.2 := by
    cases h : Party.objections O m.who (nats val.val) (bytes b.val) (1 + (nats val.val).length * 6260) with
    | none => rw [h] at eo1; simp at eo1
    | some objs => rw [h] at eo1; simp only [Option.map_some, Option.some.injEq] at eo1; exact ⟨objs, rfl, eo1⟩
  obtain ⟨olen, -, obound⟩ := objections_some hob
  step as ⟨i6, ei6⟩
  step as ⟨i7, ei7⟩
  refine spec_bind (shape_of_loop_spec hA x.committee hk b nm val hent val.len (by simp) (by simp; omega) hb
    (alloc.vec.Vec.with_capacity U8 i7) (by simp)) fun sp ⟨hsp1, hsp2⟩ => ?_
  step as ⟨i9, ei9⟩
  step as ⟨i10, ei10⟩
  have ePm : (committee x.committee) = m.who := hx.who.symm
  rw [ePm, enm] at hsp1 hsp2
  have vl : val.len.val = (nats val.val).length := by simp
  rw [vl] at hsp1 hsp2
  have hall : (List.filter (fun j => decide (HelloAt O m.who (m.name O) (nats val.val) (bytes b.val) j))
      (List.range (nats val.val).length)).length = (nats val.val).length ↔
      ∀ k < (nats val.val).length, HelloAt O m.who (m.name O) (nats val.val) (bytes b.val) k := by
    constructor
    · intro h k hk
      have e := (List.filter_sublist (l := List.range (nats val.val).length)).eq_of_length (by simpa using h)
      simpa using List.filter_eq_self.1 e k (List.mem_range.2 hk)
    · intro h
      rw [List.filter_eq_self.2 fun k hk => by simpa using h k (List.mem_range.1 hk)]; simp
  have hT : m.who.T ≤ (nats val.val).length := by
    rename_i hlt _ _; simp only [alloc.vec.Vec.len, UScalar.lt_equiv] at hlt; rw [eT]; simp at hlt ⊢; omega
  have hF : (nats val.val).length ≤ m.who.T + m.who.f := by
    rename_i _ hgt _; simp only [alloc.vec.Vec.len, UScalar.lt_equiv, gt_iff_lt] at hgt; rw [eT, eF]; simp at hgt ⊢; omega
  split
  · rename_i hne
    refine (spec_ok _).2 ?_
    rw [batchOf_none eo.symm fun objs _ hc => by
      have := hall.2 hc.2.2
      simp only [bne_iff_ne, ne_eq, decide_eq_true_eq] at hne
      apply hne; apply UScalar.eq_of_val_eq; rw [vec_len_val, hsp2, this, ei10, ei9]; simp; ring]
    exact Option.Rel.none
  rename_i heq
  have hP : ∀ k < (nats val.val).length, HelloAt O m.who (m.name O) (nats val.val) (bytes b.val) k := by
    refine hall.1 ?_
    simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, not_not] at heq
    have := congrArg UScalar.val heq; rw [vec_len_val, hsp2, ei10, ei9] at this; simp at this ⊢; omega
  rw [batchOf_some eo.symm hob ⟨hT, hF, hP⟩]
  step*
  have hL : ((Rust.bytes b.val).getD 0 0).val = (nats val.val).length := hcount
  have l1 : bytes1.val.length ≤ 64 + 129 + 128 * 1632 := by
    have e := congrArg List.length __post1
    simp only [bytes_length, List.length_append] at e
    have h1 := heads_length_le (Rust.bytes b.val) (0 + 1 + ((Rust.bytes b.val).getD 0 0).val) ((Rust.bytes b.val).getD 0 0).val i11.val i12.val
    have h2 : (Party.cut (Rust.bytes b.val) 0 (1 + ((Rust.bytes b.val).getD 0 0).val)).length ≤ 1 + ((Rust.bytes b.val).getD 0 0).val := by
      simp [Party.cut]
    have lb : bytes.val.length = 64 := by rw [bytes_post, s2_post]; simp
    rw [hL, i11_post] at h1
    rw [hL] at h2
    rw [hL, i11_post] at e
    have := h128; omega
  refine spec_bind objection_bytes_spec fun i13 ei13 => ?_
  step as ⟨bytes2, eb2⟩
  step as ⟨a, ea⟩
  step as ⟨i14, ei14⟩
  have hr : i14.val + 16 ≤ 2 ^ 24 := by
    rw [ei14, vec_len_val, ← lL]; exact rows_le m hv _ fun _ => by rw [eF]; have := hT; rw [eT] at this; have := hv.1.2.1; rw [hx.who] at this; simp [committee] at this; omega
  step as ⟨i15, ei15⟩
  all_goals try (rw [hmax]; simp; omega)
  refine Option.Rel.some (BatchIs.mk ?_ ?_ ?_ ?_ ?_ ?_)
  · show Rust.bytes a.val = _
    rw [ea, deref_val, eb2, __post1, bytes_post, s2_post, to_slice_val, enm, hcount, i11_post, i12_post, ei13, hen, ← lL,
      of_batch_val]
    simp only [Party.cut, List.drop_zero, Nat.zero_add, bytes_length, List.append_assoc]
    rw [olen]; simp
  · rfl
  · show Rust.bytes sp.val = _ ∧ _
    have hf : List.filter (fun j => decide (HelloAt O m.who (m.name O) (nats val.val) (Rust.bytes b.val) j)) (List.range (nats val.val).length) =
        List.range (nats val.val).length := List.filter_eq_self.2 fun k hk => by simpa using hP k (List.mem_range.1 hk)
    rw [hf] at hsp1
    refine ⟨?_, by simp, ?_⟩
    · rw [hsp1]; simp [List.flatMap]
    · intro y hy
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
      have := List.mem_range.1 hk
      simp only [Party.cut, List.length_take, List.length_drop, bytes_length]
      have hk6 : (k + 1) * 6259 ≤ (nats val.val).length * 6259 := Nat.mul_le_mul_right _ this
      rw [lL] at hk6
      omega
  · exact ⟨ecodes, fun a ha => ⟨(obound a ha).1, (obound a ha).2.1⟩⟩
  · show x.committee.f.val = m.who.f; rw [eF]
  · show i15.val = m.rows (nats val.val).length + 16; rw [ei15, ei14, vec_len_val, lL]
theorem batchOf_len {m : Party.Task} {b : Bytes} {B : Party.Batch} (h : Party.batchOf O m b = some B) :
    1 + B.listed.length * 6260 ≤ b.length := by
  cases hL : Party.parties b 0 m.who.all with
  | none => simp [Party.batchOf, hL] at h
  | some L =>
  cases hob : Party.objections O m.who L b (1 + L.length * 6260) with
  | none => rw [batchOf_none hL (fun objs h' => by rw [hob] at h'; cases h')] at h; cases h
  | some objs =>
  by_cases hc : m.who.T ≤ L.length ∧ L.length ≤ m.who.T + m.who.f ∧ ∀ k < L.length, HelloAt O m.who (m.name O) L b k
  · rw [batchOf_some hL hob hc] at h
    cases h
    exact (objections_some hob).2.1
  · rw [batchOf_none hL (fun objs _ hc' => hc hc')] at h; cases h
theorem early_each_ok {Z : Type} {f : Z → Result Z} (hf : ∀ x, f x ⦃ _ => True ⦄) (l : List Z) : zeroize.each f l ⦃ _ => True ⦄ := by
  induction l with
  | nil => simp [zeroize.each]
  | cons x l ih =>
    unfold zeroize.each
    exact spec_bind (hf x) fun _ _ => spec_bind ih fun _ _ => (spec_ok _).2 trivial
theorem early_wipe_array {Z : Type} {N : Usize} {inst : zeroize.Zeroize Z} (h : ∀ x, inst.zeroize x ⦃ _ => True ⦄) (a : Array Z N) :
    Array.Insts.ZeroizeZeroize.zeroize inst a ⦃ _ => True ⦄ :=
  spec_bind (early_each_ok h _) fun _ _ => (spec_ok _).2 trivial
theorem slice_ne (a c : Slice U8) : core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a c =
    ok (!decide (a.val = c.val)) :=
  ne_of_eq _ (by simpa [Slice.Insts.CoreCmpPartialEqSlice] using slice_eq a c)
@[step] theorem early_session_seed_spec (hA : Answers O) (s d : Array U8 64#usize) (i : U32) :
    hash.session_seed s d i ⦃ r => bytes r.val = O.sessionSeed (bytes s.val) (bytes d.val) i.val ⦄ := hA.sessionSeed s d i
theorem start_spec : StartSpec O := by
  intro hw hA keyed x ym me b seed hi hp hb
  have hi0 := hi
  obtain ⟨hB, hP⟩ := hi
  simp only [Phase, hp] at hP
  obtain ⟨hst, hbs, hsp, hhello, hhl, hrec, hmis, hfail, hblank⟩ := hP
  have hmax := links_max hw
  unfold member.Member.start
  cases me with
  | none =>
    simp only [Option.map_none, Party.Member.start]
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Gives, abort]
    first | exact ⟨rfl, hi0⟩ | exact ⟨rfl, rfl, rfl, hi0⟩
  | some id =>
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (shape_of_spec hw hA x.task ym.task hB.task hB.valid b hb) fun o ho => ?_
  cases o with
  | none =>
    have hnone : Party.batchOf O ym.task (bytes b.val) = none := by
      cases h : Party.batchOf O ym.task (bytes b.val) with
      | none => rfl
      | some B => rw [h] at ho; cases ho
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, spec_ok]
    simp only [Option.map_some, Party.Member.start, hnone]
    first | exact ⟨rfl, hi0⟩ | exact ⟨rfl, rfl, rfl, hi0⟩
  | some sh =>
  obtain ⟨B, hBo, hsB⟩ : ∃ B, Party.batchOf O ym.task (bytes b.val) = some B ∧ BatchIs sh B := by
    cases h : Party.batchOf O ym.task (bytes b.val) with
    | none => rw [h] at ho; cases ho
    | some B => rw [h] at ho; cases ho with | some hr => exact ⟨B, rfl, hr⟩
  have hL := batchOf_listed hB.valid hBo
  have hlen := batchOf_len hBo
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  have hnd : (nats sh.listed.val).Nodup := by rw [hsB.listed]; exact hL.sane.nodup
  have lm : sh.listed.val.length = B.listed.length := by rw [← hsB.listed]; simp
  have h128 := hL.sane.few
  have hme : x.links.me.val = ym.me := hB.me.1
  step as ⟨i, ei⟩
  refine spec_bind (place_spec sh.listed.deref x.links.me (by simpa using hnd)) fun i1 ei1 => ?_
  simp only [deref_val, hsB.listed, hme] at ei1
  have hi1 : i1.val ≤ 128 := by rw [ei1]; exact List.idxOf_le_length.trans h128
  have hiv : i.val ≤ 129 := by rw [ei]; simp [lm]; omega
  step as ⟨i2, ei2⟩
  step as ⟨i3, ei3⟩
  step as ⟨at', eat⟩
  refine spec_bind (place_spec sh.listed.deref x.links.me (by simpa using hnd)) fun i4 ei4 => ?_
  simp only [deref_val, hsB.listed, hme] at ei4
  simp only [Option.map_some, Party.Member.start, hBo]
  have lB : (nats sh.listed.val).length = B.listed.length := by rw [hsB.listed]
  split
  · rename_i heq
    have hnot : ym.me ∉ B.listed := by
      have := congrArg UScalar.val heq
      rw [ei4, vec_len_val, lm] at this
      exact List.idxOf_eq_length_iff.1 this
    refine (spec_ok _).2 ?_
    rw [if_pos (Or.inl hnot)]
    exact ⟨rfl, rfl, rfl, hi0⟩
  rename_i hne
  have hmem : ym.me ∈ B.listed := by
    by_contra h; apply hne; apply UScalar.eq_of_val_eq; rw [ei4, vec_len_val, lm]; exact List.idxOf_eq_length_iff.2 h
  have hidx : B.listed.idxOf ym.me < B.listed.length := List.idxOf_lt_length_iff.2 hmem
  have hat : at'.val = 1 + B.listed.length + B.listed.idxOf ym.me * 6259 := by
    rw [eat, ei, ei3, ei1, ei2, vec_len_val, lm]
  have hk6 : (B.listed.idxOf ym.me + 1) * 6259 ≤ B.listed.length * 6259 := Nat.mul_le_mul_right _ hidx
  have hbl : 1 + B.listed.length * 6260 ≤ b.val.length := by simpa using hlen
  have hhl' : 1632 ≤ x.hello.val.length := by rw [← bytes_length, hhello]; exact hhl
  step as ⟨i5, ei5⟩
  step as ⟨i6, ei6⟩
  have hi6 : i6.val = at'.val + 1632 := by rw [ei6, ei5]
  have hbnd : i6.val ≤ b.val.length := by rw [hi6, hat]; omega
  step as ⟨s2, es2, es2'⟩
  step as ⟨i7, ei7⟩
  step as ⟨s3, es3, es3'⟩
  simp only [slice_ne, bind_tc_ok]
  have e2 : bytes s2.val = Party.cut (bytes b.val) at'.val 1632 := by rw [es2, hi6, cut_slice]
  have e3 : bytes s3.val = ym.hello.take 1632 := by
    rw [es3, ei7, ← hhello]; simp [List.slice, bytes_take]
  have hsame : s2.val = s3.val ↔ Party.cut (bytes b.val) (1 + B.listed.length + B.listed.idxOf ym.me * (Party.helloHead + Party.sigBytes))
      Party.helloHead = ym.hello.take Party.helloHead := by
    rw [← bytes_inj, e2, e3, hat]; rfl
  split
  · rename_i hbt
    refine (spec_ok _).2 ?_
    rw [if_pos (Or.inr fun h => by simp at hbt; exact hbt (hsame.2 h))]
    exact ⟨rfl, rfl, rfl, hi0⟩
  rename_i hbf
  have hsame' := hsame.1 (by simpa using hbf)
  rw [if_neg (by push_neg; exact ⟨hmem, hsame'⟩)]
  have hk : Keyed x.task.committee := Keyed.of_valid (hB.task.who ▸ hB.valid.1)
  have hent : ∀ l ∈ B.listed, Entry x.task.committee l := fun l hl => by
    have := hL.within l hl; rw [hB.task.who] at this
    simp [Party.Committee.all, Party.upTo, committee, strings] at this; exact ⟨this.1, by omega⟩
  have hme256 : x.links.me.val < 256 := by rw [hme]; have := (hL.sane.range _ hmem).2; omega
  step as ⟨a, ea⟩
  refine spec_bind (early_wipe_array (fun _ => (spec_ok _).2 trivial) x.batch_seed) fun a1 _ => ?_
  refine spec_bind (seals_spec sh B hsB hL.sane x.task.committee hent hk x.links.me hme256 a x.link hA) fun sealed ⟨es1, es1'⟩ => ?_
  refine spec_bind (deal_spec sh B hsB hL.sane x.links.me (by rw [hme]; exact hmem) a sealed.deref _ (by rw [deref_val]; exact es1)
    ⟨by simp [Party.Batch.seals], es1'⟩ hw hA) fun d ⟨ed1, ed2, ed3, ed4, ed5, ed6, ed7⟩ => ?_
  simp only [ct.open_slice, bind_tc_ok]
  have hhd : d.header.val.length ≤ 2 ^ 14 := by rw [ed5]; exact hL.sane.headerLen
  have hsig : ∀ s : alloc.vec.Vec U8, bytes s.val = (caller x id).sign O "gyre/header" (B.named O 14 ym.me (bytes d.header.val)) → s.val.length = 4627 := fun s hs => by rw [← bytes_length, hs]; exact identity_sign_length hA _ _ _
  step*
  all_goals try (simp only [deref_val] at *; rw [hmax]; simp [y_post, alloc.slice.Slice.into_vec]; omega)
  all_goals try (have lv : v.val.length = 4627 := (by rw [← bytes_length, v_post]; exact sign_length hA _ _ _ _); simp only [deref_val] at *; rw [hmax]; simp [ret1_post, y_post, alloc.slice.Slice.into_vec, lv]; omega)
  all_goals try (have lv : v.val.length = 4627 := (by rw [← bytes_length, v_post]; exact sign_length hA _ _ _ _); simp only [deref_val] at *; rw [hmax]; simp [ret2_post, ret1_post, y_post, alloc.slice.Slice.into_vec, lv]; omega)
  have hseed : bytes a.val = O.sessionSeed seed B.sid ym.me := by rw [ea, hbs, hsB.sid, hme]
  have hwho : committee x.task.committee = ym.task.who := hB.task.who.symm
  have hlink : bytes x.link.val = ym.link := hB.link (hblank.2.2.2.2 fun c => by
    rw [← hhello, c] at hhl; exact absurd hhl (by decide))
  rw [hseed, hwho, hlink, hme] at ed1 ed2 ed3 ed7
  rw [hseed, hme] at ed4
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [ret3_post, ret2_post, ret1_post, y_post, bytes_append, deref_val, ed1, ed2, v_post, a2_post, hme, ed1,
      Party.Identity.sign, caller, identity, header_bytes]
    simp [alloc.slice.Slice.into_vec, message.DEAL]
    rfl
  · refine ⟨{ hB with }, ?_⟩
    simp only [Phase]
    refine ⟨?_, ⟨hsB, hL.sane, hmem, hL.f, hL.within, hL.count, hL.len⟩, ⟨hseed, hsp⟩, ⟨_, rfl, ed1, ed3, ed7, ?_⟩,
      ?_, ?_, hmis, hfail, hblank⟩
    · trivial
    · exact ed4
    · simp [seeds, hrec]
    · simp
theorem joined_secrets {keyed : Bool} {x : member.Member} {y : Party.Member} (hi : Inv O keyed x y)
    (hph : (∃ own got missing failed test, y.phase = .objected own got missing failed test) ∨ ∃ r, Early y r) :
    Joined x y ∧ Secrets x y := by
  obtain ⟨hB, hP⟩ := hi
  rcases hph with ⟨own, got, missing, failed, test, hp⟩ | ⟨r, hp, hv, hl⟩
  · simp only [Phase, hp] at hP; exact ⟨hP.2.1, hP.2.2.1⟩
  · simp only [Phase, hp, hv, hl, Bool.false_eq_true, if_false] at hP; exact ⟨hP.1, hP.2.2.1⟩
theorem entries {keyed : Bool} {x : member.Member} {y : Party.Member} (hB : Base O keyed x y) (hJ : Joined x y) :
    ∀ j ∈ x.shape.listed.val, Entry x.task.committee j.val := fun j hj => by
  have := hJ.within j.val (by rw [← hJ.shape.listed]; simp only [nats, List.mem_map]; exact ⟨j, hj, rfl⟩)
  rw [hB.task.who] at this
  simp [Party.Committee.all, Party.upTo, committee, strings] at this; exact ⟨this.1, by omega⟩
theorem answer_spec : AnswerSpec O := by
  intro hw hA keyed x y b hi hph hb
  have hmax := links_max hw
  obtain ⟨hJ, hS⟩ := joined_secrets hi hph
  have hB := hi.1
  have hk : Keyed x.task.committee := Keyed.of_valid (hB.task.who ▸ hB.valid.1)
  unfold member.Member.answer
  refine spec_bind (objections_at_spec x.task.committee x.shape.listed.deref b 0#usize (by simpa using entries hB hJ) hk hA)
    fun o eo => ?_
  simp only [deref_val, hJ.shape.listed, ← hB.task.who] at eo
  rw [show ((0#usize : Usize).val) = 0 from rfl] at eo
  cases o with
  | none =>
    have hn : Party.objections O y.task.who y.batch.listed (bytes b.val) 0 = none := by
      cases h : Party.objections O y.task.who y.batch.listed (bytes b.val) 0 with
      | none => rfl
      | some l => rw [h] at eo; cases eo
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, spec_ok]
    simp only [Party.Member.answer, hn]
    exact ⟨rfl, rfl, rfl, hi⟩
  | some codes =>
  obtain ⟨l, hl, ecodes⟩ : ∃ l, Party.objections O y.task.who y.batch.listed (bytes b.val) 0 = some l ∧
      nats codes.val = l.map fun a => 256 * a.1 + a.2 := by
    cases h : Party.objections O y.task.who y.batch.listed (bytes b.val) 0 with
    | none => rw [h] at eo; cases eo
    | some l => rw [h] at eo; simp only [Option.map_some, Option.some.injEq] at eo; exact ⟨l, rfl, eo⟩
  obtain ⟨llen, -, lbound⟩ := objections_some hl
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  have lc : codes.val.length = l.length := by simpa using congrArg List.length ecodes
  step as ⟨y0, ey0⟩
  refine spec_bind (put_answers_spec _ x.shape y.batch hJ.shape hJ.sane x.links.me x.seed codes.deref l (by simpa using ecodes)
    (fun a ha => ⟨(lbound a ha).2.2.1, (lbound a ha).2.1⟩) (by simp [alloc.slice.Slice.into_vec, ey0]; rw [hmax, lc, llen]; simp at hb ⊢; omega) hA)
    fun v ev => ?_
  simp only [spec_ok, Party.Member.answer, hl]
  refine ⟨rfl, rfl, ?_, hi⟩
  rw [ev, hS.1, hB.me.1]
  simp [alloc.slice.Slice.into_vec, message.ANSWER, ey0]
  rfl
end Refine.Gyre
