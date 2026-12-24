import Refine.Nunatak.Proof.Keygen.Draws
import Refine.Nunatak.Proof.Keygen.Plan
import Refine.Nunatak.Proof.Keygen.Layout
/-! # The link: tags and pads, for key generation and for an import -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)
open nunatak.keygen (Job)

/-! ## The job's tests -/

def Signs : Job → ℕ → Prop
  | .Generate roles, i => i ≠ roles.dealer.val
  | .Import, _ => False
def Carries : Job → ℕ → ℕ → ℕ → Prop
  | .Generate roles, r, i, j => r = 2 ∧ i = roles.first.val ∧ j = roles.second.val ∨ r = 3 ∧ i = roles.second.val ∧ j = roles.first.val
  | .Import, _, _, _ => False
def Joins (i j x y : ℕ) : Prop := i = x ∧ j = y ∨ i = y ∧ j = x
def finalIdx : Job → ℕ → ℕ → ℕ → Option ℕ
  | .Generate roles, r, i, j => if r = 3 ∧ Joins i j roles.first.val roles.second.val then some 0
      else if r = 3 ∧ Joins i j roles.dealer.val roles.second.val then some 1
      else if r = 4 ∧ Joins i j roles.dealer.val roles.first.val then some 2 else none
  | .Import, _, _, _ => none
theorem usize_ext {a b : Usize} : a = b ↔ a.val = b.val := ⟨congrArg _, UScalar.eq_of_val_eq⟩
theorem signs_spec (job : Job) (i : Usize) : nunatak.keygen.signer job i ⦃ b => (b = true ↔ Signs job i.val) ⦄ := by
  cases job <;> simp [nunatak.keygen.signer, Signs, usize_ext]
theorem carries_spec (job : Job) (r i j : Usize) :
    nunatak.keygen.carries_held job r i j ⦃ b => (b = true ↔ Carries job r.val i.val j.val) ⦄ := by
  cases job with
  | Import => simp [nunatak.keygen.carries_held, Carries]
  | Generate roles =>
    simp only [nunatak.keygen.carries_held, Carries, usize_ext]
    split_ifs <;> simp_all [usize_ext] <;> omega
theorem joins_spec (i j x y : Usize) : nunatak.keygen.between i j x y ⦃ b => (b = true ↔ Joins i.val j.val x.val y.val) ⦄ := by
  simp only [nunatak.keygen.between, Joins, usize_ext]
  split_ifs <;> simp_all [usize_ext] <;> omega
theorem final_spec (job : Job) (r i j : Usize) :
    nunatak.keygen.final_of job r i j ⦃ o => o.map (·.val) = finalIdx job r.val i.val j.val ⦄ := by
  cases job with
  | Import => simp [nunatak.keygen.final_of, finalIdx]
  | Generate roles =>
    obtain ⟨a, ea, ha⟩ := spec_imp_exists (joins_spec i j roles.first roles.second)
    obtain ⟨b, eb, hb⟩ := spec_imp_exists (joins_spec i j roles.dealer roles.second)
    obtain ⟨c, ec, hc⟩ := spec_imp_exists (joins_spec i j roles.dealer roles.first)
    simp only [nunatak.keygen.final_of, finalIdx, ea, eb, ec, bind_tc_ok, usize_ext, ← ha, ← hb, ← hc]
    split_ifs <;> simp_all
theorem finalIdx_lt {job r i j p} (h : finalIdx job r i j = some p) : p < 3 := by
  cases job with
  | Import => cases h
  | Generate roles => simp only [finalIdx] at h; split_ifs at h <;> cases h <;> omega
theorem bang {α : Type} [Inhabited α] {l : List α} {n m : ℕ} (h : n < l.length) (e : n = m) : l[n] = l[m]! := by
  subst e; simp [h]
theorem set_bang {α : Type} [Inhabited α] {l : List α} {n : ℕ} (h : n < l.length) (v : α) (m : ℕ) :
    (l.set n v)[m]! = if m = n then v else l[m]! := by
  split
  · subst m; simp [h]
  · rename_i e; simp [List.getElem!_eq_getElem?_getD, Ne.symm e]
theorem deref_mut_spec {T : Type} (v : alloc.vec.Vec T) :
    Std.lift (alloc.vec.Vec.deref_mut v) ⦃ s back => s.val = v.val ∧ ∀ x, (back x).val = x.val ⦄ := by
  simp [Std.lift, alloc.vec.Vec.deref_mut]; rfl
theorem third_comm (i j : Party) : third i j = third j i := by revert i j; decide
theorem byte_xor (a b : U8) : byte (a ^^^ b) = byte a ^^^ byte b := by
  refine Fin.ext ?_
  have : a.val ^^^ b.val < 2 ^ 8 := Nat.xor_lt_two_pow a.bv.isLt b.bv.isLt
  show (a ^^^ b).val = (a.val ^^^ b.val) % 256
  rw [UScalar.val_xor, Nat.mod_eq_of_lt (by simpa using this)]

theorem Link.tag_eq : nunatak.keygen.TAG = 32#usize := by unfold nunatak.keygen.TAG; rfl
theorem Link.held_eq : nunatak.keygen.HELD = 64#usize := by unfold nunatak.keygen.HELD; rfl
theorem Link.echo_eq : nunatak.keygen.ECHO = 64#usize := by unfold nunatak.keygen.ECHO; rfl
theorem Link.nonce_eq : nunatak.keygen.NONCE = 32#usize := by unfold nunatak.keygen.NONCE; rfl
theorem Link.digest_eq : nunatak.keygen.DIGEST = 64#usize := by unfold nunatak.keygen.DIGEST; rfl
theorem Link.levels_eq : nunatak.params.LEVELS = 5#usize := by unfold nunatak.params.LEVELS; rfl

/-! ## Tags and pads -/

variable [nunatak.Ext] {H : Hashes} {x : nunatak.keygen.Keygen} {st : State H}
omit [nunatak.Ext] in
theorem Link.chain_spec : nunatak.keygen.CHAIN ⦃ n => n.val = 384 ⦄ := by
  have := usize_big
  unfold nunatak.keygen.CHAIN
  rw [Link.levels_eq, Link.digest_eq]
  step*
/-- What link_tag reads before the body. -/
def rawPre (x : nunatak.keygen.Keygen) (r i j : ℕ) : Bytes := (if Signs x.job i then bytes (x.held.val[i]!).val else []) ++
  (finalIdx x.job r i j).elim [] fun p => bytes (x.work.chains.val[p]!).val
variable (R : Runs H) (L : Keyed H x st)
include R L
theorem pad_spec (key place : Usize) (tag body : Slice U8) {r : ℕ} {i j : Party} (hk : key.val = third i j)
    (hp : place.val = 3 * r + i) (hr : r ≤ 9) (ht : tag.val.length = 32) :
    nunatak.keygen.Keygen.pad x key place tag body ⦃ y => bytes y.val = padded H st r i j (bytes tag.val) (bytes body.val) ⦄ := by
  have := usize_big
  have := (third i j).isLt
  unfold nunatak.keygen.Keygen.pad
  rw [Link.tag_eq]
  step as ⟨n, hn⟩
  step as ⟨s, hs⟩
  have : (alloc.vec.Vec.with_capacity U8 n).val.length + s.val.length ≤ Usize.max := by simp [hs]; omega
  step as ⟨n1, h1⟩
  have : n1.val.length + tag.val.length ≤ Usize.max := by simp [h1, hs]; omega
  step as ⟨n2, h2⟩
  have : key.val < 3 := by omega
  step as ⟨k, hk'⟩
  have sha := R.sha
  step with sha as ⟨nm, hnm⟩
  step as ⟨l, hl⟩
  step as ⟨c, hc⟩
  have str := R.stream
  step with str as ⟨f, hf⟩
  have e : H.str (bytes k.val) (bytes nm.val) (bytes l.val) c.val =
      H.str (str32 (st.keys (third i j))) (H.sha (str64 st.sid ++ bytes tag.val)) (label "pad") (3 * r + i) := by
    congr 1
    · rw [hk', ← L.keys, bang _ hk]
    · rw [hnm, deref_val, h2, h1, hs, ← L.sid]; simp
    · rw [hl]; decide
    · rw [hc, ← hp]; scalar_tac
  rw [e] at hf
  unfold padded
  generalize H.str (str32 _) _ _ _ = g at hf ⊢
  refine index_loop (fun y : Span × Slice U8 × mldsa.keccak.Stream => nunatak.keygen.Keygen.pad_loop.body y.1 y.2.1 y.2.2)
    (fun n y => y.1.val.length = body.val.length ∧ Mldsa.Gives y.2 g n ∧ ∀ m < body.val.length,
      byte y.1.val[m]! = if m < n then byte body.val[m]! ^^^ g m else byte body.val[m]!) _ _ _ _ (by simp) ⟨rfl, hf, by simp⟩ ?_ ?_
  · rintro n it it' ⟨y, t⟩ hn en ⟨a, b, d⟩
    have hn : n.val < body.val.length := by simpa using hn
    simp only [nunatak.keygen.Keygen.pad_loop.body, en, bind_tc_ok]
    dsimp only at a b d
    step with Mldsa.byte_spec as ⟨z, t', hz, ht'⟩
    step as ⟨u, hu⟩
    step as ⟨w, hw⟩
    step as ⟨y', hy⟩
    refine ⟨_, rfl, by simp [hy, a], ht', fun m hm => ?_⟩
    rw [bang _ rfl] at hu
    show byte y'.val[m]! = _
    rw [hy, Slice.set_val_eq, set_bang (a ▸ hn), UScalar.eq_of_val_eq hw]
    have := d m hm
    by_cases o : m = n.val
    · subst o
      rw [if_neg (lt_irrefl _)] at this
      rw [if_pos rfl, if_pos (Nat.lt_succ_self _), byte_xor, hu, this, hz]
    · rw [if_neg o, this]; split_ifs <;> first | rfl | omega
  · rintro it it' ⟨y, t⟩ en ⟨a, -, d⟩
    simp only [nunatak.keygen.Keygen.pad_loop.body, en, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, List.ext_getElem (by simpa using a) fun m h₁ h₂ => ?_⟩
    have hm : m < body.val.length := by simpa using h₂
    have := d m hm
    simp only [Slice.len_val, Slice.length, hm, if_true] at this
    dsimp only at a
    simpa [bytes, a, hm] using this
theorem link_tag_spec (step sender receiver : Usize) (body : Slice U8) {i j : Party} (hi : sender.val = i) (hj : receiver.val = j)
    (ne : i ≠ j) (hr : step.val ≤ 9) (hb : body.val.length < 2 ^ 17)
    (hc : ∀ p ∈ finalIdx x.job step.val i j, (x.work.chains.val[p]!).val.length ≤ 384) :
    nunatak.keygen.Keygen.link_tag x step sender receiver body ⦃ t =>
      bytes t.val = tagOn H st step.val i j (rawPre x step.val i j ++ bytes body.val) ⦄ := by
  have := usize_big
  have := i.isLt
  have := j.isLt
  have t3 := third_val ne
  have : i.val ≠ j.val := fun e => ne (Fin.ext e)
  unfold nunatak.keygen.Keygen.link_tag
  rw [Link.held_eq]
  step as ⟨a, ha⟩
  step as ⟨k, hk⟩
  step as ⟨l, hl⟩
  step as ⟨b, hb'⟩
  step as ⟨c, hc'⟩
  step as ⟨d, hd⟩
  have one := one_use_spec R L k (p := third i j) (by omega) l d (purpose := "link") (by rw [hl]; decide)
  step with one as ⟨key, hkey, _⟩
  step with Link.chain_spec as ⟨e, he⟩
  step as ⟨f, hf⟩
  step as ⟨g, hg⟩
  step with signs_spec as ⟨s, hs⟩
  have first : (if s = true then (do
        let a ← Array.index_usize x.held sender
        let s1 ← lift (Array.to_slice a)
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.with_capacity U8 g) s1)
      else ok (alloc.vec.Vec.with_capacity U8 g)) ⦃ v => bytes v.val = (if Signs x.job i then bytes (x.held.val[i.val]!).val else []) ∧
        v.val.length ≤ 64 ⦄ := by
    rw [hi] at hs
    split
    · rename_i o
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      have : (alloc.vec.Vec.with_capacity U8 g).val.length + z.val.length ≤ Usize.max := by simp [hz]; omega
      step as ⟨w, hw⟩
      rw [bang _ hi] at hy
      rw [if_pos (hs.1 o), hw, hz, ← hy]; simp
    · rename_i o
      simp [mt hs.2 o]
  step with first as ⟨v1, h1, l1⟩
  step with final_spec as ⟨o, ho⟩
  rw [hi, hj] at ho
  have second : (match o with
      | none => ok v1
      | some p => (do
        let v ← Array.index_usize x.work.chains p
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 (alloc.vec.Vec.deref v))) ⦃ v =>
        bytes v.val = rawPre x step.val i j ∧ v.val.length ≤ 448 ⦄ := by
    unfold rawPre
    cases o with
    | none => simp [← ho, h1]; omega
    | some p =>
      have lt : p.val < 3 := finalIdx_lt ho.symm
      have c := hc p.val ho.symm
      step as ⟨y, hy⟩
      rw [bang _ rfl] at hy
      rw [← hy] at c
      have : v1.val.length + y.deref.val.length ≤ Usize.max := by simp; omega
      step as ⟨w, hw⟩
      rw [← ho, hw, bytes_append, h1, deref_val, List.length_append, hy]
      exact ⟨rfl, by rw [← hy]; omega⟩
  step with second as ⟨v2, h2, l2⟩
  step as ⟨v3, h3⟩
  step as ⟨l', hl'⟩
  have mac := R.mac
  unfold Macs at mac
  step with mac as ⟨t, ht⟩
  step
  rw [ht, hkey, deref_val, h3, bytes_append, h2, show bytes l'.val = label "link" by rw [hl']; decide,
    show d.val = 3 * step.val + i by scalar_tac]
  rfl
omit R L in
theorem take_held_spec (i : Usize) (body : Slice U8) (hi : i.val < 3) (hs : 1 ≤ x.step.val)
    (hb : Carries x.job (x.step.val - 1) i.val x.party.val → 64 ≤ body.val.length) :
    nunatak.keygen.Keygen.take_held x i body ⦃ x' => x' = { x with held := x'.held } ∧ ∀ j < 3, bytes (x'.held.val[j]!).val =
      if j = i.val ∧ Carries x.job (x.step.val - 1) i.val x.party.val then (bytes body.val).take 64
      else bytes (x.held.val[j]!).val ⦄ := by
  unfold nunatak.keygen.Keygen.take_held
  rw [Link.held_eq]
  step as ⟨r, hr⟩
  step with carries_spec as ⟨b, hb'⟩
  rw [hr] at hb'
  split
  · rename_i o
    have c := hb'.1 o
    have := hb c
    step as ⟨a, back, ha, hback⟩
    step as ⟨s, back', hs', hback'⟩
    step as ⟨s1, h1⟩
    step as ⟨s2, h2⟩
    intro j hj
    rw [hback, Array.set_val_eq, set_bang (by simpa using hi)]
    by_cases e : j = i.val
    · rw [if_pos e, if_pos ⟨e, c⟩, hback', Array.from_slice_val _ _ (by rw [h2]; assumption), h2, h1, ← bytes_take]
      simp [List.slice]
    · rw [if_neg e, if_neg (e ·.1)]
  · rename_i o
    simp [mt hb'.2 o]

/-! ## send -/

omit R L
variable (H) in
/-- The bytes that send appends for party j. -/
def sentTo (st : State H) (r : ℕ) (box : Outbox field (kem H)) (j : Party) : Bytes :=
  if r < 2 then (if j = st.me then box (st.me + 1) else none).elim [] (msgBytes H) else (box j).elim [] fun m =>
    let tag := tagOn H st r st.me j (headBytes H m ++ msgBytes H m)
    padded H st r st.me j tag (msgBytes H m) ++ tag
omit [nunatak.Ext] in
theorem sealed_eq (r : ℕ) (box : Outbox field (kem H)) : sealed H st r box = (List.finRange 3).flatMap (sentTo H st r box) := by
  unfold sealed sentTo
  split
  · generalize box (st.me + 1) = o
    generalize st.me = p
    fin_cases p <;> simp [List.finRange_succ]
  · rfl
omit [nunatak.Ext] in
theorem tagOn_length (r i j d) : (tagOn H st r i j d).length = 32 := by simp [tagOn]
omit [nunatak.Ext] in
theorem padded_length (r i j t d) : (padded H st r i j t d).length = d.length := by simp [padded]
omit [nunatak.Ext] in
theorem take_finRange {β : Type} (f : Party → List β) (i : Party) :
    ((List.finRange 3).take (i.val + 1)).flatMap f = ((List.finRange 3).take i.val).flatMap f ++ f i := by
  fin_cases i <;> simp [List.finRange_succ]
theorem send_gen (R : Runs H) {out box} (me : x.party.val = st.me) (K : 2 ≤ x.step.val → Keyed H x st) (hr : x.step.val ≤ 9)
    (O : Outs H st x.step.val out box) (heads : 2 ≤ x.step.val → ∀ j : Party, ∀ m ∈ box j,
      headBytes H m = rawPre x x.step.val st.me j ∧ ∀ p ∈ finalIdx x.job x.step.val st.me j, (x.work.chains.val[p]!).val.length ≤ 384) :
    nunatak.keygen.Keygen.send x out ⦃ reply _ => bytes reply.val = sealed H st x.step.val box ⦄ := by
  have big := usize_big
  have total : ((List.finRange 3).flatMap (sentTo H st x.step.val box)).length ≤ Usize.max := by
    by_cases two : x.step.val < 2
    · rw [← sealed_eq, sealed, if_pos two]
      have := (O.2 st.me).1
      rw [if_pos two, if_pos rfl] at this
      rw [← this, bytes_length]
      exact (out.val[st.me.val]!).property
    · have (j : Party) : (sentTo H st x.step.val box j).length ≤ 2 ^ 17 := by
        unfold sentTo
        rw [if_neg two]
        cases e : box j with
        | none => simp
        | some m =>
          have := ((O.2 j).2 (by omega) m e).2
          simp only [Option.elim, List.length_append, padded_length, tagOn_length]; omega
      have a := this 0; have b := this 1; have c := this 2
      simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.length_append, List.length_nil]
      change (sentTo H st _ box 0).length + ((sentTo H st _ box 1).length + ((sentTo H st _ box 2).length + 0)) ≤ _
      omega
  rw [sealed_eq]
  unfold nunatak.keygen.Keygen.send nunatak.keygen.Keygen.send_loop
  refine index_loop (fun y : Span × Std.Array (alloc.vec.Vec U8) 3#usize × alloc.vec.Vec U8 =>
    nunatak.keygen.Keygen.send_loop.body x y.1 y.2.1 y.2.2) (fun k y => (∀ j, k ≤ j → y.1.val[j]! = out.val[j]!) ∧
      bytes y.2.val = ((List.finRange 3).take k).flatMap (sentTo H st x.step.val box)) _ _ _ _ (by simp) ⟨fun _ _ => rfl, rfl⟩ ?_ ?_
  · rintro k it it' ⟨o, v⟩ hk en ⟨same, hv⟩
    have hk : k.val < 3 := hk
    dsimp only at same hv
    obtain ⟨j, hj⟩ : ∃ j : Party, k.val = j := ⟨⟨_, hk⟩, rfl⟩
    have next := take_finRange (sentTo H st x.step.val box) j
    have room : v.val.length + (sentTo H st x.step.val box j).length ≤ Usize.max := by
      rw [← bytes_length, hv, hj, ← List.length_append, ← next]
      refine le_trans ?_ total
      conv_rhs => rw [← List.take_append_drop (j.val + 1) (List.finRange 3), List.flatMap_append, List.length_append]
      omega
    obtain ⟨here, small⟩ := O.2 j
    rw [← hj, ← same _ le_rfl] at here
    have plain (e : bytes (o.val[k.val]!).val = sentTo H st x.step.val box j) : (do
        let v1 ← Array.index_usize o k
        let reply1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v (alloc.vec.Vec.deref v1)
        ok (cont (it', o, reply1)) : Result (ControlFlow (Span × Std.Array (alloc.vec.Vec U8) 3#usize × alloc.vec.Vec U8)
          (alloc.vec.Vec U8 × Std.Array (alloc.vec.Vec U8) 3#usize))) ⦃ r => ∃ s', r = cont (it', s') ∧
        (∀ j, k.val + 1 ≤ j → s'.1.val[j]! = out.val[j]!) ∧
        bytes s'.2.val = ((List.finRange 3).take (k.val + 1)).flatMap (sentTo H st x.step.val box) ⦄ := by
      step as ⟨y, hy⟩
      rw [bang _ rfl] at hy
      have : v.val.length + y.deref.val.length ≤ Usize.max := by rw [deref_val, hy, ← bytes_length (o.val[k.val]!).val, e]; exact room
      step as ⟨w, hw⟩
      exact ⟨_, rfl, fun j l => same j (by omega), by rw [hw, bytes_append, hv, deref_val, hy, e, hj, next]⟩
    simp only [nunatak.keygen.Keygen.send_loop.body, en, bind_tc_ok]
    split
    · rename_i two
      have two : 2 ≤ x.step.val := by scalar_tac
      rw [if_neg (by omega)] at here
      step as ⟨y, hy⟩
      rw [bang _ rfl] at hy
      step as ⟨b, hb⟩
      cases e : box j with
      | none =>
        rw [e] at here
        have z : (o.val[k.val]!).val = [] := bytes_injective here
        rw [if_pos (by rw [hb, hy, z]; rfl)]
        exact plain (by rw [here, sentTo, if_neg (by omega), e]; rfl)
      | some m =>
        rw [e] at here
        replace here : bytes (o.val[k.val]!).val = msgBytes H m := here
        obtain ⟨full, small⟩ := small two m e
        obtain ⟨pre, chains⟩ := heads two j m e
        have ne : st.me ≠ j := by rintro rfl; rw [O.1] at e; cases e
        have t3 := third_val ne
        have := st.me.isLt
        have : st.me.val ≠ j.val := fun e => ne (Fin.ext e)
        have len : (o.val[k.val]!).val.length = (msgBytes H m).length := by rw [← here, bytes_length]
        rw [if_neg (by rw [hb, hy, List.isEmpty_iff]; intro z; rw [z] at here; exact full here.symm)]
        step as ⟨a, ha⟩
        step as ⟨key, hkey⟩
        step as ⟨c, hc⟩
        step as ⟨place, hplace⟩
        step as ⟨y1, hy1⟩
        rw [bang _ rfl] at hy1
        have tg := link_tag_spec R (K two) x.step x.party k y1.deref me hj ne hr (by rw [deref_val, hy1]; omega) chains
        step with tg as ⟨tag, htag⟩
        rw [deref_val, hy1, here, ← pre] at htag
        step as ⟨s1, hs1⟩
        step as ⟨v2, back, hv2, hback⟩
        rw [bang _ rfl] at hv2
        step with deref_mut_spec as ⟨s2, back', hs2, hback'⟩
        have pd := pad_spec R (K two) key place s1 s2 (r := x.step.val) (i := st.me) (j := j) (by omega) (by omega)
          hr (by simp [hs1])
        step with pd as ⟨s3, hs3⟩
        step as ⟨v4, back1, hv4, hback1⟩
        have l3 : s3.val.length = (msgBytes H m).length := by rw [← bytes_length, hs3, padded_length, bytes_length, hs2, hv2, len]
        have e4 : v4.val = s3.val := by rw [hv4, ← hback' s3]; simp [hback]
        step as ⟨s4, hs4⟩
        have : v4.val.length + s4.val.length ≤ Usize.max := by simp [e4, l3, hs4]; omega
        step as ⟨v5, hv5⟩
        step as ⟨v6, hv6⟩
        have e6 : bytes v6.val = sentTo H st x.step.val box j := by
          have : v6 = v5 := by rw [hv6]; simp [hback1]
          rw [sentTo, if_neg (by omega), e, this, hv5, bytes_append, e4, hs3, hs1, hs4, hs2, hv2, here, Array.val_to_slice, htag]
          rfl
        have : v.val.length + v6.deref.val.length ≤ Usize.max := by rw [deref_val, ← bytes_length v6.val, e6]; exact room
        step as ⟨w, hw⟩
        refine ⟨_, rfl, fun j l => ?_, by rw [hw, bytes_append, hv, deref_val, e6, hj, next]⟩
        rw [← same j (by omega), hback1, hback]
        simp only [Array.set_val_eq, List.set_set]
        rw [set_bang (by simpa using hk), if_neg (by omega)]
    · rename_i two
      have two : x.step.val < 2 := by scalar_tac
      exact plain (by rw [here, sentTo, if_pos two, if_pos two])
  · rintro it it' ⟨o, v⟩ en ⟨-, hv⟩
    simp only [nunatak.keygen.Keygen.send_loop.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hv⟩

end Refine.Nunatak.Keygen
