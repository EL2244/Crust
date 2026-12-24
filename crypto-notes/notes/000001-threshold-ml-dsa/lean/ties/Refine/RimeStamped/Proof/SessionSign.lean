import Refine.RimeStamped.Proof.SessionCommit
import Refine.RimeStamped.Proof.SessionAnswer
/-! # once.rs: the tests before the approval, and Sign -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Mldsa87.Encoding Sess
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)} {k : Stamped.Token ρ (φ.world87 κ)} {c : Stamped.Batch ρ}
namespace Sess
omit X in
theorem spec_each {ι α : Type} {m : Result α} {P : ι → Prop} {Q : ι → α → Prop} (i : ι) (h : P i) (all : ∀ i, P i → m ⦃ Q i ⦄) :
    m ⦃ r => ∀ i, P i → Q i r ⦄ := by
  obtain ⟨r, e, -⟩ := spec_imp_exists (all i h)
  rw [e] at all ⊢
  exact (spec_ok _).2 fun i h => (spec_ok _).1 (all i h)
omit X in
theorem opens_iff (y : Asked ρ) (S : SignerSet (G φ κ)) : Opens O g c y S ↔
    ((listOf S.1).find? fun j => decide ((hs O (.commit g.gid j (y.sd j))).1 ≠ c.cms j)) = none := by
  simp only [Opens, List.find?_eq_none, mem_listOf, decide_eq_true_eq, ne_eq, not_not]
theorem digest_spec {y : Asked ρ} (hX : Computes φ O) (h : Ready O x g a) (w : once.Bound) (hw : IsBound g a w k c) (sds : Slice U8)
    (hd : bytes sds.val = (listOf k.S.1).flatMap fun j => (y.sd j).bytes) : once.Signer.digest x w sds ⦃ r =>
    ((listOf k.S.1).find? fun j => decide ((hs O (.commit g.gid j (y.sd j))).1 ≠ c.cms j)).elim (Gives r (dig · = digestOf O g k.S c y))
      fun _ => Refuses r .coordinator ⦄ := by
  unfold once.Signer.digest
  refine spec_bind (opened_batch_spec (q' := y) hX h.keyed _ hw.1.set _ _ (by simpa using hw.2) hd) ?_
  rintro ⟨dg, failed⟩ ⟨q1, q2⟩
  generalize ((listOf k.S.1).find? fun j => decide ((hs O (.commit g.gid j (y.sd j))).1 ≠ c.cms j)) = f at q2 ⊢
  cases f with
  | none => exact spec_ite (fun _ => (spec_ok _).2 ⟨_, rfl, q1⟩) fun d => absurd (UScalar.eq_of_val_eq q2) d
  | some j =>
    have q2' : failed.val = j.val + 1 := q2
    refine spec_ite (fun e => by rw [e] at q2'; simp at q2') fun _ => ?_
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
theorem ask_spec (hX : Computes φ O) (h : Ready O x g a) (w : once.Bound) (hw : IsBound g a w k c) (b : Slice U8) : once.Signer.ask x w b ⦃ r =>
    ((∀ u y, ¬ IsAsk k.S (bytes b.val) u y) → Refuses r .malformed) ∧
    ∀ u y, IsAsk k.S (bytes b.val) u y → if u ≠ k.u then Refuses r .refused else
      Matches r (step O g a () (y.req u) ⟨none, some (k, some c)⟩).1 (askBlame O g.gid k.S c.cms y.sd)
        fun z _ => IsAsked O g a z k c y ⦄ := by
  have := big; have sz := sizes ρ h.keyed.row.mem; have ht := h.keyed.row.t
  have seeds (y : Asked ρ) : ((listOf k.S.1).flatMap fun j => (y.sd j).bytes).length = 48 * ρ.t := by rw [row_length, listOf_length, k.S.2]
  have len (u : Dig) (y : Asked ρ) (e : IsAsk k.S (bytes b.val) u y) : b.length = 67 + 48 * ρ.t + y.ctx.length + y.msg.length := by
    have := of_bytes e.2; simp [askedBytes, seeds] at this ⊢; omega
  have bad {r : Res once.Asked} (e : r = .Err .Malformed) (n : ∀ u y, ¬ IsAsk k.S (bytes b.val) u y) {P : Dig → Asked ρ → Prop} {Q : Prop} :
      (Q → Refuses r .malformed) ∧ ∀ u y, IsAsk k.S (bytes b.val) u y → P u y := ⟨fun _ => ⟨_, e, rfl⟩, fun u y e => absurd e (n u y)⟩
  unfold once.Signer.ask
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨u, rfl, h1⟩ | ⟨rfl, d⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (bad rfl fun u y e => by have := len u y e; simp at d; scalar_tac))
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  have hi' : i.val = 48 * ρ.t := by scalar_tac
  refine spec_bind (take_at h1 _) ?_
  rintro ⟨_, r2⟩ (⟨sds, rfl, h2, l2⟩ | ⟨rfl, d⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (bad rfl fun u y e => by have := len u y e; simp at d; scalar_tac))
  refine try_ok _ _ (spec_bind (word_at h2) ?_)
  rintro ⟨_, r3⟩ (⟨ctr, rfl, h3⟩ | ⟨rfl, d⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (bad rfl fun u y e => by have := len u y e; simp at d; scalar_tac))
  refine try_ok _ _ (spec_bind (byte_at h3) ?_)
  rintro ⟨_, r4⟩ (⟨n, rfl, h4⟩ | ⟨rfl, d⟩)
  swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (bad rfl fun u y e => by have := len u y e; simp at d; scalar_tac))
  have hl : (core.convert.num.FromUsizeU8.from n).val = n.val := by scalar_tac
  have hl' : n.val < 256 := by scalar_tac
  have head (u' : Dig) (y : Asked ρ) (e : IsAsk k.S (bytes b.val) u' y) : dig u = u' ∧
      bytes sds.val = ((listOf k.S.1).flatMap fun j => (y.sd j).bytes) ∧ y.ctr.bytes = le16 ctr.val ∧ n.val = y.ctx.length ∧
      ∀ z, bytes b.val = [] ++ bytes u.val ++ bytes sds.val ++ le16 ctr.val ++ [byte n] ++ z → z = y.ctx ++ y.msg := by
    obtain ⟨z, hz⟩ := h4.2.2
    have e' : bytes b.val = u'.bytes ++ ((listOf k.S.1).flatMap fun j => (y.sd j).bytes) ++ y.ctr.bytes ++ [.ofNat 256 y.ctx.length] ++ (y.ctx ++ y.msg) := by
      rw [e.2, askedBytes]; simp
    obtain ⟨a1, -⟩ := List.append_inj (hz.trans e') (by simp [seeds]; omega)
    refine ⟨?_, ?_, ?_, ?_, fun z ez => List.append_cancel_left (a1 ▸ ez.symm.trans e')⟩ <;>
      obtain ⟨a2, a3⟩ := List.append_inj' a1 rfl <;> obtain ⟨a4, a5⟩ := List.append_inj' a2 (by simp) <;>
      obtain ⟨a6, a7⟩ := List.append_inj a4 (by simp)
    exacts [dig_of (by simpa using a6), a7, a5.symm, by
      have := congrArg Fin.val (List.cons.inj a3).1; have := e.1
      simp [Nat.mod_eq_of_lt (show y.ctx.length < 256 by omega)] at *; omega]
  refine try_ok _ _ (spec_bind (take_at h4 _) ?_)
  rintro ⟨_, r5⟩ (⟨ctx, rfl, h5, l5⟩ | ⟨rfl, d⟩)
  swap
  · exact try_err _ _ (by
      simp only [residual]; exact (spec_ok _).2 (bad rfl fun u y e => by have := len u y e; have := (head u y e).2.2.2.1; simp at d; scalar_tac))
  refine try_ok _ _ (spec_bind (rest_at h5) ?_)
  rintro ⟨_, r6⟩ ⟨msg, rfl, e⟩
  refine try_ok _ _ (spec_bind (show content.CONTEXT ⦃ z => z.val = 189 ⦄ by unfold content.CONTEXT content.STAMP; step*) fun m hm =>
    spec_ite (fun d => (spec_ok _).2 (bad rfl fun u y e => by have := e.1; have := (head u y e).2.2.2.1; scalar_tac)) fun d => ?_)
  have lc : ctx.val.length = n.val := l5.trans hl
  have short : ctx.val.length ≤ 189 := by scalar_tac
  have lb := of_bytes e
  have parts (u' : Dig) (y : Asked ρ) (e' : IsAsk k.S (bytes b.val) u' y) : bytes ctx.val = y.ctx ∧ bytes msg.val = y.msg :=
    List.append_inj ((head u' y e').2.2.2.2 _ (e.trans (List.append_assoc ..))) (by rw [← (head u' y e').2.2.2.1]; simpa using lc)
  have reads : ¬ ∀ u y, ¬ IsAsk k.S (bytes b.val) u y := fun no =>
    no (dig u) ⟨fun j => fix 48 ((bytes sds.val).drop (48 * (listOf k.S.1).idxOf j)), fix 2 (le16 ctr.val), bytes ctx.val, bytes msg.val⟩
      ⟨by simpa using short, by
        rw [e, askedBytes, row_of _ (listOf_nodup _) _ (by rw [listOf_length, k.S.2]; simp; omega), bytes_fix_self _ (by simp), dig_bytes,
          show byte n = Fin.ofNat 256 (bytes ctx.val).length from Fin.ext (by simp [lc, Nat.mod_eq_of_lt hl'])]; simp⟩
  simp only [array_ne, bind_tc_ok]
  refine spec_ite (fun d => (spec_ok _).2 ⟨fun n => absurd n reads, fun u' y e' => ?_⟩) fun d => ?_
  · rw [if_pos fun w => (by simpa using d : u ≠ _) (Aeneas.Std.Array.ext _ _ (dig_inj.2 ((head _ _ e').1.trans (w.trans hw.1.hd.symm))))]; exact ⟨_, rfl, rfl⟩
  have eu : dig u = k.u := by rw [← hw.1.hd]; exact congrArg dig (by simpa using d)
  refine spec_bind (owns_spec h _) fun o ho => ?_
  rw [if_pos (ho.2 hw.1.owner)]
  obtain ⟨u₀, y₀, e₀⟩ : ∃ u y, IsAsk k.S (bytes b.val) u y := by simpa using reads
  refine spec_mono (spec_each (P := fun z : Dig × Asked ρ => IsAsk k.S (bytes b.val) z.1 z.2) (Q := fun z r => Matches r
    (step O g a () (z.2.req k.u) ⟨none, some (k, some c)⟩).1 (askBlame O g.gid k.S c.cms z.2.sd) fun w _ => IsAsked O g a w k c z.2)
    (u₀, y₀) e₀ ?_) fun r hr => ⟨fun n => absurd n reads, fun u' y e' => by
      rw [← (head _ _ e').1, if_neg (not_not.2 eu), eu]; exact hr (u', y) e'⟩
  rintro ⟨u', y⟩ e'
  dsimp only at e' ⊢
  obtain ⟨-, p1, p2, -⟩ := head _ _ e'
  obtain ⟨p3, p4⟩ := parts _ _ e'
  have most : y.msg.length ≤ ρ.most := by
    have : msg.val.length ≤ Usize.max := msg.property
    have := usize_small
    rw [← p4, Rust.bytes_length]; omega
  rw [step_sign O g a () k c y e'.1 most, askBlame]
  simp only [opens_iff]
  refine spec_bind (digest_spec (y := y) hX h w hw _ (by simpa using p1)) fun z hz => ?_
  generalize hf : ((listOf k.S.1).find? fun j => decide ((hs O (.commit g.gid j (y.sd j))).1 ≠ c.cms j)) = f at hz ⊢
  cases f with
  | some j =>
    obtain ⟨e, rfl, he⟩ := hz
    rw [if_neg (by simp)]
    exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 ⟨_, rfl, he⟩)
  | none =>
    obtain ⟨dg, rfl, q1⟩ := hz
    refine try_ok _ _ (spec_bind (stamped_spec hX h.keyed dg q1 ctr p2 _ _ (by simpa using p3) (by simpa using p4) (by simpa using short)
      (by simp at lb ⊢; scalar_tac)) fun t ht => spec_ite (fun d => (spec_ok _).2 ?_) fun d => (spec_ok _).2 ?_)
    · have ok' : IsAsked O g a { b := w, c := t, ctx := ctx, msg := msg } k c y :=
        ⟨hw, ht, (opens_iff y _).2 hf, ht.passes.1 d, p3, p4, e'.1, most⟩
      rw [if_pos ⟨rfl, ht.passes.1 d⟩]
      split <;> exact ⟨_, rfl, ok'⟩
    · rw [if_neg fun w => d (ht.passes.2 w.2)]; exact ⟨_, rfl, rfl⟩

/-! ## Sign -/
theorem stays_spec (hX : Computes φ O) (h : Ready O x g a) (tk : Array U8 64#usize) (ht : dig tk = k.tau) :
    once.Signer.stays x tk ⦃ r => r.val = (!quits a k).toNat ⦄ := by
  have sz := sizes ρ h.keyed.row.mem
  unfold once.Signer.stays
  refine spec_bind (hX.f _ _ _ _ tk (by simp) (by simp)) fun w hw => ?_
  have lw : w.val.length = 1 := by simpa using congrArg List.length hw
  step as ⟨blk, hb⟩
  have ek : fixed 136 blk.val = φ.F a.rootKey 4 2 k.tau := by
    have := congrArg (·[0]?) hw
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show 0 < w.val.length by omega), Option.map_some] at this
    rw [hb, ← h.root, ← ht, ← show frame.TAG.val = 4 by unfold frame.TAG; rfl]
    simpa using this
  step as ⟨i, hi⟩
  step as ⟨blk', hb'⟩
  obtain rfl : blk' = blk := hb'.trans hb.symm
  step as ⟨j, hj⟩
  have bi : i.val < 256 := by scalar_tac
  have bj : j.val < 256 := by scalar_tac
  have low' : quits a k = decide (i.val = 0 ∧ j.val % 16 = 0) := by
    have get (p : Fin 4) : (B.take 4 (Prf.use φ.F a.rootKey (.abort k.tau) : Seed) p).val = (blk'.val[p.val]!).val := by
      have := p.isLt
      simp only [Prf.use, B.take, B.slice, Block.cut, ← ek]
      rw [dif_pos (by omega), Rust.fixed, fix, Fin.val_ofNat, Nat.mod_eq_of_lt (by simp; omega), zero_add, zero_add,
        List.getD_eq_getElem _ _ (by simp; omega), getElem!_pos blk'.val _ (by simp; omega)]
      simp [bytes, byte]
    rw [quits, Mldsa87.low, show ρ.eb = 12 by omega, Rime.le, Fin.sum_univ_four, get, get, get, get, hi, hj]
    simp only [Fin.val_zero, Fin.val_one, getElem!_pos blk'.val 0 (by simp), getElem!_pos blk'.val 1 (by simp), ← hi, ← hj]
    refine decide_eq_decide.2 ?_
    show (i.val * 256 ^ 0 + j.val * 256 ^ 1 + _ * 256 ^ 2 + _ * 256 ^ 3) % 2 ^ 12 = 0 ↔ _
    omega
  rw [low']
  simp only [lift, bind_tc_ok]
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  step as ⟨z, hz, _⟩
  have ex : (core.convert.num.FromU32U8.from (i ||| j &&& 15#u8)).val = i.val ||| j.val % 16 := by
    rw [show (core.convert.num.FromU32U8.from (i ||| j &&& 15#u8)).val = (i ||| j &&& 15#u8).val by scalar_tac, UScalar.val_or, UScalar.val_and]
    exact congrArg _ (Nat.and_two_pow_sub_one_eq_mod _ 4)
  have lt : i.val ||| j.val % 16 < 2 ^ 8 := Nat.or_lt_two_pow bi (by omega)
  have zero : i.val ||| j.val % 16 = 0 ↔ i.val = 0 ∧ j.val % 16 = 0 := Nat.or_eq_zero_iff
  rw [hv, hu, ex, Nat.shiftRight_eq_div_pow] at hz
  rw [show (UScalar.cast .U8 z).val = z.val % 256 by simp, hz]
  generalize i.val ||| j.val % 16 = n at lt zero
  by_cases d : n = 0
  · rw [decide_eq_true (zero.1 d), d]; rfl
  · rw [decide_eq_false (mt zero.2 d)]; show _ = 1; omega
variable {q : once.Asked} {y : Asked ρ} {picks : Slice (Option rime.steer.Pick)}
variable (O g a k c y) in
/-- The reply of the model's Sign. -/
def replyAt (j : Fin ρ.K) : Option (Vec 7 Fq) := if quits a k then none else answersAt O g a k c y j
theorem core_bits_spec (hX : Computes φ O) (h : Ready O x g a) {t : once.Token} (ht : IsToken g a t k) (hp : ArePicks O g k.S c y picks.val)
    (lb : Array U8 64#usize) (hl : dig lb = labelAt O (sessionOf O g k.S c y) (pickAt O g k.S c y)) (sh : arith.Pair)
    (hs' : IsPair 512 sh (shareOf a.E a.i k.S)) (st : U8) (hst : st.val = (!quits a k).toNat) : once.Signer.core_bits x t sh lb picks st
    ⦃ b => b.val.length = ρ.K ∧ ∀ j : Fin ρ.K, (b.val[j.val]!).val = (replyAt O g a k c y j).isSome.toNat ⦄ := by
  have := big; have := sizes ρ h.keyed.row.mem
  unfold once.Signer.core_bits once.Signer.core_bits_loop
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z hz => spec_bind (wiped_spec _ _) ?_
  rintro _ rfl
  refine index_loop _ (fun m (b : alloc.vec.Vec U8) => b.val.length = ρ.K ∧
    ∀ j : Fin ρ.K, (b.val[j.val]!).val = if j.val < m then (replyAt O g a k c y j).isSome.toNat else 0) _ _ _ _ (by simp)
    ⟨by simp [hz.1, hp.1], fun j => by simp [hz.1, hp.1]⟩ ?_ ?_
  · rintro m it it' b hm e ⟨h1, h2⟩
    have hm' : m.val < ρ.K := by simpa [hp.1] using hm
    unfold once.Signer.core_bits_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index picks m (by rw [hp.1]; exact hm')) fun o ho => ?_
    have r := hp.2 ⟨m.val, hm'⟩
    rw [← ho] at r
    have next {b' : alloc.vec.Vec U8} (l : b'.val.length = ρ.K) (old : ∀ j : Fin ρ.K, j.val ≠ m.val → b'.val[j.val]! = b.val[j.val]!)
        (new : (b'.val[m.val]!).val = (replyAt O g a k c y ⟨m.val, hm'⟩).isSome.toNat) : b'.val.length = ρ.K ∧
        ∀ j : Fin ρ.K, (b'.val[j.val]!).val = if j.val < m.val + 1 then (replyAt O g a k c y j).isSome.toNat else 0 := ⟨l, fun j => by
      by_cases d : j.val = m.val
      · obtain rfl : j = ⟨m.val, hm'⟩ := Fin.ext d
        rw [if_pos (by simp)]; exact new
      · rw [old j d, h2 j]; exact if_congr (by omega) rfl rfl⟩
    revert next
    unfold replyAt answersAt
    generalize pickAt O g k.S c y ⟨m.val, hm'⟩ = p at r ⊢
    intro next
    cases r with
    | none => exact (spec_ok _).2 ⟨_, rfl, next h1 (fun _ _ => rfl) (by rw [h2 ⟨m.val, hm'⟩, if_neg (lt_irrefl _)]; split <;> rfl)⟩
    | some r =>
      obtain ⟨v, y1, y2⟩ := ht.cores.2 ⟨m.val, hm'⟩ hm'
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 y1
      step as ⟨w, hw⟩
      subst hw
      refine spec_bind (accept_at hX h sh hs' _ lb m hm' _ (chal_of r) _ y2) fun u hu => ?_
      step as ⟨old, back, _, hback⟩
      simp only [lift, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, next (by simp [hback, h1]) (fun j d => by simp [hback, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm d)]) ?_⟩
      rw [show (back (st &&& u)).val[m.val]! = st &&& u by simp [hback, h1, hm'], UScalar.val_and, hst, hu, Option.bind_some, shareAt, ht.tk, hl, r.c.1]
      generalize acceptsAt O a _ _ _ _ _ _ = z
      cases quits a k <;> cases z <;> rfl
  · rintro it it' b e ⟨h1, h2⟩
    unfold once.Signer.core_bits_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun j => by rw [h2 j, if_pos (by simp [hp.1])]⟩
omit X in
theorem modq_mix {n : ℕ} (u : Digits ρ) (v : Fin ρ.m → Vec n ℤ) : modq (mix u v) = mix u fun j => modq (v j) := by
  simp only [mix, ← modq_scale]; funext i; simp [modq, Finset.sum_apply]
theorem mixed_spec (h : Ready O x g a) (hq : IsAsked O g a q k c y) (j : Usize) (hj : j.val < ρ.K) : once.Signer.mixed x q j ⦃ r =>
    r.one.val.length = 7 ∧ In (-(2 ^ 30)) (2 ^ 30) r.one.val ∧ vq 7 r.one.val = modq ((k.body.x ⟨j.val, hj⟩).1 + (k.body.g ⟨j.val, hj⟩).1 +
      mix (digitsAt O g k.S c y ⟨j.val, hj⟩) fun i => (k.body.r i).1) ⦄ := by
  have := big; have sz := sizes ρ h.keyed.row.mem; have hm := bases_length h.keyed.row; have h7 := h.keyed.row.level.l'
  have dg := hq.content.digits hq.passes; have sm := hq.bound.1.sums
  have top : ρ.m * (j.val + 1) ≤ ρ.K * ρ.m := by rw [mul_comm ρ.K]; exact Nat.mul_le_mul_left _ hj
  have few : ρ.K * ρ.m ≤ 33 * 48 := Nat.mul_le_mul (by omega) (by omega)
  have hq' : (Common.q : ℤ) = 8380417 := rfl
  unfold once.Signer.mixed
  refine spec_bind (wiped_spec _ _) ?_
  rintro _ rfl
  have em : x.g.row.bases.len.val = ρ.m := by simpa using hm
  refine spec_bind (Usize.mul_spec (by rw [em]; rw [Nat.mul_succ] at top; omega)) fun i hi => ?_
  step as ⟨i1, hi1⟩
  refine spec_bind (Usize.mul_spec (by rw [em, hi1]; omega)) fun i2 hi2 => ?_
  rw [em] at hi hi2; rw [hi1] at hi2
  have ld := dg.1
  rw [Nat.mul_succ] at hi2 top
  step as ⟨s, hs', ls⟩
  refine spec_bind (mix_spec h.keyed.row.mem (n := 7) (by norm_num) s _ _ h7 (u := digitsAt O g k.S c y ⟨j.val, hj⟩)
    ⟨by simp only [Slice.length] at ls; omega, fun b p => ?_⟩ (by simpa using hq.bound.1.columns)) fun w hw => ?_
  · have := b.isLt
    rw [← dg.2 ⟨j.val, hj⟩ b p, hs', List.slice, List.getElem!_eq_getElem?_getD (l := List.take _ _), List.getElem?_take_of_lt (by omega),
      List.getElem?_drop, hi, ← List.getElem!_eq_getElem?_getD]
  refine spec_bind (extend_spec' _ (fun _ => clone_poly _) _ _ (by simp [hw.1]; omega)) fun v hv => ?_
  have hv' : v.val = w.val := by rw [hv]; simp
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  rw [h7] at hi3 hi5; rw [hi4] at hi5
  have lsm := sm.1
  step as ⟨s3, hs3, l3⟩
  have l3' : s3.val.length = 7 := by simp only [Slice.length] at l3; omega
  have at3 (p : ℕ) (hp : p < 256 * 7) : coef s3.val p = coef q.b.x.sums.val (1792 * j.val + p) := by
    rw [coef, coef, hs3, List.slice, List.getElem!_eq_getElem?_getD (l := List.take _ _), List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      ← List.getElem!_eq_getElem?_getD, show (1792 * j.val + p) / 256 = i3.val + p / 256 by omega, show (1792 * j.val + p) % 256 = p % 256 by omega]
  have small (p : ℕ) (hp : p < 256 * 7) : |1 * coef s3.val p| < 2 ^ 30 ∧ -(2 ^ 30) < coef w.val p + 1 * coef s3.val p ∧ coef w.val p + 1 * coef s3.val p < 2 ^ 30 := by
    have := MaskedForm.Tie.Sess.In.coef sm.2.1 (i := 1792 * j.val + p) (by rw [sm.1]; omega)
    have := MaskedForm.Tie.Sess.In.coef hw.2.1 (i := p) (by rw [hw.1]; omega)
    rw [at3 p hp, abs_lt]; omega
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  have lv : v.slice.val.length = 7 := by show v.val.length = 7; rw [hv', hw.1]
  refine spec_bind (add_times_spec 1#i32 s3 v.slice (l3'.trans lv.symm) fun p hp => ?_) fun z ⟨z1, z2⟩ => (spec_ok _).2 ?_
  · have := small p (by simpa [Slice.length, lv] using hp)
    rw [show v.slice.val = w.val from hv', abs_lt, abs_lt]; rw [abs_lt] at this; simp only [show (1#i32).val = 1 from rfl]; omega
  have lz : z.val.length = 7 := z1.trans lv
  have z3 (p : ℕ) (hp : p < 256 * 7) : coef z.val p = coef w.val p + 1 * coef s3.val p := by
    rw [z2 p (by simpa [Slice.length, lv] using hp), show v.slice.val = w.val from hv']; rfl
  refine ⟨lz, in_iff.2 fun p hp => ?_, funext fun p => ?_⟩
  · rw [vec_mk_val, lz] at hp; rw [vec_mk_val, z3 p hp]; have := small p hp; omega
  · have := p.isLt
    have e := congrFun hw.2.2 p
    rw [← modq_mix] at e
    rw [vq, vec_mk_val, z3 p (by omega), at3 p (by omega), sm.2.2 ⟨j.val, hj⟩ hj p]
    simp only [vq, modq, Pi.add_apply] at e ⊢
    push_cast; rw [e]; ring
theorem sign_spec (hX : Computes φ O) (h : Ready O x g a) (hq : IsAsked O g a q k c y) (named : Array U8 64#usize) (s : U16) (e m : Slice U8) :
    once.Signer.sign_once x q named s e m ⦃ r => if ¬ (dig named = g.gid ∧ Approves s e m k.S y) then Refuses r .refused else
      Gives r fun out => bytes out.val = answerBytes (replyAt O g a k c y) ⦄ := by
  have := big; have sz := sizes ρ h.keyed.row.mem; have hK := h.keyed.row.attempts; have ht := h.keyed.row.t; have tok := hq.bound.1
  unfold once.Signer.sign_once
  refine spec_bind (serves_key h named _) fun o ho => spec_ite (fun d₀ => ?_) fun d₀ =>
    (spec_ok _).2 (by rw [if_pos fun w => d₀ (ho.2 ⟨w.1, tok.owner⟩)]; exact ⟨_, rfl, rfl⟩)
  refine spec_bind (approves_spec _ _ _ _ _ _) fun ap hap => ?_
  have iff : ap = true ↔ Approves s e m k.S y := by rw [hap, deref_val, deref_val, hq.ctx, hq.msg, show q.b.x.s.val = setNo k.S.1 from tok.set]; rfl
  refine spec_ite (fun d => ?_) fun d => (spec_ok _).2 (by rw [if_pos fun w => d (iff.2 w.2)]; exact ⟨_, rfl, rfl⟩)
  simp only [if_neg (not_not.2 (And.intro (ho.1 d₀).1 (iff.1 d))), lift, bind_tc_ok]
  step as ⟨i, hi⟩
  have hi' : i.val = 64 * ρ.t := by scalar_tac
  have lm : (members k.S.1 (c.cms ·)).length = 64 * ρ.t := by rw [members_eq, row_length, listOf_length, k.S.2]
  have ll := of_bytes hq.bound.2
  rw [listedBytes, List.length_append, lm] at ll
  step as ⟨tot, htot, _⟩
  refine spec_bind (picks_spec hX h.keyed tot (by rw [htot, bytes_drop, hq.bound.2, hi', listedBytes, List.drop_left' lm]) hq.content hq.passes)
    fun pk hp => ?_
  refine spec_bind (challenges_spec hX h.keyed q.c.ssid (picks := pk.deref) (by simpa using hp)) fun lb hl => ?_
  rw [hq.content.ssid] at hl
  refine spec_bind (h.scaled k.S _ tok.set tok.mem) fun sh hsh => spec_bind (stays_spec hX h _ tok.tk) fun st hst => ?_
  refine spec_bind (core_bits_spec hX h tok (picks := pk.deref) (by simpa using hp) lb hl sh hsh st hst) fun bits hb => ?_
  refine spec_bind (ct.open_slice_spec _ _) fun _ _ => ?_
  step as ⟨n1, hn1⟩
  refine spec_bind (response_len_at h.keyed.row) fun n hn => ?_
  step as ⟨n2, hn2⟩
  rw [hn] at hn2
  step as ⟨n3, _⟩
  refine spec_bind (flags_spec _ (by omega) (fun j => (replyAt O g a k c y j).isSome) (by rw [deref_val]; exact hb)) fun f hf => ?_
  have lf := of_bytes hf
  rw [flagBytes_length] at lf
  refine spec_bind (extend_spec _ _ (by simp)) fun out ho' => ?_
  unfold once.Signer.sign_once_loop
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec U8 => bytes o.val = bytes out.val ++ (List.finRange ρ.K).flatMap fun j => told (replyAt O g a k c y j)) ?_
    fun o eo => (spec_ok _).2 ⟨_, rfl, by beta_reduce; rw [eo, ho', answerBytes_eq, ← hf]; simp⟩
  refine index_loop _ (fun m (o : alloc.vec.Vec U8) => o.val.length ≤ 32 + 5152 * m ∧
    bytes o.val = bytes out.val ++ ((List.finRange ρ.K).take m).flatMap fun j => told (replyAt O g a k c y j)) _ _ _ _ (by simp)
    ⟨by simp [ho']; omega, by simp⟩ ?_ ?_
  · rintro j it it' o hj e' ⟨h1, h2⟩
    have hj' : j.val < ρ.K := by omega
    unfold once.Signer.sign_once_loop.body
    simp only [e', bind_tc_ok]
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hj'), List.flatMap_append, ← List.append_assoc, ← h2,
      show (List.finRange ρ.K)[j.val]'(by simpa using hj') = ⟨j.val, hj'⟩ by simp]
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have bit := hb.2 ⟨j.val, hj'⟩
    have lb' := hb.1
    step as ⟨u, hu⟩
    rw [getElem!_pos _ _ (by simpa [lb'] using hj'), ← hu] at bit
    refine spec_ite (fun d => ?_) fun d => ?_
    swap
    · refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      generalize replyAt O g a k c y ⟨j.val, hj'⟩ = z at bit
      cases z
      · rw [told_none, List.append_nil]
      · exact absurd (UScalar.eq_of_val_eq bit) d
    have lp := hp.1
    step as ⟨o1, ho1⟩
    have r := hp.2 ⟨j.val, hj'⟩
    rw [getElem!_pos _ _ (by simpa [lp] using hj'), ← ho1] at r
    rw [d] at bit
    unfold replyAt answersAt at bit ⊢
    split_ifs at bit ⊢
    · cases bit
    generalize pickAt O g k.S c y ⟨j.val, hj'⟩ = z at r bit ⊢
    cases r with
    | none => cases bit
    | some r =>
      rw [Option.bind_some, shareAt] at bit ⊢
      split_ifs at bit with acc
      swap; · cases bit
      rw [if_pos acc, told_some]
      unfold once.Signer.put_response
      simp only [LawfulMonad.bind_assoc]
      refine spec_bind (mixed_spec h hq j hj') fun w hw => ?_
      refine spec_bind (respond_at hX h sh hsh _ tok.set lb j hj' _ (chal_of r) w hw o (by omega)) fun o' e'' =>
        (spec_ok _).2 ⟨_, rfl, ?_, by rw [e'', r.c.1, hl]; rfl⟩
      have := of_bytes e''
      simp at this; omega
  · rintro it it' o e' ⟨h1, h2⟩
    unfold once.Signer.sign_once_loop.body
    simp only [e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h2, List.take_of_length_le (by simp [hK])]⟩
end Sess
end Rime.Mldsa87.StampedTie
