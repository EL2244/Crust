import Refine.Stateless.Proof.RoundsTops
import Refine.Stateless.Proof.KeysWrite
/-! # The hash of an evaluator's key tags, as sent and as read -/
noncomputable section
namespace Refine.Stateless.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions Classical nunatak_stateless
open Refine.Nunatak (IsTag RustTag tagBytes below_iff)

theorem range_mul {α : Type} (f : ℕ → List α) (n m : ℕ) : (List.range (n * m)).flatMap f =
    (List.range m).flatMap fun a => (List.range n).flatMap fun b => f (n * a + b) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, List.range_add, List.flatMap_append, ih, List.range_succ, List.flatMap_append]; simp [List.flatMap_map]
theorem tag_of {t : RustTag} {x : Tag} (h : IsTag t x) : Stored.tagOf t = x :=
  funext fun r => by rw [Stored.tagOf, (below_iff.1 h).2 r, ZMod.natCast_zmod_val]
theorem lasting_bytes {u : List RustTag} {U} (h : IsLasting u U) : Stored.tagged u = setBytes U := by
  have e : List.range 11 = (highs ++ lows).map place := by decide
  have e' : List.range 256 = (List.finRange 256).map Fin.val := by simp
  rw [Stored.tagged, h.1, show 2816 = 256 * 11 from rfl, range_mul, e, e', setBytes, List.flatMap_map]
  refine List.flatMap_congr fun p _ => ?_
  rw [List.flatMap_map]
  exact List.flatMap_congr fun c _ => by rw [tag_of (h.2 p c)]
theorem lasting_below {u : List RustTag} {U} (h : IsLasting u U) : ∀ i < u.length, ∀ r < 9, ((u[i]!).val[r]!).val < q := by
  intro i hi r hr
  rw [h.1] at hi
  obtain ⟨p, ep⟩ : ∃ p : Poly, place p = i / 256 := by
    by_cases c : i / 256 < 5
    exacts [⟨.inl ⟨_, c⟩, rfl⟩, ⟨.inr ⟨i / 256 - 5, by omega⟩, by simp only [place]; omega⟩]
  have t := (below_iff.1 (h.2 p ⟨i % 256, by omega⟩)).2 ⟨r, hr⟩
  rw [ep, Nat.div_add_mod] at t
  exact t ▸ ZMod.val_lt _

variable [nunatak_stateless.Ext] {T : Streams} {O : Oracles} {K : Keys} {e : Party} {k : keys.Keys}
theorem set_hash_spec (D : Draws T) (v : Std.Array U8 64#usize) (u : Slice RustTag) {U} (h : IsLasting u.val U) :
    party.set_hash v u ⦃ r => bytes r.val = .ofFn (T.view (ascii "held-set") (bytes v.val ++ setBytes U)) ⦄ := by
  have := usize_big
  have lu := h.1
  unfold party.set_hash
  step with tag_len as ⟨i, ei⟩
  step with Stored.lasting_len as ⟨j, ej⟩
  refine room_mul (by rw [ei, ej]; norm_num) fun a ea => room_add (by rw [ea, ei, ej]; simp) fun b _ => ?_
  simp only [lift, bind_tc_ok, alloc.vec.Vec.with_capacity]
  step with code_fixed_spec (alloc.vec.Vec.new U8) v.to_slice (by simp; omega) as ⟨x, ex⟩
  have lx : x.val.length = 64 := by simpa using congrArg List.length ex
  step with Stored.put_tags_spec u x (by omega) (lasting_below h) as ⟨y, ey⟩
  have ly : y.val.length = 64 + 27 * 2816 := by
    have := congrArg List.length ey
    rwa [List.length_append, Stored.tagged_length, bytes_length, bytes_length, lx, lu] at this
  refine spec_mono (D.view _ _ (brief (by simp)) (brief (by rw [deref_val]; omega))) fun r hr => ?_
  rw [hr, deref_val, ey, ex, lasting_bytes h]
  congr 2
  simp
/-- The message to the dealer carries the hash on the link with party i. -/
def Hashes (k : keys.Keys) (s : link.Session) (i : ℕ) : Prop :=
  (listing s).attempts = true ∧ bytes (k.names.val[i]!).val ≠ List.replicate 64 0
omit [nunatak_stateless.Ext] in
theorem hashes_set_part (s : link.Session) (i : Usize) : Part (party.hashes_set k s i) fun b => b = decide (Hashes k s i.val) := by
  unfold party.hashes_set Hashes
  rw [kind_eq, bind_tc_ok, attempts_eq]
  refine Part.ite (fun c => Part.use (index_part _ _) fun a ea => ?_) fun c => Part.ret (by simp at c; simp [c])
  rw [array_ne, ea]
  exact Part.ret (by simp at c; simp [c, unnamed_iff])
omit [nunatak_stateless.Ext] in
theorem hashes_set_eq (s : link.Session) (i : Usize) (hi : i.val < 4) :
    party.hashes_set k s i = ok (decide (Hashes k s i.val)) := by
  have p := hashes_set_part (k := k) s i
  unfold party.hashes_set at p ⊢
  rw [kind_eq, bind_tc_ok, at_eq k.names i hi, bind_tc_ok, array_ne] at p ⊢
  split at p
  · rw [if_pos ‹_›]; exact congrArg ok (p _ rfl)
  · rw [if_neg ‹_›]; exact congrArg ok (p _ rfl)
/-- A run at work appends the hash of the key tags of its setting. -/
theorem put_set_hash_eq (R : Runs O) (D : Draws T) (hk : HoldsKeys K e k) {r : party.Run} {g w1 dealt}
    (hb : Begun (listing r.session) (setting O K (listing r.session) e g w1 dealt) r) (hf : K.Fits (listing r.session) e)
    (out : Buf) : ∃ d : Std.Array U8 64#usize, party.Run.put_set_hash r k out =
      (if Hashes k r.session (listing r.session).D then alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out d.to_slice
        else ok out) ∧ (Hashes k r.session (listing r.session).D → bytes d.val = .ofFn (T.view (ascii "held-set")
          (bytes r.view.val ++ setBytes (setting O K (listing r.session) e g w1 dealt).U))) := by
  have hv := hb.session.2.1
  have e0 : (r.parties.val[0]!).val = (listing r.session).D := by rw [hb.session.2.2.1]; rfl
  have h0 : (r.parties.val[0]!).val < 4 := e0 ▸ hv.1
  obtain ⟨⟨j, p⟩, eo, hj, -⟩ := spec_imp_exists (other_spec hb rfl)
  unfold party.Run.put_set_hash
  rw [eo, at_eq r.parties 0#usize (by simp)]
  simp only [bind_tc_ok, Std.uncurry_apply_pair]
  erw [hashes_set_eq _ _ h0, e0]
  by_cases c : Hashes k r.session (listing r.session).D
  · have ky := (Late.keyed R hk g w1 dealt hv (hb.role.imp And.right And.right) hf c.1).shown
    rw [← e0, ← hj] at ky
    obtain ⟨d, ed, hd⟩ := spec_imp_exists (set_hash_spec D r.view (alloc.vec.Vec.deref _) (by rw [deref_val]; exact ky))
    refine ⟨d, ?_, fun _ => hd⟩
    simp only [c, decide_true, if_true, bind_tc_ok, at_eq k.key_tags j (hj ▸ Fin.isLt _), lift]
    erw [at_eq _ _ h0, bind_tc_ok, ed, bind_tc_ok]
  · exact ⟨r.view, by simp [c], fun h => absurd h c⟩
omit [nunatak_stateless.Ext] in
theorem begun_move {s L} {r r' : party.Run} (h : Begun s L r) (e : kept r' = kept r) : Begun s L r' := by
  cases r; cases r'
  simp only [kept, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -, -, -, -, -, rfl, rfl, -⟩ := e
  exact ⟨h.1, h.2, h.3, h.4⟩
theorem proof_round_binds (R : Runs O) (D : Draws T) (hk : HoldsKeys K e k) {r₀ r : party.Run} {g w1 dealt}
    (hb : Begun (listing r₀.session) (setting O K (listing r₀.session) e g w1 dealt) r₀) (hf : K.Fits (listing r₀.session) e)
    (c : Hashes k r₀.session (listing r₀.session).D) (h : (kept r, r.done) = (kept r₀, r₀.done)) :
    Part (party.Run.proof_round r k) fun y => ∀ o, y.1 = .Ok o → .ofFn (T.view (ascii "held-set")
      (bytes r₀.view.val ++ setBytes (setting O K (listing r₀.session) e g w1 dealt).U)) <:+ bytes o.2.val := by
  have ek : kept r = kept r₀ := congrArg Prod.fst h
  have es : r.session = r₀.session := congrArg (·.1) ek
  have ev : r.view = r₀.view := congrArg (·.2.2.2.2.2.1) ek
  rw [← es] at hb hf c ⊢
  rw [← ev]
  replace hb := begun_move hb ek
  unfold party.Run.proof_round
  iterate 3 refine Part.bind fun _ _ => ?_
  refine Part.bind fun ⟨_, a⟩ _ => Part.pair ?_
  iterate 12 refine Part.bind fun _ _ => ?_
  refine Part.tried (fun _ _ => ?_) fun _ _ => Part.passed (Part.ret (by rintro o ⟨⟩))
  iterate 5 refine Part.bind fun _ _ => ?_
  refine Part.bind fun x _ => ?_
  obtain ⟨d, ed, hd⟩ := put_set_hash_eq R D hk (r := { r with adder := a, top_view := r.view }) (begun_move hb rfl) hf x
  rw [ed, if_pos c]
  refine Part.use (extend_part _ _) fun y ey => Part.ret ?_
  rintro _ ⟨⟩
  rw [← hd c, show y.val = _ from ey, bytes_append, Std.Array.val_to_slice]
  exact List.suffix_append _ _
/-- The message to the dealer goes out, and ends with B. -/
def Ends (B : Bytes) (y : Res (Std.Array Buf 3#usize × Std.Array Bool 3#usize) × party.Run) : Prop :=
  ∀ o, y.1 = .Ok o → o.2.val[0]! = true ∧ B <:+ bytes (o.1.val[0]!).val
theorem proves_ends {B : Bytes} {r : party.Run} (h : Part (party.Run.proof_round r k) fun y => ∀ o, y.1 = .Ok o → B <:+ bytes o.2.val)
    (j : Usize) (hj : j = 1#usize ∨ j = 2#usize) : Part (do
      let (y, r1) ← party.Run.proof_round r k
      let cf ← core.result.Result.Insts.CoreOpsTry.branch y
      match cf with
      | .Continue val1 =>
        let (to_other, to_dealer) := val1
        massert (j < 3#usize)
        let (x, back) ← Array.index_mut_usize
          (Array.make 3#usize [alloc.vec.Vec.new U8, alloc.vec.Vec.new U8, alloc.vec.Vec.new U8]) j
        let out1 ← Array.update (back x) j to_other
        massert (0#usize < 3#usize)
        let (x2, back1) ← Array.index_mut_usize out1 0#usize
        let out3 ← Array.update (back1 x2) 0#usize to_dealer
        let due1 ← Array.update (Array.make 3#usize [true, false, false] : Std.Array Bool 3#usize) j true
        ok (.Ok (out3, due1), r1)
      | .Break residual =>
        let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Std.Array Buf 3#usize × Std.Array Bool 3#usize) (core.convert.FromSame Abort) residual
        ok (r2, r1) : Result (Res _ × party.Run)) (Ends B) := by
  refine Part.use h fun ⟨y, r₂⟩ hy => Part.pair ?_
  refine Part.tried (fun ⟨m₁, m₂⟩ ey => ?_) fun _ _ => Part.passed (Part.ret (by rintro o ⟨⟩))
  have hm : B <:+ bytes m₂.val := hy _ ey
  have j3 : j.val < 3 := by rcases hj with rfl | rfl <;> simp
  refine Part.pair (Part.bind fun _ _ => Part.bind fun _ _ => Part.pair (Part.bind fun a _ => Part.bind fun _ _ => ?_))
  rw [mut_eq a 0#usize (by simp), bind_tc_ok]
  refine Part.pair ?_
  rw [update_eq _ 0#usize _ (by simp), bind_tc_ok, update_eq _ j _ j3, bind_tc_ok]
  refine Part.ret fun o eo => ?_
  obtain rfl := core.result.Result.Ok.inj eo
  have la : a.val.length = 3 := a.property
  refine ⟨by rcases hj with rfl | rfl <;> simp [Std.Array.make], ?_⟩
  simpa [la] using hm
theorem evaluator_ends {B : Bytes} {r : party.Run} {p v} (hx : r.exchanges.val ≠ 0) (hr : r.round = r.exchanges)
    (h : ∀ r₁ : party.Run, (kept r₁, r₁.done) = (kept r, r.done) →
      Part (party.Run.proof_round r₁ k) fun y => ∀ o, y.1 = .Ok o → B <:+ bytes o.2.val) :
    Part (party.Run.evaluator_round r k p v) (Ends B) := by
  have other : Part (party.Run.other r) fun y => y.2 = 1#usize ∨ y.2 = 2#usize := by
    rw [other_eq]; exact Part.ret (by split <;> simp)
  unfold party.Run.evaluator_round
  refine Part.use other fun ⟨_, j⟩ hj => Part.pair (Part.bind fun _ _ => Part.bind fun _ _ => ?_)
  refine Part.ite (fun c => absurd (by rw [← hr, c]; rfl) hx) fun _ => Part.ite (fun _ => ?_) fun c => absurd hr.le c
  refine Part.ite (fun _ => ?_) fun _ => ?_
  · iterate 3 refine Part.bind fun _ _ => ?_
    refine Part.tried (fun _ _ => ?_) fun _ _ => Part.passed (Part.ret (by rintro o ⟨⟩))
    refine Part.bind fun ⟨_, a⟩ _ => Part.pair (Part.ite (fun _ => ?_) fun _ => Part.ret (by rintro o ⟨⟩))
    refine Part.ite (fun _ => Part.ret (by rintro o ⟨⟩)) fun _ => Part.ite (fun c => absurd hr (ne_of_lt c)) fun _ => ?_
    exact proves_ends (h { r with adder := a } rfl) j hj
  · refine Part.bind fun _ _ => Part.use (receive_dealt_kept (F := (kept r, r.done)) rfl) fun ⟨_, r₁⟩ h₁ => Part.pair ?_
    refine Part.tried (fun _ _ => ?_) fun _ _ => Part.passed (Part.ret (by rintro o ⟨⟩))
    iterate 3 refine Part.bind fun _ _ => ?_
    refine Part.tried (fun _ _ => ?_) fun _ _ => Part.passed (Part.ret (by rintro o ⟨⟩))
    refine Part.bind fun ⟨_, a⟩ _ => Part.pair (Part.ite (fun _ => ?_) fun _ => Part.ret (by rintro o ⟨⟩))
    refine Part.ite (fun _ => Part.ret (by rintro o ⟨⟩)) fun _ => Part.bind fun _ _ => ?_
    refine Part.ite (fun _ => ?_) fun _ => Part.ret (by rintro o ⟨⟩)
    refine Part.ite (fun c => absurd hr (ne_of_lt c)) fun _ => ?_
    exact proves_ends (h { r₁ with adder := a } h₁) j hj
theorem binds (R : Runs O) (D : Draws T) (hk : HoldsKeys K e k) (r : party.Run) (p v o r' g w1 dealt)
    (hb : Begun (listing r.session) (setting O K (listing r.session) e g w1 dealt) r) (hf : K.Fits (listing r.session) e)
    (ha : (listing r.session).attempts = true) (hn : K.M.named e (listing r.session).D ≠ List.replicate 64 0)
    (hx : r.exchanges.val ≠ 0) (hr : r.round = r.exchanges) (h : party.Run.evaluator_round r k p v = ok (.Ok o, r')) :
    o.2.val[0]! = true ∧ .ofFn (T.view (ascii "held-set")
      (bytes r.view.val ++ setBytes (setting O K (listing r.session) e g w1 dealt).U)) <:+ bytes (o.1.val[0]!).val :=
  evaluator_ends hx hr (fun _ => proof_round_binds R D hk hb hf ⟨ha, (hk.marks ⟨_, hb.session.2.1.1⟩).2 ▸ hn⟩) _ h o rfl

omit [nunatak_stateless.Ext] in
theorem coins_224 : check.COINS_LEN ⦃ n => n.val = 224 ⦄ := by
  unfold check.COINS_LEN check.COINS check.COIN_BYTES check.FIRST_COIN_BYTES nunatak.params.LEVELS
  step*
omit [nunatak_stateless.Ext] in
theorem read_moves (x : Slice U8) (a n : Usize) : Part (link.read x a n) fun y => ∀ s, y.1 = .Ok s → y.2.val = a.val + n.val := by
  refine Part.mono (Part.of_spec (read_spec x a n)) ?_
  rintro ⟨r, a'⟩ h s rfl
  simp only [uncurry'_pair] at h
  split at h
  exacts [h.choose_spec.2.2, absurd h.1 (by simp)]
theorem dealer_verdict_len (r : party.Run) (x : Slice U8) (i j s : Usize) : Part (party.Run.dealer_verdict r k x i j s) fun y =>
    ∀ o, y = .Ok o → x.val.length = if Hashes k r.session j.val then 352 else 288 := by
  unfold party.Run.dealer_verdict
  refine Part.use (hashes_set_part _ _) fun b eb => Part.use (Q := fun n => n.val = if Hashes k r.session j.val then 64 else 0) ?_
    fun n en => ?_
  · subst eb
    exact Part.ite (fun c => Part.ret (by rw [if_pos (of_decide_eq_true c)]; rfl))
      fun c => Part.ret (by rw [if_neg (by simpa using c)]; rfl)
  refine Part.use (Part.of_spec (got_view x 0#usize (by simp))) fun ⟨y, a⟩ hy => Part.pair ?_
  have hy := taken (n := 64) hy (by simp)
  refine Part.tried (fun v ev => ?_) fun _ _ => Part.passes (by rintro o ⟨⟩)
  have ea : a.val = 64 := by
    split at hy
    · simpa using hy.choose_spec.2.2
    · rw [show y = _ from ev] at hy; cases hy
  refine Part.use (Part.of_spec coins_224) fun m em => Part.use (read_moves _ _ _) fun ⟨_, a₁⟩ h₁ => Part.pair ?_
  refine Part.tried (fun _ e₁ => ?_) fun _ _ => Part.passes (by rintro o ⟨⟩)
  refine Part.bind fun _ _ => Part.use (read_moves _ _ _) fun ⟨_, a₂⟩ h₂ => Part.pair ?_
  refine Part.tried (fun _ e₂ => ?_) fun _ _ => Part.passes (by rintro o ⟨⟩)
  refine Part.ite (fun _ => Part.ret (by rintro o ⟨⟩)) fun c _ _ _ _ => ?_
  have l : a₂.val = x.val.length := by simpa using c
  have g₁ : a₁.val = a.val + m.val := h₁ _ e₁
  have g₂ : a₂.val = a₁.val + n.val := h₂ _ e₂
  split at en <;> rename_i c' <;> simp only [c', if_true, if_false] <;> omega
theorem takes (r : party.Run) (p : Std.Array Buf 3#usize) (o r') (hn : r.round.val = r.exchanges.val + 1)
    (h : party.Run.dealer_round r k p = ok (.Ok o, r')) : ∀ j ∈ [1, 2], (p.val[j]!).val.length =
      if Hashes k r.session (r.parties.val[j]!).val then 352 else 288 := by
  suffices Part (party.Run.dealer_round r k p) fun y => ∀ o, y.1 = .Ok o → ∀ j ∈ [1, 2], (p.val[j]!).val.length =
    if Hashes k r.session (r.parties.val[j]!).val then 352 else 288 from this _ h o rfl
  unfold party.Run.dealer_round
  refine Part.bind fun a _ => Part.ite (fun c => absurd hn (by have : r.round.val < r.exchanges.val := c; omega)) fun _ => ?_
  refine Part.ite (fun c => absurd hn (by rw [c]; omega)) fun _ => ?_
  refine Part.bind fun _ _ => Part.ite (fun _ => ?_) fun _ => Part.ret (by rintro o ⟨⟩)
  simp only [at_eq r.parties 1#usize (by simp), at_eq r.parties 2#usize (by simp), at_eq p 1#usize (by simp),
    at_eq p 2#usize (by simp), bind_tc_ok]
  refine Part.use (dealer_verdict_len _ _ _ _ _) fun y₁ h₁ => ?_
  refine Part.tried (fun _ e₁ => ?_) fun _ _ => Part.passed (Part.ret (by rintro o ⟨⟩))
  refine Part.use (dealer_verdict_len _ _ _ _ _) fun y₂ h₂ => ?_
  refine Part.tried (fun _ e₂ => ?_) fun _ _ => Part.passed (Part.ret (by rintro o ⟨⟩))
  have g₁ := h₁ _ e₁
  have g₂ := h₂ _ e₂
  rw [deref_val] at g₁ g₂
  intro _ _ _ _ j hj
  obtain rfl | rfl : j = 1 ∨ j = 2 := by simpa using hj
  exacts [g₁, g₂]

end Refine.Stateless.Round
