import Refine.Stateless.Proof.RoundsSeal
import Refine.Stateless.Proof.LateClaim
/-! # The dealer's tags, as sent and as read -/
noncomputable section
namespace Refine.Stateless.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless
open Refine.Nunatak (IsTag RustTag tagBytes residuesAt bitsAt)

theorem le_number (x : Bytes) : le x.length (number x) = x := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => Fin.ext ?_
  simp only [le, List.getElem_map, List.getElem_range, Fin.val_ofNat]
  exact Nunatak.number_digit x i h₂
theorem digits_join (B n N : ℕ) (h : N < B ^ n) : Nat.ofDigits B (List.ofFn fun i : Fin n => N / B ^ i.val % B) = N := by
  induction n generalizing N with
  | zero => simp at h; simp [h]
  | succ n ih =>
    have hB : 0 < B := by rcases B with _ | B <;> simp at h ⊢
    rw [List.ofFn_succ, Nat.ofDigits_cons]
    have := ih (N / B) (by rw [Nat.div_lt_iff_lt_mul hB]; rwa [pow_succ] at h)
    simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, this]
    exact Nat.mod_add_div N B
theorem tag_back {x : Bytes} {τ : Tag} (hx : x.length = 27) (h : residuesAt 24 9 x 0 = some τ) : tagBytes τ = x := by
  unfold residuesAt at h
  split at h
  · rename_i c
    obtain rfl := Option.some.inj h
    have lt : number x < (2 ^ 24) ^ 9 := by
      have := Nat.ofDigits_lt_base_pow_length (b := 256) (l := x.map Fin.val) (by norm_num) (by simp)
      simpa [number, hx] using this
    rw [tagBytes, Nunatak.bitPack_eq]
    have e : (fun r : Fin 9 => ((bitsAt 24 x 0 r : ℕ) : Fq).val) = fun r : Fin 9 => number x / (2 ^ 24) ^ r.val % 2 ^ 24 := by
      funext r
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (c r r.isLt), bitsAt, List.drop_zero, pow_mul]
    rw [e, digits_join _ _ _ lt, show 9 * 24 / 8 = x.length from hx.symm, le_number]
  · cases h
/-- The tags read from place a up to place a'. -/
def Span27 (x : Slice U8) (a a' : ℕ) (v : List RustTag) : Prop := ∃ τ : List Tag, List.Forall₂ IsTag v τ ∧
  τ.flatMap tagBytes = ((bytes x.val).drop a).take (27 * τ.length) ∧ (τ ≠ [] → a' ≤ x.val.length) ∧ a' = a + 27 * τ.length
theorem read_tags_part (x : Slice U8) (a n : Usize) : Part (party.read_tags x a n) fun y =>
    ∀ v, y.1 = .Ok v → v.val.length = n.val ∧ Span27 x a.val y.2.val v.val := by
  have := x.property
  unfold party.read_tags party.read_tags_loop
  refine Part.use (Part.of_spec (index_loop _ (fun i (y : Usize × alloc.vec.Vec RustTag × Bool × Abort) =>
    y.2.1.val.length ≤ i ∧ (y.2.2.1 = true → y.2.1.val.length = i ∧ Span27 x a.val y.1.val y.2.1.val))
    (fun y => y.2.2.1 = true → y.2.1.val.length = n.val ∧ Span27 x a.val y.1.val y.2.1.val) _ _ _ (by simp)
    ⟨by simp, fun _ => ⟨by simp, [], by simp, by simp, by simp, by simp⟩⟩ ?_ ?_)) ?_
  · rintro i it it' ⟨p, v, b, w⟩ hi en ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [party.read_tags_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · rename_i c
      obtain ⟨l, τ, f, e, -, ep⟩ := h2 c
      obtain ⟨⟨y, p'⟩, er, h⟩ := spec_imp_exists (Late.read_tag_spec x p)
      simp only [party.read_tag_into, er, bind_tc_ok, uncurry'_pair] at h ⊢
      split at h
      · rename_i σ hσ
        obtain ⟨t, rfl, ht, ep'⟩ := h
        split_ifs at hσ with d
        simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
        step as ⟨v', ev⟩
        refine ⟨_, rfl, by simp [ev, l], fun _ => ⟨by simp [ev, l], τ ++ [σ], ev ▸ List.rel_append f (by simpa using ht), ?_,
          fun _ => by dsimp only; omega, by simp; omega⟩⟩
        have lσ : ((rest x p).take 27).length = 27 := by simp [rest]; omega
        rw [List.flatMap_append, e, List.flatMap_singleton, tag_back lσ hσ, List.length_append, List.length_singleton,
          Nat.mul_succ, List.take_add, rest, List.drop_drop, ep]
      · subst h
        simp only [Std.uncurry_apply_pair, branch_err, try_err, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by simp; omega, by simp⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp; omega, by simp⟩
  · rintro it it' ⟨p, v, b, w⟩ en ⟨h1, h2⟩
    simp only [party.read_tags_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h2⟩
  rintro ⟨p, v, b, w⟩ h
  simp only [Std.uncurry_apply_pair]
  refine Part.ite (fun c => Part.ret ?_) fun _ => Part.bind fun _ _ => Part.ret ?_
  · rintro _ ⟨⟩; exact h c
  · rintro _ ⟨⟩

variable [nunatak_stateless.Ext] {k : keys.Keys}
omit [nunatak_stateless.Ext] in
theorem extend_part (v : Buf) (s : Slice U8) :
    Part (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s) fun r => r.val = v.val ++ s.val := by
  by_cases h : v.val.length + s.val.length ≤ Usize.max
  · exact Part.of_spec (extend_spec v s h)
  · intro a e
    unfold alloc.vec.Vec.extend_from_slice at e
    rw [dif_neg h] at e
    have := congrArg Result.match e
    simp at this
theorem dealer_proof_tags {r : party.Run} {t₁ t₂ : Buf} (ha : r.session.kind = .Attempts)
    (h₁ : party.Run.dealer_tags_for r k r.parties.val[1]! r.parties.val[2]! = ok t₁)
    (h₂ : party.Run.dealer_tags_for r k r.parties.val[2]! r.parties.val[1]! = ok t₂) :
    Part (party.Run.dealer_proof r k) fun y => ∀ o, y.1 = .Ok o → t₁.val <:+ o.1.val ∧ t₂.val <:+ o.2.val := by
  have same (a : adder.Adder) (i j : Usize) :
    party.Run.dealer_tags_for { r with adder := a, top_view := r.view } k i j = party.Run.dealer_tags_for r k i j := rfl
  unfold party.Run.dealer_proof
  simp only [at_eq r.parties 1#usize (by simp), at_eq r.parties 2#usize (by simp), bind_tc_ok, kind_eq, ha, decide_true, if_true, same, wipe_vec]
  erw [h₁, h₂]
  simp only [bind_tc_ok]
  repeat' first
    | with_reducible refine Part.use (extend_part _ _) fun _ _ => ?_
    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.passed ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
  · rintro o ⟨⟩
    rename_i _ e₁ _ e₂
    exact ⟨by rw [show _ = _ from e₁, deref_val]; exact List.suffix_append _ _,
      by rw [show _ = _ from e₂, deref_val]; exact List.suffix_append _ _⟩
  · rintro o ⟨⟩
theorem deals (r : party.Run) (p o r' t₁ t₂) (hn : r.round = r.exchanges) (ha : (listing r.session).attempts = true)
    (h : party.Run.dealer_round r k p = ok (.Ok o, r'))
    (h₁ : party.Run.dealer_tags_for r k r.parties.val[1]! r.parties.val[2]! = ok t₁)
    (h₂ : party.Run.dealer_tags_for r k r.parties.val[2]! r.parties.val[1]! = ok t₂) :
    t₁.val <:+ (o.1.val[1]!).val ∧ t₂.val <:+ (o.1.val[2]!).val := by
  rw [attempts_eq, decide_eq_true_eq] at ha
  suffices Part (party.Run.dealer_round r k p) fun y => ∀ o, y.1 = .Ok o →
    t₁.val <:+ (o.1.val[1]!).val ∧ t₂.val <:+ (o.1.val[2]!).val from this _ h o rfl
  unfold party.Run.dealer_round
  refine Part.bind fun a _ => ?_
  rw [if_neg (by rw [hn]; exact lt_irrefl _), if_pos hn]
  refine Part.use (dealer_proof_tags (r := { r with adder := a }) ha h₁ h₂) fun ⟨y, r₁⟩ hy => Part.pair ?_
  refine Part.tried (fun ⟨m₁, m₂⟩ e => ?_) fun _ _ => Part.passed (Part.ret (by rintro o ⟨⟩))
  simp only [Std.uncurry_apply_pair, bind_tc_ok, asserted 2#usize (by simp), asserted 1#usize (by simp), mut_eq _ 2#usize (by simp),
    mut_eq _ 1#usize (by simp), update_eq _ 2#usize _ (by simp), update_eq _ 1#usize _ (by simp)]
  refine Part.ret ?_
  rintro o ⟨⟩
  have := hy _ e
  simpa [Std.Array.make] using this

omit [nunatak_stateless.Ext] in
theorem mul_part (x y : Usize) : Part (x * y) fun z => z.val = x.val * y.val := fun z e => by
  have := UScalar.mul_equiv x y
  rw [show UScalar.mul x y = ok z from e] at this
  simpa using this.2.1
/-- The tags that a run holds are those at the end of x. -/
def Heard (r r' : party.Run) (x : Bytes) : Prop := ∃ τ : List Tag, List.Forall₂ IsTag r'.dealer_tags.val τ ∧
  τ.length = 6 * r.session.items.val.length + 5 * r.nonces.val.length ∧ τ.flatMap tagBytes <:+ x
theorem hear_proofs_tags {r : party.Run} {p : Std.Array Buf 3#usize} (ha : r.session.kind = .Attempts) :
    Part (party.Run.hear_proofs r k p) fun y => ∀ o, y.1 = .Ok o → Heard r y.2 (bytes (p.val[0]!).val) := by
  unfold party.Run.hear_proofs
  simp only [at_eq p 0#usize (by simp), bind_tc_ok, kind_eq]
  refine Part.bind fun _ _ => Part.pair (Part.bind fun _ _ => Part.use (hear_other_kept rfl) fun ⟨_, r₁⟩ h₁ => Part.pair ?_)
  refine Part.tried (fun _ _ => ?_) fun _ _ => Part.passed (Part.ret (by rintro o ⟨⟩))
  refine Part.use (hear_dealer_kept h₁) fun ⟨_, r₂, a⟩ h₂ => Part.pair (Part.pair ?_)
  refine Part.tried (fun _ _ => ?_) fun _ _ => Part.passed (Part.ret (by rintro o ⟨⟩))
  refine Part.bind fun ⟨_, a₁⟩ _ => Part.pair ?_
  refine Part.tried (fun _ _ => ?_) fun _ _ => Part.passed (Part.ret (by rintro o ⟨⟩))
  have es : r₂.session = r.session := congrArg (·.1.1) h₂
  have en : r₂.nonces = r.nonces := congrArg (·.1.2.2.2.2.2.2.2.2.2.2.1) h₂
  dsimp only
  rw [if_pos (by simp [es, ha])]
  refine Part.use (mul_part _ _) fun _ e₁ => Part.use (mul_part _ _) fun _ e₂ => Part.use (add_part _ _) fun n e₃ => ?_
  refine Part.use (read_tags_part _ _ _) fun ⟨y, a₂⟩ h => Part.pair ?_
  refine Part.tried (fun v ev => ?_) fun _ _ => Part.passed (Part.ret (by rintro o ⟨⟩))
  refine Part.ite (fun _ => Part.ret (by rintro o ⟨⟩)) fun c => ?_
  obtain ⟨l, τ, f, e, -, ep⟩ := h v ev
  have done : Heard r { r₂ with eta_mac := ‹_›, dealer_tags := v } (bytes (p.val[0]!).val) := by
    refine ⟨τ, f, by rw [← f.length_eq, l, e₃, e₁, e₂, es, en]; simp, ?_⟩
    have ea : a₂.val = (p.val[0]!).val.length := by simpa using c
    have ep : a₂.val = a₁.val + 27 * τ.length := ep
    rw [e, deref_val, show p.val[(0#usize).val]! = p.val[0]! from rfl,
      List.take_of_length_le (by rw [List.length_drop, bytes_length]; omega)]
    exact List.drop_suffix _ _
  repeat' first
    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.passed ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
  exact fun _ _ => done
theorem hears (r : party.Run) (p : Std.Array Buf 3#usize) (v o r') (hn : r.round.val = r.exchanges.val + 1)
    (ha : (listing r.session).attempts = true) (h : party.Run.evaluator_round r k p v = ok (.Ok o, r')) :
    Heard r r' (bytes (p.val[0]!).val) := by
  rw [attempts_eq, decide_eq_true_eq] at ha
  suffices Part (party.Run.evaluator_round r k p v) fun y => ∀ o, y.1 = .Ok o → Heard r y.2 (bytes (p.val[0]!).val) from
    this _ h o rfl
  unfold party.Run.evaluator_round
  refine Part.bind fun _ _ => Part.pair (Part.bind fun _ _ => Part.bind fun _ _ => ?_)
  refine Part.ite (fun c => by exfalso; scalar_tac) fun _ => Part.ite (fun c => by exfalso; scalar_tac) fun _ => ?_
  refine Part.use (add_part _ _) fun _ _ => Part.ite (fun _ => ?_) fun c => by exfalso; scalar_tac
  refine Part.use (hear_proofs_tags ha) fun ⟨y, r₁⟩ hy => Part.pair ?_
  refine Part.tried (fun m e => ?_) fun _ _ => Part.passed (Part.ret (by rintro o ⟨⟩))
  repeat' first
    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.passed ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
  exact fun _ _ => hy m e

end Refine.Stateless.Round
