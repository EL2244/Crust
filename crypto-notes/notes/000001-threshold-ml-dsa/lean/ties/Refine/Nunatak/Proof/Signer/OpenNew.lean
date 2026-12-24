import Refine.Nunatak.Proof.Signer.OpenSides
import Refine.Mldsa.Proof.Verify
/-! # Signer::new -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}
open _root_.Nunatak.Adder (Bit bit Slot carryAt)
open nunatak.adder (Shares)

/-- The state of a run that has taken its part. -/
abbrev blank (P : Got) : St := ⟨some P, [], [], false⟩
variable (S I P) in
/-- A new signer: nothing sent or taken, and the relation holds once the values of the dealer's part are set. -/
structure Fresh (x : nunatak.engine.Signer) : Prop where
  link : x.count_sent.val = 0 ∧ x.count_got.val = 0 ∧ x.swapped = false ∧ x.ended = false ∧ x.peer_ended = false ∧
    x.failed = false
  core : ∀ (swap final : nunatak.field.Gf256 × nunatak.field.Gf256) (last : Arr 32#usize) (shown : alloc.vec.Vec _),
    bytes last.val = fieldBytes (val S.ans (I.firstPart P ⟨none, [], [], false⟩)).1 →
    (gf swap.1, gf swap.2) = (val S.ans (I.firstPart P ⟨none, [], [], false⟩)).2 →
    (gf final.1, gf final.2) = (otherFromPart P).1 → shown.val.map gf = .ofFn (otherFromPart P).2 →
    Core S I P (blank P) { x with swap := swap, last := last, peer_final := final, shown_tags := shown }
theorem pair_at (keys : nunatak.engine.Keys) (i : Usize) (p : Party) (e : i.val = p.val) :
    Array.index_usize keys.pair i ⦃ k => k = keys.pair.val[p.val]! ⦄ := by
  have lt : i.val < keys.pair.val.length := by have := p.2; simp; omega
  step as ⟨k, hk⟩
  rw [hk, ← e, getElem!_pos keys.pair.val i.val lt]
theorem other_flag {first : Bool} (e : first = decide (I.me = 0)) : decide (¬ first = true) = decide (I.other = 0) := by
  subst e; unfold Nunatak.Engine.Inputs.other; generalize I.me = i; fin_cases i <;> decide

theorem new_spec [nunatak.Ext] (H : Check.Proves Check.gfReading gfInst) (R : Serves S I) {keys} {old : alloc.vec.Vec _}
    (B : Starts S I keys old.val) {r} (h : IsPlan r I.rq.plan) {sid : Arr 64#usize} (hs : bytes sid.val = b64Bytes I.sid)
    {first : Bool} (e : first = decide (I.me = 0)) {n c} (both : HoldsBoth I.rq (I.loc P (blank P)) n c) :
    nunatak.engine.Signer.new first keys r sid old n c ⦃ x => Fresh S I P x ⦄ := by
  have ok := B.tr.2.2
  obtain ⟨f₁, -, f₂, -⟩ := id ok
  simp only [Engine.cap] at f₁ f₂
  have al := h.lengths.2
  have fr := h.fresh
  have room : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have wn : sideWords I .nonce = 20 * I.rq.plan.fresh := Nat.mul_comm _ _
  have wc : sideWords I .commit = 24 * I.rq.plan.attempts.length := Nat.mul_comm _ _
  unfold nunatak.engine.Signer.new
  step with own_piece_spec h I.me first e as ⟨i, hi⟩
  step with pair_at keys i _ hi as ⟨own, ho⟩
  have KD : Keyed own sid I.sid I.seedD := ⟨hs, by rw [ho, B.keys.2.2.1]; exact R.seeds.1⟩
  simp only [nunatak.Roles.c, bind_tc_ok]
  step with pair_at keys r.roles.dealer _ h.roles.1 as ⟨common, hc⟩
  have hc' : bytes common.val = S.common := by rw [hc, B.keys.2.2.2]
  have KC : Keyed common sid I.sid I.seedC := ⟨hs, hc' ▸ R.seeds.2.1⟩
  have ev : nunatak.engine.nonce_evaluator n first common sid r ⦃ o => match o with
      | none => I.rq.plan.fresh = 0
      | some z => 0 < I.rq.plan.fresh ∧ EvalAt I P (blank P) .Nonce z 0 ⦄ := by
    unfold nunatak.engine.nonce_evaluator
    cases n with
    | none => exact (WP.spec_ok _).2 (by simpa using both.1)
    | some sh =>
      step with nonce_indices_spec KC h ok true as ⟨pl, hpl⟩
      step with evaluator_new_spec .Nonce (20 * I.rq.plan.fresh) (ownLocals I P (blank P) .Nonce) _ first sh pl (by omega)
        (fun c => by subst e; simp only [ownLocals, Nunatak.Engine.Inputs.loc, localOf]; split <;> simp [*] <;> rfl)
        (both.2.1 sh rfl) hpl as ⟨z, a, b, _, _, d, _, f⟩
      refine ⟨both.1.1 rfl, ⟨_, fun _ => rfl, wn ▸ a⟩, b.trans e, d, fun c hc => ⟨f c (wn ▸ hc), fun j hj => absurd hj (by omega)⟩⟩
  step with ev as ⟨nonce, hn⟩
  step with lane_shape_plan h ok .First as ⟨sh, hsh⟩
  have w₁ := words_spec .nonce; have w₂ := words_spec .commit
  simp only [decide_true, if_true, reduceCtorEq, decide_false, Bool.false_eq_true, if_false] at w₁ w₂
  step with openings_shape .Nonce as ⟨o₁, ho₁⟩
  step with w₁ as ⟨a₁, h₁⟩
  replace h₁ : a₁.val = 20 := h₁
  step as ⟨a₂, h₂⟩
  replace h₂ : a₂.val = 20 * I.rq.plan.fresh := by rw [h₂, h₁, fr, Nat.mul_comm]
  replace ho₁ : o₁.val = 16 := ho₁
  step with planes_zero_spec o₁ a₂ (by rw [ho₁]; omega) as ⟨p₁, hp₁, _⟩
  step with openings_shape .Commit as ⟨o₂, ho₂⟩
  step with w₂ as ⟨a₃, h₃⟩
  replace h₃ : a₃.val = 24 := h₃
  step as ⟨a₄, h₄⟩
  replace h₄ : a₄.val = 24 * I.rq.plan.attempts.length := by rw [h₄, h₃, ← al, Nat.mul_comm]; rfl
  replace ho₂ : o₂.val = 15 := ho₂
  step with planes_zero_spec o₂ a₄ (by rw [ho₂]; omega) as ⟨p₂, hp₂, _⟩
  step with label_of "coin-keys" first I.me e (by decide) (by decide) as ⟨y₁, l₁⟩
  step with coin_keys_spec KD I.me y₁.deref (vec_deref y₁ ▸ l₁) as ⟨κ, hk⟩
  step with label_of "coins" _ I.other (other_flag e) (by decide) (by decide) as ⟨y₂, l₂⟩
  step with hidden_spec R.seeds.2.2 KD I.other y₂.deref (vec_deref y₂ ▸ l₂) as ⟨co, hco⟩
  have sum : (nats sh.products.val).sum = signerSlots I.rq.plan := by rw [← signer_slots, ← hsh]; rfl
  have cap := signerSlots_le ok
  step with level_bytes_spec sh ((List.range 5).map (Check.count (signerSlots I.rq.plan))) (by omega)
    (fun m hm => by have := H.sent m (by omega); rwa [hm, sum] at this)
    ⟨by simp, fun c hc => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
      have := count_le cap (List.mem_range.1 hk); omega⟩ as ⟨sizes, hz⟩
  step with label_of "proof" first I.me e (by decide) (by decide) as ⟨y₃, l₃⟩
  step with KD.seed.proof I.sid I.me own sid y₃.deref 0#u32 rfl hs (vec_deref y₃ ▸ l₃) rfl as ⟨g₁, s₁, u₁, v₁⟩
  step with label_of "proof" first I.me e (by decide) (by decide) as ⟨y₄, l₄⟩
  step with KC.seed.proof I.sid I.me common sid y₄.deref 0#u32 rfl hs (vec_deref y₄ ▸ l₄) rfl as ⟨g₂, s₂, u₂, v₂⟩
  step with label_of "proof" _ I.other (other_flag e) (by decide) (by decide) as ⟨y₅, l₅⟩
  step with KC.seed.proof I.sid I.other common sid y₅.deref 0#u32 rfl hs (vec_deref y₅ ▸ l₅) rfl as ⟨g₃, s₃, u₃, v₃⟩
  step with Mldsa.matrix_clone_spec keys.a as ⟨m, hm⟩
  simp only [nunatak.field.Gf256.Insts.NunatakFieldFieldU8.zero, bind_tc_ok]
  refine (WP.spec_ok _).2 ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun swap final last shown t₁ t₂ t₃ t₄ => ⟨⟨e, hs, ⟨h, ok⟩, hc',
    hm ▸ B.keys.2.1, B.old, ⟨t₁, t₂⟩, ⟨t₃, t₄⟩, hk, ⟨?_, hco.2⟩, ?_⟩, ⟨⟨rfl, rfl, le_rfl, Nat.zero_le _, Nat.zero_le _⟩,
      fun o g z => (by cases z), ?_, ⟨Nat.zero_le _, Nat.zero_le _, _, rfl, wc ▸ both.2.2⟩,
      ⟨(by rw [wn, ← h₂]; rw [ho₁] at hp₁; exact hp₁), fun c _ j z => absurd z (by simp [theirsN, halvesOf])⟩,
      (by rw [wc, ← h₄]; rw [ho₂] at hp₂; exact hp₂), fun c _ j z => absurd z (by simp [theirsN, halvesOf])⟩,
    ⟨rfl, rfl, rfl, le_rfl, Nat.zero_le _, le_rfl, Nat.zero_le _, fun z => absurd z (lt_irrefl _), fun z => absurd rfl z, rfl⟩,
    .nil, ⟨rfl, rfl, rfl⟩, fun z => (by cases z), ⟨g₁, v₁, u₁⟩, ⟨g₂, v₂, u₂⟩, g₃, v₃, u₃⟩⟩
  · rw [← hco.1, fieldBytes_fieldAt (by simp)]
  · rw [hz, List.map_map]; rfl
  · cases nonce <;> exact hn

end Refine.Nunatak.Engine.Exchange
