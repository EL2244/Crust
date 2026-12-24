import Refine.MoulinHelped.Proof.Short.Base
import Refine.MoulinHelped.Proof.Tags.Calc
import MoulinHelped.Proof.Fast.AlgShort
open Common MoulinMajority MoulinHelped MoulinHelped.MacField
/-! # How a batch after its deposit and a short phase are read -/
noncomputable section
namespace Refine.Helped.Short
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority moulin_helped
open Moulin.Engine (nth)
open Refine.Helped.Tags (holds_nil)
open Refine.Helped.Sign (AttemptIs Loaded)
variable {G : Setup}

/-- Values of both fields. -/
def Both (b : alloc.vec.Vec U64 × alloc.vec.Vec U32) (n : ℕ × ℕ) (x : Vals) : Prop :=
  Tags.Holds fpLaws b.1.val n.1 (fun i => (x i).1) ∧ Tags.Holds fqLaws b.2.val n.2 fun i => (x i).2
/-- The guards and the term of attempt τ in the shares o. -/
structure GuardIs (t : MoulinHelped.Task G) (o : OutputShares) (τ : ℕ) (g : deposit.Guard) : Prop where
  random : Both g.random (1284, 8 + 8 * #t.signers) (macOf t τ o)
  term : Both g.term (2788, 8 + 8 * #t.signers) (depositOf t τ o)
/-- What a short phase reads of a batch. o holds the additive shares of a signer, or those of the coordinator, which has a
term alone. -/
structure Signer (role : Role) (b : deposit.Ready) (H : Here G) (keep o : OutputShares) (p : ReadyBatch) : Prop extends Loaded role b.batch H keep p where
  signers : nats b.signers.val = placesOf H.l.task (H.l.task.signers.sort (· ≤ ·))
  some : H.l.task.signers.Nonempty
  kind : role = .follower ∨ role = .live ∧ H.l.party ∈ H.l.task.signers
  shares : ∀ x ≠ .part, o x = weightAs role H.l.task.signers H.l.party • keep x
  keys : Both b.keys (4, 1536) (o .macKeys)
  products : Tags.Holds fpLaws b.gram.val 512 fun k => (o .part k).1
  lives : b.dropped = false
/-- The attempts ts wait for their challenges. -/
def WaitingIs (role : Role) (t : MoulinHelped.Task G) (keep o : OutputShares) (pub : ℕ → ℕ → Fq) (img : ℕ → Vec 6 Fq)
    (l : List (Option (sign.Attempt × deposit.Guard))) (ts : List ℕ) : Prop :=
  List.Forall₂ (fun x τ => ∃ a g, x = some (a, g) ∧ AttemptIs role keep (pub τ) τ (img τ) a ∧ GuardIs t o τ g) l ts
/-- The attempt τ has a challenge, which was chosen on the opened w. -/
structure LiveOne (role : Role) (t : MoulinHelped.Task G) (keep o : OutputShares) (pub : ℕ → ℕ → Fq) (p : ReadyBatch) (ts : List ℕ) (w : Vals) (pick : ℕ → Option Pick)
    (x : short.Live) (τ : ℕ) : Prop where
  attempt : AttemptIs role keep (pub τ) τ (Sign.imageIn p ts τ) x.attempt
  guard : GuardIs t o τ x.guard
  pick : ∃ y P, digits p ts w τ = some P ∧ pick τ = some y ∧ Steer.PickIs p.A P x.pick y ∧ ∀ k, |y.c k| ≤ 1
  w : Tags.Holds fqLaws x.w.val 1536 fun k => (skip (0, 1536 * ts.idxOf τ) w k).2
  number : x.number.val = τ

variable {role : Role} {b : deposit.Ready} {H : Here G} {keep o : OutputShares} {p : ReadyBatch}
theorem Signer.sorted (h : Signer role b H keep o p) : (H.l.task.signers.sort (· ≤ ·)).Nodup ∧ H.l.task.signers.sort (· ≤ ·) ⊆ H.l.task.partyList ∧
    nats b.signers.deref.val = placesOf H.l.task (H.l.task.signers.sort (· ≤ ·)) :=
  ⟨sort_nodup _ _, fun _ a => mem_olds.2 (H.l.task.keepers_old ((mem_sort _).1 a)), by rw [deref_val]; exact h.signers⟩
theorem Signer.count (h : Signer role b H keep o p) : b.signers.val.length = #H.l.task.signers ∧ 0 < #H.l.task.signers ∧ #H.l.task.signers ≤ 128 :=
  ⟨by simpa [placesOf] using congrArg List.length h.signers, h.some.card_pos,
    Task.keepers_le h.ch.group.sound.setup h.ch.group.sound.task⟩
theorem Signer.wide (h : Signer role b H keep o p) : Usize.max = 2 ^ 64 - 1 := h.ch.group.sound.max
/-- A value that is linear in the points, and reads no term, is its weight times its value on the points. -/
theorem Signer.linear {S : Type} [CommRing S] {π : Twin → S} {φ : OutputShares → S} (h : Signer role b H keep o p) (hφ : Half π φ)
    (e : ∀ o o' : OutputShares, (∀ x ≠ .part, o x = o' x) → φ o = φ o') : φ o = π (weightAs role H.l.task.signers H.l.party) * φ keep :=
  (e _ _ h.shares).trans (hφ.2 _ keep)
theorem Signer.imaged (h : Signer role b H keep o p) (τ k : ℕ) :
    MoulinHelped.imaged p.A τ o k = (weightAs role H.l.task.signers H.l.party).2 * MoulinHelped.imaged p.A τ keep k :=
  h.linear (half_imaged p.A τ k) fun _ _ e => by unfold MoulinHelped.imaged; rw [e (.nonce τ) nofun]
theorem Signer.gvPoint (h : Signer role b H keep o p) (c τ) :
    testShare H.l.task p.maskedKey c τ o = (weightAs role H.l.task.signers H.l.party).1 * testShare H.l.task p.maskedKey c τ keep :=
  h.linear (half_gvPoint ..) fun _ _ e => gvPoint_congr _ _ _ _ ⟨e _ nofun, e _ nofun, e _ nofun, e _ nofun⟩
theorem Signer.zPoint (h : Signer role b H keep o p) (c τ k) :
    Sign.zPoint c τ o k = (weightAs role H.l.task.signers H.l.party).2 * Sign.zPoint c τ keep k :=
  h.linear (φ := fun o => Sign.zPoint c τ o k) ((Half.snd _ _).add (.ringMul _ (fun _ => .snd _ _) _ _)) fun _ _ e => by
    unfold Sign.zPoint; rw [e (.nonce τ) nofun, e .key nofun]
theorem guarded_p (t : MoulinHelped.Task G) (τ : ℕ) (o : OutputShares) (x) {k : ℕ} (hk : k < 1280) : (macTimes t τ o x k).1 = if h : k / 320 < 4 then
    Small.vals4 (Small.vals4.symm (fun c => (macOf t τ o (4 + (4 * (k % 320) + c.val))).1) * x.1) ⟨k / 320, h⟩ else 0 := by
  have (c : ℕ) : 4 + (4 * (k % 320) + c) = 4 * (k % 320 + 1) + c := by omega
  simp only [this]
  exact (if_pos hk).trans rfl
theorem guarded_q (t : MoulinHelped.Task G) (τ : ℕ) (o : OutputShares) (x) {k : ℕ} (hk : k < 8 * #t.signers) : (macTimes t τ o x k).2 = if h : k / #t.signers < 8 then
    Small.vals8 (Small.vals8.symm (fun c => (macOf t τ o (8 + (8 * (k % #t.signers) + c.val))).2) * x.2) ⟨k / #t.signers, h⟩ else 0 := by
  have (c : ℕ) : 8 + (8 * (k % #t.signers) + c) = 8 * (k % #t.signers + 1) + c := by omega
  simp only [this]
  exact (if_pos hk).trans rfl
/-- The products of an attempt's guards with x, by coefficient. -/
theorem times_p (hw : Usize.max = 2 ^ 64 - 1) {t : MoulinHelped.Task G} {τ} {s : Slice U64} (h : Tags.Holds fpLaws s.val 1280 fun k => (macOf t τ o (4 + k)).1)
    {f : field.F4} {x : K × MacField.Kq} (hf : F4Ok f ∧ f4Of f = x.1) :
    tags.times_each field.Fp.Insts.Moulin_coreFieldScalar field.F4.Insts.Moulin_coreFieldElementFp s f ⦃ r =>
      Tags.Holds fpLaws (show alloc.vec.Vec U64 from r).val 1280 fun k => (macTimes t τ o x k).1 ⦄ :=
  spec_mono (Tags.times_each_spec f4ElemLaws (by decide) hw (k := 320) h (by norm_num) f hf.1) fun _ e =>
    e.congr fun k hk => by rw [guarded_p t τ o x hk, ← hf.2]; rfl
theorem times_q (hw : Usize.max = 2 ^ 64 - 1) {t : MoulinHelped.Task G} {τ} (hn : #t.signers ≤ 128) {s : Slice U32}
    (h : Tags.Holds fqLaws s.val (8 * #t.signers) fun k => (macOf t τ o (8 + k)).2) {f : field.F8} {x : K × MacField.Kq} (hf : F8Ok f ∧ f8Of f = x.2) :
    tags.times_each field.Fq.Insts.Moulin_coreFieldScalar field.F8.Insts.Moulin_coreFieldElementFq s f ⦃ r =>
      Tags.Holds fqLaws (show alloc.vec.Vec U32 from r).val (8 * #t.signers) fun k => (macTimes t τ o x k).2 ⦄ :=
  spec_mono (Tags.times_each_spec f8ElemLaws (by decide) hw h (by omega) f hf.1) fun _ e =>
    e.congr fun k hk => by rw [guarded_q t τ o x hk, ← hf.2]; rfl
end Refine.Helped.Short
