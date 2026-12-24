import Refine.Pingo.Proof.Engine.Model
import Refine.GlazeProof.Proof.Runs
/-! # The code's engine meets the premises of the steps -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
open Engine.Setting (last shownCoins)
variable {Γ : Family}

/-- What the code gives, as values. -/
def startOf (key : key.Key) (pid : Bytes) (b s : ℕ) : Option (Engine × Bytes) :=
  if h : ∃ y : Engine × alloc.vec.Vec U8, ∃ (d : Digest) (ℓ : Layout), bytes d.val = pid ∧ ℓ.blocks.val = b ∧ ℓ.attempts.val = s ∧
    0 < b * s ∧ b * s ≤ 2 ^ 16 ∧ Engine.start key d ℓ = ok y then some (h.choose.1, bytes h.choose.2.val) else none
def outcome : core.result.Result Next Abort → Except Abort (Engine × Bytes ⊕ List ℕ × Bytes)
  | .Ok (.Send e out) => .ok (.inl (e, bytes out.val))
  | .Ok (.Pass c) => .ok (.inr (nats c.masked.val, bytes c.digest.val))
  | .Err a => .error a
def stepOf (key : key.Key) (e : Engine) (x : Bytes) : Option (Except Abort (Engine × Bytes ⊕ List ℕ × Bytes)) :=
  some (if h : ∃ r, ∃ s : Slice U8, bytes s.val = x ∧ Engine.step e key s = ok r then outcome h.choose else .error .Malformed)
def verdictOf (e : Engine) : Bool := match e.stage with | .Verdict _ => true | _ => false

theorem own_of (h : Engines) : OwnEngine := by
  intro hw Γ key K hk
  obtain ⟨τ⟩ := tower
  have on (b s : ℕ) : IsKey key { K with blocks := b, size := s } := ⟨hk.row, hk.names, hk.set, hk.seeds, hk.pairs, hk.turns⟩
  /- An engine is live if it holds a view under some rig. -/
  let good (R : Rig Γ) (L : R.G.Lay) (H : Engine → R.G.View → Prop) : Prop := ∀ e v, H e v → ∀ x : Slice U8,
    Engine.step e key x ⦃ r => Res (fun
      | .Send e' out, .inl y => H e' y.1 ∧ bytes out.val = y.2
      | .Pass c, .inr y => nats c.masked.val = y.1 ∧ bytes c.digest.val = y.2
      | _, _ => False) r (R.stepOn L v (bytes x.val)) ⦄
  let live (e : Engine) (n : ℕ) : Prop := ∃ (R : Rig Γ) (L : R.G.Lay) (H : _) (v : _), L.atts.length = n ∧ good R L H ∧ H e v
  have starts (d : Digest) (ℓ : Layout) (h0 : 0 < ℓ.blocks.val * ℓ.attempts.val) (h1 : ℓ.blocks.val * ℓ.attempts.val ≤ 2 ^ 16) :
      ∃ y, Engine.start key d ℓ = ok y ∧ live y.1 (ℓ.blocks.val * ℓ.attempts.val) := by
    obtain ⟨R, L, e1, -, e3, -⟩ := towers.2 Γ key _ τ (on ℓ.blocks.val ℓ.attempts.val) h1
    obtain ⟨H, a, b⟩ := h hw Γ R key L (e1 ▸ on _ _) e3 (by rw [e1]; exact h0)
    obtain ⟨y, e, hy⟩ := spec_imp_exists (a d ℓ (by rw [e1]) (by rw [e1]))
    exact ⟨y, e, R, L, H, _, by have := congrArg List.length e3.2.1; simpa [e1] using this, fun e v q => (b e v q).2, hy.1⟩
  have start_eq (d : Digest) (ℓ : Layout) (h0 : 0 < ℓ.blocks.val * ℓ.attempts.val) (h1 : ℓ.blocks.val * ℓ.attempts.val ≤ 2 ^ 16) y
      (e : Engine.start key d ℓ = ok y) : startOf key (bytes d.val) ℓ.blocks.val ℓ.attempts.val = some (y.1, bytes y.2.val) := by
    have q : ∃ y : Engine × alloc.vec.Vec U8, ∃ (d' : Digest) (ℓ' : Layout), bytes d'.val = bytes d.val ∧ ℓ'.blocks.val = ℓ.blocks.val ∧
      ℓ'.attempts.val = ℓ.attempts.val ∧ _ ∧ _ ∧ Engine.start key d' ℓ' = ok y := ⟨y, d, ℓ, rfl, rfl, rfl, h0, h1, e⟩
    rw [startOf, dif_pos q]
    obtain ⟨d', ℓ', a, b, c, -, -, f⟩ := q.choose_spec
    obtain rfl : d' = d := (Std.Array.eq_iff _ _).2 (bytes_injective a)
    obtain rfl : ℓ' = ℓ := by cases ℓ; cases ℓ'; congr <;> exact UScalar.eq_of_val_eq ‹_›
    rw [Result.ok_injective (f.symm.trans e)]
  have steps (e n) (x : Slice U8) (hl : live e n) : ∃ r, Engine.step e key x = ok r ∧ stepOf key e (bytes x.val) = some (outcome r) ∧
      match r with
      | .Ok (.Send e' _) => live e' n
      | .Ok (.Pass c) => c.masked.length = n ∧ ∀ d ∈ nats c.masked.val, d < 2 ^ 13
      | .Err _ => True := by
    obtain ⟨R, L, H, v, h1, h2, h3⟩ := hl
    obtain ⟨r, e1, hr⟩ := spec_imp_exists (h2 e v h3 x)
    refine ⟨r, e1, ?_, ?_⟩
    · have q : ∃ r, ∃ s : Slice U8, bytes s.val = bytes x.val ∧ Engine.step e key s = ok r := ⟨r, x, rfl, e1⟩
      rw [stepOf, dif_pos q]
      obtain ⟨s, a, b⟩ := q.choose_spec
      obtain rfl : s = x := Slice.ext _ _ (bytes_injective a)
      rw [Result.ok_injective (b.symm.trans e1)]
    · generalize hs : R.stepOn L v (bytes x.val) = o at hr
      rcases r with (⟨e', out⟩ | c) | a <;> rcases o with a' | (y | y) <;> try first | exact hr.elim | trivial
      · exact ⟨R, L, H, y.1, h1, h2, hr.1⟩
      · have : y.1 = L.atts.map (shownCoins v.seen · |>.val) := by
          unfold Rig.stepOn at hs
          split at hs
          · split at hs <;> cases hs
          · split_ifs at hs; cases hs; rfl
        replace hr : nats c.masked.val = y.1 ∧ _ := hr
        rw [this] at hr
        refine ⟨by have := congrArg List.length hr.1; simpa [nats, h1] using this, fun d hd => ?_⟩
        rw [hr.1, List.mem_map] at hd
        obtain ⟨a, -, rfl⟩ := hd
        exact ZMod.val_lt _
  refine ⟨startOf key, stepOf key, verdictOf, live, fun O => ⟨fun d ℓ h0 h1 => ?_, fun e => ?_, fun e n x hl => ?_⟩, fun pid b s => ⟨fun a h0 h1 => ?_, fun y hy => ?_⟩,
    fun e n x hl => ?_⟩
  · obtain ⟨y, e, hy⟩ := starts d ℓ h0 h1
    show Glaze.Runs _ (startOf ..) _
    rw [start_eq d ℓ h0 h1 y e, e]; exact Glaze.Runs.ok ⟨rfl, rfl, hy⟩
  · unfold Engine.at_verdict; show _ = ok (verdictOf e); unfold verdictOf; split <;> simp [*]
  · obtain ⟨r, e1, e2, hr⟩ := steps e n x hl
    show Glaze.Runs _ (stepOf ..) _
    rw [e2, e1]
    refine Glaze.Runs.ok ?_
    rcases r with (⟨e', out⟩ | c) | a
    exacts [⟨rfl, rfl, hr⟩, ⟨rfl, rfl, hr.1⟩, rfl]
  · have big := @usize_big
    have hb : b ≤ 2 ^ 16 := (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left h0)).trans h1
    have hs : s ≤ 2 ^ 16 := (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right h0)).trans h1
    let ℓ : Layout := ⟨Usize.ofNatCore b (by scalar_tac), Usize.ofNatCore s (by scalar_tac)⟩
    let d : Digest := .from (unbytes pid) (by simp [a])
    obtain ⟨y, e, -⟩ := starts d ℓ h0 h1
    have := start_eq d ℓ h0 h1 y e
    rw [show bytes d.val = pid by simp [d]] at this
    exact Option.isSome_iff_exists.2 ⟨_, this⟩
  · unfold startOf at hy
    split at hy
    · rename_i q
      obtain ⟨d, ℓ, -, rfl, rfl, h0, h1, f⟩ := q.choose_spec
      obtain ⟨y', e, hl⟩ := starts d ℓ h0 h1
      cases hy
      rwa [Result.ok_injective (f.symm.trans e)]
    · cases hy
  · by_cases q : ∃ s : Slice U8, bytes s.val = x
    · obtain ⟨s, rfl⟩ := q
      obtain ⟨r, -, e2, hr⟩ := steps e n s hl
      refine ⟨_, e2, ?_⟩
      rcases r with (⟨e', out⟩ | c) | a
      exacts [hr, ⟨by simpa [nats] using hr.1, hr.2, by simp⟩, trivial]
    · exact ⟨.error .Malformed, by rw [stepOf, dif_neg fun ⟨_, s, a, _⟩ => q ⟨s, a⟩]; rfl, trivial⟩

end Refine.Pingo.Eng
