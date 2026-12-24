import Refine.RimeWider.Proof.Keygen.Tools
import Refine.RimeWider.Proof.Keygen.Second
import Refine.RimeWider.Proof.Keygen.Third
import Refine.RimeWider.Proof.Keygen.Fifth
import Refine.RimeWider.Proof.Keygen.Eighth
/-! # A reply -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Trying

/-- The body of round r + 1, for the run w that has taken the reply of round r. -/
def Run.step (φ : Fns) (w : Run) (r : ℕ) : Except Why (Run × Bytes) :=
  match r with
  | 1 => pure (w.second φ)
  | 2 => pure (w.third φ)
  | 3 => do need (w.Agrees φ) .nobody; pure (w, w.draw φ "coin" 0)
  | 4 => w.fifth φ
  | 5 => pure (w, [])
  | 6 => pure (w, w.sd φ)
  | _ => w.eighth φ
/-- What follows the tests. -/
def Run.after (φ : Fns) (u : Run) (b : Bytes) : Except Why Next :=
  if u.round = 8 then must .refused u.signer >>= fun a => pure (.done a (u.record φ) (u.view φ 1 ++ b)) else
  Run.step φ { u with replies := u.replies ++ [b] } u.round >>= fun z => z.1.entry φ z.2 >>= fun y => pure (.send y.1 y.2)
theorem reply_eq (φ : Fns) (u : Run) (b : Bytes) : u.reply φ b = u.tests φ b >>= fun _ => u.after φ b := by
  unfold Run.reply Run.tests Run.after Run.step
  dsimp only
  rw [LawfulMonad.bind_assoc]; refine _root_.bind_congr fun _ => ?_
  rw [LawfulMonad.bind_assoc]; refine _root_.bind_congr fun _ => _root_.bind_congr fun _ => ?_
  split_ifs
  · rfl
  · generalize u.round = r
    rcases r with _ | _ | _ | _ | _ | _ | _ | r <;> first | rfl | exact (LawfulMonad.bind_assoc ..).symm
theorem Trying.bind_ok {α β : Type} {a : Except Why α} {f : α → Except Why β} {z : β} (h : a >>= f = .ok z) : ∃ y, a = .ok y ∧ f y = .ok z := by
  cases a
  · cases h
  · exact ⟨_, rfl, h⟩
theorem step_d {φ : Fns} {w : Run} {r : ℕ} {z : Run × Bytes} (h : w.step φ r = .ok z) : z.1.d = w.d := by
  unfold Run.step at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · obtain ⟨_, -, h⟩ := bind_ok h; cases h; rfl
  · obtain ⟨_, -, h⟩ := bind_ok h; obtain ⟨_, -, h⟩ := bind_ok h; cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · obtain ⟨_, -, h⟩ := bind_ok h; obtain ⟨_, -, h⟩ := bind_ok h; obtain ⟨_, -, h⟩ := bind_ok h; cases h; rfl

/-- A step that adds nothing but what round n asks for. -/
theorem Core.next {φ : Fns} {x x' : keygen.KeyGen} {w : Run} {n : ℕ} (h : Core φ x w n) (hn : 5 ≤ n ∧ n ≤ 6)
    (hx : x' = { x with contributions := x'.contributions, padded := x'.padded })
    (hc : x'.contributions.val.map (bytes ·.val) = w.d.ρ.parties.map (fun j => (w.body φ 5 j).take 64) ∧
      owned x'.padded.val = w.d.ρ.parties.map (fun j => (w.body φ 5 j).drop 64) ∧
      ∀ j ∈ w.d.ρ.parties, (w.body φ 5 j).length = 64 + 352 * w.d.ρ.grid + 4416) : Core φ x' w (n + 1) := by
  rw [hx]
  exact ⟨h.setup, h.party, h.run, h.kem, h.id, h.held, h.coin, ⟨h.seeds.1, fun m hm _ => h.seeds.2 m hm (.inl (by omega))⟩,
    fun c => by omega, fun _ => h.pairs (by omega), fun _ => h.first (by omega), fun _ => h.coins (by omega),
    fun _ => h.toss (by omega), fun _ => hc, fun c => by omega⟩

variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ)
include hX
theorem step_spec {x : keygen.KeyGen} {w : Run} (r : U8) (v : Values) (hr : 1 ≤ r.val ∧ r.val ≤ 7) (h : Ready φ x w r.val v.val)
    (hb : w.d.bound → r.val ≠ 7) :
    keygen.KeyGen.step x r v ⦃ y x' => Gives (Made φ x w (r.val + 1) x') y (w.step φ r.val) ⦄ := by
  have big := usize_big
  obtain e | e | e | e | e | e | e : r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7 := by omega
  · obtain rfl : r = 1#u8 := UScalar.eq_of_val_eq e
    exact spec_bind (pair_keys_spec hX v h) fun _ k => (spec_ok _).2 k
  · obtain rfl : r = 2#u8 := UScalar.eq_of_val_eq e
    exact spec_bind (take_seeds_spec hX v h) fun _ k => (spec_ok _).2 k
  · obtain rfl : r = 3#u8 := UScalar.eq_of_val_eq e
    exact spec_bind (compare_spec v h) fun _ k => (spec_ok _).2 k
  · obtain rfl : r = 4#u8 := UScalar.eq_of_val_eq e
    exact commit_spec hX v h
  · obtain rfl : r = 5#u8 := UScalar.eq_of_val_eq e
    have c : Closed φ v.val w 5 := h.closed
    have len : ∀ j ∈ w.d.ρ.parties, (w.body φ 5 j).length = 64 + 352 * w.d.ρ.grid + 4416 := c.2
    have long : ∀ b ∈ v.val, 64 ≤ b.val.length := fun b hb => by
      have : bytes b.val ∈ w.d.ρ.parties.map (w.body φ 5) := c.1 ▸ List.mem_map_of_mem hb
      obtain ⟨j, hj, k⟩ := List.mem_map.1 this
      rw [← bytes_length, ← k, len j hj]; omega
    refine spec_bind (digests_of_spec v long) fun y hy => spec_bind (tails_of_spec v long) fun z hz =>
      (spec_ok _).2 ⟨rfl, by simp, ?_, rfl, rfl⟩
    rw [c.1, List.map_map] at hy hz
    exact Core.next (n := 5) h.core (by omega) rfl ⟨hy, hz, len⟩
  · obtain rfl : r = 6#u8 := UScalar.eq_of_val_eq e
    have c : Core φ x w 6 := h.core
    have ⟨_, _, _, o⟩ := c.toss (by omega)
    show (lift (Array.to_slice x.sd) >>= _) ⦃ _ ⦄
    simp only [lift, bind_tc_ok]
    refine spec_bind (to_vec_spec _) fun y hy => (spec_ok _).2 ⟨?_, ?_, ?_, rfl, rfl⟩
    · rw [Same, hy, to_slice_val]; exact o
    · rw [hy, to_slice_val]; simp
    · exact Core.next (n := 6) c (by omega) rfl (c.contributions le_rfl)
  · obtain rfl : r = 7#u8 := UScalar.eq_of_val_eq e
    exact load_spec hX v h (Bool.eq_false_iff.2 fun c => hb c rfl)

theorem reply_spec {R : Links} (e₁ : R.run = IsRun φ) (e₃ : R.signer = IsSigner φ) {x : keygen.KeyGen} {u : Run} (h : IsRun φ x u)
    (hb' : u.d.bound → u.round ≠ 7) (b : Slice U8) : x.reply b ⦃ (Gives R.next · (u.reply φ (bytes b.val))) ⦄ := by
  have big := usize_big
  have ⟨hr, h8⟩ := h.round
  have h1 : 1 ≤ u.round := by unfold Run.round; omega
  rw [reply_eq]
  unfold keygen.KeyGen.reply
  rw [if_neg (by scalar_tac)]
  refine spec_bind (split_spec hX h b) fun r k => ?_
  obtain ⟨v, _, rfl, e, c, hb⟩ | ⟨e, rfl, k'⟩ := k.cases
  swap
  · rw [k']; exact then_err (leave rfl)
  rw [e, ok_bind]
  refine then_ok ?_
  dsimp only
  unfold Run.after
  split_ifs with c1 c2 c2
  · have ⟨m1, _, m3⟩ := h.core.made c2
    unfold keygen.KeyGen.finished
    simp only [lift, bind_tc_ok]
    refine spec_bind (to_vec_spec _) fun y hy => spec_bind (extend_spec y b (by rw [hy]; simp; omega)) fun z hz => ?_
    have ez : bytes z.val = u.view φ 1 ++ bytes b.val := by rw [hz, bytes_append, hy, to_slice_val, h.core.first (by omega)]
    revert m3
    generalize x.signer = s; generalize u.signer = a
    rintro (⟨k⟩ | _)
    · exact (spec_ok _).2 ⟨e₃ ▸ k, m1, ez⟩
    · exact (spec_ok _).2 rfl
  · exact absurd (by rw [← hr, c1]; rfl) c2
  · exact absurd (UScalar.eq_of_val_eq (j := 8#u8) (by rw [hr, c2]; rfl)) c1
  refine spec_bind (hX.view x.view x.round b) fun a ha => ?_
  obtain ⟨w, hw⟩ : ∃ w : Run, w = { u with replies := u.replies ++ [bytes b.val] } := ⟨_, rfl⟩
  have wr : w.round = u.round + 1 := by rw [hw]; simp [Run.round]
  have ev : bytes a.val = w.view φ u.round := by
    obtain ⟨n, hn⟩ : ∃ n, u.round = n + 1 := ⟨u.round - 1, by omega⟩
    have ln : u.replies.length = n := by unfold Run.round at hn; omega
    have last : w.replies[n]! = bytes b.val := by rw [hw, ← ln]; simp
    rw [ha, hn, Run.view, last, hw, view_append u _ (by omega), h.view, hr, hn]; rfl
  have ready : Ready φ { x with view := a } w x.round.val v.deref.val :=
    ⟨by rw [hr, hw]; exact (h.core.append _).with x.round a x.body u.mine, by rw [wr, hr], hr ▸ ev, by rw [deref_val, hr, hw]; exact c⟩
  rw [← hw, ← hr]
  refine spec_bind (step_spec hX x.round v.deref (by omega) ready (by rw [hw, hr]; exact hb')) ?_
  rintro ⟨r1, x1⟩ k
  obtain ⟨y, z, rfl, e, s1, s2, s3, s4, s5⟩ | ⟨e, rfl, k'⟩ := Gives.cases k
  swap
  · rw [k']; exact then_err (leave rfl)
  rw [e, ok_bind]
  refine then_ok ?_
  dsimp only
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  obtain rfl : i1 = i := UScalar.eq_of_val_eq (by omega)
  have zr : z.1.round = x.round.val + 1 := by unfold Run.round at wr hr ⊢; rw [s5]; omega
  have zd : z.1.d = w.d := step_d e
  refine spec_bind (entry_spec hX (w := z.1) (zr ▸ s3.with i1 x1.view x1.body z.1.mine) i1 ⟨by omega, rfl, by omega⟩ ?_ y s2) ?_
  · show bytes x1.view.val = _
    rw [s4, zr, view_same zd s5]; exact ready.view
  rintro ⟨r2, x2⟩ k
  rw [← (s1 : _ = _)]
  obtain ⟨m, t, rfl, e, k1, k2⟩ | ⟨e, rfl, k'⟩ := Gives.cases k
  · rw [e]; exact then_ok ((spec_ok _).2 ⟨e₁ ▸ k1, k2⟩)
  · rw [k']; exact then_err (leave rfl)
end Refine.RimeWider
