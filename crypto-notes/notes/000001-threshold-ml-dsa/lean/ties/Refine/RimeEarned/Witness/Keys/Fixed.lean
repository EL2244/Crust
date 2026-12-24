import Refine.RimeEarned.Witness.Keys.Fixed.Run
import Refine.RimeEarned.Statement.KeyRuns
import Refine.RimeEarned.Proof.FixedSet.Records
import Refine.RimeEarned.Proof.FixedSet.Runs
/-! # Key generation for a fixed set runs to a key -/
noncomputable section
namespace Refine.RimeEarned.Witness.Keys.Fixed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.fixed_set FixedSet
open Aeneas.Std.alloc.vec (Vec)
open Fips204 (Bytes)
local instance : rime_earned.Ext := outside toy

theorem owned_party {v : List (Vec U8)} {f : ℕ → Bytes} (h : owned v = all f) {l : ℕ} (hl : l < 9) : Same v[l]! (f (l + 1)) := by
  rw [← all_at f (j := l + 1) (by omega) (by omega)]; exact owned_at h (by simpa using hl)
/-- The messages of round k. -/
def messages (k : ℕ) : Vec (Vec U8) := vecs (all (sent t k))
theorem messages_owned (k : ℕ) : owned (messages k).val = all (sent t k) := vecs_owned (by simp) fun b hb => by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
  have : (entry t k j).length ≤ 6000 := by unfold entry; split <;> simp [packQ_length] <;> omega
  unfold sent listed
  split_ifs <;> simp <;> omega

variable {R : Runs} (C : RunClaims toy R)
theorem released {x k i} {m : Vec U8} (h : R.pending x (held k i)) (hm : Same m (sent t k i)) : ∃ u, x.release = ok (u, m) ∧ R.run u (run k i) := by
  obtain ⟨⟨u, m'⟩, e, hu, h'⟩ := spec_imp_exists h.2
  exact ⟨u, by rw [e, same_eq (v := m') h' hm], hu⟩
include C
theorem relay_round {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 4) {y} (h : R.relay y (board t k)) : ∃ q y', keygen.Relay.round y (messages k).deref = ok (.Ok q, y') ∧
    owned q.val = all (reply t k) ∧ R.relay y' (board t (k + 1)) := by
  obtain ⟨⟨r, y'⟩, e, g, -⟩ := spec_imp_exists (C.round y _ (messages k).deref h)
  rw [deref_val, messages_owned, relayed t hk] at g
  cases r with
  | Ok q => exact ⟨q, y', e, g⟩
  | Err _ => exact g.elim
theorem reply_round {x u p b} {q : Vec U8} (h : R.run x u) (hq : Same q b) (e : Run.reply toy u b = .ok (.round p)) :
    ∃ x', x.reply q.deref = ok (.Ok (.Round x')) ∧ R.pending x' p := by
  obtain ⟨n, en, hn⟩ := ok_of (C.reply x u q.deref h) (by rw [deref_val, hq, e])
  cases n with
  | Round x' => exact ⟨x', en, hn⟩
  | _ => exact hn.elim
theorem founds {d : Slice U8} (hd : bytes d.val = desc) {q m : ℕ → Vec U8} {v : Vec U8} (hv : Same v (data t)) {i : ℕ} (a : 1 ≤ i) (b : i ≤ 9)
    (hq : ∀ k < 4, Same (q k) (reply t (k + 1) i)) (hm : ∀ k, Same (m k) (sent t (k + 1) i)) {g : Group} {y : Signer}
    (ey : recover toy (seed i) desc (data t) = .ok y) (hy : y.g = g ∧ y.i = i) :
    Founds g i (toArray 32#usize (seed i)) (toArray 32#usize (seed 10)) d q m v := by
  have hs : bytes (toArray 32#usize (seed i)).val = seed i := toArray_bytes (by simp [seed])
  have hf : bytes (toArray 32#usize (seed 10)).val = seed 10 := toArray_bytes (by simp [seed])
  obtain ⟨p₀, e₀, r₀⟩ := ok_of (C.start _ d (toArray 32#usize (seed 10))) (by rw [hs, hd, hf]; exact started a b)
  obtain ⟨u₀, f₀, r₀⟩ := released r₀ (hm 0)
  obtain ⟨p₁, e₁, r₁⟩ := reply_round C r₀ (hq 0 (by omega)) (first_reply a b)
  obtain ⟨u₁, f₁, r₁⟩ := released r₁ (hm 1)
  obtain ⟨n, e₂, r₂⟩ := ok_of (C.reply u₁ _ (q 1).deref r₁) (by rw [deref_val, hq 1 (by omega), second_reply a b])
  cases n with
  | Round _ => exact r₂.elim
  | Certified _ => exact r₂.elim
  | Check s =>
  obtain ⟨nc, e₃, h₃⟩ := spec_imp_exists (C.samples s _ r₂)
  obtain ⟨w, e₄, h₄⟩ := spec_imp_exists (C.part s _ 0#u64 nc r₂)
  rw [h₃] at h₄
  have ev : (vecOf [w]).val = [w] := vecOf_val (by simp)
  obtain ⟨n, e₅, r₅⟩ := ok_of (C.finish s _ (vecOf [w]) [Search.part toy (search i) 0 one.nc] r₂
    (by rw [ev]; exact .cons h₄ .nil) (fun _ h _ => by rw [List.mem_singleton.1 h]; rfl)) passed
  cases n with
  | Check _ => exact r₅.elim
  | Certified _ => exact r₅.elim
  | Round p₂ =>
  obtain ⟨u₂, f₂, r₅⟩ := released r₅ (hm 2)
  obtain ⟨p₃, e₆, r₆⟩ := reply_round C r₅ (hq 2 (by omega)) (third_reply a b)
  obtain ⟨u₃, f₃, r₆⟩ := released r₆ (hm 3)
  obtain ⟨n, e₇, r₇⟩ := ok_of (C.reply u₃ _ (q 3).deref r₆) (by rw [deref_val, hq 3 (by omega), fourth_reply a b])
  cases n with
  | Check _ => exact r₇.elim
  | Round _ => exact r₇.elim
  | Certified z =>
  obtain ⟨m₄, e₈, h₈⟩ := spec_imp_exists r₇.2
  obtain ⟨x, e₉, hx⟩ := ok_of ((recovers_all toy (computes sized)).recover _ d v.deref) (by rw [hs, hd, deref_val, hv]; exact ey)
  refine ⟨fun | 0 => p₀ | 1 => p₁ | 2 => p₂ | _ => p₃, fun | 0 => u₀ | 1 => u₁ | 2 => u₂ | _ => u₃, s, nc, w, _, z, x, y, e₀,
    fun k hk => ?_, e₁, e₂, e₃, e₄, ev, e₅, e₆, e₇, by rw [e₈, same_eq h₈ (hm 4)], e₉, hx, hy.1, hy.2, taken_up hx⟩
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  exacts [f₀, f₁, f₂, f₃]
omit C in
theorem keys_run : KeysRun := by
  obtain ⟨R, C⟩ := generates_all toy (computes sized)
  have hd : bytes (toSlice desc).val = desc := toSlice_bytes (big (by rw [keys_facts.2.1]; norm_num))
  obtain ⟨y₀, e₀, r₀⟩ := ok_of (C.new (toSlice desc)) (b := board t 1) (by rw [hd, described, ← board_start t]; rfl)
  obtain ⟨q₀, y₁, e₁, o₁, r₁⟩ := relay_round C (k := 1) (by omega) r₀
  obtain ⟨q₁, y₂, e₂, o₂, r₂⟩ := relay_round C (k := 2) (by omega) r₁
  obtain ⟨q₂, y₃, e₃, o₃, r₃⟩ := relay_round C (k := 3) (by omega) r₂
  obtain ⟨q₃, y₄, e₄, o₄, r₄⟩ := relay_round C (k := 4) (by omega) r₃
  obtain ⟨v, e₅, hv⟩ := ok_of (C.data y₄ _ (messages 5).deref r₄) (by rw [deref_val, messages_owned, finished])
  obtain ⟨g, hg, H⟩ := recovered
  refine ⟨outside toy, toy, computes sized, toSlice desc, fun | 0 => y₀ | 1 => y₁ | 2 => y₂ | 3 => y₃ | _ => y₄,
    fun | 0 => q₀ | 1 => q₁ | 2 => q₂ | _ => q₃, fun k => messages (k + 1), v, g, e₀, fun k hk => ?_, e₅, by rw [hg]; rfl,
    by simpa [owned] using congrArg List.length (messages_owned 1), fun l hl => ?_⟩
  · obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    exacts [e₁, e₂, e₃, e₄]
  · obtain ⟨y, ey, hy⟩ := H (l + 1) (by omega) (by omega)
    refine ⟨_, _, founds C hd hv (by omega) (by omega) (fun k hk => ?_) (fun k => owned_party (messages_owned _) hl) ey hy⟩
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    exacts [owned_party o₁ hl, owned_party o₂ hl, owned_party o₃ hl, owned_party o₄ hl]
end Refine.RimeEarned.Witness.Keys.Fixed
