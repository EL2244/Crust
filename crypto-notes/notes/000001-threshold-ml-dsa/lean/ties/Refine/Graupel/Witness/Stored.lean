import Refine.Graupel.Proof.StoredMark
import Refine.Graupel.Witness.Loads
/-! # A sealed share loads, and the checksum stops damage and no writer -/
noncomputable section
namespace Refine.Graupel.Stored
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel
open Refine.Graupel.Witness (slice bytes_slice fits)

/-- The call gives this result on these bytes. -/
def On (f : Slice U8 → Result (core.result.Result key.KeyShare Abort)) (x : Bytes) (Q : core.result.Result key.KeyShare Abort → Prop) :
    Prop := ∃ y : Slice U8, bytes y.val = x ∧ y.length ≤ 2 ^ 24 ∧ f y ⦃ Q ⦄
/-- At each size some share of a dealer's shape loads by both calls. Under each other string of 32 bytes in the place of its checksum it is
refused. With the order 1 and a checksum of its own it loads by unseal, so the checksum stops no writer, and unseal_dealt refuses it. -/
def Opens : Prop := ∀ T N, 2 ≤ T → T ≤ N → N ≤ 128 → ∃ k : key.KeyShare, k.group.threshold.val = T ∧ k.group.parties.val = N ∧
  let Gives (r : key.KeyShare) (out : core.result.Result key.KeyShare Abort) := ∃ k', out = .Ok k' ∧ shareBytes k' = shareBytes r
  let later := { k with order := 1#u64 }
  On stored.KeyShare.unseal (sealed (shareBytes k)) (Gives k) ∧ On stored.KeyShare.unseal_dealt (sealed (shareBytes k)) (Gives k) ∧
  (∀ c : Bytes, c.length = 32 → c ≠ check (shareBytes k) → On stored.KeyShare.unseal (shareBytes k ++ c) (· = .Err .Malformed)) ∧
  On stored.KeyShare.unseal (sealed (shareBytes later)) (Gives later) ∧
  On stored.KeyShare.unseal_dealt (sealed (shareBytes later)) (· = .Err .Malformed)

theorem on {f P} (h : Loads f P) {x : Bytes} (l : x.length ≤ 2 ^ 24) {Q} (ok : ∀ k, ShareOk k → P k → sealed (shareBytes k) = x → Q (.Ok k))
    (no : (∀ k, ShareOk k → Unerased k → P k → sealed (shareBytes k) ≠ x) → Q (.Err .Malformed)) : On f x Q := by
  have e := bytes_slice x (fits (l.trans (by decide)))
  have l' : (slice x (fits (l.trans (by decide)))).length ≤ 2 ^ 24 := by rw [Slice.length, ← bytes_length, e]; exact l
  refine ⟨_, e, l', spec_mono (h _ l') ?_⟩
  rintro (k | a) out
  · exact ok k out.1 out.2.2.1 (out.2.2.2.trans e)
  · rw [out.1]; exact no (e ▸ out.2)
theorem opens : Opens := fun T N h2 hT hN => by
  obtain ⟨k₀, ok₀, t, n, -, -, ⟨x, ex, run⟩, -⟩ := Witness.loads T N h2 hT hN
  have whole : Unerased k₀ := by
    obtain ⟨_, e, k', rfl, same⟩ := spec_imp_exists run
    have := Keys.share_decode_spec x
    rw [e, spec_ok] at this
    exact Keys.unerased_of_bytes this.1 ok₀ same this.2.1
  let k : key.KeyShare := { k₀ with group := { k₀.group with handle := k₀.group.table }, order := 0#u64, origin := .repeat 64#usize 0#u8 }
  let later : key.KeyShare := { k with order := 1#u64 }
  have ok : ShareOk k ∧ ShareOk later := ⟨⟨ok₀.1, ok₀.2⟩, ⟨ok₀.1, ok₀.2⟩⟩
  have un : Unerased k ∧ Unerased later := ⟨⟨whole.1, whole.2⟩, ⟨whole.1, whole.2⟩⟩
  have dealt : Dealt k := ⟨rfl, rfl, fun y m => by rw [Array.repeat_val] at m; rw [(List.mem_replicate.1 m).2]; rfl⟩
  have short (r) (h : ShareOk r) : (sealed (shareBytes r)).length ≤ 2 ^ 24 := by have := share_short h; rw [sealed_length]; omega
  have takes {f P} (h : Loads f P) (r) (a : ShareOk r) (b : Unerased r) (c : P r) : On f (sealed (shareBytes r))
      fun out => ∃ k', out = .Ok k' ∧ shareBytes k' = shareBytes r :=
    on h (short r a) (fun k' _ _ e => ⟨k', rfl, sealed_inj e⟩) fun no => (no r a b c rfl).elim
  refine ⟨k, t, n, takes unseal_spec k ok.1 un.1 trivial, takes unseal_dealt_spec k ok.1 un.1 dealt, fun c l ne => ?_,
    takes unseal_spec later ok.2 un.2 trivial, on unseal_dealt_spec (short later ok.2) (fun k' a d e => ?_) fun _ => rfl⟩
  · have := share_short ok.1
    refine on unseal_spec (by rw [List.length_append]; omega) (fun k' _ _ e => (ne ?_).elim) fun _ => rfl
    obtain ⟨p, q⟩ := List.append_inj' e (by rw [check_length, l])
    rw [← q, p]
  · exact absurd (dealt_of_bytes a ok.2 (sealed_inj e) d).2.1 one_ne_zero
end Refine.Graupel.Stored
