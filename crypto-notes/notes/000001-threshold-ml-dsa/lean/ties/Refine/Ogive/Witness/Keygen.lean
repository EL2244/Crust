import Refine.Ogive.Statement
import Refine.Ogive.Statement.KeysRun
import Refine.Ogive.Witness.Keygen.Party
import Rust.Std.Spec
/-! # Key generation runs to a key -/
noncomputable section
namespace Refine.Ogive.Witness.Gen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ogive
open Aeneas.Std.alloc.vec (Vec)
open Common (Bytes)
local instance : ogive.Ext := outside

def toVec (b : Bytes) : Vec U8 := if h : b.length ≤ Usize.max then .from (unbytes b) (by simpa using h) else .new U8
theorem toVec_bytes {b : Bytes} (h : b.length ≤ 2 ^ 31) : bytes (toVec b).val = b := by
  have : b.length ≤ Usize.max := h.trans ((by norm_num : 2 ^ 31 ≤ 2 ^ 32 - 1).trans usize_big)
  simp [toVec, this]
theorem arr_bytes {b : Bytes} (h : b.length = 32) : bytes (arr 32#usize (fix 32 b)).val = b := (bytes_arr ..).trans (ofFn_fix _ _ h)
theorem ok_of {α β : Type} {P : α → β → Prop} {r : Result (Res α)} {s : Step β} {b : β} (h : r ⦃ (Gave P · s) ⦄) (e : s = .ok b) :
    ∃ a, r = ok (.Ok a) ∧ P a b := by
  obtain ⟨y, ey, h⟩ := spec_imp_exists h
  subst e
  cases y with
  | Ok a => exact ⟨a, ey, h⟩
  | Err _ => exact h.elim
theorem same_eq {v w : Vec U8} {b : Bytes} (h : Same v b) (h' : Same w b) : v = w :=
  alloc.vec.Vec.ext _ _ (bytes_injective (h.trans h'.symm))
variable {τ : Terms}
theorem owned_party {v : List (Vec U8)} {f : ℕ → Bytes} (h : owned v = τ.parties.map f) {l : ℕ} (hl : l < τ.N) :
    Same v[l]! (f (l + 1)) := by
  have n : v.length = τ.N := by simpa [owned, Terms.parties] using congrArg List.length h
  have : (owned v)[l]! = f (l + 1) := by rw [h]; exact party_at (j := l + 1) (Terms.mem_parties.2 (by omega)) f
  rw [← this, Same, getElem!_pos v l (by omega), getElem!_pos (owned v) l (by simp [owned]; omega)]
  simp [owned]
/-- The messages and the description fit a vector. -/
def Short (τ : Terms) : Prop := τ.N ≤ 16 ∧ (described τ).length ≤ 2 ^ 31 ∧ ∀ k ≤ 5, ∀ j ≤ 16, (msg τ k j).length ≤ 2 ^ 31
/-- The messages of round k. -/
def messages (τ : Terms) (k : ℕ) : Vec (Vec U8) :=
  if h : (τ.parties.map fun j => toVec (msg τ k j)).length ≤ Usize.max then .from _ h else .new _
theorem messages_owned (s : Short τ) {k : ℕ} (hk : k ≤ 5) : owned (messages τ k).val = τ.parties.map (msg τ k) := by
  have := usize_big
  rw [messages, dif_pos (by have := s.1; simp [Terms.parties]; omega)]
  simp only [owned, alloc.vec.Vec.from_val, List.map_map]
  exact List.map_congr_left fun j hj => toVec_bytes (s.2.2 k hk j ((Terms.mem_parties.1 hj).2.trans s.1))

variable {R T} (C : KeygenClaims toy R T) (K : KeyClaims toy) (h : Tame τ) (s : Short τ)
include C h s in
theorem relay_round {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 4) {y} (hy : T y (board τ k)) : ∃ q y', y.round (messages τ k).deref = ok (.Ok q, y') ∧
    owned q.val = τ.parties.map (rep τ k) ∧ T y' (board τ (k + 1)) := by
  obtain ⟨⟨r, y'⟩, e, g, -⟩ := spec_imp_exists (C.round y _ (messages τ k).deref hy)
  rw [deref_val, messages_owned s (by omega), relay_toy h hk] at g
  cases r with
  | Ok q => exact ⟨q, y', e, g⟩
  | Err _ => exact g.elim
include C in
theorem reply_round {x u v b c} {q m : Vec U8} (hx : R x u) (hq : Same q b) (e : u.reply toy b = .ok (.round v c)) (hm : Same m c) :
    ∃ x', x.reply q.deref = ok (.Ok (.Round x' m)) ∧ R x' v := by
  obtain ⟨n, en, hn⟩ := ok_of (C.reply x u q.deref hx) (by rw [deref_val, hq, e])
  cases n with
  | Round x' m' => exact ⟨x', by rw [en, same_eq hn.2 hm], hn.1⟩
  | Certified _ => exact hn.elim
include C K h in
theorem founds {d : Slice U8} (hd : bytes d.val = described τ) {q m : ℕ → Vec U8} {v : Vec U8} (hv : Same v (made τ)) {i : ℕ}
    (hi : i ∈ τ.parties) (hq : ∀ k < 4, Same (q k) (rep τ (k + 1) i)) (hm : ∀ k < 5, Same (m k) (msg τ (k + 1) i)) :
    Founds (arr 32#usize (fix 32 (seed i))) (arr 32#usize (fix 32 (ones 32))) d q m v := by
  have hs := arr_bytes (b := seed i) (by simp [seed])
  obtain ⟨⟨u₁, m₀⟩, e₁, r₁, s₁⟩ := ok_of (C.start (arr 32#usize (fix 32 (seed i))) d (arr 32#usize (fix 32 (ones 32))))
    (by rw [hs, hd, arr_bytes (ones_length 32)]; exact start_toy h hi)
  obtain ⟨u₂, e₂, r₂⟩ := reply_round C r₁ (hq 0 (by omega)) (reply_one h hi) (hm 1 (by omega))
  obtain ⟨u₃, e₃, r₃⟩ := reply_round C r₂ (hq 1 (by omega)) (reply_two h hi) (hm 2 (by omega))
  obtain ⟨u₄, e₄, r₄⟩ := reply_round C r₃ (hq 2 (by omega)) (reply_three h hi) (hm 3 (by omega))
  obtain ⟨n, e₅, r₅⟩ := ok_of (C.reply u₄ _ (q 3).deref r₄) (by rw [deref_val, hq 3 (by omega), reply_four h hi])
  obtain ⟨z, ez⟩ := recover_made h hi
  obtain ⟨x, e₆, -⟩ := ok_of (K.recover _ d v.deref) (by rw [hs, hd, deref_val, hv]; exact ez)
  cases n with
  | Round _ _ => exact r₅.elim
  | Certified c =>
    exact ⟨u₁, u₂, u₃, u₄, x, by rw [e₁, ← same_eq s₁ (hm 0 (by omega))], e₂, e₃, e₄, by rw [e₅, same_eq r₅ (hm 4 (by omega))], e₆⟩
include C K h s in
theorem keys_at : KeysRun τ.form τ.N := by
  have hd : bytes (toVec (described τ)).deref.val = described τ := by rw [deref_val, toVec_bytes s.2.1]
  obtain ⟨y₀, e₀, r₀⟩ := ok_of (C.new (toVec (described τ)).deref) (b := board τ 1) (by rw [hd, h.read, ← start_eq]; rfl)
  obtain ⟨q₀, y₁, e₁, o₁, r₁⟩ := relay_round C h s (k := 1) (by omega) r₀
  obtain ⟨q₁, y₂, e₂, o₂, r₂⟩ := relay_round C h s (k := 2) (by omega) r₁
  obtain ⟨q₂, y₃, e₃, o₃, r₃⟩ := relay_round C h s (k := 3) (by omega) r₂
  obtain ⟨q₃, y₄, e₄, o₄, r₄⟩ := relay_round C h s (k := 4) (by omega) r₃
  obtain ⟨v, e₅, hv⟩ := ok_of (C.finish y₄ _ (messages τ 5).deref r₄) (by rw [deref_val, messages_owned s le_rfl, finish_toy])
  obtain ⟨box, eb, -⟩ := check_made h
  obtain ⟨g, e₆, hg⟩ := ok_of (K.group (toVec (described τ)).deref v.deref) (b := grp τ) (by rw [hd, deref_val, hv, eb]; rfl)
  refine ⟨outside, toy, computes, _, fun | 0 => y₀ | 1 => y₁ | 2 => y₂ | 3 => y₃ | _ => y₄,
    fun | 0 => q₀ | 1 => q₁ | 2 => q₂ | _ => q₃, fun k => messages τ (k + 1), v, g, e₀, fun k hk => ?_, e₅, ?_, e₆, hg.terms.form,
    fun l hl => ⟨_, _, founds C K h hd hv (i := l + 1) (Terms.mem_parties.2 (by omega)) (fun k hk => ?_)
      fun k hk => owned_party (messages_owned s (by omega)) hl⟩⟩
  · obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    exacts [e₁, e₂, e₃, e₄]
  · simpa [owned, Terms.parties] using congrArg List.length (messages_owned s (k := 1) (by omega))
  · obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    exacts [owned_party o₁ hl, owned_party o₂ hl, owned_party o₃ hl, owned_party o₄ hl]
theorem short_of (hf : τ.Fit) : Short τ := by
  have hN := hf.N
  have b : τ.blocks.length ≤ 16 := by rw [hf.blocks_length]; split <;> omega
  have d (j : ℕ) : (τ.dealt j).length ≤ 16 := (List.length_filter_le ..).trans b
  refine ⟨hN.2.1, ?_, fun k _ j _ => ?_⟩
  · have : (keys τ).flatten.length = τ.N * 2592 := by
      simp only [keys, List.length_flatten, List.map_map, Function.comp_def, List.length_replicate, List.map_const', List.sum_replicate,
        Terms.parties, List.length_range', smul_eq_mul]
    simp only [described, List.length_append, this, le_length]
    simp; omega
  · have e : τ.entryLen k j ≤ 2 ^ 20 := by
      have := d j
      unfold Terms.entryLen
      unfold Terms.coinLen Terms.idsLen Terms.hiddenLen Terms.deals
      split <;> (try split) <;> omega
    have p : ((τ.above j).map (priv τ j)).flatten.length ≤ 16 * 4096 := by
      rw [List.length_flatten, List.map_map]
      refine (List.sum_le_card_nsmul _ 4096 fun x hx => ?_).trans (by simp [Terms.above]; omega)
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
      have : (τ.sent j l).length ≤ 16 := (List.length_filter_le ..).trans (d j)
      simp only [Function.comp, priv_length, Terms.privateLen]; omega
    unfold msg
    split
    · have : (τ.held j).length ≤ 16 := (List.length_filter_le ..).trans b
      rw [cert_length, Terms.certLen, Terms.secretLen, Terms.boxedKeys]; split <;> omega
    · rw [List.flatten_cons, List.length_append, listed, ones_length]
      split_ifs <;> first | omega | (simp; omega)
end Refine.Ogive.Witness.Gen
namespace Refine.Ogive.Witness
theorem keys_of (r : Recovers) (g : Generates) : KeysRun .three 3 ∧ KeysRun .pairs 4 := by
  obtain ⟨R, T, C⟩ := @g outside toy computes
  have K := (@r outside toy computes).2
  exact ⟨Gen.keys_at C K three_tame (Gen.short_of three_fit), Gen.keys_at C K pairs_tame (Gen.short_of pairs_fit)⟩
end Refine.Ogive.Witness
