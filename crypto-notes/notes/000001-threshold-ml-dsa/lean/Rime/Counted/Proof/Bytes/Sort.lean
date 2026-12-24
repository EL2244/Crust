import Rime.Counted.Proof.Bytes.Shape
import Rime.Counted.Proof.Port
import Rime.Proof.Shake.TurnString
open Cost Rime.Encoding
noncomputable section
set_option maxRecDepth 20000
set_option exponentiation.threshold 4000
namespace Rime.Counted.Strings
open Classical Finset Function
open Rime
open Common (Bytes)
open Rime.Shake (moveString Described)
variable {x : Caps} {y : Bytes} {p n : ℕ}

theorem forms_low : ∀ f ∈ forms x n, f.1.length ≤ 26 ∧ (laidOut (p % 2 ^ 2048) n 64 f.2 ↔ laidOut p n 64 f.2) := by
  simp only [forms, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  simp (disch := decide) only [laidOut, free, spelt, aSet, aParty, aTry, slice_low, and_true]
  decide
theorem view_iff : viewAt p (p % 2 ^ 2048) n (slice (p % 2 ^ 2048) 146 8) ↔ ∃ m l, laidOut p n 64 (viewSlots m l) := by
  simp (disch := decide) only [viewAt, viewSlots, laidOut, free, slice_low, slice_shift, true_and, Nat.reduceAdd]
  refine ⟨fun ⟨a, b, c, d, e⟩ => ⟨_, n - (162 + slice p 146 8), a, b, rfl, c, ?_, by omega⟩, ?_⟩
  · rw [← e]; congr 1; omega
  · rintro ⟨m, l, a, b, rfl, c, d, e⟩
    exact ⟨a, b, c, by omega, by rw [show n - (162 + slice p 146 8) = l by omega, ← d]; congr 1; omega⟩
theorem pack_ge {k : ℕ} (h : k ≤ y.length) : pack y / 2 ^ (8 * k) ≠ 0 :=
  (Nat.div_pos ((Nat.pow_le_pow_right two_pos (by omega)).trans (pack_eq y ▸ Nat.le_add_left ..)) (by positivity)).ne'
variable (h : x.ρ ∈ Rime.rows)
include h
theorem ct_iff : ctAt x p (p % 2 ^ 2048) n ↔ ∃ l, laidOut p n 64 (ctSlots x l) := by
  have := row_small h
  simp (disch := omega) only [ctAt, ctSlots, laidOut, free, aSet, slice_low, slice_slice, true_and, Nat.reduceAdd]
  unfold ctTail
  generalize 192 * bits 1 * x.ρ.K = W
  refine ⟨fun ⟨a, b, c, d, e, f, g, _⟩ => ⟨_, a, b, ?_, ?_, ?_, ?_, by omega⟩, ?_⟩
  · rw [← d]; congr 1; omega
  · rw [← e]; congr 4; omega
  · rw [← f]; congr 1; omega
  · rw [← g]; congr 1; omega
  · rintro ⟨l, a, b, c, d, e, f, g⟩
    rw [show n - (26 + 64 * x.ρ.t + W) = 144 + l by omega]
    exact ⟨a, by omega, by omega, c, d, e, by rw [← f]; congr 1; omega, by omega⟩
omit h in
theorem pub_iff : pubAt x p (p % 2 ^ 2048) n ↔ laidOut p n 64 [pubSlot x] := by
  have : 168 ≤ pubStart x := Nat.le_add_right ..
  simp (disch := omega) only [pubAt, pubSlot, laidOut, slice_low, slice_slice, Nat.reduceAdd, show 72 + (pubStart x - 72) = pubStart x by omega]
  exact ⟨fun ⟨a, b, c⟩ => ⟨by omega, c, by omega⟩, fun ⟨a, b, c⟩ => ⟨by omega, by omega, b⟩⟩
theorem ownAt_iff : 64 ≤ y.length ∧ slice (pack y % 2 ^ 2048) 26 38 = 0 ∧ ownAt x (pack y) (pack y % 2 ^ 2048) y.length (pack y % 2 ^ 208) ↔
    y.length < 2 ^ 64 ∧ Shaped x y.length y := by
  rw [ownAt, view_iff, ct_iff h, pub_iff]
  refine ⟨fun ⟨a, b, l, c⟩ => ⟨l, ?_⟩, fun ⟨l, s⟩ => ?_⟩
  · rcases c with ⟨f, hf, c, d⟩ | ⟨c, m, k, d⟩ | ⟨-, c, k, d⟩ | ⟨-, c, d⟩
    · exact .inl ⟨f, hf, (framed_iff (forms_low (p := 0) f hf).1 l).1 ⟨⟨a, b, c⟩, (forms_low f hf).2.1 d⟩⟩
    · exact .inr (.inl ⟨m, k, (framed_iff (by decide) l).1 ⟨⟨a, b, c⟩, d⟩⟩)
    · exact .inr (.inr (.inl ⟨k, (framed_iff (by decide) l).1 ⟨⟨a, b, c⟩, d⟩⟩))
    · exact .inr (.inr (.inr ((framed_iff (by decide) l).1 ⟨⟨a, b, c⟩, d⟩)))
  · rcases s with ⟨f, hf, s⟩ | ⟨m, k, s⟩ | ⟨k, s⟩ | s
    · obtain ⟨⟨a, b, c⟩, d⟩ := (framed_iff (forms_low (p := 0) f hf).1 l).2 s
      exact ⟨a, b, l, .inl ⟨f, hf, c, (forms_low f hf).2.2 d⟩⟩
    · obtain ⟨⟨a, b, c⟩, d⟩ := (framed_iff (by decide) l).2 s
      exact ⟨a, b, l, .inr (.inl ⟨c, m, k, d⟩)⟩
    · obtain ⟨⟨a, b, c⟩, d⟩ := (framed_iff (by decide) l).2 s
      exact ⟨a, b, l, .inr (.inr (.inl ⟨pack_ge (by have := ((ct_iff h).2 ⟨k, d⟩).2.2.1; omega), c, k, d⟩))⟩
    · obtain ⟨⟨a, b, c⟩, d⟩ := (framed_iff (by decide) l).2 s
      exact ⟨a, b, l, .inr (.inr (.inr ⟨pack_ge (by have := (pub_iff.2 d).1; omega), c, d⟩))⟩
theorem sort_code {z : Ora x.T} (o : x.C.Own z) : x.C.sort (x.C.code z) = z := by
  have e : ∃ u, x.C.Own u ∧ x.C.code u = x.C.code z := ⟨z, o, rfl⟩
  rw [Whole.Coding.sort, dif_pos e]; exact (sound h).one e.choose_spec.1 o e.choose_spec.2
omit h in
theorem sort_cases (y : Bytes) : (x.C.Own (x.C.sort y) ∧ x.C.code (x.C.sort y) = y) ∨ (x.C.Rooted y ∧ x.C.sort y = .h (.other y)) ∨
    (¬ (∃ z, x.C.Own z ∧ x.C.code z = y) ∧ ¬ x.C.Rooted y ∧ x.C.sort y = .f y) := by
  unfold Whole.Coding.sort; split_ifs with a b
  exacts [.inl a.choose_spec, .inr (.inl ⟨b, rfl⟩), .inr (.inr ⟨a, b, rfl⟩)]
theorem typed_sort (y : Bytes) : typed x y ↔ x.C.sort y ≠ .f y := by
  have t : typed x y ↔ y.take 64 = padded "rime/keygen/description" ∨ y.take 64 = padded "rime/keygen/sub" ∨
      y.length < 2 ^ 64 ∧ Shaped x y.length y := by
    rw [← ownAt_iff h, ← heads_iff (by decide), ← heads_iff (by decide), typed, typedAt, Heads, Heads]; tauto
  rw [t]
  rcases sort_cases (x := x) y with ⟨o, e⟩ | ⟨r, e⟩ | ⟨a, b, e⟩
  · refine iff_of_true ?_ fun c => by rw [c] at o; exact o
    by_cases c : ∃ p, x.C.sort y = .h (.description p)
    · obtain ⟨p, c⟩ := c; rw [c] at e; exact .inl (e ▸ frame_take (by decide) _)
    · have := own_shaped h o fun p u => c ⟨p, u⟩
      rw [e] at this
      refine .inr (.inr ⟨?_, this⟩)
      rw [← e]; generalize x.C.sort y = z at o
      rcases z with z | _ | z | _
      exacts [o.2, o.elim, o.2, o.elim]
  · exact iff_of_true (r.1.imp_right .inl) (by rw [e]; nofun)
  · refine iff_of_false ?_ (not_not.2 e)
    rintro (c | c | ⟨l, s⟩)
    exacts [b ⟨.inl c, a⟩, b ⟨.inr c, a⟩, a (shaped_own h s l)]

omit h in
theorem params_split (p : Description x.G) : x.C.code (.h (.description p)) = padded "rime/keygen/description" ++
    (le64 (5 + p.name.length + 2592 * x.ρ.n) ++ ((([1, x.suite, .ofNat 256 x.ρ.t, .ofNat 256 x.ρ.n] : Bytes)) ++
      ([.ofNat 256 p.name.length] ++ (p.name ++ (List.ofFn p.keys).flatMap B.bytes)))) := by
  have e : (parties x.G).flatMap (fun j => x.C.w.vk (p.keys j)) = (List.ofFn p.keys).flatMap B.bytes := by
    rw [List.ofFn_eq_map, List.flatMap_map]; rfl
  have l : ((List.ofFn p.keys).flatMap (B.bytes (n := 2592))).length = 2592 * x.ρ.n := by
    rw [Encoding.flat_len _ 2592 bytes_length, List.length_ofFn]
  rw [Shake.code_params, paramsBytes, e, show x.C.w.attemptBytes = [] from rfl, List.nil_append]
  simp only [List.length_append, List.length_cons, l, le16_length, List.append_assoc, List.cons_append, List.nil_append]
  congr 3; omega
omit h in
theorem described_iff : Described x.C y ↔ ∃ p : Description x.G, p.name.length < 256 ∧ x.C.code (.h (.description p)) = y :=
  Shake.described_iff (wire_fits x) fun _ => of_len (n := 2592)
theorem params_iff (c : y.take 64 = padded "rime/keygen/description") : paramsAt x (pack y % 2 ^ 2048) y.length ↔ Described x.C y := by
  have hn := (row_small h).1
  have key (a b c d r : Bytes) (la : a.length = 64) (lb : b.length = 8) (lc : c.length = 4) (ld : d.length = 1) :
      let p := pack (a ++ (b ++ (c ++ (d ++ r)))); slice p 64 8 = body b ∧ slice p 72 4 = body c ∧ slice p 76 1 = body d := by
    have a₁ := slice_mid a b (c ++ (d ++ r)); have a₂ := slice_mid (a ++ b) c (d ++ r); have a₃ := slice_mid (a ++ b ++ c) d r
    simp only [List.length_append, List.append_assoc, la, lb, lc, ld] at a₁ a₂ a₃
    exact ⟨a₁, a₂, a₃⟩
  have one (k : ℕ) (e : k < 256) : body [Fin.ofNat 256 k] = k := by
    simp only [body_cons, Fin.val_ofNat, show body [] = 0 from rfl]; omega
  rw [described_iff]
  simp (disch := decide) only [paramsAt, slice_low]
  refine ⟨fun ⟨e₁, e₂, e₃⟩ => ?_, ?_⟩
  · obtain ⟨a, r, rfl, la, l₁⟩ := split_at y 64 (by omega)
    obtain ⟨b, r, rfl, lb, l₂⟩ := split_at r 8 (by omega)
    obtain ⟨s, r, rfl, lc, l₃⟩ := split_at r 4 (by omega)
    obtain ⟨d, r, rfl, ld, l₄⟩ := split_at r 1 (by omega)
    obtain ⟨k₁, k₂, k₃⟩ := key a b s d r la lb lc ld
    rw [k₁] at e₁; rw [k₂] at e₂; rw [k₃] at e₃
    have d' : body d < 256 := by simpa [ld] using body_lt d
    obtain ⟨u, r, rfl, lu, l₅⟩ := split_at r (body d) (by omega)
    obtain ⟨vk, rfl⟩ := fun_onto (f := B.bytes (n := 2592)) (k := x.ρ.n) (fun _ => of_len) (v := r) (by omega)
    refine ⟨⟨u, vk⟩, lu ▸ d', ?_⟩
    rw [params_split, ← c, ← la, List.take_left]
    congr 2
    · exact body_inj (by rw [lb, le64_length]) (by rw [body_le64 (by simp only; omega)]; simp only; omega)
    · congr 1
      · exact body_inj lc.symm e₂.symm
      · congr 1; exact body_inj ld.symm (by rw [one _ (lu ▸ d'), lu])
  · rintro ⟨p, l, rfl⟩
    have := key _ _ _ _ (p.name ++ (List.ofFn p.keys).flatMap (B.bytes (n := 2592))) Shake.padded_params
      (le64_length (5 + p.name.length + 2592 * x.ρ.n))
      (show (([1, x.suite, .ofNat 256 x.ρ.t, .ofNat 256 x.ρ.n] : Bytes)).length = 4 from rfl)
      (show [Fin.ofNat 256 p.name.length].length = 1 from rfl)
    have len : (x.C.code (.h (.description p))).length = 77 + p.name.length + 2592 * x.ρ.n := by
      rw [params_split]
      simp only [List.length_append, Shake.padded_params, le64_length, Encoding.flat_len _ 2592 bytes_length, List.length_ofFn,
        List.length_cons, le16_length, List.length_nil]; omega
    rw [len, params_split, this.1, this.2.1, this.2.2, one _ l, body_le64 (by omega)]
    exact ⟨by omega, rfl, rfl⟩
theorem rooted_root (y : Bytes) : rooted x y ↔ x.C.Rooted y := by
  have t : rooted x y ↔ y.take 64 = padded "rime/keygen/sub" ∨
      y.take 64 = padded "rime/keygen/description" ∧ ¬ paramsAt x (pack y % 2 ^ 2048) y.length := by
    rw [← heads_iff (by decide), ← heads_iff (by decide), rooted, rootedAt, Heads, Heads]; tauto
  have own {z} (o : x.C.Own z) : ∃ k < 71, (x.C.code z).take 64 = padded (head k) ∧ (k = 1 → ∃ p, z = .h (.description p)) := by
    rcases z with z | _ | z | _
    · obtain ⟨a, l, e⟩ := framedMasked (w := x.C.w) (Or.inl rfl) z (not_other o.1)
      have b : no (role x.C.w.pre) z < 71 := by have := a.1; omega
      refine ⟨_, b, by rw [show x.C.code (.h z) = _ from e, frame_eq, ← (heads_apart _ b).1, List.take_left], ?_⟩
      have r : role x.C.w.pre = 26 := by change role "rime/masked-65/" = 26; decide
      rw [r]; cases z <;> first | exact fun _ => ⟨_, rfl⟩ | simp [no]
    · exact o.elim
    · obtain ⟨a, l, e⟩ := sessionMasked (pre := x.C.w.pre) (Or.inl rfl) z
      exact ⟨_, a.2.1, by rw [show x.C.code (.s z) = _ from e, frame_eq, ← (heads_apart _ a.2.1).1, List.take_left], by have := a.1; omega⟩
    · exact o.elim
  have sub : ∀ k < 71, padded (head k) ≠ padded "rime/keygen/sub" := by decide +kernel
  have described : Described x.C y → ∃ z, x.C.Own z ∧ x.C.code z = y := by
    rw [described_iff]
    rintro ⟨p, l, rfl⟩
    refine ⟨.h (.description p), ⟨l, show (x.C.code (.h (.description p))).length < _ from ?_⟩, rfl⟩
    have := (row_small h).1
    have := ((params_iff h (y := x.C.code (.h (.description p))) (frame_take (by decide) _)).2 (described_iff.2 ⟨p, l, rfl⟩)).2.2
    have := slice_lt (p := pack (x.C.code (.h (.description p))) % 2 ^ 2048) (a := 76) (m := 1)
    omega
  rw [t]
  refine ⟨?_, fun ⟨a, b⟩ => a.symm.imp_right fun a => ⟨a, fun c => b (described ((params_iff h a).1 c))⟩⟩
  rintro (a | ⟨a, b⟩)
  · refine ⟨.inr a, ?_⟩
    rintro ⟨z, o, rfl⟩; obtain ⟨k, hk, e, -⟩ := own o; exact sub k hk (e.symm.trans a)
  · refine ⟨.inl a, ?_⟩
    rintro ⟨z, o, rfl⟩; obtain ⟨k, hk, e, u⟩ := own o
    obtain ⟨p, rfl⟩ := u ((heads_apart k hk).2 1 (by omega) (e.symm.trans a))
    exact b ((params_iff h a).2 (described_iff.2 ⟨p, o.1, rfl⟩))
theorem rooted_sort (y : Bytes) : rooted x y ↔ x.C.sort y = .h (.other y) := by
  rw [rooted_root h]
  rcases sort_cases (x := x) y with ⟨o, e⟩ | ⟨r, e⟩ | ⟨a, b, e⟩
  · exact iff_of_false (fun r => r.2 ⟨_, o, e⟩) fun c => by rw [c] at o; exact o.1
  · exact iff_of_true r e
  · exact iff_of_false b (by rw [e]; nofun)
theorem sorted_iff (z : Ora x.T) : x.C.sort (x.C.code z) = z ↔ match z with
    | .f y => ¬ typed x y | .h (.other y) => rooted x y | z => x.C.Own z := by
  have gen (z : Ora x.T) (a : ∀ y, z ≠ .f y) (b : ∀ y, z ≠ .h (.other y)) : x.C.sort (x.C.code z) = z ↔ x.C.Own z :=
    ⟨fun e => by
      rcases sort_cases (x := x) (x.C.code z) with ⟨o, -⟩ | ⟨-, u⟩ | ⟨-, -, u⟩
      exacts [e ▸ o, absurd (e.symm.trans u) (b _), absurd (e.symm.trans u) (a _)], sort_code h⟩
  split
  · exact ((typed_sort h _).not.trans not_not).symm
  · exact (rooted_sort h _).symm
  · rename_i a b; exact gen _ a b

omit h in
theorem move_real (θ : Ghost x) {z : Ora x.T} (p : ∀ p, z = .h (.description p) → p.name.length < 256)
    (n : ∀ y, z ≠ .f y ∧ z ≠ .h (.other y)) : moveString x.C θ.τ (x.C.code (back θ z)) = x.C.code z ∧
      moveString x.C θ.τ⁻¹ (x.C.code z) = x.C.code (back θ z) := by
  by_cases c : ∃ q, z = .h (.description q)
  · obtain ⟨q, rfl⟩ := c
    refine ⟨(Shake.moveString_code (wire_fits x) (p := real θ q) (p q rfl)).trans ?_, Shake.moveString_code (wire_fits x) (p q rfl)⟩
    congr 3; cases q; simp [Shake.turn, real, Function.comp_def]
  · have b : back θ z = z := by unfold back; split; exacts [absurd ⟨_, rfl⟩ c, rfl]
    have d : ¬ Described x.C (x.C.code z) := by
      rcases z with z | _ | z | _
      · exact Shake.not_described_h (Or.inl rfl) z (fun q e => c ⟨q, congrArg _ e⟩) fun y e => (n y).2 (congrArg _ e)
      · exact fun d => absurd (congrArg List.length (Shake.described_take d)) (show ¬ 0 = _ by decide)
      · exact Shake.not_described_s (Or.inl rfl) z
      · exact absurd rfl (n _).1
    rw [b]; exact ⟨Shake.moveString_off d, Shake.moveString_off d⟩
omit h in
theorem move_none (y : Bytes) : moveString x.C 1 y = y := Shake.moveString_one (wire_fits x)
theorem move_sorted (θ : Ghost x) {z : Ora x.T} (p : ∀ p, z = .h (.description p) → p.name.length < 256) (s : x.C.sort (x.C.code z) = z) :
    moveString x.C θ.τ⁻¹ (x.C.code z) = x.C.code (back θ z) := by
  by_cases n : ∀ y, z ≠ .f y ∧ z ≠ .h (.other y)
  · exact (move_real θ p n).2
  have d : ¬ Described x.C (x.C.code z) := by
    rw [described_iff]
    rintro ⟨q, l, e⟩
    have o : x.C.Own (.h (.description q)) := by
      by_contra o
      have a := (params_iff h (e ▸ frame_take (by decide) _ : (x.C.code z).take 64 = _)).2 (described_iff.2 ⟨q, l, e⟩)
      have := (row_small h).1
      have := slice_lt (p := pack (x.C.code z) % 2 ^ 2048) (a := 76) (m := 1)
      exact o ⟨l, show (x.C.code (.h (.description q))).length < _ by rw [e, a.2.2]; omega⟩
    rw [← e, sort_code h o] at s
    exact n fun y => s ▸ ⟨nofun, nofun⟩
  have b : back θ z = z := by unfold back; split; exacts [absurd (fun _ => ⟨nofun, nofun⟩) n, rfl]
  rw [b]; exact Shake.moveString_off d
end Rime.Counted.Strings
