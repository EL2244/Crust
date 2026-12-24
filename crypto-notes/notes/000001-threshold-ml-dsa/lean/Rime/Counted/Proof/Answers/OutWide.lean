import Rime.Counted.Proof.Answers.Out
open Cost Rime.Counted.Strings Rime.Encoding Rime.Whole
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 7000
set_option maxRecDepth 4000
namespace Rime.Counted.Answers
open Classical Cost.Val Function Common Rime.Keygen
open Rime
open Common (Bytes Out Prog)
open Rime.Encoding (le16 le64 bytes_length le64_length)
variable {x : Caps} {F : (p : Piece) → p.Ans x.L} {up sis : Bool} {s : Seen x} {y : Bytes}

theorem pb_join (c o : B x.L) {k : ℕ} (h : k ≤ x.L) : pb o % 2 ^ (8 * k) + hiV (pb c) (8 * k) = pb (join k o c) := by
  rw [← join_eq, pb_bytesAt]
  simpa [lowV, highV] using join_top (σ := fun _ => 1) (x := pb o) (pb_top c) [(0, 8 * k)] (by simpa using h)
theorem head_pack (o : B x.L) (h : 64 ≤ x.L) : pb o % 2 ^ 512 + 2 ^ 512 = pack (Stream.cut (Whole.stream o) 0 64).bytes := by
  rw [pb_def, cut_eq o h, pb_eq (bytesAt 64 _), body_bytesAt]
variable (r : x.ρ ∈ Rime.rows) {σ : ℕ → ℕ} {o : B x.L} {T : ℕ}
  (O : Obeys (parted s.d s.gid (pb o % 2 ^ 512) (short (pack y) 6657) T) (tabled s.d s.set) 0 (prog x.ρ.n up sis (pars x)) σ)
  (t : T = if sis ∧ typed x y then 1 else 0)
include r O t
theorem image_facts {V j u} (e : x.C.sort y = .h (.image V j u)) (h : up ∨ σ 31 ≠ 0) : (σ 1 = 0 ∧ σ 2 = 0 ∧ σ 10 = 0 ∧ σ 21 = 0 ∧ σ 22 = 0 ∧ σ 25 = 0 ∧ σ 42 = 0 ∧ σ 38 = 0) ∧
    σ 45 = pb V ∧ slice (σ 0) 144 2 - 1 = j ∧
    outV F up s σ o = bytesAt x.L (altV F up s σ % 2 ^ (8 * (64 + 4416 * (dealtBy j).length)) + hiV (pb o) (8 * (64 + 4416 * (dealtBy j).length))) := by
  obtain ⟨n35, n36, n37⟩ := no_set r O (by rw [e]; nofun) t
  have f := placed_has (by decide) _ _ _ ((is_image r).1 e); have s0 := near r O (cut_facts r).1 f.1
  have n : σ 1 = 0 ∧ σ 2 = 0 ∧ σ 10 = 0 ∧ σ 21 = 0 ∧ σ 22 = 0 ∧ σ 25 = 0 ∧ σ 42 = 0 := by
    simp only [← not_ne_iff (b := 0), f1 r O, f2 r O, f21 r O, f22 r O, f10 r O, f25 r O, f42 r O, Dealt, e]; simp
  have n9 : σ 9 = 0 := not_not.1 fun c => ((e9 O).1 c).2.1 n.2.1
  have n38 := (e38 O).not; have n50 := (e50 O).not
  have j5 : j.val < 5 := j.2.trans_le (row_small r).1
  have pad : padBits (pars x) j = 8 * (64 + 4416 * (dealtBy j).length) := by simp only [padBits, pars, partyOf, dif_pos (show j.val < x.ρ.n from j.2)]; change 512 + 35328 * (dealtBy j).length = _; omega
  have ld (c : σ 31 ≠ 0) : j = x.dl := by obtain ⟨_, _, _, a, -⟩ := (f31 r O).1 c; cases e.symm.trans a; rfl
  refine ⟨by simp_all, by simp [e45 O, n, s0, f, pb_eq], by rw [s0, f.2.2.2.2.1, body_le16 (by omega)]; rfl, ?_⟩
  have all : ∀ c ∈ (spec x.ρ.n up (pars x)).cuts, σ c.1 ≠ 0 → c.2 = 8 * (64 + 4416 * (dealtBy j).length) :=
    (cut_cases r O fun l b => σ l ≠ 0 → b = _).2 ⟨by simp [n37], by simp [n], by simp [n], by simp_all, by simp [n], by
      split_ifs
      · intro i c; obtain ⟨-, _, _, a⟩ := (f26 r O i).1 c; cases e.symm.trans a; exact pad
      · intro c; rw [← ld c, pad]⟩
  cases up
  · have c := h.resolve_left nofun
    exact out_cut r O (l := 31) (by rw [← pad, ld c]; simp [spec, pars]) c all
  · exact out_cut r O (l := 26 + j) (by rw [← pad]; simp [spec]) ((f26 r O j).2 ⟨rfl, V, u, e⟩) all
theorem out_open {z u} (e : x.C.sort y = .h (.image z.1 x.dl u)) (h : s.d.image = some z) (k : s.d.si = some u) : outV F up s σ o = onto (imageBytes x z) o := by
  obtain ⟨n, -, -, out⟩ := image_facts (F := F) r O t e (.inr ((f31 r O).2 ⟨_, u, z, e, h, k⟩))
  rw [out]; refine splice_bytes _ o (image_len z) ?_
  rw [altV, if_neg (by simp [n]), if_neg (by simp [n]), if_pos ((f32 r O).2 ⟨u, z, e, h, k⟩), imageOf, h, Option.map_some, Option.elim_some, ← image_len z, pack_low]
theorem out_image {V z u} (e : x.C.sort y = .h (.image V x.dl u)) (h : s.d.image = some z) (k : s.d.si = some u) (v : V ≠ z.1) :
    outV F up s σ o = join (64 + 4416 * (dealtBy (G := x.G) x.dl).length) (longAt F (shownKey 8 V x.dl [])) o := by
  have y31 := (f31 r O).2 ⟨_, u, z, e, h, k⟩
  obtain ⟨n, a, b, out⟩ := image_facts (F := F) r O t e (.inr y31)
  have n32 : σ 32 = 0 := not_not.1 fun c => by obtain ⟨_, _, p, q, -⟩ := (f32 r O).1 c; cases h.symm.trans q; cases e.symm.trans p; exact v rfl
  have n40 : σ 40 = 0 := not_not.1 fun c => ((e40 O).1 c).elim (fun c => y31 ((f33 r O).1 c).2.2) (· n.2.2.2.2.2.1)
  have y41 := (e41 O).2 (.inr (.inr (.inr (.inr (.inl y31)))))
  rw [out, ← join_eq, altV, key_eq (t := 8) (b := []) (by simp [e44 O, y31, n]) a (by simpa [e46 O, n, y31] using b) (by simp [e47 O, n, n40]; rfl)]
  simp [n, n32, n40, y41]
theorem out_pad {V j u} (v : up) (e : x.C.sort y = .h (.image V j u)) (h : ¬ (j = x.dl ∧ s.d.image ≠ none ∧ s.d.si = some u)) :
    outV F up s σ o = join (64 + 4416 * (dealtBy j).length) (join 64 o (longAt F (shownKey 7 V j (Stream.cut (Whole.stream o) 0 64).bytes))) o := by
  have l := (long_facts r).1
  have n31 : σ 31 = 0 := not_not.1 fun c => by obtain ⟨_, _, _, p, q, a⟩ := (f31 r O).1 c; cases e.symm.trans p; exact h ⟨rfl, by simp [q], a⟩
  have n32 : σ 32 = 0 := not_not.1 fun c => ((e32 O).1 c).1 n31
  obtain ⟨n, a, b, out⟩ := image_facts (F := F) r O t e (.inl v)
  have y33 := (f33 r O).2 ⟨v, ⟨V, j, u, e⟩, n31⟩; have y40 := (e40 O).2 (.inl y33)
  have y41 := (e41 O).2 (.inr (.inr (.inr (.inr (.inr y40)))))
  rw [out, ← join_eq, altV, key_eq (t := 7) (by simp [e44 O, y33, n31, n]) a (by simpa [e46 O, n, y40] using b)
    (by rw [← head_pack o (by omega)]; simp [e47 O, n, y40, e43 O, parted]), ← pb_join _ _ (show 64 ≤ _ by omega)]
  simp [n, n32, y40, y41, e43 O, parted]
theorem cm_facts {g i u} (v : up) (e : x.C.sort y = .s (.commit g i u)) : (σ 1 = 0 ∧ σ 2 = 0 ∧ σ 10 = 0 ∧ σ 21 = 0 ∧ σ 22 = 0 ∧ σ 31 = 0 ∧ σ 32 = 0 ∧ σ 33 = 0 ∧ σ 38 = 0) ∧
    σ 25 ≠ 0 ∧ σ 45 = pb g ∧ slice (σ 0) 144 2 - 1 = i ∧ cellOf s (σ 48) (σ 49) = (s.gid.elim 0 fun g =>
      (s.cells ((g, i), u)).elim 0 fun a => 2 * pack (packMasked (W := x.W) (.commit g i u) a) + 1) ∧
    outV F up s σ o = bytesAt x.L (altV F up s σ % 2 ^ (8 * (64 + 192 * bits 1 * x.ρ.K)) + hiV (pb o) (8 * (64 + 192 * bits 1 * x.ρ.K))) := by
  obtain ⟨n35, n36, n37⟩ := no_set r O (by rw [e]; nofun) t
  have f := placed_has (by decide) _ _ _ ((is_cm r).1 e); have s0 := near r O (cut_facts r).1 f.1
  have n : σ 1 = 0 ∧ σ 2 = 0 ∧ σ 10 = 0 ∧ σ 21 = 0 ∧ σ 22 = 0 ∧ σ 31 = 0 ∧ σ 32 = 0 ∧ σ 33 = 0 ∧ ∀ j : Party x.G, σ (26 + j) = 0 := by
    simp only [← not_ne_iff (b := 0), f1 r O, f2 r O, f21 r O, f22 r O, f10 r O, f31 r O, f32 r O, f33 r O, f26 r O, Dealt, e]; simp
  have n9 : σ 9 = 0 := not_not.1 fun c => ((e9 O).1 c).2.1 n.2.1
  have n38 := (e38 O).not; have n50 := (e50 O).not
  have y25 := (f25 r O).2 ⟨v, g, i, u, e⟩
  have b : slice (σ 0) 144 2 - 1 = i := by have := i.2.trans_le (row_small r).1; rw [s0, f.2.2.2.2.1, body_le16 (by omega)]; rfl
  refine ⟨by simp_all, y25, by simp [e45 O, n, s0, f, pb_eq], b, ?_,
    out_cut r O (l := 25) (by simp [spec, pars, cmCut]) y25 ((cut_cases r O fun l b => σ l ≠ 0 → b = _).2 (by simp_all [cmCut]))⟩
  rw [cellOf, e48 O, e49 O, if_pos v, if_pos v, b, s0, f.2.2.2.2.2.2, Nat.mod_eq_of_lt (Nat.size_le.1 (pb_size u).le), bytesAt_pb]
  simp only [partyOf, dif_pos i.2]
theorem out_cell {g i u a} (v : up) (e : x.C.sort y = .s (.commit g i u)) (h : s.cells ((g, i), u) = some a) (k : s.gid = some g) :
    outV F up s σ o = onto (packMasked (W := x.W) (.commit g i u) a) o := by
  obtain ⟨n, -, -, -, c, out⟩ := cm_facts (F := F) r O t v e
  have l : (packMasked (W := x.W) (.commit g i u) a).length = 64 + 192 * bits 1 * x.ρ.K := by rw [packMasked, List.length_append, bytes_length, wraps_len]
  rw [k, Option.elim_some, h, Option.elim_some] at c
  rw [out]; refine splice_bytes _ o l ?_
  rw [altV, if_pos ⟨v, (f42 r O).2 ⟨v, g, i, u, e, k⟩, by omega⟩, c, show ∀ n, (2 * n + 1) / 2 = n from fun _ => by omega, ← l, pack_low]
theorem out_cm {g i u} (v : up) (e : x.C.sort y = .s (.commit g i u)) (h : s.cells ((g, i), u) = none) :
    outV F up s σ o = join (64 + 192 * bits 1 * x.ρ.K) (join 64 o (longAt F (shownKey 9 g i (Stream.cut (Whole.stream o) 0 64).bytes))) o := by
  have l := (long_facts r).1
  obtain ⟨n, y25, a, b, c, out⟩ := cm_facts (F := F) r O t v e
  have y40 := (e40 O).2 (.inr y25); have y41 := (e41 O).2 (.inr (.inr (.inr (.inr (.inr y40)))))
  have no : ¬ (up ∧ σ 42 ≠ 0 ∧ cellOf s (σ 48) (σ 49) % 2 ≠ 0) := fun q => by
    obtain ⟨-, _, _, _, p, k⟩ := (f42 r O).1 q.2.1
    cases e.symm.trans p
    rw [c, k, Option.elim_some, h] at q; exact q.2.2 rfl
  rw [out, ← join_eq, altV, if_neg no, key_eq (t := 9) (by simp [e44 O, n]) a (by simpa [e46 O, n, y40] using b)
    (by rw [← head_pack o (by omega)]; simp [e47 O, n, y40, e43 O, parted]), ← pb_join _ _ (show 64 ≤ _ by omega)]
  simp [n, y40, y41, e43 O, parted]
omit t
theorem fips_facts (e : x.C.sort y = .f y) : σ 1 = 0 ∧ σ 2 = 0 ∧ σ 9 = 0 ∧ σ 22 = 0 ∧ σ 25 = 0 ∧ σ 31 = 0 ∧ σ 32 = 0 ∧ σ 42 = 0 ∧ σ 50 = 0 ∧ ∀ j : Party x.G, σ (26 + j) = 0 := by
  have n : σ 1 = 0 ∧ σ 2 = 0 ∧ σ 10 = 0 ∧ σ 21 = 0 ∧ σ 22 = 0 ∧ σ 25 = 0 ∧ σ 31 = 0 ∧ σ 32 = 0 ∧ σ 42 = 0 ∧ ∀ j : Party x.G, σ (26 + j) = 0 := by
    simp only [← not_ne_iff (b := 0), f1 r O, f2 r O, f21 r O, f22 r O, f10 r O, f25 r O, f31 r O, f32 r O, f42 r O, f26 r O, Dealt, e]; simp
  have n9 : σ 9 = 0 := not_not.1 fun c => ((e9 O).1 c).2.1 n.2.1
  have := (e50 O).not; simp_all
theorem fips_cut (e : x.C.sort y = .f y) (h : σ 37 ≠ 0) (a : ℕ) :
    lowV σ a (spec x.ρ.n up (pars x)).cuts + highV σ (pb o) (spec x.ρ.n up (pars x)).cuts = a % 2 ^ (8 * 256) + hiV (pb o) (8 * 256) :=
  cuts_one ⟨(37, 2048), by simp [spec], h⟩ ((cut_cases r O fun l b => σ l ≠ 0 → b = _).2 (by simp [fips_facts r O e]))
theorem out_set {a} (v : up) (e : x.C.sort y = .f y) (l : y.length = 832) (h : s.set y = some a) : σ 36 = 0 ∧ outV F up s σ o = onto (B.bytes a) o := by
  have n := fips_facts r O e
  have c : setOf x s.set y = some (B.bytes a) := by rw [setOf, if_pos e, h]; rfl
  have y35 := (f35 r O).2 ⟨v, l, by simp [c]⟩
  refine ⟨not_not.1 fun q => y35 ((e36 O).1 q).2.2, ?_⟩
  rw [outV, fips_cut r O e ((e37 O).2 (.inl y35))]; refine splice_bytes _ o (bytes_length a) ?_
  rw [altV, if_neg (by simp [n]), if_pos ((e38 O).2 (.inr y35)), e39 O, if_pos v, if_neg (by simp [n]), f34 r O, if_pos ⟨v, l⟩, c, Option.elim_some,
    show ∀ n, (2 * n + 1) / 2 ^ 1 = n from fun _ => by omega, Nat.mod_mod, pb_def, pb_mod (n := 256)]
theorem out_plain (h37 : σ 37 = 0) (h1 : σ 1 = 0) (h10 : σ 10 = 0) (h21 : σ 21 = 0) (h22 : σ 22 = 0) (h25 : σ 25 = 0) (h31 : σ 31 = 0) (h26 : ∀ j : Party x.G, σ (26 + j) = 0) :
    outV F up s σ o = o := by
  have := (e50 O).not
  rw [outV, cuts_none ((cut_cases r O fun l _ => σ l = 0).2 (by simp_all)), bytesAt_pb]
end Rime.Counted.Answers
