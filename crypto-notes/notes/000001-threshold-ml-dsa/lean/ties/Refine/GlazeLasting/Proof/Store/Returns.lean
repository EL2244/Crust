import Refine.GlazeLasting.Proof.Store.Write
/-! # A written store loads -/
noncomputable section
namespace Refine.GlazeLasting.Store
open Rust Classical
open Common (Bytes)
open Trees (Prover Verifier)
open GlazeJoined (cut)

theorem digit_at {b : ℕ} : ∀ (l : List ℕ), (∀ x ∈ l, x < b) → ∀ i (h : i < l.length), Nat.ofDigits b l / b ^ i % b = l[i]
  | x :: l, hl, 0, _ => by simp [Nat.ofDigits_cons, Nat.mod_eq_of_lt (hl x (by simp))]
  | x :: l, hl, i + 1, h => by
    have := hl x (by simp)
    rw [Nat.ofDigits_cons, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt this, Nat.zero_add,
      digit_at l (fun y m => hl y (by simp [m])) i (by simpa using h)]; rfl
theorem unpack_pack {v : List ZQ} {n} (h : v.length = n) : unpackZ n (packZ v) = some v := by
  have small : ∀ x ∈ v.map ZMod.val, x < 2 ^ 132 := fun x m => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 m; have := (val_lt y).trans_eq Q_eq; omega
  have lt : Nat.ofDigits (2 ^ 132) (v.map ZMod.val) < 2 ^ (132 * n) := by
    have := Nat.ofDigits_lt_base_pow_length (b := 2 ^ 132) (by norm_num) small
    rwa [List.length_map, h, ← pow_mul] at this
  have num : number (packZ v) = Nat.ofDigits (2 ^ 132) (v.map ZMod.val) := by
    rw [packZ, number_le, h]
    refine Nat.mod_eq_of_lt (lt.trans_le ?_)
    rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have words : wordsZ n (packZ v) = v.map ZMod.val := List.ext_getElem (by simp [wordsZ, h]) fun i h1 h2 => by
    simp only [wordsZ, List.getElem_map, List.getElem_range, num, pow_mul]
    rw [digit_at _ small i h2, List.getElem_map]
  rw [unpackZ, words, if_pos ⟨by rw [packZ_length, h], num ▸ lt, fun y m => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 m; exact val_lt y⟩]
  simp [Function.comp_def]
theorem listed_get {T : List Cols} {n r} (h : T.length = n) (hr : r < T.length) (c : Fin 31) : (listed T)[n * c.val + r]! = T[r] c := by
  have := c.isLt
  rw [listed, List.flatMap_def, mul_comm, flat_get (n := n) _ _ _ (by simp [h]) (by simpa using this) (by omega),
    getElem!_pos (List.map _ _) _ (by simpa using this), List.getElem_map, getElem!_pos (List.map _ _) _ (by simpa using hr), List.getElem_map]
  simp
theorem tabled_listed {T : List Cols} (h : T.length = 683) : tabled (listed T) = T := by
  refine List.ext_getElem? fun r => ?_
  rw [tabled, List.getElem?_map]
  by_cases hr : r < 683
  · rw [List.getElem?_range hr, List.getElem?_eq_getElem (h ▸ hr), Option.map_some]
    exact congrArg some (funext (listed_get h _))
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega), List.getElem?_eq_none (by omega)]; rfl
theorem piece {α} {w} (f : α → Bytes) : ∀ (l : List α), (∀ x ∈ l, (f x).length = w) → ∀ k (h : k < l.length) (rest : Bytes), ((l.flatMap f ++ rest).drop (w * k)).take w = f l[k]
  | x :: l, hl, 0, _, _ => by simp [← hl x (by simp)]
  | x :: l, hl, k + 1, h, rest => by
    rw [List.flatMap_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (hl x (by simp)),
      piece f l (fun y m => hl y (by simp [m])) k (by simpa using h)]; rfl
theorem flat_len {α} {w} (f : α → Bytes) : ∀ (l : List α), (∀ x ∈ l, (f x).length = w) → (l.flatMap f).length = w * l.length
  | [], _ => rfl
  | x :: l, hl => by rw [List.flatMap_cons, List.length_append, hl x (by simp), flat_len f l fun y m => hl y (by simp [m]), List.length_cons]; ring
theorem after (a b : Bytes) {n} (h : a.length = n) (k) : (a ++ b).drop (n + k) = b.drop k := by rw [← List.drop_drop, List.drop_left' h]
structure Sized (p : Prover) (v : Verifier) : Prop where
  (prover : p.depth = 11 ∧ p.tags.length = 683 ∧ p.roots.length = 992)
  (verifier : v.depth = 11 ∧ v.keys.length = 683 ∧ v.paths.length = 10912 ∧ v.digits.length = 31 ∧ ∀ x ∈ v.digits, x < 2 ^ 11)
theorem both_length {p v} (h : Sized p v) : (both (p, v)).length = 710676 := by
  obtain ⟨⟨-, a, b⟩, -, c, d, e, -⟩ := h
  simp only [both, List.length_append, packZ_length, listed_length, a, b, c, d, flat_len (w := 2) (le 2) v.digits (by simp), e]
theorem parts_both {p v sid party j} (h : Sized p v) (np : p.names = Trees.names sid party j 0) (nv : v.names = Trees.names sid j party 0) :
    parts sid party j (both (p, v)) = some (p, v) := by
  obtain ⟨⟨d1, a, b⟩, d2, c, d, e, g⟩ := h
  have l1 : (packZ (listed p.tags)).length = 349355 := by rw [packZ_length, listed_length, a]
  have l2 : (v.digits.flatMap (le 2)).length = 62 := by rw [flat_len (w := 2) (le 2) v.digits (by simp), e]
  have dg : (cut 2 31 (v.digits.flatMap (le 2) ++ (v.paths ++ packZ (listed v.keys)))).map number = v.digits :=
    List.ext_getElem (by simp [cut, e]) fun i h1 h2 => by
      simp only [cut, List.getElem_map, List.getElem_range]
      have := g _ (List.getElem_mem h2)
      rw [piece (le 2) _ (by simp) i h2, number_le, Nat.mod_eq_of_lt (by omega)]
  simp only [parts, both, List.append_assoc]
  rw [List.drop_left' b, List.take_left' l1, List.take_left' b, unpack_pack (by rw [listed_length, a]),
    show 361321 = 992 + (349355 + (62 + 10912)) from rfl, after _ _ b, after _ _ l1, after _ _ l2, List.drop_left' d, unpack_pack (by rw [listed_length, c]),
    show 350347 = 992 + 349355 from rfl, after _ _ b, List.drop_left' l1, dg, show 350409 = 992 + (349355 + 62) from rfl, after _ _ b, after _ _ l1,
    List.drop_left' l2, List.take_left' d]
  simp only [Option.bind_eq_bind, Option.bind_some, guard, Option.pure_def, tabled_listed a, tabled_listed c, ← np, ← nv]
  rw [if_pos g, Option.bind_some]
  obtain ⟨_, _, _, _⟩ := p; obtain ⟨_, _, _, _, _⟩ := v
  cases d1; cases d2; rfl
theorem mapM_some {α} (P : ℕ → Option α) : ∀ Z : List α, (∀ k (h : k < Z.length), P k = some Z[k]) → (List.range Z.length).mapM P = some Z := fun Z => by
  induction Z using List.reverseRecOn with
  | nil => simp
  | append_singleton Z x ih =>
    intro h
    rw [List.length_append, List.length_singleton, mapM_succ, ih fun k hk => by rw [h k (by simp; omega), List.getElem_append_left hk], h _ (by simp)]
    simp
theorem returns : Returns := by
  rintro O σ μ fresh ⟨fine, ⟨s1, s2, s3⟩, ⟨m1, m2, m3, m4, m5⟩, hp, hv⟩ m hm
  obtain ⟨p1, p2⟩ := fine.partners
  set Z := σ.provers.zip σ.verifiers with hZ
  have lz : Z.length = σ.n - 1 := by simp [hZ, p1, p2]
  have each k (h : k < Z.length) : Sized Z[k].1 Z[k].2 ∧ Z[k].1.names = Trees.names σ.sid σ.party (partner σ.party k) 0 ∧
      Z[k].2.names = Trees.names σ.sid (partner σ.party k) σ.party 0 := by
    simp only [hZ, List.getElem_zip]
    have a := hp k _ (List.getElem?_eq_getElem (by omega)); have b := hv k _ (List.getElem?_eq_getElem (by omega))
    have c := fine.provers _ (List.getElem_mem (show k < _ by omega)); have d := fine.verifiers _ (List.getElem_mem (show k < _ by omega))
    exact ⟨⟨⟨c.1, c.2, a.2⟩, d.1, d.2, b.2⟩, a.1, b.1⟩
  have lb : ∀ x ∈ Z, (both x).length = 710676 := fun x m => by obtain ⟨k, h, rfl⟩ := List.getElem_of_mem m; exact both_length (each k h).1
  have lo : (owner σ.key σ.party σ.T σ.n).length = 70 := by simp [owner, s1]
  have ls : (packZ σ.share).length = 2365440 := by rw [packZ_length, fine.share]
  set body := owner σ.key σ.party σ.T σ.n ++ σ.name ++ σ.sid ++ packZ σ.share ++ Z.flatMap both with hb
  have lbody : body.length = size σ.n - 32 := by simp only [hb, List.length_append, lo, s2, s3, ls, flat_len both Z lb, lz, size]; omega
  have lw : (body ++ tag σ.own "glaze-lasting/store" body).length = size σ.n := by rw [List.length_append, lbody, tag_length, size]; omega
  have rd : read μ σ.write = .ok σ := by
    rw [show σ.write = body ++ tag σ.own "glaze-lasting/store" body from rfl]
    simp only [read, need_then, ← m1, ← m3, ← m4, ← m5]
    simp only [← m2]
    rw [if_pos (by rw [lw, size]; omega), if_pos (by rw [hb]; simp only [List.append_assoc]; exact List.take_left' lo), if_pos lw,
      if_pos (by rw [List.take_left' lbody, List.drop_left' lbody])]
    generalize tag σ.own "glaze-lasting/store" body = t
    simp only [hb, List.append_assoc]
    have e1 : ((owner σ.key σ.party σ.T σ.n ++ (σ.name ++ (σ.sid ++ (packZ σ.share ++ (Z.flatMap both ++ t))))).drop 134).take 64 = σ.sid := by
      rw [show 134 = 70 + 64 from rfl, after _ _ lo, List.drop_left' s2, List.take_left' s3]
    rw [e1, show 198 = 70 + (64 + 64) from rfl, after _ _ lo, after _ _ s2, List.drop_left' s3, List.take_left' ls, unpack_pack fine.share, List.drop_left' lo,
      List.take_left' s2, ← lz, mapM_some _ Z fun k h => by
        rw [show 2365638 + 710676 * k = 70 + (64 + (64 + (2365440 + 710676 * k))) by omega, after _ _ lo, after _ _ s2, after _ _ s3, after _ _ ls, piece both Z lb k h]
        exact parts_both (each k h).1 (each k h).2.1 (each k h).2.2]
    simp only [hZ, List.map_fst_zip (p1.trans p2.symm).le, List.map_snd_zip (p2.trans p1.symm).le]
    rfl
  have z : number ((σ.record m).take 4) = m := by rw [record, List.take_left' (le_length 4 m), number_le, Nat.mod_eq_of_lt (by omega)]
  rw [Loaded.of, rd]
  show need _ _ >>= _ = _
  rw [need_then, z, if_pos rfl]; rfl
end Refine.GlazeLasting.Store
