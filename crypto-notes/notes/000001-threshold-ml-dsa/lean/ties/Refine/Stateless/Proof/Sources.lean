import Refine.Stateless.Statement.Sources
import Nunatak.Engine.Proof.Labels.Local
import Mathlib.Data.Nat.Digits.Lemmas
import Fips204.Proof.Keccak
/-! # Inputs apart, and readings of uniform streams -/
noncomputable section
namespace Refine.Stateless.Streamed
open Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function
open Fips204.Keccak
open Refine.Nunatak (Flow Rule nonceOfFlow mask'Rule)
open _root_.Nunatak.Engine.Labels hiding Flow Rule ascii
open scoped ENNReal

/-! ## The inputs -/
theorem leftEncode_eq (x : ℕ) : leftEncode x = .ofNat 256 (max (Nat.digits 256 x).length 1) ::
    ((if x = 0 then [0] else (Nat.digits 256 x).reverse).map (.ofNat 256)) := by
  (rewrite [Fips204.Keccak.leftEncode_fun]; beta_reduce)
  split
  · rename_i h; subst h; simp
  · rename_i h
    have : (Nat.digits 256 x).length ≠ 0 := by simpa [Nat.digits_eq_nil_iff_eq_zero] using h
    simp [max_eq_left (Nat.one_le_iff_ne_zero.2 this)]
theorem tail_length (x : ℕ) : (if x = 0 then [0] else (Nat.digits 256 x).reverse).length = max (Nat.digits 256 x).length 1 := by
  split
  · rename_i h; subst h; simp
  · rename_i h
    have : (Nat.digits 256 x).length ≠ 0 := by simpa [Nat.digits_eq_nil_iff_eq_zero] using h
    simp [max_eq_left (Nat.one_le_iff_ne_zero.2 this)]
theorem tail_value (x : ℕ) : Nat.ofDigits 256 (((if x = 0 then [0] else (Nat.digits 256 x).reverse).map
    (Fin.ofNat 256)).map Fin.val).reverse = x := by
  split
  · rename_i h; subst h; simp
  · rw [List.map_map, ← List.map_reverse, List.reverse_reverse, List.map_congr_left (g := id), List.map_id, Nat.ofDigits_digits]
    intro d hd
    exact Nat.mod_eq_of_lt (Nat.digits_lt_base (by norm_num) hd)
theorem leftEncode_prefix {x y : ℕ} {u v : Bytes} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : leftEncode x ++ u = leftEncode y ++ v) : x = y ∧ u = v := by
  have lx : (Nat.digits 256 x).length ≤ 8 := (Nat.digits_length_le_iff (by norm_num) _).2 (by simpa using hx)
  have ly : (Nat.digits 256 y).length ≤ 8 := (Nat.digits_length_le_iff (by norm_num) _).2 (by simpa using hy)
  rw [leftEncode_eq, leftEncode_eq, List.cons_append, List.cons_append, List.cons.injEq] at h
  have e : max (Nat.digits 256 x).length 1 = max (Nat.digits 256 y).length 1 := by
    have := congrArg Fin.val h.1
    simp only [Fin.ofNat, Nat.mod_eq_of_lt (show max (Nat.digits 256 x).length 1 < 256 by omega),
      Nat.mod_eq_of_lt (show max (Nat.digits 256 y).length 1 < 256 by omega)] at this
    exact this
  obtain ⟨a, b⟩ := List.append_inj h.2 (by rw [List.length_map, List.length_map, tail_length, tail_length, e])
  exact ⟨by rw [← tail_value x, a, tail_value], b⟩
theorem encodeString_prefix {a b u v : Bytes} (ha : a.length < 2 ^ 61) (hb : b.length < 2 ^ 61)
    (h : encodeString a ++ u = encodeString b ++ v) : a = b ∧ u = v := by
  simp only [encodeString, List.append_assoc] at h
  obtain ⟨e, h⟩ := leftEncode_prefix (by omega) (by omega) h
  exact List.append_inj h (by omega)
theorem le_inj {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : le 4 a = le 4 b) : a = b := by
  have := congrArg number h
  rwa [number_le, number_le, Nat.mod_eq_of_lt (by simpa using ha), Nat.mod_eq_of_lt (by simpa using hb)] at this
theorem fin_inj {n : ℕ} (hn : n ≤ 2 ^ 32) {a b : Fin n} (h : le 4 a = le 4 b) : a = b :=
  Fin.ext (le_inj (a.2.trans_le hn) (b.2.trans_le hn) h)
theorem purpose_eq {v v' : ℕ} {p p' x x' : Bytes} (hp : p.length < 2 ^ 61) (hp' : p'.length < 2 ^ 61)
    (h : framed v p x = framed v' p' x') : p = p' ∧ encodeString x = encodeString x' := by
  simp only [framed, List.append_assoc] at h
  exact encodeString_prefix hp hp' (List.append_inj h (by simp)).2
theorem input_eq {x x' : Bytes} (hx : x.length < 2 ^ 61) (hx' : x'.length < 2 ^ 61) (h : encodeString x = encodeString x') : x = x' :=
  (encodeString_prefix (u := []) (v := []) hx hx' (by simpa using h)).1
theorem place_inj {p p' : Poly} (h : le 4 (place p) = le 4 (place p')) : p = p' := by
  have b (p : Poly) : place p < 2 ^ 32 := by rcases p with p | p <;> simp only [place] <;> omega
  have := le_inj (b p) (b p') h
  rcases p with p | p <;> rcases p' with p' | p' <;> simp only [place] at this <;> first | omega | (congr 1; omega)
theorem code_length (i : Item) (p : Poly) : (itemCode i p).length ≤ 12 := by unfold itemCode; split <;> simp
theorem apart (d v) (x y : Source) (hd : d.length = 64) (h : x.input d v = y.input d v) : x.cell = y.cell := by
  cases x <;> cases y <;> obtain ⟨e, h⟩ := purpose_eq (by decide) (by decide) h <;> try exact absurd e (by decide)
  · have := input_eq (by simp [hd]) (by simp [hd]) h
    obtain ⟨a, b⟩ := List.append_inj' this (by simp)
    rw [List.ofFn_injective (List.append_cancel_left a), fin_inj (by norm_num) b]
  · have := input_eq (by simp [hd]) (by simp [hd]) h
    obtain ⟨a, c⟩ := List.append_inj' this (by simp)
    obtain ⟨a, b⟩ := List.append_inj' a (by simp)
    rw [List.ofFn_injective (List.append_cancel_left a), Prod.ext (fin_inj (by norm_num) b) (fin_inj (by norm_num) c)]
  · have := input_eq (by simp [hd]) (by simp [hd]) h
    rw [fin_inj (by norm_num) (List.append_cancel_left this)]
  · rename_i l i p w l' i' p' w' _
    have := code_length i p; have := code_length i' p'
    have := input_eq (by simp [hd, str8]; omega) (by simp [hd, str8]; omega) h
    obtain ⟨a, c⟩ := List.append_inj' this (by simp)
    obtain ⟨a, b⟩ := List.append_inj' a (by simp)
    obtain rfl := place_inj b
    obtain ⟨a, s⟩ := List.append_inj a (by simp)
    have s := (List.append_inj s (by simp)).2
    have : maskAt i p = maskAt i' p := by
      unfold itemCode at s
      unfold maskAt
      split_ifs at s ⊢
      · rw [fin_inj (by norm_num) (List.append_cancel_left s)]
      · obtain ⟨s, t⟩ := List.append_inj' s (by simp)
        exact Prod.ext (fin_inj (by norm_num) (List.append_cancel_left s)) (fin_inj (by norm_num) t)
    simp only [Source.cell, List.ofFn_injective (List.append_cancel_left a), fin_inj (by norm_num) c, this]
theorem others (d v) (x : Source) (y) (p) (hp : p ∈ ["adder", "eta-mac", "proof-v1", "proof-v2", "proof-salt", "pad", "dealing"]) :
    x.input d v ≠ framed 1 (ascii p) y := fun h => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases x <;>
    exact absurd (purpose_eq (by decide) (by decide) h).1 (by decide)

/-! ## The readings -/
theorem refused_eq (R : Rule) (f : Flow) (i : ℕ) :
    (⟨R.width, fun f i => R.value f i < R.bound⟩ : _root_.Nunatak.Engine.Labels.Rule).refused f i = R.refused f i := by
  unfold _root_.Nunatak.Engine.Labels.Rule.refused Refine.Nunatak.Rule.refused
  split <;> rename_i h
  exacts [by rw [dif_pos (show R.Finds f i from h)]; congr, by rw [dif_neg (show ¬ R.Finds f i from h)]]
theorem place_eq (R : Rule) (f : Flow) (i n : ℕ) :
    (⟨R.width, fun f i => R.value f i < R.bound⟩ : _root_.Nunatak.Engine.Labels.Rule).place f i n = R.place f i n := by
  unfold _root_.Nunatak.Engine.Labels.Rule.place Refine.Nunatak.Rule.place; simp only [refused_eq]
theorem kept_eq (R : Rule) (f : Flow) (i n : ℕ) :
    R.value f ((⟨R.width, fun f i => R.value f i < R.bound⟩ : _root_.Nunatak.Engine.Labels.Rule).spot f i n) = R.kept f i n := by
  unfold _root_.Nunatak.Engine.Labels.Rule.spot Refine.Nunatak.Rule.kept; rw [place_eq, refused_eq]
theorem residue_eq (f : Flow) (n : ℕ) : residue f n = (Rule.modq.kept f 0 n : ℕ) := congrArg Nat.cast (kept_eq .modq f 0 n)
theorem nonceOf_eq (f : Flow) : nonceOf f = nonceOfFlow f := funext fun c =>
  congrArg₂ (fun a b : ℕ => ((8 * a + (f (b + c.val)).val % 8 : ℕ) : ZMod (8 * q))) (kept_eq .modq f 0 c) (place_eq .modq f 0 1280)
/-- The attempt piece, on the rules of the three-party model. -/
def attemptAt (f : Flow) : AttemptPiece :=
  let i := (below 252 255).place f 0 1280
  (fun j => .ofNat _ (masked 255 f ((below 252 255).spot f 0 j)), fun k => .ofNat _ (masked 31 f ((below 18 31).spot f i k)),
    fun k => .ofNat _ (f ((below 18 31).place f i 1536 + k)))
theorem attemptAt_eq (f : Flow) : attemptAt f = attemptOfFlow f := by
  have p : (below 252 255).place f 0 1280 = maskRule.place f 0 1280 := place_eq maskRule f 0 1280
  unfold attemptAt attemptOfFlow
  rw [p]
  exact Prod.ext (funext fun c => congrArg (Fin.ofNat _) (kept_eq maskRule f 0 c))
    (Prod.ext (funext fun c => congrArg (Fin.ofNat _) (kept_eq mask'Rule f _ c))
      (funext fun c => congrArg (fun x => Fin.ofNat 16 (f (x + c.val)).val) (place_eq mask'Rule f _ 1536)))
theorem near_attemptAt : Near (fun (x : Fin (2 * tries 1280 + 2 * tries 1536 + 1536) → Fin 256) y =>
    ((below 252 255).Fits (ext x) 0 1280 ∧ (below 18 31).Fits (ext x) ((below 252 255).place (ext x) 0 1280) 1536) ∧
      attemptAt (ext x) = y) (2 * Rd.eps) := by
  have g := (((Rd.gives_take (fair_keepB 252 8 256 (by norm_num) (by norm_num) (by norm_num)) 1280).both
    (Rd.gives_take (fair_keepB 18 5 2048 (by norm_num) (by norm_num) (by norm_num)) 1536)).both (Rd.gives_sure 1536)).near
    (Rd.depth_both (Rd.depth_both (Rd.depth_take _ _) (Rd.depth_take _ _)) (Rd.depth_sure _))
    (R := fun f u => ((below 252 255).Fits f 0 1280 ∧ (below 18 31).Fits f ((below 252 255).place f 0 1280) 1536) ∧
      attemptAt f = (u.1.1, u.1.2, fun k => Fin.ofNat 16 (u.2 k).val)) fun f u j r => by
      obtain ⟨k, r12, r3⟩ := Rd.run_both r
      obtain ⟨k', r1, r2⟩ := Rd.run_both r12
      obtain ⟨a, b, c⟩ := run_B r1
      rw [b] at r2
      obtain ⟨a', b', c'⟩ := run_B r2
      refine ⟨⟨a, a'⟩, Prod.ext (funext c) (Prod.ext (funext c') ?_)⟩
      rw [(Rd.run_sure r3).1, b']; rfl
  have p := near_pull (near_prod (push_id (α := (Fin 1280 → Fin 252) × (Fin 1536 → Fin 18))).near
    (near_each (ι := Fin 1536) (push_mod 16 16 rfl))) (push_equiv (Equiv.prodAssoc _ _ _).symm)
  refine (near_trans g p).mono (fun x y ⟨u, r, r'⟩ => ⟨r.1, r.2.trans ?_⟩) le_rfl (by simp [two_mul])
  obtain ⟨y1, y2, y3⟩ := y
  obtain ⟨r1, r2⟩ := r'
  simp only [Equiv.prodAssoc_symm_apply, id] at r1 r2
  rw [← r1, r2]
theorem same_attemptAt {f f' : Flow} (s : Same (2 * tries 1280 + 2 * tries 1536 + 1536) f f') (h : (below 252 255).Fits f 0 1280)
    (h' : (below 18 31).Fits f ((below 252 255).place f 0 1280) 1536) : attemptAt f = attemptAt f' := by
  have c : (below 252 255).place f 0 1280 ≤ 2 * tries 1280 := by simpa [below] using h.2
  have c' : (below 18 31).place f ((below 252 255).place f 0 1280) 1536 ≤ (below 252 255).place f 0 1280 + 2 * tries 1536 := h'.2
  obtain ⟨a, b⟩ := h.same (loc_below _ _) s (by show 0 + 2 * _ ≤ _; omega)
  obtain ⟨a', b'⟩ := h'.same (loc_below _ _) s (by show _ + 2 * _ ≤ _; omega)
  unfold attemptAt
  dsimp only
  rw [a, a']
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_)) <;> dsimp only
  · rw [(b j j.isLt).1, s.masked _ (b j j.isLt).2]
  · rw [(b' j j.isLt).1, s.masked _ (b' j j.isLt).2]
  · rw [s _ (by have := j.isLt; omega)]

theorem pr_sample {α : Type} (p : PMF α) (E : α → Prop) : Env.closed.Pr (E <$> sample p) = (mean p fun a => ind (E a)).toReal := by
  rw [Env.Pr, Env.law_map, Env.law_sample, ← mean_ind_true, mean_map]
theorem even_of {β : Type} [Fintype β] [Nonempty β] {L : ℕ} {read : Flow → β} {Ok : Flow → Prop}
    (h : Near (fun (x : Fin L → Fin 256) y => Ok (ext x) ∧ read (ext x) = y) (2 * Rd.eps))
    (loc : ∀ f f', Same L f f' → Ok f → read f = read f') : Even L read := fun rest E => by
  have := h (fun x => ind (E (read fun i => if h : i < L then x ⟨i, h⟩ else rest x i))) (fun y => ind (E y)) (fun _ => ind_le_one _)
    fun x y r => by rw [← r.2, loc _ (fun i => if h : i < L then x ⟨i, h⟩ else rest x i) (fun i hi => by simp only [ext, dif_pos hi]) r.1]
  rw [pr_sample, pr_sample, unif_eq_U, unif_eq_U]
  have top : mean (U β) (fun y => ind (E y)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => ind_le_one _)
  have e : (2 * Rd.eps).toReal = 1 / 2 ^ 319 := by
    rw [Rd.eps, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, pow_succ']
    simp
  have ne : 2 * Rd.eps ≠ ⊤ := ENNReal.mul_ne_top (by simp) (by simp [Rd.eps])
  rw [← e, ← ENNReal.toReal_add top ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨top, ne⟩) (by simpa using this)
theorem eps_le : Rd.eps ≤ 2 * Rd.eps := by rw [two_mul]; exact le_self_add
/-- Values below q at distinct numbers. -/
theorem even_residues {β ι : Type} [Fintype β] [Nonempty β] [Finite ι] {n : ℕ} {read : Flow → β} (u : ι → Fin n) (hu : Injective u)
    (e : (ι → Fq) ≃ β) (h : ∀ f, read f = e fun j => residue f (u j)) : Even (3 * tries n) read := by
  have sg : Seg n (Set.Ico 0 n) (fun (f : ℕ → Fq) (v : Fin n → Fq) => v = fun j => f (0 + j.val)) 0 :=
    (seg_run (L := n) 0 n (by omega)).mono (by simp) le_rfl
  have := near_residues (sg.push ((push_comp hu).comp (push_equiv e)))
  refine even_of (Ok := fun f => belowQ.Fits f 0 n) (this.mono (fun x y r => ⟨r.1, ?_⟩) le_rfl eps_le) fun f f' s k => ?_
  · rw [h, r.2]; simp only [comp, zero_add]; rfl
  · rw [h, h]; exact congrArg e (funext fun j => s.residue k (u j).2)
theorem place_lt (p : Poly) : place p < 11 := by rcases p with p | p <;> simp only [place] <;> omega
theorem place_ext {p p' : Poly} (h : place p = place p') : p = p' := place_inj (by rw [h])
/-- The numbers of the values of a lasting key. -/
def spots : (Poly × Fin 9 × Fin 256) ⊕ (Poly × Fin 256 × Fin 9) → Fin 50688
  | .inl x => ⟨2816 * x.2.1 + 256 * place x.1 + x.2.2, by have := place_lt x.1; omega⟩
  | .inr x => ⟨25344 + 9 * (256 * place x.1 + x.2.1) + x.2.2, by have := place_lt x.1; omega⟩
theorem spots_inj : Injective spots := by
  rintro (⟨p, a, b⟩ | ⟨p, a, b⟩) (⟨p', a', b'⟩ | ⟨p', a', b'⟩) h <;> simp only [spots, Fin.mk.injEq] at h <;>
    have := place_lt p <;> have := place_lt p'
  · rw [place_ext (p := p) (p' := p') (by omega), show a = a' by omega, show b = b' by omega]
  · omega
  · omega
  · rw [place_ext (p := p) (p' := p') (by omega), show a = a' by omega, show b = b' by omega]

theorem sources : Refine.Stateless.Sources where
  reads _ _ _ _ _ _ _ := ⟨rfl, rfl, rfl, rfl⟩
  apart := apart
  others := others
  even := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact even_of (Ok := fun f => belowQ.Fits f 0 1280) (near_nonce.mono (fun x y r => ⟨r.1, (nonceOf_eq _).symm.trans r.2⟩) le_rfl eps_le) fun f f' s k => by
        rw [← nonceOf_eq, ← nonceOf_eq, s.nonceOf k]
    · exact even_of (Ok := fun f => (below 252 255).Fits f 0 1280 ∧ (below 18 31).Fits f ((below 252 255).place f 0 1280) 1536)
        (near_attemptAt.mono (fun x y r => ⟨r.1, (attemptAt_eq _).symm.trans r.2⟩) le_rfl le_rfl) fun f f' s k => by
        rw [← attemptAt_eq, ← attemptAt_eq, same_attemptAt s k.1 k.2]
    · show Even (3 * tries 50688) _
      exact even_residues spots spots_inj ⟨fun w => (fun p r j => w (.inl (p, r, j)), fun p j r => w (.inr (p, j, r))),
        fun y => Sum.elim (fun x => y.1 x.1 x.2.1 x.2.2) fun x => y.2 x.1 x.2.1 x.2.2, fun w => funext fun x => by cases x <;> rfl,
        fun _ => rfl⟩ fun f => by simp only [residue_eq]; rfl
    · exact even_residues (n := 9) id injective_id (.refl _) fun f => by simp only [residue_eq]; rfl

end Refine.Stateless.Streamed
