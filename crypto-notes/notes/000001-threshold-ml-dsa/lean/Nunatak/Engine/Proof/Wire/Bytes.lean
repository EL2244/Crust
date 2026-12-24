import Nunatak.Engine.Statement.Wire
import Common.Tools.Mean
/-! # Pads and transcripts as bytes -/
noncomputable section
namespace Nunatak.Engine.Wire
open Classical Function Common Nunatak.Protocol
open scoped ENNReal
variable {F : Field₂} {M : EtaMac} {L : ℕ}

/-! ## Pads -/
theorem xor_val (a b : Fin 256) : (a ^^^ b).val = a.val ^^^ b.val := by
  show (a.val ^^^ b.val) % 256 = _
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) a.2 b.2)
theorem xor_xor (a b : Fin 256) : (a ^^^ b) ^^^ b = a := Fin.ext (by rw [xor_val, xor_val, Nat.xor_xor_cancel_right])
theorem xor_xor_left (a b : Fin 256) : a ^^^ (a ^^^ b) = b := Fin.ext (by rw [xor_val, xor_val, Nat.xor_xor_cancel_left])
theorem length_addPad {x : Bytes} (h : x.length ≤ L) (P : Fin L → Fin 256) : (addPad x P).length = x.length := by
  simp [addPad, h]
theorem addPad_addPad {x : Bytes} (h : x.length ≤ L) (P : Fin L → Fin 256) : addPad (addPad x P) P = x := by
  refine List.ext_getElem (by rw [length_addPad (by rwa [length_addPad h]), length_addPad h]) fun i h1 h2 => ?_
  simp [addPad, xor_xor]
/-- Bytes under a uniform pad are uniform. -/
theorem map_addPad {x : Bytes} {n : ℕ} (hn : x.length = n) (h : n ≤ L) :
    (unif (Fin L → Fin 256)).map (addPad x) = (unif (Fin n → Fin 256)).map List.ofFn := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  let e : (Fin n → Fin 256) ≃ (Fin n → Fin 256) :=
    ⟨fun a i => x[i.val]'(hn ▸ i.2) ^^^ a i, fun a i => x[i.val]'(hn ▸ i.2) ^^^ a i,
      fun a => funext fun i => xor_xor_left _ _, fun a => funext fun i => xor_xor_left _ _⟩
  refine ext_mean fun φ => ?_
  rw [mean_map, mean_map, ← mean_unif_congr (Fin.appendEquiv n d), mean_unif_prod, ← mean_unif_equiv e]
  refine congrArg _ (funext fun a => ?_)
  rw [← mean_const (unif (Fin d → Fin 256)) (φ _)]
  refine congrArg _ (funext fun b => congrArg φ ?_)
  refine List.ext_getElem (by simp [addPad, hn]) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h2
  simp only [addPad, List.getElem_zipWith, List.getElem_ofFn, e, Equiv.coe_fn_mk, Fin.appendEquiv_apply]
  rw [show (⟨i, _⟩ : Fin (n + d)) = Fin.castAdd d ⟨i, hi⟩ from rfl, Fin.append_left]
  exact xor_xor_left _ _
theorem card_tag : (Fintype.card Tag : ℝ≥0∞) = 2 ^ 256 := by
  have : Fintype.card Tag = 256 ^ 32 := by simp [Tag]
  rw [this, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
theorem card_sid : (Fintype.card Sid : ℝ≥0∞) = 2 ^ 512 := by
  have : Fintype.card Sid = 2 ^ 512 := by simp [Sid, B64]
  rw [this, Nat.cast_pow]; rfl
theorem toIndex_inj {j j' : ℕ} (h : j ≤ 1024) (h' : j' ≤ 1024) (e : toIndex j = toIndex j') : j = j' := by
  have := congrArg Fin.val e; simp only [toIndex] at this; omega

/-! ## Transcripts -/
theorem weave_perm {α : Type} : ∀ a b : List α, (weave a b).Perm (a ++ b)
  | x :: a, y :: b => by
    simp only [weave, List.cons_append]
    exact ((weave_perm a b).cons y).trans (List.perm_middle.symm) |>.cons x
  | [], b => by cases b <;> simp [weave]
  | x :: a, [] => by simp [weave]
variable (C : Code F M L)
theorem bodies_take (p : Plan) (i : Signer) (bs : List (Body F)) (j : ℕ) :
    C.bodies p i (bs.take j) = (C.bodies p i bs).take j := by
  refine List.ext_getElem (by simp [Code.bodies]) fun n h1 h2 => ?_
  have : n < j := by simp [Code.bodies] at h1; omega
  simp [Code.bodies, List.take_take, Nat.min_eq_left this.le]
/-- The count of bytes of a list of bodies. -/
def Code.size (p : Plan) (i : Signer) (bs : List (Body F)) : ℕ := ((C.bodies p i bs).map List.length).sum
theorem size_mono (p : Plan) (i : Signer) {as bs : List (Body F)} (h : as <+: bs) : C.size p i as ≤ C.size p i bs := by
  rw [List.prefix_iff_eq_take.1 h, Code.size, bodies_take, List.map_take]
  exact (List.take_prefix _ _).sublist.sum_le_sum (by simp)
theorem size_take_succ (p : Plan) (i : Signer) (bs : List (Body F)) {j : ℕ} (hj : j < bs.length) :
    C.size p i (bs.take (j + 1)) = C.size p i (bs.take j) + (C.enc p i (placeAfter (bs.take j)) bs[j]).length := by
  have : j < (C.bodies p i bs).length := by simpa [Code.bodies] using hj
  rw [Code.size, Code.size, bodies_take, bodies_take, List.take_add_one, List.getElem?_eq_getElem this]
  simp [Code.bodies]
theorem length_head (gs : Fin 6 → B64) : ((List.ofFn gs).flatMap C.dig).length = 384 := by
  simp [List.length_flatMap, Function.comp_def, C.dig_length]
theorem length_transcript (v : View F) :
    (C.transcript v).length = 384 + (C.size v.plan v.me v.mine + C.size v.plan (1 - v.me) v.theirs) := by
  simp only [Code.transcript, List.length_append, length_head, List.length_flatten, Code.size]
  congr 1
  split
  · rw [((weave_perm _ _).map _).sum_eq]; simp
  · rw [((weave_perm _ _).map _).sum_eq]; simp [add_comm]
theorem flatMap_inj {α β : Type} {f : α → List β} {n : ℕ} (hf : Injective f) (hn : ∀ a, (f a).length = n) :
    ∀ {l l' : List α} {x x' : List β}, l.length = l'.length → l.flatMap f ++ x = l'.flatMap f ++ x' → l = l'
  | [], [], _, _, _, _ => rfl
  | a :: l, a' :: l', x, x', h, e => by
    simp only [List.flatMap_cons, List.append_assoc] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (by rw [hn, hn])
    rw [hf e1, flatMap_inj hf hn (by simpa using h) e2]
/-- Bytes that begin with two transcripts begin with the same digests. -/
theorem gs_of_append {v v' : View F} {x x' : Bytes} (e : C.transcript v ++ x = C.transcript v' ++ x') : v.gs = v'.gs := by
  simp only [Code.transcript, List.append_assoc] at e
  exact List.ofFn_injective (flatMap_inj C.dig_injective C.dig_length (by simp) e)
/-- The two ends of a link that hold the same digests and each other's bodies have one transcript. -/
theorem transcript_mirror {v v' : View F} (hp : v'.plan = v.plan) (hm : v'.me = 1 - v.me) (hg : v'.gs = v.gs)
    (h1 : v'.mine = v.theirs) (h2 : v'.theirs = v.mine) : C.transcript v' = C.transcript v := by
  simp only [Code.transcript, hp, hm, hg, h1, h2, sub_sub_cancel]
  generalize v.me = i
  fin_cases i <;> simp

/-! ## Shapes -/
theorem placeAfter_shape (bs : List (Body F)) : placeAfter (bs.map Body.shape) = placeAfter bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [placeAfter, Prod.mk.injEq, List.map_cons, List.flatMap_cons, List.length_append, List.filterMap_cons] at ih ⊢
    refine ⟨by rw [ih.1]; simp [Body.shape], ?_⟩
    cases h : b.level <;> simp [Body.shape, h, ← ih.2]
theorem hide_last (v : View F) : v.hide.last = v.last.map fun x => (x.1.hide, x.2.shape) := by
  simp only [View.last, View.hide, List.getLast?_map, Option.map_map, Function.comp_def, List.map_dropLast]
end Nunatak.Engine.Wire
