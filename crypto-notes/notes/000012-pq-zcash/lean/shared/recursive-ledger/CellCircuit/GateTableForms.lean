import CellCircuit.PlaneLayerSoundness
/-! The forms of the gate tables by position; they are additive, and layer l reads only words below 194 and the wires U l below position 3584. -/
namespace BlockPlanes
open BlakeCompression Bits
/-- form k (A, B, C) of layer l at code position p -/
def tab (z : Nat → BitVec 64) (U : Nat → Nat → Bool) (l p : Nat) : ABC := let q := p / 16; let n := 2 * (7 - p % 8) + p % 16 / 8; let g := 4 * (q / 16) + 2 * (q % 2) + n / 8
  if q < 224 then (if q % 16 / 2 < 7 then gate z U (stp z U g (st z U g)) g (q % 16 / 2) (4 * (n % 8) + l) else (false, false, false))
  else if q < 248 then chk z (st z U 56) (q - 224) (4 * n + l) else (false, false, false)
def ABC.k (t : ABC) (k : Nat) : Bool := if k = 0 then t.1 else if k = 1 then t.2.1 else t.2.2
variable {z z' z'' : Nat → BitVec 64} {U U' U'' : Nat → Nat → Bool} {l : Nat}
theorem pos_lt {n a j} (h : n < 56) (ha : a < 7) (hj : j < 8) : pos n a j < 3584 := by unfold pos PP; omega
theorem PP_dec (q) {n} (h : n < 16) : PP q n / 16 = q ∧ 2 * (7 - PP q n % 8) + PP q n % 16 / 8 = n := by
  have := (by decide : ∀ n < 16, 7 - n / 2 + 8 * (n % 2) < 16 ∧ 2 * (7 - (7 - n / 2 + 8 * (n % 2)) % 8) + (7 - n / 2 + 8 * (n % 2)) / 8 = n) n h
  unfold PP; generalize 7 - n / 2 + 8 * (n % 2) = r at *
  rw [show (r + 16 * q) % 8 = r % 8 by omega, show (r + 16 * q) % 16 = r by omega]; omega
theorem tab_gate {n a i} (h : n < 56) (ha : a < 7) (hi : i < 32) : tab z U (i % 4) (pos n a (i / 4)) = gate z U (stp z U n (st z U n)) n a i := by
  have e : pos n a (i / 4) / 16 = n % 4 / 2 + 2 * a + 16 * (n / 4) ∧ 2 * (7 - pos n a (i / 4) % 8) + pos n a (i / 4) % 16 / 8 = 8 * (n % 2) + i / 4 := PP_dec _ (by omega)
  simp only [tab, e]; rw [if_pos (by omega), if_pos (by omega)]; congr <;> omega
theorem tab_chk {c b} (h : c < 24) (hb : b < 64) : tab z U (b % 4) (PP (224 + c) (b / 4)) = chk z (st z U 56) c b := by
  have e : PP (224 + c) (b / 4) / 16 = 224 + c ∧ 2 * (7 - PP (224 + c) (b / 4) % 8) + PP (224 + c) (b / 4) % 16 / 8 = b / 4 := PP_dec _ (by omega)
  simp only [tab, e]; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, show 4 * (b / 4) + b % 4 = b by omega]
def X3 (l : Nat) (x y w : W) : Prop := ∀ i < 32, i % 4 = l → w.getLsbD i = (x.getLsbD i ^^ y.getLsbD i)
def L3 (l : Nat) (s t u : List W) : Prop := (s.length = u.length ∧ t.length = u.length) ∧ ∀ j, X3 l (rd s j) (rd t j) (rd u j)
theorem x4 : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide
theorem x6 : (∀ a b c d e f : Bool, (((a ^^ b) ^^ (c ^^ d)) ^^ (e ^^ f)) = (((a ^^ c) ^^ e) ^^ ((b ^^ d) ^^ f))) ∧ ∀ a b c d e f : Bool, ((a ^^ b) ^^ ((c ^^ d) ^^ (e ^^ f))) = ((a ^^ (c ^^ e)) ^^ (b ^^ (d ^^ f))) := by decide
theorem X3.xor {x y w x' y' w'} (a : X3 l x y w) (b : X3 l x' y' w') : X3 l (x ^^^ x') (y ^^^ y') (w ^^^ w') := fun i h e => by simp only [BitVec.getLsbD_xor, a i h e, b i h e, x4]
theorem X3.rot {x y w} (a : X3 l x y w) (r) (h : r < 32 ∧ r % 4 = 0 := by decide) : X3 l (x.rotateRight r) (y.rotateRight r) (w.rotateRight r) := fun i k e => by
  simp only [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt h.1]
  by_cases c : i < 32 - r <;> simp only [c, k, decide_true, decide_false, cond_true, cond_false, Bool.true_and] <;> exact a _ (by omega) (by omega)
theorem X3.zero : X3 l 0 0 0 := fun _ _ _ => by simp
theorem L3.set {s t u x y w} (a : L3 l s t u) (i) (b : X3 l x y w) : L3 l (s.set i x) (t.set i y) (u.set i w) := ⟨by simpa using a.1, fun j => by
  have := a.2 j
  simp only [rd, List.getD_eq_getElem?_getD, List.getElem?_set, a.1] at this ⊢
  split; · split; exacts [b, .zero]
  exact this⟩
theorem L3.nil : L3 l [] [] [] := ⟨⟨rfl, rfl⟩, fun _ => .zero⟩
theorem L3.cons {s t u x y w} (b : X3 l x y w) (a : L3 l s t u) : L3 l (x :: s) (y :: t) (w :: u) := ⟨by simpa using a.1, fun j => j.casesOn b a.2⟩
theorem L3.map {α} {f g h : α → W} {s t u} (a : L3 l s t u) : ∀ m : List α, (∀ i ∈ m, X3 l (f i) (g i) (h i)) → L3 l (m.map f ++ s) (m.map g ++ t) (m.map h ++ u)
  | [], _ => a
  | _ :: m, k => .cons (k _ (.head _)) (a.map m fun i x => k i (.tail _ x))
theorem step3 {s t u a b c d x x' x'' y y' y'' k k' k''} (h : L3 l s t u) (hx : X3 l x x' x'') (hy : X3 l y y' y'') (hk : ∀ j < 7, X3 l (k j) (k' j) (k'' j)) :
    let p := step s a b c d x y k; let q := step t a b c d x' y' k'; let r := step u a b c d x'' y'' k''
    L3 l p.p q.p r.p ∧ L3 l p.r q.r r.r ∧ X3 l p.x q.x r.x ∧ L3 l p.next q.next r.next :=
  have e0 := ((h.2 a).xor (h.2 b)).xor (hk 0 (by omega))
  have h1 := h.set a ((e0.xor hx).xor (hk 1 (by omega))); have h2 := h1.set d (((h1.2 d).xor (h1.2 a)).rot 16); have h3 := h2.set c (((h2.2 c).xor (h2.2 d)).xor (hk 2 (by omega)))
  have h4 := h3.set b (((h3.2 b).xor (h3.2 c)).rot 12); have e3 := ((h4.2 a).xor (h4.2 b)).xor (hk 3 (by omega)); have h5 := h4.set a ((e3.xor hy).xor (hk 4 (by omega)))
  have h6 := h5.set d (((h5.2 d).xor (h5.2 a)).rot 8); have h7 := h6.set c (((h6.2 c).xor (h6.2 d)).xor (hk 5 (by omega)))
  ⟨.cons (h.2 a) (.cons e0 (.cons (h2.2 c) (.cons (h4.2 a) (.cons e3 (.cons (h6.2 c) .nil))))), .cons (h.2 b) (.cons hx (.cons (h2.2 d) (.cons (h4.2 b) (.cons hy (.cons (h6.2 d) .nil))))),
    (h7.2 b).xor (h7.2 c), h7.set b (hk 6 (by omega))⟩
variable (hz : ∀ j < 194, ∀ b, bt z'' j b = (bt z j b ^^ bt z' j b)) (hU : ∀ q < 3584, U'' l q = (U l q ^^ U' l q))
include hz
theorem half3 {q} (h : q < 388) : X3 l (half z q) (half z' q) (half z'' q) := fun i k _ => by simpa [half, k, bt] using hz (q / 2) (by omega) (32 * (q % 2) + i)
theorem w03 {n a j} (h : n < 56) (ha : a < 7) (hj : j < 8) : w0 z'' n a j = (w0 z n a j ^^ w0 z' n a j) := by
  have k : ∀ a < 6, ∀ j < 8, K0 z'' n a j = (K0 z n a j ^^ K0 z' n a j) := fun a x j y => hz _ (by unfold pos PP; omega) _
  unfold w0; split
  · rw [k a ‹_› j hj, Bool.and_xor_distrib_left]
  · split; exacts [k j ‹_› 0 (by omega), hz _ (by omega) _]
theorem msg3 : ∀ r, L3 l (msg z r) (msg z' r) (msg z'' r)
  | 0 => by simpa [msg, halves] using L3.nil.map (List.range' 336 16) fun i m => half3 hz (by simp at m; omega)
  | r + 1 => by simpa [msg, permute] using L3.nil.map wordOrder fun i _ => (msg3 r).2 i
include hU
theorem wire3 {n a i} (h : n < 56) (ha : a < 7) (hi : i < 32) (e : i % 4 = l) : wire z'' U'' n a i = (wire z U n a i ^^ wire z' U' n a i) := by
  unfold wire; split; exacts [w03 hz h ha (by omega), e ▸ hU _ (pos_lt h ha (by omega))]
theorem stp3 {n s t u} (h : n < 56) (a : L3 l s t u) : let p := stp z U n s; let q := stp z' U' n t; let r := stp z'' U'' n u
    L3 l p.p q.p r.p ∧ L3 l p.r q.r r.r ∧ X3 l p.x q.x r.x ∧ L3 l p.next q.next r.next :=
  step3 a ((msg3 hz _).2 _) ((msg3 hz _).2 _) fun j k i x e => by rw [wd_bit x, wd_bit x, wd_bit x, wire3 hz hU h k x e]
theorem st3 : ∀ n ≤ 56, L3 l (st z U n) (st z' U' n) (st z'' U'' n)
  | 0, _ => by
    have m : ∀ q < 388, X3 l (half z q &&& 0xff#32) (half z' q &&& 0xff#32) (half z'' q &&& 0xff#32) := fun q h i k e => by simp only [BitVec.getLsbD_and, half3 hz h i k e, Bool.and_xor_distrib_right]
    simp only [st, halves, List.append_assoc]
    refine L3.map (L3.map (.cons (half3 hz (by omega)) (.cons (half3 hz (by omega)) (.cons (m _ (by omega)) (.cons (m _ (by omega)) .nil)))) _ fun c _ i _ _ => ?_) _ fun i m => half3 hz (by simp at m; omega)
    rw [hz 167 (by omega)]; cases bt z 167 56 <;> cases bt z' 167 56 <;> simp
  | n + 1, h => (stp3 hz hU h (st3 n (by omega))).2.2.2
theorem tab3 (hl : l < 4) (p k) : (tab z'' U'' l p).k k = ((tab z U l p).k k ^^ (tab z' U' l p).k k) := by
  have : ∀ a b c : ABC, (c.1 = (a.1 ^^ b.1) ∧ c.2.1 = (a.2.1 ^^ b.2.1) ∧ c.2.2 = (a.2.2 ^^ b.2.2)) → c.k k = (a.k k ^^ b.k k) := fun a b c h => by unfold ABC.k; split; exact h.1; split; exacts [h.2.1, h.2.2]
  refine this _ _ _ ?_
  simp only [tab]
  generalize hn : 2 * (7 - p % 8) + p % 16 / 8 = n
  split
  · split
    · generalize hg : 4 * (p / 16 / 16) + 2 * (p / 16 % 2) + n / 8 = g
      have g1 : g < 56 := by omega
      obtain ⟨a, b, c, -⟩ := stp3 hz hU g1 (st3 hz hU g g1.le)
      have w := wire3 hz hU g1 ‹_› (i := 4 * (n % 8) + l) (by omega) (by omega)
      have v := w03 hz g1 ‹_› (j := ((4 * (n % 8) + l) / 4 + 1) % 8) (by omega)
      simp only [gate]; split
      · exact ⟨rfl, rfl, by rw [c _ (by omega) (by omega), v, Bool.and_xor_distrib_left, x4]⟩
      · split; · exact ⟨rfl, rfl, rfl⟩
        exact ⟨by rw [a.2 _ _ (by omega) (by omega), w, x4], by rw [b.2 _ _ (by omega) (by omega), w, x4], by rw [w, v, Bool.and_xor_distrib_left, x4]⟩
    · exact ⟨rfl, rfl, rfl⟩
  · split
    · have o := fun j => (st3 hz hU 56 (by omega)).2 j ((4 * n + l) % 32) (by omega) (by omega)
      generalize st z U 56 = v1, st z' U' 56 = v2, st z'' U'' 56 = v3 at o
      simp only [chk]
      repeat' split
      all_goals refine ⟨?_, ?_, ?_⟩ <;> first | with_reducible rfl | (simp (disch := omega) only [hz, o]; first | done | with_reducible exact x4 .. | with_reducible exact x6.1 .. | with_reducible exact x6.2 ..) | rfl
    · exact ⟨rfl, rfl, rfl⟩
end BlockPlanes
