import Rime.Counted.Proof.Library.IntRing
import Rime.Counted.Proof.Library.MathPad
import Rime.Counted.Proof.Samplers.Vec
open Common Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace Rime.Counted
open Classical Finset Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Pair q scale modq image)
open Cost.Data (code)
open Rime.Counted.Library.Programs (Le)
variable {α β : Type} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n W : ℕ}
set_option maxRecDepth 20000
theorem Ev.tab {f : Fin n → β} {r : _root_.Cost.Rep β} [Fixed n] (h : ∀ i : _root_.Cost.Held (sized (wd n) : _root_.Cost.Rep (Fin n)), Ev E (pair v i.w) (f i.a) r c m) :
    Ev E v f (table r) (upToBy (.num n) (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp c .fst))))
      (n * (m + 2 * n.size + 11 + 2 * n.size + 17) + 1 + wd n + 9) := evTable (hn := ⟨evFixedUpto⟩) (h := h)
def spots (x : Challenge) : List ℕ := (List.finRange 256).filterMap fun d => if x d = 0 then none else some (if x d < 0 then 256 - d.val else 512 - d.val)
def thrice (p : Fin 256 → ℤ) (m : ℕ) : ℤ := if 256 ≤ m ∧ m < 512 then -p (.ofNat 256 m) else p (.ofNat 256 m)
def spotSum (l : List ℕ) (p : Fin 256 → ℤ) (k : Fin 256) : ℤ := (l.map fun h => thrice p (k + h)).sum
theorem sum_filterMap (f : α → Option β) (g : β → ℤ) : ∀ l : List α, ((l.filterMap f).map g).sum = (l.map fun a => (f a).elim 0 g).sum
  | [] => rfl
  | a :: l => by rw [List.filterMap_cons, List.map_cons, List.sum_cons, ← sum_filterMap f g l]; cases f a <;> simp
theorem times_spots {x : Challenge} (h : ∀ k, |x k| ≤ 1) (p : Fin 256 → ℤ) : Rime.times x p = spotSum (spots x) p := funext fun k => by
  rw [spotSum, spots, sum_filterMap, ← Fin.sum_univ_def, Rime.times, ← Equiv.sum_comp (Equiv.subLeft k)]
  refine sum_congr rfl fun d _ => ?_
  have e₁ : Fin.ofNat 256 (k + (256 - d)) = k - d := Fin.ext (by rw [Fin.val_sub]; simp; omega)
  have e₂ : Fin.ofNat 256 (k + (512 - d)) = k - d := Fin.ext (by rw [Fin.val_sub]; simp; omega)
  have e₃ : k - d ≤ k ↔ d ≤ k := by rw [Fin.le_def, Fin.le_def, Fin.val_sub]; omega
  have := abs_le.1 (h d); have := d.2; have := k.2
  simp only [Equiv.subLeft_apply, sub_sub_cancel, e₃, Fin.le_def]
  rcases (by omega : x d = 0 ∨ x d = 1 ∨ x d = -1) with e | e | e
  · simp [e]
  · rw [e, if_neg one_ne_zero, if_neg (show ¬ (1 : ℤ) < 0 by decide), Option.elim, thrice, e₂]; split_ifs <;> omega
  · rw [e, if_neg (show ¬ (-1 : ℤ) = 0 by decide), if_pos (show (-1 : ℤ) < 0 by decide), Option.elim, thrice, e₁]; split_ifs <;> omega
theorem spots_le (x : Challenge) : ∀ h ∈ spots x, h ≤ 512 := fun h e => by
  obtain ⟨d, -, e⟩ := List.mem_filterMap.1 e; split_ifs at e <;> cases e <;> omega
theorem length_spots (x : Challenge) : (spots x).length = #{k | x k ≠ 0} := by
  rw [spots, List.length_filterMap_eq_countP, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1; ext d; by_cases e : x d = 0 <;> simp [e]
theorem spots_made : Made 400 fun c => ∀ W E (x : Challenge) w, sparse W x w → Ev E w (spots x) (many (upto 512) W) c 115000 :=
  ⟨_, fun W E x w p => by
    have h := (loadChal_made.spec W E x w p).once (f := spots) (r' := many (sized _) _) fun z => by unfold spots; infer_instance
    exact (h.as fun _ g => many_mono (fun _ _ e => ⟨e.1.1, e.2⟩) (many_and g (spots_le x)) ((length_spots x).trans_le p.2.2)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
def raised (p : Fin 256 → ℤ) (m : Fin 768) : ℕ := if (256 ≤ m.val ∧ m.val < 512 ↔ p (.ofNat 256 m) < 0) then 2 ^ 23 + (p (.ofNat 256 m)).natAbs
  else 2 ^ 23 - (p (.ofNat 256 m)).natAbs
theorem raised_eq {p : Fin 256 → ℤ} (h : ∀ k, (p k).natAbs < 2 ^ 23) (m : Fin 768) : (raised p m : ℤ) = 2 ^ 23 + thrice p m ∧ raised p m < 2 ^ 24 := by
  have := h (.ofNat 256 m); unfold raised thrice; split_ifs <;> omega
theorem raised_made : Made 400 fun c => ∀ E (p : Fin 256 → ℤ) w, table (sized 26) p w → Ev E w (raised p) (table (sized 27)) c 260000 :=
  ⟨_, fun E p w g => by
    have : Has _ p w := ⟨g⟩
    have h := Ev.tab (E := E) (v := w) (f := raised p) (r := sized _) fun i => Ev.as (e' := raised p i.a) (Ev.once
      (x := (i.a.val, p ⟨i.a.val % 2 ^ 8, Nat.mod_lt _ (by decide)⟩)) (r := both (sized 11) (sized 26)) (r' := sized _)
      (f := fun z => if (256 ≤ z.1 ∧ z.1 < 512 ↔ z.2 < 0) then 2 ^ 23 + z.2.natAbs else 2 ^ 23 - z.2.natAbs)
      (have : Ev E (pair w i.w) (⟨i.a.val % 2 ^ 8, Nat.mod_lt _ (by decide)⟩ : Fin 256) (sized _) _ _ :=
        (inferInstance : Ev E (pair w i.w) (i.a.val % 2 ^ 8) _ _ _).fin rfl
      (inferInstance : Ev E (pair w i.w) (i.a.val, p _) (both (sized _) (sized _)) _ _).as fun _ e => ⟨sized_le (by decide +kernel) e.1, e.2⟩)
      fun z => inferInstance) fun _ => id
    exact h.mono (fun _ t i => sized_le (by decide) (t i)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem abs_of_size {z : ℤ} (h : sized (b + 3) z w) : z.natAbs < 2 ^ b := Nat.size_le.1 (by have := (size_int z).1; have := h.1 ▸ h.2; omega)
theorem gather_made : Made 100 fun c => ∀ W E (l : List ℕ) (T : Fin 768 → ℕ) (k : Fin 256) u t, W ≤ 256 → many (upto 512) W l u →
    table (sized 27) T t → (∀ m, T m < 2 ^ 24) → Ev E (pair (pair u t) (num k)) (l.map fun h => T (.ofNat 768 (k + h))).sum (sized 34) c (W * 167 + 30) :=
  ⟨_, fun W E l T k u t hW p p' g => by
    have L : Ev E (pair (pair u t) (num k)) l (many (upto 512) W) (.comp .fst .fst) 3 := ⟨_, _, rfl, p, le_rfl⟩
    refine (L.walk (c'' := ap .add (.comp .snd .fst) (ap .get (.comp .snd (.comp .fst (.comp .fst .fst))) (ap .add (.comp .snd (.comp .fst .fst)) .snd)))
      (m'' := 135) (fun d s => s = num (d.map fun h => T (.ofNat 768 (k + h))).sum ∧ (d.map fun h => T (.ofNat 768 (k + h))).sum ≤ d.length * 2 ^ 24)
      (ev_num 0 1) (fun _ e => ⟨e.1, by simp⟩) (fun d y r e a s q q' => ?_) fun s q => sized_num.2 ⟨q.1, size_lt.2 ?_⟩).le ?_
    · have l' := done_lt e p.1
      have S : Ev E (pair (pair (pair (pair u t) (num k)) s) a) (d.map fun h => T (.ofNat 768 (k + h))).sum (sized 33) _ 3 :=
        Ev.soFar (sized_num.2 ⟨q'.1, size_lt.2 (by have := q'.2; omega)⟩)
      have K : Ev E (pair (pair (pair (pair u t) (num k)) s) a) k.val (sized 9) (.comp .snd (.comp .fst .fst)) 5 :=
        ⟨_, _, rfl, ⟨rfl, fin_size (b := 8) le_rfl k⟩, le_rfl⟩
      have Y : Ev E (pair (pair (pair (pair u t) (num k)) s) a) y (sized 11) .snd 1 := ev_snd (sized_le (by decide +kernel) (upto_sized q))
      have i : k + y < 768 := by have := q.2; omega
      have I : Ev E _ (Fin.ofNat 768 (k + y)) (sized 11) _ _ := ((Ev.plus K Y).tight (size_lt.2 (show k + y < 2 ^ 10 by omega))).fin (Nat.mod_eq_of_lt i)
      have R : Ev E (pair (pair (pair (pair u t) (num k)) s) a) T (table (sized 27)) (.comp .snd (.comp .fst (.comp .fst .fst))) 7 := ⟨_, _, rfl, p', le_rfl⟩
      have V : Ev E _ (T (.ofNat 768 (k + y))) (sized 25) _ _ := (R.op .get I fun _ _ hu hu' =>
        ⟨hu'.1 ▸ hu _, Nat.mul_le_mul_left 2 hu'.2⟩ : Ev E _ (T (.ofNat 768 (k + y))) (sized 27) _ _).tight (size_lt.2 (g _))
      refine ((Ev.plus S V).as fun _ t => ⟨by rw [t.1]; simp [code], ?_⟩).le (by omega)
      have := g (.ofNat 768 (k + y)); have := q'.2; simp only [List.map_append, List.sum_append, List.length_append, List.map_singleton, List.sum_singleton, List.length_singleton]; omega
    · have := q.2; have := p.1; omega
    · have : W.size ≤ 9 := Nat.size_le.2 (by omega)
      nlinarith, Sized.out.trans (by decide +kernel)⟩
theorem spotSum_eq {p : Fin 256 → ℤ} (h : ∀ k, (p k).natAbs < 2 ^ 23) (k : Fin 256) : ∀ l : List ℕ, (∀ y ∈ l, y ≤ 512) →
    spotSum l p k = diff (l.map fun h => raised p (.ofNat 768 (k + h))).sum (l.length * 2 ^ 23)
  | [], _ => rfl
  | y :: l, g => by
    have := spotSum_eq h k l fun z e => g z (by simp [e])
    have e := (raised_eq h (.ofNat 768 (k + y))).1
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by have := g y (by simp); omega)] at e
    simp only [spotSum, diff, List.map_cons, List.sum_cons, List.length_cons] at *; push_cast at *; omega
theorem abs_spotSum {p : Fin 256 → ℤ} {B : ℤ} (h : ∀ k, |p k| ≤ B) (l : List ℕ) (k) : |spotSum l p k| ≤ l.length * B := by
  induction l with
  | nil => simp [spotSum]
  | cons y l ih =>
    have : |thrice p (k + y)| ≤ B := by unfold thrice; split_ifs <;> simp [h]
    simp only [spotSum, List.map_cons, List.sum_cons, List.length_cons] at *; push_cast
    exact (abs_add_le _ _).trans (by linarith)
theorem spotSum_made : Made 800 fun c => ∀ W E (l : List ℕ) (p : Fin 256 → ℤ) u w, W ≤ 256 → many (upto 512) W l u → table (sized 26) p w →
    Ev E (pair u w) (spotSum l p) (table (sized 35)) c (410000 + 42800 * W) :=
  ⟨_, fun W E l p u w hW g g' => by
    have b (k) : (p k).natAbs < 2 ^ 23 := abs_of_size (g' k)
    have y : ∀ y ∈ l, y ≤ 512 := fun y e => let ⟨_, t⟩ := many_mem g y e; t.2
    have A := ((ev_fst (E := E) (v := pair u w) g).two ((ev_snd g').comp (raised_made.spec E p)))
    have L : Ev E (pair u w) l (many (upto 512) 256) .fst 1 := ev_fst (g.le (g.1.trans hW))
    have N : Ev E (pair u w) (l.length * 2 ^ 23) (sized 33) _ _ := (((inferInstance : Ev E _ l.length (upto 256) _ _).as fun _ => upto_sized).shl (ev_num 23 6) le_rfl).tight (size_lt.2 (by have := g.1; omega))
    have H := (A.two N).comp (r' := table (sized _)) fun s ⟨_, n, e, ⟨u', t, e', q, q'⟩, q''⟩ => Ev.tab (f := spotSum l p) (fun i =>
      ((Ev.comp (e := ()) (r := fun _ x => x = pair (pair u' t) (num i.a)) (c := .pair (.comp .fst .fst) .snd)
        ⟨_, 5, rfl, by rw [e, e', i.ok.1]; rfl, le_rfl⟩ fun _ x => x ▸ gather_made.spec W E l _ i.a u' t hW q q' fun m => (raised_eq b m).2).via
        (⟨_, 3, rfl, by rw [e]; exact q'', le_rfl⟩ : Ev E (pair s i.w) (l.length * 2 ^ 23) (sized 33) (.comp .snd .fst) 3)
        (diff_made.spec 34 33 E _ _)).as fun _ t => by rw [spotSum_eq b _ l y]; exact t)
    refine H.mono (fun _ t i => ⟨(t i).1, (t i).1 ▸ size_abs (n := 31) ((abs_spotSum (B := 2 ^ 23 - 1) (fun k => ?_) l i).trans_lt ?_)⟩) ?_
    · have := b k; rw [Int.abs_eq_natAbs]; omega
    · have := g.1; omega
    · clear H; simp only [wd_eq, sz]; omega, Sized.out.trans (by decide +kernel)⟩
theorem Weight.most {x : Challenge} (h : sparse W x w) : sparse (min W 256) x w :=
  ⟨h.1, h.2.1, le_min h.2.2 ((card_filter_le ..).trans (by simp))⟩
theorem scale_eq {x : Challenge} (h : ∀ k, |x k| ≤ 1) (y : Vec n ℤ) : scale x y = fun i => spotSum (spots x) (part y i.divNat) i.modNat :=
  funext fun i => by rw [← times_spots h]; rfl
def onSpots (l : List ℕ) (y : Vec n ℤ) : Vec n ℤ := fun i => spotSum l (part y i.divNat) i.modNat
instance {l p} [h : Ev E v l (many (upto 512) W) c m] [g : Fact (W ≤ 256)] [h' : Ev E v p (table (sized 26)) c' m'] :
    Ev E v (spotSum l p) (table (sized 35)) (.comp spotSum_made.code (.pair c c')) (m + m' + 1 + (410000 + 42800 * W) + 1) :=
  h.via h' fun u w => spotSum_made.spec W E l p u w g.out
theorem onSpots5_made : Made 1100 fun c => ∀ W E l (y : Vec 5 ℤ) u w, W ≤ 256 → many (upto 512) W l u → table (sized 26) y w →
    Ev E (pair u w) (onSpots l y) (table (sized 35)) c (3000000 + 214000 * W) :=
  ⟨_, fun W E l y u w hW p p' => by
    have : Has _ l u := ⟨p⟩; have : Has _ y w := ⟨p'⟩; have : Fact (W ≤ 256) := ⟨hW⟩
    exact (Ev.once (x := fun j => spotSum l (part y j)) (f := fun z (i : Fin (5 * 256)) => z i.divNat i.modNat) (r' := table (sized 35))
      inferInstance fun _ => inferInstance).le (by simp only [wd_eq, sz, sz', Nat.reduceMul]; omega), Sized.out.trans (by decide +kernel)⟩
theorem onSpots6_made : Made 1100 fun c => ∀ W E l (y : Vec 6 ℤ) u w, W ≤ 256 → many (upto 512) W l u → table (sized 26) y w →
    Ev E (pair u w) (onSpots l y) (table (sized 35)) c (3600000 + 256800 * W) :=
  ⟨_, fun W E l y u w hW p p' => by
    have : Has _ l u := ⟨p⟩; have : Has _ y w := ⟨p'⟩; have : Fact (W ≤ 256) := ⟨hW⟩
    exact (Ev.once (x := fun j => spotSum l (part y j)) (f := fun z (i : Fin (6 * 256)) => z i.divNat i.modNat) (r' := table (sized 35))
      inferInstance fun _ => inferInstance).le (by simp only [wd_eq, sz, sz', Nat.reduceMul]; omega), Sized.out.trans (by decide +kernel)⟩
theorem scale5_made : Made 1600 fun c => ∀ W E (x : Challenge) (y : Vec 5 ℤ) u w, sparse W x u → table (sized 26) y w →
    Ev E (pair u w) (scale x y) (table (sized 35)) c (3120000 + 214000 * W) :=
  ⟨_, fun W E x y u w p p' => by
    rw [scale_eq p.2.1 y]
    exact (((ev_fst (Weight.most p)).comp (spots_made.spec _ E x)).via (ev_snd p') fun a b g g' =>
    onSpots5_made.spec _ E _ y a b (min_le_right ..) g g').le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem scale6_made : Made 1600 fun c => ∀ W E (x : Challenge) (y : Vec 6 ℤ) u w, sparse W x u → table (sized 26) y w →
    Ev E (pair u w) (scale x y) (table (sized 35)) c (3720000 + 256800 * W) :=
  ⟨_, fun W E x y u w p p' => by
    rw [scale_eq p.2.1 y]
    exact (((ev_fst (Weight.most p)).comp (spots_made.spec _ E x)).via (ev_snd p') fun a b g g' =>
    onSpots6_made.spec _ E _ y a b (min_le_right ..) g g').le (by omega), Sized.out.trans (by decide +kernel)⟩
end Rime.Counted
