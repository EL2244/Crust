import Rime.Counted.Proof.Samplers.Accept
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option maxRecDepth 20000
namespace Rime.Counted
open Classical Finset Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Pair q)
open Cost.Data (code)
variable {E : Library} {v w : Val} {c c' : Code} {a b k m m' n : ℕ}
namespace Stock
def half (y : B 136) (j : Fin 272) : ℕ := packed y / 2 ^ (4 * j.val) % 2 ^ 4
theorem pairs_eq (l : List (Fin 256)) : l.flatMap (fun x => [x.val % 16, x.val / 16]) =
    List.ofFn fun j : Fin (2 * l.length) => (l.getD (j / 2) 0).val / 16 ^ (j.val % 2) % 16 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, ih, List.ofFn_congr (show 2 * (x :: l).length = 2 * l.length + 1 + 1 by simp; omega), List.ofFn_succ, List.ofFn_succ]
    have := x.2
    simp only [List.cons_append, List.nil_append, Fin.cast, Fin.val_zero, Fin.val_succ]
    congr 1
    · simp
    congr 1
    · simp; omega
    congr 1; funext j
    rw [show (j.val + 1 + 1) / 2 = j.val / 2 + 1 by omega, show (j.val + 1 + 1) % 2 = j.val % 2 by omega, List.getD_cons_succ]
theorem halves (y : B 136) : (List.ofFn y).flatMap (fun x => [x.val % 16, x.val / 16]) = List.ofFn (half y) := by
  rw [pairs_eq, List.ofFn_congr (show 2 * (List.ofFn y).length = 272 by simp)]
  congr 1; funext j
  have b := pack_byte (y := List.ofFn y) (k := j.val / 2) (by rw [List.length_ofFn]; omega)
  simp only [Fin.cast]
  rw [← b, half]; unfold packed
  rw [show 4 * j.val = 8 * (j.val / 2) + 4 * (j.val % 2) by omega, pow_add, ← Nat.div_div_eq_div_mul]
  generalize pack (List.ofFn y) / 2 ^ (8 * (j.val / 2)) = z
  rcases Nat.mod_two_eq_zero_or_one j.val with e | e <;> rw [e] <;> omega
attribute [irreducible] half
def keptOf (y : B 136) : List ℕ := (List.ofFn (half y)).filter (· < 9)
theorem kept_eq (X : Strings) (m : ℕ) : X.kept m = keptOf (X (.ofNat _ (4 * m))) ++ (keptOf (X (.ofNat _ (4 * m + 1))) ++
    (keptOf (X (.ofNat _ (4 * m + 2))) ++ keptOf (X (.ofNat _ (4 * m + 3))))) := by
  simp only [Strings.kept, show List.range 4 = [0, 1, 2, 3] from rfl, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.flatMap_append, halves, List.filter_append, keptOf, Nat.add_zero]
theorem nine_made : Made 200 fun c => ∀ E (l : List ℕ) w, many (sized 5) 272 l w → Ev E w (l.filter (· < 9)) (many (sized 5) 272) c 40000 :=
  ⟨_, fun E l w p => have : Has _ l w := ⟨p⟩; Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem half_made : Made 100 fun c => ∀ E (y : B 136) (j : Fin 272) u w, sized 1090 y u → sized (wd 272) j w →
    Ev E (pair u w) (half y j) (sized 5) c 2400 :=
  ⟨_, fun E y j u w p p' => by
    have : Has _ y u := ⟨p⟩; have : Has _ j w := ⟨p'⟩
    have h := (inferInstance : Ev E (pair u w) (packed y / 2 ^ (4 * j.val) % 2 ^ 4) (sized _) _ _)
    rw [half]
    exact h.mono (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem keptOf_made : Made 600 fun c => ∀ E (y : B 136) w, sized 1090 y w → Ev E w (keptOf y) (many (sized 5) 272) c 720000 :=
  ⟨_, fun E y w p => by
    have h := Ev.down (E := E) (v := w) (f := half y) (r := sized 5) fun j => half_made.spec E y j.a w j.w p j.ok
    have h' : Ev E w (List.ofFn (half y)) (many (sized 5) 272) _ _ := h.as fun _ g => g ▸ cells le_rfl fun j =>
      ⟨rfl, size_lt.2 (by rw [half]; exact Nat.mod_lt _ (by decide))⟩
    exact (h'.comp (nine_made.spec E _)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {y r} [h : Ev E v y (sized r) c m] [l : Library.Programs.Le r 1090] : Ev E v (keptOf y) (many (sized 5) 272) (.comp keptOf_made.code c) (m + 720000 + 1) :=
  h.comp fun w p => keptOf_made.spec E y w (sized_le l.out p)
theorem kept_made : Made 3200 fun c => ∀ E (X : Strings) (m : Fin 11) u w, table (sized 1090) X u → sized (wd 11) m w →
    Ev E (pair u w) (X.kept m) (many (sized 5) 1088) c 3000000 :=
  ⟨_, fun E X m u w p p' => by
    have : Has _ X u := ⟨p⟩; have : Has _ m w := ⟨p'⟩
    rw [kept_eq]
    have h := (inferInstance : Ev E (pair u w) (keptOf (X (.ofNat _ (4 * m.val))) ++ (keptOf (X (.ofNat _ (4 * m.val + 1))) ++
      (keptOf (X (.ofNat _ (4 * m.val + 2))) ++ keptOf (X (.ofNat _ (4 * m.val + 3)))))) (many (sized 5) _) _ _)
    exact Ev.le (h.as fun _ g => g.le (g.1.trans (by decide))) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def fromLists (L : Fin 11 → List ℕ) : Option Pair :=
  if ∀ m, 256 ≤ (L m).length then some (fun k => 4 - ((L (.ofNat _ (k.val / 256))).getD (k.val % 256) 0 : ℕ),
    fun k => 4 - ((L (.ofNat _ (5 + k.val / 256))).getD (k.val % 256) 0 : ℕ)) else none
theorem bounded_eq (X : Strings) : stockPiece X = fromLists fun m => X.kept m := by
  rw [stockPiece, fromLists]
  refine if_congr ⟨fun h m => h m m.2, fun h m l => h ⟨m, l⟩⟩ (congrArg some (Prod.ext (funext fun k => ?_) (funext fun k => ?_))) rfl
  · simp only [Fin.val_ofNat]; rw [Nat.mod_eq_of_lt (show k.val / 256 < 11 by omega)]
  · simp only [Fin.val_ofNat]; rw [Nat.mod_eq_of_lt (show 5 + k.val / 256 < 11 by omega)]
theorem kept_lt (X : Strings) (m i : ℕ) : (X.kept m).getD i 0 < 9 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : (X.kept m)[i]? with
  | none => decide
  | some y => simpa using (List.mem_filter.1 (List.mem_of_getElem? e)).2
theorem slim_bounded {X e} (g : stockPiece X = some e) : Slim 9 e := by
  rw [stockPiece] at g; split_ifs at g; cases g
  exact ⟨fun k => by have := kept_lt X (k.val / 256) (k.val % 256); rw [abs_lt]; dsimp only; omega,
    fun k => by have := kept_lt X (5 + k.val / 256) (k.val % 256); rw [abs_lt]; dsimp only; omega⟩
end Stock
open Rime.Counted.Stock
theorem ev_at {L : Fin 11 → List ℕ} {i r} (h : Ev E v L (table r) c m) (h' : Ev E v i (sized b) c' m') :
    Ev E v (L i) r (ap .get c c') (m + m' + 1 + 2 * b + 1) := h.op .get h' fun _ _ p p' => ⟨p'.1 ▸ p _, Nat.mul_le_mul_left 2 p'.2⟩
theorem coeff_made : Made 300 fun c => ∀ E (L : Fin 11 → List ℕ) (k : ℕ) u w, table (many (sized 5) 1088) L u → sized 13 k w →
    Ev E (pair u w) ((4 : ℤ) - ((L (.ofNat _ (k / 256))).getD (k % 256) 0 : ℕ)) exact c 21600 :=
  ⟨_, fun E L k u w p p' => by
    have : Has _ k w := ⟨p'⟩
    have h := ev_at (E := E) (ev_fst (v := pair u w) p) (inferInstance : Ev E (pair u w) (Fin.ofNat 11 (k / 256)) (sized _) _ _)
    generalize L (.ofNat _ (k / 256)) = l at h ⊢
    exact ((inferInstance : Ev E (pair u w) ((4 : ℤ) - (l.getD (k % 256) 0 : ℕ)) (sized _) _ _).as fun _ g => g.1).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem fromLists_made : Made 1500 fun c => ∀ E (L : Fin 11 → List ℕ) w, table (many (sized 5) 1088) L w → (∀ e ∈ fromLists L, Slim 9 e) →
    Ev E w (fromLists L) (maybe (pairs 9)) c 62000000 :=
  ⟨_, fun E L w p s => by
    have A := Ev.down (E := E) (v := w) (f := fun k : Fin (5 * 256) => (4 : ℤ) - ((L (.ofNat _ (k.val / 256))).getD (k.val % 256) 0 : ℕ))
      fun i => (ev_fst p).via (ev_snd (x := i.a.val) ⟨i.ok.1, sized_le (b := 13) (by decide +kernel) i.ok |>.2⟩) (coeff_made.spec E L _)
    have B := Ev.down (E := E) (v := w) (f := fun k : Fin (6 * 256) =>
        (4 : ℤ) - ((L (.ofNat _ ((1280 + k.val) / 256))).getD ((1280 + k.val) % 256) 0 : ℕ)) fun i => (ev_fst p).via
      ((inferInstance : Ev E (pair w i.w) (1280 + i.a.val) (sized _) _ _).tight (b := 13) (size_lt.2 (by omega))) (coeff_made.spec E L _)
    simp only [show ∀ k, (1280 + k) / 256 = 5 + k / 256 by omega, show ∀ k, (1280 + k) % 256 = k % 256 by omega] at B
    have (i : _root_.Cost.Held (sized (wd 11) : _root_.Cost.Rep (Fin 11))) := ev_at (E := E) (ev_fst (v := pair w i.w) p) (ev_snd i.ok)
    refine ((inferInstance : Ev E w (∀ m, 256 ≤ (L m).length) (sized 2) _ _).branch (e := fromLists L) (r := maybe (pairs 9)) (fun _ => test_zero)
      (fun e => (Ev.codes A B).tag 1 fun _ t => by
        have g : fromLists L = some _ := if_pos e
        rw [g]; exact holds_some ⟨t, s _ g⟩)
      fun e => evNone.as fun _ t => by rw [fromLists, if_neg e]; exact t).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem bounded_made : Made 6000 fun c => ∀ E (X : Strings), Ev E (code X) (stockPiece X) (maybe (pairs 9)) c 102000000 :=
  ⟨_, fun E X => by
    have T : Ev E (code X) X (table (sized 1090)) _ _ := Ev.load (r := sized 1090) (ev_id (listed_code (fun y => ⟨rfl, Small.out y⟩) X)) fun z => ev_id z.ok
    have K := T.comp fun u p => Ev.tab (E := E) (v := u) (f := fun m : Fin 11 => X.kept m) fun m => kept_made.spec E X m.a u m.w p m.ok
    rw [bounded_eq]
    exact (K.comp fun w p => fromLists_made.spec E _ w p fun e g => slim_bounded ((bounded_eq X).trans g)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
end Rime.Counted
