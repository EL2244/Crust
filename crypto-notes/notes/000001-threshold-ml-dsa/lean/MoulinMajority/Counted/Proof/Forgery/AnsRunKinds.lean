import Moulin.Counted.AnsListCount
import MoulinMajority.Counted.Proof.Forgery.AnsRun
import MoulinMajority.Counted.Proof.Programs.AnsGen
import MoulinMajority.Counted.Proof.Programs.AnsPick
open Cost Cost.Flat Shared.Gauss
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 7000
namespace MoulinMajority.Counted.Forgery.Ans
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open MoulinMajority.Counted.Programs (hAt)
open MoulinMajority.Counted.Programs.Ans (rest ex_yes ex_no size_fn same has_bytes)
open MoulinMajority.Counted.Programs.Ans renaming cut → cutN
open MoulinMajority.Counted.Programs.Ans renaming past → pastN
variable {α Q' Z : Type} {V : Z → Type} [Data Q'] {R' : Q' → Type} [∀ x, Data (R' x)] {E : Library} {π : Prices}
  {e : Z → ℕ × Val} {f : (z : Z) → Val → V z} {l : ℕ → ℕ} {j s₀ s₁ s₂ n : ℕ} {r : List ℕ} {t u : Val}

theorem Row.steps' (h : Row l j (s₀ :: s₁ :: s₂ :: r)) (ℓ : ℕ) : steps π l j ℓ = s₀ + s₁ * ℓ + (s₂ * π.g + 2 * byLength π.g ℓ) := by
  have at' (i : Fin 16) (k : ℕ) (e : k = 48 + i := by rfl) : l (k + 16 * j) = _ := (congrArg l (by omega)).trans (h i)
  unfold steps; rw [at' 0 48, at' 1 49, at' 2 50]
  change s₀ + s₁ * ℓ + π.g * (s₂ + 2 * (ℓ / 1088)) = _
  unfold byLength; ring
theorem sizes : Nat.size 10240 = 14 ∧ Nat.size 268425216 = 28 := by decide +kernel
theorem ex_two {p : Prog (Q' ⊕ Z) (Two R' V) Low} {q : Prog (Q' ⊕ Z) (Two R' V) High} {k k' x : Val} (h : Keeps R' E π e f p dig k 10240)
    (h' : Keeps R' E π e f q dig k' 268425216) (ℓ : ℕ) (a : k.size ≤ ℓ + 1088) (b : k'.size ≤ ℓ + 1088) : Cost.Ex E 0 (Port.low E R' (2 ^ 14) e f) (pair (pair k k') x) (joined <$> p <*> q)
      (sized (2 ^ 29)) twoC (2 * k.size + 2 * k'.size + 1342177288 + (246727 * π.g + 2 * byLength π.g ℓ)) :=
  (ex_join (Ex.after (k := 3) (h ℓ a) rfl) (Ex.after (k := 3) (h' ℓ b) rfl)).mono (fun _ _ => id) (by simp +ground only []; omega)
section
variable {pub : (z : Fun × Part) → Prog (Q' ⊕ Z) (Two R' V) z.2.Ans} (h : ∀ x, Keeps R' E π e f (pub x) (part x.2) (funSpot x).2 x.2.bits)
include h
theorem does_hash (r : Row l 2 (2192 :: 3 :: 2 :: r)) (y : Bytes) :
    Does (α := Common.Dig) R' E π l e f t (pair (Val.num 11) (code y)) (pub (.hash y, .hash)) hashC 2 :=
  ⟨_, (ex_top (n := 64) (Ex.after (k := 3) (h (.hash y, .hash) (pair (Val.num 11) (code y)).size (by
    simp +ground only [funSpot, spot, Part.bits, Val.size]; omega)) rfl)).after rfl, by
    rw [r.steps']; simp +ground only [funSpot, spot, Part.bits, Val.size]; omega⟩
theorem does_prf (r : Row l 4 (1342177540 :: 5 :: 246727 :: r)) (k w y : Bytes) : Does R' E π l e f t (pair (Val.num 13) (code (k, w, y)))
    (joined <$> pub (.prf k w y, .low) <*> pub (.prf k w y, .high)) prfC 4 :=
  ⟨_, (ex_two (x := Val.num 0) (h (.prf k w y, .low)) (h (.prf k w y, .high)) (pair (Val.num 13) (pair (code k) (pair (code w) (code y)))).size
    (by simp +ground only [funSpot, spot, Part.bits, Val.size]; omega) (by simp +ground only [funSpot, spot, Part.bits, Val.size]; omega)).after rfl, by
    have := sizes
    rw [r.steps', show code (k, w, y) = pair (code k) (pair (code w) (code y)) from rfl]
    simp +ground only [funSpot, spot, Part.bits, Val.size]; omega⟩
theorem does_genK {ora : (z : Piece) → Prog (Q' ⊕ Z) (Two R' V) z.Ans}
    (h' : ∀ a b c, Keeps (α := Low) R' E π e f (ora (.tie a b c)) dig (pieceAt (.tie a b c)).2 10240)
    (r : Row l 3 (1342185200 :: 10 :: 246727 :: r)) (w y : Bytes) : Does R' E π l e f t (pair (Val.num 12) (code (w, y)))
      (joined <$> (rowAt w y).elim (pub (.g w y, .low)) (fun x => ora (.tie x.1 x.2.1 x.2.2)) <*> pub (.g w y, .high)) genK 3 := by
  have := has_bytes w; have := has_bytes y
  let v := pair (Val.num (Cost.pack w)) (Val.num (Cost.pack y))
  let tag := if tieP (Cost.pack w) (Cost.pack y) (cutN (Cost.pack y) 24 = 514) then 2 else 4
  have pick : Ev E v tag (sized (max (wd 2) (wd 4))) (.ite tieK (.num 2) (.num 4)) (7600 + (code w).size + 5 * (code y).size) :=
    Ev.le (by unfold tag tieP v; infer_instance) (by simp +ground only [wd_eq]; omega)
  have keys : To' E v keysK (pair (pair (pair (Val.num tag) (pair (Val.num 0) v)) (Val.num 10240)) (pair (pair (Val.num 4) (pair (Val.num 0) v)) (Val.num 268425216))) _ :=
    (((To'.of pick fun _ q => q.1).pair ((To'.lit 0).pair (.now rfl))).pair (.lit _)).pair (((To'.lit 4).pair ((To'.lit 0).pair (.now rfl))).pair (.lit _))
  have low : Keeps (α := Low) R' E π e f ((rowAt w y).elim (pub (.g w y, .low)) fun x => ora (.tie x.1 x.2.1 x.2.2)) dig
      (pair (pair (Val.num tag) (pair (Val.num 0) v)) (Val.num 10240)) 10240 := by
    unfold tag; rw [tieP_iff]
    cases q : rowAt w y with
    | none => rw [if_neg (by simp)]; exact h (.g w y, .low)
    | some x => have := h' x.1 x.2.1 x.2.2; rw [rowAt_some q] at this; rw [if_pos (by simp)]; exact this
  obtain ⟨m, hm, run⟩ := ((To'.now (E := E) (v := pair (pair (Val.num 12) v) t) (c := rest) rfl).comp keys).pair (.lit 0)
  have := sizes
  have : tag.size ≤ 3 := by unfold tag; split_ifs <;> decide
  refine ⟨_, (ex_two low (h (.g w y, .high)) (pair (Val.num 12) v).size (by simp +ground only [Val.size]; omega)
    (by change (pair (pair (Val.num 4) (pair (Val.num 0) v)) (Val.num 268425216)).size ≤ _; simp +ground only [Val.size]; omega)).after run, ?_⟩
  rw [r.steps', show code (w, y) = v from rfl]
  simp +ground only [funSpot, spot, Part.bits, Val.size, v, show (code w).size = (Cost.pack w).size + 1 from rfl,
    show (code y).size = (Cost.pack y).size + 1 from rfl] at *
  omega
end
theorem does_ownH (r : Row l 0 (8321 :: 3 :: 3 :: r)) (y : Bytes) {p : Prog (Q' ⊕ Z) (Two R' V) Out}
    (h : Keeps R' E π e f p dig (pieceAt (.h y)).2 2048) : Does R' E π l e f t (pair (Val.num 9) (code y)) p ownH 0 :=
  ⟨_, (ex_top (n := 256) (Ex.after (k := 3) (h (pair (Val.num 9) (code y)).size (by simp +ground only [pieceAt, Val.size]; omega)) rfl)).after rfl, by
    rw [r.steps']; simp +ground only [pieceAt, Val.size]; omega⟩
theorem does_ownA (r : Row l 1 (192844 :: 0 :: 300 :: r)) (y : Key) {p : Prog (Q' ⊕ Z) (Two R' V) Mat}
    (h : Cost.Ex E 0 (Port.low E R' (2 ^ 14) e f) (code y) p (sized (2 ^ 29)) (.keep 2) (192000 + 2 * (code y).size + 300 * π.g)) :
    Does R' E π l e f t (pair (Val.num 10) (code y)) p ownA 1 :=
  ⟨_, h.after rfl, by rw [r.steps']; simp +ground only [size_fn y, Val.size]; omega⟩
theorem does_plantA {rho : Key} {A : Mat} (w : t.snd.snd.fst = code (rho, A)) (r : Row l 1 (193375 :: 0 :: 300 :: r)) (y : Key)
    {p : Prog (Q' ⊕ Z) (Two R' V) Mat}
    (h : Cost.Ex E 0 (Port.low E R' (2 ^ 14) e f) (code y) p (sized (2 ^ 29)) (.keep 2) (192000 + 2 * (code y).size + 300 * π.g)) :
    Does R' E π l e f t (pair (Val.num 10) (code y)) (if y = rho then pure A else p) plantA 1 := by
  have e₀ : run E (ap .eq rest (.comp .fst planted)) (pair (pair (Val.num 10) (code y)) t) =
      pure (Val.num (if code y = t.snd.snd.fst.fst then 1 else 0), 3 + 9 + 1 + ((code y).size + t.snd.snd.fst.fst.size) + 1) := rfl
  rw [w, show (code (rho, A)).fst = code rho from rfl, size_fn y, size_fn rho] at e₀
  refine ⟨193051 + 300 * π.g, ?_, by rw [r.steps']; simp +ground only [size_fn y, Val.size]; omega⟩
  split_ifs with c
  · rw [if_pos (congrArg code c)] at e₀
    refine (ex_yes (n := 9) e₀ (by simp) ⟨.ret ⟨?_, le_rfl⟩⟩).mono (fun _ _ => id) (by omega)
    show sized _ A t.snd.snd.fst.snd
    rw [w]; exact ⟨rfl, (Core.size_mat A).trans (by norm_num)⟩
  · rw [if_neg fun q => c (Inj.out q)] at e₀
    exact (ex_no e₀ (h.after (k := 3) rfl)).mono (fun _ _ => id) (by rw [size_fn y]; omega)

section
variable {set : Chain.Cover} (w : ∀ y, t.snd.snd.snd.get (code y).path = (set y).elim (Val.num 0) (fun u => Val.num (2 * digits u + 1)) ∧
  (set y ≠ none → y.length = 832))
include w
theorem to_set (y : Bytes) : To' E (pair (pair (Val.num 9) (code y)) t) (.pair rest setX)
    (pair (code y) ((set y).elim (Val.num 0) fun u => Val.num (2 * digits u + 1))) (5 * (code y).size + 85) := by
  have s : Nat.size 6656 = 13 ∧ Nat.size 6657 = 13 := by decide +kernel
  have z := size_pack y
  have Y : To' E (pair (pair (Val.num 9) (code y)) t) rest (Val.num (Cost.pack y)) 3 := .now rfl
  have t1 := (Y.shr (.lit 6656)).eq (.lit 1)
  have := Nat.size_le_size (Nat.div_le_self (Cost.pack y) (2 ^ 6656))
  have c : (code y).size = (Cost.pack y).size + 1 := rfl
  have h1 := @Nat.size_le (Cost.pack y) 6657; have h2 := @Nat.lt_size 6656 (Cost.pack y)
  by_cases b : Cost.pack y / 2 ^ 6656 = 1
  · have t2 := Y.low (.lit 6657)
    rw [if_pos b] at t1; rw [Nat.mod_eq_of_lt (by omega)] at t2
    have t3 : To' E (pair (pair (Val.num 9) (code y)) t) (.comp .snd (.comp .snd (.comp .snd .snd))) t.snd.snd.snd 7 := .now rfl
    have t4 := t3.get t2
    rw [show t.snd.snd.snd.get (Val.num (Cost.pack y)).path = _ from (w y).1] at t4
    exact (Y.pair (t1.yes (by simp) t4)).le (by simp only [Val.size, Nat.size_one]; omega)
  · have q : set y = none := by_contra fun q => by have := (w y).2 q; omega
    rw [if_neg b] at t1; rw [q]
    exact (Y.pair (t1.no (.lit 0))).le (by simp only [Nat.size_one, Nat.size_zero]; omega)
omit w
theorem ex_flag {J : Port (Q' ⊕ Z) (Two R' V)} {o : Option Out} {p : Prog (Q' ⊕ Z) (Two R' V) Out} {r : Cost.Rep Out} {c c' : Code} {k : ℕ}
    (h : ∀ a, Cost.Ex E 0 J (pair u (Val.num (2 * digits a + 1))) (pure a) r c k) (h' : Cost.Ex E 0 J (pair u (Val.num 0)) p r c' n) :
    Cost.Ex E 0 J (pair u (o.elim (Val.num 0) fun a => Val.num (2 * digits a + 1))) (o.elim p pure) r (.ite flag c c') (max (k + 2057) (n + 8)) := by
  have test (x : ℕ) := (To'.now (E := E) (v := pair u (Val.num x)) (c := .snd) rfl).low (.lit 1)
  cases o with
  | none => obtain ⟨m, hm, q⟩ := test 0; exact (ex_no q h').mono (fun _ _ => id) (by simp only [Nat.size_one, Nat.size_zero] at hm; omega)
  | some a =>
    have := Nat.size_le.2 (show 2 * digits a + 1 < 2 ^ 2049 by have := digits_lt a; omega)
    obtain ⟨m, hm, q⟩ := test (2 * digits a + 1)
    exact (ex_yes q (fun q => by have := num.inj q; omega) (h a)).mono (fun _ _ => id) (by simp only [Nat.size_one] at hm; omega)
theorem ex_cell {J : Port (Q' ⊕ Z) (Two R' V)} (a : Out) :
    Cost.Ex E 0 J (pair u (Val.num (2 * digits a + 1))) (pure a) dig (ap .shr .snd (.num 1)) 2056 := by
  have := Nat.size_le.2 (show 2 * digits a + 1 < 2 ^ 2049 by have := digits_lt a; omega)
  have q := (To'.now (E := E) (v := pair u (Val.num (2 * digits a + 1))) (c := .snd) rfl).shr (.lit 1)
  rw [show (2 * digits a + 1) / 2 ^ 1 = digits a by omega] at q
  exact Ex.pure (h := (q.le (by simp only [Nat.size_one]; omega)).ev rfl)
include w
theorem does_keyH (r : Row l 0 (10415 :: 8 :: 3 :: r)) (y : Bytes) {p : Prog (Q' ⊕ Z) (Two R' V) Out}
    (h : Keeps R' E π e f p dig (hAt y).2 2048) : Does R' E π l e f t (pair (Val.num 9) (code y)) ((set y).elim p pure) keyH 0 := by
  obtain ⟨m, hm, run⟩ := to_set (E := E) w y
  refine ⟨_, (ex_top (n := 256) (ex_flag ex_cell (Ex.after (h (pair (Val.num 9) (code y)).size (by
    simp +ground only [hAt, Val.size]; omega)) rfl))).after run, ?_⟩
  rw [r.steps']; simp +ground only [hAt, Val.size]; omega
theorem does_sisH [T : Tolls E π.g] (r : Row l 0 (10415 :: 7 :: 2 :: r)) (y : Bytes) {e : Z → ℕ × Val} {f : (z : Z) → Val → V z} :
    Does (fun _ : Bytes => Out) E π l e f t (pair (Val.num 9) (code y))
      ((set y).elim (call (R := Two (fun _ : Bytes => Out) V) (.inl y)) pure) sisH 0 := by
  obtain ⟨m, hm, run⟩ := to_set (E := E) w y
  have ask : Cost.Ex E 0 (Port.low E (fun _ : Bytes => Out) (2 ^ 14) e f) (code y) (call (R := Two (fun _ : Bytes => Out) V) (.inl y))
      (sized (α := Out) (2 ^ 29)) .ask ((code y).size + (2 * π.g + byLength π.g (pair (Val.num 9) (code y)).size)) :=
    ⟨.ask rfl fun o _ q => .ret ⟨⟨q.1, q.2.trans (by norm_num)⟩, by
      rw [Nat.zero_add, byLength, mul_comm 2, ← mul_add]
      exact Nat.add_le_add_left ((T.hash _).trans (Nat.mul_le_mul_left _ (show (code y).size / 1088 + 2 ≤ _ by simp only [Val.size]; omega))) _⟩⟩
  refine ⟨_, (ex_flag (fun a => ex_top (n := 256) (ex_cell a)) (ask.after (k := 3) rfl)).after run, ?_⟩
  rw [r.steps']; simp +ground only [Val.size]; omega
end
end MoulinMajority.Counted.Forgery.Ans
