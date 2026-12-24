import MoulinMajority.Counted.Proof.Programs.AlgVals
open Common Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
variable {α : Type} {E : Library} {v w : Val} {c c' d : Code} {j k m m' n N : ℕ} {r : _root_.Cost.Rep α}

def macs (l : List (Twin × Twin)) : ℕ × ℕ :=
  ((l.map fun y => y.1.1.val * y.2.1.val).sum, (l.map fun y => y.1.2.val * y.2.2.val).sum)
theorem macs_cast (l : List (Twin × Twin)) : (l.map fun y => y.1 * y.2).sum = (((macs l).1 : Fp), ((macs l).2 : Fq)) := by
  induction l with
  | nil => simp [macs]; rfl
  | cons y l ih => rw [List.map_cons, List.sum_cons, ih]; ext <;> simp [macs]
theorem macs_le (l : List (Twin × Twin)) : (macs l).1 ≤ l.length * 2 ^ 88 ∧ (macs l).2 ≤ l.length * 2 ^ 46 := by
  have p (x : Fp) : x.val ≤ 2 ^ 44 := (ZMod.val_lt x).le.trans (by decide)
  have p' (x : Fq) : x.val ≤ 2 ^ 23 := (ZMod.val_lt x).le.trans (by decide)
  induction l with
  | nil => simp [macs]
  | cons y l ih =>
    have := Nat.mul_le_mul (p y.1.1) (p y.2.1); have := Nat.mul_le_mul (p' y.1.2) (p' y.2.2)
    simp only [macs, List.map_cons, List.sum_cons, List.length_cons] at *; omega
abbrev macSums : _root_.Cost.Rep (ℕ × ℕ) := _root_.Cost.both (sized 98) (sized 56)
theorem mac_made : Made 128 fun g => ∀ E (z : Held (_root_.Cost.both macSums (_root_.Cost.both twin twin))), Ev E z.w
    (z.a.1.1 + z.a.2.1.1.val * z.a.2.2.1.val, z.a.1.2 + z.a.2.1.2.val * z.a.2.2.2.val) (_root_.Cost.both (sized 99) (sized 57)) g 2940 :=
  ⟨_, fun E z => ((ev_pair Ev.wantCode Ev.wantCode).as fun _ q => ⟨sized_le (by decide) q.1, sized_le (by decide) q.2⟩).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem reduce_made : Made 128 fun g => ∀ E (z : Held macSums), Ev E z.w (((z.a.1 : Fp), (z.a.2 : Fq)) : Twin) twin g 5900 :=
  ⟨_, fun E z => (ev_twin inferInstance).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
abbrev dotCodeT (c c' : Code) : Code :=
  .comp reduce_made.code (walk c (.pair (.num 0) (.num 0)) (.comp mac_made.code (.pair (.comp .snd .fst) (atCell c'))))
theorem ev_dotT {l : List α} {f g : α → Twin} (h : Ev E v l (many r k) c m) (hk : k ≤ 256)
    (h' : ∀ z : Held r, z.a ∈ l → Ev E (pair v z.w) (f z.a, g z.a) (_root_.Cost.both twin twin) c' m') :
    Ev E v (l.map fun y => f y * g y).sum twin (dotCodeT c c') (m + k * (m' + 2983) + 5920) := by
  have e := macs_cast (l.map fun y => (f y, g y))
  rw [List.map_map] at e
  rw [show (l.map fun y => f y * g y).sum = _ from e]
  refine (call1 (f := fun z : ℕ × ℕ => (((z.1 : Fp), (z.2 : Fq)) : Twin)) (reduce_made.spec E)
    (Ev.walk (x := ((0, 0) : ℕ × ℕ)) (s₀ := _root_.Cost.both (sized 1) (sized 1)) (s₁ := macSums) (m'' := 3 + (5 + m' + 1) + 1 + 2940 + 1)
      (fun d s => macSums (macs (d.map fun y => (f y, g y))) s) h inferInstance
      (fun _ u => ⟨sized_le (by decide) u.1, sized_le (by decide) u.2⟩) (fun d y t e u s p q => ?_) fun _ => id)).le ?_
  · have b := macs_le ((d ++ [y]).map fun y => (f y, g y))
    have : (d ++ [y]).length ≤ 256 := by have := h.long; rw [e] at this; simp at this ⊢; omega
    rw [List.length_map] at b
    refine (call2 (f := fun (a : ℕ × ℕ) (b : Twin × Twin) => (a.1 + b.1.1.val * b.2.1.val, a.2 + b.1.2.val * b.2.2.val)) (mac_made.spec E)
      (Ev.soFar q) (h' ⟨y, u, p⟩ (by simp [e])).atCell).as fun _ o => ?_
    have e₁ : macs ((d ++ [y]).map fun y => (f y, g y)) = ((macs (d.map fun y => (f y, g y))).1 + (f y).1.val * (g y).1.val,
      (macs (d.map fun y => (f y, g y))).2 + (f y).2.val * (g y).2.val) := by simp [macs]
    rw [e₁] at b ⊢
    exact ⟨⟨o.1.1, o.1.1 ▸ size_lt.2 (by dsimp only at b ⊢; omega)⟩, o.2.1, o.2.1 ▸ size_lt.2 (by dsimp only at b ⊢; omega)⟩
  · have : k.size ≤ 9 := Nat.size_le.2 (by omega)
    have := Nat.mul_le_mul_left k (show 3 + (5 + m' + 1) + 1 + 2940 + 1 + k.size + 23 ≤ m' + 2983 by omega)
    omega
theorem many_has : ∀ {l : List α} {w x}, many r k l w → x ∈ l → ∃ u, r x u
  | y :: l, _, x, h, e => by
    obtain ⟨u, t, -, g, g'⟩ := h.split
    rcases List.mem_cons.1 e with rfl | e
    exacts [⟨u, g⟩, many_has g' e]
def combo (l : List (Twin × Vals)) : Vals := (l.map fun y => y.1 • y.2).sum
theorem combo_at (l : List (Twin × Vals)) (i : ℕ) : combo l i = (l.map fun y => y.1 * y.2 i).sum := by
  induction l with
  | nil => rfl
  | cons y l ih => simp only [combo, List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *; rw [ih]
theorem combo_made : Made 1024 fun g => ∀ E k N (n : ℕ) (l : List (Twin × Vals)) u w, k ≤ 256 → N ≤ longer → upto N n u →
    many (_root_.Cost.both twin (short n)) k l w → Ev E (pair u w) (combo l) (short N) g (N * (k * 3045 + 6051) + 11) :=
  ⟨_, fun E k N n l u w hk hN h h' => by
    refine (ev_short (⟨_, _, rfl, h, le_rfl⟩ : Ev E (pair u w) n (upto N) .fst 1) hN (fun i _ => combo_at l i.a ▸
      ev_dotT (f := fun y : Twin × Vals => y.1) (g := fun y : Twin × Vals => y.2 i.a) (⟨_, _, rfl, h', le_rfl⟩ : Ev E (pair (pair u w) i.w) l _ (.comp .snd .fst) 3) hk
        (c' := .pair (.comp .fst .snd) (ap .get (.comp .snd .snd) (.comp .snd .fst))) (m' := 62) fun z _ => ?a) fun i e => ?b).le (by
      rw [show 3 + k * (62 + 2983) + 5920 + 128 = k * 3045 + 6051 by omega])
    case a =>
      have a : Ev E (pair (pair (pair u w) i.w) z.w) z.a.1 twin (.comp .fst .snd) 3 := ⟨_, _, rfl, z.ok.1, le_rfl⟩
      have b : Ev E (pair (pair (pair u w) i.w) z.w) z.a.2 (table twin) (.comp .snd .snd) 3 := ⟨_, _, rfl, z.ok.2.1.1, le_rfl⟩
      have e : Ev E (pair (pair (pair u w) i.w) z.w) i.a (sized 24) (.comp .snd .fst) 3 :=
        ⟨_, _, rfl, sized_le (show wd longer ≤ 24 by decide +kernel) (upto_sized (i.place hN).ok), le_rfl⟩
      exact (ev_pair a (b.op .get e fun _ _ p p' => ⟨p'.1 ▸ p i.a, Nat.mul_le_mul_left 2 p'.2⟩)).le (by omega)
    case b =>
      rw [combo_at]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, p⟩ := many_has h' hy
      rw [p.2.2 i e, mul_zero], Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Counted.Programs
