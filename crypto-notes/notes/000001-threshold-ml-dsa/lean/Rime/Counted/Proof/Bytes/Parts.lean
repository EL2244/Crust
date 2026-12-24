import Cost.Proof.Switch
import Rime.Counted.Proof.Bytes.Defs
import Rime.Counted.Proof.Bytes.Write
open Cost Rime.Encoding
noncomputable section
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
namespace Rime.Counted.Strings
open Classical Finset Function Cost.Val
open Rime
open Common (Bytes Vec Fq)
open Rime.Encoding (digs wide)
open Cost.Data (code)
variable {α : Type} {x : Caps} {E : Library} {v : Val} {c : Code} {a b k m n : ℕ}

instance (priority := 100) hasSmall [Data α] [s : Cost.Small α b] {y : α} : Has (sized b) y (code y) := ⟨rfl, s.out y⟩
theorem hasAll [Data α] (y : α) (h : (code y).size ≤ a) : Has (sized a) y (code y) := ⟨rfl, h⟩
theorem hasList [Data α] [s : Cost.Small α b] (l : List α) (h : l.length ≤ k) : Has (many (sized b) k) l (code l) :=
  ⟨(many_code fun y _ => ⟨rfl, s.out y⟩).le h⟩
theorem hasFun [Data α] [s : Cost.Small α b] (f : Fin n → α) {N : ℕ} (h : n ≤ N) : Has (many (sized b) N) (List.ofFn f) (code f) :=
  hasList _ (by simpa using h)
theorem Ev.exactly [Data α] {y : α} (h : Ev E v y (sized a) c m) : Ev E v y exact c m := h.as fun _ u => u.1
theorem size_small (a : ℕ) : a.size ≤ a / 16 + 7 := by have := wd_small a; rw [wd_eq] at this; omega
theorem square_le (k : ℕ) : 160000 * k ≤ 314 * k ^ 2 + 20400000 ∧ 16000 * k ≤ 800 * k ^ 2 + 80000 := by
  constructor <;> nlinarith [sq_nonneg ((314 : ℤ) * k - 80000), sq_nonneg ((k : ℤ) - 10)]
def front (x : Caps) : Bytes := ([1, x.suite, .ofNat 256 x.ρ.t, .ofNat 256 x.ρ.n] : Bytes)
def frontCode (x : Caps) : Code := word (front x)
instance : Ev E v (front x) (sized 74) (frontCode x) 74 := ev_word (k := 9) _ (by simp [front])
instance : Cost.Sized (frontCode x) 74 := ⟨(Sized.out (c := word (front x))).trans (by simp [front])⟩
variable (h : x.ρ ∈ Rime.rows)
include h

theorem params_at : Made 1200 fun c => ∀ E a (p : Description x.G), (code p).size ≤ a →
    Ev E (code p) (input x.C.w (.description p)) exact c (8000 + 55 * a) := by
  apply Exists.intro; refine ⟨fun E a ⟨s, t⟩ hs => ?_, ?_⟩
  · change Val.size (pair (code s) (code (List.ofFn t))) ≤ a at hs; simp only [Val.size] at hs
    have hn := (row_small h).1; have := row_small h
    have l : 20739 * x.ρ.n ≤ (code (List.ofFn t)).size := by
      have : ∀ l : List (B 2592), 20739 * l.length ≤ (code l).size := fun l => by
        induction l with
        | nil => exact Nat.zero_le _
        | cons y l ih => change _ ≤ (code y).size + (code l).size + 1; rw [Witness.b_size, List.length_cons]; omega
      simpa using this (List.ofFn t)
    have := hasAll s (a := a) (by omega)
    have T : Ev E (pair (code s) (code (List.ofFn t))) ((List.ofFn t).flatMap B.bytes) (sized a) _ _ :=
      (Ev.joined (ev_snd (hasList (α := B 2592) (List.ofFn t) (k := x.ρ.n) (by simp)).out)).as fun _ u =>
        ⟨u.1, by rw [u.1, Cost.Met.bytes_size, Encoding.flat_len _ 2592 bytes_length, List.length_ofFn]; change 8 * (2592 * x.ρ.n) + 2 ≤ a; omega⟩
    have g : glue x.ρ.n 20738 ≤ 33 * a + 100 := by
      have := Nat.mul_le_mul_left x.ρ.n (show 6 * (x.ρ.n * 20738 + 2) + 2 * 20738 + 4 * wd (x.ρ.n * 20738 + 2) + 34 + x.ρ.n.size + 23 ≤ 664000 by
        have : wd (x.ρ.n * 20738 + 2) ≤ 18 := wd_eq _ ▸ size_lt.2 (by omega)
        have : x.ρ.n.size ≤ 3 := Nat.size_le.2 (by omega)
        omega)
      unfold glue; omega
    have U : Ev E (pair (code s) (code (List.ofFn t))) (s ++ (List.ofFn t).flatMap B.bytes) (sized a) _ _ :=
      (inferInstance : Ev E _ (s ++ (List.ofFn t).flatMap B.bytes) (sized _) _ _).as fun _ u => ⟨u.1, by
        rw [u.1, Cost.Met.bytes_size, List.length_append, Encoding.flat_len _ 2592 bytes_length, List.length_ofFn]
        rw [Cost.Met.bytes_size] at hs; change 8 * (s.length + 2592 * x.ρ.n) + 2 ≤ a; omega⟩
    have R := (inferInstance : Ev E (pair (code s) (code (List.ofFn t))) (Encoding.frame "rime/keygen/description"
      [front x ++ (Fin.ofNat 256 s.length :: (s ++ (List.ofFn t).flatMap B.bytes))]) (sized _) _ _)
    have := size_small a
    refine ((Ev.exactly R).as fun _ u => u.trans (congrArg code ?_)).le (by simp +ground only [wd_eq]; omega)
    simp only [front, input, paramsBytes, List.ofFn_eq_map, List.flatMap_map, List.append_assoc, List.cons_append]; rfl
  · exact Sized.out.trans (by decide +kernel)
omit h in
theorem entry_at : Made 8000 fun c => ∀ E k a (e : Entry x.G), (code e).size ≤ a → Few (x := x) k (.h (.entry e)) →
    Ev E (code e) (input x.C.w (.entry e)) exact c (strWork (x := x) (.h (.entry e)) + listWork (x := x) (.h (.entry e)) * k ^ 2 - 1000) := by
  apply Exists.intro (pick .fst [.id, _, _, _, _] 0); refine ⟨fun E k a e hs hk => ?_, ?_⟩
  · have := glue_le k; have := square_le k
    rcases e with ⟨s, t, u⟩ | ⟨s, t⟩ | ⟨s, t, u, r, i⟩ | s
    · have := hasList u (k := k) hk
      change Ev E (pair (num 1) (pair (code s) (pair (code t) (code u)))) _ _ _ _
      simp only [input, entryBytes]
      exact (Ev.pick (k := 1) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_false]; omega)
    · change Ev E (pair (num 2) (pair (code s) (code t))) _ _ _ _
      simp only [input, entryBytes, wire, show x.C.w = wire x.suite from rfl]
      exact (Ev.pick (k := 2) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_false]; omega)
    · have := hasList s (k := k) hk.1; have := hasList u (k := k) hk.2.1
      have : Has (maybe (both (sized 514) (many (sized 39937) 10))) i (code i) := ⟨by
        rcases i with _ | i
        exacts [rfl, ⟨rfl, ⟨rfl, Small.out i.1⟩, (many_code fun y _ => ⟨rfl, (Small.out y).trans (by decide +kernel)⟩).le (hk.2.2 i rfl)⟩]⟩
      change Ev E (pair (num 3) (pair (code s) (pair (code t) (pair (code u) (pair (code r) (code i)))))) _ _ _ _
      simp only [input, entryBytes, idsBytes, wire, show x.C.w = wire x.suite from rfl]
      exact (Ev.pick (k := 3) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_true]; omega)
    · change Ev E (pair (num 4) (code s)) _ _ _ _
      simp only [input, entryBytes]
      exact (Ev.pick (k := 4) (m := 1) rfl rfl (Ev.exactly inferInstance)).le (by simp +ground only [Heavy, strWork, listWork, if_false]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem pub_at : Made 8000 fun c => ∀ E k (P : Public x.G), Few (x := x) k (.h (.publicValues P)) →
    Ev E (code P) (input x.C.w (.publicValues P)) exact c (66000000 + 2 ^ 14 * k ^ 2) := by
  apply Exists.intro; refine ⟨fun E k ⟨s, t, u, r⟩ hk => ?_, ?_⟩
  · have := glue_le k; have := square_le k
    generalize e : (pieceSets x.G).map (fun C => Wide.of (r C)) = l
    generalize e' : List.ofFn u = i
    have : Has (many (sized 39937) 10) l (code l) := ⟨(many_code fun y _ => ⟨rfl, (Small.out y).trans (by decide +kernel)⟩).le
      (by rw [← e, List.length_map]; exact parts_le h)⟩
    have : Has (many (both (sized 514) (both (many (sized 514) k) (sized 20741))) 5) i (code i) := ⟨(many_code fun y hy =>
      ⟨⟨rfl, Small.out _⟩, (hasList _ (by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (e' ▸ hy); exact hk j)).out, rfl, Small.out _⟩).le
        (by rw [← e', List.length_ofFn]; exact (row_small h).1)⟩
    have R := (inferInstance : Ev E (pair (code s) (pair (code t) (pair (code i) (code l)))) (Encoding.frame "rime/keygen/public"
      [s.bytes ++ (t.bytes ++ ((i.flatMap fun y => y.1.bytes ++ (digs y.2.1 ++ y.2.2.elim [] B.bytes)) ++ l.flatMap Encoding.wide))]) (sized _) _ _)
    have cl : code l = code ((pieceSets x.G).map r) := by
      rw [← e]; induction pieceSets x.G with
      | nil => rfl
      | cons C l ih => exact congrArg₂ pair (code_of _) ih
    rw [cl, ← e'] at R
    refine ((Ev.exactly R).as fun _ u => u.trans (congrArg code ?_)).le ?_
    · subst e
      simp only [input, publicBytes, idsBytes, List.ofFn_eq_map, List.flatMap_map, List.append_assoc]; rfl
    · have g : ∀ b, glue 5 b ≤ 167 * b + 600 := fun b => by have := wd_small (5 * b + 2); unfold glue; simp +ground only; omega
      have := g (514 + (k * 514 + 2 + 20741))
      simp +ground only at this ⊢; omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Strings
