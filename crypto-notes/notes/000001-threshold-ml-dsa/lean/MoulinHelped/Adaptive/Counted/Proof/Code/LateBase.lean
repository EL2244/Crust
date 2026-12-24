-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.LateBase`.
import MoulinHelped.Adaptive.Counted.Proof.Code.LateNeed
import MoulinHelped.Adaptive.Counted.Proof.Code.PlayMore
import MoulinHelped.Adaptive.Static.Proof.Simulation.FirstMake
open Common Cost Moulin MoulinMajority
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code.Late
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j m m' m'' n N β π : ℕ}

theorem fits_twin {x : Twin} (h : Ev E v x twin c m) : Ev E v x (fits 70 twin) (.comp (.pair .fst .snd) c) (m + 3 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, ⟨u, Nat.succ_le_succ (Nat.add_le_add u.1.2 u.2.2)⟩, le_rfl⟩
theorem ev_vals {x : Vals} (hn : Ev E v n (upto N) d j) (h : ∀ i : Held (upto N), i.a < n → Ev E (pair v i.w) (x i.a) twin c m)
    (h0 : ∀ i, n ≤ i → x i = 0) (e : N ≤ long := by decide) :
    Ev E v x vals (fill d (.comp (.pair .fst .snd) c)) (N * (m + 4 + 4 * N.size + 28) + j + 10) := by
  have hk : Bits N 24 := ⟨by rw [wd_eq]; exact Nat.succ_le_succ (Nat.size_le.2 (by unfold long at e; omega))⟩
  refine (ev_table_fits (r := fits 70 twin) hn (fun i l => fits_twin (h i l)) fun i l => h0 i l ▸ ⟨twin_zero, by decide⟩).as
    fun _ u => ⟨⟨fun i => (u.1 i).1, u.2.trans (by unfold long at e; omega)⟩, fun i l => h0 i ((hn.most.trans e).trans l)⟩
theorem ev_valsTo (n : ℕ) {x : Vals} (h : ∀ i : Held (upto n), Ev E (pair v i.w) (x i.a) twin c m)
    (h0 : ∀ i, n ≤ i → x i = 0) (e : n ≤ long := by decide) :
    Ev E v x vals (fill (.num n) (.comp (.pair .fst .snd) c)) (n * (m + 4 + 4 * n.size + 28) + (n.size + 1) + 10) :=
  ev_vals ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩ (fun i _ => h i) h0 e
theorem cut_zero {n : ℕ × ℕ} {x : Vals} {i : ℕ} (h : n.1 ≤ i) (h' : n.2 ≤ i) : cut n x i = 0 := by
  simp [cut, not_lt.2 h, not_lt.2 h']
scoped instance (priority := 430) {x : Vals} [h : Ev E v x vals c m] : Ev E v x (table twin) c m := h.as fun _ u => u.1.1
scoped instance {r r' : _root_.Cost.Rep Fp} {s s' : _root_.Cost.Rep Fq} [_root_.Cost.Sub r fp] [_root_.Cost.Sub r' fp] [_root_.Cost.Sub s fq] [_root_.Cost.Sub s' fq] : Join (_root_.Cost.both r s) (_root_.Cost.both r' s') twin :=
  .of inferInstance inferInstance
section
variable {x y : Vals} {i : ℕ} {r : _root_.Cost.Rep Twin} {p : ℕ × ℕ}
scoped instance [h : Ev E v (if i < p.1 then (x i).1 else 0, if i < p.2 then (x i).2 else 0) r c m] : Ev E v (cut p x i) r c m := h
scoped instance [h : Ev E v ((x (p.1 + i)).1, (x (p.2 + i)).2) r c m] : Ev E v (skip p x i) r c m := h
scoped instance [h : Ev E v (if i < p.1 then (x i).1 else (y (i - p.1)).1, if i < p.2 then (x i).2 else (y (i - p.2)).2) r c m] :
    Ev E v (cat p x y i) r c m := h
scoped instance {x : ℕ → Fp} [h : Ev E v (x i, (0 : Fq)) r c m] : Ev E v (ofP x i) r c m := h
scoped instance {x : ℕ → Fq} [h : Ev E v ((0 : Fp), x i) r c m] : Ev E v (ofQ x i) r c m := h
scoped instance [h : Ev E v (x i + y i) r c m] : Ev E v ((x + y) i) r c m := h
scoped instance [h : Ev E v (x i - y i) r c m] : Ev E v ((x - y) i) r c m := h
scoped instance {s : Twin} [h : Ev E v (s * y i) r c m] : Ev E v ((s • y) i) r c m := h
end
theorem ev_cell {x : Twin} {r} [h : Ev E v x r c m] [s : _root_.Cost.Sub r twin] : Ev E v x twin c m := h.into'

theorem ev_name (x : Output) (n : ℕ) (e : code x = num n := by rfl) (h : n < 16 := by decide) : Ev E v x (sized 5) (.num n) 5 :=
  ⟨_, _, rfl, ⟨e.symm, size_le_of_lt (d := 4) h⟩, size_le_of_lt (d := 4) h⟩
scoped instance : Ev E v Output.key (sized 5) (.num 0) 5 := ev_name _ 0
scoped instance : Ev E v Output.keyMask (sized 5) (.num 1) 5 := ev_name _ 1
scoped instance : Ev E v Output.tieMask (sized 5) (.num 2) 5 := ev_name _ 2
scoped instance : Ev E v Output.seedCoin (sized 5) (.num 3) 5 := ev_name _ 3
scoped instance : Ev E v Output.quotient (sized 5) (.num 4) 5 := ev_name _ 4
scoped instance : Ev E v Output.testBits (sized 5) (.num 5) 5 := ev_name _ 5
scoped instance : Ev E v Output.macKeys (sized 5) (.num 6) 5 := ev_name _ 6
scoped instance : Ev E v Output.tagTest (sized 5) (.num 7) 5 := ev_name _ 7
scoped instance : Ev E v Output.part (sized 5) (.num 8) 5 := ev_name _ 8
scoped instance : Ev E v Output.pad (sized 5) (.num 9) 5 := ev_name _ 9
scoped instance : Ev E v Output.wideMask (sized 5) (.num 10) 5 := ev_name _ 10
theorem ev_tagged (t : ℕ) (ht : t < 4) {x : Output} (e : code x = code (t, n)) (h : Ev E v n (sized b) c m) :
    Ev E v x (sized (b + 4)) (.pair (.num t) c) (m + 4) := (h.tag t fun _ u => ⟨by rw [e, u.1]; rfl, by
      have := u.2; have := Nat.size_le.2 (show t < 2 ^ 2 from ht); simp only [Val.size]; omega⟩).le
    (by have := Nat.size_le.2 (show t < 2 ^ 2 from ht); omega)
scoped instance [h : Ev E v n (sized b) c m] : Ev E v (Output.nonce n) (sized (b + 4)) (.pair (.num 0) c) (m + 4) := ev_tagged 0 (by decide) rfl h
scoped instance [h : Ev E v n (sized b) c m] : Ev E v (Output.cross n) (sized (b + 4)) (.pair (.num 1) c) (m + 4) := ev_tagged 1 (by decide) rfl h
scoped instance [h : Ev E v n (sized b) c m] : Ev E v (Output.noise n) (sized (b + 4)) (.pair (.num 2) c) (m + 4) := ev_tagged 2 (by decide) rfl h

section
variable {t : Task G} {i : Party G} [h : Var v (see t i) seen c n]
scoped instance : Ev E v t.parties seatSet (.comp (placeCode 0) c) (n + (2 * 0 + 1) + 1) := (h.out E).place 0 fun _ u => u.1
scoped instance : Ev E v t.f (upto 63) (.comp (placeCode 1) c) (n + (2 * 1 + 1) + 1) := (h.out E).place 1 fun _ u => u.2.1
scoped instance : Ev E v t.row row (.comp (placeCode 2) c) (n + (2 * 2 + 1) + 1) := (h.out E).place 2 fun _ u => u.2.2.1
scoped instance : Ev E v t.committee (sized 257) (.comp (placeCode 3) c) (n + (2 * 3 + 1) + 1) := (h.out E).place 3 fun _ u => u.2.2.2.1
scoped instance (priority := 1300) : Ev E v (i ∈ t.parties) (sized 2) (.comp (placeCode 4) c) (n + (2 * 4 + 1) + 1) :=
  (h.out E).place 4 fun _ u => u.2.2.2.2.1
scoped instance (priority := 1300) : Ev E v (weightIn t.dealers.toFinset i) twin (.comp (placeCode 5) c) (n + (2 * 5 + 1) + 1) :=
  (h.out E).place 5 fun _ u => u.2.2.2.2.2.1
scoped instance (priority := 1300) : Ev E v (weightIn t.parties i) twin (.comp (placeCode 6) c) (n + (2 * 6 + 1) + 1) :=
  (h.out E).place 6 fun _ u => u.2.2.2.2.2.2.1
scoped instance : Ev E v t.receivers seatSet (.comp (placeCode 7) c) (n + (2 * 7 + 1) + 1) := (h.out E).place 7 fun _ u => u.2.2.2.2.2.2.2.1
scoped instance (priority := 1300) : Ev E v t.testers seatSet (.comp (placeCode 8) c) (n + (2 * 8 + 1) + 1) :=
  (h.out E).place 8 fun _ u => u.2.2.2.2.2.2.2.2.1
scoped instance (priority := 1300) : Ev E v (i ∈ t.receivers) (sized 2) (.comp (placeCode 9) c) (n + (2 * 9 + 1) + 1) :=
  (h.out E).place 9 fun _ u => u.2.2.2.2.2.2.2.2.2.1
scoped instance (priority := 1300) : Ev E v (i ∈ t.testers) (sized 2) (.comp (placeCode 10) c) (n + (2 * 10 + 1) + 1) :=
  (h.out E).place 10 fun _ u => u.2.2.2.2.2.2.2.2.2.2.1
scoped instance (priority := 1300) : Ev E v (t.degree true) (upto 63) (.comp (placeCode 11) c) (n + (2 * 11 + 1) + 1) :=
  (h.out E).place 11 fun _ u => u.2.2.2.2.2.2.2.2.2.2.2.1
scoped instance (priority := 1300) : Ev E v (weightIn (firsts t) i) twin (.comp (placeCode 12) c) (n + (2 * 12 + 1) + 1) :=
  (h.out E).place 12 fun _ u => u.2.2.2.2.2.2.2.2.2.2.2.2.1
end

section
variable [Fair G] {t : Task G}
theorem old_seats (j : Party G) (e : j ∈ t.parties) : j ∈ seats t := by simp [seats, Task.partyList, e]
theorem new_seats (j : Party G) (e : j ∈ t.receivers) : j ∈ seats t := by simp [seats, Task.receiverList, e]
theorem f_old (h : t.Ok) : t.f + 1 ≤ #t.parties := (task_f h).2.2.1
theorem f_on {ρ : ℕ} (h : (G.members ρ).Nonempty) : G.f ρ + 1 ≤ #(G.members ρ) := by have := f_facts h; omega
theorem testers_seats (j : Party G) (e : j ∈ t.testers) : j ∈ seats t := by
  unfold Task.testers at e; split_ifs at e; exacts [old_seats j e, new_seats j e]
theorem testers_fit (h : t.Ok) : t.testers ⊆ G.members (far t) ∧ t.degree true + 1 ≤ #t.testers := by
  cases t with
  | reshare S key ρ =>
    rw [Task.testers, if_neg (show ¬ (Task.reshare S key ρ).receivers = ∅ from h.2.2.2.2.2.ne_empty)]; exact ⟨subset_rfl, f_on h.2.2.2.2.2⟩
  | _ => exact ⟨h.1, f_old h⟩
end
end MoulinHelped.Adaptive.Code.Late
