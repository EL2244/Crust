import Glaze.Game.Proof.Line.Plan
/-! # The round as code: reading the input -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open JointTest Heavy Spec Classical
open Finset hiding image
open Cost Cost.Val
open Cost.Ladder (size_log)
open Cost.Leak (ev_pair ev_eq)
open Cost.Nilas (lib)
open Cost.Short (sized_up ev_fst ev_ff ev_sf)
open Data (code)
variable {E : Library} {v w : Val} {k k' : Cost.Code} {a b m m' n : ℕ}

/-- An entry whose numbers have up to `B` bits. -/
def loose (B : ℕ) : Rep Entry := fun x w => both (both (table (int B)) (table (int B))) shifts ((x.κ, x.a), x.j, x.j') w
theorem loaded {α : Type} [Data α] [Fixed n] {f : Fin n → α} {r : Rep α} (h : Ev E v f (sized a) k m) (e : ∀ x, (code x).size ≤ a → r x (code x)) :
    Ev E v f (table r) (.comp .snd (upToBy (.num n) (.pair k (.num 0)) (loadRound .id)))
      (n * (1 + 2 * n.size + 23 + 2 * n.size + 17) + (m + 1 + 1) + wd n + 9 + 1 + 1) :=
  (h.as fun _ g => listed_of_code g e).load (hn := ⟨evFixedUpto⟩) fun z => ev_id z.ok
theorem parts_made : Cost.Made 550 fun k => ∀ E B (y : Ints 128 × Ints 257 × ZMod 32 × ZMod 32) w, sized B y w →
    Ev E w ((y.1, y.2.1), y.2.2) (both (both (table (int B)) (table (int B))) shifts) k 39000 :=
  ⟨_, fun E B y w p => by
    have : Has (sized B) y w := ⟨p⟩
    have h₁ := loaded (r := int B) (inferInstance : Ev E w y.1 (sized B) _ _) fun _ e => ⟨rfl, e⟩
    have h₂ := loaded (r := int B) (inferInstance : Ev E w y.2.1 (sized B) _ _) fun _ e => ⟨rfl, e⟩
    have h₃ := (inferInstance : Ev E w y.2.2.1 (sized B) _ _).tight (b := 7) ((Small.out _).trans (by decide +kernel))
    have h₄ := (inferInstance : Ev E w y.2.2.2 (sized B) _ _).tight (b := 7) ((Small.out _).trans (by decide +kernel))
    exact (Short.ev_both (Short.ev_both h₁ h₂) (Short.ev_both h₃ h₄)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem loose_made : Cost.Made 600 fun k => ∀ E B (o : Option Entry) w, sized B o w → Ev E w o (maybe (loose B)) k 40000 :=
  ⟨_, fun E B o w p => (Ev.caseOption id (ev_id (Sub.out (r' := maybe (sized B)) _ _ p)) (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E w none (maybe (loose B)) (.num 0) 1)
    fun z => ((ev_snd z.ok).comp fun u q => parts_made.spec E B (z.a.κ, z.a.a, z.a.j, z.a.j') u q).tag 1 fun _ u => ⟨rfl, u⟩).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem int_small {z : ℤ} {j : ℕ} (h : |z| < 2 ^ j) (p : int b z w) : int (j + 4) z w :=
  ⟨p.1, p.1 ▸ Cost.Ladder.code_int (by rw [Int.abs_eq_natAbs] at h; exact_mod_cast h)⟩
theorem entry_of {x : Entry} (p : loose b x w) (f : x.Fits) (s : Short x.κ) : entry x w :=
  ⟨⟨fun t => sized_up (by norm_num) (int_small (j := 15) ((s t).trans_lt (by split_ifs <;> norm_num)) (p.1.1 t)),
    fun t => sized_up (by norm_num) (int_small (j := 12) ((f t).trans_lt (by norm_num)) (p.1.2 t))⟩, p.2⟩

instance {i : ℕ} {h : i < n} [e : Ev E v i (sized b) k m] : Ev E v (⟨i, h⟩ : Fin n) (sized b) k m := e.fin rfl
theorem adjoint_made : Cost.Made 400 fun k => ∀ E (κ : Ints 128) w, small κ w → Ev E w (selfAdjoint κ) (table (int 33)) k 60000 :=
  ⟨_, fun E κ w p => have : Has small κ w := ⟨p⟩
    Ev.mono (r := table (sized _)) (by unfold selfAdjoint; infer_instance) (fun _ y i => sized_up (by decide +kernel) (y i)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem squares_made : Cost.Made 1500 fun k => ∀ E (s c : Ints 256) u w, table (int 33) s u → small c w →
    Ev E (.pair u w) (∑ t, polyMul s c t ^ 2) (int 200) k 300000000 :=
  ⟨_, fun E s c u w p p' => have : Has (table (int 33)) s u := ⟨p⟩; have : Has small c w := ⟨p'⟩
    Ev.mono (r := sized _) (by unfold polyMul; infer_instance) (fun _ => sized_up (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem b_small {ρ : Row} (hρ : ρ ∈ rows) : (ρ.b ^ 2).natAbs < 2 ^ 40 :=
  Qty.b_eq hρ ▸ (by decide +kernel : ∀ ρ ∈ rows, (Qty.bAt ρ Qty.lnHi ^ 2).natAbs < 2 ^ 40) ρ hρ
theorem room_made {ρ : Row} (hρ : ρ ∈ rows) : Cost.Made 3000 fun k => ∀ E c x u w, chal c u → entry x w →
    Ev E (.pair u w) (∑ i, x.a i ^ 2 ≤ 4101 ^ 2 ∧ 0 ≤ x.room ρ c) (sized 2) k 309000000 :=
  ⟨_, fun E c x u w p q => by
    have κ' : Ev E (.pair u w) x.κ small (.comp .fst (.comp .fst .snd)) 5 := ⟨_, _, rfl, q.1.1, le_rfl⟩
    have a' : Ev E (.pair u w) x.a small (.comp .snd (.comp .fst .snd)) 5 := ⟨_, _, rfl, q.1.2, le_rfl⟩
    have t := a'.once (f := fun a : Ints 257 => ∑ i, a i ^ 2 ≤ 4101 ^ 2) (r' := sized 2) fun _ => inferInstance
    have := (κ'.comp (adjoint_made.spec E _)).via (ev_fst p) (squares_made.spec E _ c)
    have := (const_made (b_small hρ)).spec E (.pair u w)
    exact (t.andThen fun _ => (inferInstance : Ev E (.pair u w) (0 ≤ ρ.b ^ 2 - ∑ t, polyMul (selfAdjoint x.κ) c t ^ 2) (sized 2) _ _)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
/-- On (the challenge, the entry). -/
theorem small_made {ρ : Row} (hρ : ρ ∈ rows) : Cost.Made 4000 fun k => ∀ E B c x u w, chal c u → loose B x w →
    Ev E (.pair u w) (Small ρ c x) (sized 2) k (310000000 + 2 ^ 12 * B) :=
  ⟨_, fun E B c x u w p p' => by
    have κ : Ev E (.pair u w) x.κ (table (int B)) (.comp .fst (.comp .fst .snd)) 5 := ⟨_, _, rfl, p'.1.1, le_rfl⟩
    have a : Ev E (.pair u w) x.a (table (int B)) (.comp .snd (.comp .fst .snd)) 5 := ⟨_, _, rfl, p'.1.2, le_rfl⟩
    have f := (a.once (f := fun a : Ints 257 => ∀ t, |a t| ≤ 3280) (r' := sized 2) fun _ => inferInstance).le (n := 100000 + 1100 * B) (by
      norm_num [wd_eq, size_log]; omega)
    have s := (κ.once (f := fun κ : Ints 128 => ∀ t, |κ t| ≤ if t = 0 then 29524 else 364) (r' := sized 2) fun _ => inferInstance).le (n := 100000 + 1100 * B) (by
      norm_num [wd_eq, size_log]; omega)
    exact (f.andThen fun hf => s.andThen fun hs => (room_made hρ).spec E c x u w p (entry_of p' hf hs)).le (by omega),
    Sized.out.trans (by decide +kernel)⟩

/-- The entries of the cheaters. -/
def cheats {ρ : Row} (C : Finset (Party ρ)) (e : Party ρ → Option Entry) (l : Party ρ) : Option Entry := if l ∈ C then e l else none
abbrev Read (ρ : Row) := ((Party ρ → Prop) × (Party ρ → Option Entry)) × Chal × ℕ
abbrev held (ρ : Row) (B : ℕ) : Rep (Read ρ) := both (both (table (sized 2)) (table (maybe (loose B)))) (both chal (upto 7))
theorem rows_small : ∀ ρ ∈ rows, ρ.N ≤ 20 ∧ ρ.m ≤ 7 ∧ tilt ρ ≤ 100 := by decide +kernel
theorem read_made {ρ : Row} (hρ : ρ ∈ rows) : Cost.Made 1200 fun k => ∀ E (C : Finset (Party ρ)) e c h, h ≤ 7 → Fit c →
    Ev E (input C e c h) (((fun l => l ∈ C, e), c, h) : Read ρ) (held ρ (input C e c h).size) k 1000000 := by
  have n := (rows_small ρ hρ).1
  have s : ρ.N.size ≤ 5 := Nat.size_le.2 (by omega)
  have : Fixed ρ.N := ⟨⟩
  apply Exists.intro
  refine ⟨fun E C e c h h7 f => ?_, ?_⟩
  · obtain ⟨B, hB⟩ : ∃ B, B = (input C e c h).size := ⟨_, rfl⟩
    rw [← hB]
    have le : (code (fun l => l ∈ C)).size + ((code e).size + ((code c).size + (h.size + 1) + 1) + 1) + 1 = B := hB.symm
    have h₁ := loaded (r := sized 2) (⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩ : Ev E (input C e c h) (fun l => l ∈ C) (sized _) .fst 1) fun x _ => ⟨rfl, Small.out x⟩
    have h₂ := ((⟨_, _, rfl, ⟨rfl, by change (code e).size ≤ _; omega⟩, le_rfl⟩ : Ev E (input C e c h) e (sized B) (.comp .fst .snd) 3).as
      fun _ g => listed_of_code (r := sized B) g fun _ e => ⟨rfl, e⟩).load (hn := ⟨evFixedUpto⟩) fun z => loose_made.spec E B z.a z.w z.ok
    have h₃ := (loaded (r := fun x w => w = code x) (⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩ : Ev E (input C e c h) c (sized _) (.comp .fst (.comp .snd .snd)) 5)
      fun _ _ => rfl).as (r' := chal) (e' := c) fun _ g t => sized_up (by norm_num) (int_small (j := 1) ((f.2.2 t).trans_lt (by norm_num)) ⟨g t, le_rfl⟩)
    have h₄ : Ev E (input C e c h) h (upto 7) (.comp .snd (.comp .snd .snd)) 5 := ⟨_, _, rfl, ⟨rfl, h7⟩, le_rfl⟩
    refine (ev_pair (ev_pair h₁ h₂) (ev_pair h₃ h₄)).le ?_
    have := Nat.mul_le_mul n (show 40000 + 2 * ρ.N.size + 23 + 2 * ρ.N.size + 17 ≤ 41000 by omega)
    have := Nat.mul_le_mul n (show 1 + 2 * ρ.N.size + 23 + 2 * ρ.N.size + 17 ≤ 100 by omega)
    norm_num [wd_eq, size_log] at *; omega
  · exact Sized.out.trans (by generalize ρ.N.size = j at s ⊢; norm_num [size_log]; omega)
/-- The test on the entries. -/
theorem entries_made {ρ : Row} (hρ : ρ ∈ rows) : Cost.Made 4500 fun k => ∀ E B (x : Read ρ) w, held ρ B x w →
    Ev E w (∀ l, x.1.1 l → ∃ y ∈ x.1.2 l, Small ρ x.2.1 y) (sized 2) k (6300000000 + 2 ^ 17 * B) := by
  have n := (rows_small ρ hρ).1
  have s : ρ.N.size ≤ 5 := Nat.size_le.2 (by omega)
  have : Fixed ρ.N := ⟨⟩
  apply Exists.intro
  refine ⟨fun E B x w p => ?_, ?_⟩
  · have : Has _ x w := ⟨p⟩
    have one := fun i : Cost.Held (sized (wd ρ.N) : Rep (Fin ρ.N)) =>
      have a := (inferInstance : Ev E (.pair w i.w) (x.1.1 i.a) (sized 2) _ _)
      have b := (Ev.caseOption (fun o : Option Entry => ∃ y ∈ o, Small ρ x.2.1 y) (inferInstance : Ev E (.pair w i.w) (x.1.2 i.a) (maybe (loose B)) _ _)
        (ev_false (by simp)) fun z => ((inferInstance : Ev E (.pair (.pair w i.w) z.w) x.2.1 chal _ _).via (ev_snd z.ok)
          ((small_made hρ).spec E B _ _)).test (by simp))
      (a.branch (e := x.1.1 i.a → ∃ y ∈ x.1.2 i.a, Small ρ x.2.1 y) (fun _ => test_zero) (fun h => b.test (by simp [h])) fun h => ev_true fun g => (h g).elim).le
        (n := 310001000 + 2 ^ 12 * B) (by simp only [wd_eq]; omega)
    refine (evAll (hn := ⟨evFixedUpto⟩) (h := one)).le ?_
    have := Nat.mul_le_mul n (show 1 + max (1 + (310001000 + 2 ^ 12 * B) + 1) 1 + 1 + 2 * ρ.N.size + 17 ≤ 310002000 + 2 ^ 12 * B by omega)
    simp only [wd_eq]; omega
  · exact Sized.out.trans (by generalize ρ.N.size = j at s ⊢; norm_num [size_log]; omega)
/-- Entries that passed the test. -/
def good (ρ : Row) (c : Chal) : Rep Entry := fun x w => entry x w ∧ Small ρ c x
abbrev ready (ρ : Row) : Rep ((Party ρ → Option Entry) × Chal × ℕ) := fun x w => both (table (maybe (good ρ x.2.1))) (both chal (upto 7)) x w
theorem ready_made {ρ : Row} (hρ : ρ ∈ rows) : Cost.Made 300 fun k => ∀ E B (C : Finset (Party ρ)) e c h w, held ρ B ((fun l => l ∈ C, e), c, h) w →
    (∀ l ∈ C, ∃ y ∈ e l, Small ρ c y) → Ev E w (cheats C e, c, h) (ready ρ) k 5000 := by
  have n := (rows_small ρ hρ).1
  have s : ρ.N.size ≤ 5 := Nat.size_le.2 (by omega)
  have : Fixed ρ.N := ⟨⟩
  apply Exists.intro
  refine ⟨fun E B C e c h w p all => ?_, ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x : Read ρ, x = ((fun l => l ∈ C, e), c, h) := ⟨_, rfl⟩
    have : Has (held ρ B) x w := ⟨hx ▸ p⟩
    have one := fun i : Cost.Held (sized (wd ρ.N) : Rep (Fin ρ.N)) =>
      have a := (inferInstance : Ev E (.pair w i.w) (x.1.1 i.a) (sized 2) _ _)
      have b := (inferInstance : Ev E (.pair w i.w) (x.1.2 i.a) (maybe (loose B)) _ _)
      (a.branch (e := cheats C e i.a) (r := maybe (good ρ c)) (m'' := 1) (c'' := .num 0) (fun _ => test_zero) (fun g => b.as fun u q => by
        subst hx
        obtain ⟨y, hy, sm⟩ := all _ g
        rw [cheats, if_pos g]; dsimp only at q; rw [show e i.a = some y from hy] at q ⊢
        exact ⟨q.1, entry_of q.2 sm.1 sm.2.1, sm⟩) fun g => ⟨_, _, rfl, by subst hx; rw [cheats, if_neg g]; rfl, le_rfl⟩).le (n := 100) (by simp only [wd_eq]; omega)
    refine ((ev_pair (evTable (hn := ⟨evFixedUpto⟩) (s := fun _ => maybe (good ρ c)) (h := one)) (⟨_, _, rfl, p.2, le_rfl⟩ : Ev E w (c, h) (both chal (upto 7)) .snd 1)).as
      (e' := (cheats C e, c, h)) (r' := ready ρ) fun _ q => q).le ?_
    have := Nat.mul_le_mul n (show 100 + 2 * ρ.N.size + 11 + 2 * ρ.N.size + 17 ≤ 200 by omega)
    simp only [wd_eq]; omega
  · exact Sized.out.trans (by generalize ρ.N.size = j at s ⊢; norm_num [size_log]; omega)

end Glaze.Game.Line
