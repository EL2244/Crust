import Cost.Proof.Range.Procs
/-! # Range keys on the machine: the tests on deals and plans -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Cost.Nilas (size_fn size_nat dig_size vec_size code_pair code_some code_of_sized sized_of_code)
variable {α β : Type} {F : Form} {V : View F} {E : Library} {v : Val} {c c' c'' : Code} {a b m m' m'' n N W : ℕ}

theorem ev_part [Data α] [Data β] {x : α} {y : β} (h : Ev E v x asCode c m) (d : Code) (k : ℕ) (e : run E d (code x) = pure (code y, k) := by rfl) :
    Ev E v y asCode (.comp d c) (m + k + 1) := h.comp fun _ u => by subst u; exact ⟨_, _, e, rfl, le_rfl⟩
abbrev allCode (d c : Code) : Code := upToBy d (.num 1) (.ite .snd (.comp c .fst) (.num 0))
theorem ev_all {f : Fin n → Prop} (hn : Up E v n N c' m') (h : ∀ i, Ev E (pair v (code i)) (f i) (sized b) c m) :
    Ev E v (∀ i, f i) (sized 2) (allCode c' c) (N * (m + 2 * N.size + 21) + m' + 11) :=
  (evAll (hn := hn) (h := fun ⟨i, _, ok⟩ => by obtain ⟨rfl, -⟩ := ok; exact h i)).le (by
    rw [show 1 + max (1 + m + 1) 1 + 1 + 2 * N.size + 17 = m + 2 * N.size + 21 by omega]; omega)
theorem ev_table {f : Fin n → α} {r : Rep α} (hn : n ≤ N) (h : ∀ i, Ev E (pair v (code i)) (f i) r c m) :
    Ev E v f (table r) (upToBy (.num n) (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp c .fst)))) (N * (m + 4 * N.size + 28) + N.size + 11) :=
  (evTable (hn := up_num hn) (s := fun _ => r) (f := f) (h := fun ⟨i, _, ok⟩ => by obtain ⟨rfl, -⟩ := ok; exact h i)).le (by
    rw [show m + 2 * N.size + 11 + 2 * N.size + 17 = m + 4 * N.size + 28 by omega]; omega)
variable [h : Roomy F]
include h
theorem ev_counted {d : Deal V.G} {i : Party V.G} (hd : Ev E v d asCode c m) (hi : Ev E v i (sized 8) c' m') :
    Ev E v (i ∈ d.counted) (sized 2) (nth (.comp .fst c) c') (m + m' + 2000) :=
  ((ev_nth (f := fun j => decide (j ∈ d.counted)) ranges.2.1 (ev_part hd .fst 1) hi).as fun _ u =>
    ⟨u.trans ((code_bool _).trans (by simp)), u ▸ Small.out _⟩).le (by omega)
theorem ev_keyLot {d : Deal V.G} {i : Party V.G} (hd : Ev E v d asCode c m) (hi : Ev E v i (sized 8) c' m') :
    Ev E v (d.key i) (sized 14) (nth (.comp (.comp .fst (.comp .snd .snd)) c) c') (m + m' + 2000) :=
  (sized_of_code (ev_nth (f := d.key) ranges.2.1 (ev_part hd (.comp .fst (.comp .snd .snd)) 5) hi) (size_lot _)).le (by omega)
variable (F) in
/-- On (the code of a deal, the code of a dealer): the kept lots as a table. -/
theorem keptTable_made : Made 100 fun c => ∀ {V : View F} E (d : Deal V.G) (i : Party V.G), Ev E (pair (code d) (code i)) (listed d i) (table (sized 14)) c (2 ^ 20) := by
  obtain ⟨-, N, -, -, -, y, -⟩ := ranges (F := F)
  apply Exists.intro
  refine ⟨fun {V} E d i => ?_, ?_⟩
  · have row := ev_nth (E := E) (v := pair (code d) (code i)) (f := listed d) (i := i) N (rd (.comp .snd (.comp .snd (.comp .snd .fst))) 7 rfl)
      (rd (r := sized 8) .snd 1 ⟨rfl, size_party i⟩)
    exact ((ev_load (N := 8192) y row).as fun _ u n => ⟨u n, u n ▸ size_lot _⟩).le (by norm_num [size_log])
  · exact Sized.out.trans (by decide +kernel)
/-- The lots that a dealer keeps below place `ny`, as a list. -/
theorem ev_keptList {d : Deal V.G} {i : Party V.G} (t : Ev E v (listed d i) (table (sized 14)) c m) :
    Ev E v (List.ofFn fun n : Fin F.ny => d.kept i n) (many (sized 14) 8192) (stored F.ny c) (m + 1200000) :=
  (((t.as (e' := fun n : Fin F.ny => d.kept i n) (r' := table (sized 14)) fun _ u n => u n.castSucc).unload
    (hn := up_num (N := 8192) ranges.2.2.2.2.2.1.le)).as fun _ g => many_spine g ranges.2.2.2.2.2.1.le).le (by
      rw [show Nat.size 8192 = 14 by norm_num [size_log]]; omega)
variable (F) in
theorem rowOk_made : Made 300 fun c => ∀ {V : View F} E (d : Deal V.G) (i : Party V.G) z, Tidy d → table (sized 14) (listed d i) z → Ev E (pair (pair (code d) (code i)) z)
    ((d.key i).val < F.ks ∧ (∀ n, F.ks ≤ (d.kept i n).val) ∧ Set.InjOn (d.kept i) (Set.Iio F.ny)) (sized 2) c (2 ^ 22) := by
  obtain ⟨-, N, -, -, k, y, -, -, D⟩ := ranges (F := F)
  apply Exists.intro
  refine ⟨fun {V} E d i z t hz => ?_, ?_⟩
  · let u := pair (pair (code d) (code i)) z
    have ks {v} := ev_num (E := E) (v := v) F.ks 14 (by omega)
    have a := ev_not (ev_le ks ((ev_keyLot (v := u) (rd (.comp .fst .fst) 3 rfl) (rd (.comp .snd .fst) 3 ⟨rfl, size_party i⟩)).as (e' := (d.key i).val) fun _ => id))
    have b := ev_all (E := E) (v := u) (up_num (n := F.ny + 1) (N := 8192) y) fun n : Fin (F.ny + 1) => ev_le ks ((ev_get (rd (.comp .snd .fst) 3 hz)
      (rd (r := sized 14) .snd 1 ⟨rfl, size_nat (k := 13) (n.isLt.trans_le y)⟩)).as (e' := (listed d i n).val) fun _ => id)
    have c := (ev_keptList (E := E) (v := u) (ev_snd hz)).nodup
    have e₁ : (∀ n : Fin (F.ny + 1), F.ks ≤ (listed d i n).val) ↔ ∀ n, F.ks ≤ (d.kept i n).val := ⟨fun u n => by
      rcases le_total F.ny n with l | l
      exacts [t i n l ▸ u (Fin.last _), u ⟨n, Nat.lt_succ_of_le l⟩], fun u n => u n⟩
    have e₂ : (List.ofFn fun n : Fin F.ny => d.kept i n).Nodup ↔ Set.InjOn (d.kept i) (Set.Iio F.ny) := List.nodup_ofFn.trans
      ⟨fun u x hx y hy e => congrArg Fin.val (@u ⟨x, hx⟩ ⟨y, hy⟩ e), fun u x y e => Fin.ext (u x.isLt y.isLt e)⟩
    exact ((ev_and a (ev_and b c)).test (and_congr not_le (and_congr e₁ e₂))).le (by norm_num [size_log])
  · exact Sized.out.trans (by decide +kernel)
variable (F) in
theorem dealOk_made : Made 600 fun c => ∀ {V : View F} E (d : Deal V.G), Tidy d → Ev E (code d) d.Ok (sized 2) c (2 ^ 30) := by
  obtain ⟨-, N, -, -, k, y, -, -, D⟩ := ranges (F := F)
  apply Exists.intro
  refine ⟨fun {V} E d t => ?_, ?_⟩
  · have cnt := evCount (E := E) (v := code d) (g := fun j => j ∈ d.counted) (d := fun _ => ⟨inferInstance⟩) (hn := up_as F.N N) (h := fun ⟨i, _, ok⟩ => by
      obtain ⟨rfl, -⟩ := ok
      exact ev_counted (rd .fst 1 rfl) (rd .snd 1 ⟨rfl, size_party i⟩))
    have cnt' := cnt.as (r' := sized 9) (e' := #d.counted) fun w u => by
      have u : upto 128 #d.counted w := by simpa using u
      exact ⟨u.1, u.1 ▸ size_nat (k := 8) (u.2.trans_lt (by decide))⟩
    have all := ev_all (E := E) (v := code d) (up_num N) fun i => ((keptTable_made F).spec E d i).keep fun z hz => (rowOk_made F).spec E d i z t hz
    exact (ev_and (ev_le (ev_num F.G.D 6 (by omega)) cnt') all).le (by norm_num [size_log, wd_eq])
  · exact Sized.out.trans (by decide +kernel)
variable (F) in
theorem planOk_made : Made 300 fun c => ∀ {V : View F} E (π : Plan V.G), Ev E (code π) π.Ok (sized 2) c (2 ^ 26) := by
  obtain ⟨-, N, -, -, k, y, -, -, D⟩ := ranges (F := F)
  apply Exists.intro
  refine ⟨fun {V} E π => ?_, ?_⟩
  · have rs := plan_small π
    have up {v c m} (p : Ev E v π asCode c m) : Up E v (π.r + 1) 128 (ap .add (.comp (.comp .fst .snd) c) (.num 1)) (m + 20) := ⟨by
      have r : Ev E v π.r (sized 8) _ _ := sized_of_code (ev_part p (.comp .fst .snd) 3) (size_nat (k := 7) (by omega))
      exact ((inferInstance : Ev E v (π.r + 1) (sized _) _ _).upto rs).le (by omega)⟩
    have at' {v c m c' m'} (j : Fin (π.r + 1)) (p : Ev E v π asCode c m) (p' : Ev E v j asCode c' m') :=
      sized_of_code (ev_nth (f := π.P) (i := j) rs (ev_part p (.comp .fst (.comp .snd .snd)) 5)
        (sized_of_code p' (size_nat (k := 7) (j.isLt.trans_le rs)))) (size_party _)
    have a := ev_all (up (ev_id (r := asCode) rfl)) fun j => ev_counted (d := π.deal) (rd (.comp .fst .fst) 3 rfl) (at' j (rd .fst 1 rfl) (rd .snd 1 rfl))
    have b := ev_all (E := E) (v := code π) (up_num D) fun i : Fin V.G.D => (ev_not (ev_all (up (rd .fst 1 rfl)) fun j => ev_not (ev_same (p := π.P j = π.K i)
      (at' j (rd (.comp .fst .fst) 3 rfl) (rd .snd 1 rfl)) (sized_of_code (ev_nth (f := π.K) (i := i) D
        (rd (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))) 11 rfl) (rd (r := sized 7) (.comp .snd .fst) 3 ⟨rfl, size_place i⟩)) (size_party _))
      ⟨code_inj, congrArg _⟩))).test (p' := π.K i ∈ Set.range π.P) (by simp)
    exact (ev_and a b).le (by norm_num [size_log])
  · exact Sized.out.trans (by decide +kernel)
end Cost.Range
