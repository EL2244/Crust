import Cost.Proof.List
/-! # Mat.app and image of Common.MLDSA, as they stand

Instance search finds the code and the count. A proved definition becomes an instance of its own, so later terms
call its code and do not unfold it. -/
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
namespace Cost
open Classical Common Val
open Data (code)
abbrev vec (n : ℕ) : Rep (Vec n Fq) := table (sized (wd q))
abbrev mat : Rep Mat := table (table (table (sized (wd q))))
theorem widths : Nat.size 256 = 9 ∧ Nat.size 8380417 = 23 ∧ Nat.size 5 = 3 ∧ Nat.size 6 = 3 ∧ Nat.size 1280 = 11 ∧
    Nat.size 1535 = 11 ∧ Nat.size 1536 = 11 ∧ Nat.size 0 = 0 ∧ Nat.size 1 = 1 := by decide +kernel

/-- One code gives A v for all A and v that are held as tables. -/
theorem app_tables : Made 495 fun c => ∀ (E : Library) (A : Mat) (x : Vec 5 Fq) (u w : Val) [Has mat A u] [Has (vec 5) x w],
    Ev E (pair u w) (A.app x) (vec 6) c 7775625238 :=
  ⟨_, fun _ _ _ _ _ _ _ => Ev.le (by unfold Mat.app ringMul; infer_instance) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance {E v c c' m m' A x r r'} [h : Ev E v A r c m] [h' : Ev E v x r' c' m'] [s : Sub r mat] [s' : Sub r' (vec 5)] :
    Ev E v (Mat.app A x) (vec 6) (.comp app_tables.code (.pair c c')) (m + m' + 1 + 7775625238 + 1) :=
  (h.two h').comp fun _ ⟨u, u', e, p, p'⟩ => by
    subst e; have : Has mat A u := ⟨s.out _ _ p⟩; have : Has (vec 5) x u' := ⟨s'.out _ _ p'⟩
    exact app_tables.spec E A x u u'

/-- One code gives A s1 + s2, for integers whose codes have at most b bits. -/
theorem image_tables : ∃ c : Code, (∀ (b : ℕ) (E : Library) (A : Mat) (s : Pair) (u w : Val) [Has mat A u]
    [Has (both (table (sized b)) (table (sized b))) s w], Ev E (pair u w) (image A s) (vec 6) c (7779246431 + 67584 * b)) ∧
    c.size ≤ 978 :=
  ⟨_, fun _ _ _ _ _ _ _ _ => Ev.le (by unfold image modq; infer_instance) (by norm_num [wd_eq, widths]; omega),
    Sized.out.trans (by decide +kernel)⟩

theorem listed_code {β : Type} [Data β] {n : ℕ} {r : Rep β} (h : ∀ x, r x (code x)) (f : Fin n → β) : listed r f (code f) :=
  ⟨_, code_listed f, fun _ => h _⟩
/-- The same on the trusted codes: from the code of (A, v) to the code of A v. -/
theorem app_codes : ∃ c : Code, (∀ (E : Library) (A : Mat) (x : Vec 5 Fq),
    Ev E (code (A, x)) (A.app x) (fun f w => w = code f) c 7776518633) ∧ c.size ≤ 804 :=
  ⟨_, fun E A x => Ev.le (by
    have one (y : Fq) : sized (wd q) y (code y) := ⟨rfl, Small.out y⟩
    have hA : Ev E (code (A, x)) A _ .fst 1 := ⟨_, _, rfl, listed_code (listed_code (listed_code one)) A, le_rfl⟩
    have hx : Ev E (code (A, x)) x _ .snd 1 := ⟨_, _, rfl, listed_code one x, le_rfl⟩
    have tA := hA.load fun _ => Ev.load inferInstance fun _ => Ev.load inferInstance fun _ => inferInstance
    have tx := hx.load fun _ => inferInstance
    exact Ev.store inferInstance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end Cost
