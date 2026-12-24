import Model.PP.FactsPass
set_option linter.unusedSectionVars false
namespace E2E.PP.Snd
open Lean.Grind MM Fields Classical
open E2E.PE (mach Mach Inv Le inv_st st_le step_len take_prefix mem_hon)
attribute [local irreducible] Par.sendP Par.Form Par.test view

def SendInv (R : Par) (m : Nat) (ω ω' : Om) : Prop := ∀ i J t, (i ∈ R.S → List.length t < m) →
  R.sendP (view R.C ω' i J) i t = R.sendP (view R.C ω i J) i t
def Stop (R : Par) (m : Nat) (ω : Om) (t : RunSt) (x : RunIn) : Prop :=
  (∃ v, (R.step ω t x).1 = .disclose v) ∨ ∃ j ∈ R.S, m ≤ ((R.step ω t x).2.tr j).length
theorem emit_facts (R : Par) (ω : Om) (s : RunSt) (J : Join) (i : Id) (tr : List Reply) :
    (R.emit ω s J i tr).2.tr = upd s.tr i tr ∧ (R.emit ω s J i tr).2.join = s.join ∧ ∀ v, (R.emit ω s J i tr).1 ≠ .disclose v := by
  unfold Par.emit; dsimp only; split <;> exact ⟨rfl, rfl, fun _ e => by cases e⟩
section
variable {R : Par} (k : R.pk) {m : Nat} {ω ω' : Om} (x : SendInv R m ω ω') (hm : m ≤ 17)
include k x hm
theorem emit_eq (s : RunSt) (J : Join) {i : Id} {tr : List Reply} (ht : i ∈ R.S → tr.length < m) :
    R.emit ω' s J i tr = R.emit ω s J i tr := by
  have : ¬ (tr.length = R.stop i ∧ R.keeps i) := fun y => by
    have a := (keeps_iff k i).1 y.2; have := ht a; have := y.1; rw [stop_S k a] at this; omega
  unfold Par.emit; simp only [this, if_false, send_eq k, x i J tr ht]
theorem step_inv {t : RunSt} (hl : ∀ j ∈ R.S, (t.tr j).length < m) (q : RunIn) :
    (R.step ω' t q).2.tr = (R.step ω t q).2.tr ∧ (R.step ω' t q).2.join = (R.step ω t q).2.join ∧
    ((∃ v, (R.step ω' t q).1 = .disclose v) ↔ ∃ v, (R.step ω t q).1 = .disclose v) ∧
    (¬ Stop R m ω t q → R.step ω' t q = R.step ω t q) := by
  have all : R.step ω' t q = R.step ω t q → _ := fun e =>
    (⟨by rw [e], by rw [e], by rw [e], fun _ => e⟩ : (R.step ω' t q).2.tr = (R.step ω t q).2.tr ∧
      (R.step ω' t q).2.join = (R.step ω t q).2.join ∧
      ((∃ v, (R.step ω' t q).1 = .disclose v) ↔ ∃ v, (R.step ω t q).1 = .disclose v) ∧
      (¬ Stop R m ω t q → R.step ω' t q = R.step ω t q))
  cases q with
  | peek i J =>
    refine all ?_
    simp only [Par.step]; split
    · simp only [send_eq k, x i J [] fun c => by have := hl i c; simp; omega]
    · rfl
  | join i J =>
    refine all ?_
    simp only [Par.step]; split
    · exact emit_eq k x hm _ J fun c => by have := hl i c; simp; omega
    · rfl
  | reply i r =>
    cases e : t.join i with
    | none => exact all (by simp only [Par.step, e])
    | some J =>
      have own : R.Own ω' J i (t.tr i) r ↔ R.Own ω J i (t.tr i) r := by
        unfold Par.Own; simp only [send_eq k, x i J _ (hl i)]
      by_cases c : i ∈ R.S → (t.tr i ++ [r]).length < m
      · exact all (by simp only [Par.step, e, own, emit_eq k x hm _ J c])
      · have a := emit_facts R ω t J i (t.tr i ++ [r]); have a' := emit_facts R ω' t J i (t.tr i ++ [r])
        have iS : i ∈ R.S := Classical.byContradiction fun n => c fun y => absurd y n
        have b : m ≤ ((R.emit ω t J i (t.tr i ++ [r])).2.tr i).length := by
          rw [a.1]; simp only [upd, if_true]; exact Nat.le_of_not_lt fun y => c fun _ => y
        unfold Stop; simp only [Par.step, e, own]
        generalize R.emit ω t J i (t.tr i ++ [r]) = u at a b ⊢
        generalize R.emit ω' t J i (t.tr i ++ [r]) = u' at a' ⊢
        repeat' split
        all_goals first
          | exact ⟨rfl, rfl, Iff.rfl, fun _ => rfl⟩
          | exact ⟨by rw [a.1, a'.1], by rw [a.2.1, a'.2.1], ⟨fun ⟨v, z⟩ => absurd z (a'.2.2 v), fun ⟨v, z⟩ => absurd z (a.2.2 v)⟩,
              fun z => absurd (.inr ⟨i, iS, b⟩) z⟩
  | fin i =>
    unfold Stop; simp only [Par.step]
    repeat' split
    all_goals first
      | exact ⟨rfl, rfl, Iff.rfl, fun _ => rfl⟩
      | exact ⟨rfl, rfl, ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩, fun z => absurd (.inl ⟨_, rfl⟩) z⟩
end

section
variable (R : Par) (m : Nat) (adv : Skel.Hist RunIn RunOut → RunIn)
noncomputable def fz (ω : Om) : Nat → Skel.Hist RunIn RunOut
  | 0 => []
  | n + 1 => if Stop R m ω ((mach R).st ω (fz ω n)) (adv (fz ω n)) then fz ω n else (mach R).next adv ω (fz ω n)
noncomputable def aft (N : Nat) (ω : Om) : RunSt := (mach R).st ω ((mach R).next adv ω (fz R m adv ω N))
noncomputable def csAt (tr : Id → List Reply) : List Common :=
  if h : ∃ j, j ∈ R.S ∧ (tr j).length = m then (tr (choose h)).map (·.com) else []
variable {R m}
theorem inv_aft (N : Nat) (ω : Om) : Inv R ω (aft R m adv N ω) := inv_st R ω _
theorem fz_len (hm : 0 < m) (ω : Om) (n : Nat) : ∀ j ∈ R.S, (((mach R).st ω (fz R m adv ω n)).tr j).length < m := by
  induction n with
  | zero => exact fun _ _ => hm
  | succ n ih =>
    unfold fz; split
    · exact ih
    · rename_i c; exact fun j hj => Nat.lt_of_not_le fun z => c (.inr ⟨j, hj, z⟩)
theorem fz_inv (k : R.pk) {ω ω' : Om} (x : SendInv R m ω ω') (h0 : 0 < m) (hm : m ≤ 17) (n : Nat) :
    fz R m adv ω' n = fz R m adv ω n ∧ (mach R).st ω' (fz R m adv ω n) = (mach R).st ω (fz R m adv ω n) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have s := step_inv k x hm (fz_len adv h0 ω n) (adv (fz R m adv ω n))
    have e : Stop R m ω' ((mach R).st ω (fz R m adv ω n)) (adv (fz R m adv ω n)) ↔
        Stop R m ω ((mach R).st ω (fz R m adv ω n)) (adv (fz R m adv ω n)) := by unfold Stop; rw [s.1, s.2.2.1]
    unfold fz; rw [ih.1, ih.2]
    by_cases c : Stop R m ω ((mach R).st ω (fz R m adv ω n)) (adv (fz R m adv ω n))
    · rw [if_pos c, if_pos (e.2 c)]; exact ⟨rfl, ih.2⟩
    · rw [if_neg c, if_neg (mt e.1 c)]
      have := s.2.2.2 c
      constructor
      · unfold Mach.next; rw [ih.2]; exact congrArg (fun r : RunOut × RunSt => (_, r.1) :: _) this
      · show (R.step ω' ((mach R).st ω' _) _).2 = _
        rw [ih.2]; exact congrArg Prod.snd this
theorem aft_inv (k : R.pk) {ω ω' : Om} (x : SendInv R m ω ω') (h0 : 0 < m) (hm : m ≤ 17) (N : Nat) :
    (aft R m adv N ω').tr = (aft R m adv N ω).tr ∧ (aft R m adv N ω').join = (aft R m adv N ω).join := by
  have a := fz_inv adv k x h0 hm N
  have s := step_inv k x hm (fz_len adv h0 ω N) (adv (fz R m adv ω N))
  have e : aft R m adv N ω' = (R.step ω' ((mach R).st ω (fz R m adv ω N)) (adv (fz R m adv ω N))).2 := by
    show (R.step ω' ((mach R).st ω' _) _).2 = _
    rw [a.1, a.2]
  rw [e]; exact ⟨s.1, s.2.1⟩
theorem fz_exec (ω : Om) (n : Nat) :
    let S := fun τ => Stop R m ω ((mach R).st ω ((mach R).exec adv ω τ)) (adv ((mach R).exec adv ω τ))
    (fz R m adv ω n = (mach R).exec adv ω n ∧ ∀ τ, τ < n → ¬ S τ) ∨
    ∃ τ, fz R m adv ω n = (mach R).exec adv ω τ ∧ S τ ∧ ∀ τ', τ' < τ → ¬ S τ' := by
  intro S
  induction n with
  | zero => exact .inl ⟨rfl, fun _ c => absurd c (by omega)⟩
  | succ n ih =>
    unfold fz
    rcases ih with ⟨a, b⟩ | ⟨τ, a, b, c⟩
    · rw [a]; by_cases c : S n
      · rw [if_pos c]; exact .inr ⟨n, rfl, c, b⟩
      · rw [if_neg c]
        exact .inl ⟨rfl, fun τ z => if e : τ = n then e ▸ c else b τ (by omega)⟩
    · rw [a, if_pos b]; exact .inr ⟨τ, rfl, b, c⟩
theorem exec_suffix (ω : Om) {τ t : Nat} (z : τ ≤ t) : ∃ l, (mach R).exec adv ω t = l ++ (mach R).exec adv ω τ := by
  induction t with
  | zero => exact ⟨[], by rw [show τ = 0 by omega]; rfl⟩
  | succ t ih =>
    by_cases e : τ = t + 1
    · exact ⟨[], by rw [e]; rfl⟩
    · obtain ⟨l, e⟩ := ih (by omega)
      exact ⟨_ :: l, by show _ :: _ = _; rw [e]; rfl⟩

variable (k : R.pk) {N t0 : Nat} (ht : t0 < N) {ω : Om} {o : Sec} {cs : List Common} {first : Vec}
  (e : (R.step ω ((mach R).st ω ((mach R).exec adv ω t0)) (adv ((mach R).exec adv ω t0))).1 = .pass o cs first)
include k ht e
theorem aft_facts (h0 : 0 < m) (hm : m ≤ 16) :
    Le (aft R m adv N ω) ((mach R).st ω ((mach R).exec adv ω (t0 + 1))) ∧ (∃ j, j ∈ R.S ∧ ((aft R m adv N ω).tr j).length = m) ∧
    csAt R m (aft R m adv N ω).tr = (cs.take 16).take m := by
  have fp := first_pass k (inv_st R ω _) e
  have s0 : Stop R m ω _ _ := .inr ⟨_, (mem_hon.1 fp.2.2).1, by rw [pass_len k e]; omega⟩
  rcases fz_exec (R := R) (m := m) adv ω N with ⟨-, b⟩ | ⟨τ, a, b, c⟩
  · exact absurd s0 (b t0 ht)
  have hτ : τ ≤ t0 := Nat.le_of_not_lt fun x => c t0 x s0
  have eu : aft R m adv N ω = (mach R).st ω ((mach R).exec adv ω (τ + 1)) := by unfold aft; rw [a]; rfl
  obtain ⟨l, el⟩ := exec_suffix (R := R) adv ω (show τ + 1 ≤ t0 + 1 by omega)
  have le : Le (aft R m adv N ω) ((mach R).st ω ((mach R).exec adv ω (t0 + 1))) := by rw [eu, el]; exact st_le R ω l _
  have ex : ∃ j, j ∈ R.S ∧ ((aft R m adv N ω).tr j).length = m := by
    rcases b with ⟨v, b⟩ | ⟨j, hj, b⟩
    · rw [eu] at le
      exact absurd b (no_disclose k (inv_st R ω _) fp.1 (.inl le) v)
    · refine ⟨j, hj, Nat.le_antisymm ?_ (by rw [eu]; exact b)⟩
      have x := fz_len (R := R) adv h0 ω N j hj
      have y := step_len R ω ((mach R).st ω (fz R m adv ω N)) (adv (fz R m adv ω N)) j
      exact Nat.le_trans y x
  refine ⟨le, ex, ?_⟩
  unfold csAt; rw [dif_pos ex]
  have sp := (choose_spec ex).2
  generalize choose ex = j at sp
  have hj := (Inv.tr_hon (inv_aft (m := m) adv N ω) (j := j) fun x => by rw [x] at sp; simp at sp; omega).1
  have := fp.1.coms j hj
  have p := take_prefix (le.tr j) (Nat.le_of_eq sp.symm)
  rw [← this, List.take_take, Nat.min_eq_left hm, ← List.map_take]
  exact congrArg _ ((List.take_of_length_le (Nat.le_of_eq sp)).symm.trans p.symm)
theorem sh_final {j : Id} (hj : j ∈ R.hon R.places) :
    atS R ω (aft R 10 adv N ω) j = atS R ω ((mach R).st ω ((mach R).exec adv ω (t0 + 1))) j ∧
    atW R ω (aft R 10 adv N ω) j = atW R ω ((mach R).st ω ((mach R).exec adv ω (t0 + 1))) j ∧
    atQ R ω (aft R 10 adv N ω) j = atQ R ω ((mach R).st ω ((mach R).exec adv ω (t0 + 1))) j := by
  obtain ⟨le, ⟨i, iS, hi⟩, -⟩ := aft_facts adv k ht e (m := 10) (by omega) (by omega)
  obtain ⟨⟨J, eJ⟩, d, -⟩ := held_all k (inv_aft (m := 10) adv N ω) iS (by omega) j hj
  have p := take_prefix (le.tr j) d
  unfold atS atW atQ
  rw [viewAt_eq eJ, viewAt_eq (le.join j J eJ)]
  exact ⟨(onS_take R _ j _ (Nat.le_refl 9)).symm.trans ((congrArg _ p.symm).trans (onS_take R _ j _ (Nat.le_refl 9))),
    (onW_take R _ j _ (m := 9) (by omega)).symm.trans ((congrArg _ p.symm).trans (onW_take R _ j _ (by omega))),
    (onQ_take R _ j _ (m := 9) (by omega)).symm.trans ((congrArg _ p.symm).trans (onQ_take R _ j _ (by omega)))⟩
end

end E2E.PP.Snd
