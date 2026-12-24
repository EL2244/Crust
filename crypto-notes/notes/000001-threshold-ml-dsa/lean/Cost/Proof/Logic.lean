import Cost.Proof.List
/-! # Logic: propositions and Booleans -/
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Common Val
open Data (code)
variable {α β : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b d k m m' m'' n : ℕ}

/-! ## Logic -/
variable {p p' : Prop}
instance [h : Ev E v p (sized a) c m] : Ev E v (¬ p) (sized 2) (.ite c (.num 0) (.num 1)) (m + max 1 2 + 1) :=
  h.branch (fun _ => test_zero) (fun hp => ev_false fun e => e hp) ev_true
theorem Ev.test (h : Ev E v p (sized a) c m) (e : p ↔ p') : Ev E v p' (sized 2) c m := h.as fun _ u =>
  ⟨by rw [u.1, propext e], by rw [u.1]; simp only [code]; split_ifs <;> decide⟩
instance [h : Ev E v p (sized a) c m] [h' : Ev E v p' (sized b) c' m'] :
    Ev E v (p ∧ p') (sized 2) (.ite c c' (.num 0)) (m + max m' 1 + 1) :=
  h.branch (fun _ => test_zero) (fun hp => h'.test (by simp [hp])) fun hp => ev_false fun e => hp e.1
instance [h : Ev E v p (sized a) c m] [h' : Ev E v p' (sized b) c' m'] :
    Ev E v (p ∨ p') (sized 2) (.ite c (.num 1) c') (m + max 2 m' + 1) :=
  h.branch (fun _ => test_zero) (fun hp => ev_true (.inl hp)) fun hp => h'.test (by simp [hp])
/-- A quantifier over Fin n costs n tests. -/
instance evAll {f : Fin n → Prop} {N : ℕ} [hn : Up E v n N c' m']
    [h : ∀ i : Held (sized (wd N) : Rep (Fin n)), Ev E (pair v i.w) (f i.a) (sized b) c m] :
    Ev E v (∀ i, f i) (sized 2) (upToBy c' (.num 1) (.ite .snd (.comp c .fst) (.num 0)))
      (N * (1 + max (1 + m + 1) 1 + 1 + 2 * N.size + 17) + 2 + m' + 9) :=
  Ev.upToBy (x := True) (fun i s => sized 2 (∀ j : Fin n, j.val < i → f j) s) hn.ev (ev_true trivial)
    (fun _ u => by simpa using u) (fun i e s u => Ev.as (r := sized 2) (e := ∀ j : Fin n, j.val < i + 1 → f j)
      (Ev.branch (⟨_, _, rfl, u, le_rfl⟩ : Ev E (pair (pair v (num i)) s) (∀ j : Fin n, j.val < i → f j) (sized 2) .snd 1) (fun _ => test_zero)
        (fun hp => Ev.comp (e := ()) (r := fun _ t => t = pair v (num i)) ⟨_, 1, rfl, rfl, le_rfl⟩ fun _ t =>
          t ▸ (h (index ⟨i, e⟩ hn.ev.most)).test ⟨fun g j hj => by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with l | l
            exacts [hp j l, (show j = ⟨i, e⟩ from Fin.ext l) ▸ g], fun g => g _ (Nat.lt_succ_self i)⟩)
        fun hp => ev_false fun g => hp fun j hj => g j (by omega)) fun _ => id)
    fun _ u => by simpa using u
instance {f : Fin n → Prop} [h : Ev E v (¬ ∀ i, ¬ f i) (sized a) c m] : Ev E v (∃ i, f i) (sized 2) c m := h.test (by simp)
instance : Ev E v True (sized 2) (.num 1) 2 := ev_true trivial
instance : Ev E v False (sized 2) (.num 0) 1 := ev_false id
instance [h : Ev E v (¬ p ∨ p') (sized a) c m] : Ev E v (p → p') (sized 2) c m := h.test (by tauto)
instance : Inj Prop := ⟨fun p p' h => by
  have e : (if p then 1 else 0) = (if p' then 1 else 0) := Val.num.inj h
  by_cases hp : p <;> by_cases hp' : p' <;> simp_all⟩
instance : Small Prop 2 := ⟨fun p => by simp only [code]; split_ifs <;> decide⟩
instance [h : Ev E v (p = p') (sized a) c m] : Ev E v (p ↔ p') (sized 2) c m := h.test (by simp)
/-- The second test may use that the first passed. -/
theorem Ev.andThen (h : Ev E v p (sized a) c m) (h' : p → Ev E v p' (sized b) c' m') :
    Ev E v (p ∧ p') (sized 2) (.ite c c' (.num 0)) (m + max m' 1 + 1) :=
  h.branch (fun _ => test_zero) (fun hp => (h' hp).test (by simp [hp])) fun hp => ev_false fun e => hp e.1
instance : Ev E v () (sized 1) (.num 0) 1 := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩
instance : Inj Unit := ⟨fun _ _ _ => rfl⟩
instance : Small Unit 1 := ⟨fun _ => le_rfl⟩

/-! ## Booleans -/
variable {x y : Bool}
theorem code_bool (x : Bool) : code x = code (x = true) := by cases x <;> simp [code]
instance : Inj Bool := ⟨fun x y h => by cases x <;> cases y <;> first | rfl | cases h⟩
instance : Small Bool 2 := ⟨fun x => by cases x <;> decide⟩
/-- A Boolean from the test that it is true. -/
theorem Ev.bool (h : Ev E v p (sized a) c m) (e : x = true ↔ p) : Ev E v x (sized 2) c m :=
  (h.test e.symm).as fun _ u => ⟨u.1.trans (code_bool x).symm, u.2⟩
instance [h : Ev E v x (sized a) c m] : Ev E v (x = true) (sized 2) c m := h.as fun _ u =>
  ⟨u.1.trans (code_bool x), u.1 ▸ Small.out x⟩
instance [h : Ev E v (¬ x = true) (sized a) c m] : Ev E v (x = false) (sized 2) c m := h.test (by simp)
instance : Ev E v true (sized 2) (.num 1) 2 := (ev_true trivial).bool (by simp)
instance : Ev E v false (sized 2) (.num 0) 1 := (ev_false id).bool (by simp)
instance {d : PLift (Decidable p)} [h : Ev E v p (sized a) c m] : Ev E v (@decide p d.down) (sized 2) c m := h.bool (by simp)
instance [h : Ev E v (¬ x = true) (sized a) c m] : Ev E v (!x) (sized 2) c m := h.bool (by simp)
instance [h : Ev E v (x = true ∧ y = true) (sized a) c m] : Ev E v (x && y) (sized 2) c m := h.bool (by simp)
instance [h : Ev E v (x = true ∨ y = true) (sized a) c m] : Ev E v (x || y) (sized 2) c m := h.bool (by simp)
instance [h : Ev E v x (sized a) c m] : Ev E v x.toNat (sized 2) c m := h.as fun _ u => ⟨u.1, u.1 ▸ Small.out x⟩
instance {s t : α} {r} [h : Ev E v (if x = true then s else t) r c m] : Ev E v (cond x s t) r c m :=
  h.as fun _ u => by cases x <;> simpa using u
instance {d : PLift (BEq α)} [@LawfulBEq α d.down] {s t : α} [h : Ev E v (s = t) (sized a) c m] :
    Ev E v (@BEq.beq α d.down s t) (sized 2) c m := h.bool (@beq_iff_eq α d.down _ s t)
end Cost
