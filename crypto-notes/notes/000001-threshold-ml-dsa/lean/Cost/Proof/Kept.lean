import Cost.Statement.Kept
import Cost.Proof.Circuit.Run
import Cost.Proof.Bytes
/-! # Kept states: values of runs, and the controls -/
noncomputable section
namespace Cost.Ladder
open Classical Common Val Circuit Shape
open Data (code)
variable {α β : Type} {w : Val → Option Val} {E : Library} {c c' e : Code} {v u : Val} {k : ℕ}

theorem answered_bind (f : α → Run β) : ∀ p : Run α, answered w (p.bind f) = (answered w p).bind fun a => answered w (f a)
  | .ret _ => rfl | .draw .. => rfl | .ask (.inr _) _ => rfl
  | .ask (.inl x) g => by
    simp only [Prog.bind, answered, Option.bind_assoc]
    exact congrArg _ (funext fun r => answered_bind f (g r))
theorem value_comp (h : run E c' v = pure (u, k)) : value E w (.comp c c') v = value E w c u := by
  unfold value; rw [run, h]
  change (answered w (Prog.bind (run E c u) _)).map _ = _
  rw [answered_bind]; cases answered w (run E c u) <;> rfl
theorem value_ite (h : run E c v = pure (u, k)) : value E w (.ite c c' e) v = if u = num 0 then value E w e v else value E w c' v := by
  unfold value; rw [run, h]
  change (answered w (Prog.bind (if u = num 0 then run E e v else run E c' v) _)).map _ = _
  rw [answered_bind]; split_ifs
  · cases answered w (run E e v) <;> rfl
  · cases answered w (run E c' v) <;> rfl
theorem value_ask : value E w .ask v = w v := by
  change ((w v).bind fun r => some (r, v.size)).map _ = _
  cases w v <;> rfl
theorem value_pure (h : run E c v = pure (u, k)) : value E w c v = some u := by unfold value; rw [h]; rfl
theorem pure_of_answered : ∀ {p : Run β} {b}, answered (fun _ => none) p = some b → p = .ret b
  | .ret _, _, h => congrArg _ (Option.some.inj h) | .draw .., _, h => nomatch h
  | .ask (.inl _) _, _, h => nomatch h | .ask (.inr _) _, _, h => nomatch h

theorem block_eq {m y : ℕ} : y / 2 ^ (1088 * m) % 2 ^ 1088 = y % 2 ^ (1088 * (m + 1)) / 2 ^ (1088 * m) := by
  rw [Nat.mul_succ, pow_add, Nat.mod_mul_right_div_self]
theorem noLookAhead : NoLookAhead := fun C E m => by
  induction m with
  | zero => exact fun _ _ _ => rfl
  | succ m ih =>
    intro y y' h
    have d : 2 ^ (1088 * m) ∣ 2 ^ (1088 * (m + 1)) := pow_dvd_pow _ (by omega)
    rw [Chain.carry, Chain.carry, ih y y' (by rw [← Nat.mod_mod_of_dvd y d, h, Nat.mod_mod_of_dvd y' d]), block_eq, block_eq, h]
theorem size_le_whole : ∀ {t : Shape} {v : Val}, t.Holds v → v.size ≤ t.whole
  | known _, _, h => by cases h; simp [whole, text]
  | .table .., _, h => by cases h.1; simp only [whole, text]; omega
  | node a b, .pair _ _, h | cell _ a b, .pair _ _, h => by
    have := size_le_whole h.1; have := size_le_whole h.2
    simp only [whole, reads, text, Need.fst, Need.snd, Val.size] at *; omega
  | cell .., .num _, h => by have : _ ≤ _ := h; simp only [whole, reads, Need.cut, Val.size]; omega
theorem carryPaid : CarryPaid := fun L a g E M φ C q n n' s ⟨_, c, c0, h⟩ y => by
  have fits : silent.Fits (fun _ : Unit => Unit) E 0 := ⟨fun _ _ e => (nomatch e), fun _ _ _ e => nomatch e⟩
  have holds (m) : ∀ u ∈ C.carry E y m, (c m).Holds u := by
    induction m with
    | zero => rintro _ ⟨⟩; rw [c0]; rfl
    | succ m ih =>
      intro u hu
      obtain ⟨u₀, h₀, h₁⟩ := Option.bind_eq_some_iff.1 hu
      obtain ⟨r, h₂, rfl⟩ := Option.map_eq_some_iff.1 h₁
      obtain ⟨z, hz, e, -⟩ := (h m).1
      have p := pure_of_answered h₂
      have := lay_sound fits hz (v := pair (pair (num m) (num (y / 2 ^ (1088 * m) % 2 ^ 1088))) u₀)
        ⟨⟨rfl, Nat.size_le.2 (Nat.mod_lt _ (Nat.two_pow_pos _))⟩, ih _ h₀⟩ (by rw [Gives, p]; trivial)
      rw [Gives, p] at this
      exact e ▸ this
  intro m u hu
  obtain ⟨z, -, e, l⟩ := (h m).1
  have := size_le_whole (e ▸ holds (m + 1) u hu)
  omega
theorem resumed_at {m y : ℕ} (h : 1088 * m < y.size) : resume m y w (pair (num 0) (num (y / 2 ^ (1088 * m)))) = w (pair (num 0) (num y)) := by
  obtain ⟨z, e⟩ : ∃ z, y / 2 ^ (1088 * m) = z + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.div_pos (Nat.lt_size.1 h) (Nat.two_pow_pos _)).ne'
  rw [e, resume, ← e, Nat.mod_add_div]
theorem resume_congr {m y y' : ℕ} {w' : Val → Option Val} (h : ∀ z, w (pair (num 0) (num (y % 2 ^ (1088 * m) + 2 ^ (1088 * m) * z))) =
    w' (pair (num 0) (num (y' % 2 ^ (1088 * m) + 2 ^ (1088 * m) * z)))) : resume m y w = resume m y' w' := funext fun v => by
  unfold resume; split; exacts [h _, rfl]
theorem throughCarry : ThroughCarry := fun L a g E M φ C q n n' s ⟨_, c, _, h⟩ x x' m r lo hi e₁ e₂ e₃ => by
  obtain ⟨u, hu, v, a₁, a₂⟩ := ((h m).2 1081 (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)).2 (fun _ => r) x lo hi
  obtain ⟨u', hu', v', b₁, b₂⟩ := ((h m).2 1081 (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)).2 (fun _ => r) x' (e₁ ▸ lo) (e₁ ▸ hi)
  rw [← e₃] at hu'; cases hu.symm.trans hu'
  rw [← e₂, ← resume_congr (y := (code x).nat) (w := fun _ => some r) fun _ => rfl] at b₂
  cases a₂.symm.trans b₂
  exact a₁.trans b₁.symm
theorem rehashing : Rehashing := by
  refine ⟨fun L a g E φ C n n' s ⟨_, c, _, h⟩ => ?_, fun a g E s => ⟨rfl, fun _ => known (num 0), rfl, fun m =>
    ⟨⟨_, rfl, rfl, show 1 + 0 + 1 + 2688 + g ≤ g + 2690 by omega⟩, fun k hk => ⟨?_, fun w x lo _ => ⟨num 0, ?_, w (pair (num 0) (code x)), ?_, ?_⟩⟩⟩⟩⟩
  · let x : Bytes := List.replicate 136 255
    have s₁ : (code x).nat.size = 1089 := (size_pack x).trans (by rw [List.length_replicate])
    have low : (code x).nat % 2 ^ (1088 * 1) % 256 = 255 := by decide +kernel
    have H := fun w => ((h 1).2 1 (by decide)).2 w x (by omega) (by omega)
    obtain ⟨u, hu, r, a₁, a₂⟩ := H fun _ => num 0
    obtain ⟨u', hu', r', b₁, b₂⟩ := H fun v => if v = pair (num 0) (num ((code x).nat * 2 ^ 8)) then num 1 else num 0
    cases hu.symm.trans hu'
    have same : resume 1 (code x).nat (fun v => some (if v = pair (num 0) (num ((code x).nat * 2 ^ 8)) then num 1 else num 0)) =
        resume 1 (code x).nat fun _ => some (num 0) := resume_congr fun z => congrArg some (if_neg fun q => by
      have q := congrArg (· % 256) (num.inj (pair.inj q).2)
      have d : 2 ^ (1088 * 1) = 256 * 2 ^ 1080 := by rw [show 256 = 2 ^ 8 from rfl, ← pow_add]
      generalize (code x).nat % 2 ^ (1088 * 1) = i at *
      rw [d, Nat.mul_assoc] at q
      generalize 2 ^ 1080 * z = j at q
      omega)
    rw [same] at b₂
    cases a₂.symm.trans b₂
    rw [Option.mem_def, value_comp (u := pair (num 0) (num ((code x).nat * 2 ^ 8))) rfl, value_ask] at a₁ b₁
    rw [if_pos rfl] at b₁
    exact absurd (num.inj (Option.some.inj (a₁.trans b₁.symm))) (by decide)
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := (Finset.mem_Icc.1 hk).1; omega⟩
    have l := (Finset.mem_Icc.1 hk).2
    refine ⟨_, rfl, fun d => ?_⟩
    have z : (1 + max (j + 1 + 1) 3) / 1088 = 0 := by omega
    cases d <;> simp [Shape.value, Shape.bits, Shape.both, Shape.part, Shape.left, Shape.right, Shape.whole, Shape.reads, Shape.text, Shape.size,
      Lent.resumed, Need.cut, Need.fst, Need.snd, Val.size, z] <;> omega
  · clear * -
    induction m with
    | zero => rfl
    | succ m ih => rw [Chain.carry, Option.mem_def.1 ih]; rfl
  · rw [Option.mem_def, value_comp (u := pair (num 0) (code x)) rfl, value_ask]
  · rw [Option.mem_def, value_comp (u := pair (num 0) (num ((code x).nat / 2 ^ (1088 * m)))) rfl, value_ask]
    exact resumed_at lo
end Cost.Ladder
