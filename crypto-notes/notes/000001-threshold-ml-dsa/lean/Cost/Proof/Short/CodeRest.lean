import Cost.Proof.Short.CodeDraw
import Cost.Proof.EachMore
/-! # From the centre to the rest, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2000
namespace Cost.Short
open Classical Common Common.Ladder ShortLived Val Cost.Mldsa Cost.Ladder Finset
open Data (code)
variable {O : Oracles} {v : Val}

theorem place_made : Made 200 fun k => ∀ E (x : ℤ) w, sized 1800 x w → Ev E w (x % 16).toNat (sized 8) k 18400 :=
  ⟨_, fun E x w p => have : Has _ x w := ⟨p⟩
    ((inferInstance : Ev E w (x % 16).toNat (sized _) _ _).tight (Nat.succ_le_succ (Nat.size_le.2 (show _ < 2 ^ 7 by omega)))).le
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem shift_made : Made 300 fun k => ∀ E (x t : ℤ) u w, sized 1800 x u → sized 40 t w → Ev E (pair u w) (t + x / 16) (sized 1800) k 40500 :=
  ⟨_, fun E x t u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ t w := ⟨p'⟩
    refine ((inferInstance : Ev E (pair u w) (t + x / 16) (sized _) _ _).tight ((code_int (b := 1796) ?_))).le (by decide +kernel)
    have a := (size_int x).1; have b := (size_int t).1
    have a' : x.natAbs < 2 ^ 1797 := Nat.size_le.1 (by have := p.1 ▸ p.2; omega)
    have b' : t.natAbs < 2 ^ 37 := Nat.size_le.1 (by have := p'.1 ▸ p'.2; omega)
    have e : 2 ^ 1797 = 2 * 2 ^ 1796 := by rw [← pow_succ']
    have e' : 2 ^ 40 ≤ 2 ^ 1796 := Nat.pow_le_pow_right two_pos (by decide)
    generalize 2 ^ 1796 = N at *; omega, Sized.out.trans (by decide +kernel)⟩
theorem step_made (f : ℝ → PMF ℤ) (B : ℕ) [Fact (B < q)] : Made (16 * ((2 * B + 1) * 259) + 4600) fun k => ∀ (O : Oracles) (x : ℤ) w,
    sized 1800 x w → Ex O.library 0 O.port w (sample (step f B x)) (sized 1800) k ((2 * B + 1) * 888 + 60000) := by
  let F (t : ℕ) : Code := tabCode (f (t / 16)) B
  refine ⟨.comp shift_made.code (.pair .id (.comp (switch F 15) (.pair place_made.code .id))), fun O x w p => ?_, ?_⟩
  · have e : ((x % 16 : ℤ) : ℝ) = ((x % 16).toNat : ℕ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    have d : Ex O.library 0 O.port w (sample (tab (f (((x % 16).toNat : ℕ) / 16)) B)) (sized 40) _ _ :=
      Ex.from ((place_made.spec _ x w p).two (ev_id p)) (n' := (2 * B + 1) * 888 + 420 + 16 * (3 * wd 15 + 5)) (c' := switch F 15)
        fun _ ⟨_, u, e₁, e₂, _⟩ => ⟨by
          obtain ⟨d, hd, e⟩ := run_switch (E := O.library) (v := u) (f := F) (t := (x % 16).toNat) 15 (by omega)
          rw [e₁, e₂.1]; change Sim _ _ _ _ (run _ _ (pair (num (x % 16).toNat) u)); rw [e]
          exact (evTab (O := O) (v := u)).out.right _ fun _ _ _ u => ⟨u.1, by have := u.2; simp only; omega⟩⟩
    have d' := Ex.map (f := (· + x / 16)) (s := fun _ => sized 1800) (h := d) (h' := fun z => shift_made.spec _ x z.a w z.w p z.ok)
    rw [step, e]
    refine (Ex.alike (alike_map _ _) d').mono (fun _ _ => id) ?_
    have : wd 15 = 5 := by decide +kernel
    omega
  · have := size_switch (f := F) (s := (2 * B + 1) * 259 + 240) 15 fun t _ => Sized.out
    have := Sized.out (c := shift_made.code); have := Sized.out (c := place_made.code)
    have : wd 15 = 5 := by decide +kernel
    simp only [Code.size]; omega
abbrev rounding (O : Oracles) (x : ℤ) : Prog O.Q O.R (ℤ ⊕ ℤ) := Sum.inl <$> sample (step (fun u => gauss 3.2 u) 60 x)
theorem chain_rounds : ∀ j x, Alike (sample (chain j x)) (rounds (rounding O) id j x) ∧ Mute (rounds (rounding O) id j x)
  | 0, x => ⟨.sure x _, trivial⟩
  | j + 1, x => ⟨(alike_bind _ _).trans (Alike.bind_right _ fun y => (chain_rounds j y).1), fun y => (chain_rounds j y).2⟩
theorem rest_made (a : ℝ) : Made 2089700 fun k => ∀ (O : Oracles) (x : ℤ) w,
    sized 1800 x w → Ex O.library 0 O.port w (sample (restOf a x)) (sized 1800) k 10960000 := by
  apply Exists.intro
  refine ⟨fun O x w p => ?_, ?_⟩
  · have one (z : Held (sized 1800 : Rep ℤ)) : Ex O.library 0 O.port (pair w z.w) (rounding O z.a) (either (sized 1800) (sized 1800)) _ _ :=
      Ex.map (s := fun _ => either (sized 1800) (sized 1800)) (h := ((step_made _ 60).spec O z.a z.w z.ok).after (c' := .snd) rfl)
        (h' := fun y => (ev_snd y.ok).tag 0 fun _ u => ⟨rfl, u⟩)
    have all := Ex.alike (chain_rounds 63 x).1 (Ex.rounds (N := 63) (last := id) evFixedUpto (ev_id p) one fun z => ev_snd z.ok)
      (.mute _ (chain_rounds 63 x).2)
    have last := Ex.bind (k := fun y => sample (step (rest (inner a)) 190 y)) (f := fun _ => sized 1800) (h := all)
      (h' := fun z => ((step_made (rest (inner a)) 190).spec O z.a z.w z.ok).after (c' := .snd) rfl)
    exact (Ex.alike (alike_bind _ _) last).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Short
