import Cost.Proof.Short.CodeDraw
/-! # The hints, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Short
open Classical Common Common.Ladder ShortLived Val Cost.Mldsa Cost.Ladder Finset
open Data (code)
variable {E : Library} {v : Val} {n : ℕ}

theorem wd_slots (h : n ≤ 2 ^ 13) : n.size ≤ 14 ∧ wd n ≤ 15 := by
  have : n.size ≤ 14 := Nat.size_le.2 (by omega)
  exact ⟨this, by rw [wd_eq]; omega⟩
theorem hints_made (hn : n ≤ 2 ^ 13) : Made 1900 fun k => ∀ E (cs : Fin n → Fin 256 → ℤ) s (ys : Fin n → Pair) u u' u'',
    table ball cs u → pairOf 40 s u' → table (pairOf 54) ys u'' →
    Ev E (pair (pair u u') u'') (fun i => hinted (cs i) s (ys i)) (table (pairOf 60)) k (n * 1890000300 + 30) := by
  have : Fixed n := ⟨⟩
  obtain ⟨s₁, s₂⟩ := wd_slots hn
  have : Sized (.num n) 15 := ⟨Nat.succ_le_succ s₁⟩
  apply Exists.intro
  refine ⟨fun E cs s ys u u' u'' p p' p'' => ?_, ?_⟩
  · have : Has _ cs u := ⟨p⟩; have : Has _ s u' := ⟨p'⟩; have : Has _ ys u'' := ⟨p''⟩
    refine (evTable (N := n) (hn := ⟨evFixedUpto⟩) (s := fun _ => pairOf 60) (h := fun ⟨i, w, ok⟩ => by
      have : Has (sized 15) i w := ⟨sized_up s₂ ok⟩
      exact (inferInstance : Ev E _ (cs i, s, ys i) _ _ _).comp fun x q => hinted_made.spec E _ _ _ x q)).le ?_
    refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left n (show _ ≤ 1890000300 by omega)) 1) s₂) 9 |>.trans (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem hintCode : HintCode := fun W n hn => by
  have : Fixed n := ⟨⟩
  obtain ⟨s₁, s₂⟩ := wd_slots hn
  have : Sized (.num n) 15 := ⟨Nat.succ_le_succ s₁⟩
  apply Exists.intro
  refine ⟨fun O cs w p => ?_, ?_⟩
  · have a := (share_made W.s1 W.s2).spec O w
    have b (z : Held (pairOf 40)) : Ex O.library 0 O.port (pair w z.w) (sample (each n fun _ => indep₂ (fun _ => wide W.y1) fun _ => wide W.y2))
        (table (pairOf 54)) _ _ := Ex.alike (alike_each _ _) (Ex.each (N := n) (s := fun _ => pairOf 54) (hk := ⟨evFixedUpto⟩)
          (h := fun i => (nonce_made W.y1 W.y2).spec O _))
    have c (z : Held (pairOf 40)) := Ex.map (f := fun ys i => hinted (cs i) z.a (ys i)) (s := fun _ => table (pairOf 60)) (h := b z)
      (h' := fun y => (hints_made hn).spec O.library cs z.a y.a w z.w y.w p z.ok y.ok)
    have d := Ex.bind (k := fun s => (fun ys i => hinted (cs i) s (ys i)) <$> sample (each n fun _ => indep₂ (fun _ => wide W.y1) fun _ => wide W.y2))
      (f := fun _ => table (pairOf 60)) (h := a) (h' := c)
    refine (Ex.alike ((alike_bind _ _).trans (Alike.bind_right _ fun x => alike_map _ _)) d (.mute _ fun _ _ => trivial)).mono (fun _ _ => id) ?_
    have := Nat.mul_le_mul_left n (show 35682000000 + 4 * n.size + 28 ≤ 35682000100 by omega)
    omega
  · exact Sized.out.trans (by decide +kernel)
end Cost.Short
