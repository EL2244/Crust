import ExactSeeds.Robust.Proof.RunsTail
/-! # The attempts in turn -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Runs
open Classical Finset Function Common Robust.Completes
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
open LowerBounds.Exact (law fixedHash)

variable {E : Scene} {r : Request E.Γ} {n : ℕ} {st : E.St}
  {w1 : ℕ → Tops} {s0 s1 : ℕ → PerSlot Fp} {φ0 φ1 : ℕ → PerSlot (ZMod 2)}
theorem ends_tail (hon : Online r) {b : List Reply} (hb : b = [.tops w1, .shifts s0, .marks φ0, .shifts s1, .marks φ1]) :
    ∀ (as free : List ℕ) (v : List Reply) (left : ℕ) (o : Answer E.ρ) (s : E.St), b <+: v →
    (∀ u, E.stepAt r (v ++ u) = r.tail (topsIn b) (E.eps r b) as free u) → At r n st v o s → (∀ a ∈ as, a < r.attempts.length) →
    (∀ a ∈ as, Rows r st.values w1 s0 s1 φ0 φ1 a s) → 9 * as.length ≤ left →
    E.Ends (rounds E.H E.Γ E.ρ E.C E.pk r n (left + 1) v o) s fun p s' => Done r n st (result r st.values b as free) p s' ∧
      b <+: p.2 ∧ ((p = (none, v) ∧ s' = s ∧ E.stepAt r v = .stop) ∨ Last r st.values p s')
  | [], free, v, left, o, s, hv, hT, h, _, _, _ => by
    have e : E.stepAt r v = .stop := by rw [← List.append_nil v]; exact hT []
    exact ends_stop h e ⟨⟨rfl, ⟨o, h⟩, by rw [e]; rfl⟩, hv, .inl ⟨rfl, rfl, e⟩⟩
  | a :: more, free, v, left, o, s, hv, hT, h, hl, rows, fuel => by
    have ne : b ≠ [] := by simp [hb]
    have ha := hl a List.mem_cons_self
    have hl' := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rcases hg : pick r a free with _ | g
    · have e : E.stepAt r v = .stop := by simpa [tail_stop hg] using hT []
      exact ends_stop h e ⟨⟨by simp [result, hg], ⟨o, h⟩, by rw [e]; simp [result, hg, Scene.givenOf]⟩, hv, .inl ⟨rfl, rfl, e⟩⟩
    set V := E.lowAt r st.values b a g with hV
    set D := doubt E.Γ.setting.B (topsIn b a) (E.eps r b a) (lift V)
    set m := E.bandAt r st.values g D
    set v' := v ++ before r.short with hv'
    have p (u) : b <+: v' ++ u := hv.trans (by rw [hv', List.append_assoc]; exact List.prefix_append _ _)
    have p0 : b <+: v' := by simpa using p []
    have hT' (u) : E.stepAt r (v' ++ u) = r.tail (topsIn b) (E.eps r b) (a :: more) free (before r.short ++ u) := by
      rw [hv', List.append_assoc, hT]
    have res : result r st.values b (a :: more) free = if Releases E.Γ.setting.B (topsIn b a) (E.eps r b a) (lift V) (lift m)
        then some (E.sigAt r st.values b a) else result r st.values b more (free.erase g) := by rw [result, hg]; rfl
    have release {u o s left} (h : At r n st (v' ++ u ++ [.pass]) o s) (e : E.stepAt r (v' ++ (u ++ [.pass])) = .release a)
        (c : Releases E.Γ.setting.B (topsIn b a) (E.eps r b a) (lift V) (lift m)) :
        E.Ends (rounds E.H E.Γ E.ρ E.C E.pk r n (left + 1) (v' ++ u ++ [.pass]) o) s fun q s' =>
          Done r n st (result r st.values b (a :: more) free) q s' ∧ b <+: q.2 ∧ Last r st.values q s' := by
      have pu : b <+: v' ++ u ++ [.pass] := (p u).trans (List.prefix_append _ _)
      rw [← List.append_assoc] at e
      rw [res, if_pos c]
      exact ends_release h e ⟨⟨by rw [sigAt_prefix ne pu], ⟨o, h⟩, by rw [e, Scene.givenOf, sigAt_prefix ne pu]; rfl⟩, pu,
        _, _, rfl, (if_neg nofun).mpr rfl⟩
    have fromLow (left o s) (h : At r n st v' o s) (rows : ∀ x ∈ a :: more, Rows r st.values w1 s0 s1 φ0 φ1 x s)
        (fuel : 9 * more.length + 6 ≤ left) : E.Ends (rounds E.H E.Γ E.ρ E.C E.pk r n (left + 1) v' o) s fun q s' =>
          Done r n st (result r st.values b (a :: more) free) q s' ∧ b <+: q.2 ∧ Last r st.values q s' := by
      obtain ⟨left, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.le_add_left 6 _) fuel)
      have e : E.stepAt r v' = .low a g := by simpa [tail_low hg] using hT' []
      have eV : E.lowAt r st.values v' a g = V := by rw [lowAt_prefix ne p0]
      have seen : (r, v', a, Val.residues V) ∈ s.seen := h.seen (by rw [e, ← eV]; exact List.mem_singleton_self _)
      refine ends_held (x := .low V) hon h e (eV ▸ Holds.low a g) (allowed_of_ne e nofun) fun o s h e1 i1 => ?_
      replace rows x hx := (rows x hx).mono e1 i1
      replace seen := i1 seen
      by_cases c : Shut E.Γ.setting.B (topsIn b a) (E.eps r b a) (lift V)
      · rw [res, if_neg fun x => x.1 c]
        refine ends_mono (ends_tail hon hb more (free.erase g) _ _ o s (p _)
          (fun u => by rw [List.append_assoc, hT']; exact tail_shut hg c u) h hl' (fun x hx => rows x (by simp [hx])) (by omega))
          fun q s' ⟨d, pre, l⟩ => ⟨d, pre, l.elim ?_ id⟩
        rintro ⟨rfl, rfl, stop⟩
        exact last_closed (D := D) ha (rows a (by simp)) (hb ▸ p0) (.inl ⟨e, rfl⟩) seen stop
      have e := (hT' _).trans (tail_second hg c).1
      refine ends_held hon h e (.commit _ a g) (allowed_of_ne e nofun) fun o s h e1 i1 => ?_
      replace rows x hx := (rows x hx).mono e1 i1
      have e : E.stepAt r (v' ++ [.low V] ++ [.tick]) = .reveal .second a g := by
        rw [List.append_assoc, hT']; exact (tail_second hg c).2
      refine ends_held hon h e (.reveal _ a g) (allowed_last h (hb ▸ p0) (rows a (by simp)) e (.inl rfl) (.inl rfl) (i1 seen))
        fun o s h e1 i1 => ?_
      replace rows x hx := (rows x hx).mono e1 i1
      rw [List.append_assoc v'] at h ⊢
      by_cases d : Decided E.Γ.setting.B (topsIn b a) (E.eps r b a) (lift V)
      · exact release h ((hT' _).trans (tail_decided hg c d)) ⟨c, .inl d⟩
      rw [List.append_assoc] at h ⊢
      have e := (hT' _).trans (tail_band hg c d)
      have seen : (r, v' ++ [.low V, .tick, .pass], a, Val.residues m) ∈ s.seen :=
        h.seen (by erw [e]; exact List.mem_singleton_self _)
      refine ends_held hon h e (.band a g D) (allowed_of_ne e nofun) fun o s h e1 i1 => ?_
      replace rows x hx := (rows x hx).mono e1 i1
      replace seen := i1 seen
      by_cases f : BandPasses E.Γ.setting.B (topsIn b a) (E.eps r b a) (lift V) (lift m)
      swap
      · rw [res, if_neg fun x => x.2.elim d f]
        refine ends_mono (ends_tail hon hb more (free.erase g) _ _ o s ((p _).trans (List.prefix_append _ _)) (fun u => ?_) h hl'
          (fun x hx => rows x (by simp [hx])) (by omega)) fun q s' ⟨d, pre, l⟩ => ⟨d, pre, l.elim ?_ id⟩
        · rw [List.append_assoc, List.append_assoc, hT']; exact tail_fails hg c d f u
        · rintro ⟨rfl, rfl, stop⟩
          exact last_closed ha (rows a (by simp)) (hb ▸ p _) (.inr ⟨e, rfl⟩) seen stop
      have e : E.stepAt r (v' ++ [.low V, .tick, .pass] ++ [.band m]) = .commit .third a g := by
        rw [List.append_assoc, hT']; exact (tail_third hg c d f).1
      refine ends_held hon h e (.commit _ a g) (allowed_of_ne e nofun) fun o s h e1 i1 => ?_
      replace rows x hx := (rows x hx).mono e1 i1
      have e : E.stepAt r (v' ++ [.low V, .tick, .pass] ++ [.band m] ++ [.tick]) = .reveal .third a g := by
        rw [List.append_assoc, List.append_assoc, hT']; exact (tail_third hg c d f).2.1
      refine ends_held hon h e (.reveal _ a g) (allowed_last h (hb ▸ p _) (rows a (by simp)) e (.inr rfl) (.inr rfl) (i1 seen))
        fun o s h _ _ => ?_
      have ev : v' ++ [.low V, .tick, .pass] ++ [.band m] ++ [.tick] = v' ++ [.low V, .tick, .pass, .band m, .tick] := by simp
      erw [ev] at h ⊢
      exact release h ((hT' _).trans (tail_third hg c d f).2.2) ⟨c, .inr f⟩
    rw [List.length_cons] at fuel
    obtain ⟨left, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (by omega : 3 ≤ 9 * (more.length + 1)) fuel)
    refine ends_mono (A := fun q s' => Done r n st (result r st.values b (a :: more) free) q s' ∧ b <+: q.2 ∧ Last r st.values q s') ?_
      fun q s' x => ⟨x.1, x.2.1, .inr x.2.2⟩
    cases short : r.short
    · have e : E.stepAt r v = .levels a g := by simpa [(tail_long hg short).1] using hT []
      refine ends_held hon h e (.levels a g) (allowed_of_ne e nofun) fun o s h e1 i1 => ?_
      replace rows x hx := (rows x hx).mono e1 i1
      have e := (hT _).trans (tail_long hg short).2.1
      refine ends_held hon h e (.commit _ a g) (allowed_of_ne e nofun) fun o s h e1 i1 => ?_
      replace rows x hx := (rows x hx).mono e1 i1
      have e : E.stepAt r (v ++ [.tick] ++ [.tick]) = .reveal .first a g := by
        rw [List.append_assoc, hT]; exact (tail_long hg short).2.2
      refine ends_held hon h e (.reveal _ a g) (allowed_first h (hb ▸ hv.trans (by simp)) (rows a (by simp)) e (.inl rfl))
        fun o s h e1 i1 => ?_
      have ev : v ++ [.tick] ++ [.tick] ++ [.pass] = v' := by simp [hv', before, short]
      rw [ev] at h ⊢
      exact fromLow _ o s h (fun x hx => (rows x hx).mono e1 i1) (by omega)
    · have e : E.stepAt r v = .reveal .early a g := by simpa [tail_early hg short] using hT []
      refine ends_held hon h e (.reveal _ a g) (allowed_first h (hb ▸ hv) (rows a (by simp)) e (.inr rfl))
        fun o s h e1 i1 => ?_
      have ev : v ++ [.pass] = v' := by simp [hv', before, short]
      rw [ev] at h ⊢
      exact fromLow _ o s h (fun x hx => (rows x hx).mono e1 i1) (by omega)
end ExactSeeds.Robust.Proof.Runs
