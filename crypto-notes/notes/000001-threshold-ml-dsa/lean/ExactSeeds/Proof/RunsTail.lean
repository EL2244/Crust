import ExactSeeds.Proof.RunsRound
/-! # The rounds after the last Mark -/
noncomputable section
namespace ExactSeeds.Proof.Runs
open Classical Finset Function Common Protocol Completes
open LowerBounds.Exact (law fixedHash)

/-! ## The schedule -/

section Schedule
variable {Γ : Profile} {gates : ℕ} {short : Bool} {w1 : ℕ → Tops} {e' : ℕ → Vec 6 ℤ} {a g : ℕ} {more : List ℕ} {V m : Vec 6 Fq}
/-- The replies before Low. -/
def before (short : Bool) : List Reply := if short then [.pass] else [.tick, .pass]
theorem tail_stop (h : gates ≤ g) (u) : tail Γ gates short w1 e' (a :: more) g u = .stop := if_pos h
variable (h : ¬ gates ≤ g)
include h
theorem tail_early : tail Γ gates true w1 e' (a :: more) g [] = .verdict .early a g := if_neg h
theorem tail_levels : tail Γ gates false w1 e' (a :: more) g [] = .levels a g := if_neg h
theorem tail_first : tail Γ gates false w1 e' (a :: more) g [.tick] = .verdict .first a g := if_neg h
theorem tail_low : tail Γ gates short w1 e' (a :: more) g (before short) = .low a g := by
  cases short <;> exact if_neg h
theorem tail_shut (c : Shut Γ.setting.B (w1 a) (e' a) (lift V)) (u) :
    tail Γ gates short w1 e' (a :: more) g (before short ++ .low V :: u) = tail Γ gates short w1 e' more (g + 1) u := by
  cases short <;> exact (if_neg h).trans (if_pos c)
variable (c : ¬ Shut Γ.setting.B (w1 a) (e' a) (lift V))
include c
theorem tail_second : tail Γ gates short w1 e' (a :: more) g (before short ++ [.low V]) = .verdict .second a g := by
  cases short <;> exact (if_neg h).trans (if_neg c)
theorem tail_decided (d : Decided Γ.setting.B (w1 a) (e' a) (lift V)) :
    tail Γ gates short w1 e' (a :: more) g (before short ++ [.low V, .pass]) = .release a := by
  cases short <;> exact (if_neg h).trans ((if_neg c).trans ((if_pos d).trans (if_pos rfl)))
variable (d : ¬ Decided Γ.setting.B (w1 a) (e' a) (lift V))
include d
theorem tail_band : tail Γ gates short w1 e' (a :: more) g (before short ++ [.low V, .pass]) =
    .band a g (doubt Γ.setting.B (w1 a) (e' a) (lift V)) := by
  cases short <;> exact (if_neg h).trans ((if_neg c).trans (if_neg d))
theorem tail_fails (b : ¬ BandPasses Γ.setting.B (w1 a) (e' a) (lift V) (lift m)) (u) :
    tail Γ gates short w1 e' (a :: more) g (before short ++ .low V :: .pass :: .band m :: u) =
      tail Γ gates short w1 e' more (g + 1) u := by
  cases short <;> exact (if_neg h).trans ((if_neg c).trans ((if_neg d).trans (if_neg b)))
theorem tail_third (b : BandPasses Γ.setting.B (w1 a) (e' a) (lift V) (lift m)) :
    tail Γ gates short w1 e' (a :: more) g (before short ++ [.low V, .pass, .band m]) = .verdict .third a g ∧
    tail Γ gates short w1 e' (a :: more) g (before short ++ [.low V, .pass, .band m, .pass]) = .release a := by
  cases short <;> constructor <;> exact (if_neg h).trans ((if_neg c).trans ((if_neg d).trans (if_pos b)))
end Schedule

/-! ## The checks pass -/

variable {E : Scene} {r : RunReq E.Γ.N} {n : ℕ} {st s s' : E.St} {o : Answer E.ρ}
  {w1 : ℕ → Tops} {s0 s1 : ℕ → PerSlot Fp} {φ0 φ1 : ℕ → PerSlot (ZMod 2)}
/-- The rows of the attempt at position `a` up to its last Mark hold no error and no false reply. -/
structure Rows (r : RunReq E.Γ.N) (h : Held E.ρ) (w1 : ℕ → Tops) (s0 s1 : ℕ → PerSlot Fp) (φ0 φ1 : ℕ → PerSlot (ZMod 2))
    (a : ℕ) (s : E.St) : Prop where
  top : w1 a = tops (E.a.2.app (modq (h.nonce (E.name r a))))
  low : s.errors (E.name r a) false = some 0 ∧ (r, [.tops w1], a, .shifts (s0 a)) ∈ s.seen ∧
    (r, [.tops w1, .shifts s0], a, .marks (φ0 a)) ∈ s.seen
  nonce : s.errors (E.name r a) true = some 0 ∧ (r, [.tops w1, .shifts s0, .marks φ0], a, .shifts (s1 a)) ∈ s.seen ∧
    (r, [.tops w1, .shifts s0, .marks φ0, .shifts s1], a, .marks (φ1 a)) ∈ s.seen
theorem Rows.mono {h a} (x : Rows r h w1 s0 s1 φ0 φ1 a s) (e : s'.errors = s.errors) (i : s.seen ⊆ s'.seen) :
    Rows r h w1 s0 s1 φ0 φ1 a s' :=
  ⟨x.top, ⟨e ▸ x.low.1, i x.low.2.1, i x.low.2.2⟩, ⟨e ▸ x.nonce.1, i x.nonce.2.1, i x.nonce.2.2⟩⟩
theorem allowed_of_ne {v x t} (e : E.stepAt r v = t) (h : ∀ k a g, t ≠ .verdict k a g) : Allowed r v x s :=
  fun k a g c => absurd (e ▸ c) (h k a g)
theorem allowed_first {v a g k} (h : At r n st v o s) (hv : [.tops w1, .shifts s0, .marks φ0, .shifts s1, .marks φ1] <+: v)
    (x : Rows r st.values w1 s0 s1 φ0 φ1 a s) (e : E.stepAt r v = .verdict k a g) (hk : k = .first ∨ k = .early) :
    Allowed r v .pass s := fun k' a' g' c _ => by
  obtain ⟨rfl, rfl, rfl⟩ := Step.verdict.inj (e.symm.trans c)
  obtain ⟨u, rfl⟩ := hv
  rw [h.values]
  rcases hk with rfl | rfl
  · exact ⟨h.sent, ⟨x.top, x.low⟩, x.nonce⟩
  · exact ⟨Sent.take h.sent 4, ⟨x.top, x.low⟩, _, x.nonce.2.2⟩
theorem allowed_last {v a g k y z} (h : At r n st (v ++ [z]) o s)
    (hv : [.tops w1, .shifts s0, .marks φ0, .shifts s1, .marks φ1] <+: v)
    (x : Rows r st.values w1 s0 s1 φ0 φ1 a s) (e : E.stepAt r (v ++ [z]) = .verdict k a g) (hk : k = .second ∨ k = .third)
    (hz : z = .low y ∨ z = .band y) (seen : (r, v, a, .residues y) ∈ s.seen) : Allowed r (v ++ [z]) .pass s := fun k' a' g' c _ => by
  obtain ⟨rfl, rfl, rfl⟩ := Step.verdict.inj (e.symm.trans c)
  have last : ∃ y, ((v ++ [z]).getLast? = some (.low y) ∨ (v ++ [z]).getLast? = some (.band y)) ∧
      (r, (v ++ [z]).take ((v ++ [z]).length - 1), a, Val.residues y) ∈ s.seen := ⟨y, by simpa using hz, by simpa using seen⟩
  obtain ⟨u, rfl⟩ := hv
  rcases hk with rfl | rfl
  · exact ⟨h.sent, last, fun _ => x.nonce⟩
  · exact ⟨h.sent, last⟩

/-! ## The attempts in turn -/

/-- What the attempts at the given positions give in turn, from the gate at position `g` on, after the view `b`. -/
def result (r : RunReq E.Γ.N) (h : Held E.ρ) (b : List Reply) : List ℕ → ℕ → Option Sig
  | [], _ => none
  | a :: more, g => if r.gates.length ≤ g then none else
    let V := lift (E.lowAt r h b a g)
    if Releases E.Γ.setting.B (topsIn b a) (E.eps r b a) V
      (lift (E.bandAt r h g (doubt E.Γ.setting.B (topsIn b a) (E.eps r b a) V))) then some (E.sigAt r h b a)
    else result r h b more (g + 1)
/-- The run has ended with the output `out`, which is the pair given. -/
def Done (r : RunReq E.Γ.N) (n : ℕ) (st : E.St) (out : Option Sig) (p : Option Sig × List Reply) (s : E.St) : Prop :=
  p.1 = out ∧ (∃ o, At r n st p.2 o s) ∧ E.givenOf r st.values p.2 (E.stepAt r p.2) = (out.map (r.msg, ·)).toList
theorem lowAt_prefix {b v h} (hb : b ≠ []) (p : b <+: v) : E.lowAt r h v = E.lowAt r h b := by
  obtain ⟨u, rfl⟩ := p
  unfold Scene.lowAt; rw [topsIn_append hb, chal_append hb]
theorem sigAt_prefix {b v h} (hb : b ≠ []) (p : b <+: v) : E.sigAt r h v = E.sigAt r h b := by
  obtain ⟨u, rfl⟩ := p
  unfold Scene.sigAt Scene.zAt; rw [topsIn_append hb, chal_append hb]

theorem ends_tail (hon : Online r) {b : List Reply} (hb : b = [.tops w1, .shifts s0, .marks φ0, .shifts s1, .marks φ1]) :
    ∀ (as : List ℕ) (g : ℕ) (v : List Reply) (left : ℕ) (o : Answer E.ρ) (s : E.St), b <+: v →
    (∀ u, E.stepAt r (v ++ u) = tail E.Γ r.gates.length (E.Γ.short r) (topsIn b) (E.eps r b) as g u) →
    At r n st v o s → (∀ a ∈ as, Rows r st.values w1 s0 s1 φ0 φ1 a s) → 6 * as.length ≤ left →
    E.Ends (rounds E.H E.Γ E.ρ E.C E.pk r n (left + 1) v o) s fun p s' => Done r n st (result r st.values b as g) p s' ∧ b <+: p.2
  | [], g, v, left, o, s, hv, hT, h, _, _ => by
    have e : E.stepAt r v = .stop := by rw [← List.append_nil v]; exact hT []
    exact ends_stop h e ⟨⟨rfl, ⟨o, h⟩, by rw [e]; rfl⟩, hv⟩
  | a :: more, g, v, left, o, s, hv, hT, h, rows, fuel => by
    have ne : b ≠ [] := by simp [hb]
    by_cases hg : r.gates.length ≤ g
    · have e : E.stepAt r v = .stop := by simpa [tail_stop hg] using hT []
      exact ends_stop h e ⟨⟨by simp [result, hg], ⟨o, h⟩, by rw [e]; simp [result, hg, Scene.givenOf]⟩, hv⟩
    set V := E.lowAt r st.values b a g with hV
    set D := doubt E.Γ.setting.B (topsIn b a) (E.eps r b a) (lift V)
    set m := E.bandAt r st.values g D
    set v' := v ++ before (E.Γ.short r) with hv'
    have p (u) : b <+: v' ++ u := hv.trans (by rw [hv', List.append_assoc]; exact List.prefix_append _ _)
    have hT' (u) : E.stepAt r (v' ++ u) = tail E.Γ r.gates.length (E.Γ.short r) (topsIn b) (E.eps r b) (a :: more) g
        (before (E.Γ.short r) ++ u) := by rw [hv', List.append_assoc, hT]
    have res : result r st.values b (a :: more) g = if Releases E.Γ.setting.B (topsIn b a) (E.eps r b a) (lift V) (lift m)
        then some (E.sigAt r st.values b a) else result r st.values b more (g + 1) := by rw [result, if_neg hg]
    have release {u o s left} (h : At r n st (v' ++ u) o s) (e : E.stepAt r (v' ++ u) = .release a)
        (c : Releases E.Γ.setting.B (topsIn b a) (E.eps r b a) (lift V) (lift m)) :
        E.Ends (rounds E.H E.Γ E.ρ E.C E.pk r n (left + 1) (v' ++ u) o) s fun q s' =>
          Done r n st (result r st.values b (a :: more) g) q s' ∧ b <+: q.2 := by
      rw [res, if_pos c]
      exact ends_release h e ⟨⟨by rw [sigAt_prefix ne (p u)], ⟨o, h⟩, by
        rw [e, Scene.givenOf, sigAt_prefix ne (p u)]; rfl⟩, p u⟩
    have fromLow (left o s) (h : At r n st v' o s) (rows : ∀ x ∈ a :: more, Rows r st.values w1 s0 s1 φ0 φ1 x s)
        (fuel : 6 * more.length + 4 ≤ left) : E.Ends (rounds E.H E.Γ E.ρ E.C E.pk r n (left + 1) v' o) s fun q s' =>
          Done r n st (result r st.values b (a :: more) g) q s' ∧ b <+: q.2 := by
      obtain ⟨left, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.le_add_left 4 _) fuel)
      have e : E.stepAt r v' = .low a g := by simpa [tail_low hg] using hT' []
      have eV : E.lowAt r st.values v' a g = V := by rw [lowAt_prefix ne (by simpa using p [])]
      have seen : (r, v', a, Val.residues V) ∈ s.seen := h.seen (by rw [e, ← eV]; exact List.mem_singleton_self _)
      refine ends_held (x := .low V) hon h e (eV ▸ Holds.low a g) (allowed_of_ne e nofun) fun o s h e1 i1 => ?_
      replace rows x hx := (rows x hx).mono e1 i1
      by_cases c : Shut E.Γ.setting.B (topsIn b a) (E.eps r b a) (lift V)
      · rw [res, if_neg fun x => x.1 c]
        exact ends_tail hon hb more (g + 1) _ _ o s (p _) (fun u => by rw [List.append_assoc, hT']; exact tail_shut hg c u) h
          (fun x hx => rows x (by simp [hx])) (by omega)
      have e := (hT' _).trans (tail_second hg c)
      refine ends_held hon h e (.verdict _ a g) (allowed_last h (hb ▸ by simpa using p []) (rows a (by simp)) e (.inl rfl)
        (.inl rfl) (i1 seen)) fun o s h e1 i1 => ?_
      replace rows x hx := (rows x hx).mono e1 i1
      rw [List.append_assoc] at h ⊢
      by_cases d : Decided E.Γ.setting.B (topsIn b a) (E.eps r b a) (lift V)
      · exact release h ((hT' _).trans (tail_decided hg c d)) ⟨c, .inl d⟩
      have e := (hT' _).trans (tail_band hg c d)
      have seen : (r, v' ++ [.low V, .pass], a, Val.residues m) ∈ s.seen :=
        h.seen (by erw [e]; exact List.mem_singleton_self _)
      refine ends_held hon h e (.band a g D) (allowed_of_ne e nofun) fun o s h e1 i1 => ?_
      replace rows x hx := (rows x hx).mono e1 i1
      by_cases f : BandPasses E.Γ.setting.B (topsIn b a) (E.eps r b a) (lift V) (lift m)
      swap
      · rw [res, if_neg fun x => x.2.elim d f]
        refine ends_tail hon hb more (g + 1) _ _ o s (by rw [List.append_assoc]; exact p _) (fun u => ?_) h
          (fun x hx => rows x (by simp [hx])) (by omega)
        rw [List.append_assoc, List.append_assoc, hT']; exact tail_fails hg c d f u
      have e : E.stepAt r (v' ++ [.low V, .pass] ++ [.band m]) = .verdict .third a g := by
        rw [List.append_assoc, hT']; exact (tail_third hg c d f).1
      refine ends_held hon h e (.verdict _ a g) (allowed_last h (hb ▸ p _) (rows a (by simp)) e (.inr rfl)
        (.inr rfl) (i1 seen)) fun o s h _ _ => ?_
      rw [List.append_assoc, List.append_assoc] at h ⊢
      exact release h ((hT' _).trans (tail_third hg c d f).2) ⟨c, .inr f⟩
    rw [List.length_cons] at fuel
    obtain ⟨left, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (by omega : 2 ≤ 6 * (more.length + 1)) fuel)
    cases short : E.Γ.short r
    · rw [short] at hT
      have e : E.stepAt r v = .levels a g := by simpa [tail_levels hg] using hT []
      refine ends_held hon h e (.levels a g) (allowed_of_ne e nofun) fun o s h e1 i1 => ?_
      replace rows x hx := (rows x hx).mono e1 i1
      have e := (hT _).trans (tail_first hg)
      refine ends_held hon h e (.verdict _ a g) (allowed_first h (hb ▸ hv.trans (List.prefix_append _ _)) (rows a (by simp)) e
        (.inl rfl)) fun o s h e1 i1 => ?_
      have ev : v ++ [.tick] ++ [.pass] = v' := by simp [hv', before, short]
      rw [ev] at h ⊢
      exact fromLow _ o s h (fun x hx => (rows x hx).mono e1 i1) (by omega)
    · rw [short] at hT
      have e : E.stepAt r v = .verdict .early a g := by simpa [tail_early hg] using hT []
      refine ends_held hon h e (.verdict _ a g) (allowed_first h (hb ▸ hv) (rows a (by simp)) e (.inr rfl))
        fun o s h e1 i1 => ?_
      have ev : v ++ [.pass] = v' := by simp [hv', before, short]
      rw [ev] at h ⊢
      exact fromLow _ o s h (fun x hx => (rows x hx).mono e1 i1) (by omega)
end ExactSeeds.Proof.Runs
