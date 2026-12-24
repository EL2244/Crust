import SeedEngine.Setup.Witness.Small
/-! # Runs with a corrupt maker

Holder 0 makes the key and is corrupt. A run stores the key that it chooses. With no test of the own salt, a replayed list gives
the same name a second key. And the term for MACs is needed: one guess lets a holder store alone. -/
noncomputable section
namespace SeedEngine.Setup.Witness.Corrupt
open Finset Classical Common Common.Hop Setting Proof
open Function hiding eval
open scoped ENNReal
variable {K : Type} [AddCommGroup K] [Fintype K]

variable (K) in
/-- The setting. -/
abbrev G := small {0} K

/-- From the names on: holders 1 and 2 run as `m` and `n`, and the corrupt maker gives both the key `c`. -/
def deliver (c : K) (m n : Fin 4) : Play {0} K Unit :=
  .ask (.inl (.deal m fun _ => link c)) fun _ => .ask (.inl (.deal n fun _ => link c)) fun _ =>
  .ask (.inl (.echo m 0)) fun x => .ask (.inl (.echo n fun _ => c + c)) fun y =>
  .ask (.inl (.finish m (three c 0 (y.getD 0 1)))) fun _ => .ask (.inl (.finish n (three c (x.getD 0 2) 0))) fun _ => pure ()

/-- The run has stored the key `c` on the input `x`. -/
def Has (s : (G K).State ((G K).Link Unit)) (m : Fin 4) (x : (G K).Named) (c : K) : Prop :=
  ∃ r, s m = .stored r ∧ r.named = x ∧ r.keys () = c

/-- The call hands salts to a run. -/
def names : (G K).Call ((G K).Link Unit) → Bool
  | .inl (.name ..) => true
  | _ => false

section
variable {g : Fn (G K) ((G K).Link Unit)} (hg : Respects g) (c : K) (x : (G K).Named)
include hg
theorem keys_one (got) : (taken g (derived g ⟨1, x, fun _ => link c, 0⟩) got).keys = fun _ => c := by
  funext U
  simp only [taken, derived]
  rw [if_neg (by simp [Gets]), if_pos (by simp [Derives])]
  exact get_corrupt hg _ (by simp [partner]) rfl _
theorem keys_two : (taken g (derived g ⟨2, x, fun _ => link c, 0⟩) fun _ => c + c).keys = fun _ => c := by
  funext U
  simp only [taken, derived]
  rw [if_pos (by simp [Gets]), get_corrupt hg _ (by simp) rfl, add_sub_cancel_right]
end

theorem both_eq {L : Type} {r : (G K).Live L} (l) : r.both l = r.keys := by funext U; simp [Live.both, common_small]

theorem delivers {g : Fn (G K) ((G K).Link Unit)} (hg : Respects g)
    {h : (c : (G K).Call ((G K).Link Unit)) → (G K).State _ → PMF (c.Ans × (G K).State _)}
    (hh : ∀ c s, names c = false → h c s = answers honest g c s) (c : K) {m n : Fin 4} (ne : m ≠ n) {s x}
    (a : s m = .named 1 x) (b : s n = .named 2 x) :
    Runs h (deliver c m n) s fun _ t => Has t m x c ∧ Has t n x c ∧ ∀ k, k ≠ m → k ≠ n → t k = s k := by
  have ne' := ne.symm
  refine runs_sure ((hh _ _ rfl).trans (on_deal a)) ?_
  refine runs_sure ((hh _ _ rfl).trans (on_deal (G := G K) (i := 2) (x := x) (by simp [ne', b]))) ?_
  refine runs_sure ((hh _ _ rfl).trans (on_echo (G := G K) (u := derived g ⟨1, x, _, 0⟩) (by simp [ne]; rfl))) ?_
  refine runs_sure ((hh _ _ rfl).trans (on_echo (G := G K) (u := derived g ⟨2, x, _, 0⟩) (by simp [ne']; rfl))) ?_
  have k₁ := keys_one hg c x 0
  have k₂ := keys_two hg c x
  have p₁ : (taken g (derived g ⟨1, x, fun _ => link c, 0⟩) 0).party = 1 := rfl
  have p₂ : (taken g (derived g ⟨2, x, fun _ => link c, 0⟩) fun _ => c + c).party = 2 := rfl
  have l₁ : (taken g (derived g ⟨1, x, fun _ => link c, 0⟩) 0).links = fun _ => link c := rfl
  have l₂ : (taken g (derived g ⟨2, x, fun _ => link c, 0⟩) fun _ => c + c).links = fun _ => link c := rfl
  have n₁ : (taken g (derived g ⟨1, x, fun _ => link c, 0⟩) 0).named = x := rfl
  have n₂ : (taken g (derived g ⟨2, x, fun _ => link c, 0⟩) fun _ => c + c).named = x := rfl
  generalize taken g (derived g ⟨1, x, fun _ => link c, 0⟩) 0 = u at *
  generalize (taken g (derived g ⟨2, x, fun _ => link c, 0⟩) fun _ => c + c) = v at *
  refine runs_sure ((hh _ _ rfl).trans (on_finish (r := u) (by simp [ne]) fun l hl => ?_)) ?_
  · rcases cases3 l with rfl | rfl | rfl
    · exact (get_corrupt hg _ (by simp) (c := c) (by rw [l₁]) _).symm
    · simp [Live.peers, p₁] at hl
    · simp only [three, Option.getD_some, tags, both_eq, k₁, k₂, p₁, p₂]
      rw [if_neg (by decide), if_neg (by decide), if_pos (by simp [Live.peers, p₂])]
      exact get_swap (by rw [l₁, l₂]) (by rw [n₁, n₂]) p₂ p₁
  refine runs_sure ((hh _ _ rfl).trans (on_finish (r := v) (by simp [ne']) fun l hl => ?_)) ?_
  · rcases cases3 l with rfl | rfl | rfl
    · exact (get_corrupt hg _ (by simp) (c := c) (by rw [l₂]) _).symm
    · simp only [three, Option.getD_some, tags, both_eq, k₁, k₂, p₁, p₂]
      rw [if_neg (by decide), if_pos (by decide), if_pos (by simp [Live.peers, p₁])]
      exact get_swap (by rw [l₁, l₂]) (by rw [n₁, n₂]) p₁ p₂
    · simp [Live.peers, p₂] at hl
  exact runs_pure ⟨⟨u, by simp [ne], n₁, by rw [k₁]⟩, ⟨v, by simp, n₂, by rw [k₂]⟩, fun k a b => by simp [a, b]⟩

/-- Holders 1 and 2 start, as the runs 0 and 1. -/
def pre : Play {0} K (Fin 3 → K × Fin 64) :=
  .ask (.inl (.start 0 1 ())) fun a => .ask (.inl (.start 1 2 ())) fun b => pure (three 0 (a.getD 0) (b.getD 0))

/-- One set-up, in which the maker chooses `c`. The event: both honest holders store `c` under one name. -/
def once (c : K) : Play {0} K Prop := pre >>= fun a =>
  .ask (.inl (.name 0 a)) fun _ => .ask (.inl (.name 1 a)) fun _ => deliver c 0 1 >>= fun _ =>
  .ask (.inr (.result 0)) fun x => .ask (.inr (.result 1)) fun y =>
    pure (∃ u ∈ x, ∃ v ∈ y, u.name = v.name ∧ c ∈ u.keys () ∧ c ∈ v.keys ())

/-- **A run with a corrupt maker stores.** Both honest holders store the key that the maker chose. -/
theorem stores (c : K) : ((G K).real Unit).law (once c) True = 1 := sure (V := honest) fun g hg => by
  refine runs_start rfl rfl (by simp) (by simp) fun a => ?_
  refine runs_start rfl (by simp) (by simp) (by simp) fun b => ?_
  refine runs_sure (on_name (G := G K) (i := 1) (τ := ()) (by simp [three])) ?_
  refine runs_sure (on_name (G := G K) (i := 2) (τ := ()) (by simp [three])) ?_
  refine runs_bind (delivers hg (fun _ _ _ => rfl) c (by decide) (by simp; rfl) (by simp)) ?_
  rintro _ t ⟨⟨u, a, b, c⟩, ⟨v, a', b', c'⟩, -⟩
  refine runs_sure (on_result a) (runs_sure (on_result a') (runs_pure ⟨_, rfl, _, rfl, ?_, ?_, ?_⟩))
  · exact congrArg (G K).hashName (b.trans b'.symm)
  · exact c ▸ mem_result_keys u () (mem_univ _)
  · exact c' ▸ mem_result_keys v () (mem_univ _)

/-! ## The own salt -/

/-- A set-up with the key 0, and then two new runs that get the old list of salts and the key 1. -/
def replay (a : Fin 3 → ZMod 16 × Fin 64) : Play {0} (ZMod 16) Unit :=
  .ask (.inl (.name 0 a)) fun _ => .ask (.inl (.name 1 a)) fun _ => deliver 0 0 1 >>= fun _ =>
  .ask (.inl (.start 2 1 ())) fun _ => .ask (.inl (.start 3 2 ())) fun _ =>
  .ask (.inl (.name 2 a)) fun _ => .ask (.inl (.name 3 a)) fun _ => deliver 1 2 3

/-- The event: the first run of holder 1 and the second run of holder 2 hold different bytes under one name. -/
def attack : Play {0} (ZMod 16) Prop := pre >>= fun a => compare (replay a) 0 3

theorem name_any {G : Setting} {L : Type} {g : Fn G L} {s : G.State L} {m i τ a} (salts) (e : s m = .salted i τ a) :
    answers (noSalt G L) g (.inl (.name m salts)) s =
      .pure (some ⟨i, τ, G.hashName (naming τ salts)⟩, update s m (.named i (naming τ salts))) := by
  simp only [answers, noSalt, e]
  exact (on_name (update_self ..)).trans (by rw [update_idem])

/-- **Without the test of the own salt,** a replayed list of salts gives one name two keys. -/
theorem control : Wins (noSalt (G (ZMod 16)) _) attack := by
  refine ⟨small_ok, bound_lt (fun _ => by simp [pre, Prog.Calls, pure]) fun _ => by
    simp [compare, replay, deliver, Prog.Calls, bind, Prog.bind, pure], sure fun g hg => ?_, fun S => by
      rw [attack, compare_bind]; exact never_differ ..⟩
  have hh (c s) (n : names c = false) : answers (noSalt (G (ZMod 16)) _) g c s = answers honest g c s := by
    rcases c with (_ | _ | _ | _ | _) | _ <;> first | rfl | cases n
  refine runs_start rfl rfl (by simp) (by simp) fun a => ?_
  refine runs_start rfl (by simp) (by simp) (by simp) fun b => ?_
  refine runs_bind (p := replay (three 0 a b)) (P' := fun _ t => ∃ x, Has t 0 x 0 ∧ Has t 3 x 1) ?_ ?_
  · refine runs_sure (name_any (G := G _) (i := 1) (τ := ()) (a := a) _ (by simp)) ?_
    refine runs_sure (name_any (G := G _) (i := 2) (τ := ()) (a := b) _ (by simp)) ?_
    refine runs_bind (delivers hg hh 0 (by decide) (by simp; rfl) (by simp)) ?_
    rintro _ t ⟨k, -, o⟩
    have o₂ := o 2 (by decide) (by decide)
    have o₃ := o 3 (by decide) (by decide)
    refine runs_start rfl (by simpa using o₂) (by simp) (by simp) fun a' => ?_
    refine runs_start rfl (by simpa using o₃) (by simp) (by simp) fun b' => ?_
    refine runs_sure (name_any (G := G _) (i := 1) (τ := ()) (a := a') _ (by simp)) ?_
    refine runs_sure (name_any (G := G _) (i := 2) (τ := ()) (a := b') _ (by simp)) ?_
    refine (delivers hg hh 1 (by decide) (by simp; rfl) (by simp)).mono ?_
    rintro _ t' ⟨-, k', o'⟩
    obtain ⟨u, e, d⟩ := k
    exact ⟨_, ⟨u, by rw [o' 0 (by decide) (by decide)]; simpa using e, d⟩, k'⟩
  rintro _ t ⟨x, ⟨u, a, b, c⟩, v, a', b', c'⟩
  refine runs_sure (on_result a) (runs_sure (on_result a') (runs_pure ⟨_, rfl, _, rfl, ?_, (), u.keys (), ?_, v.keys (), ?_, ?_⟩))
  · exact congrArg (G _).hashName (b.trans b'.symm)
  · exact mem_result_keys u () (mem_univ _)
  · exact mem_result_keys v () (mem_univ _)
  · rw [c, c']; decide

/-- The theorem fails for this variant. -/
theorem fails : ¬ RealizesWith noSalt := control.not_realizes

/-! ## The term for MACs -/

/-- Holder 1 starts alone. -/
def lone : Play {0} K (Fin 3 → K × Fin 64) := .ask (.inl (.start 0 1 ())) fun a => pure (three 0 (a.getD 0) 0)
/-- It takes all steps, and gets 0 as the MAC of holder 2. -/
def guess (a : Fin 3 → K × Fin 64) : Play {0} K Unit :=
  .ask (.inl (.name 0 a)) fun _ => .ask (.inl (.deal 0 fun _ => link 0)) fun _ => .ask (.inl (.echo 0 0)) fun _ =>
  .ask (.inl (.finish 0 0)) fun _ => pure ()
/-- The event: holder 1 stores, though the honest holder 2 has started no run. -/
def alone : Play {0} K Prop := lone >>= fun a => storesOn (guess a) 0 ()

/-- The call whose answer is the MAC that holder 1 expects from holder 2. -/
def spot : (G K).Keyed Unit := (((), s(1, 2)), 0, s(1, 2), .inl (.echo 2 1 0))

theorem guessed (g : (y : (G K).Keyed Unit) → y.Ans) (z : @id K (g spot) = 0) :
    Runs (answers honest (byLabel g)) alone (fun _ => .unused) fun a _ => a := by
  have hg := respects_byLabel g
  refine runs_start rfl rfl (by simp) (by simp) fun a => ?_
  refine runs_sure (on_name (G := G K) (i := 1) (τ := ()) (by simp [three])) ?_
  generalize naming (G := G K) () _ = x
  refine runs_sure (on_deal (G := G K) (i := 1) (x := x) (by simp)) ?_
  refine runs_sure (on_echo (G := G K) (u := derived _ ⟨1, x, _, 0⟩) (by simp; rfl)) ?_
  refine runs_sure (on_finish (G := G K) (by simp; rfl) fun l hl => ?_) (runs_sure (on_result (by simp; rfl)) (runs_pure ⟨_, rfl, rfl⟩))
  rcases cases3 l with rfl | rfl | rfl
  · exact (get_corrupt hg _ (by simp) rfl _).symm
  · simp [Live.peers, taken, derived] at hl
  · rw [both_eq, keys_one hg]
    refine z.symm.trans ?_
    have q : Quiet (G := G K) s(1, 2) := by simp [Quiet]
    have e : digests (G := G K) x 2 1 (fun _ => 0) = [0] := by simp [digests, common_small]
    have k (d : K × Fin 64) (e : d = 0) : @id K (g spot) = @id K (g (((), s(1, 2)), 0, s(1, 2), .inl (.echo 2 1 d))) := by
      rw [e]; rfl
    refine (k ((G K).hashList (digests (G := G K) x 2 1 fun _ => 0)) (by rw [e]; rfl)).trans ?_
    exact (byLabel_quiet g (_, x, s(1, 2), .inl (.echo 2 1 fun _ => 0)) q).symm

/-- **A guessed MAC passes.** Under the true code, a holder stores alone with a chance of one over the number of MACs or more. -/
theorem guess_passes : (Fintype.card K : ℝ≥0∞)⁻¹ ≤ ((G K).real Unit).law alone True :=
  le_law spot (0 : K) guessed

/-- In the ideal world it never stores, whatever the simulator does. -/
theorem never_stores (S) : (idealWith Step.opens S).law (alone (K := K)) True = 0 := by
  rw [alone, storesOn_bind]
  exact never_alone (G := G K) _ _ (j := 2) (mem_univ _) (by simp)
    (by simp [lone, guess, Prog.Calls, bind, Prog.bind, pure, Step.opens]) _

/-- **The term for MACs is needed.** For each group of keys, the distance in this game passes the bound less this term. -/
theorem needs_macs : bound (alone (K := K)) - Fintype.card (G K).Id / Fintype.card K <
    statDist (((G K).real Unit).law alone) (((G K).ideal Unit).law alone) := by
  have c := abs_apply_sub_le (((G K).real Unit).law alone) (((G K).ideal Unit).law alone) True
  rw [Setting.ideal, never_stores, ENNReal.toReal_zero, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at c
  have d := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (guess_passes (K := K))
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast] at d
  refine lt_of_lt_of_le ?_ (d.trans c)
  rw [alone, bound_small (fun _ => by simp [lone, Prog.Calls, pure]) fun _ => by
    simp [storesOn, guess, Prog.Calls, bind, Prog.bind, pure]]
  have : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  simp only [Fintype.card_fin]
  push_cast; field_simp; norm_num

end SeedEngine.Setup.Witness.Corrupt
