import NistP.Small.Aeneas.Portable.Run
import NistP.Small.Aeneas.Extra.PortableOps
import NistP.Small.Aeneas.Extra.Contract
/-! # A further run that passes the check performs -/
namespace NistP.Small.Aeneas.Port
open _root_.Aeneas _root_.Aeneas.Std WP fastp
open NistP.SmallBase NistP.SmallBase.Trace
variable {C : Curve} {D : Dump} {X : Format C.p} {R : ℕ} {T : Type} {L : Usize} {inst : words.Element T L} {ι : ℕ → List ℕ} {ρ : ℕ → ZMod C.p} {A : Atoms}

theorem shaped_sound {r j} (h : shaped D r j) : Shaped D r j := by
  simp only [shaped, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, k⟩, l⟩, m⟩, n⟩ := h
  refine ⟨a, b, c, ⟨d, e, f⟩, g, k ▸ List.subset_append_left .., fun x hx => ⟨(l x hx).1, (l x hx).2, fun y hy => ?_⟩, m, fun s => by simpa [s, and_assoc] using n⟩
  rw [k]
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, ?_⟩)
  simpa only [Run.in1At, Run.in0At, Run.tableAt, a, c, d, Dump.make] using hy

/-- What Says is about holds of the values of the tree, or of a refusal. -/
theorem either (ok : D.Ok C R) {i} (hi : 20 ≤ i) (me : Meets C D.consts ι i) : ∃ r, ((Expect.program (real C.p (ideal C R) ι) D.consts i).Holds (ideal C R) r ∨
    (∃ x ∈ watching D i, Port.Bad R ι ρ x) ∧ r = [1] :: .replicate ((D.run i).want.length - 1) [0]) ∧ Says C D.consts ι i r :=
  (promise_with ok false (T := fun _ r => (Expect.program (real C.p (ideal C R) ι) D.consts i).Holds (ideal C R) r ∨
      (∃ x ∈ watching D i, Port.Bad R ι ρ x) ∧ r = [1] :: .replicate ((D.run i).want.length - 1) [0])
    (fun _ h => let ⟨r, a, b⟩ := h ι fun _ _ => rfl; ⟨r, .inl a, b⟩)
    (fun x hx _ l bad => by
      obtain ⟨rfl, rfl⟩ : i = 20 ∧ x = 0 := by split_ifs at hx <;> simp at hx <;> omega
      refine .inr ⟨⟨_, List.mem_cons_self, fun u v eu ev => ?_⟩, rfl⟩
      have := loadedAt_eval (R := R) (ρ := ρ) (ι := ι) (h := 0) (n := D.form.size) (i := 0) (by omega)
      rw [Nat.mul_zero, List.drop_zero, List.take_of_length_le l.le] at this
      cases this.symm.trans eu; cases ev; exact bad)
    fun x hx ⟨l, j, hj, bad⟩ => .inr ⟨⟨_, List.mem_map_of_mem (List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, List.mem_map_of_mem (List.mem_range.2 hj)⟩)), fun u v eu ev => by
      cases (loadedAt_eval (R := R) (ρ := ρ) (by rw [l]; nlinarith)).symm.trans eu; cases ev; exact bad⟩, rfl⟩).1 me

theorem more_facts (i) : (more D i).small = [] ∧ ((more D i).strong → watching D i = []) ∧ (watching D i ≠ [] → (more D i).after = []) ∧
    ∀ c, (more D i).comb = some c → (i, c) ∈ [(20, 2), (21, 1), (22, 1), (25, 2)] := by
  unfold more
  split
  iterate 3 simp
  rename_i a b c
  have w : watching D i = [] := by simp [watching, inRows, if_neg a, if_neg b, if_neg c]
  refine ⟨?_, fun _ => w, fun h => absurd w h, ?_⟩ <;> dsimp only <;> split <;> (try simp) <;> split <;> (try simp) <;>
    unfold batchJob <;> dsimp only <;> split <;> simp

theorem performs (ar : Arith inst X) (tot : Total inst X) (fo : Fours X L.val) (s : Static C D L.val R) (ok : D.Ok C R) (pl : Port.Plain D) (six : (D.comb 2).shape.count = 1 ∧ (D.comb 2).shape.first 1 - (D.comb 2).shape.first 0 = 6)
    {i} (hi : 20 ≤ i) (c : moreOk D i A) : Performs C D X (words.run inst) [119] i := fun prog m t a b out ι k g me => by
  simp only [moreOk, Bool.and_eq_true, Option.any_eq_true] at c
  obtain ⟨⟨sh, c0⟩, tr, e, ft⟩ := c
  obtain ⟨ρ, H⟩ := exists_agrees (p := C.p) (ideal C R) ι _ c0
  obtain ⟨N, vs, rfl⟩ := tree_ret e
  obtain ⟨f1, f2, f3, f4⟩ := more_facts (D := D) i
  obtain ⟨r, hr, sy⟩ := either (ρ := ρ) ok hi me
  refine spec_mono (run_job ar tot fo s ok pl.2.2.2.1 (shaped_sound sh) H e (by simp [f1]) (fun c ec => ?_) (fun st => (held H ft (hr.resolve_right (by simp [f2 st]))).1) k g)
    fun y ⟨a1, a2, a3, a4, a5⟩ => ⟨a1, a2, a3, r, ?_, sy⟩
  · have := f4 c ec
    simp only [Meets, not_forall] at me
    obtain ⟨_, me⟩ := me
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [Says, not_forall] at me <;> refine ⟨among (by decide), ?_⟩
    · obtain ⟨_, _, _, _, _, k, _⟩ := me; exact long_of s (by decide) k
    · obtain ⟨_, _, _, k, _⟩ := me; exact long_of s (by decide) k
    · obtain ⟨_, _, _, _, _, _, _, _, k, _⟩ := me; exact long_of s (by decide) k
    · obtain ⟨_, _, _, _, _, _, _, _, ⟨_, t, _, l, d, -⟩, _⟩ := me
      intro n hn h hh
      have z := (s.2.2.2.2.2.2.2 2 (among (by decide))).1
      obtain rfl : n = 0 := by simp only [true_or, if_true] at z; omega
      rw [if_pos (by omega), six.2]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      · simp [(d 0 one_pos).1, l]
      · simp [(d 0 one_pos).2, l]
  · rcases hr with hr | ⟨⟨x, hx, bad⟩, rfl⟩
    · exact (held H ft hr).2 ▸ a4 (held H ft hr).1
    · exact (a5 x hx bad).2 (f3 (List.ne_nil_of_mem hx))

end NistP.Small.Aeneas.Port
