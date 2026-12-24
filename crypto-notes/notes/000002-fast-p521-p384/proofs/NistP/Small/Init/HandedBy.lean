import NistP.Small.Init.Handed
/-! # Chains of calls on a curve with routines -/
namespace NistP.Small.Init
open Isa NistP.Edge NistP.Edge.Sym NistP.Small.Text NistP.Small.Prep
set_option maxRecDepth 100000
variable {C : Curve} {D : Dump} {X : Format C.p}

/-- STATUS: the premises of `chained_answer` and `chained_kept` pass from a dump to the same dump with routines. -/
theorem chained_chosen (c : ℕ) : laid (D.chosen c) = laid D ∧ (∀ head known u, Made C X (D.chosen c) head known u = Made C X D head known u) ∧
    ∀ i x y seed v, Prepared C X (D.chosen c) i x y seed v = Prepared C X D i x y seed v :=
  ⟨rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- As Handed, where the last call runs with the routines that c names and with these values of PACE. -/
def HandedBy (env : Isa.Core.Env) (p : Isa.Core.Program) (A : Abi) (call : Run → Call) (run : Dump → List ℕ → Run) (st : List ℕ) (C : Curve) (X : Format C.p) (D : Dump) (c : ℕ) (now : List ℕ) (paces : ℕ → List ℕ)
    (P P' P'' : Program) (head : List ℕ) (known a n : ℕ) : Prop :=
  let (i, E) := (3 * (a - 4), D.chosen c)
  ∃ (g g' : ℕ → List W → List W) (g'' : ℕ → ℕ → List W → List W), (∀ v ∈ now, ∀ k (hk : k < ((both D).pieces 0).length), Performs env p A (call (run (D.paced v) ((both D).pieces 0)[k].1)) 0 (g k)) ∧
    (∀ v ∈ now, ∀ k (hk : k < (D.pieces i).length), Performs env p A (call (run (D.paced v) (D.pieces i)[k].1)) 0 (g' k)) ∧ (∀ j ∈ E.numbers, ∀ v ∈ paces j, Performs env p A (call ((E.paced v).runOf j)) j (g'' v j)) ∧
    ∀ (J J' J'' : ℕ → List W → List W) control, (∀ i x, (J'' i x).length = memoryWords) →
      Hands (Prep.outside ((both D).pieces 0).length (fun k => merged st (g k) (J k)) control) (Prep.outside (D.pieces i).length (fun k => merged st (g' k) (J' k)) control)
        (outside E (fun i x => (List.range (E.runOf i).results).map ((g'' (Small.paceOf (paces i) (E.runOf i) x) i x).getD · 0)) J'' control) C X E P P' P'' head known a n

theorem Hands.of {Y Y' Y'' P P' P'' head known a n} (ha : a = 4 ∨ a = 5) (c : laid D) (hs : 32 ≤ C.bytes ∧ D.form.size = C.bytes) (h1 : MakesWith Y C X D P head known)
    (h2 : PreparesWith Y' C X D P' (3 * (a - 4))) (h3 : AnswersWith Y'' C D X P'' a n) : Hands Y Y' Y'' C X D P P' P'' head known a n := fun m args w r => by
  obtain ⟨u, cu, mu⟩ := h1 m args w r.1 r.2.1 r.2.2
  refine ⟨u, cu, mu, fun ι x y seed m args w e3 e4 e5 lx ly ls r g => ?_⟩
  obtain ⟨v, cv, pv⟩ := h2 ι x y seed e3 e4 e5 lx ly ls m args w r.1 r.2.1 r.2.2 (fun z hz => g z (List.mem_append_left _ hz)) fun z hz => g z (List.mem_append_right _ hz)
  refine ⟨v, cv, pv, fun z κ d h x' y' r s ok m args w k St rd gs t t4 t5 => ?_⟩
  have St' : Plain C κ (min n D.form.size) d [] h x y r s ok a := by
    obtain rfl | rfl := ha
    · have q := pv
      unfold Prepared at q
      split at q
      · obtain ⟨rfl, rfl⟩ := Kept.eq (C := C) (D := D) (q.2.2.1 rfl) (t4 rfl).1 lx ly (St.point (by decide)).1.2 (St.point (by decide)).2.2; exact St
      · exact absurd q.2.1 z
    · exact ⟨St.scalar, St.nonce, St.digest, fun q => absurd q (by decide), St.signature, St.bound, St.seed⟩
  obtain ⟨o, out, c1, c2, c3⟩ := chained_kept c (by omega) h3 mu ls hs (fun _ => ⟨pv, z, t, t5⟩) (fun q => by simp at q; omega)
    (fun q => (t4 (by simp at q; omega)).2) St' gs rd.1 rd.2.1 rd.2.2
  refine ⟨o, out, c1, c2, ?_⟩
  obtain rfl | rfl := ha <;> simp only [Answer] at c3 ⊢ <;> split at c3 <;> rename_i q
  · rw [if_pos ⟨one_ne_zero, q.2⟩]; exact c3
  · rw [if_neg fun z => q ⟨k, z.2⟩]; exact c3
  · rw [if_pos ⟨q.1, fun _ => one_ne_zero, q.2.2⟩]; exact c3
  · rw [if_neg fun z => q ⟨z.1, fun _ => k, z.2.2⟩]; exact c3

theorem HandedBy.of {env p A call run st all now paces c P P' P'' head known a n R wide} (ha : a = 4 ∨ a = 5) (l : laid D) (hs : 32 ≤ C.bytes ∧ D.form.size = C.bytes) (j : Joined env p A call run st C X D wide all now)
    (b : Prep.Joined env p A call run st C X D (3 * (a - 4)) wide all now) (h : Makes C X D P head known) (h' : Prepares C X D P' (3 * (a - 4)))
    (e : ∃ _ : Routines, Text.JoinedAt env p A call C (D.chosen c) R X wide paces ∧ AnswersOver C (D.chosen c) R X P'' a n) : HandedBy env p A call run st C X D c now paces P P' P'' head known a n := by
  obtain ⟨-, g, j, h1⟩ := j
  obtain ⟨-, g', b, -, h2⟩ := b
  obtain ⟨_, ⟨-, g'', e, h3⟩, h''⟩ := e
  exact ⟨g, g', g'', fun v hv k hk => (j v hv k hk).2, fun v hv k hk => (b v hv k hk).2, fun i hi v hv => (e i hi v hv).2, fun J J' J'' control q =>
    Hands.of (D := D.chosen c) ha l hs (h1 J control _ _ _ h) (h2 J' control _ h') (h3 J'' control q _ _ _ h'')⟩

end NistP.Small.Init
