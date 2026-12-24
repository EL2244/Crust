import Gyre.Keyed.Proof.TypedTail
import Gyre.Keyed.Proof.TypedRouteTools
import Gyre.Engine.Proof.Formed
/-! # From single moves to whole runs

If each move keeps the relation, then so does each run of an adversary, and a win against the parties with typed inputs is a win of
the extractor in the game below. -/
noncomputable section
namespace Gyre.Keyed.Typed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal

section Lists
variable {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
theorem twin_of_left (h : List.Forall₂ R l l') {a} (ha : a ∈ l) : ∃ b ∈ l', R a b := by
  induction h with
  | nil => cases ha
  | cons r _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, r⟩
    · exact (ih ha).imp fun _ k => ⟨List.mem_cons_of_mem _ k.1, k.2⟩
theorem twin_of_right (h : List.Forall₂ R l l') {b} (hb : b ∈ l') : ∃ a ∈ l, R a b :=
  twin_of_left (R := flip R) h.flip hb
end Lists

variable {p : Setup} {α : Type} {π : Primitives} [Inhabited π.kem.CT]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Keyed.Text p π.bare → Bytes}
variable {s : State p π} {u : Book p.N π × Rec p π} {d : Desk p π} {t : Keyed.State p π.bare} {b₀ : Book p.N π.bare}

/-! ## The rule for winning -/
/-- An excuse below comes from enough approvals. -/
theorem Rel.excused (h : Rel mat Γ H E g z enc enc₀ s u d t b₀) {a m} (e : t.Excused a m) : p.T ≤ #p.C + #{j | (j, (a.rho, a.t), m) ∈ s.approved} := by
  obtain ⟨w, B, M, V, e⟩ := e
  by_contra few
  refine few (e.trans (Nat.add_le_add_left (card_le_card fun j hj => ?_) _))
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  obtain ⟨y, hy, party, job, members, said⟩ := hj
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hy
  have lt : n < s.procs.length := h.length.1 ▸ (List.getElem?_eq_some_iff.1 hn).1
  obtain ⟨y', f, hy', -, T, -⟩ := h.procs n _ (List.getElem?_eq_getElem lt)
  obtain rfl : y = y' := Option.some.inj (hn.symm.trans hy')
  rcases hb : s.procs[n].batch with _ | B'
  · simp [(T.idle hb).1] at members
  obtain ⟨b, J⟩ := T.joined B' hb
  obtain ⟨_, -, -, backed⟩ := twin_of_right J.said said
  have := backed V m rfl fun k => by have := T.job.1; rw [k, job] at this; cases this
  rw [(T.key _ _ _ job).1, (T.key _ _ _ job).2.1, ← T.party, party] at this
  exact this.resolve_right few
/-- No more keys are born below. -/
theorem Rel.born_le (h : Rel mat Γ H E g z enc enc₀ s u d t b₀) : t.born.length ≤ s.born.length := by
  let f (sid : Digest) : Members p := ((u.2.1.batch sid).map (·.2)).getD fun _ => none
  rw [← List.length_map f]
  refine (List.subperm_of_subset (nodup_eraseDups _) fun M hM => ?_).length_le
  simp only [State.born, List.mem_eraseDups, List.mem_filterMap, List.mem_reverse, List.mem_map] at hM ⊢
  obtain ⟨⟨⟨job₀, M₀⟩, W, k₀⟩, mem, e⟩ := hM
  obtain ⟨⟨job, sid, V, k⟩, mem', hj, hb, -⟩ := twin_of_right h.first mem
  cases job₀ <;> simp only [Option.some.injEq, reduceCtorEq] at e
  subst e
  cases job
  · exact ⟨sid, ⟨_, mem', rfl⟩, by simp only [f]; rw [hb]; rfl⟩
  · obtain ⟨_, -, e⟩ := hj; cases e
theorem Rel.attempts (h : Rel mat Γ H E g z enc enc₀ s u d t b₀) : t.first.map (·.2.2) = s.first.map (·.2.2.2) := by
  have := h.first
  generalize s.first = l, t.first = l' at this
  induction this with
  | nil => rfl
  | cons r _ ih => rw [List.map_cons, List.map_cons, ih, r.2.2.2]
/-- A win against the parties with typed inputs is a win below, under the label that the name means. -/
theorem Rel.won (h : Rel mat Γ H E g z enc enc₀ s u d t b₀) {NG N : ℕ} {y : Digest × Bytes × Sig} (a₀ : Label p π.bare)
    (w : Won H E NG N y s) : WonBelow H E NG N ((d.core.label y.1).getD a₀, y.2) t := by
  obtain ⟨k, hk, acc, free, born, count⟩ := w.resolve_left (by simp [h.sound.1.1])
  obtain ⟨⟨i, a, s1⟩, mem, -, label, rho, key, -⟩ := twin_of_left h.disk (List.mem_of_find?_eq_some hk)
  have name : k.name = y.1 := by simpa using List.find?_some hk
  simp only [name] at label rho key
  rw [h.core, label]
  refine ⟨by simpa only [Option.getD_some, rho, key] using acc, ⟨i, ?_⟩, fun e => ?_, h.born_le.trans born, h.attempts ▸ count⟩
  · simp only [Keyed.State.stored, Option.isSome_map, List.find?_isSome]
    exact ⟨_, mem, by simp⟩
  · have := h.excused e
    rw [Option.getD_some, rho, key] at this
    exact absurd this (not_le.2 free)

/-! ## Runs -/
/-- A call of the oracle by the adversary keeps the relation. -/
theorem alike_ask (F : Fine Γ z z' enc enc₀) (h : Rel mat Γ H E g z enc enc₀ s u d t b₀) (x : In p π) :
    Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (answer enc mat Γ H E z.public (.inl x) s) u) (law2 Γ H E g z enc₀ (respond z' enc mat Γ H E (.inl x)) d (t, b₀)) := by
  obtain ⟨b, r⟩ := u
  by_cases hx : ∀ n i j e, x ≠ .nonce n i j e
  · have calm : Calm false (ask x) := calm_ask hx
    have e1 : answer enc mat Γ H E z.public (.inl x) s = (·, s) <$> ask x := by cases x <;> first | rfl | exact absurd rfl (hx _ _ _ _)
    have e2 : respond z' enc mat Γ H E (.inl x) = own z' mat Γ H E (ask x) := by cases x <;> first | rfl | exact absurd rfl (hx _ _ _ _)
    rw [e1, e2, law1_calm (calm.map _), ev_map, law2_own F calm h.books h.core]
    exact alike_pure fun nb => ⟨rfl, h.ev F calm nb⟩
  · simp only [not_forall, not_not] at hx
    obtain ⟨n, i, j, e, rfl⟩ := hx
    exact Coupled.pure (.inr ⟨rfl, h⟩)
/-- Each run of an adversary keeps the relation. -/
theorem alike_run (F : Fine Γ z z' enc enc₀) (moves : ∀ mv, Mirrors mat Γ H E g z z' enc enc₀ mv) (A : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) α) (h : Rel mat Γ H E g z enc enc₀ s u d t b₀) :
    Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (A.serve (answer enc mat Γ H E z.public) s) u)
      (lawWith (host2 Γ H E enc₀ g z) (A.serve (respond z' enc mat Γ H E) d) (t, b₀)) := by
  induction A generalizing s u d t b₀ with
  | ret a => exact Coupled.pure (.inr ⟨rfl, h⟩)
  | draw l k ih =>
    have := (Coupled.refl l).bind (Rel₂ := Alike mat Γ H E g z enc enc₀) (f := fun v => law1 mat Γ H E g z ((k v).serve (answer enc mat Γ H E z.public) s) u)
      (f' := fun v => lawWith (host2 Γ H E enc₀ g z) ((k v).serve (respond z' enc mat Γ H E) d) (t, b₀)) fun v _ e => by subst e; exact ih v h
    rwa [one_mul, add_zero] at this
  | ask x k ih =>
    have step : Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (answer enc mat Γ H E z.public x s) u) (law2 Γ H E g z enc₀ (respond z' enc mat Γ H E x) d (t, b₀)) := by
      rcases x with x | mv
      · exact alike_ask F h x
      · exact moves mv s u d t b₀ h
    rw [← add_zero (0 : ℝ≥0∞)]
    refine coupled_seq step ?_
    rintro ⟨⟨v, s'⟩, b, r⟩ ⟨⟨v', d'⟩, t', b₀'⟩ (bad | ⟨e, rel⟩)
    · exact bad_alike F bad _ _
    · obtain rfl : v = v' := e
      exact ih v rel
theorem rel_empty : Rel mat Γ H E g z enc enc₀ ⟨∅, none, [], [], [], [], false⟩ (.empty, Rec.empty) ⟨⟨[], [], []⟩, .empty, [], ∅, none, []⟩ ⟨[], [], []⟩ .empty :=
  ⟨rfl, ⟨wf_empty, nofun, nofun⟩, ⟨rfl, rfl, rfl, fun _ => rfl, nofun⟩, ⟨rfl, rfl⟩, nofun, nofun, .nil, .nil, ⟨rfl, rfl, rfl⟩,
    ⟨rfl, fun _ => rfl⟩, nofun⟩
theorem follows_of (hK : Keeps) (hO : OneToOne) (hS : Shaped Γ)
    (moves : ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] mat H E (g : Tables p π) (z z' : Seeds p.N π) enc enc₀,
      Fine Γ z z' enc enc₀ → ∀ mv, Mirrors mat Γ H E g z z' enc enc₀ mv) : Follows Γ := by
  intro p π _ enc enc₀ mat H E 𝒜 NG N g z z' ok inj inj₀ id kem
  have F : Fine Γ z z' enc enc₀ := ⟨hK, hO, ok, hS, inj, inj₀, id, kem⟩
  refine ((alike_run F (moves p π mat H E g z z' enc enc₀ F) (𝒜 z.public) rel_empty) _ _ (fun _ => ind_le_one _)
    fun r r' alike => ind_mono fun ⟨won, good⟩ => ?_).trans_eq (by rw [one_mul, add_zero])
  obtain ⟨e, rel⟩ := alike.resolve_left good
  exact e ▸ rel.won _ won
end Gyre.Keyed.Typed
