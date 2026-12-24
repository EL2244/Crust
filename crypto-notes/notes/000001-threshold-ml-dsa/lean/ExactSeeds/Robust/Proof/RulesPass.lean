import ExactSeeds.Robust.Proof.RulesSettle
import ExactSeeds.Robust.Proof.RulesChain
import ExactSeeds.Robust.Proof.RulesPlan
import ExactSeeds.Proof.RulesPass
/-! # What a party's view says of the checks that it has passed -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
open ExactSeeds.Proof (topsIn_of)

variable {Γ : Profile} {C : Finset (Fin Γ.N)} {cap : ℕ} {τ : Type}
  {E : Request Γ → Option Reply → ℕ → Vec 6 ℤ} {T : Name → τ → Tops} {st st' : State Γ τ} {j : Fin Γ.N}

theorem Row.mono {r v a w n} (h : Row st r v a w n) (g : Keeps st st') : Row st' r v a w n := by
  unfold Row at h ⊢
  dsimp only at h ⊢
  split at h
  exacts [h, ⟨g.errors h.1, g.seen h.2⟩, g.seen h, g.seen h, g.seen h, h]
theorem MayPass.mono {r v k a w} (h : MayPass C st r v k a w) (g : Keeps st st') : MayPass C st' r v k a w := by
  refine ⟨g.sent h.1, ?_⟩
  cases k
  · exact fun n l => Row.mono (h.2 n l) g
  · exact ⟨fun n l => Row.mono (h.2.1 n l) g, h.2.2.imp fun _ => g.seen⟩
  · exact ⟨Row.mono h.2.1 g, fun s => Row.mono (h.2.2 s) g⟩
  · exact Row.mono h.2 g
theorem MayPass.sent {r v k a w} (h : MayPass C st r v k a w) : Sent C st r (v.take 4) := Sent.take h.1 (List.take_prefix ..)
theorem row_low {r u a w V} :
    Row st r (u ++ [.low V, .tick]) a w ((u ++ [.low V, .tick]).length - 2) ↔ (r, u, a, .residues V) ∈ st.seen := by simp [Row]
theorem row_band {r u a w V} :
    Row st r (u ++ [.band V, .tick]) a w ((u ++ [.band V, .tick]).length - 2) ↔ (r, u, a, .residues V) ∈ st.seen := by simp [Row]
theorem shape_of {r : Request Γ} {v s a g} (e : stepAt E r v = s) (h : spot s = some (a, g)) : Shape r v a g :=
  step_tail (e := E r v.head?) (by subst e; exact h)
theorem HasSent.has {r v} (h : HasSent st j r v) : Has st j r := let ⟨x, a, b, _⟩ := h; ⟨x, a, b⟩
theorem HasSent.mono {r v} (h : HasSent st j r v) (g : Keeps st st') : HasSent st' j r v :=
  let ⟨_, hx, e⟩ := h; let ⟨x', h', k⟩ := g.mem_runs hx; ⟨x', h', k.1.trans e.1, e.2.trans k.2.1⟩
/-- A reply in the view of a party was there before the step, or the step allowed it. -/
theorem Next.sent_back (h : Next C cap E T st st') {r u x} (k : HasSent st' j r (u ++ [x])) :
    HasSent st j r (u ++ [x]) ∨ (HasSent st j r u ∧ Allowed C E T st r u x) := by
  obtain ⟨z, hz, rfl, pre⟩ := k
  obtain ⟨n, hz⟩ := List.getElem?_of_mem hz
  rcases (h.move j).runs_back hz with ⟨y, hy, a, b, -⟩ | ⟨r, v, y, hy, al, rfl, b, -⟩ | ⟨r, -, -, -, rfl⟩
  · exact .inl ⟨y, List.mem_of_getElem? hy, a.symm, b ▸ pre⟩
  · rw [b, List.prefix_concat_iff] at pre
    rcases pre with pre | pre
    · obtain ⟨rfl, rfl⟩ : u = v ∧ x = y := by simpa using pre
      exact .inr ⟨⟨_, List.mem_of_getElem? hy, rfl, List.prefix_rfl⟩, al⟩
    · exact .inl ⟨_, List.mem_of_getElem? hy, rfl, pre⟩
  · simp at pre
variable (C E) in
/-- Before each pass in the view of an honest party, all honest online parties have sent the reveal. -/
def Reveals (st : State Γ τ) : Prop := ∀ j, j ∉ C → ∀ r u k a g, HasSent st j r (u ++ [.pass]) →
  stepAt E r u = .reveal k a g → Sent C st r u
theorem Reveals.step (P : Reveals C E st) (h : Next C cap E T st st') : Reveals C E st' := fun j hj r u k a g s e =>
  h.keeps.sent ((h.sent_back s).elim (fun s => P j hj r u k a g s e) fun s => (s.2 k a g e rfl).1)
variable (C E T) in
/-- Each pass in the view of an honest party met the test of the functionality, which still holds. -/
def Passes (st : State Γ τ) : Prop := ∀ j, j ∉ C → ∀ r u k a g, HasSent st j r (u ++ [.pass]) →
  stepAt E r u = .reveal k a g → MayPass C st r u k a (T (r.name a) st.values)
theorem Passes.reveals (P : Passes C E T st) : Reveals C E st := fun j hj r u k a g s e => (P j hj r u k a g s e).1
theorem Passes.step (P : Passes C E T st) (V : Γ.Valid) (hC : #C ≤ Γ.f) (R : ∀ j, Runs st j)
    (S : Settles C st) (h : Next C cap E T st st') (s : Steady T st st') : Passes C E T st' := by
  intro j hj r u k a g hs e
  obtain ⟨c, m⟩ : Has st j r ∧ MayPass C st r u k a (T (r.name a) st.values) :=
    (h.sent_back hs).elim (fun s => ⟨s.has, P j hj r u k a g s e⟩) fun s => ⟨s.1.has, s.2 k a g e rfl⟩
  obtain ⟨-, -, -, -, -, -, -, -, l, -⟩ := shape_of e rfl
  rw [s _ (by rw [S.sent V hC R ((R j).has c).card m.1 _ (List.mem_of_getElem? (name_of_lt l))]; simp)]
  exact MayPass.mono m h.keeps
theorem Reach.passes (V : Γ.Valid) (hC : #C ≤ Γ.f) (h : Reach C cap E T st) : Passes C E T st := by
  induction h with
  | start x => rintro j - r u k a g ⟨x, hx, -⟩; simp [State.start] at hx
  | step r n s ih => exact ih.step V hC r.runs r.settles n s
variable (C) in
/-- Shift runs on the nonce of an attempt only after all honest online parties have sent it. -/
def Errors (st : State Γ τ) : Prop := ∀ a, st.errors a true ≠ none → ∃ (r : Request Γ) (i : ℕ) (w s φ : _),
  2 * Γ.f + 1 ≤ #r.O ∧ Sent C st r [.tops w, .shifts s, .marks φ] ∧ r.attempts[i]? = some a ∧ φ i = 0
/-- The errors on the nonce of an attempt are named as Shift runs on it. -/
theorem Next.errors_back (h : Next C cap E T st st') {a} (e : st'.errors a true ≠ none) : st.errors a true ≠ none ∨
    ∃ r v i, MayLook C st r v i ∧ ShiftAt st r v i true ∧ a = r.name i ∧ st'.owner = st.owner := by
  by_cases o : st.errors a true ≠ none
  · exact .inl o
  cases h with
  | shift r v i side named y z m at' =>
    obtain ⟨rfl, rfl⟩ : a = r.name i ∧ side = true := by
      by_contra k
      by_cases k' : a = r.name i
      · subst k'
        simp only [update_self, update_of_ne (show true ≠ side from fun e => k ⟨rfl, e.symm⟩)] at e
        exact o e
      · simp only [update_of_ne k'] at e; exact o e
    exact .inr ⟨r, v, i, m, at', rfl, rfl⟩
  | _ => exact (o e).elim
theorem Errors.step (P : Errors C st) (h : Next C cap E T st st') : Errors C st' := by
  intro a e
  rcases h.errors_back e with o | ⟨r, v, i, m, ⟨w, s, φ, rfl, z, -⟩, rfl, -⟩
  · exact let ⟨r, i, w, s, φ, x, y, z⟩ := P a o; ⟨r, i, w, s, φ, x, h.keeps.sent y, z⟩
  · exact ⟨r, i, w, s, φ, m.1, h.keeps.sent m.2.1, name_of_lt m.2.2.1, z⟩
theorem Reach.errors (h : Reach C cap E T st) : Errors C st := by
  induction h with
  | start x => intro a e; simp [State.start] at e
  | step r n s ih => exact ih.step n

/-! ## From a step back to the checks before it -/

theorem stepAt_of {r : Request Γ} {u v : List Reply} {s} (p : u <+: v) (h : r.step (E r v.head?) u = s) (n : s ≠ .top) :
    stepAt E r u = s := by
  obtain ⟨w, rfl⟩ := p
  cases u with
  | nil => exact (n h.symm).elim
  | cons => exact h
theorem stepAt_eq {r : Request Γ} {u v : List Reply} (p : u <+: v) : stepAt E r u = r.step (E r v.head?) u := by
  obtain ⟨w, rfl⟩ := p
  cases u <;> rfl
/-- On one chain of views, attempts and gates correspond. -/
theorem spotAt_match {r : Request Γ} {u u' w : List Reply} {a a' g g'} (h : spot (stepAt E r u) = some (a, g))
    (h' : spot (stepAt E r u') = some (a', g')) (p : u <+: w) (p' : u' <+: w) : a = a' ↔ g = g' :=
  spot_match (stepAt_eq p ▸ h) (stepAt_eq p' ▸ h') p p'
theorem HasSent.take {r u v} (h : HasSent st j r v) (p : u <+: v) : HasSent st j r u :=
  let ⟨x, a, b, d⟩ := h; ⟨x, a, b, p.trans d⟩
theorem Holds.take {r u v} (h : Holds C st r v) (p : u <+: v) : Holds C st r u := let ⟨j, a, b⟩ := h; ⟨j, a, b.take p⟩
theorem Holds.static (R : ∀ j, Runs st j) {r v} (h : Holds C st r v) : ∃ j, Static st j r :=
  let ⟨j, _, x, a, b, _⟩ := h; ⟨j, (R j).has ⟨x, a, b⟩⟩
theorem LowRows.append {r u v a} (h : LowRows C T st r u a) (p : u <+: v) : LowRows C T st r v a := by
  obtain ⟨w, s, φ, s', φ', rest, x, rfl, h⟩ := h
  obtain ⟨t, rfl⟩ := p
  exact ⟨w, s, φ, s', φ', rest ++ t, x, rfl, h⟩
theorem NonceRows.append {r u v a} (h : NonceRows st r u a) (p : u <+: v) : NonceRows st r v a := by
  obtain ⟨w, s, φ, s', φ', rest, x, rfl, h⟩ := h
  obtain ⟨t, rfl⟩ := p
  exact ⟨w, s, φ, s', φ', rest ++ t, x, rfl, h⟩
/-- Before Low opens under a gate, all honest online parties have sent the reveal of check 1, which spends the gate. -/
theorem Reveals.low (P : Reveals C E st) {r v a g} (h : Holds C st r v) (e : stepAt E r v = .low a g) :
    ∃ u, v = u ++ [.pass] ∧ stepAt E r u = .reveal (if r.short then .early else .first) a g ∧ Sent C st r u := by
  obtain ⟨u, rfl, e', -⟩ := step_low e
  have e' := stepAt_of (List.prefix_append _ _) e' (by simp)
  exact let ⟨j, hj, s⟩ := h; ⟨u, rfl, e', P j hj _ _ _ _ _ s e'⟩
section Back
variable (P : Passes C E T st) (R : ∀ j, Runs st j) {r : Request Γ} {u v : List Reply} {a g : ℕ}
include P
theorem Passes.holds {k} (h : Holds C st r (u ++ [.pass])) (e : stepAt E r u = .reveal k a g) :
    MayPass C st r u k a (T (r.name a) st.values) := let ⟨j, a, b⟩ := h; P j a _ _ _ _ _ b e
include R
/-- Low follows a check on true rows. It covers Shift on the nonce, and its marks too outside Table 2. -/
theorem low_back (h : Holds C st r v) (e : stepAt E r v = .low a g) : LowRows C T st r v a ∧
    Row st r v a (T (r.name a) st.values) 3 ∧ (r.short = false → NonceRows st r v a) := by
  obtain ⟨u, rfl, e', -⟩ := P.reveals.low h e
  have m := P.holds h e'
  obtain ⟨j, S⟩ := h.static R
  obtain ⟨w, s, φ, s', φ', rest, rfl, -, l, z, z', -⟩ := shape_of e' rfl
  cases c : r.short
  · rw [c] at m
    exact ⟨⟨w, s, φ, s', φ', _, _, rfl, S.card, name_of_lt l, (MayPass.sent m :), z, m.2 0 (by omega), (m.2 1 (by omega)).1,
      (m.2 1 (by omega)).2, m.2 2 (by omega), _, m.2 4 (by omega)⟩, m.2 3 (by omega),
      fun _ => ⟨w, s, φ, s', φ', _, _, rfl, name_of_lt l, z', (m.2 3 (by omega)).1, (m.2 3 (by omega)).2, m.2 4 (by omega)⟩⟩
  · rw [c] at m
    exact ⟨⟨w, s, φ, s', φ', _, _, rfl, S.card, name_of_lt l, (MayPass.sent m :), z, m.2.1 0 (by omega), (m.2.1 1 (by omega)).1,
      (m.2.1 1 (by omega)).2, m.2.1 2 (by omega), m.2.2⟩, m.2.1 3 (by omega), by simp⟩
/-- After the second check all rows are true, and the reply to Low is the value shown. -/
theorem second_back {V} (h : Holds C st r (u ++ [.low V, .tick, .pass])) (e : stepAt E r u = .low a g)
    (e' : stepAt E r (u ++ [.low V, .tick]) = .reveal .second a g) :
    LowRows C T st r u a ∧ NonceRows st r u a ∧ (r, u, a, .residues V) ∈ st.seen := by
  have b := low_back P R (h.take (by simp)) e
  have m := P.holds (u := u ++ [.low V, .tick]) (by simpa using h) e'
  refine ⟨b.1, ?_, row_low.1 m.2.1⟩
  cases c : r.short
  · exact b.2.2 c
  · obtain ⟨w, s, φ, s', φ', rest, rfl, -, l, z, z', -⟩ := shape_of e rfl
    exact ⟨w, s, φ, s', φ', _, _, rfl, name_of_lt l, z', b.2.1.1, b.2.1.2, m.2.2 c⟩
omit R in
/-- After the third check the reply to Band is the value shown. -/
theorem third_back {m} (h : Holds C st r (u ++ [.band m, .tick, .pass]))
    (e : stepAt E r (u ++ [.band m, .tick]) = .reveal .third a g) : (r, u, a, .residues m) ∈ st.seen :=
  row_band.1 (P.holds (u := u ++ [.band m, .tick]) (by simpa using h) e).2
end Back
end ExactSeeds.Robust.Proof
