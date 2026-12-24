import Refine.RangeKeys.Proof.Game.Yields
/-! # Equal digests stand for equal values -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call first terms encodeList)
open Refine.Nilas.Code (value)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.host)

variable {Y : Setting} {g : Group} {H H' : Hashed}

/-- No string of H has the digest of another string of H'. -/
def Far (Y : Setting) (H H' : Hashed) : Prop := ∀ e ∈ H, ∀ e' ∈ H', dig Y.O e.1 e.2 = dig Y.O e'.1 e'.2 → e = e'
theorem dig_length (O : Oracles) (s : String) (x : Bytes) : (dig O s x).length = 64 := by simp [dig]
theorem Headed.mono {sid i h c} (a : Headed (Y := Y) H sid i h c) (s : H ⊆ H') : Headed (Y := Y) H' sid i h c :=
  let ⟨x, a, b, c, d⟩ := a; ⟨x, s a, b, c, s d⟩
theorem DealAt.mono {dl d} (a : DealAt (Y := Y) (g := g) H dl d) (s : H ⊆ H') : DealAt (g := g) H' dl d :=
  let ⟨x, r, a, b, c, d, e, f, h⟩ := a; ⟨x, r, a, b, s c, d, e, f, fun i hi => (h i hi).mono s⟩
theorem PlanAt.mono {pd π} (a : PlanAt (Y := Y) (g := g) H pd π) (s : H ⊆ H') : PlanAt (g := g) H' pd π :=
  let ⟨dl, r, S, y, a, b, c⟩ := a; ⟨dl, r, S, y, a.mono s, s b, c⟩
theorem RequestAt.mono {d π v r} (a : RequestAt (Y := Y) (g := g) H d π v r) (s : H ⊆ H') : RequestAt (g := g) H' d π v r :=
  let ⟨pd, q, a, b, c⟩ := a; ⟨pd, q, a.mono s, s b, c⟩
theorem Headed.same (far : Far Y H H') {sid i h c c'} (a : Headed (Y := Y) H sid i h c) (b : Headed (Y := Y) H' sid i h c') : c = c' := by
  obtain ⟨x, a1, a2, a3, a4⟩ := a
  obtain ⟨x', b1, b2, b3, b4⟩ := b
  have e := congrArg Prod.snd (far _ a1 _ b1 (a2.symm.trans b2))
  obtain rfl : x = x' := List.append_cancel_left e
  exact congrArg Prod.snd (far _ a4 _ b4 (a3.symm.trans b3))
theorem flatMap_same {α : Type} {S : List ℕ} {f f' : ℕ → List α} {n : ℕ} (h : ∀ i ∈ S, (f i).length = n ∧ (f' i).length = n)
    (e : S.flatMap f = S.flatMap f') : ∀ i ∈ S, f i = f' i := by
  induction S with
  | nil => nofun
  | cons a S ih =>
    have k := h a List.mem_cons_self
    obtain ⟨e1, e2⟩ := List.append_inj (by simpa only [List.flatMap_cons] using e) (k.1.trans k.2.symm)
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact e1
    · exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) e2 i hi
theorem flatMap_len {α : Type} {S : List ℕ} {f : ℕ → List α} {n : ℕ} (h : ∀ i ∈ S, (f i).length = n) : (S.flatMap f).length = n * S.length := by
  induction S with
  | nil => rfl
  | cons a S ih => rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self, ih fun j hj => h j (List.mem_cons_of_mem _ hj),
      List.length_cons, Nat.mul_succ, add_comm]
theorem DealAt.same (far : Far Y H H') {dl d d'} (a : DealAt (Y := Y) (g := g) H dl d) (b : DealAt (g := g) H' dl d') : d = d' := by
  obtain ⟨x, r, a1, a2, a3, a4, a5, -, a7⟩ := a
  obtain ⟨x', r', b1, b2, b3, b4, b5, -, b7⟩ := b
  have e := congrArg Prod.snd (far _ a3 _ b3 (a4.symm.trans b4))
  dsimp only at e
  have l : ∀ i ∈ numbers (r.drop 32), x.held.headers[i - 1]!.length = 64 := fun i hi => by
    obtain ⟨_, -, e, -⟩ := a7 i hi; rw [e]; exact dig_length ..
  have l' : ∀ i ∈ numbers (r'.drop 32), x'.held.headers[i - 1]!.length = 64 := fun i hi => by
    obtain ⟨_, -, e, -⟩ := b7 i hi; rw [e]; exact dig_length ..
  have len := congrArg List.length e
  rw [List.length_append, List.length_append, List.length_append, List.length_append, flatMap_len l, flatMap_len l'] at len
  simp only [numbers, List.length_map, List.length_drop] at len
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp only [List.length_append]; omega)
  obtain ⟨e0, rfl⟩ := List.append_inj e1 (a1.trans b1.symm)
  have hd := flatMap_same (fun i hi => ⟨l i hi, l' i hi⟩) e2
  refine dealIs_unique a5 ⟨b5.1, fun i => ⟨(b5.2 i).1, fun hi => ?_, (b5.2 i).2.2⟩⟩
  have hi' := (b5.2 i).1.1 hi
  refine ⟨((a5.2 i).2.1 ((a5.2 i).1.2 hi')).1, Eq.trans ?_ ((b5.2 i).2.1 hi).2⟩
  exact (a7 _ hi').same far (e0 ▸ hd _ hi' ▸ b7 _ hi')
theorem DealAt.length {dl d} (a : DealAt (Y := Y) (g := g) H dl d) : dl.length = 64 := by
  obtain ⟨_, _, -, -, -, e, -⟩ := a; rw [e]; exact dig_length ..
theorem readPlan_same {sh : Shape} {S S' : List ℕ} {r : Bytes} {y y' : Plan} (h : readPlan g sh S r = .ok y)
    (h' : readPlan g sh S' r = .ok y') : y = y' := by
  unfold readPlan at h h'
  dsimp only at h h'
  split_ifs at h h'
  cases h; cases h'; rfl
theorem PlanAt.same (far : Far Y H H') {pd π π'} (a : PlanAt (Y := Y) (g := g) H pd π) (b : PlanAt (g := g) H' pd π') : π = π' := by
  obtain ⟨dl, r, S, y, a1, a2, a3, a4, a5⟩ := a
  obtain ⟨dl', r', S', y', b1, b2, b3, b4, b5⟩ := b
  obtain ⟨rfl, rfl⟩ := List.append_inj (congrArg Prod.snd (far _ a2 _ b2 (a3.symm.trans b3))) (a1.length.trans b1.length.symm)
  exact planIs_unique a5 (readPlan_same a4 b4 ▸ b5) (a1.same far b1)
theorem PlanAt.length {pd π} (a : PlanAt (Y := Y) (g := g) H pd π) : pd.length = 64 := by
  obtain ⟨_, _, _, _, -, -, e, -⟩ := a; rw [e]; exact dig_length ..
theorem RequestAt.same (far : Far Y H H') {d π π' v v' r r'} (a : RequestAt (Y := Y) (g := g) H d π v r)
    (b : RequestAt (g := g) H' d π' v' r') : π = π' ∧ v = v' ∧ r.mu = r'.mu ∧ r.sum = r'.sum := by
  obtain ⟨pd, q, a1, a2, a3, a4, a5, a6⟩ := a
  obtain ⟨pd', q', b1, b2, b3, b4, b5, b6⟩ := b
  obtain ⟨e, rfl⟩ := List.append_inj (congrArg Prod.snd (far _ a2 _ b2 (a3.symm.trans b3)))
    (by simp only [List.length_append, a1.length, b1.length, a4, b4])
  obtain ⟨rfl, e'⟩ := List.append_inj e (a1.length.trans b1.length.symm)
  exact ⟨a1.same far b1, a5.trans b5.symm, e', a6.trans b6.symm⟩
/-- The label of the string under a digest. -/
def Under' (Y : Setting) (H : Hashed) (s : String) (d : Bytes) : Prop := ∃ x, (s, x) ∈ H ∧ d = dig Y.O s x
theorem Under'.same (far : Far Y H H') {s s' d} (a : Under' Y H s d) (b : Under' Y H' s' d) : s = s' :=
  let ⟨_, a, c⟩ := a; let ⟨_, b, e⟩ := b; congrArg Prod.fst (far _ a _ b (c.symm.trans e))
theorem DealAt.under {dl d} (a : DealAt (Y := Y) (g := g) H dl d) : Under' Y H "range-keys/deal" dl :=
  let ⟨_, _, _, _, a, b, _⟩ := a; ⟨_, a, b⟩
theorem PlanAt.under {pd π} (a : PlanAt (Y := Y) (g := g) H pd π) : Under' Y H "range-keys/plan" pd :=
  let ⟨_, _, _, _, _, a, b, _⟩ := a; ⟨_, a, b⟩
theorem RequestAt.under {d π v r} (a : RequestAt (Y := Y) (g := g) H d π v r) : Under' Y H "range-keys/request" d :=
  let ⟨_, _, _, a, b, _⟩ := a; ⟨_, a, b⟩

variable {κ : Fin Y.U} {j : Fin Y.n} {m : Model Y}
theorem Means.deal (far : Far Y H H') {dl d} (a : DealAt (Y := Y) (g := g) H dl d) (b : Means (g := g) κ j m H' dl) :
    (m.1.proc κ j).deal = some d := by
  rcases b with ⟨x, hx, b⟩ | ⟨π, -, b | ⟨v, r, -, b⟩⟩
  · exact a.same far b ▸ hx
  · exact absurd (a.under.same far b.under) (by decide)
  · exact absurd (a.under.same far b.under) (by decide)
theorem Means.plan (far : Far Y H H') {pd π} (a : PlanAt (Y := Y) (g := g) H pd π) (b : Means (g := g) κ j m H' pd) :
    (m.1.proc κ j).plan = some π := by
  rcases b with ⟨x, -, b⟩ | ⟨π', hπ, b | ⟨v, r, -, b⟩⟩
  · exact absurd (a.under.same far b.under) (by decide)
  · exact a.same far b ▸ hπ
  · exact absurd (a.under.same far b.under) (by decide)
theorem Means.request (far : Far Y H H') {d π v r} (a : RequestAt (Y := Y) (g := g) H d π v r) (b : Means (g := g) κ j m H' d) :
    m.1.Echoed κ π v r j := by
  rcases b with ⟨x, -, b⟩ | ⟨π', hπ, b | ⟨v', r', hr, b⟩⟩
  · exact absurd (a.under.same far b.under) (by decide)
  · exact absurd (a.under.same far b.under) (by decide)
  · obtain ⟨rfl, rfl, e1, e2⟩ := a.same far b
    exact ⟨hπ, r', hr, e1.symm, e2.symm⟩
theorem Means.mono {m' : Model Y} {d} (a : Means (g := g) κ j m H d) (s : H ⊆ H') (le : m.1.Le m'.1) : Means (g := g) κ j m' H' d := by
  rcases a with ⟨x, hx, b⟩ | ⟨π, hπ, b | ⟨v, r, hr, b⟩⟩
  · exact .inl ⟨x, (le.proc ..).deal _ hx, b.mono s⟩
  · exact .inr ⟨π, (le.proc ..).plan _ hπ, .inl (b.mono s)⟩
  · exact .inr ⟨π, (le.proc ..).plan _ hπ, .inr ⟨v, r, (le.proc ..).req _ _ hr, b.mono s⟩⟩

end Refine.RangeKeys.Code
