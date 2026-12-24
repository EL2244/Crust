import ExactSeeds.Proof.RulesSettle
import ExactSeeds.Proof.RulesPlan
/-! # What a party's view says of the checks that it has passed -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Function Common Protocol

variable {Γ : Profile} {C : Finset (Fin Γ.N)} {cap : ℕ} {τ : Type}
  {E : RunReq Γ.N → Option Reply → ℕ → Vec 6 ℤ} {T : Name → τ → Tops} {st st' : State Γ.N τ} {j : Fin Γ.N}

theorem MayPass.mono {r v k a w} (h : MayPass Γ C st r v k a w) (g : Keeps st st') : MayPass Γ C st' r v k a w := by
  unfold MayPass at h ⊢
  split at h
  · cases k
    · exact ⟨g.sent h.1, ⟨h.2.1.1, g.errors h.2.1.2.1, g.seen h.2.1.2.2.1, g.seen h.2.1.2.2.2⟩, g.errors h.2.2.1,
        g.seen h.2.2.2.1, g.seen h.2.2.2.2⟩
    · exact ⟨g.sent h.1, ⟨h.2.1.1, g.errors h.2.1.2.1, g.seen h.2.1.2.2.1, g.seen h.2.1.2.2.2⟩, h.2.2.imp fun _ => g.seen⟩
    · exact ⟨g.sent h.1, h.2.1.imp fun _ k => ⟨k.1, g.seen k.2⟩, fun s =>
        ⟨g.errors (h.2.2 s).1, g.seen (h.2.2 s).2.1, g.seen (h.2.2 s).2.2⟩⟩
    · exact ⟨g.sent h.1, h.2.imp fun _ k => ⟨k.1, g.seen k.2⟩⟩
  · exact h
theorem MayPass.sent {r v k a w} (h : MayPass Γ C st r v k a w) : Sent Γ C st r (v.take 4) := by
  unfold MayPass at h
  split at h
  · cases k
    exacts [Sent.take h.1 (List.take_prefix ..), h.1, Sent.take h.1 (List.take_prefix ..), Sent.take h.1 (List.take_prefix ..)]
  · exact h.elim
theorem shape_of {r : RunReq Γ.N} {v s a g} (e : stepAt Γ E r v = s) (h : spot s = some (a, g)) : Shape Γ r v a g :=
  step_tail (e := E r v.head?) (by subst e; exact h)
theorem getD_of_lt {l : List Name} {a : ℕ} (h : a < l.length) : l[a]? = some (l.getD a default) := by simp [h]
variable (C E T) in
/-- Each pass in the view of an honest party met the test of the functionality, which still holds. -/
def Passes (st : State Γ.N τ) : Prop := ∀ j, j ∉ C → ∀ r u k a g, HasSent Γ st j r (u ++ [.pass]) →
  stepAt Γ E r u = .verdict k a g → MayPass Γ C st r u k a (T (r.attempts.getD a default) st.values)
theorem Passes.step (P : Passes C E T st) (V : Γ.Valid) (hC : #C ≤ Γ.f) (B : Batches C st) (R : ∀ j, Runs st j)
    (S : Settles C st) (h : Next Γ C cap E T st st') (s : Steady Γ T st st') : Passes C E T st' := by
  rintro j hj r u k a g ⟨x', hx', rfl, -, pre⟩ e
  obtain ⟨n, hx'⟩ := List.getElem?_of_mem hx'
  obtain ⟨c, m⟩ : #x'.req.O = Γ.T ∧ MayPass Γ C st x'.req u k a (T (x'.req.attempts.getD a default) st.values) := by
    have old {x} (hx : (st.party j).runs[n]? = some x) (a' : x'.req = x.req) (p : u ++ [.pass] <+: x.view) :
        MayPass Γ C st x'.req u k a (T (x'.req.attempts.getD a default) st.values) := by
      refine P j hj _ u k a g ⟨x, List.mem_of_getElem? hx, a'.symm, ?_, p⟩ e
      by_contra o
      simp [((R j).sent hx (by simpa using o)).1] at p
    rcases (h.move j).runs_back hx' with ⟨x, hx, a', b, -⟩ | ⟨r, v, x, hx, al, rfl, -, b, -⟩ | ⟨r, -, -, -, rfl⟩
    · exact ⟨a' ▸ ((R j).static hx).card, old hx a' (b ▸ pre)⟩
    · refine ⟨((R j).static hx).card, ?_⟩
      rw [b, List.prefix_concat_iff] at pre
      rcases pre with pre | pre
      · obtain ⟨rfl, rfl⟩ : u = v ∧ .pass = x := by simpa using pre
        exact al k a g e rfl
      · exact old hx rfl pre
    · simp at pre
  obtain ⟨-, -, -, -, -, -, -, -, -, l, -⟩ := shape_of e rfl
  rw [s _ (by rw [S.sent V hC B R c (MayPass.sent m) _ (List.mem_of_getElem? (getD_of_lt l))]; simp)]
  exact MayPass.mono m h.keeps
theorem Reach.passes (V : Γ.Valid) (hC : #C ≤ Γ.f) (h : Reach Γ C cap E T st) : Passes C E T st := by
  induction h with
  | start x => rintro j - r u k a g ⟨x, hx, -⟩; simp [State.start] at hx
  | step r n s ih => exact ih.step V hC r.batches r.runs (r.settles V) n s
variable (C) in
/-- Shift runs on the nonce of an attempt only after all honest online parties have sent it. -/
def Errors (st : State Γ.N τ) : Prop := ∀ a, st.errors a true ≠ none → ∃ (r : RunReq Γ.N) (i : ℕ) (w s φ : _),
  #r.O = Γ.T ∧ Sent Γ C st r [.tops w, .shifts s, .marks φ] ∧ r.attempts[i]? = some a ∧ φ i = 0
theorem Errors.step (P : Errors C st) (h : Next Γ C cap E T st st') : Errors C st' := by
  intro a e
  have g := h.keeps
  by_cases o : st.errors a true ≠ none
  · exact let ⟨r, i, w, s, φ, x, y, z⟩ := P a o; ⟨r, i, w, s, φ, x, g.sent y, z⟩
  cases h with
  | shift r v i side named y z m at' =>
    obtain ⟨rfl, rfl⟩ : a = r.attempts.getD i default ∧ side = true := by
      by_contra k
      by_cases k' : a = r.attempts.getD i default
      · subst k'
        simp only [update_self, update_of_ne (show true ≠ side from fun e => k ⟨rfl, e.symm⟩)] at e
        exact o e
      · simp only [update_of_ne k'] at e; exact o e
    obtain ⟨w, s, φ, rfl, z, -⟩ := at'
    exact ⟨r, i, w, s, φ, m.1, m.2.1, getD_of_lt m.2.2.1, z⟩
  | _ => exact (o e).elim
theorem Reach.errors (h : Reach Γ C cap E T st) : Errors C st := by
  induction h with
  | start x => intro a e; simp [State.start] at e
  | step r n s ih => exact ih.step n

/-! ## From a step back to the checks before it -/

theorem stepAt_of {r : RunReq Γ.N} {u v : List Reply} {s} (p : u <+: v) (h : step Γ r (E r v.head?) u = s) (n : s ≠ .top) :
    stepAt Γ E r u = s := by
  obtain ⟨w, rfl⟩ := p
  cases u with
  | nil => exact (n h.symm).elim
  | cons => exact h
theorem topsIn_of {u v : List Reply} {w1} (p : u <+: v) (h : u.head? = some (.tops w1)) (a : ℕ) : topsIn v a = w1 a := by
  obtain ⟨w, rfl⟩ := p
  cases u with
  | nil => simp at h
  | cons => obtain rfl := Option.some.inj h; rfl
theorem HasSent.take {r u v} (h : HasSent Γ st j r v) (p : u <+: v) : HasSent Γ st j r u :=
  let ⟨x, a, b, c, d⟩ := h; ⟨x, a, b, c, p.trans d⟩
theorem Holds.take {r u v} (h : Holds Γ C st r v) (p : u <+: v) : Holds Γ C st r u := let ⟨j, a, b⟩ := h; ⟨j, a, b.take p⟩
theorem Holds.static (R : ∀ j, Runs st j) {r v} (h : Holds Γ C st r v) : ∃ j, Static st j r :=
  let ⟨j, _, x, a, b, _⟩ := h; ⟨j, (R j).has ⟨x, a, b⟩⟩
theorem LowRows.append {r u v a} (h : LowRows Γ C T st r u a) (p : u <+: v) : LowRows Γ C T st r v a := by
  obtain ⟨w, s, φ, s', φ', rest, x, rfl, h⟩ := h
  obtain ⟨t, rfl⟩ := p
  exact ⟨w, s, φ, s', φ', rest ++ t, x, rfl, h⟩
theorem NonceRows.append {r u v a} (h : NonceRows Γ st r u a) (p : u <+: v) : NonceRows Γ st r v a := by
  obtain ⟨w, s, φ, s', φ', rest, x, rfl, h⟩ := h
  obtain ⟨t, rfl⟩ := p
  exact ⟨w, s, φ, s', φ', rest ++ t, x, rfl, h⟩
section Back
variable (P : Passes C E T st) (R : ∀ j, Runs st j) {r : RunReq Γ.N} {u v : List Reply} {a g : ℕ}
include P
theorem Passes.holds {k} (h : Holds Γ C st r (u ++ [.pass])) (e : stepAt Γ E r u = .verdict k a g) :
    MayPass Γ C st r u k a (T (r.attempts.getD a default) st.values) := let ⟨j, a, b⟩ := h; P j a _ _ _ _ _ b e
include R
/-- Low follows a check on true rows. In the long schedule it covers the nonce too, and all honest parties sent its Verdict. -/
theorem low_back (h : Holds Γ C st r v) (e : stepAt Γ E r v = .low a g) : LowRows Γ C T st r v a ∧ (Γ.short r = false →
    NonceRows Γ st r v a ∧ ∃ u, u <+: v ∧ stepAt Γ E r u = .verdict .first a g ∧ Sent Γ C st r u) := by
  obtain ⟨u, rfl, e', -⟩ := step_low e
  have e' := stepAt_of (List.prefix_append _ _) e' (by simp)
  have m := P.holds h e'
  obtain ⟨j, S⟩ := h.static R
  obtain ⟨w, s, φ, s', φ', rest, rfl, -, -, l, z, z', -⟩ := shape_of e' rfl
  cases c : Γ.short r
  · rw [c] at e' m
    exact ⟨⟨w, s, φ, s', φ', _, _, rfl, S.card, getD_of_lt l, (MayPass.sent m :), z, m.2.1.1, m.2.1.2.1, m.2.1.2.2.1, m.2.1.2.2.2,
      _, m.2.2.2.2⟩, fun _ => ⟨⟨w, s, φ, s', φ', _, _, rfl, getD_of_lt l, z', m.2.2⟩, _, List.prefix_append _ _, e', m.1⟩⟩
  · rw [c] at m
    exact ⟨⟨w, s, φ, s', φ', _, _, rfl, S.card, getD_of_lt l, m.1, z, m.2.1.1, m.2.1.2.1, m.2.1.2.2.1, m.2.1.2.2.2, m.2.2⟩,
      by simp⟩
/-- After the second check all rows are true, and the reply to Low is the value shown. -/
theorem second_back {V} (h : Holds Γ C st r (u ++ [.low V] ++ [.pass])) (e : stepAt Γ E r u = .low a g)
    (e' : stepAt Γ E r (u ++ [.low V]) = .verdict .second a g) :
    LowRows Γ C T st r u a ∧ NonceRows Γ st r u a ∧ (r, u, a, .residues V) ∈ st.seen := by
  have b := low_back P R (h.take (by simp)) e
  have m := P.holds h e'
  obtain ⟨w, s, φ, s', φ', rest, rfl, -, -, l, z, z', -⟩ := shape_of e rfl
  obtain ⟨-, ⟨y, k, sn⟩, nr⟩ := m
  refine ⟨b.1, ?_, ?_⟩
  · cases c : Γ.short r
    · exact (b.2 c).1
    · exact ⟨w, s, φ, s', φ', _, _, rfl, getD_of_lt l, z', nr c⟩
  · change (_ ++ [Reply.low V]).getLast? = _ ∨ (_ ++ [Reply.low V]).getLast? = _ at k
    obtain rfl : V = y := by simpa only [List.getLast?_concat, Option.some.injEq, Reply.low.injEq, reduceCtorEq, or_false] using k
    simpa using sn
omit R in
/-- After the third check the reply to Band is the value shown. -/
theorem third_back {m} (h : Holds Γ C st r (u ++ [.band m] ++ [.pass]))
    (e : stepAt Γ E r (u ++ [.band m]) = .verdict .third a g) : (r, u, a, .residues m) ∈ st.seen := by
  have p := P.holds h e
  unfold MayPass at p
  split at p
  · rename_i q
    obtain ⟨-, y, k, sn⟩ := p
    obtain rfl : m = y := by simpa using k
    simpa using sn
  · exact p.elim
end Back
end ExactSeeds.Proof
