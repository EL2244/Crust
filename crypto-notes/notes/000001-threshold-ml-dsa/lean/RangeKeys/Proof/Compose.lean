import Common.Hops.Proof.Reduction
import Common.Hops.Main
/-! # Reductions compose under a layer that passes calls on -/
noncomputable section
namespace RangeKeys.Compose
open Common Common.Hop Quantum Classical Function
variable {I Q α I' Q' α' I'' Q'' α'' T T' Z : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}

/-- The routine answers each marked call by a value, or by the answer to one call. -/
def Passing (o : Q → Bool) (o' : Q' → Bool) (ans : T → (x : Q) → Prog (Q' ⊕ Z) (Two R' V) (R x)) : Prop :=
  ∀ t x, o x → (∃ v, ans t x = .ret v) ∨ ∃ (y : Q' ⊕ Z) (e : Two R' V y = R x),
    Sum.elim o' (fun _ => true) y = true ∧ ans t x = .ask y fun v => .ret (cast e v)
/-- What makes a layer a reduction with `k` calls for a call, `w` calls a step and `m` calls a slot in the usual model. -/
def Ready (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (data : L.σ → T) (fits : T → Prop)
    (ans : T → (x : Q) → Prog (Q' ⊕ L.Z) (Two R' L.V) (R x)) (kinds : List Type) (k w m : ℕ) : Prop :=
  ∃ c Inv, c 1 = k ∧ 1 ≤ k ∧ L.Reads o o' data ans c ∧ L.Steps o (Sum.elim o' fun _ => true) Inv w ∧ (∀ s, Inv s → fits (data s)) ∧
    Uniform L.ν kinds ∧ Small o' R' ∧ (2 * k ≤ m ∨ (Added o o' ans k ∧ 2 ≤ k ∧ 2 * k - 1 ≤ m) ∨ (Passing o o' ans ∧ 1 ≤ m))
theorem Ready.reduction [Nonempty α'] {L : Layer I R α I' R' α'} {o o'} {data : L.σ → T} {fits ans kinds k w m}
    (h : Ready L o o' data fits ans kinds k w m) (sm : Small o R) : Reduction L o o' L.run data fits ans kinds k w m := by
  obtain ⟨c, Inv, rfl, -, r, s, f, u, sm', way⟩ := h
  exact reduces_layer _ _ _ _ _ _ _ _ _ L o o' data fits ans kinds c Inv w m r s f u sm sm'
    (way.imp_right (Or.imp_right fun g => ⟨forwards_of_reads r g.1, g.2⟩))
theorem Ready.mono {L : Layer I R α I' R' α'} {o o'} {data : L.σ → T} {fits ans kinds k w w' m}
    (h : Ready L o o' data fits ans kinds k w m) (l : w ≤ w') : Ready L o o' data fits ans kinds k w' m := by
  obtain ⟨c, Inv, a, b, r, s, rest⟩ := h
  exact ⟨c, Inv, a, b, r, ⟨fun i => spends_mono (s.first i) l, fun x t hx ht => spends_mono (s.host x t hx ht) l,
    fun b t ht => Law.calls_mono (s.last b t ht) l⟩, rest⟩
/-- A layer that passes calls on, makes at most `w` calls and sends at most `n` messages a step, and whose caller has a call
for each type of answer below. -/
structure Relays (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (data : L.σ → T)
    (ans : T → (x : Q) → Prog (Q' ⊕ L.Z) (Two R' L.V) (R x)) (kinds : List Type) (Inv : L.σ → Prop) (w n : ℕ) : Prop where
  reads : L.Reads o o' data ans (max · 1)
  calls : L.Steps o (Sum.elim o' fun _ => true) Inv w
  sends : L.Steps o (onBelow (!o' ·)) Inv n
  uniform : Uniform L.ν kinds
  passing : Passing o o' ans
  covers : ∀ y, o' y → ∃ x, o x ∧ R x = R' y
theorem code_cast {G : Type} (code : (β : Type) → β → G) {β γ : Type} (p : β = γ) (v : β) : code γ (cast p v) = code β v := by
  subst p; rfl
theorem Passing.coded {o : Q → Bool} {o' : Q' → Bool} {ans : T → (x : Q) → Prog (Q' ⊕ Z) (Two R' V) (R x)}
    (h : Passing o o' ans) {j : ℕ} (hj : 2 ≤ j) : Coded o o' ans j := fun G _ code => by
  refine ⟨fun z => code (V z), fun _ _ v => v, fun t x hx => ?_⟩
  rcases h t x hx with ⟨v, e⟩ | ⟨y | z, p, hy, e⟩
  · exact .inr (e ▸ trivial)
  · exact .inl ⟨y, cast p, hy, e, code_cast code p⟩
  · refine .inr ?_
    rw [e]
    exact ⟨rfl, (if_neg (by omega)).mpr ⟨by omega, fun _ => trivial⟩⟩
theorem Passing.comp {Z' : Type} {V' : Z' → Type} {o : Q → Bool} {o' : Q' → Bool} {o'' : Q'' → Bool}
    {ans : T → (x : Q) → Prog (Q' ⊕ Z) (Two R' V) (R x)} {ans' : T' → (y : Q') → Prog (Q'' ⊕ Z') (Two R'' V') (R' y)}
    (h : Passing o o' ans) (h' : Passing o' o'' ans') :
    Passing o o'' fun (t : T × T') x => (ans t.1 x).via (readsBoth ans' t.2) := fun t x hx => by
  rcases h t.1 x hx with ⟨v, e⟩ | ⟨y | z, p, hy, e⟩ <;> simp only [e]
  · exact .inl ⟨v, rfl⟩
  · show (∃ v, right (ans' t.2 y) >>= _ = _) ∨ ∃ _ _, _ ∧ right (ans' t.2 y) >>= _ = _
    rcases h' t.2 y hy with ⟨v, e'⟩ | ⟨y' | z', p', hy', e'⟩ <;> rw [e']
    · exact .inl ⟨cast p v, rfl⟩
    · exact .inr ⟨.inl y', p'.trans p, hy', congrArg (Prog.ask _) (funext fun v => congrArg Prog.ret (cast_cast p' p v))⟩
    · exact .inr ⟨.inr (.inr z'), p'.trans p, rfl, congrArg (Prog.ask _) (funext fun v => congrArg Prog.ret (cast_cast p' p v))⟩
  · exact .inr ⟨.inr (.inl z), p, rfl, rfl⟩
/-- A reduction under a layer that passes calls on is a reduction with the same calls for a call and for a slot. -/
theorem Relays.comp {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {o o' o''} {data : L.σ → T} {data' : L'.σ → T'}
    {ans ans' fits' kinds kinds' Inv w n k w' m} (h : Relays L o o' data ans kinds Inv w n)
    (h' : Ready L' o' o'' data' fits' ans' kinds' k w' m) :
    Ready (L.comp L') o o'' (fun s => (data s.1, data' s.2)) (fun t => fits' t.2)
      (fun t x => (ans t.1 x).via (readsBoth ans' t.2)) (kinds ++ kinds') k (w * k + (n + 1) * w') m := by
  obtain ⟨c, Inv', rfl, one, r, s, f, u, sm, way⟩ := h'
  have st := Made.steps _ _ _ _ _ _ _ _ _ _ _ _ L L' o o' o'' c Inv Inv' w n w'
    (Made.solves _ _ _ _ _ _ _ _ _ L' o' o'' data' ans' c r).1 h.calls h.sends s
  rw [max_eq_right one] at st
  refine ⟨fun j => max (c j) 1, _, max_eq_left one, one,
    (Made.solves _ _ _ _ _ _ _ _ _ L o o' data ans _ h.reads).2.1 _ _ _ _ _ L' o'' data' ans' c r, st, fun x hx => f _ hx.2,
    ⟨?_, ?_⟩, sm, way.imp_right (Or.imp (fun g => ⟨fun G _ code => ?_, g.2⟩) fun g => ⟨h.passing.comp g.1, g.2⟩)⟩
  · rintro (z | z); exacts [h.uniform.1 z, u.1 z]
  · rintro (z | z); exacts [List.mem_append_left _ (h.uniform.2 z), List.mem_append_right _ (u.2 z)]
  · obtain ⟨side, i, b⟩ := h.passing.coded g.2.1 G code
    obtain ⟨side', i', b'⟩ := g.1 G code
    refine ⟨codes side side', fun a z v => ?_,
      ((lasts.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ one b).2 _ _ _ _ _ o'' _ side' ans').1 b'⟩
    rcases z with z | z
    · exact i a z v
    · refine i' (fun y hy => ?_) z v
      obtain ⟨x, hx, e⟩ := h.covers y hy
      exact e ▸ a x hx
end RangeKeys.Compose
