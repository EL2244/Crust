import Gyre.Adaptive.Proof.NearOf
/-! # Runs with a note at each fall -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : ℕ} {σ α : Type}

abbrev Noted (p : Setup) (σ : Type) := ((State p × Inner p) × σ) × List (Fall p)
def note (g : ℕ) (aim : Inner p → σ → Sid p → View p → List Fq) : Move p → (State p × Inner p) × σ → List (Fall p)
  | .fall j, y => if j ∉ y.1.2.fallen ∧ #y.1.2.fallen < p.f then [(j, blank y.1.1, cut g y.1.1 (aim y.1.2 y.2))] else []
  | _, _ => []
def noting (g : ℕ) (aim : Inner p → σ → Sid p → View p → List Fq)
    (h : Move p → (State p × Inner p) × σ → Act p Empty (fun _ => Unit) (List Fq × (State p × Inner p) × σ)) (mv : Move p) (y : Noted p σ) :
    Act p Empty (fun _ => Unit) (List Fq × Noted p σ) := (fun r => (r.1, r.2, y.2 ++ note g aim mv y.1)) <$> h mv y.1
theorem law_noting (aim h) (𝒜 : Prog (Move p) (fun _ => List Fq) α) (y : (State p × Inner p) × σ) :
    Env.closed.law (aside Ask.law (𝒜.serve h y)) =
      (Env.closed.law (aside Ask.law (𝒜.serve (noting g aim h) (y, [])))).map fun r => (r.1, r.2.1) := by
  rw [← Env.law_map, ← aside_map, serve_abs Prod.fst (h' := h) fun x s => by simp only [noting, Functor.map_map]; exact id_map _]
/-- The real host with notes. -/
abbrev hostN (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (g : ℕ) := noting (p := p) g (fun u _ => values Γ H E u.coins) (host Γ H E)

/-! ## Moving the pads -/
def raise (sh : PadIn p → Fq) (y : Noted p Unit) : Noted p Unit := (((y.1.1.1, { y.1.1.2 with extra := y.1.1.2.extra + sh }), ()), y.2)
theorem extra_extra (e sh : PadIn p → Fq) (c : Act p Empty (fun _ => Unit) α) : withExtra sh (withExtra e c) = withExtra (e + sh) c := by
  unfold withExtra
  rw [via_via]; congr 1; funext x
  rcases x with x | x | x
  · exact x.elim
  · rfl
  · show (fun y => y + e x) <$> ((fun y => y + sh x) <$> padOf x) = _
    rw [Functor.map_map]; congr 1; funext y; simp only [Pi.add_apply]; ring
theorem extra_hash (e : PadIn p → Fq) (x : HashIn p) : withExtra e (hashG x : Act p Empty (fun _ => Unit) _) = hashG x := rfl
theorem host_raise (sh : PadIn p → Fq) (mv : Move p) (s : State p) (u : Inner p) :
    (fun r => (r.1, (r.2.1.1, { r.2.1.2 with extra := r.2.1.2.extra + sh }), ())) <$> withExtra sh (host Γ H E mv ((s, u), ())) =
      host Γ H E mv ((s, { u with extra := u.extra + sh }), ()) := by
  have run (mv : Engine.Move p) : (fun r : List Fq × (State p × Inner p) × Unit =>
      (r.1, (r.2.1.1, { r.2.1.2 with extra := r.2.1.2.extra + sh }), ())) <$> withExtra sh
      ((fun y => (y.1, (y.2.1, u), y.2.2)) <$> withExtra u.extra (Engine.answer (Q := Empty) (R := fun _ => Unit) Γ H E
        (fun _ _ _ _ _ v z => pure (v, z)) u.coins mv (s, ()))) = (fun y => (y.1, (y.2.1, { u with extra := u.extra + sh }), y.2.2)) <$>
      withExtra (u.extra + sh) (Engine.answer Γ H E (fun _ _ _ _ _ v z => pure (v, z)) u.coins mv (s, ())) := by
    rw [← extra_extra]; unfold withExtra; rw [via_map, Functor.map_map]
  unfold host
  cases mv with
  | fall j => simp only [answer]; split <;> rfl
  | say j sid y => rfl
  | old mv =>
    simp only [answer]
    split
    · exact run _
    · split
      · rename_i x _
        show (fun y => _) <$> ((fun y => _) <$> ((fun y => y + sh x) <$> padOf x)) = _
        simp only [Functor.map_map]; congr 1; funext y; simp only [Pi.add_apply]; congr 2; ring
      · exact run _
    · split
      · rfl
      · exact run _
    · split
      · rfl
      split
      · rfl
      split
      · unfold deal withExtra
        simp only [via_map, via_ite, Functor.map_map]
        split <;> rfl
      · unfold test withExtra
        rename_i x _ _ _ _ _ _ _ _ _
        cases x.members
        · rfl
        simp only [Option.elim_some, via_map, via_ite, via_bind, via_each, via_pure, Functor.map_map]
        rfl
      · exact run _
theorem law_raise (sh : PadIn p → Fq) (𝒜 : Prog (Move p) (fun _ => List Fq) α) (y : Noted p Unit) :
    (Env.closed.law (aside Ask.law (𝒜.serve (hostN Γ H E g) y))).map (fun r => (r.1, raise sh r.2)) =
      Env.closed.law (aside Ask.law (𝒜.serve (hostN Γ H E g) (raise sh y))) := by
  let θ : (z : Ask p) → z.Reply ≃ z.Reply := fun | .inl _ => Equiv.refl _ | .inr x => Equiv.addRight (sh x)
  rw [law_aside_via Ask.law θ (by rintro (z | z) <;> exact unif_map_equiv _) (fun x => withExtra sh (call x))
    (by rintro (z | z) <;> rfl), via_serve, ← Env.law_map, ← aside_map]
  refine congrArg _ (congrArg _ (serve_abs (raise sh) (fun mv y => ?_) 𝒜 y))
  obtain ⟨⟨⟨s, u⟩, ⟨⟩⟩, l⟩ := y
  have e (c : Act p Empty (fun _ => Unit) (List Fq × Noted p Unit)) : (c.via fun x => withExtra sh (call x)) = withExtra sh c := by
    unfold withExtra; simp only [via_call]
  rw [e]
  simp only [noting, raise, ← host_raise, Functor.map_map]
  unfold withExtra
  rw [via_map, Functor.map_map]
  cases mv <;> rfl

/-! ## What holds along a real run -/
def NextN (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (g : ℕ) (y y' : Noted p Unit) : Prop :=
  ∃ mv r, Returns (hostN Γ H E g mv y) (r, y')
structure Run (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (g : ℕ) (ω : Coins p) (sh : PadIn p → Fq) (y : Noted p Unit) : Prop where
  inner : y.1.1.2 = ⟨fell y.2, ω, sh⟩
  nodup : (y.2.map (·.1)).Nodup
  card : #(fell y.2) ≤ p.f
  reached : Reached Γ H E ω (fell y.2) y.1.1.1
theorem host_fallen {mv r s s'} {u u' : Inner p} (h : Returns (host Γ H E mv ((s, u), ())) (r, (s', u'), ())) (hm : ∀ j, mv ≠ .fall j) :
    u'.fallen = u.fallen := by
  have m {β : Type} {c : Act p Empty (fun _ => Unit) β} {f : β → List Fq} {f' : β → State p} {f'' : β → Unit}
      (h : Returns ((fun y => (f y, (f' y, u), f'' y)) <$> c) (r, (s', u'), ())) : u'.fallen = u.fallen := by
    obtain ⟨a, -, e⟩ := returns_map' h; cases e; rfl
  have q {a b} (h : Returns (pure (a, (b, u), ()) : Act p Empty (fun _ => Unit) _) (r, (s', u'), ())) : u'.fallen = u.fallen := by
    cases returns_pure.1 h; rfl
  unfold host at h
  cases mv with
  | fall j => exact absurd rfl (hm j)
  | say j sid y => exact q h
  | old mv =>
    simp only [answer] at h
    repeat' split at h
    all_goals first | exact q h | exact m h
variable {ω : Coins p} {sh : PadIn p → Fq} {y y' : Noted p Unit}
theorem Run.next (R : Run Γ H E g ω sh y) (h : NextN Γ H E g y y') : Run Γ H E g ω sh y' ∧ Change Γ H E ω (fell y'.2) y.1.1.1 y'.1.1.1 ∧
    (y'.2 = y.2 ∨ ∃ j, y'.2 = y.2 ++ [(j, blank y.1.1.1, cut g y.1.1.1 (values Γ H E ω))]) := by
  obtain ⟨⟨⟨s, u⟩, ⟨⟩⟩, l⟩ := y
  obtain ⟨mv, r, h⟩ := h
  obtain ⟨⟨a, ⟨s', u'⟩, ⟨⟩⟩, h', e⟩ := returns_map' h
  cases e
  obtain ⟨hi, nd, cd, re⟩ := R
  dsimp only at *
  subst hi
  obtain ⟨c1, c2, c3, c4, c5⟩ := host_change h'
  dsimp only at *
  have key : u'.fallen = fell (l ++ note g (fun u _ => values Γ H E u.coins) mv ((s, ⟨fell l, ω, sh⟩), ())) ∧
      (note g (fun u (_ : Unit) => values Γ H E u.coins) mv ((s, ⟨fell l, ω, sh⟩), ()) = [] ∨ ∃ j ∉ fell l,
        note g (fun u (_ : Unit) => values Γ H E u.coins) mv ((s, ⟨fell l, ω, sh⟩), ()) = [(j, blank s, cut g s (values Γ H E ω))]) := by
    by_cases hm : ∃ j, mv = .fall j
    · obtain ⟨j, rfl⟩ := hm
      simp only [host, answer, note] at h' ⊢
      split at h' <;> rename_i hc <;> cases returns_pure.1 h'
      · rw [if_pos hc, fell_snoc]; exact ⟨rfl, .inr ⟨j, hc.1, rfl⟩⟩
      · rw [if_neg hc, List.append_nil]; exact ⟨rfl, .inl rfl⟩
    · have : note g (fun u (_ : Unit) => values Γ H E u.coins) mv ((s, ⟨fell l, ω, sh⟩), ()) = [] := by
        cases mv <;> first | rfl | exact absurd ⟨_, rfl⟩ hm
      rw [this, List.append_nil]
      exact ⟨host_fallen h' fun j e => hm ⟨j, e⟩, .inl rfl⟩
  obtain ⟨k1, k2⟩ := key
  have ch := c5 _ k1.le
  refine ⟨⟨by rw [← k1, ← c1, ← c2], ?_, k1 ▸ c4 cd, (Later.mono (fell_mono _ _) re).tail ch⟩, ch, ?_⟩
  · rcases k2 with k | ⟨j, hj, k⟩ <;> rw [k]
    · simpa using nd
    · rw [List.map_append]
      exact List.nodup_append.2 ⟨nd, by simp, fun a ha b hb e => hj (by simp at hb; rw [← hb, ← e]; exact List.mem_toFinset.2 ha)⟩
  · exact k2.imp (fun k => by rw [k, List.append_nil]) fun ⟨j, _, k⟩ => ⟨j, by rw [k]⟩
theorem Run.later (R : Run Γ H E g ω sh y) (h : Relation.ReflTransGen (NextN Γ H E g) y y') :
    Run Γ H E g ω sh y' ∧ ∃ r, y'.2 = y.2 ++ r ∧ Later Γ H E ω (fell y'.2) y.1.1.1 y'.1.1.1 ∧ ∀ l' x r', l' ++ x :: r' = r →
      ∃ t', At Γ H E g ω (fell y'.2) (y.2 ++ l') x t' y'.1.1.1 ∧ Extends y.1.1.1 t' := by
  induction h with
  | refl => exact ⟨R, [], by simp, .refl, by simp⟩
  | @tail b c _ h ih =>
    obtain ⟨Rb, r, e, la, al⟩ := ih
    obtain ⟨Rc, ch, k⟩ := Rb.next h
    have sub : fell b.2 ⊆ fell c.2 := by rcases k with k | ⟨j, k⟩ <;> rw [k]; exact fell_mono _ _
    have old : ∀ l' x r', l' ++ x :: r' = r → ∃ t', At Γ H E g ω (fell c.2) (y.2 ++ l') x t' c.1.1.1 ∧ Extends y.1.1.1 t' :=
      fun l' x r' e' => (al l' x r' e').imp fun t' a => ⟨⟨a.1.reached, (a.1.later.mono sub).tail ch, a.1.state, a.1.aim⟩, a.2⟩
    rcases k with k | ⟨j, k⟩
    · exact ⟨Rc, r, k.trans e, (la.mono sub).tail ch, old⟩
    refine ⟨Rc, r ++ [_], by rw [k, e, List.append_assoc], (la.mono sub).tail ch, fun l' x r' e' => ?_⟩
    rcases List.eq_nil_or_concat r' with rfl | ⟨r'', z, rfl⟩
    · obtain ⟨rfl, e₂⟩ := List.append_inj' e' rfl
      cases e₂
      exact ⟨b.1.1.1, ⟨e ▸ Rb.reached, .single ch, rfl, rfl⟩, la.extends⟩
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at e'
      exact old l' x r'' (List.append_inj' e' rfl).1
end Gyre.Adaptive
