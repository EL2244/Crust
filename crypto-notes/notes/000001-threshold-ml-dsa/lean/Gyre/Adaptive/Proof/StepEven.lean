import Gyre.Adaptive.Proof.StepCalls
/-! # The moves that read no hidden value get twin answers -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {F : Finset (Party p)}

section Twins
variable {α β : Type} {P : α → β → Prop}
  {θ θ' : (x : Empty ⊕ Ask p) → Act p Empty (fun _ => Unit) (Two (fun _ : Empty => Unit) Ask.Reply x)}
theorem twin_hash (hθ : ∀ x, θ (.inr (.inl x)) = hashG x) (hθ' : ∀ x, θ' (.inr (.inl x)) = hashG x) (x : HashIn p)
    {f : Ext Fq → Act p Empty (fun _ => Unit) α} {g : Ext Fq → Act p Empty (fun _ => Unit) β}
    (h : ∀ r, Twin P ((f r).via θ) ((g r).via θ')) : Twin P ((hashG x >>= f).via θ) ((hashG x >>= g).via θ') := by
  change Twin P ((θ (.inr (.inl x))).bind fun r => (f r).via θ) ((θ' (.inr (.inl x))).bind fun r => (g r).via θ')
  rw [hθ, hθ']
  exact .ask h
theorem twin_ask (x : HashIn p) : Twin Eq (hashG x : Act p Empty (fun _ => Unit) _) (hashG x) :=
  .ask (x := Sum.inr (Sum.inl x)) fun _ => .ret rfl
theorem twin_each (n : ℕ) (x : Fin n → HashIn p) :
    Twin Eq (each n fun i => (hashG (x i) : Act p Empty (fun _ => Unit) _)) (each n fun i => hashG (x i)) := by
  induction n with
  | zero => exact .ret rfl
  | succ n ih => exact (twin_ask _).bind fun a a' e => (ih _).bind fun v v' e' => .ret (by rw [e, e'])
end Twins
/-- The oracles, with an addition to each pad. -/
def adding (e : PadIn p → Fq) : (x : Empty ⊕ Ask p) → Act p Empty (fun _ => Unit) (Two (fun _ : Empty => Unit) Ask.Reply x)
  | .inr (.inr x) => (· + e x) <$> padOf x
  | .inr (.inl x) => hashG x
  | .inl a => a.elim
theorem withExtra_eq {α : Type} (e : PadIn p → Fq) (c : Act p Empty (fun _ => Unit) α) : withExtra e c = c.via (adding e) := by
  unfold withExtra; congr 1; funext x
  rcases x with a | x | x
  exacts [a.elim, rfl, rfl]
/-- A member's program on any coins, in the state whose disk follows them. -/
theorem mid_poly (G : Γ.Good) (hp : Bound F) {ω₁ : Coins p} {s : State p} (B : Basic Γ H E ω₁ F s) (hL : ¬ Lucky Γ H E ω₁ s)
    (ω : Coins p) {sid j x} (hx : s.member sid j = some x) {V : View p} (h₀ : V ≠ []) (hV : V.head? = x.view.head?) :
    node Γ H E ω (mirror Γ H E ω s) sid j V = ((sharing Γ H E ω sid V).1.map (eval (point j)), (sharing Γ H E ω sid V).2) ∧
    (sharing Γ H E ω sid V).1.Low p.f :=
  B.onPoly' Engine.natural G hp hL ω _ hx (fun name _ _ v _ hv => by
    rw [Engine.mirror, stored_map s (fun j name i => (keyPoly Γ H E ω name i).eval (point j)), hv]; rfl) h₀ hV

/-- The relation on replies and states that a move keeps. -/
def Even {σ : Type} (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (Good : State p → Prop) (ω : Coins p) (s : State p) (z : σ)
    (y : List Fq × State p × Unit) (y' : List Fq × State p × σ) : Prop :=
  Good y.2.1 → y.1 = y'.1 ∧ y'.2.1 = mirror Γ H E ω y.2.1 ∧ y'.2.2 = z ∧ y.2.1.first = s.first
variable {σ : Type} {z : σ} {θ θ' : (x : Empty ⊕ Ask p) → Act p Empty (fun _ => Unit) (Two (fun _ : Empty => Unit) Ask.Reply x)}
  {Good : State p → Prop} {ω ω₁ : Coins p} {s : State p} {g N : ℕ} {π : Record p} {sh : PadIn p → Fq} {u : Inner p}
theorem even_pure {a a' : State p} (h : Good a → a' = mirror Γ H E ω a) (hf : a.first = s.first) :
    Twin (Even Γ H E Good ω s z) ((pure ([], a, ()) : Act p Empty (fun _ => Unit) _).via θ)
      ((pure ([], a', z) : Act p Empty (fun _ => Unit) _).via θ') :=
  .ret fun o => ⟨rfl, h o, rfl, hf⟩
theorem step_even (G : Γ.Good) (hp : Bound F) (hG : ∀ t, Good t → Near Γ H E g ω₁ sh u t) (h : Hopeful Γ H E g N F π ω₁ s)
    (hθ : ∀ x, θ (.inr (.inl x)) = hashG x) (hθ' : ∀ x, θ' (.inr (.inl x)) = hashG x) (hook : Hook p Empty (fun _ => Unit) σ)
    {n x M} (hA : Acts s n x M) (mv : Engine.Move p)
    (h1 : ∀ a b, mv ≠ .parts a b) (h2 : ∀ a, mv ≠ .release a) (h3 : ∀ a b c, mv ≠ .test a b c) :
    Twin (Even Γ H E Good u.coins s z)
      ((step (Q := Empty) (R := fun _ => Unit) Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω₁ n x (x.task, M) mv s ()).via θ)
      ((step Γ H E hook u.coins n x (x.task, M) mv (mirror Γ H E u.coins s) z).via θ') := by
  have K : Skel p Γ H E := skel_of_natural Engine.natural G
  have k1 := K ω₁ s (x.task, M) x.party x.view
  have k2 := K u.coins (mirror Γ H E u.coins s) (x.task, M) x.party x.view
  have same : Twin (Even Γ H E Good u.coins s z) ((pure ([], s, ()) : Act p Empty (fun _ => Unit) _).via θ)
      ((pure ([], mirror Γ H E u.coins s, z) : Act p Empty (fun _ => Unit) _).via θ') := even_pure (fun _ => rfl) rfl
  unfold step
  rcases hn1 : node Γ H E ω₁ s (x.task, M) x.party x.view with ⟨c, l⟩
  rcases hn2 : node Γ H E u.coins (mirror Γ H E u.coins s) (x.task, M) x.party x.view with ⟨c', l'⟩
  rw [hn1] at k1; rw [hn2, k1] at k2
  obtain ⟨hm, rfl⟩ : c.map (fun _ => ()) = c'.map (fun _ => ()) ∧ l = l' := by simpa using k2
  simp only [hn1, hn2]
  have gate : ∀ {a b}, Twin (Even Γ H E Good u.coins s z) (Prog.via θ a) (Prog.via θ' b) →
      Twin (Even Γ H E Good u.coins s z) (Prog.via θ (if x.halted = true then pure ([], s, ()) else a))
        (Prog.via θ' (if x.halted = true then pure ([], mirror Γ H E u.coins s, z) else b)) := fun o =>
    ite_rel (R := fun a b => Twin (Even Γ H E Good u.coins s z) (Prog.via θ a) (Prog.via θ' b)) Iff.rfl (fun _ => same) fun _ => o
  cases mv
  case parts => exact absurd rfl (h1 _ _)
  case release => exact absurd rfl (h2 _)
  case vote => exact even_pure (fun _ => ite_map_eq Iff.rfl (fun _ => rfl) rfl) (first_ite rfl rfl)
  case disclose =>
    dsimp only
    by_cases hc : (x.party, (x.task, M), Statement.vote) ∈ s.said ∧ p.T ≤ s.count (x.task, M) .vote
    · rw [if_pos hc, if_pos (show (x.party, (x.task, M), Statement.vote) ∈ (mirror Γ H E u.coins s).said ∧
        p.T ≤ (mirror Γ H E u.coins s).count (x.task, M) .vote from hc)]
      refine .ret fun o => ⟨?_, rfl, rfl, rfl⟩
      rw [(hG _ o).shown n x M _ ⟨hA.proc, hA.joined⟩ List.mem_cons_self]
    · rw [if_neg hc, if_neg (show ¬ ((x.party, (x.task, M), Statement.vote) ∈ (mirror Γ H E u.coins s).said ∧
        p.T ≤ (mirror Γ H E u.coins s).count (x.task, M) .vote) from hc)]
      exact same
  case test => exact absurd rfl (h3 _ _ _)
  case sums m o =>
    refine gate ?_
    cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq] at hm <;> try exact same
    have := congrArg List.length (Plan.sum.inj hm).1
    simp only [List.length_map] at this
    exact even_pure (fun _ => ite_map_eq (by rw [this]) (fun _ => rfl) rfl) (first_ite rfl rfl)
  case coin m =>
    refine gate ?_
    cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq] at hm <;> try exact same
    exact twin_hash hθ hθ' _ fun r => even_pure (fun _ => rfl) rfl
  case vouch m =>
    refine gate ?_
    cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq] at hm <;> try exact same
    exact even_pure (fun _ => rfl) rfl
  case pass m =>
    refine gate ?_
    cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq] at hm <;> try exact same
    exact even_pure (fun _ => ite_map_eq Iff.rfl (fun _ => rfl) rfl) (first_ite rfl rfl)
  case message m ms =>
    refine gate ?_
    cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq] at hm <;> try exact same
    exact even_pure (fun _ => rfl) rfl
  case take m P =>
    refine gate ?_
    cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq] at hm <;> try exact same
    rename_i v note c v' note' c'
    obtain ⟨e1, -, e3⟩ := Plan.show.inj hm
    have e4 := congrArg List.length e1
    simp only [List.length_map] at e4
    have e5 := congrFun e3 (P.map (· 0))
    refine even_pure (fun _ => ite_map_eq (by rw [e4]; rfl) (fun _ => ?_) rfl) (first_ite (by split <;> rfl) rfl)
    rcases hc : c (P.map (· 0)) with _ | _ | _ | _ | _ | _ | _ | ⟨rho, t, s1⟩ | _ <;>
      rcases hc' : c' (P.map (· 0)) with _ | _ | _ | _ | _ | _ | _ | ⟨rho', t', s1'⟩ | _ <;>
      simp only [hc, hc', Plan.map, reduceCtorEq] at e5 <;> simp only [hc, hc'] <;> try rfl
    obtain ⟨rfl, rfl, -⟩ := Plan.store.inj e5
    have ht : x.task = .keygen := (store_locked Γ H E ω₁ s _ _ _ (by rw [hn1]) hc).1
    have hne : x.view ≠ [] := fun h0 => by rw [h0] at hn1; cases hn1
    have hx := (((h.basic G hp).honest n x hA.proc).2.2 M hA.joined).1
    have hh : (x.view ++ [Event.shown (P.map fun y : Poly p => y 0)]).head? = x.view.head? := by
      rcases hv : x.view with _ | _
      · exact absurd hv hne
      · rfl
    have a := (mid_poly G hp (h.basic G hp) h.not_lucky u.coins hx (V := x.view ++ [Event.shown (P.map fun y : Poly p => y 0)]) (by simp) hh).1
    have b := node_snoc (Γ := Γ) (H := H) (E := E) (ω := u.coins) (s := mirror Γ H E u.coins s) (sid := (x.task, M)) (j := x.party) hne
      (.shown (P.map fun y : Poly p => y 0))
    rw [hn2, Plan.after_eq] at b
    simp only [Plan.pre, hc', Plan.settle] at b
    have d : s1' = fun i => (keyPoly Γ H E u.coins ⟨M, x.view ++ [Event.shown (P.map fun y : Poly p => y 0)], rho, t⟩ i).eval (point x.party) := by
      have a1 := (congrArg Prod.fst a).symm.trans b
      rw [ht] at a1
      rcases hv : x.view with _ | ⟨e, V⟩
      · exact absurd hv hne
      rw [hv] at a1
      cases e
      case dealt D hd =>
        simp only [sharing, Task.keyPoly, List.cons_append] at a1
        simp only [keyPoly, List.cons_append]
        generalize (Plan.run _ _).1 = w at a1
        cases w <;> simp only [Plan.map, reduceCtorEq] at a1
        exact (Plan.store.inj a1).2.2.symm
      all_goals cases a1
    simp only [Engine.mirror, List.map_append, List.map_cons, List.map_nil, d]
  all_goals exact gate same

end Gyre.Adaptive
