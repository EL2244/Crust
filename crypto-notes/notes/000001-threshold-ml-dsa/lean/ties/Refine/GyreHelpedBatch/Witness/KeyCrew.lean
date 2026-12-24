import Refine.GyreHelpedBatch.Witness.CrewParty
import Refine.GyreHelpedBatch.Statement.KeyShares
import Refine.GyreHelped.Witness
/-! # Two helpers end key generation under the premises of the joins

The oracles are made for the run: MACs are zero, the tape of batch 1 draws the seed of a published key, and the keys of the holder are zero.
Each show and list opens truly, and the digest of each batch does not clash on the inputs that the helpers hash. -/
set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false
noncomputable section
namespace Refine.GyreHelpedBatch.Witness.Crew
open Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine _root_.GyreHelped.Engine.Witness
open Polynomial hiding ofFn
open List (ofFn)
open gyre_helped.wire (Abort)
open Pair (pair delivery)
open KeyJoin

theorem first_shape (τ : ℕ → Fq) : Few 1 (Key.circuit down τ) ∧ Rounds 2 (Key.circuit down τ) := by
  have two {α : Type} {v₁ : List (Show Fq)} {v₂ : List (Fin 1 → Fq) → List (Show Fq)} {f : _ → _ → α} (h₁ : v₁.length < 2 ^ 32 ∧ ∀ s ∈ v₁, s.pairs.length ≤ 1)
      (h₂ : ∀ o, (v₂ o).length < 2 ^ 32 ∧ ∀ s ∈ v₂ o, s.pairs.length ≤ 1) : Few 1 (Circ.ask v₁ fun o => .ask (v₂ o) fun o' => .ret (f o o')) ∧
        Rounds 2 (Circ.ask v₁ fun o => .ask (v₂ o) fun o' => .ret (f o o')) :=
    ⟨⟨h₁.2, fun o => ⟨(h₂ o).2, fun _ => trivial⟩⟩, by omega, h₁.1, fun o => ⟨by omega, (h₂ o).1, fun _ => trivial⟩⟩
  unfold Key.circuit
  refine two ⟨by simp only [List.length_append, List.length_map, List.length_range]; omega, fun s hs => ?_⟩
    fun _ => ⟨by simp only [List.length_map, List.length_range]; omega, fun s hs => ?_⟩ <;> simp only [List.mem_append, List.mem_map] at hs
  · rcases hs with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> exact le_rfl
  · obtain ⟨_, -, rfl⟩ := hs; exact le_rfl
attribute [local irreducible] Key.circuit batch in
theorem runs_first (τ : ℕ → Fq) : Runs τ keySizes (Key.circuit down)
    fun a => a.map (Key.Out1.map up) = (Key.circuit LinearMap.id (up ∘ τ)).run.2 := by
  have hlog := log_length (Key.circuit_asks (LinearMap.id : (Fin 1 → Fq) →ₗ[Fq] _) (up ∘ τ))
  refine ⟨by decide, Relay.fine_batch (g := pair) le_rfl _ _ _ _ _ (m := 1) (Key.circuit_asks down τ) (first_shape τ).1 (by decide),
    goes_of (gl := Option.map (Key.Out1.map up)) (P := (· = (Key.circuit LinearMap.id (up ∘ τ)).run.2)) _ ?_, (first_shape τ).2⟩
  rw [batch_map, ← Key.circuit_map, up_down]
  exact clear_batch pair _ _ _ _ _ (by decide) (hlog ▸ by decide) ((pairs_le _ (circuit_pairs _)).trans (by rw [hlog]; decide))
theorem runs_second (N : ℕ) (hN : N ≤ 64) (τ : ℕ → Fq) (K base) : Runs τ (productSizes N) (Key.products down slots N K base) fun _ => True := by
  have e1 : (productSizes N).randoms = N * 256 * 11 := Nat.zero_add _
  have e2 : (productSizes N).covers = N * 256 * 11 := rfl
  refine ⟨by omega, Relay.fine_batch le_rfl _ _ _ _ _ (m := 11) (Key.products_asks down slots N K base τ) ⟨fun s hs => ?_, fun _ => trivial⟩ (by omega),
    goes_of (gl := fun x i p c => up (x i p c)) (P := fun _ => True) _ ?_, le_refl 1 |>.trans (by omega), ?_, fun _ => trivial⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hs
    have := List.getElem_mem hi
    generalize (Key.prodShows _ _ _ _)[i] = s at this
    simp only [Key.prodShows, List.mem_flatMap, List.mem_map] at this
    obtain ⟨_, -, _, -, _, -, rfl⟩ := this
    simp [Key.Slots.mulShow]
  · have hlog := log_length (Key.products_asks (LinearMap.id : (Fin 1 → Fq) →ₗ[Fq] _) slots N (fun i a c => up (K i a c)) (fun p c => up (base p c)) (up ∘ τ))
    have d : slots.d = 11 := rfl
    rw [batch_map, ← Key.products_map, up_down]
    exact fun V h h' => ⟨(clear_batch pair _ _ _ _ _ (by omega) (by erw [hlog, d]; omega)
      ((pairs_le _ (products_pairs _ _ _ _ _)).trans (by rw [hlog, d]; omega)) V h h').1, fun _ _ => trivial⟩
  · rw [List.length_mapIdx, Key.length_prodShows, show slots.d = 11 from rfl]; omega
theorem shares_same (v : Fq) : Shares (g := pair) ∅ 0 (fun _ => v) (up v) := by
  have e : Lagrange.interpolate (univ \ ∅ : Finset (Fin 2)) helperPt (fun _ => v) = C v :=
    (Lagrange.eq_interpolate_of_eval_eq _ (Deal.helper_inj (by omega)).injOn (degree_C_le.trans_lt (by simp)) fun _ _ => eval_C).symm
  exact ⟨by rw [e, natDegree_C], by rw [e]; funext s; simp [toLanes, GyreHelped.Engine.evalAt, up]⟩
variable {O : Oracles} {a : Fin 2} {x x' : Party duo}
theorem second_eq (k : Keeps x x') (r : x'.rho = x.rho) : Party.second O (mem a) x' a = Party.second O (mem a) x a := by
  unfold Party.second Party.forms Party.stream Party.batch
  rw [drawn_eq (w := mem a) k.2.1 k.1, k.2.1, k.2.2, r]
theorem finish_keeps : let f : Party duo := (Party.finish O (mem a) x a).2
    Keeps x f ∧ f.rho = x.rho ∧ f.two = x.two ∧ f.phase = .final ∧ f.kid = (mem a).kidOf O f.dg x.rho x.t := ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
theorem forms_zero {τ γ ms} (h : ∀ p, ∀ u ∈ x.got p, u = 0) : Party.forms (oracles τ γ ms) (mem a) x a = zeroForms _ _ _ _ _ := by
  have e (p c f) : Deal.formTaken [(mem a).c.l] ((mem a).c.seeds p) ((mem a).c.helper p) ((mem a).values (oracles τ γ ms))
      (fun b => Party.stream (oracles τ γ ms) (mem a) x p b) a (x.got p) c f = 0 := formTaken_zero _ _ _ _ (h p) c f
  unfold Party.forms
  simp only [e]
  rfl
theorem Trail.tail {α : Type} {p : Fin 2 → Part pair α} {T k z} (t : Trail O p T (.new pair) (T :: k) z) (hT : ∀ a, (p a).task = T) :
    ∃ u, (∀ a, ((Helper.new pair).round O (p a) (p a).task).2 = u) ∧ Trail O p T u k z := by
  cases t with | cons r _ t => exact ⟨_, fun a => let ⟨_, e⟩ := r a; by rw [hT, e], t⟩
theorem Trail.all {α : Type} {p : Fin 2 → Part pair α} {T k z} (t : Trail O p T (.new pair) k z) (a) : z = (p a).after O k := by
  rw [← List.append_nil k] at t
  obtain ⟨u, e, t, -⟩ := t.split
  cases t
  exact (e a).symm

theorem crew_walk {τ : ℕ → Fq} {o : Key.Out1 Fq} {rho : Rho} {A B} (hρ : o.rho = fun b => ((rho b).val : Fq)) (hA : expand rho = some A)
    (uniq : ∀ r : Option (Key.Out1 Fq), r.map (Key.Out1.map up) = (Key.circuit LinearMap.id (up ∘ τ)).run.2 → r = some o)
    (hb : slots.baseAt A o.s1 = B) {bad₁ bad₂ : List (Input 1) → Finset (Ext Fq)} (hbad : ∀ V, #(bad₁ V) ≤ 2 ^ 25 ∧ #(bad₂ V) ≤ 2 ^ 25) :
    ∃ (O : Oracles) (l : Fin 2 → List Bytes) (f : Fin 2 → Party duo) (m₁ m₂ : List Bytes), Walk O (fun a => (mem a).start O 0) l f ∧
      Walk O f (fun _ => [List.replicate 64 0]) (fun a => { f a with phase := .done }) ∧
      (∀ a, (f a).phase = .final ∧ (f a).kid = 0 ∧ Party.forms O (mem a) (f a) a = zeroForms _ _ _ _ _ ∧ (f a).rho = rho ∧
        (f a).one.node O (Party.first O (mem a) (f a) a) = .pass (some o)) ∧
      ∀ j, Fair (c := duo) O ∅ (fun a => Party.first O (mem a) (f a) a) (fun a => (f a).one) (fun _ => m₁) (fun _ => τ) 0 bad₁ j ∧
        Fair (c := duo) (α := Fin 1 → Fin 256 → Fin 11 → Fq) O ∅ (fun a => Party.second O (mem a) (f a) a) (fun a => (f a).two) (fun _ => m₂) (fun _ => τ) 0 bad₂ j := by
  have R₁ := runs_first τ
  have R₂ := runs_second 1 (by omega) τ 0 B
  obtain ⟨γ₁, -, g₁⟩ := pick bad₁ (fun V => (hbad V).1) _ _ _ [.dealt, .taken] 0 R₁.tidy
  obtain ⟨γ₂, -, g₂⟩ := pick bad₂ (fun V => (hbad V).2) _ _ _ [.dealt, .taken] 0 R₂.tidy
  generalize hK₁ : inner τ keySizes (Key.circuit down) = K₁ at g₁
  generalize hK₂ : inner τ (productSizes 1) (Key.products down slots 1 0 B) = K₂ at g₂
  let γ (m : ℕ) := if m = 7 then γ₁ else γ₂
  let ms (m : ℕ) := if m = 7 then msgs γ₁ (List.replicate 32 7) K₁ else msgs γ₂ (List.replicate 32 8) K₂
  have n7 : number (List.replicate 32 7) % 256 = 7 := by decide
  have n8 : number (List.replicate 32 8) % 256 = 8 := by decide
  have kid (a : Fin 2) : (mem a).run (oracles τ γ ms) = ofFn (0 : Dig) := rfl
  choose x₁ x₂ x₃ x₄ b₀ s₀ p₀ p₄ v₄ z₄ using fun a => opening (τ := τ) (γ := γ) (ms := ms) (a := a)
  obtain ⟨y₁, t₁, q₁, ⟨r, hr, d₁⟩, f₁, c₁⟩ := batch_run (τ := τ) (γ := γ) (ms := ms) (w := fun a => Party.first (oracles τ γ ms) (mem a) (x₄ a) a)
    (T := List.replicate 32 7) (bad := bad₁) (z := keySizes) (c := Key.circuit down) (fun a => ⟨rfl, kid a, rfl, rfl, congrArg Key.circuit (at_down _)⟩) R₁ rfl (by rw [n7, hK₁]; rfl) (by rw [n7, hK₁]; exact g₁)
  obtain rfl := uniq r hr
  rw [n7] at t₁ f₁
  generalize hO : oracles τ γ ms = O at *
  obtain ⟨u₁, e₁, t₁'⟩ := Trail.tail (k := nonces :: delivery :: say γ₁ false K₁) t₁ fun _ => hO ▸ rfl
  let u (a : Fin 2) : Party duo := Party.absorb O (mem a) { x₄ a with phase := .middle, one := y₁ } y₁.dg
  have du (a) : Party.drawn O (mem a) (u a) a = some o := by rw [Party.drawn]; erw [d₁ a]
  have nu (a) : Party.node O (mem a) (u a) a = tailC (mem a) a o (zeroForms _ _ _ _ _) 0 := by
    rw [Party.node, rest_some O (mem a) a (u a) (du a), show (u a).view = [] from v₄ a, ← hO, forms_zero (x := u a) (z₄ a)]; rfl
  have w₁ := feed (z := u) t₁' (by simp) q₁ (fun a x => { x₄ a with one := x }) (fun a _ => by simp [p₄ a])
    (fun a x b r x' e c => helps_next (.inr (.inl (p₄ a))) (q := (r, _)) (by
      rw [Party.helps]; simp only [p₄ a, Party.relay]; erw [e]; simp only [Except.bind, if_neg c]))
    fun a x b r e => helps_next (.inr (.inl (p₄ a))) (q := (19 :: wire (((ofFn o.coins).map (·, 0)).map (·.1)), _)) (by
      rw [Party.helps]; simp only [p₄ a, Party.relay]; erw [e]; simp only [Except.bind, if_pos q₁]
      exact (by rw [Party.speak]; simp only [nu, tailC] :
        Party.speak O (mem a) (u a) a = .ok (19 :: wire (((ofFn o.coins).map (·, 0)).map (·.1)), u a)))
  choose m₂ m₃ m₄ m₅ x₆ b₁ b₃ s₁ ns k₄ k₅ kp r₆ using fun a => middle (τ := τ) (γ := γ) (ms := ms) (a := a) (x := u a) hρ hA rfl
    (congrArg (List.countP _) (v₄ a)) (hO ▸ nu a)
  rw [hO] at s₁ ns k₄ k₅
  have d₆ (a) : Party.drawn O (mem a) (x₆ a) a = some o := (drawn_eq (w := mem a) (kp a).2.1 (kp a).1).trans (du a)
  have z₆ (a) : Party.forms O (mem a) (x₆ a) a = zeroForms _ _ _ _ _ := hO ▸ forms_zero fun p => (kp a).2.2 ▸ z₄ a p
  obtain ⟨y₂, t₂, q₂, -, f₂, c₂⟩ := batch_run (τ := τ) (γ := γ) (ms := ms) (w := fun a => Party.second O (mem a) (x₆ a) a)
    (T := List.replicate 32 8) (bad := bad₂) (z := productSizes 1) (c := Key.products down slots 1 0 B) (fun a => ⟨rfl, kid a, hO ▸ rfl, rfl, by
      show Key.products _ _ _ _ _ = _
      rw [d₆, z₆, r₆, hA, at_down, ← hb]; rfl⟩) R₂ rfl (by rw [n8, hK₂]; rfl) (by rw [n8, hK₂]; exact g₂)
  rw [n8, hO] at t₂ f₂
  obtain ⟨u₂, e₂, t₂'⟩ := Trail.tail (k := nonces :: delivery :: say γ₂ false K₂) t₂ fun _ => hO ▸ rfl
  let f (a : Fin 2) : Party duo := (Party.finish O (mem a) { x₆ a with phase := .products, two := y₂ } a).2
  have w₂ := feed (z := f) t₂' (by simp) q₂ (fun a x => { x₆ a with phase := .products, two := x }) (fun a _ => by simp)
    (fun a x b r x' e c => helps_next (by simp) (q := (r, _)) (by
      rw [Party.helps]; simp only [Party.relay]; erw [e]; simp only [Except.bind, if_neg c]))
    fun a x b r e => helps_next (by simp) (q := Party.finish O (mem a) { x₆ a with phase := .products, two := y₂ } a) (by
      rw [Party.helps]; simp only [Party.relay]; erw [e]; simp only [Except.bind, if_pos q₂])
  have fk (a) := finish_keeps (O := O) (a := a) (x := { x₆ a with phase := .products, two := y₂ })
  have w₃ : Walk O f (fun _ => [List.replicate 64 0]) fun a => { f a with phase := .done } :=
    .cons (fun a => helps_next (by simp [(fk a).2.2.2.1, f]) (q := ([], _)) (by
      rw [Party.helps, (fk a).2.2.2.1]
      refine (if_neg (by simp)).trans (if_pos fun e _ => ?_)
      have : e.val < 2 := e.2
      rw [List.drop_replicate, List.take_replicate, min_eq_left (by omega), ← hO, seal_zero])) (safe_phase fun a => by simp [(fk a).2.2.2.1, f]) (.nil _)
  have w₀ := Walk.cons (fun a => (s₀ a).1) (safe_phase fun _ => nofun) <| .cons (fun a => (s₀ a).2.1) (safe_phase fun a => by simp [(p₀ a).1]) <|
    .cons (fun a => (s₀ a).2.2.1) (safe_phase fun a => by simp [(p₀ a).2.1]) <|
    .cons (fun a => by rw [(s₀ a).2.2.2, e₁]) (safe_phase fun a => by simp [(p₀ a).2.2]) <| w₁.append <|
    .cons (fun a => (s₁ a).1) (safe_node fun a _ _ e => by cases (nu a).symm.trans e) <| .cons (fun a => (s₁ a).2.1) (safe_node fun a => (ns a).1) <|
    .cons (fun a => (s₁ a).2.2.1) (safe_node fun a => (ns a).2) <| .cons (fun a => (s₁ a).2.2.2.1) (safe_seal (by simp) k₄) <|
    .cons (fun a => by rw [(s₁ a).2.2.2.2, e₂]) (safe_seal (by rw [List.length_ofFn]; norm_num) k₅) w₂
  have e1 : (fun a => Party.first O (mem a) (f a) a) = fun a => Party.first O (mem a) (x₄ a) a :=
    _root_.funext fun a => first_eq (w := mem a) ((fk a).1.2.1.trans (kp a).2.1)
  have e2 : (fun a => Party.second O (mem a) (f a) a) = fun a => Party.second O (mem a) (x₆ a) a :=
    _root_.funext fun a => second_eq (x' := f a) (fk a).1 (fk a).2.1
  have o1 : (fun a => (f a).one) = fun _ => y₁ := _root_.funext fun a => (fk a).1.1.trans (kp a).1
  have o2 : (fun a => (f a).two) = fun _ => y₂ := _root_.funext fun a => (fk a).2.2.1
  refine ⟨O, _, f, ms 7, ms 8, w₀, w₃, fun a => ⟨(fk a).2.2.2.1, (fk a).2.2.2.2.trans (hO ▸ rfl),
    hO ▸ forms_zero fun p => ((fk a).1.2.2.trans (kp a).2.2) ▸ z₄ a p, (fk a).2.1.trans (r₆ a), by rw [congrFun e1 a, congrFun o1 a]; exact d₁ a⟩, fun j => ?_⟩
  rw [e1, e2, o1, o2]
  exact ⟨⟨fun a _ => ⟨t₁.all a, f₁.1 a⟩, f₁.2.1, f₁.2.2, c₁⟩, fun a _ => ⟨t₂.all a, f₂.1 a⟩, f₂.2.1, f₂.2.2, c₂⟩

/-- **Two helpers end.** For one committee, tapes and points, and any sets of bad coins, some oracles and messages meet the premises of
`KeyTrue`, `ProductsTrue`, `SecretsTrue` and `Agree` together, with no corrupt helper and both at their end. -/
theorem crew_met : ∃ (c : Committee) (τ₁ τ₁' τ₂ τ₂' : Fin c.M → ℕ → Fq) (k : Fin c.M → Fin c.N × Fin 284 × Fin 11 → Fq)
    (base : Fin c.M → Fin 256 × Fin 11 → Fq), ∀ bad₁ bad₂ : List (Input 1) → Finset (Ext Fq), (∀ V, #(bad₁ V) ≤ 2 ^ 25 ∧ #(bad₂ V) ≤ 2 ^ 25) →
    ∃ O K raw, ∃ (u : Crew c) (l m₁ m₂ : Fin c.M → List Bytes), let y a := u.after O K raw a (l a)
      (∀ a, (∀ i e d, ((y a).forms O (u.member a) a).key i e d = k a (i, e, d)) ∧ ∀ p d, slots.baseAt ((expand (y a).rho).getD 0)
        ((((y a).drawn O (u.member a) a).map (·.s1)).getD 0) p d = base a (p, d)) ∧
      (∀ j, Fair O ∅ (fun a => (y a).first O (u.member a) a) (fun a => (y a).one) m₁ τ₁ τ₁' bad₁ j ∧
        Fair (α := Fin c.N → Fin 256 → Fin 11 → Fq) O ∅ (fun a => (y a).second O (u.member a) a) (fun a => (y a).two) m₂ τ₂ τ₂' bad₂ j ∧
        (y j).phase = .done) ∧ TrueSeals O K raw u ∅ l ∧ TrueEchoes O K raw u ∅ l ∧
      ∃ (x : Key.Out1 (Fin 1 → Fq)) (o : Fin c.M → Key.Out1 Fq), (∀ a, (y a).one.Keeps O ((y a).first O (u.member a) a) (some (o a))) ∧
        (∀ i, Shares (g := c.geo) ∅ c.h (fun a => (o a).s1 i) (x.s1 i)) ∧ (∀ i, Shares (g := c.geo) ∅ c.h (fun a => (o a).s2 i) (x.s2 i)) ∧
        ∀ i, Shares (g := c.geo) ∅ c.h (fun a => (o a).rho i) (x.rho i) := by
  obtain ⟨rho, A', hA'⟩ := GyreHelped.Witness.expands
  obtain ⟨A, hA⟩ : ∃ A, expand rho = some A := ⟨_, by rw [GyreHelpedBatch.expand, hA']; rfl⟩
  obtain ⟨Ψ, hΨ⟩ := Key.generates.1
  obtain ⟨t₀, h₀⟩ := Key.premisesExist.2
  obtain ⟨o', ho⟩ := Option.ne_none_iff_exists'.1 h₀
  have run := (hΨ t₀ (0, 0, rho)).2.1
  rw [ho, show Key.clear (Ψ (t₀, 0, 0, rho)).1 = up ∘ Gyre.Circuit.nth (Ψ (t₀, 0, 0, rho)).1 from rfl] at run
  generalize Gyre.Circuit.nth (Ψ (t₀, 0, 0, rho)).1 = τ at run
  obtain ⟨o, hρ, uniq⟩ : ∃ o : Key.Out1 Fq, (o.rho = fun b => ((rho b).val : Fq)) ∧
      ∀ r : Option (Key.Out1 Fq), r.map (Key.Out1.map up) = (Key.circuit LinearMap.id (up ∘ τ)).run.2 → r = some o :=
    ⟨(o'.drawn (0, 0, rho)).map down, rfl, fun r e => by
      rw [run] at e
      obtain ⟨r', e₁, e₂⟩ := Option.map_eq_some_iff.1 e
      exact e₁.trans (congrArg some (congrArg (Key.Out1.map down) e₂))⟩
  generalize hb : slots.baseAt A o.s1 = B
  refine ⟨duo, fun _ => τ, 0, fun _ => τ, 0, 0, fun _ u => B u.1 u.2, fun bad₁ bad₂ hbad => ?_⟩
  obtain ⟨O, l, f, m₁, m₂, w₀, w₃, hf, fair⟩ := crew_walk hρ hA uniq hb hbad
  refine ⟨O, flat, 0, crew, fun a => l a ++ [List.replicate 64 0], fun _ => m₁, fun _ => m₂, ?_⟩
  intro y
  have en : y = fun a => { f a with phase := .done } := _root_.funext (w₀.append w₃).ends
  have dr (a) : Party.drawn O (mem a) (f a) a = some o := by rw [Party.drawn, (hf a).2.2.2.2]
  refine ⟨fun a => ?_, fun j => ?_, fun a _ m b s v L t p sl _ rd e _ => ?_, fun a _ _ e _ => ⟨l e, List.prefix_append .., ?_⟩,
    o.map up, fun _ => o, fun a => .inr ?_, fun _ => shares_same _, fun _ => shares_same _, fun _ => shares_same _⟩
  · rw [en]
    exact ⟨fun i e d => congrArg (·.key i e d) (hf a).2.2.1, fun p d => by
      show slots.baseAt ((expand (f a).rho).getD 0) (((Party.drawn O (mem a) (f a) a).map (·.s1)).getD 0) p d = _
      rw [dr, (hf a).2.2.2.1, hA, ← hb]; rfl⟩
  · rw [en]; exact ⟨(fair j).1, (fair j).2, rfl⟩
  · obtain ⟨k, c, rfl, rfl, h1, h2⟩ := (w₀.append w₃).at p
    exact ⟨k e, h1 e, h2 a s v L t sl rd e⟩
  · rw [show crew.after O flat 0 e (l e) = f e from w₀.ends e, show crew.after O flat 0 a _ = _ from congrFun en a]
    exact ⟨(hf e).1, (hf e).2.1.trans (hf a).2.1.symm⟩
  · rw [en]; exact (hf a).2.2.2.2
end Refine.GyreHelpedBatch.Witness.Crew
