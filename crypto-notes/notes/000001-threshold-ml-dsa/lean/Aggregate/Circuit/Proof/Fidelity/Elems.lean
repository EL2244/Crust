import Aggregate.Circuit.Proof.Fidelity.Gadget
import Aggregate.Circuit.Statement.Fidelity.Elements
import Aggregate.Inner.Statement.Link
open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Inner

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Walk

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Tree

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K}

theorem bindM {α β} {p : M R α} {f : α → M R β} {Φ : α → Prop} {Ψ : α → β → Prop}
    (hp : Spec X σ p Φ) (hf : ∀ a, Spec X σ (f a) (Ψ a)) :
    Spec X σ (p >>= f) fun b => ∃ a, Φ a ∧ Ψ a b :=
  hp.bind fun a => (hf a).mono fun _ _ h ha => ⟨a, ha, h⟩

theorem pureM {α} (a : α) : Spec X σ (pure a) fun b => b = a := Spec.pure fun _ => rfl

theorem bindT {α β} {p : T R α} {f : α → T R β} {Φ} {Ψ : α → Mach K → β → Mach K → Prop}
    (hp : SpecT X σ p Φ) (hf : ∀ a, SpecT X σ (f a) (Ψ a)) :
    SpecT X σ (p >>= f) fun m b m' => ∃ a m₁, Φ m a m₁ ∧ Ψ a m₁ b m' := fun t =>
  Spec.bind (p := p t) (f := fun r => f r.1 r.2) (hp t) fun r =>
    (hf r.1 r.2).mono fun _ _ h ha => ⟨r.1, _, ha, h⟩

theorem pureT {α} (a : α) : SpecT X σ (pure a) fun m b m' => b = a ∧ m' = m := fun _ =>
  Spec.pure fun _ => ⟨rfl, rfl⟩

theorem liftT {α} {p : M R α} {Φ} (hp : Spec X σ p Φ) :
    SpecT X σ (lift p) fun m a m' => Φ a ∧ m' = m := fun _ =>
  hp.bind fun _ => Spec.pure fun _ h => ⟨h, rfl⟩

theorem monoT {α} {p : T R α} {Φ Ψ : Mach K → α → Mach K → Prop} (hp : SpecT X σ p Φ)
    (h : σ (stmt 0) = 1 → ∀ m a m', Φ m a m' → Ψ m a m') : SpecT X σ p Ψ := fun t =>
  (hp t).mono fun _ h1 hΦ => h h1 _ _ _ hΦ

@[simp] theorem val_nil : val φ σ ([] : Lc R) = 0 := by simp [val]
theorem val_add (a b : Lc R) : val φ σ (add X.O a b) = val φ σ a + val φ σ b := by
  simp [val, ev_add]
theorem val_one (h : σ (stmt 0) = 1) : val φ σ (one X.O) = 1 := by simp [val, ev_one h]
theorem val_compl (h : σ (stmt 0) = 1) (a : Lc R) : val φ σ (compl X.O a) = 1 + val φ σ a := by
  simp [val, ev_compl h]
theorem val_eq1 (h : σ (stmt 0) = 1) (a b : Lc R) :
    val φ σ (eq1 X.O a b) = 1 + val φ σ a + val φ σ b := by
  simp only [val, ev_eq1 h, map_add, map_one]; ring
theorem val_sum (l : List (Lc R)) : val φ σ (sum X.O l) = (l.map (val φ σ)).sum := by
  rw [val, ev_sum, map_list_sum, List.map_map]; rfl

theorem two_E (X : Model K R) (φ : R →ₐ[K] E) : (2 : E) = 0 := by rw [← map_ofNat φ 2, X.two, map_zero]

theorem v_mul (a b : Lc R) : Spec X σ (mul X.O a b) fun c => val φ σ c = val φ σ a * val φ σ b :=
  (spec_mul a b).mono fun _ _ h => by rw [val, h, map_mul]; rfl
theorem v_sq (a : Lc R) : Spec X σ (sq X.O a) fun c => val φ σ c = val φ σ a ^ 2 :=
  (spec_sq a).mono fun _ _ h => by rw [val, h, map_pow]; rfl
theorem v_mulAdd (a b d : Lc R) :
    Spec X σ (mulAdd X.O a b d) fun c => val φ σ c = val φ σ a * val φ σ b + val φ σ d :=
  (spec_mulAdd a b d).mono fun _ _ h => by rw [val, h, map_add, map_mul]; rfl
theorem v_assertMul (a b c : Lc R) :
    Spec X σ (assertMul a b c) fun _ => val φ σ a * val φ σ b = val φ σ c :=
  (spec_assertMul a b c).mono fun _ _ h => by rw [val, val, val, ← map_mul, h]
theorem v_assertEq (a b : Lc R) : Spec X σ (assertEq X.O a b) fun _ => val φ σ a = val φ σ b :=
  (spec_assertEq a b).mono fun _ _ h => by rw [val, val, h]
theorem v_prod (l : List (Lc R)) :
    Spec X σ (prod X.O l) fun c => val φ σ c = (l.map (val φ σ)).prod :=
  (spec_prod l).mono fun _ _ h => by rw [val, h, map_list_prod, List.map_map]; rfl
theorem v_inv (a : Lc R) : Spec X σ (inv X.O a) fun _ => val φ σ a ≠ 0 :=
  (spec_inv a).mono fun _ _ h => (map_ne_zero φ).2 h.1

theorem map_eqv (n : ℕ) (p : ℕ → R) (j : ℕ) : φ (eqv n p j) = eqv n (fun k => φ (p k)) j := by
  simp only [eqv, map_prod]; exact prod_congr rfl fun b _ => by split_ifs <;> simp

theorem pv_put (p : Pt R) (k : ℕ) (v : Lc R) :
    pv φ σ (Tree.put p k v) = Function.update (pv φ σ p) k (val φ σ v) := by
  funext i; by_cases h : i = k <;> simp [pv, Tree.put, h]
theorem pv_cat (m : ℕ) (a b : Pt R) :
    pv φ σ (cat m a b) = XLink.cat m (pv φ σ a) (pv φ σ b) := by
  funext i; simp only [pv, cat, XLink.cat]; split_ifs <;> rfl
theorem pv_nil : pv φ σ (fun _ => ([] : Lc R)) = fun _ => 0 := by funext; simp [pv]

theorem point_vec {l : List (Lc R)} {n : ℕ} (h : l.length = n) :
    point (vec n (pv φ σ (ofList l))) = pv φ σ (ofList l) := by
  funext k; unfold point; split_ifs with hk
  · rfl
  · simp [pv, ofList, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ k)]

variable (X σ) in
inductive Reads : Mach K → List (Lc R) → Mach K → Prop
  | nil (m) : Reads m [] m
  | cons {m m₁ m' a l} : ReadE X σ m a m₁ → Reads m₁ l m' → Reads m (a :: l) m'

variable (X σ) in
inductive Draws : Mach K → List (Lc R) → Mach K → Prop
  | nil (m) : Draws m [] m
  | cons {m m₁ m' a l} (e : List K) : e.length = 4 → m.squeeze X 4 = some (e, m₁) →
      ev σ a = elem X e → Draws m₁ l m' → Draws m (a :: l) m'

theorem Reads.append {m m₁ m' a b} (h : Reads X σ m a m₁) (h' : Reads X σ m₁ b m') :
    Reads X σ m (a ++ b) m' := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h (ih h')

theorem Draws.append {m m₁ m' a b} (h : Draws X σ m a m₁) (h' : Draws X σ m₁ b m') :
    Draws X σ m (a ++ b) m' := by
  induction h with
  | nil => exact h'
  | cons e h1 h2 h3 _ ih => exact .cons e h1 h2 h3 (ih h')

theorem reads_of {ι} {l : List ι} {m r m'} (h : Thread (fun _ => ReadE X σ) l m r m') :
    r.length = l.length ∧ Reads X σ m r m' := by
  induction h with
  | nil => exact ⟨rfl, .nil _⟩
  | cons h _ ih => exact ⟨by simp [ih.1], .cons h ih.2⟩

theorem t_readEs (H : Steps X σ) (n : ℕ) :
    SpecT X σ (readEs X.O n) fun m l m' => l.length = n ∧ Reads X σ m l m' :=
  monoT (H.readEs n) fun _ _ _ _ h => by simpa using reads_of h

theorem t_readE (H : Steps X σ) : SpecT X σ (readE X.O) fun m a m' => Reads X σ m [a] m' :=
  monoT H.readE fun _ _ _ _ h => .cons h (.nil _)

theorem t_chal (H : Steps X σ) : SpecT X σ (Transcript.chal X.O) fun m a m' => Draws X σ m [a] m' := by
  intro t s hs
  obtain ⟨h0, e, h1, h2⟩ := H.chal t s hs
  obtain ⟨-, r, m₁, ⟨h3, -, h4⟩, -, -⟩ :=
    bindT (H.squeeze 4) (fun w => pureT (joined X.O w)) t s hs
  refine ⟨h0, .cons e ?_ h1 h2 (.nil _)⟩
  rw [h1] at h4
  rw [(Prod.mk.inj (Option.some.inj h4)).1, List.length_map, h3]

theorem t_chals (H : Steps X σ) (n : ℕ) :
    SpecT X σ (chals X.O n) fun m l m' => l.length = n ∧ Draws X σ m l m' := by
  suffices h : ∀ l : List ℕ, SpecT X σ (seqT (fun _ => Transcript.chal X.O) l)
      fun m r m' => r.length = l.length ∧ Draws X σ m r m' from
    monoT (h (List.range n)) fun _ _ _ _ h => by simpa using h
  intro l
  induction l with
  | nil => exact monoT (pureT _) fun _ _ _ _ h => by rw [h.1, h.2]; exact ⟨rfl, .nil _⟩
  | cons i l ih =>
    refine monoT (bindT (t_chal H) fun a => bindT ih fun r => pureT (a :: r)) ?_
    rintro - m _ _ ⟨a, m₁, h1, r, m₂, ⟨hl, h2⟩, rfl, rfl⟩
    exact ⟨by simp [hl], h1.append h2⟩

theorem elems_nil : elems X φ [] = pv φ σ (ofList []) := by
  funext i; simp [elems, elem, pv, ofList]

theorem elems_cons {e ws : List K} {a : Lc R} {l} (he : e.length = 4) (ha : ev σ a = elem X e)
    (h : elems X φ ws = pv φ σ (ofList l)) : elems X φ (e ++ ws) = pv φ σ (ofList (a :: l)) := by
  funext i
  cases i with
  | zero => simp [elems, pv, ofList, val, ha, ← he]
  | succ i =>
    have : (e ++ ws).drop (4 * (i + 1)) = ws.drop (4 * i) := by
      rw [show 4 * (i + 1) = e.length + 4 * i by omega, List.drop_length_add_append]
    have h' := congrFun h i
    simp only [elems, this] at h' ⊢
    exact h'

theorem Reads.words {m l m'} (h : Reads X σ m l m') : ∃ ws, ws.length = 4 * l.length ∧
    m' = (Op.e l.length).run X m ws ∧ elems X φ ws = pv φ σ (ofList l) := by
  induction h with
  | nil => exact ⟨[], rfl, rfl, elems_nil⟩
  | @cons m m₁ m' a l h _ ih =>
    obtain ⟨e, he, ha, rfl⟩ := h
    obtain ⟨ws, hl, rfl, hv⟩ := ih
    refine ⟨e ++ ws, by simp [he, hl]; omega, ?_, elems_cons he ha hv⟩
    simp only [Op.run, List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    congr 1
    · funext m i
      rw [show 4 * (i + 1) = e.length + 4 * i by omega, List.drop_length_add_append]
    · simp [← he]

theorem Draws.words {m l m'} (h : Draws X σ m l m') : ∃ ws, ws.length = 4 * l.length ∧
    squeezes X (List.replicate l.length 4) m = some (ws, m') ∧ elems X φ ws = pv φ σ (ofList l) := by
  induction h with
  | nil => exact ⟨[], rfl, rfl, elems_nil⟩
  | cons e he hs ha _ ih =>
    obtain ⟨ws, hl, h1, hv⟩ := ih
    exact ⟨e ++ ws, by simp [he, hl]; omega, by simp [List.replicate_succ, squeezes, hs, h1], elems_cons he ha hv⟩

theorem Reads.runs {S M : Type} {k : M → Prot S} {parse : (ℕ → E) → M} {n l m m₁ ss s m'}
    (h : Reads X σ m l m₁) (hn : l.length = n)
    (hk : Runs X (k (parse (pv φ σ (ofList l)))) ss m₁ s m') :
    Runs X (.send M k) (msgE X φ n false parse :: ss) m s m' := by
  obtain ⟨ws, hl, rfl, hv⟩ := h.words (φ := φ)
  subst hn
  refine .msg ws (by simp [lens, Op.len, hl]) ?_
  rw [hv]
  simpa [absorbs, Op.len, ← hl] using hk

theorem Reads.runsClosed {S M : Type} {k : M → Prot S} {parse : (ℕ → E) → M} {n l m m₁ ss s m'}
    (h : Reads X σ m l m₁) (hn : l.length = n)
    (hk : Runs X (k (parse (pv φ σ (ofList l)))) ss (m₁.boundary X) s m') :
    Runs X (.send M k) (msgE X φ n true parse :: ss) m s m' := by
  obtain ⟨ws, hl, rfl, hv⟩ := h.words (φ := φ)
  subst hn
  refine .msg ws (by simp [lens, Op.len, hl]) ?_
  rw [hv]
  simpa [absorbs, Op.len, ← hl, Op.run] using hk

theorem Draws.runs {S C : Type} {μ} {k : C → Prot S} {parse : (ℕ → E) → C} {n l m m₁ ss s m'}
    (h : Draws X σ m l m₁) (hn : l.length = n)
    (hk : Runs X (k (parse (pv φ σ (ofList l)))) ss m₁ s m') :
    Runs X (.chal C μ k) (drawE X φ n parse :: ss) m s m' := by
  obtain ⟨ws, -, h1, hv⟩ := h.words (φ := φ)
  subst hn
  refine .draw h1 ?_
  rw [show ahead X [] m₁ = [] from rfl, List.append_nil, hv]; exact hk

theorem Draws.runsLater {S C D : Type} {μ} {k : C × D → Prot S} {parse : (ℕ → E) → C} {later}
    {dec : List K → D} {n l m m₁ ss s m'} (h : Draws X σ m l m₁) (hn : l.length = n)
    (hk : Runs X (k (parse (pv φ σ (ofList l)), dec (ahead X later m₁))) ss m₁ s m') :
    Runs X (.chal (C × D) μ k) (drawL X φ n parse later dec :: ss) m s m' := by
  obtain ⟨ws, hl, h1, hv⟩ := h.words (φ := φ)
  subst hn
  refine .draw h1 ?_
  rw [← hl, List.take_left, List.drop_left, hv]; exact hk

theorem runs_ret {S : Type} {s s' : S} {m : Mach K} (h : s = s') : Runs X (ret s) [] m s' m :=
  h ▸ .ret _ _

theorem runs_bind {S T : Type} {p : Prot S} {f : S → Prot T} {ss ts m a m₁ b m₂}
    (h : Runs X p ss m a m₁) (h' : Runs X (f a) ts m₁ b m₂) : Runs X (p.bind f) (ss ++ ts) m b m₂ := by
  induction h with
  | ret => exact h'
  | skip ws hl _ ih => exact .skip ws hl (ih h')
  | more hs _ ih => exact .more hs (ih h')
  | msg ws hl _ ih => exact .msg ws hl (ih h')
  | draw hs _ ih => exact .draw hs (ih h')

theorem runs_map {S T : Type} {p : Prot S} {f : S → T} {ss m a m' b} (h : Runs X p ss m a m')
    (e : f a = b) : Runs X (p.map f) ss m b m' := by
  simpa [Prot.map] using runs_bind h (f := fun s => ret (f s)) (runs_ret e)

theorem runs_check {S : Type} {b : Prop} [Decidable b] {p : Prot S} {ss m s m'} (hb : b)
    (h : Runs X p ss m s m') : Runs X (check b p) ss m s m' := by
  rwa [Prot.check, if_pos hb]

end Aggregate.Iop.Fidelity.Walk
