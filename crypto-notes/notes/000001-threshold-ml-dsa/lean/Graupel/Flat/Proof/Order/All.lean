import Graupel.Flat.Proof.Order.Prepare
import Graupel.Flat.Proof.Order.Sign
/-! # Flat Graupel: each request that toSteps sends is allowed by the record -/
noncomputable section
namespace Graupel.Flat.Order
open Classical Finset Function Common Common.Threshold Scene
variable {E : Evaluator} {V : Scene E} {s s' : Record E}

theorem step_post {st : State E} {r n x} (h : Pre V s st r n x) :
    V.Wp (Post V s st r n x) (step (.asked V.F V.C st.secrets n) st r x) s := by
  cases e : st.run r <;> cases x <;> first
    | exact step_start h e | exact step_reveal h e | exact step_fix h e | exact step_sums h e | exact step_sign h e
    | exact step_keys h e | exact step_values h e | (simp only [step, e]; exact h.same)
theorem input_cases {p c x} (e : input p c = some x) : (Starts x → c.isLeft) ∧
    (∀ t, x = .start t → c = .inl (.other (.inl t))) ∧ ∀ o, x = .coinOpeners o → c = .inr x := by
  unfold input at e
  split at e
  · cases e; exact ⟨fun _ => rfl, fun _ e => by cases e; rfl, nofun⟩
  · split at e <;> cases e; exact ⟨fun _ => rfl, nofun, nofun⟩
  · cases e
  · cases e
  · cases e
  next a b =>
    cases e
    exact ⟨fun u => by cases x <;> first | exact u.elim | exact (a _ rfl).elim | exact (b _ _ _ _ rfl).elim,
      fun t u => (a t u).elim, fun _ _ => rfl⟩

variable (V) in
/-- The record agrees with the log, the parties' states and the numbers of the runs. -/
structure Inv (w : Log (scheme V.F V.T V.N)) (st : Party → State E) (num : Party → ℕ → ℕ) (s : Record E) : Prop where
  secrets : ∀ i, (st i).secrets.id = i ∧ (st i).secrets.T = V.T ∧ (st i).secrets.table = V.table ∧
    (st i).secrets.handle = sharing V.F V.T V.N V.table
  corrupt : ∀ i ∈ V.C, w.Corrupt i
  idle : ∀ i r, (∀ t, ¬ w.Started i r t) → (st i).run r = .idle
  next : s.next ≤ blocks V.F V.T V.N .own w
  named : ∀ τ ∈ s.named, τ ∈ prepared V.F V.T V.N .own w
  run : ∀ i r, TieRun V s i (num i r) ((st i).run r)
  batch : ∀ i rid, TieBatch V s i rid ((st i).batch rid)
  lots : ∀ i r i' r', Draws ((st i).run r) → Draws ((st i').run r') → num i r = num i' r' → i = i' ∧ r = r'
  names : ∀ i r r' τ, Holds ((st i).run r) τ → Holds ((st i).run r') τ → r = r'
variable {w : Log (scheme V.F V.T V.N)} {st : Party → State E} {num : Party → ℕ → ℕ}
theorem blocks_le (e) : blocks V.F V.T V.N .own w ≤ blocks V.F V.T V.N .own (w.add e) := Nat.le_add_left ..
theorem Inv.step (h : Inv V w st num s) {i : Party} {r n x c y l} (u : Post V s (st i) r n x y s')
    (number : Draws ((st i).run r) → n = num i r) (starts : Starts x → c.isLeft)
    (start : ∀ t, x = .start t → c = .inl (.other (.inl t)) ∧ n = blocks V.F V.T V.N .own w) :
    Inv V (w.add (.step i r c y.1 l)) (update st i y.2) (update num i (update (num i) r n)) s' := by
  have id := (h.secrets i).1
  have other {i' r'} (ne : ¬ (i' = i ∧ r' = r)) : (update st i y.2 i').run r' = (st i').run r' ∧
      update num i (update (num i) r n) i' r' = num i' r' := by
    by_cases e : i' = i
    · subst e; simp [u.others r' fun e => ne ⟨rfl, e⟩, update_of_ne fun e => ne ⟨rfl, e⟩]
    · simp [update_of_ne e]
  have self : (update st i y.2 i).run r = y.2.run r ∧ update num i (update (num i) r n) i r = n := by simp
  have next : s.next ≤ s'.next := by
    rcases u.next with e | ⟨t, e, e'⟩
    · exact e.ge
    · have := (start t e).2; have := h.next; omega
  have lot {i' r'} (ne : ¬ (i' = i ∧ r' = r)) (d : Draws ((st i').run r')) (e : num i' r' = n) :
      ¬ (Draws ((st i).run r) ∨ s.next ≤ n) := by
    rintro (v | v)
    · exact ne (h.lots _ _ _ _ d v (e.trans (number v)))
    · exact ((h.run i' r').lt d).not_ge (e ▸ v)
  have name {r' τ} (ne : r' ≠ r) (d : Holds ((st i).run r') τ) : ¬ (Holds ((st i).run r) τ ∨ Early (s.phase i τ)) := by
    rintro (v | v)
    · exact ne (h.names _ _ _ _ d v)
    · exact (h.run i r').late d v
  refine ⟨fun i' => ?_, fun i' v => List.mem_cons_of_mem _ (h.corrupt i' v), fun i' r' v => ?_, ?_, fun τ v => ?_, fun i' r' => ?_,
    fun i' rid => ?_, fun i₁ r₁ i₂ r₂ => ?_, fun i' r₁ r₂ τ => ?_⟩
  · by_cases e : i' = i
    · subst e; rw [update_self, u.secrets]; exact h.secrets _
    · rw [update_of_ne e]; exact h.secrets _
  · have old := h.idle i' r' fun t ⟨o, n, m⟩ => v t ⟨o, n, List.mem_cons_of_mem _ m⟩
    by_cases e : i' = i ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := e
      refine self.1.trans ((u.idle old).resolve_right fun z => ?_)
      obtain ⟨t, rfl⟩ := Sum.isLeft_iff.1 (starts z)
      exact v t ⟨_, _, List.mem_cons_self⟩
    · exact (other e).1.trans old
  · rcases u.next with e | ⟨t, e, e'⟩
    · exact e.trans_le (h.next.trans (blocks_le _))
    · obtain ⟨rfl, rfl⟩ := start t e
      exact e'.trans_le (by show _ ≤ t.extra.val + 1 + blocks V.F V.T V.N .own w; omega)
  · rcases u.named τ v with v | ⟨v, e, z⟩
    · obtain ⟨a, b, c, d, e, m, z⟩ := h.named τ v
      exact ⟨a, b, c, d, e, List.mem_cons_of_mem _ m, z⟩
    · exact ⟨i, r, c, v, l, e ▸ List.mem_cons_self, z⟩
  · by_cases e : i' = i ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := e
      rw [self.1, self.2]; exact id ▸ u.run
    · rw [(other e).1, (other e).2]
      refine (h.run i' r').keep u.grows next (fun d => (u.lot _).resolve_right fun v => lot e d v.1 v.2)
        fun τ d => (u.phase _ _).resolve_right fun v => ?_
      rw [id] at v
      obtain ⟨rfl, v⟩ := v
      exact name (fun z => e ⟨rfl, z⟩) d v
  · by_cases e : i' = i
    · subst e; rw [update_self]; exact id ▸ u.batch rid
    · rw [update_of_ne e]
      exact (h.batch i' rid).keep u.grows fun a _ => (u.phase _ _).resolve_right fun v => e (v.1.trans id)
  · by_cases e₁ : i₁ = i ∧ r₁ = r <;> by_cases e₂ : i₂ = i ∧ r₂ = r
    · exact fun _ _ _ => ⟨e₁.1.trans e₂.1.symm, e₁.2.trans e₂.2.symm⟩
    · obtain ⟨rfl, rfl⟩ := e₁
      rw [self.1, self.2, (other e₂).1, (other e₂).2]
      exact fun a b z => (lot e₂ b z.symm (u.draws a)).elim
    · obtain ⟨rfl, rfl⟩ := e₂
      rw [self.1, self.2, (other e₁).1, (other e₁).2]
      exact fun a b z => (lot e₁ a z (u.draws b)).elim
    · rw [(other e₁).1, (other e₁).2, (other e₂).1, (other e₂).2]
      exact h.lots _ _ _ _
  · by_cases e₁ : i' = i ∧ r₁ = r <;> by_cases e₂ : i' = i ∧ r₂ = r
    · exact fun _ _ => e₁.2.trans e₂.2.symm
    · obtain ⟨rfl, rfl⟩ := e₁
      rw [self.1, (other e₂).1]
      exact fun a b => (name (fun z => e₂ ⟨rfl, z⟩) b (by simpa only [id] using u.holds τ a)).elim
    · obtain ⟨rfl, rfl⟩ := e₂
      rw [self.1, (other e₁).1]
      exact fun a b => (name (fun z => e₁ ⟨rfl, z⟩) a (by simpa only [id] using u.holds τ b)).elim
    · rw [(other e₁).1, (other e₂).1]
      exact h.names _ _ _ _
theorem Inv.pre (h : Inv V w st num s) {i : Party} {r n x} (honest : ¬ w.Corrupt i) (number : Draws ((st i).run r) → n = num i r)
    (start : ∀ t, x = .start t → s.next ≤ n ∧ n + t.extra < 2 ^ 64)
    (room : ∀ o, x = .coinOpeners o → (prepared V.F V.T V.N .own w).ncard + 56 ≤ 2 ^ 60) : Pre V s (st i) r n x := by
  obtain ⟨id, T, table, handle⟩ := h.secrets i
  refine ⟨T, table, handle, fun v => honest (h.corrupt i (id ▸ v)), id.symm ▸ (h.run i r).number number, id.symm ▸ h.batch i, start,
    fun o e => le_trans (Nat.add_le_add_right ?_ _) (room o e)⟩
  exact Set.ncard_coe_finset s.named ▸ Set.ncard_le_ncard h.named
theorem Inv.host (x : Move (scheme V.F V.T V.N)) (u : (toSteps V.F V.T V.N V.C).σ) (s : Record E) (h : Inv V u.1.1 u.1.2 u.2 s) :
    V.Wp (fun r s => Inv V r.2.1.1 r.2.1.2 r.2.2 s) ((toSteps V.F V.T V.N V.C).host x u) s := by
  obtain ⟨⟨w, st⟩, num⟩ := u
  rcases x with z | ⟨i, r, c⟩ | i | ⟨_, x⟩
  · exact Wp.map (Wp.op (x := .ora z) (P := fun _ s' => s' = s) trivial fun _ _ => rfl) fun _ _ e => e ▸ h
  · refine .ite (fun v => ?_) fun _ => h
    obtain ⟨honest, ⟨cap, room⟩, new⟩ := v
    cases e : input (st i).secrets c with
    | none =>
      have := h.step (c := c) (l := []) ((h.pre (r := r) (x := .sums 0) honest (fun _ => rfl) nofun nofun).same (o := .refused))
        (fun _ => rfl) False.elim nofun
      rw [update_eq_self (f := num i), update_eq_self (f := num)] at this
      exact this
    | some x =>
      obtain ⟨starts, start, toss⟩ := input_cases e
      have id : (st i).secrets.id = i := (h.secrets i).1
      have go n (first : ∀ t, x = .start t → n = blocks V.F V.T V.N .own w) (number : Draws ((st i).run r) → n = num i r) :
          V.Wp (fun y => Inv V (w.add (.step i r c y.1 (notes y.1))) (update st i y.2) (update num (st i).secrets.id
            (update (num (st i).secrets.id) r n))) (Flat.step (.asked V.F V.C (st i).secrets n) (st i) r x) s := by
        refine (step_post (h.pre honest number (fun t e' => ?_) fun o e => room o (e ▸ toss o e))).mono fun y s' v => ?_
        · obtain rfl := start t e'
          have : t.extra.val + 1 + blocks V.F V.T V.N .own w ≤ 2 ^ 64 := cap
          have : s.next ≤ blocks V.F V.T V.N .own w := h.next
          have := first t e'
          omega
        · rw [id]; exact h.step v number starts fun t e => ⟨start t e, first t e⟩
      refine Wp.map (Wp.map (go _ ?_ fun d => ?_) (P' := fun y => Inv V (w.add (.step i r c y.1.1 (notes y.1.1)))
        (update st i y.1.2) y.2) fun _ _ v => v) fun _ _ v => v
      · rintro t rfl; rfl
      · cases x with
        | start t => rw [show (st i).run r = .idle from h.idle i r (new (starts trivial))] at d; exact d.elim
        | _ => exact congrArg (num · r) id
  · exact h
  · exact x.elim
end Order

theorem ordered : Ordered := fun _ F T N C A _ _ _ g i => by
  let V : Order.Scene _ := ⟨F, T, N, C, g, i.1⟩
  refine Order.Scene.Wp.follows (V := V) (P := fun _ _ => True) _ fun K => ?_
  refine (Order.Scene.Wp.serve (V := V) Order.Inv.host _ ?_).bind fun _ _ _ => trivial
  exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun j v => List.mem_map_of_mem (Finset.mem_toList.2 v), fun _ _ _ => rfl, Nat.zero_le _,
    nofun, fun _ _ => trivial, fun _ _ _ => rfl, fun _ _ _ _ => False.elim, fun _ _ _ _ => False.elim⟩
end Graupel.Flat
