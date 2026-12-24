import GyreHelped.Engine.Proof.Luck.Steps
import GyreHelped.Engine.Proof.Basic
/-! # Coins in views are the table's values

A step of the host is a move of the game, so the states of its runs are reached states. A step adds a coin to a view only at a
toss, and then the table holds that coin at the view's input. So each coin of an honest view is the table's value (`coinsRead`). -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Function Common Polynomial
namespace Facts

variable {p : Setup} {L : Layer.LockField} {κ : ℕ} {α β : Type}

/-! ## Steps are moves -/

section Moves
variable {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {st st' : State p L × Tab p L}
theorem step_spec (h : Step H E sl ω st st') : ∃ (mv : Move p L) (r : mv.Reply),
    ((r, st'.1), st'.2) ∈ (lawWith tabHost (answer (Q := Empty) (R := fun _ => Unit) H E sl ω mv st.1) st.2).support := by
  obtain ⟨mv, r, hr⟩ := h
  obtain ⟨w, hw, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨⟨r', s'⟩, T'⟩ := w
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact ⟨mv, r', hw⟩
theorem step_next (h : Step H E sl ω st st') : Next H E sl ω st.1 st'.1 :=
  let ⟨mv, r, hr⟩ := step_spec h; ⟨mv, r, fun hl => lawWith_leaves hl _ _ hr rfl⟩
theorem steps_later (h : Relation.ReflTransGen (Step H E sl ω) st st') : Later H E sl ω st.1 st'.1 := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (step_next h)
theorem runs_reached (h : Runs H E sl ω st) : Reached H E sl ω st.1 := steps_later h
end Moves

/-! ## What every end of a program under the table meets -/

/-- Each result of the program under the table, with the table at its end, meets `P`. -/
def Ends (P : α → Tab p L → Prop) (c : Act p L Empty (fun _ => Unit) α) (T : Tab p L) : Prop :=
  ∀ r ∈ (lawWith tabHost c T).support, P r.1 r.2
theorem ends_of_leaves {P : α → Tab p L → Prop} {c : Act p L Empty (fun _ => Unit) α} (h : Leaves (fun a => ∀ T, P a T) c)
    (T : Tab p L) : Ends P c T := fun r hr => lawWith_leaves h T r hr r.2
theorem ends_pure {P : α → Tab p L → Prop} {a : α} {T : Tab p L} (h : P a T) : Ends P (pure a) T := fun r hr => by
  rw [mem_lawWith_pure.1 hr]; exact h
theorem ends_map {P : β → Tab p L → Prop} (f : α → β) {c : Act p L Empty (fun _ => Unit) α} {T : Tab p L}
    (h : Ends (fun a T' => P (f a) T') c T) : Ends P (f <$> c) T := fun r hr => by
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hr
  exact h w hw
theorem Ends.mono {P P' : α → Tab p L → Prop} {c : Act p L Empty (fun _ => Unit) α} {T : Tab p L} (h : Ends P c T)
    (hP : ∀ a T', P a T' → P' a T') : Ends P' c T := fun r hr => hP _ _ (h r hr)
theorem ends_ask (z : Oracle p L) (T : Tab p L) : Ends (fun v T' => T' z = some v) (ask z) T := fun r hr => by
  unfold ask at hr
  rw [lawWith_call] at hr
  simp only [tabHost] at hr
  split at hr
  · rename_i v hv
    rw [PMF.mem_support_pure_iff] at hr
    rw [hr]; exact hv
  · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    simp

/-- A step of a plan adds a coin to the view only at a coin node, and then the table holds it. -/
theorem stepPlan_coin (mk : Marks p κ) (j : Fin p.M) (cv : ℕ → ℕ → Fq)
    (sent : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)) (c : Plan κ Fq α) (mv : Move p L) (x : Proc p κ)
    (said : Log p) (T : Tab p L) :
    Ends (fun y T' => ∀ V v, V ++ [.coin v] <+: y.2.1.view → V ++ [.coin v] <+: x.view ∨
      V = x.view ∧ ∃ t k, c = .coin t k ∧ T' (.coin (mk.coin (Input.hashed V) t)) = some v)
      (stepPlan mk j cv sent c mv x said) T := by
  have keep : ∀ (m : List (List Fq)) (x' : Proc p κ) (l : Log p), (x'.view = x.view ∨ ∃ i, (∀ v, i ≠ .coin v) ∧
      x'.view = x.view ++ [i]) → Ends (fun y T' => ∀ V v, V ++ [.coin v] <+: y.2.1.view → V ++ [.coin v] <+: x.view ∨
      V = x.view ∧ ∃ t k, c = .coin t k ∧ T' (.coin (mk.coin (Input.hashed V) t)) = some v)
      (pure (m, x', l) : Act p L Empty (fun _ => Unit) _) T := by
    rintro m x' l (e | ⟨i, hi, e⟩) <;> refine ends_pure fun V v h => .inl ?_ <;> dsimp only at h <;> rw [e] at h
    · exact h
    · exact (prefix_snoc h).resolve_right fun h => hi v h.2.symm
  unfold stepPlan
  dsimp only
  split
  · exact keep _ _ _ (.inl rfl)
  split
  · exact keep _ _ _ (.inr ⟨.dealt, by simp, rfl⟩)
  · exact keep _ _ _ (.inr ⟨.taken, by simp, rfl⟩)
  · exact keep _ _ _ (.inl rfl)
  · refine keep _ _ _ ?_
    split_ifs
    · exact .inr ⟨.shown _, by simp, rfl⟩
    · exact .inl rfl
  · exact keep _ _ _ (.inl rfl)
  · refine keep _ _ _ ?_
    split_ifs
    · exact .inr ⟨.echoed, by simp, rfl⟩
    · exact .inl rfl
  · exact keep _ _ _ (.inl rfl)
  · refine keep _ _ _ ?_
    split_ifs
    · exact .inr ⟨.listed _, by simp, rfl⟩
    · exact .inl rfl
  · rename_i t k
    refine ends_map _ (Ends.mono (ends_ask (.coin (mk.coin (Input.hashed x.view) t)) T) fun r T' hr V v h => ?_)
    rcases prefix_snoc h with h | ⟨rfl, e⟩
    · exact .inl h
    · exact .inr ⟨rfl, _, _, rfl, by rw [Input.coin.inj e]; exact hr⟩
  · split
    · exact keep _ _ _ (.inl rfl)
    · exact keep _ _ _ (.inl rfl)
  · refine keep _ _ _ ?_
    split
    · split_ifs
      · exact .inr ⟨.sealed _, by simp, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  · exact keep _ _ _ (.inl rfl)

/-! ## The invariant -/

section Coins
variable (E : Rho → Mat) (sl : Key.Slots L) (ω : Table p L)
/-- Each coin of a view in `s'` was in that view in `s`, or is new at its end and held by the table `T'`. -/
def CoinStep (s s' : State p L) (T' : Tab p L) : Prop :=
  (∀ (n : ℕ) x', s'.batches[n]? = some x' → ∀ V v, V ++ [.coin v] <+: x'.view → ∃ x, s.batches[n]? = some x ∧
    (V ++ [.coin v] <+: x.view ∨ V = x.view ∧ ∃ ns t k, x.nonces = some ns ∧ x.signAt E ω V = .coin t k ∧
      T' (.coin (.inl (⟨x.run, x.task, ns⟩, Input.hashed V), t)) = some v)) ∧
  ∀ (n : ℕ) x', s'.keys[n]? = some x' → ∀ V v, V ++ [.coin v] <+: x'.view → ∃ x, s.keys[n]? = some x ∧
    (V ++ [.coin v] <+: x.view ∨ V = x.view ∧ ∃ t k, x.keyAt E sl ω V = .coin t k ∧
      T' (.coin (.inr (x.run, Input.hashed V), t)) = some v)
variable {E sl ω}
theorem coinStep_same {s s' : State p L} (hb : s'.batches = s.batches) (hk : s'.keys = s.keys) (T' : Tab p L) :
    CoinStep E sl ω s s' T' :=
  ⟨fun n x' h V v hV => ⟨x', hb ▸ h, .inl hV⟩, fun n x' h V v hV => ⟨x', hk ▸ h, .inl hV⟩⟩
theorem set_cases {γ : Type} {l : List γ} {n m : ℕ} {x x' y : γ} (hx : l[n]? = some x) (hy : (l.set n x')[m]? = some y) :
    (m = n ∧ y = x') ∨ l[m]? = some y := by
  by_cases e : n = m
  · subst e
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1] at hy
    exact .inl ⟨rfl, (Option.some.inj hy).symm⟩
  · rw [List.getElem?_set_ne e] at hy
    exact .inr hy

theorem keyStep_coin {s : State p L} {n : ℕ} {x : Proc p 1} (hx : s.keys[n]? = some x) (mv : Move p L) {mk : Marks p 1}
    (hm : ∀ V t, mk.coin V t = (.inr (x.run, V), t)) (j : Fin p.M) (cv : ℕ → ℕ → Fq)
    (sent : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)) (f : List (List Fq) × Proc p 1 × Log p → List (List Fq))
    (s₀ : State p L) (h0 : s₀.batches = s.batches ∧ s₀.keys = s.keys) (T : Tab p L) :
    Ends (fun y T' => CoinStep E sl ω s y.2 T') ((fun y => (f y, { s₀ with keys := s₀.keys.set n y.2.1, said := y.2.2 })) <$>
      stepPlan mk j cv sent (x.keyAt E sl ω x.view) mv x s₀.said) T := by
  refine ends_map _ ((stepPlan_coin _ _ _ _ _ _ _ _ T).mono fun y T' hy => ⟨?_, fun m x' hx' V v hV => ?_⟩)
  · exact fun m x' h V v hV => ⟨x', h0.1 ▸ h, .inl hV⟩
  · dsimp only at hx'
    rw [h0.2] at hx'
    rcases set_cases hx hx' with ⟨rfl, rfl⟩ | h
    · exact ⟨x, hx, (hy V v hV).imp id fun ⟨e, t, k, h1, h2⟩ => ⟨e, t, k, by rw [e]; exact h1, hm _ _ ▸ h2⟩⟩
    · exact ⟨x', h, .inl hV⟩

theorem procStep_coin (mv : Move p L) (n : PId) (s : State p L) (T : Tab p L) :
    Ends (fun y T' => CoinStep E sl ω s y.2 T') (procStep E sl (fun _ _ _ _ v => v) ω mv n s) T := by
  unfold procStep
  split
  · split
    · rename_i n x hx
      split
      · rename_i j ns hp hn
        refine ends_map _ ((stepPlan_coin _ _ _ _ _ _ _ _ T).mono fun y T' hy => ⟨fun m x' hx' V v hV => ?_, ?_⟩)
        · rcases set_cases hx hx' with ⟨rfl, rfl⟩ | h
          · refine ⟨x, hx, (hy V v hV).imp id fun ⟨e, t, k, h1, h2⟩ => ⟨e, ns, t, k, hn, by rw [e]; exact h1, h2⟩⟩
          · exact ⟨x', h, .inl hV⟩
        · exact fun m x' h V v hV => ⟨x', h, .inl hV⟩
      · exact ends_pure (coinStep_same rfl rfl _)
    · exact ends_pure (coinStep_same rfl rfl _)
  · split
    · rename_i n x hx
      split
      · rename_i j hp
        refine keyStep_coin hx mv (fun _ _ => rfl) _ _ _ _ _ ?_ T
        split <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩
      · split
        · refine ends_pure ?_
          split_ifs
          · refine ⟨fun m x' h V v hV => ⟨x', h, .inl hV⟩, fun m x' hx' V v hV => ?_⟩
            rcases set_cases hx hx' with ⟨rfl, rfl⟩ | h
            · exact ⟨x, hx, .inl hV⟩
            · exact ⟨x', h, .inl hV⟩
          · exact coinStep_same rfl rfl _
        · exact ends_pure (coinStep_same rfl rfl _)
    · exact ends_pure (coinStep_same rfl rfl _)

theorem answer_coin (H : Bytes → Out) (mv : Move p L) (s : State p L) (T : Tab p L) :
    Ends (fun y T' => CoinStep E sl ω s y.2 T') (answer H E sl ω mv s) T := by
  have same : ∀ T', CoinStep E sl ω s s T' := coinStep_same rfl rfl
  cases mv with
  | deal n nm => exact procStep_coin _ _ _ _
  | take n nm got => exact procStep_coin _ _ _ _
  | send n => exact procStep_coin _ _ _ _
  | shown n o => exact procStep_coin _ _ _ _
  | echo n => exact procStep_coin _ _ _ _
  | pass n => exact procStep_coin _ _ _ _
  | lists n Ls => exact procStep_coin _ _ _ _
  | sealed n Ls => exact procStep_coin _ _ _ _
  | toss n => exact procStep_coin _ _ _ _
  | coin x => refine ends_of_leaves ?_ T; exact leaves_map _ (leaves_all _ fun _ => same)
  | oracle x => refine ends_of_leaves ?_ T; exact leaves_map _ (leaves_all _ fun _ => same)
  | start j r t =>
    refine ends_of_leaves ?_ T
    simp only [answerWith]; split
    · split_ifs
      · refine fun T' => ⟨fun m x' hx' V v hV => ?_, fun m x' h V v hV => ⟨x', h, .inl hV⟩⟩
        rcases getElem?_snoc hx' with h | ⟨-, rfl⟩
        · exact ⟨x', h, .inl hV⟩
        · simp [Proc.start] at hV
      · exact same
    · exact same
  | keygen x r =>
    refine ends_of_leaves ?_ T
    simp only [answerWith]; split_ifs
    · refine fun T' => ⟨fun m x' h V v hV => ⟨x', h, .inl hV⟩, fun m x' hx' V v hV => ?_⟩
      rcases getElem?_snoc hx' with h | ⟨-, rfl⟩
      · exact ⟨x', h, .inl hV⟩
      · simp [Proc.start] at hV
    · exact same
  | join n ns =>
    refine ends_of_leaves ?_ T
    simp only [answerWith]; split
    · rename_i x hx
      split_ifs
      · refine fun T' => ⟨fun m x' hx' V v hV => ?_, fun m x' h V v hV => ⟨x', h, .inl hV⟩⟩
        rcases set_cases hx hx' with ⟨rfl, rfl⟩ | h
        · exact ⟨x, hx, .inl hV⟩
        · exact ⟨x', h, .inl hV⟩
      · exact same
    · exact same
  | handoff n rq named =>
    refine ends_of_leaves ?_ T
    simp only [answerWith]
    split
    · split
      · split
        · split_ifs
          · exact leaves_bind_all _ fun _ => coinStep_same rfl rfl
          · exact same
        · exact same
      · exact same
    · exact same
  | nonce i =>
    refine ends_of_leaves ?_ T
    simp only [answerWith]; split_ifs
    · exact coinStep_same rfl rfl
    · exact same
  | accept i lab named =>
    refine ends_of_leaves ?_ T
    simp only [answerWith]
    split
    · split_ifs
      · exact coinStep_same rfl rfl
      · exact coinStep_same rfl rfl
      · exact same
    · exact same
  | receive i r rc =>
    refine ends_of_leaves ?_ T
    simp only [answerWith]; split_ifs
    · exact coinStep_same rfl rfl
    · exact same
  | round1 a j msg =>
    refine ends_of_leaves ?_ T
    simp only [answerWith]
    split
    · split_ifs
      · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => coinStep_same rfl rfl
      · exact same
    · exact same
  | round2 a j e =>
    refine ends_of_leaves ?_ T
    simp only [answerWith]
    split
    · split_ifs
      · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => coinStep_same rfl rfl
      · exact same
    · exact same
  | round3 a j psi psi' =>
    refine ends_of_leaves ?_ T
    simp only [answerWith]
    split
    · split_ifs
      · refine leaves_bind_all _ fun _ => ?_
        split_ifs
        · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ =>
            leaves_bind_all _ fun _ => coinStep_same rfl rfl
        · exact coinStep_same rfl rfl
      · exact same
    · exact same

variable (E sl ω)
/-- Each coin of a process's view is the table's value at the view's input before it. -/
def CoinInv (st : State p L × Tab p L) : Prop :=
  (∀ (n : ℕ) x ns, st.1.batches[n]? = some x → x.nonces = some ns → ∀ V v, V ++ [.coin v] <+: x.view →
    ∃ t k, x.signAt E ω V = .coin t k ∧ st.2 (.coin (.inl (⟨x.run, x.task, ns⟩, Input.hashed V), t)) = some v) ∧
  ∀ (n : ℕ) x, st.1.keys[n]? = some x → ∀ V v, V ++ [.coin v] <+: x.view →
    ∃ t k, x.keyAt E sl ω V = .coin t k ∧ st.2 (.coin (.inr (x.run, Input.hashed V), t)) = some v
variable {E sl ω}

theorem runs_coinInv {H : Bytes → Out} {st : State p L × Tab p L} (h : Runs H E sl ω st) : CoinInv E sl ω st := by
  induction h with
  | refl => exact ⟨fun n x ns h => by simp [State.empty] at h, fun n x h => by simp [State.empty] at h⟩
  | @tail st st' hr hs ih =>
    have hc : Core E sl ω st.1 := Reached.core (runs_reached hr)
    have he : Extends st.1 st'.1 := Next.extends H E sl ω (step_next hs)
    obtain ⟨mv, r, hw⟩ := step_spec hs
    have grow := tab_grows _ _ _ hw
    obtain ⟨c1, c2⟩ := answer_coin (E := E) (sl := sl) (ω := ω) H mv st.1 st.2 _ hw
    refine ⟨fun n x' ns hx' hn V v hV => ?_, fun n x' hx' V v hV => ?_⟩
    · obtain ⟨x, hx, hcase⟩ := c1 n x' hx' V v hV
      obtain ⟨x'', hx'', g⟩ := he.batches n x hx
      obtain rfl : x'' = x' := Option.some.inj (hx''.symm.trans hx')
      have hb := hc.batch n x hx
      have hn0 : x.nonces = some ns := by
        cases h0 : x.nonces with
        | some ns₀ => rw [← hn, g.nonces ns₀ h0]
        | none =>
          obtain ⟨j, -, -, -, -, h5, -⟩ := hb.own
          rcases hcase with h1 | ⟨-, ns₀, -, -, h1, -⟩
          · rw [(h5 h0).1] at h1; simp at h1
          · rw [h0] at h1; cases h1
      obtain ⟨dn, cn, tn, gt, vw, hl, rfl⟩ := g.upd (hn.trans hn0.symm)
      rcases hcase with h1 | ⟨rfl, ns₀, t, k, h1, h2, h3⟩
      · obtain ⟨t, k, e1, e2⟩ := ih.1 n x ns hx hn0 V v h1
        exact ⟨t, k, (signAt_stable E ω g hb.counted (takesIn_mono ((List.prefix_append _ _).trans h1))).trans e1,
          grow _ _ e2⟩
      · obtain rfl : ns₀ = ns := Option.some.inj (h1.symm.trans hn0)
        exact ⟨t, k, (signAt_stable E ω g hb.counted le_rfl).trans h2, h3⟩
    · obtain ⟨x, hx, hcase⟩ := c2 n x' hx' V v hV
      obtain ⟨x'', hx'', g⟩ := he.keys n x hx
      obtain rfl : x'' = x' := Option.some.inj (hx''.symm.trans hx')
      have hk := (hc.key x (List.mem_of_getElem? hx)).counted
      rw [g.same.2.1]
      rcases hcase with h1 | ⟨rfl, t, k, h2, h3⟩
      · obtain ⟨t, k, e1, e2⟩ := ih.2 n x hx V v h1
        exact ⟨t, k, (keyAt_stable E sl ω g hk (takesIn_mono ((List.prefix_append _ _).trans h1))).trans e1, grow _ _ e2⟩
      · exact ⟨t, k, (keyAt_stable E sl ω g hk le_rfl).trans h2, h3⟩
end Coins
end Facts

/-- **Coins read.** -/
theorem coinsRead : CoinsRead := fun _ _ _ _ _ _ _ _ h => by
  obtain ⟨c1, c2⟩ := Facts.runs_coinInv h
  refine ⟨fun rid a x V r _ hx hV => ?_, fun run a x V c _ hx hV => ?_⟩
  · obtain ⟨h0, -, h2, h3, h4⟩ := member_iff.1 hx
    obtain ⟨rr, t, ns⟩ := rid
    dsimp only at h2 h3 h4
    subst h3 h4
    exact c1 _ x ns h0 h2 V r hV
  · obtain ⟨h0, -, rfl⟩ := keyProc_mem hx
    obtain ⟨n, hn⟩ := List.getElem?_of_mem h0
    exact c2 n x hn V c hV
end GyreHelped.Engine.Luck
