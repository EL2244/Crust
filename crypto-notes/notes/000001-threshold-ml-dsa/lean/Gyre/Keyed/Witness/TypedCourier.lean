import Gyre.Keyed.Witness.Typed
import Gyre.Keyed.Proof.Frame
/-! # The courier of the typed witness, followed by more moves -/
noncomputable section
namespace Gyre.Keyed.Typed.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} {π : Primitives} {α β : Type}

/-- The courier, and then the moves `k`. -/
def courierWith (enc : Use × Digest → Bytes) (z₀ : Seeds p.N π) (δ : Party p → Party p → Ext Fq → Rows p Fq)
    (k : Outside p π (Digest × Bytes × Sig)) : Adversary p π := fun keys => do
  let σ ← each p.N fun i => if i ∈ p.C then do closed (π.sig.sign (z₀.id i).2 (enc (.link, ← query (.hash (.link [] (z₀.kem i).1)))))
    else (·.sigs i) <$> order (.link i [])
  let _ ← order (.record ⟨mixed z₀ keys, [], σ, 0⟩)
  let a ← each p.N fun i => order (.start i .keygen)
  let M : Hellos p π := fun i => (a i).hello
  let d ← each p.N fun i => order (.deal i M (fun l => (a l).sigs l) fun _ _ => none)
  let sid : Digest ← query (.hash (.list (← query (.hash (.task .keygen 0 none))) M ∅))
  let γ ← each p.N fun i => (d i).head.elim (pure 0) fun h => do query (.coin (← query (.hash (.gamma sid i h.1.digests))))
  let _ ← each p.N fun j => order (.test j p.Cᶜ (fun i => (d i).head.map (·.1))
    (fun i => ((d i).head.bind (·.2 j)).map (moved (δ i j (γ i)))) (fun i => (d i).sigs i) fun _ => none)
  k

section Run
variable {S : Prop} {g : (x : In p π) → x.Out} {z z₀ : Seeds p.N π} {enc : Use × Digest → Bytes} {mat : Rho → Vec 6 Fq → List Fq}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {keys : Public p.N π}
/-- A process of key generation that has passed its test stands live before the first event. -/
def Fresh (x : Proc p π) : Prop := x.job = .keygen ∧ (x.seen.isSome → x.halted = false ∧ ∃ V, x.seen = some ⟨p.Cᶜ, [], V⟩)
theorem Sure.and {c : Code p π α} {b P} {Q : α → Prop} (h : Sure S g z c b P) (l : Leaves Q c) : Sure S g z c b fun a b' => P a b' ∧ Q a := by
  have key (c : Code p π α) (l : Leaves Q c) (b) : ∀ y ∈ (lawWith (host S g z) c b).support, Q y.1 := by
    induction c generalizing b with
    | ret a => intro y hy; cases (PMF.mem_support_pure_iff ..).1 hy; exact l
    | draw d k ih => intro y hy; obtain ⟨a, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 hy; exact ih a (l a) b y ha
    | ask x k ih => intro y hy; obtain ⟨a, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 hy; exact ih a.1 (l a.1) a.2 y ha
  exact fun r hr => ⟨h r hr, key c l b r hr⟩
theorem fresh_test {task} {x : Proc p π} {j} (hx : Ready task x j) (c b h w s a) : Leaves (fun r => Fresh r.2) (test enc mat c x b p.Cᶜ h w s a) := by
  have no {y : Proc p π} (e : y.job = x.job) (e' : y.seen = x.seen) : Fresh y := ⟨e.trans hx.job, fun k => by rw [e', hx.seen] at k; cases k⟩
  unfold test
  refine lv_seq _ fun _ => lv_ite (fun _ => no rfl rfl) fun _ => lv_seq _ fun _ => lv_ite (fun _ => no rfl rfl) fun _ => lv_seq _ fun _ => ?_
  refine lv_ite (fun _ => lv_seq _ fun _ => no rfl rfl) fun _ => lv_seq _ fun _ => lv_ite (fun _ => ?_) fun _ => no rfl rfl
  split <;> exact lv_seq _ fun _ => lv_map _ fun _ => ⟨hx.job, fun _ => ⟨hx.halted, _, rfl⟩⟩
theorem courierWith_runs (hp : Tidy p) (hz : Sound z) (hz₀ : Sound z₀) (ha : Apart z₀ z.public) {δ : Party p → Party p → Ext Fq → Rows p Fq}
    (hδ : ∀ i j γ, total γ (δ i j γ) = 0 ∧ (j = i ∨ j ∈ seeded (honest p) i → δ i j γ = 0))
    {k : Outside p π (Digest × Bytes × Sig)} {Q : (Digest × Bytes × Sig) × State p π × Book p.N π → Prop}
    (hk : ∀ u : State p π × Book p.N π, u.1.procs.length = #p.Cᶜ → u.1.record.isSome → (∃ task M K, listed M = honest p ∧
      ∀ j ∉ p.C, ∃ x, u.1.procs[j.val]? = some x ∧ Tested S g z task M K δ x j ∧ Fresh x) →
      ∀ r ∈ (lawWith (under (host S g z) (answer enc mat Γ H E z.public)) k u).support, Q r) :
    ∀ r ∈ (lawWith (under (host S g z) (answer enc mat Γ H E z.public)) (courierWith enc z₀ δ k z.public) (⟨∅, none, [], [], [], [], false⟩, .empty)).support, Q r := by
  intro r hr
  have lt {i : Party p} (hi : i ∉ p.C) : i.val < #p.Cᶜ := not_le.1 (mt (hp.first i).2 hi)
  obtain ⟨⟨σ, u⟩, h₀, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨⟨_, u₀⟩, h₀', hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨n₀, c₀, v₀⟩ := recorded hz hz₀ ha _ h₀ _ h₀'
  dsimp only at n₀ c₀ v₀ hr
  generalize ht : g (.hash (.task .keygen 0 none)) = task
  generalize hc : (⟨mixed z₀ z.public, [], σ, 0⟩ : Record p π) = c at c₀
  obtain ⟨⟨a, u₁⟩, h₁, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨⟨n₁, c₁, -⟩, p₁, -⟩ := each_support (I := fun k u => u.1.procs.length = min k #p.Cᶜ ∧ u.1.record = some c ∧
      ∀ l, Valid enc g z u.2 l .link (.link [] (mixed z₀ z.public l).2) (σ l))
    (P := fun j (a : Sent p π) u => ∀ i : Party p, i.val = j → (i ∈ p.C → a.hello = none) ∧ (i ∉ p.C → ∃ x, u.1.procs[j]? = some x ∧
      Ready task x i ∧ x.batch = none ∧ a.hello = some (x.nonce, x.spare.1) ∧
      Valid enc g z u.2 i .hello (.hello task i x.nonce x.spare.1) (a.sigs i)))
    _ 0 (fun i u hu => by
      rw [zero_add] at hu ⊢
      subst hc ht
      refine order_sure ?_
      dsimp only
      by_cases hi : i ∈ p.C
      · have := (hp.first i).1 hi
        simp only [drive, hu.2.1]
        refine Is.then (.each (v := fun _ => True) fun l => .signedBy (hu.2.2 l)) ?_
        rw [if_pos fun k => k.1 hi]
        exact .pure ⟨⟨by rw [hu.1]; omega, rfl, hu.2.2⟩, fun i' e => by cases Fin.ext e; exact ⟨fun _ => rfl, fun k => absurd hi k⟩,
          fun _ _ _ k => k⟩
      · have := lt hi
        have hl : u.1.procs.length = i := by rw [hu.1]; omega
        intro r hr
        obtain ⟨x, e, a₀, a₁, a₂, a₃, a₄, y, a₅⟩ := sure_start hz hi (by have := hp.procs; omega) hu.2.1 ha.1 hu.2.2 r hr
        refine ⟨⟨by rw [e, List.length_append, hl, List.length_singleton]; omega, a₀, fun l => a₅ ▸ (hu.2.2 l).cons y⟩, fun i' e' => ?_,
          fun j hj a k i' e' => ⟨(k i' e').1, fun hi' => ?_⟩⟩
        · cases Fin.ext e'
          exact ⟨fun k => absurd k hi, fun _ => ⟨x, by rw [e, ← hl]; exact List.getElem?_concat_length, a₁, a₂, a₃, a₄⟩⟩
        · obtain ⟨x', b₁, b₂, b₃, b₄, b₅⟩ := (k i' e').2 hi'
          exact ⟨x', by rw [e, List.getElem?_append_left (by omega), b₁], b₂, b₃, b₄, a₅ ▸ b₅.cons y⟩)
    _ ⟨by simp [n₀], c₀, v₀⟩ _ h₁
  simp only [zero_add] at n₁ c₁ p₁ hr
  have hN : #p.Cᶜ ≤ p.N := (card_le_univ _).trans (by simp)
  generalize hM : (fun i => (a i).hello) = M at hr
  have hM (i) : M i = (a i).hello := (congrFun hM i).symm
  have hC (l) : (M l).isSome ↔ l ∉ p.C := by
    rw [hM]
    by_cases hl : l ∈ p.C
    · simp [(p₁ l l rfl).1 hl, hl]
    · obtain ⟨x, -, -, -, e, -⟩ := (p₁ l l rfl).2 hl
      simp [e, hl]
  obtain ⟨⟨d, u₂⟩, h₂, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨⟨n₂, c₂, -⟩, p₂, -⟩ := each_support (I := fun k u => u.1.procs.length = #p.Cᶜ ∧ u.1.record = some c ∧
      (∀ l, ∀ m ∈ M l, Valid enc g z u.2 l .hello (.hello task l m.1 m.2) ((a l).sigs l)) ∧
      ∀ i ∉ p.C, k ≤ i.val → ∃ x, u.1.procs[i.val]? = some x ∧ Ready task x i ∧ x.batch = none ∧ M i = some (x.nonce, x.spare.1))
    (P := fun j (o : Sent p π) u => ∀ i : Party p, i.val = j → (i ∈ p.C → o.head = none) ∧ (i ∉ p.C → ∃ x k, u.1.procs[j]? = some x ∧
      Ready task x i ∧ Dealt S g z task M i k x ∧ o.head = x.own ∧
      Valid enc g z u.2 i .header (.head (sidOf g task M) i (headOf S g z task M i k)) (o.sigs i)))
    _ 0 (fun i u hu => by
      rw [zero_add] at hu ⊢
      obtain ⟨i₁, i₂, i₃, i₄⟩ := hu
      refine order_sure ?_
      dsimp only
      by_cases hi : i ∈ p.C
      · have := (hp.first i).1 hi
        simp only [drive, Move.proc, List.getElem?_eq_none (i₁.trans_le this), i₂]
        exact .pure ⟨⟨i₁, i₂, i₃, fun l hl k => i₄ l hl (by omega)⟩,
          fun i' e => by cases Fin.ext e; exact ⟨fun _ => rfl, fun k => absurd hi k⟩, fun _ _ _ k => k⟩
      · obtain ⟨x, hx, a₁, a₂, a₃⟩ := i₄ i hi le_rfl
        simp only [drive, Move.proc, hx, i₂]
        refine (sure_deal hz hi a₁ a₂ a₃ hC hp.size i₃).map _ fun o b' ⟨k, b₁, b₂, b₄, b₅, y, b₆⟩ => ?_
        refine ⟨⟨by simpa using i₁, rfl, fun l m hm => b₆ ▸ (i₃ l m hm).cons y, fun l hl k => ?_⟩, fun i' e' => ?_,
          fun j hj a k i' e' => ⟨(k i' e').1, fun hi' => ?_⟩⟩
        · rw [List.getElem?_set_ne (by omega)]; exact i₄ l hl (by omega)
        · cases Fin.ext e'
          exact ⟨fun k => absurd k hi, fun _ => ⟨_, k, List.getElem?_set_self (i₁ ▸ lt hi), b₁, b₂, b₄, b₅⟩⟩
        · obtain ⟨x', k', c₁, c₂, c₃, c₅, c₆⟩ := (k i' e').2 hi'
          exact ⟨x', k', by rw [List.getElem?_set_ne (by omega), c₁], c₂, c₃, c₅, b₆ ▸ c₆.cons y⟩)
    _ ⟨by rw [n₁]; omega, c₁, fun l m hm => by
      obtain ⟨x, -, -, -, e, v⟩ := (p₁ l l rfl).2 ((hC l).1 (by rw [Option.mem_def.1 hm]; rfl))
      rw [hM, e] at hm; cases hm; exact v, fun l hl _ => by
      obtain ⟨x, a₁, a₂, a₃, e, -⟩ := (p₁ l l rfl).2 hl
      exact ⟨x, a₁, a₂, a₃, (hM l).trans e⟩⟩ _ h₂
  simp only [zero_add] at n₂ c₂ p₂ hr
  have hK (i : Party p) : ∃ k, i ∉ p.C → ∃ x, u₂.1.procs[i.val]? = some x ∧ Ready task x i ∧ Dealt S g z task M i k x ∧
      (d i).head = x.own ∧ Valid enc g z u₂.2 i .header (.head (sidOf g task M) i (headOf S g z task M i k)) ((d i).sigs i) := by
    by_cases hi : i ∈ p.C
    · exact ⟨0, fun k => absurd hi k⟩
    · obtain ⟨x, k, e⟩ := (p₂ i i rfl).2 hi
      exact ⟨k, fun _ => ⟨x, e⟩⟩
  obtain ⟨K, hK⟩ := axiomOfChoice hK
  have hd (i) : (d i).head = if i ∈ p.C then none else some (headOf S g z task M i (K i), parcels S g z task M i (K i)) := by
    split_ifs with hi
    · exact (p₂ i i rfl).1 hi
    · obtain ⟨x, -, -, e, e', -⟩ := hK i hi
      exact e'.trans e.2.1
  rw [lawWith_seq, query_is, PMF.pure_bind, lawWith_seq, query_is, PMF.pure_bind, ht, lawWith_seq,
    lawWith_each _ _ (fun i => if i ∈ p.C then 0 else gammaOf S g z task M i (K i)) _ fun i => by
      rw [hd i]; split_ifs
      exacts [rfl, by rw [Option.elim_some, lawWith_seq, query_is, PMF.pure_bind]; exact query_is _], PMF.pure_bind] at hr
  obtain ⟨⟨o, u₃⟩, h₃, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨⟨n₃, c₃, -⟩, p₃, -⟩ := each_support (I := fun k u => u.1.procs.length = #p.Cᶜ ∧ u.1.record = some c ∧ u.2 = u₂.2 ∧
      ∀ i ∉ p.C, k ≤ i.val → u.1.procs[i.val]? = u₂.1.procs[i.val]?)
    (P := fun n (_ : Sent p π) u => ∀ j : Party p, j.val = n → j ∉ p.C → ∃ x, u.1.procs[n]? = some x ∧ Tested S g z task M K δ x j ∧ Fresh x)
    _ 0 (fun j u hu => by
      rw [zero_add] at hu ⊢
      obtain ⟨i₁, i₀, i₂, i₃⟩ := hu
      refine order_sure ?_
      dsimp only
      by_cases hj : j ∈ p.C
      · have := (hp.first j).1 hj
        simp only [drive, Move.proc, List.getElem?_eq_none (i₁.trans_le this), i₀]
        exact .pure ⟨⟨i₁, i₀, i₂, fun l hl k => i₃ l hl (by omega)⟩, fun i' e k => by cases Fin.ext e; exact absurd hj k,
          fun _ _ _ k => k⟩
      · obtain ⟨x, hx, a₁, a₂, -⟩ := hK j hj
        simp only [drive, Move.proc, (i₃ j hj le_rfl).trans hx, i₀, a₂.1, Option.elim_some, step, a₁.halted, a₁.seen, Option.isSome_none,
          Bool.false_eq_true, or_self, if_false]
        refine ((sure_test (K := K) (δ := δ) hp.ok hz hj a₁ hC hp.size.1 ?_ a₂ (fun i => by rw [hd i]; split_ifs <;> rfl) (fun i => ?_)
          (fun i hi => by obtain ⟨_, -, -, -, -, v⟩ := hK i hi; exact i₂ ▸ v) fun i γ => ?_).and (fresh_test a₁ ..)).map _
          fun o b' ⟨⟨b₁, b₂⟩, b₃⟩ => ⟨⟨by simpa using i₁, rfl, b₁.trans i₂, fun l hl k => ?_⟩, fun i' e' _ => ?_, fun n hn a k i' e' hi' => ?_⟩
        · refine min_eq_left (hp.rows.trans_eq (congrArg _ (congrArg card ?_)))
          ext l; simp [listed, hC]
        · rw [hd i]
          by_cases hi : i ∈ p.C
          · simp [hi]
          · simp only [if_neg hi, Option.bind_some, parcels]
            by_cases e : i = j
            · rw [if_neg fun q => q.2 e.symm, if_neg fun q => q.2 e]; rfl
            · rw [if_pos ⟨hj, Ne.symm e⟩, if_pos ⟨hi, e⟩]; rfl
        · rw [listed_honest hC]
          exact hδ ..
        · rw [List.getElem?_set_ne (by omega)]; exact i₃ l hl (by omega)
        · cases Fin.ext e'
          exact ⟨_, List.getElem?_set_self (i₁ ▸ lt hj), b₂, b₃⟩
        · rw [List.getElem?_set_ne (by omega)]; exact k i' e' hi')
    _ ⟨n₂, c₂, rfl, fun _ _ _ => rfl⟩ _ h₃
  simp only [zero_add] at p₃
  exact hk u₃ n₃ (by rw [c₃]; rfl) ⟨task, M, K, listed_honest hC, fun j hj => p₃ j j rfl hj⟩ r hr
end Run
end Gyre.Keyed.Typed.Witness
