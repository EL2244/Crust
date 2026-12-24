import Sylvanite.Spec.Games
import Sylvanite.Proof.Math.Oracle.Basic
/-! Generic facts about lazily sampled oracles that the client simulation uses. -/
open PMF ENNReal
namespace Sylvanite.Client
open Sylvanite.Comp Privacy

section ro
variable {Q : Type} {R : Q → Type} [DecidableEq Q] {α β : Type} (D : ∀ q, PMF (R q))

/-- The output law depends on the table only through its lookups. -/
theorem run_congr (c : Comp Q R α) {L L' : Log Q R} (h : ∀ q, L.get q = L'.get q) :
    (c.run (ro D) L).map Prod.fst = (c.run (ro D) L').map Prod.fst := by
  induction c generalizing L L' with
  | pure a => simp [PMF.pure_map]
  | sample p k ih => simp only [run_sample, PMF.map_bind]; congr 1; funext b; exact ih b h
  | query q k ih =>
    simp only [run_query, PMF.map_bind]
    cases e : L.get q with
    | some r => rw [ro_of_some D e, ro_of_some D (h q ▸ e)]; simpa using ih r h
    | none =>
      rw [ro_of_none D e, ro_of_none D (h q ▸ e)]
      simp only [PMF.bind_map, Function.comp_def]
      congr 1; funext r
      refine ih r fun q' => ?_
      by_cases hq : q' = q
      · subst hq; simp
      · rw [Log.get_cons_ne hq, Log.get_cons_ne hq, h]

theorem presample (c : Comp Q R α) (q : Q) (L : Log Q R) (hq : L.get q = none) :
    ((D q).bind fun r => (c.run (ro D) (⟨q, r⟩ :: L)).map Prod.fst)
      = (c.run (ro D) L).map Prod.fst := by
  induction c generalizing L with
  | pure a => simp [PMF.pure_map]
  | sample p k ih =>
    simp only [run_sample, PMF.map_bind]; rw [PMF.bind_comm]; congr 1; funext b; exact ih b L hq
  | query q' k ih =>
    simp only [run_query, PMF.map_bind]
    by_cases e : q' = q
    · subst e
      rw [ro_of_none D hq]
      simp only [ro_of_some D (Log.get_cons_self _ _ _), PMF.pure_bind, PMF.bind_map,
        Function.comp_def]
    · cases e' : L.get q' with
      | some r =>
        have : ∀ r0, Log.get (⟨q, r0⟩ :: L) q' = some r := fun r0 => by rw [Log.get_cons_ne e, e']
        simp only [ro_of_some D (this _), ro_of_some D e', PMF.pure_bind]
        exact ih r L hq
      | none =>
        have : ∀ r0, Log.get (⟨q, r0⟩ :: L) q' = none := fun r0 => by rw [Log.get_cons_ne e, e']
        simp only [ro_of_none D (this _), ro_of_none D e', PMF.bind_map, Function.comp_def]
        rw [PMF.bind_comm]; congr 1; funext r
        rw [← ih r (⟨q', r⟩ :: L) (by rw [Log.get_cons_ne (Ne.symm e), hq])]
        congr 1; funext r0
        refine run_congr D _ fun x => ?_
        by_cases h1 : x = q
        · subst h1; rw [Log.get_cons_ne (Ne.symm e)]; simp
        · by_cases h2 : x = q'
          · subst h2; rw [Log.get_cons_ne h1]; simp
          · simp only [Log.get_cons_ne h1, Log.get_cons_ne h2]

/-- A query whose answer is dropped does not change the output law. -/
theorem redundant (c : Comp Q R α) (q : Q) (L : Log Q R) :
    ((ro D q L).bind fun o => (c.run (ro D) o.2).map Prod.fst) = (c.run (ro D) L).map Prod.fst := by
  cases e : L.get q with
  | some r => rw [ro_of_some D e, PMF.pure_bind]
  | none => rw [ro_of_none D e, PMF.bind_map]; exact presample D c q L e
end ro

section split
variable {Q Q' σ σ' α : Type} {R : Q → Type} {R' : Q' → Type}
  (h : ∀ q, σ → PMF (R q × σ)) (h' : ∀ q, σ' → PMF (R' q × σ'))

/-- Keeps the left oracle and simulates the right one inside. -/
noncomputable def keepL : ∀ q : Q ⊕ Q', σ' → Comp Q R (SumR R R' q × σ')
  | .inl q, s => (·, s) <$> ask q
  | .inr q, s => coin (h' q s)

/-- Keeps the right oracle and simulates the left one inside. -/
noncomputable def keepR : ∀ q : Q ⊕ Q', σ → Comp Q' R' (SumR R R' q × σ)
  | .inl q, s => coin (h q s)
  | .inr q, s => (·, s) <$> ask q

theorem run_keepL (c : Comp (Q ⊕ Q') (SumR R R') α) (s : σ) (s' : σ') :
    (c.sim (keepL h') s').run h s
      = (c.run (sumH h h') (s, s')).map fun o => ((o.1, o.2.2), o.2.1) := by
  induction c generalizing s s' with
  | pure a => simp [PMF.pure_map]
  | sample p k ih => simp [ih, PMF.map_bind]
  | query q k ih =>
    rcases q with q | q <;>
      simp [ih, keepL, sumH, PMF.map_bind, PMF.bind_map, Function.comp_def]

theorem run_keepR (c : Comp (Q ⊕ Q') (SumR R R') α) (s : σ) (s' : σ') :
    (c.sim (keepR h) s).run h' s'
      = (c.run (sumH h h') (s, s')).map fun o => ((o.1, o.2.1), o.2.2) := by
  induction c generalizing s s' with
  | pure a => simp [PMF.pure_map]
  | sample p k ih => simp [ih, PMF.map_bind]
  | query q k ih =>
    rcases q with q | q <;>
      simp [ih, keepR, sumH, PMF.map_bind, PMF.bind_map, Function.comp_def]

theorem cost_keepL (w : Q → ℕ) (q : Q ⊕ Q') (s : σ') :
    (keepL (R := R) h' q s).Cost w (q.elim w fun _ => 0) := by
  rcases q with q | q
  · exact (Cost.ask q).map _
  · exact Cost.coin _ _

theorem cost_keepR (w : Q' → ℕ) (q : Q ⊕ Q') (s : σ) :
    (keepR (R' := R') h q s).Cost w (q.elim (fun _ => 0) w) := by
  rcases q with q | q
  · exact Cost.coin _ _
  · exact (Cost.ask q).map _
end split

/-- Deferred sampling: `κ t` is the law of the first game's state when the second game's state is `t`. -/
theorem run_kernel {Q σ τ α : Type} {R : Q → Type} (h : ∀ q, σ → PMF (R q × σ))
    (g : ∀ q, τ → PMF (R q × τ)) (κ : τ → PMF σ)
    (hκ : ∀ q t, (κ t).bind (h q) = (g q t).bind fun o => (κ o.2).map fun s => (o.1, s))
    (c : Comp Q R α) (t : τ) :
    ((κ t).bind fun s => (c.run h s).map Prod.fst) = (c.run g t).map Prod.fst := by
  induction c generalizing t with
  | pure a => simp [PMF.pure_map]
  | sample p k ih =>
    simp only [run_sample, PMF.map_bind]; rw [PMF.bind_comm]; congr 1; funext b; exact ih b t
  | query q k ih =>
    simp only [run_query, PMF.map_bind]
    rw [← PMF.bind_bind, hκ, PMF.bind_bind]
    congr 1; funext o
    rw [PMF.bind_map]; exact ih o.1 o.2

variable (S : Suite) {α β : Type}
open Suite

/-- Counts the queries to the protocol's hashes; `wCl` and `wPk` count those of the client and key proofs. -/
def wP : S.Q → ℕ := Sum.elim (fun _ => 1) fun _ => 0
def wCl : S.Q → ℕ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 0)
def wPk : S.Q → ℕ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun _ => 1)

variable {S}

noncomputable def toH (c : S.M α) (s : S.cl.L × S.pk.L) : Comp S.HQ S.HR (α × (S.cl.L × S.pk.L)) :=
  c.sim (keepL (sumH S.cl.ro S.pk.ro)) s
noncomputable def toCl (c : S.M α) (a : Log S.HQ S.HR) (p : S.pk.L) :
    Comp S.cl.Q S.cl.R ((α × Log S.HQ S.HR) × S.pk.L) :=
  (c.sim (keepR (ro (unif S.HR))) a).sim (keepL S.pk.ro) p
noncomputable def toPk (c : S.M α) (a : Log S.HQ S.HR) (b : S.cl.L) :
    Comp S.pk.Q S.pk.R ((α × Log S.HQ S.HR) × S.cl.L) :=
  (c.sim (keepR (ro (unif S.HR))) a).sim (keepR S.cl.ro) b

theorem run_toH (c : S.M α) (L : S.Logs) :
    (toH c L.2).run (ro (unif S.HR)) L.1 = (c.run S.rom L).map fun o => ((o.1, o.2.2), o.2.1) :=
  run_keepL _ _ c L.1 L.2
theorem run_toCl (c : S.M α) (L : S.Logs) :
    (toCl c L.1 L.2.2).run S.cl.ro L.2.1
      = (c.run S.rom L).map fun o => (((o.1, o.2.1), o.2.2.2), o.2.2.1) := by
  rw [toCl, run_keepL, run_keepR, PMF.map_comp]; rfl
theorem run_toPk (c : S.M α) (L : S.Logs) :
    (toPk c L.1 L.2.1).run S.pk.ro L.2.2
      = (c.run S.rom L).map fun o => (((o.1, o.2.1), o.2.2.1), o.2.2.2) := by
  rw [toPk, run_keepR, run_keepR, PMF.map_comp]; rfl

theorem toH_bound {c : S.M α} {n} (hc : c.Cost (wP S) n) (s) : (toH c s).QBound n :=
  Cost.sim (cost_keepL _ _) hc s
theorem toCl_bound {c : S.M α} {n} (hc : c.Cost (wCl S) n) (a p) : (toCl c a p).QBound n :=
  Cost.sim (cost_keepL _ _) (Cost.sim (cost_keepR _ _) hc a) p
theorem toPk_bound {c : S.M α} {n} (hc : c.Cost (wPk S) n) (a b) : (toPk c a b).QBound n :=
  Cost.sim (cost_keepR _ _) (Cost.sim (cost_keepR _ _) hc a) b

theorem rom_h (q : S.HQ) (L : S.Logs) :
    S.rom (.inl q) L = (ro (unif S.HR) q L.1).map fun o => (o.1, (o.2, L.2)) := rfl
theorem rom_cl (q : S.cl.Q) (L : S.Logs) : S.rom (.inr (.inl q)) L
    = (S.cl.ro q L.2.1).map fun o => (o.1, (L.1, o.2, L.2.2)) := by
  simp only [rom, sumH, PMF.map_comp]; rfl
theorem rom_pk (q : S.pk.Q) (L : S.Logs) : S.rom (.inr (.inr q)) L
    = (S.pk.ro q L.2.2).map fun o => (o.1, (L.1, L.2.1, o.2)) := by
  simp only [rom, sumH, PMF.map_comp]; rfl

@[simp] theorem run_hash (q : S.HQ) (L : S.Logs) :
    (hash q).run S.rom L = (ro (unif S.HR) q L.1).map fun o => (o.1, (o.2, L.2)) := by
  rw [Suite.hash, run_ask]; rfl

theorem run_liftCl (c : Comp S.cl.Q S.cl.R α) (L : S.Logs) :
    (liftCl c).run S.rom L = (c.run S.cl.ro L.2.1).map fun o => (o.1, (L.1, o.2, L.2.2)) := by
  unfold liftCl
  induction c generalizing L with
  | pure a => simp [PMF.pure_map]
  | sample p k ih => simp [ih, PMF.map_bind]
  | query q k ih => simp [ih, rom_cl, PMF.map_bind, PMF.bind_map, Function.comp_def]

theorem run_liftPk (c : Comp S.pk.Q S.pk.R α) (L : S.Logs) :
    (liftPk c).run S.rom L = (c.run S.pk.ro L.2.2).map fun o => (o.1, (L.1, L.2.1, o.2)) := by
  unfold liftPk
  induction c generalizing L with
  | pure a => simp [PMF.pure_map]
  | sample p k ih => simp [ih, PMF.map_bind]
  | query q k ih => simp [ih, rom_pk, PMF.map_bind, PMF.bind_map, Function.comp_def]

/-- A hash query whose answer is dropped does not change the output law. -/
theorem redundant_hash (q : S.HQ) (c : S.M α) (L : S.Logs) :
    ((hash q >>= fun _ => c).run S.rom L).map Prod.fst = (c.run S.rom L).map Prod.fst := by
  have key : ∀ a, (c.run S.rom (a, L.2)).map Prod.fst
      = (((toH c L.2).run (ro (unif S.HR)) a).map Prod.fst).map Prod.fst := fun a => by
    rw [run_toH c (a, L.2), PMF.map_comp, PMF.map_comp]; rfl
  rw [run_bind, run_hash, PMF.bind_map, PMF.map_bind]
  simp only [Function.comp_def, key]
  rw [← PMF.map_bind, redundant, ← key]

/-- The tables of the protocol hashes and of the key proofs only grow. -/
def Grows (L L' : S.Logs) : Prop := L.1 <:+ L'.1 ∧ L.1.Le L'.1 ∧ L.2.2 <:+ L'.2.2

theorem Grows.refl (L : S.Logs) : Grows L L := ⟨List.suffix_refl _, .refl _, List.suffix_refl _⟩
theorem Grows.trans {a b c : S.Logs} (h : Grows a b) (h' : Grows b c) : Grows a c :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

theorem rom_grows (q : S.Q) (L : S.Logs) : ∀ o ∈ (S.rom q L).support, Grows L o.2 := by
  rcases q with q | q | q <;> intro o ho <;>
    simp only [rom, sumH, PMF.map_comp, mem_support_map_iff] at ho <;> obtain ⟨a, ha, rfl⟩ := ho
  · exact ⟨ro_suffix _ ha, ro_le _ ha, List.suffix_refl _⟩
  · exact .refl _
  · exact ⟨List.suffix_refl _, .refl _, ro_suffix _ ha⟩

theorem run_grows (c : S.M α) (L : S.Logs) : ∀ o ∈ (c.run S.rom L).support, Grows L o.2 :=
  run_inv _ (Grows L) (fun q s h o ho => h.trans (rom_grows q s o ho)) c L (.refl _)

theorem run_clLen {c : S.M α} {n} (hc : c.Cost (wCl S) n) (L : S.Logs) :
    ∀ o ∈ (c.run S.rom L).support, o.2.2.1.length ≤ L.2.1.length + n := fun o ho =>
  run_ro_length _ (toCl_bound hc L.1 L.2.2) L.2.1 (((o.1, o.2.1), o.2.2.2), o.2.2.1)
    (by rw [run_toCl, mem_support_map_iff]; exact ⟨o, ho, rfl⟩)

/-- Answers client-proof queries from a private table. -/
noncomputable def inClH : ∀ q : S.Q, S.cl.L → S.M (S.R q × S.cl.L)
  | .inl q, b => (·, b) <$> ask (Q := S.Q) (R := S.R) (.inl q)
  | .inr (.inl q), b => coin (S.cl.ro q b)
  | .inr (.inr q), b => (·, b) <$> ask (Q := S.Q) (R := S.R) (.inr (.inr q))

noncomputable def inCl (c : S.M α) (b : S.cl.L) : S.M (α × S.cl.L) := c.sim inClH b

theorem run_inCl (c : S.M α) (b : S.cl.L) (L : S.Logs) :
    (inCl c b).run S.rom L = (c.run S.rom (L.1, b, L.2.2)).map
      fun o => ((o.1, o.2.2.1), (o.2.1, L.2.1, o.2.2.2)) := by
  unfold inCl
  induction c generalizing b L with
  | pure a => simp [PMF.pure_map]
  | sample p k ih => simp [ih, PMF.map_bind]
  | query q k ih =>
    rcases q with q | q | q <;>
      simp [ih, inClH, rom_h, rom_cl, rom_pk, PMF.map_bind, PMF.bind_map, Function.comp_def]

theorem inCl_cost {w : S.Q → ℕ} {c : S.M α} {n} (hc : c.Cost w n) (b) : (inCl c b).Cost w n :=
  Cost.sim (fun q b => by
    rcases q with q | q | q
    · exact (Cost.ask _).map _
    · exact Cost.coin _ _
    · exact (Cost.ask _).map _) hc b

theorem forFin_cost {Q R} {w : Q → ℕ} {n a : ℕ} {c : Fin n → Comp Q R α}
    (hc : ∀ i, (c i).Cost w a) : (forFin c).Cost w (n * a) := by
  induction n with
  | zero => exact Cost.pure _ _
  | succ n ih =>
    exact (hc 0).bind' (fun _ => (ih fun i => hc i.succ).bind (m := 0) fun _ => Cost.pure _ _)
      (by ring_nf; omega)

theorem hash_cost (w : S.Q → ℕ) (q : S.HQ) : (hash q).Cost w (w (.inl q)) := Cost.ask _

theorem liftCl_cost {w : S.Q → ℕ} {a n} (hw : ∀ q, w (.inr (.inl q)) ≤ a)
    {c : Comp S.cl.Q S.cl.R α} (hc : c.QBound n) : (liftCl c).Cost w (a * n) :=
  Cost.subst (fun q => (Cost.ask _).mono (by simpa using hw q)) (hc.smul a)

theorem liftPk_cost {w : S.Q → ℕ} {a n} (hw : ∀ q, w (.inr (.inr q)) ≤ a)
    {c : Comp S.pk.Q S.pk.R α} (hc : c.QBound n) : (liftPk c).Cost w (a * n) :=
  Cost.subst (fun q => (Cost.ask _).mono (by simpa using hw q)) (hc.smul a)

end Sylvanite.Client
