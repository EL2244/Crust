import Freshet.Dealing.Proof.LazyViews.Steps
/-! # The request for a key vector

An honest party reads the commitments at the openings that the coordinator names, the same on both sides. If they give the
deal's digests, the key that it forms is the views game's, unless two openings give one digest or a corrupt lot's digest
was met late. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {a : Rho × Mat} {σ : Joint G} {κ : Fin G.U} {l : Party G} {k : Fin G.K} {π : Plan G}

/-- **The key that the openings give is the views game's**, in a state that is not bad. -/
theorem key_eq (hK : KeyOK σ κ k) (hp : heldPlan σ.L.s κ = some π) (h2 : ¬ TwoOps σ.L) (hl : ¬ σ.L.lateHit = true)
    {ops : Fin G.D → Op} {o : Fin G.D → Dig × RangeKeys.Cover G.toSetting}
    (ho : ∀ i, σ.L.own (.commit (κ, π.place (.inl k) i) (ops i)) = some (o i))
    (hc : ∀ i, (o i).1 = π.deal.cm (π.place (.inl k) i).1 (π.place (.inl k) i).2) :
    ∃ key, σ.VS.keys (G.offset κ + k) = some key ∧ key.t = π.sum k - ∑ i, (o i).2.1 := by
  obtain ⟨π', i0, y, key, e1, -, -, e4, -, -, -, hd, pads, ht, hpad⟩ := hK
  obtain rfl : π = π' := Option.some.inj (hp.symm.trans e1)
  refine ⟨key, e4, ht.trans ?_⟩
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rcases hpad i with ⟨op, e⟩ | e | ⟨-, e⟩
  · by_cases eo : op = ops i
    · subst eo
      rw [ho i] at e
      rw [Option.some.inj e]
    · refine absurd ⟨κ, (π.place (.inl k) i).1, (π.place (.inl k) i).2, op, ops i,
        π.deal.cm (π.place (.inl k) i).1 (π.place (.inl k) i).2, eo, ?_, ?_, ?_⟩ h2
      · by_cases hC : (π.place (.inl k) i).1 ∈ G.C
        · exact .inl hC
        · exact .inr (hd i hC)
      · exact congrArg (Option.map Prod.fst) e
      · exact (congrArg (Option.map Prod.fst) (ho i)).trans (congrArg some (hc i))
  · exact absurd e hl
  · exact absurd ((ho i).trans (by rw [← hc i])) (e (ops i) (o i).2)

theorem act_key_none {s : State G} (h : (s.proc κ l).plan = none) (ops : Fin G.D → Op) :
    act s κ l a (.key k ops) = pure (none, s) := by
  simp only [act, h]
theorem act_key {s : State G} (h : (s.proc κ l).plan = some π) (ops : Fin G.D → Op) :
    act s κ l a (.key k ops) = if s.HoldsPlan κ l π ∧ (s.proc κ l).keys k = none then
      each G.D (fun i => read (.commit (κ, π.place (.inl k) i) (ops i))) >>= fun o =>
        if ∀ i, (o i).1 = π.deal.cm (π.place (.inl k) i).1 (π.place (.inl k) i).2 then
          pure (some (), s.put κ l { s.proc κ l with
            keys := update (s.proc κ l).keys k (some (π.sum k - ∑ i, (o i).2.1)) })
        else pure (none, s)
    else pure (none, s) := by
  simp only [act]
  split
  · rename_i π' h'
    obtain rfl : π = π' := Option.some.inj (h.symm.trans h')
    rfl
  · rename_i h'
    exact absurd (h.symm.trans h') (by simp)

/-- The step on states whose records are up to date. -/
theorem both_key (hG : G.Valid) (h : Rel κ σ) (r : KeysReady κ σ) (hl : l ∉ G.C) (ops : Fin G.D → Op) :
    Both a σ (lRun (act σ.L.s κ l a (.key k ops))) (runO (act σ.R.l.s κ l a (.key k ops)))
      fun x x' σ' => Good κ x.1 x'.1 (σ'.setS x.2 x'.2 σ'.VS) := by
  have sp := h.link.same.proc κ l
  have stay : Both a σ (lRun (pure (none, σ.L.s) : O G (Option Unit × State G))) (runO (pure (none, σ.R.l.s)))
      fun (x x' : Option Unit × State G) σ' => Good κ x.1 x'.1 (σ'.setS x.2 x'.2 σ'.VS) := Both.pure (.inr ⟨rfl, h⟩)
  rcases hπ : (σ.L.s.proc κ l).plan with _ | π
  · rw [act_key_none hπ, act_key_none (sp.plan.symm.trans hπ)]; exact stay
  rw [act_key hπ, act_key (sp.plan.symm.trans hπ)]
  have same : (σ.R.l.s.HoldsPlan κ l π ∧ (σ.R.l.s.proc κ l).keys k = none) ↔
      (σ.L.s.HoldsPlan κ l π ∧ (σ.L.s.proc κ l).keys k = none) := by rw [← h.link.same.holdsPlan, ← sp.keys]
  by_cases hc : σ.L.s.HoldsPlan κ l π ∧ (σ.L.s.proc κ l).keys k = none
  swap
  · rw [if_neg hc, if_neg (mt same.1 hc)]; exact stay
  rw [if_pos hc, if_pos (same.2 hc), lRun_bind, runO_bind]
  have hp : heldPlan σ.L.s κ = some π := (heldPlan_iff hG).2 ⟨l, hl, hc.1⟩
  have hk : σ.R.keyed κ = true := r (by simp [hp])
  have calls : (each G.D fun i => read (.commit (κ, π.place (.inl k) i) (ops i)) : O G _).Calls isCoins 0 := by
    simpa using Prog.Calls.each (o := isCoins) (a := 0)
      (f := fun i => (read (.commit (κ, π.place (.inl k) i) (ops i)) : O G _)) fun i => ⟨le_rfl, fun _ => trivial⟩
  refine (both_run hG h.link (fun _ e => e) _ calls).bind fun o _ τ ⟨eo, lk, rd, ev⟩ => ?_
  subst eo
  have sL : τ.L.s = σ.L.s := by rw [rd.L]
  have sR : τ.R.l.s = σ.R.l.s := by rw [rd.R]
  have hτ : Rel κ τ := rd.rel h lk
  have ho : ∀ i, τ.L.own (.commit (κ, π.place (.inl k) i) (ops i)) = some (o i) := fun i => by
    have := eval_call.1 (eval_each.1 (ev (noDraw_each fun _ _ => trivial)) i)
    simpa [Joint.tab, Point.Own] using this
  rw [← sL, ← sR]
  by_cases hm : ∀ i, (o i).1 = π.deal.cm (π.place (.inl k) i).1 (π.place (.inl k) i).2
  swap
  · rw [if_neg hm, if_neg hm]; exact Both.pure (.inr ⟨rfl, hτ⟩)
  rw [if_pos hm, if_pos hm]
  refine Both.pure ?_
  by_cases h2 : TwoOps τ.L
  · exact .inl (.inr (.inl h2))
  by_cases h3 : τ.L.lateHit = true
  · exact .inl (.inr (.inr h3))
  have hn : (τ.L.s.proc κ l).keys k = none := sL ▸ hc.2
  obtain ⟨key, e1, e2⟩ := key_eq (lk.kd k hk) (sL ▸ hp) h2 h3 ho hm
  have spτ := hτ.link.same.proc κ l
  have I := hτ.link.inv
  have V := hτ.link.votes
  let p1 : Process G := { τ.L.s.proc κ l with keys := update (τ.L.s.proc κ l).keys k (some (π.sum k - ∑ i, (o i).2.1)) }
  let p2 : Process G :=
    { τ.R.l.s.proc κ l with keys := update (τ.R.l.s.proc κ l).keys k (some (π.sum k - ∑ i, (o i).2.1)) }
  have c1 := put_cases (·.plan) τ.L.s κ l p1 rfl κ
  have c2 := put_cases (·.table) τ.L.s κ l p1 rfl κ
  have c3 := put_cases (·.v1) τ.L.s κ l p1 rfl κ
  have c4 := put_cases (·.v3) τ.L.s κ l p1 rfl κ
  refine .inr ⟨rfl, hτ.setS (hτ.link.setS_plain hG (hτ.link.same.put ?_ κ l) (hτ.link.others_put l p1 p2)
    (I.put (fun _ e => e) (fun _ e => e) (I.gotH l) (I.dealOk l) (I.planOk l) (I.tableOk l) fun v e => ?_)
    (put_cases (·.deal) τ.L.s κ l p1 rfl κ) (fun l' π' e => (c1 l').trans e)
    (fun l' b _ => put_cases (·.got b) τ.L.s κ l p1 rfl κ l')
    (fun l' => ⟨put_cases (·.inbox) τ.L.s κ l p1 rfl κ l', put_cases (·.inbox) τ.R.l.s κ l p2 rfl κ l'⟩)
    (fun l' => ⟨put_cases (·.rows) τ.L.s κ l p1 rfl κ l', put_cases (·.rows) τ.R.l.s κ l p2 rfl κ l'⟩)
    ⟨fun l' v hl' => (V.v1 l' v hl').trans (congrArg (fun u => (u v).map (named1 κ)) (c3 l')).symm,
      fun l' v hl' => (V.v3 l' v hl').trans (congrArg (fun u => (u v).map (Names.named κ)) (c4 l')).symm,
      fun l' k' hl' => (V.tabs l' k' hl').trans (congrArg (Option.map _) (c2 l')).symm,
      fun l' k' t hl' e => ?_,
      fun l' hl' e => V.tabled l' hl' fun e' => e ((c2 l').trans e')⟩)⟩
  · exact ⟨spτ.deal, spτ.plan, congrArg (update · k _) spτ.keys, spτ.table, spτ.v1, spτ.v3, spτ.gotC, spτ.gotH, spτ.inbox,
      spτ.rows⟩
  · by_cases e' : keyOf v = k
    · rw [e']; simp only [update_self]; simp
    · simp only [update_of_ne e']; exact I.v3Keys l v e
  · have e' : ((τ.L.s.put κ l p1).proc κ l').keys k' = some t := e
    rw [put_proc] at e'
    split_ifs at e' with e''
    · obtain ⟨-, rfl⟩ := e''
      by_cases ek : k' = k
      · subst ek
        have : update (τ.L.s.proc κ l').keys k' (some (π.sum k' - ∑ i, (o i).2.1)) k' = some t := e'
        rw [update_self] at this
        exact ⟨key, e1, e2.trans (Option.some.inj this)⟩
      · exact V.keys l' k' t hl' ((update_of_ne ek _ _).symm.trans e')
    · exact V.keys l' k' t hl' e'

theorem keyStep (hG : G.Fit) (hs : SessionStep G) (hk : KeysStep G) (k : Fin G.K) (ops : Fin G.D → Op) :
    AskStep (.key k ops) := fun _ κ _ _ hl h hb =>
  ready_keys hs hk h hb fun _ r _ rk => both_act (both_key hG.1 (r.sync hG.1) (rk.sync κ) hl ops)
end Freshet.Dealing.LazyViews
