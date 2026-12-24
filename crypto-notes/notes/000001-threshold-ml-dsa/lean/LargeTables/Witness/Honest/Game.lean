import LargeTables.Witness.Honest.Steps

/-! # Honest runs at one point: loops over the holders, and a batch up to its collection -/
noncomputable section
namespace LargeTables.Witness.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting LargeTables.Run Frame
open MoulinTables (Shares)

section Loops
variable {I Q Q' β τ τ' : Type} {A : Q → Type} {A' : Q' → Type} {h : (z : Q) → τ → PMF (A z × τ)} {h' : (z : Q') → τ' → PMF (A' z × τ')}
theorem fold_keeps {f : I → Prog Q A β} (L : List I) : ∀ (y : I → β) u, ∀ r ∈ (lawWith h (L.foldlM (fun y j => update y j <$> f j) y) u).support,
    ∀ j ∉ L, r.1 j = y j := by
  induction L with
  | nil => intro y u r hr j _; rw [mem_lawWith_pure.1 hr]
  | cons i L ih =>
    intro y u r hr j hj
    rw [List.foldlM_cons] at hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨x', -, rfl⟩ := mem_lawWith_map.1 hx
    exact (ih _ _ r hr j fun e => hj (List.mem_cons_of_mem _ e)).trans (update_of_ne (fun e : j = i => hj (by simp [e])) ..)
variable [Fintype I] [Inhabited β]
/-- A path of one loop whose answers are good is a path of another loop that follows it step by step. -/
theorem every_sim {f : I → Prog Q A β} {f' : I → Prog Q' A' β} {good : β → Prop} {Rel : Finset I → τ → τ' → Prop}
    (step : ∀ D j u u', j ∉ D → Rel D u u' → ∀ r ∈ (lawWith h (f j) u).support, good r.1 →
      ∃ r' ∈ (lawWith h' (f' j) u').support, r'.1 = r.1 ∧ Rel (insert j D) r.2 r'.2) {u u'} (h₀ : Rel ∅ u u') :
    ∀ r ∈ (lawWith h (every f) u).support, (∀ j, good (r.1 j)) → ∃ r' ∈ (lawWith h' (every f') u').support, r'.1 = r.1 ∧ Rel univ r.2 r'.2 := by
  have key (L : List I) (nd : L.Nodup) : ∀ (D : Finset I) (y : I → β) u u', (∀ j ∈ L, j ∉ D) → Rel D u u' →
      ∀ r ∈ (lawWith h (L.foldlM (fun y j => update y j <$> f j) y) u).support, (∀ j, good (r.1 j)) →
      ∃ r' ∈ (lawWith h' (L.foldlM (fun y j => update y j <$> f' j) y) u').support, r'.1 = r.1 ∧ Rel (D ∪ L.toFinset) r.2 r'.2 := by
    induction L with
    | nil => intro D y u u' _ R r hr _; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨_, mem_lawWith_pure.2 rfl, rfl, by simpa using R⟩
    | cons i L ih =>
      intro D y u u' a R r hr g
      rw [List.foldlM_cons] at hr ⊢
      obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨x', hx', rfl⟩ := mem_lawWith_map.1 hx
      have ni := (List.nodup_cons.1 nd).1
      obtain ⟨z, hz, e, R'⟩ := step D i u u' (a i List.mem_cons_self) R x' hx' (by have := g i; rw [fold_keeps L _ _ r hr i ni] at this; simpa using this)
      obtain ⟨r', hr', e', R''⟩ := ih (List.nodup_cons.1 nd).2 (insert i D) _ _ z.2 (fun j hj => by
        simp only [mem_insert, not_or]; exact ⟨fun c => ni (c ▸ hj), a j (List.mem_cons_of_mem _ hj)⟩) R' r hr g
      refine ⟨r', mem_lawWith_seq.2 ⟨_, mem_lawWith_map.2 ⟨z, hz, rfl⟩, by rw [e]; exact hr'⟩, e', ?_⟩
      rwa [List.toFinset_cons, union_insert, ← insert_union]
  intro r hr g
  obtain ⟨r', a, b, c⟩ := key _ (nodup_toList univ) ∅ default u u' (by simp) h₀ r hr g
  exact ⟨r', a, b, by simpa using c⟩
/-- A loop in which each step can give a fixed answer. -/
theorem every_some {f : I → Prog Q A β} {b : I → β} {Inv : Finset I → τ → Prop}
    (step : ∀ D j u, j ∉ D → Inv D u → ∃ r ∈ (lawWith h (f j) u).support, r.1 = b j ∧ Inv (insert j D) r.2) {u} (h₀ : Inv ∅ u) :
    ∃ r ∈ (lawWith h (every f) u).support, r.1 = b ∧ Inv univ r.2 := by
  let h₁ : (z : Q) → Unit → PMF (A z × Unit) := fun z _ => (h z u).map fun r => (r.1, ())
  have one (L : List I) : ∀ y : I → β, (fun j => if j ∈ L then b j else y j, ()) ∈
      (lawWith h₁ (L.foldlM (fun y j => update y j <$> (pure (b j) : Prog Q A β)) y) ()).support := by
    induction L with
    | nil => intro y; exact mem_lawWith_pure.2 (by simp)
    | cons i L ih =>
      intro y
      rw [List.foldlM_cons]
      refine mem_lawWith_seq.2 ⟨_, mem_lawWith_map.2 ⟨_, mem_lawWith_pure.2 rfl, rfl⟩, ?_⟩
      convert ih (update y i (b i)) using 2
      funext j
      by_cases e : j = i
      · subst e; simp
      · simp [e]
  obtain ⟨r, hr, e, i⟩ := every_sim (h := h₁) (h' := h) (f := fun j => (pure (b j) : Prog Q A β)) (f' := f) (good := fun _ => True) (Rel := fun D _ u => Inv D u)
    (fun D j _ u hj i r hr _ => by obtain rfl := mem_lawWith_pure.1 hr; exact step D j u hj i) (u := ()) h₀ _ (one _ default) fun _ => trivial
  exact ⟨r, hr, e.trans (by simp), i⟩
end Loops

variable {p : Profile} {F : Frame p} {Q Z β τ : Type} {A : Q → Type} {B : Z → Type} {H : Bytes → Out} {g : (z : Wire.Table F.rings) → z.Val}
  {k : (z : F.Table) → z.Val} {C' : Finset p.Party} {N : ℕ} {E : Ports F Q A Z β B} {h : (z : Q) → τ → PMF (A z × τ)} {dealer : Bool} {key : KeyOnly.Key}
  {ν : Shares → PMF Pair}
theorem plain_port {α : Type} (x : Prog Q A α) : plainOn H g k (port x : F.Code Q A α) = x := by
  rw [plainOn, port, via_via]
  simp only [via_call]
  induction x with
  | ret => rfl
  | draw _ _ ih => exact congrArg _ (funext ih)
  | ask z f ih => exact congrArg _ (funext ih)
theorem plain_look (z : F.Table) : plainOn H g k (look z : F.Code Q A z.Val) = pure (k z) := via_call ..
theorem plain_bind {α γ : Type} (x : F.Code Q A α) (f : α → F.Code Q A γ) : plainOn H g k (x >>= f) = plainOn H g k x >>= fun a => plainOn H g k (f a) := via_bind ..
theorem plain_map {α γ : Type} (x : F.Code Q A α) (f : α → γ) : plainOn H g k (f <$> x) = f <$> plainOn H g k x := via_map ..
theorem plain_pure {α : Type} (a : α) : plainOn H g k (pure a : F.Code Q A α) = pure a := rfl
/-- A move, on the code of the game. -/
theorem mem_turned {x : F.Turn Z} {s : F.Home} {u : τ} {r} : r ∈ (lawWith (stepOn H g k C' N E h dealer key ν) (turned β B x) (s, u)).support ↔
    ((r.1, r.2.1), r.2.2) ∈ (lawWith h (plainOn H g k (turn ∅ C' N E (if dealer then some key else none) key.1.2 (fun _ => masks) (fourthList · key.1.2) ν x s)) u).support := by
  rw [turned, lawWith_call]
  exact (PMF.mem_support_map_iff _ _ _).trans ⟨fun ⟨_, hz, e⟩ => e ▸ hz, fun h => ⟨_, h, rfl⟩⟩
/-- Calls of the engine leave the memory of the holders. -/
theorem engine_lifts {α : Type} (m : Prog Z B α) (s : F.Home) : ∀ u, ∀ r ∈ (lawWith h (m.via E.pass) u).support,
    (r.1, s, r.2) ∈ (lawWith (stepOn H g k C' N E h dealer key ν) (m.via fun z => turned β B (.engine z)) (s, u)).support := by
  induction m with
  | ret a => intro u r hr; obtain rfl := mem_lawWith_pure.1 hr; exact mem_lawWith_pure.2 rfl
  | draw q f ih =>
    intro u r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih b u r hr⟩
  | ask z f ih =>
    intro u r hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 (show r ∈ (lawWith h (E.pass z >>= fun a => (f a).via E.pass) u).support from hr)
    refine mem_lawWith_seq.2 ⟨(x.1, s, x.2), mem_turned.2 ?_, ih x.1 x.2 r hr⟩
    simp only [turn, plain_map, plain_port]
    exact mem_lawWith_map.2 ⟨x, hx, rfl⟩
theorem zero_masks : (0 : F.setting.Priv) ∈ (masks (F := F)).support := by
  rw [masks, PMF.monad_map_eq_map, PMF.mem_support_map_iff]
  exact ⟨0, PMF.mem_support_uniformOfFintype _, by ext <;> simp⟩
/-- The memory after all have started on the order o as run n. -/
def started (s : F.Home) (o : F.Order) (n : ℕ) (next : p.Party → F.Stage) : F.Home :=
  { s with stage := next, salts := fun _ => n, runs := fun j => update (s.runs j) n (some o) }
/-- **A batch on the ports is a batch in the game,** up to the collection. -/
theorem batch_lifts {K : Clerk F Z β B} {o : F.Order} {n : ℕ} {s : F.Home} {next : p.Party → F.Stage} (hs : ∀ j, s.salts j = n)
    (hn : ∀ j, (s.stage j).next o = some (next j)) (hd : dealer → o ≠ .first) {u} {r} (hr : r ∈ (lawWith h (plain E K o (n + 1)) u).support)
    (good : ∀ j, (r.1.1 j).isSome ∧ (r.1.2.1 j).isSome) {z}
    (hz : z ∈ (lawWith (stepOn H g k C' N E h dealer key ν) (every fun j => turned β B (.collect j (n + 1))) (started s o (n + 1) next, r.2)).support) :
    ((r.1.2.2, z.1), z.2) ∈ (lawWith (stepOn H g k C' N E h dealer key ν) (batchOn K o (n + 1)) (s, u)).support := by
  obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨c, hc, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  obtain ⟨a', ha', ea, ra⟩ := every_sim (h' := stepOn H g k C' N E h dealer key ν) (f' := fun j => turned β B (.draw j)) (good := fun x => x.isSome)
    (Rel := fun D u (u' : F.Home × τ) => u' = ({ s with salts := fun j => if j ∈ D then n + 1 else n }, u)) (fun D j u u' hj e r hr gd => by
      subst e
      refine ⟨(r.1, _, r.2), mem_turned.2 ?_, rfl, rfl⟩
      simp only [turn, plain_map, plain_port]
      refine mem_lawWith_map.2 ⟨r, hr, ?_⟩
      simp only [gd, if_true, if_neg hj, Prod.mk.injEq, true_and, and_true]
      congr 1; funext l; by_cases e : l = j <;> simp [e, update_apply])
    (u' := (s, u)) (by simp only [notMem_empty, if_false]; rw [← funext hs]) a ha fun j => (good j).1
  obtain ⟨b', hb', eb, rb⟩ := every_sim (h' := stepOn H g k C' N E h dealer key ν)
    (f' := fun j => turned β B (.start j (o, fun l => (a.1 l).getD (Classical.arbitrary _)))) (good := fun x => x.isSome)
    (Rel := fun D u (u' : F.Home × τ) => u' = ({ s with
      salts := fun _ => n + 1, stage := fun j => if j ∈ D then next j else s.stage j
      runs := fun j => if j ∈ D then update (s.runs j) (n + 1) (some o) else s.runs j }, u)) (fun D j u u' hj e r hr gd => by
      subst e
      refine ⟨(r.1, _, r.2), mem_turned.2 ?_, rfl, rfl⟩
      have no : ¬ ((if dealer then some key else none).isSome ∧ o = .first) := fun c => by cases dealer; exacts [by simp at c, hd rfl c.2]
      simp only [turn, if_neg hj, hn j, if_neg no]
      have fin {γ : Type} (G : Option (F.Dg × β) → F.Code Q A γ) (t : γ) (e : G r.1 = pure t) : (t, r.2) ∈ (lawWith h (plainOn H g k
          (port (E.start j (o, fun l => (a.1 l).getD (Classical.arbitrary _)) 0) >>= G)) u).support := by
        rw [plain_bind, plain_port]
        exact mem_lawWith_seq.2 ⟨r, hr, by rw [e]; exact mem_lawWith_pure.2 rfl⟩
      split_ifs with c
      on_goal 1 => rw [plain_bind]; refine mem_lawWith_seq.2 ⟨(0, u), mem_lawWith_sample.2 ⟨zero_masks, rfl⟩, ?_⟩
      all_goals
        refine fin _ _ (congrArg pure ?_)
        simp only [gd, if_true, Home.at, Setting.put, if_neg hj, Prod.mk.injEq, true_and, and_true]
        congr 1 <;> funext l <;> by_cases e : l = j <;> simp [e, update_apply])
    (u' := a'.2) (by rw [ra]; simp) b hb fun j => (good j).2
  refine mem_lawWith_seq.2 ⟨a', ha', mem_lawWith_seq.2 ⟨b', ea ▸ hb', mem_lawWith_seq.2 ⟨(c.1, started s o (n + 1) next, c.2), ?_, mem_lawWith_seq.2 ⟨z, hz, mem_lawWith_pure.2 rfl⟩⟩⟩⟩
  rw [rb, eb]
  simp only [mem_univ, if_true]
  exact engine_lifts _ (started s o (n + 1) next) _ c hc

end LargeTables.Witness.Honest
