import KeyMoves.Proof.ProgressRepairRound
import KeyMoves.Proof.ProgressActed

/-! # Three rounds of requests give all good places their rows -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t : Pos T → Val T} {s : State T} {base : List (State T)}
  {q n : ℕ} {K : Com T} {G : Finset ℕ} {sh : Sheet T} {r : Run T} {low : T.A → Cell T} {M : T.A → T.A → Cell T} {X : Type}

/-- A place keeps its claims until it erases. -/
theorem Did.spares_claims {x p s'} (d : Did D C k s x s') (a : x.stops ≠ some p) : (s.place p).claims ⊆ (s'.place p).claims := by
  refine Or.elim (a := (s'.place p).claims = (s.place p).claims) ?_ (fun h => h ▸ List.Subset.refl _) id
  cases d <;> first | exact .inl rfl | exact .inl (put_keep (·.claims) rfl) | exact put_or (·.claims) fun e => (a (e ▸ rfl)).elim | skip
  exact put_or (·.claims) fun e => by subst e; simp
/-- One round, and the acts of the adversary after it. -/
theorem round_stores (hD : D.Ok e₁ e₂ e₃) (z : TrueSheet D base K sh q n r low M) (h : Along D C t base k s) (m : Attends D K G sh.key s)
    {B : Environment T X} {b} (e : Leads (On t) (do B.serve (keyed (calm D C K G)) (← requests D K G sh s, k)) b) :
    Along D C t base b.2.2 b.2.1 ∧ Attends D K G sh.key b.2.1 ∧ (∀ j ∈ G, Stores s K (D.H (.sheet sh)) j → Stores b.2.1 K (D.H (.sheet sh)) j) ∧
      (∀ u ∈ G, claimed D K sh s u ⊆ claimed D K sh b.2.1 u) ∧ ∀ H ⊆ G, K.f + 1 ≤ #H → (∀ j ∈ H, Stores s K (D.H (.sheet sh)) j) → ∀ u ∈ G, u ∉ H →
        H ⊆ claimed D K sh b.2.1 u ∧ (K.f + 1 ≤ #(claimed D K sh s u) → u ∈ sh.set ∨ H ⊆ sh.set → Stores b.2.1 K (D.H (.sheet sh)) u) := by
  obtain ⟨s₁, e₁, e⟩ := (leads_bind ..).1 e
  obtain ⟨⟨tr, sf, h₁⟩, a₁, c₁, stores⟩ := requests_store hD z h m e₁
  obtain ⟨⟨tr', sf', h₂⟩, a₂⟩ := calm_serve hD.names h₁ e
  have c₂ := (calm_keeps (P := fun s => ∀ j ∈ G, (s₁.place (K.owner j)).claims ⊆ (s.place (K.owner j)).claims)
    (fun _ _ _ _ _ _ d a b j hj => List.Subset.trans (b j hj) (d.spares_claims (a j hj).1)) h₁ (fun _ _ => List.Subset.refl _) e).2
  have a (j) (hj : j ∈ G) := (a₁ _).trans (a₂ j hj)
  refine ⟨⟨tr', sf.trans sf', h₂⟩, m.kept a, fun j hj c => c.kept (a j hj), fun u hu j hj => mem_filter.2 ((mem_filter.1 hj).imp_right fun c => c₂ u hu (c₁ _ c)),
    fun H sub size held u hu out => ?_⟩
  have other {j} (hj : j ∈ H) : j ∈ G.erase u := mem_erase.2 ⟨fun e => out (e ▸ hj), sub hj⟩
  obtain ⟨Q, sub', size'⟩ := exists_subset_card_eq size
  exact ⟨fun j hj => mem_filter.2 ((mem_filter.1 ((stores u hu).1 j (other hj) (held j hj))).imp_right (c₂ u hu ·)), fun many set =>
    ((stores u hu).2 many Q (fun j hj => other (sub' hj)) size' (set.imp_right sub'.trans) fun j hj => held j (sub' hj)).kept (a₂ u hu)⟩
/-- Three rounds on one table. -/
theorem rounds_store (hD : D.Ok e₁ e₂ e₃) {st tr x z} {B : X → Environment T X} (h : TraceOn D C k t (st :: tr)) (runs : RunsTrue D (st :: tr))
    (serve : Serving st K G sh.key) (held : K.f + 1 ≤ #(G.filter (Stores st K (D.H (.sheet sh))))) (e : Leads (On t) ((List.replicate 3 ()).foldlM
      (fun z _ => do (B z.1).serve (keyed (calm D C K G)) (← requests D K G sh z.2.1, z.2.2)) (x, st, k)) z) :
    (∀ j ∈ G, Stores z.2.1 K (D.H (.sheet sh)) j) ∧ Serving z.2.1 K G sh.key := by
  have hH := hD.names
  obtain ⟨some, seated, many, gen⟩ := serve
  have h' := h.trace
  have m : Attends D K G sh.key st := fun j hj =>
    let ⟨x, a, b⟩ := gen j hj; ⟨x, ⟨⟨(h'.seat_ok (.head _) (seated j hj).1).1, (seated j hj).2, (seated j hj).1⟩, a⟩, b⟩
  obtain ⟨j, hj⟩ := card_pos.1 (Nat.zero_lt_of_lt held)
  obtain ⟨hj, stores⟩ := mem_filter.1 hj
  obtain ⟨y, row⟩ := Option.isSome_iff_exists.1 stores
  obtain ⟨v, w, rfl⟩ := h'.sheet_row hH (.head _) row
  obtain ⟨q, n, r, low, M, z'⟩ := h'.true_sheet hH runs (.head _) (mem_of_lookup row) (seated j hj).1
  have ok := (h'.seat_ok (.head _) (seated j hj).1).2.2.2.1
  have f := h'.fine z'.was
  have ten := z'.step
  obtain ⟨-, -, -, th⟩ := f.rows_task (by omega) z'.rows
  have sub := (f.sets_all (by omega) z'.rows).2
  rw [z'.set] at th sub
  have both : K.f + 1 ≤ #(G ∩ sh.set) := by
    have := card_union_add_card_inter G sh.set
    have := card_le_card (union_subset (fun j hj => Com.mem_all_of_line (h'.seat_ok (.head _) (seated j hj).1).2.1) sub)
    have := ok.threshold_eq.1; have := ok.2.2.1; have := K.card_all; omega
  simp only [List.replicate, List.foldlM_cons, List.foldlM_nil, bind_pure] at e
  obtain ⟨b₁, e₁, e⟩ := (leads_bind ..).1 e
  obtain ⟨b₂, e₂, e₃⟩ := (leads_bind ..).1 e
  obtain ⟨h₁, m₁, k₁, -, one⟩ := round_stores hD z' ⟨tr, List.suffix_rfl, h⟩ m e₁
  obtain ⟨h₂, m₂, k₂, c₂, two⟩ := round_stores hD z' h₁ m₁ e₂
  obtain ⟨-, m₃, k₃, -, three⟩ := round_stores hD z' h₂ m₂ e₃
  have first {u} (hu : u ∈ G.filter (Stores st K (D.H (.sheet sh)))) := k₁ u (mem_filter.1 hu).1 (mem_filter.1 hu).2
  have wants {u} (hu : u ∈ G) (out : u ∉ G.filter (Stores st K (D.H (.sheet sh)))) : K.f + 1 ≤ #(claimed D K sh b₁.2.1 u) :=
    held.trans (card_le_card (one _ (filter_subset _ _) held (fun _ hi => (mem_filter.1 hi).2) u hu out).1)
  have second (u) (hu : u ∈ G ∩ sh.set) : Stores b₂.2.1 K (D.H (.sheet sh)) u := by
    obtain ⟨hu, set⟩ := mem_inter.1 hu
    by_cases own : u ∈ G.filter (Stores st K (D.H (.sheet sh)))
    exacts [k₂ u hu (first own), (two _ (filter_subset _ _) held (fun _ => first) u hu own).2 (wants hu own) (.inl set)]
  refine ⟨fun u hu => ?_, some, fun j hj => let ⟨_, a, _⟩ := m₃ j hj; ⟨a.seat, a.gone⟩, many, fun j hj => let ⟨x, a, b⟩ := m₃ j hj; ⟨x, a.gen, b⟩⟩
  by_cases own : u ∈ G.filter (Stores st K (D.H (.sheet sh)))
  · exact k₃ u hu (k₂ u hu (first own))
  by_cases set : u ∈ G ∩ sh.set
  · exact k₃ u hu (second u set)
  exact (three _ inter_subset_left both second u hu set).2 ((wants hu own).trans (card_le_card (c₂ u hu))) (.inr inter_subset_right)

theorem chance_map {α : Type} (c : Tab T α) (W : α → Prop) : chance (onTable c) W = chance (onTable (W <$> c)) id := by
  rw [onTable, onTable, chance_eq_mean, chance_eq_mean, mean_lazy_map]; rfl
theorem repairsEnd : RepairsEnd := fun T D C e₁ e₂ e₃ q q' X A pick B hD hC hA hB => by
  have := then_le (q' := 3 * q') hD hC hA (c := fun x z => ((), ·) <$> (List.replicate 3 ()).foldlM (fun z _ => do
      (B z.1).serve (keyed (calm D C (pick x).1 (pick x).2.1)) (← requests D (pick x).1 (pick x).2.1 (pick x).2.2 z.2.1, z.2.2)) z)
    (P := fun x st => Serving st (pick x).1 (pick x).2.1 (pick x).2.2.key ∧
      (pick x).1.f + 1 ≤ #((pick x).2.1.filter (Stores st (pick x).1 (D.H (.sheet (pick x).2.2)))))
    (E := fun x _ s => (∀ j ∈ (pick x).2.1, Stores s.1 (pick x).1 (D.H (.sheet (pick x).2.2)) j) ∧ Serving s.1 (pick x).1 (pick x).2.1 (pick x).2.2.key ∧
      TrueState D C s.2 [s.1]) fun x => (Acted.rounds hB (.requests _) 3).shows fun t z _ z' _ ⟨_, ⟨tr, h, runs⟩, serve, held⟩ e _ true_ => by
    obtain ⟨_, e, f⟩ := (leads_map ..).1 e
    cases f
    exact let ⟨a, b⟩ := rounds_store hD h runs serve held e; ⟨a, b, true_⟩
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by push_cast; ring)))
  refine (chance_map _ _).trans (congrArg (chance · id) (congrArg onTable ?_))
  simp only [thenRounds, map_bind, map_pure, List.replicate, List.foldlM_cons, List.foldlM_nil, bind_assoc, pure_bind, and_assoc]

end KeyMoves
