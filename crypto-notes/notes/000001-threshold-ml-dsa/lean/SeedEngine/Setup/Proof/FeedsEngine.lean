import SeedEngine.Keyed.Proof.KeepsStep
/-! Only a party that has drawn a salt reads streams in the engine. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Feed
open Common Function Classical SeedEngine.Setting
open SeedEngine.Keyed.Proof
variable {E : SeedEngine.Setting} [E.Chosen] {X : E.Profile} {D : E.H → Prop}

/-- Each salt, run and join belongs to a party in `D`. -/
structure Adm (D : E.H → Prop) (s : E.Real) : Prop where
  salt : ∀ i, (s.salt i).isSome → D i
  runs : ∀ i n L, Going (s.runs i n) L → D i
  joined : ∀ i n y, s.joined i n = some y → D i

theorem Adm.mono {D' : E.H → Prop} {s : E.Real} (h : Adm D s) (i : ∀ j, D j → D' j) : Adm D' s :=
  ⟨fun j e => i j (h.salt j e), fun j n L e => i j (h.runs j n L e), fun j n y e => i j (h.joined j n y e)⟩
theorem adm_first (t : E.Table) : Adm D (.first t) :=
  ⟨fun _ e => by simp [Real.first] at e, fun _ _ _ e => by rcases e with e | e <;> simp [Real.first] at e,
    fun _ _ _ e => by simp [Real.first] at e⟩

/-- A new salt comes from a draw. -/
def Salts (c : E.Call) (s : E.Real) {β : Type} (r : β × E.Real) : Prop := ∀ i, (r.2.salt i).isSome → (s.salt i).isSome ∨ c = .draw i

theorem salts_engine (c : E.Call) (s : E.Real) : Common.Leaves (Salts c s) (engine X c s) := by
  have cut (i j : E.H) (h : (update s.salt i none j).isSome) : (s.salt j).isSome := by
    by_cases e : j = i
    · subst e; simp at h
    · rwa [update_of_ne e] at h
  have put (i j : E.H) (a) (h : (update s.salt i a j).isSome) : (s.salt j).isSome ∨ Call.draw i = .draw j := by
    by_cases e : j = i
    · exact .inr (e ▸ rfl)
    · exact .inl (by rwa [update_of_ne e] at h)
  cases c <;> simp only [engine]
  all_goals repeat' first
    | exact Ends.pure fun _ => .inl
    | exact Ends.map _ fun _ _ => .inl
    | exact Ends.map _ fun _ _ => put _ _ _
    | exact Ends.pure fun _ h => .inl (cut _ _ h)
    | refine Ends.seq _ fun _ => ?_
    | split

theorem salts_asks (c : E.Call) (s : E.Real) : Common.Leaves (Salts c s) (asks X c s) := by
  have onto (t : E.Table) : Common.Leaves (Salts c s) (hashOnly (engine X c (s.on t))) := Ends.via (salts_engine c (s.on t)) _
  have here : Common.Leaves (Salts c s) (hashOnly (engine X c s)) := Ends.via (salts_engine c s) _
  cases c <;> simp only [asks]
  case start =>
    refine Ends.bind here fun o ho => ?_
    split
    · exact Ends.seq _ fun _ => Ends.pure ho
    · exact Ends.pure ho
  all_goals repeat' first
    | exact here
    | exact Ends.pure fun _ => .inl
    | exact Ends.seq _ onto
    | refine Ends.seq _ fun _ => ?_
    | split

theorem adm_asks {s : E.Real} (hs : Adm D s) (c : E.Call) (hc : ∀ i, c = .draw i → D i) : Common.Leaves (fun r => Adm D r.2) (asks X c s) :=
  Ends.mono (Ends.and (stepped_asks c s) (salts_asks c s)) fun _ ⟨⟨_, h⟩, k⟩ =>
    ⟨fun i e => (k i e).elim (hs.salt i) (hc i),
      fun i n L e => (h.runs i n L e).elim (fun ⟨L₀, a, _⟩ => hs.runs i n L₀ a) fun ⟨_, _, _, _, a, _⟩ => hs.salt i a,
      fun i n y e => (h.joined i n y e).elim (hs.joined i n y) fun ⟨L, a, _⟩ => hs.runs i n L a⟩

theorem adm_reads {s : E.Real} (hs : Adm D s) (c : E.Call) :
    (asks X c s).Calls (Sum.elim (fun _ => false) fun y => ¬ (D y.1 ∧ Has y.1 y.2.2.key)) 0 :=
  asks_reads (fun _ => rfl) fun i P p h => reading_zero fun u hu _ => by
    have : D i := by
      cases h with
      | start _ _ k => exact hs.salt _ k
      | join k => exact hs.runs _ _ _ (.inl k)
      | reply _ k _ => exact hs.runs _ _ _ (.inr k)
      | verdict k => exact hs.runs _ _ _ (.inr k)
      | peek k => exact hs.joined _ _ _ k
    simp [this, hu]

end SeedEngine.Setup.Proof.Feed
