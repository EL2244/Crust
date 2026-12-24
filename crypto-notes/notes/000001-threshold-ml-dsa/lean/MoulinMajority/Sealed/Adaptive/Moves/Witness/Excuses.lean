import MoulinMajority.Sealed.Adaptive.Moves.Witness.Acting
/-! # Approvals and falls in the new committee excuse a message -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {T : Site} {K : MoulinMajority.Kem} {o : Tables G}

/-- From z to z' the machines of C among D fell, those of S outside C among D approved r, and nothing else happened. -/
def Excusing (S C : Finset (Party G)) (r : Request (types G Unit)) (D : Party G → Prop) (z z' : Board T K G) : Prop := ∃ l, z'.log.events = l ++ z.log.events ∧
  ∀ e, e ∈ l ↔ ∃ i, D i ∧ (i ∈ C ∧ e = .corrupt i ∨ i ∉ C ∧ i ∈ S ∧ e = .step i 1 (.inl (.sign r)) {} [])
theorem ran_excusing (S C : Finset (Party G)) (r) {n : ℕ} (e : Fin n → Party G) (inj : Injective e) (z : Board T K G) (up : ∀ j, ¬ z.log.Corrupt (e j)) (new : ∀ j c, ¬ z.log.Started (e j) 1 c) :
    Excusing S C r (∃ j, e j = ·) z (ran o (each n fun j => (if e j ∈ C then discard (fall T K (e j)) else
      if e j ∈ S then .ask (.step (e j) 1 (.inl (.sign r))) fun _ => .ret () else pure () : Net T K G Unit)) z).2 := by
  induction n generalizing z with
  | zero => exact ⟨[], rfl, by simp⟩
  | succ n ih =>
    have ne (j : Fin n) : e j.succ ≠ e 0 := fun u => Fin.succ_ne_zero j (inj u)
    have go (w : Board T K G) (l₀ : List _) (h : w.log.events = l₀ ++ z.log.events)
        (m : ∀ x, x ∈ l₀ ↔ e 0 ∈ C ∧ x = .corrupt (e 0) ∨ e 0 ∉ C ∧ e 0 ∈ S ∧ x = .step (e 0) 1 (.inl (.sign r)) {} []) {w'}
        (u : (∀ j : Fin n, ¬ w.log.Corrupt (e j.succ)) → (∀ (j : Fin n) c, ¬ w.log.Started (e j.succ) 1 c) → Excusing S C r (∃ j : Fin n, e j.succ = ·) w w') :
        Excusing S C r (∃ j, e j = ·) z w' := by
      have old {x} (v : x ∈ w.log.events) : x ∈ z.log.events ∨ x = .corrupt (e 0) ∨ x = .step (e 0) 1 (.inl (.sign r)) {} [] :=
        (List.mem_append.1 (h ▸ v)).symm.imp_right fun v => ((m x).1 v).imp (·.2) (·.2.2)
      obtain ⟨l, a, b⟩ := u (fun j v => by rcases old v with v | v | v; exacts [up _ v, ne j (by injection v), nomatch v])
        fun j c ⟨_, _, v⟩ => by rcases old v with v | v | v; exacts [new _ c ⟨_, _, v⟩, (nomatch v), ne j (by injection v)]
      refine ⟨l ++ l₀, by rw [a, h, List.append_assoc], fun x => ?_⟩
      rw [List.mem_append, b, m]
      simp only [Fin.exists_fin_succ]
      exact ⟨fun v => v.elim (fun ⟨i, p, q⟩ => ⟨i, .inr p, q⟩) fun q => ⟨_, .inl rfl, q⟩, fun ⟨i, p, q⟩ => p.elim (fun p => .inr (p ▸ q)) fun p => .inl ⟨i, p, q⟩⟩
    have rest := ih (fun j => e j.succ) fun _ _ u => Fin.succ_injective _ (inj u)
    rw [each_succ, ran_bind, ran_bind]
    split_ifs with c s
    · rw [show discard (fall T K (e 0)) = (fun _ => ()) <$> fall T K (e 0) from rfl, ran_map, ran_fall o (up 0)]
      exact go _ [.corrupt (e 0)] rfl (by simp [c]) (rest _)
    · rw [ran_ask, answer_step, if_pos ⟨up 0, fun _ => new 0⟩, step_sign]
      exact go _ [.step (e 0) 1 (.inl (.sign r)) {} []] rfl (by simp [c, s]) (rest _)
    · exact go z [] rfl (by simp [c, s]) (rest _)
theorem excuses_of (hG : Ready G) {key key' : KeyInfo} {z : Board T K G} (msg) (cap : Capped (asRead z).log) (st : Stored (asRead z).log key') (home : key'.committee = 1) (no : key'.keyNo = key.keyNo)
    (up : ∀ i, ¬ z.log.Corrupt i) (plain : ∀ t rid, Ran (asRead z).log t rid → (t = born G ∨ t = handed G key) ∧ ∀ j, (ages (asRead z).log j rid).Nodup) (new : ∀ i c, ¬ z.log.Started i 1 c)
    {S C : Finset (Party G)} (hS : S ⊆ G.members 1) (hC : C ⊆ S) (nS : #S = G.threshold 1) (nC : #C = G.f 1) : ∃ r z', ((), z') ∈ outcomes o (excusing T K S C r) z ∧ fallen z' = C ∧
      Budget (asRead z').log ∧ Capped (asRead z').log ∧ Excused (asRead z').log key msg := by
  let r : Request (types G Unit) := ⟨holding G Unit (formOf (gear K G)).level [key'] key', S, msg, .attempts []⟩
  obtain ⟨z', mem, l, a, b⟩ : ∃ z', ((), z') ∈ outcomes o (excusing T K S C r) z ∧ Excusing S C r (∃ j, id j = ·) z z' :=
    ⟨_, mem_of_ran o (ran_map ..), ran_excusing (o := o) S C r id injective_id z up new⟩
  refine ⟨r, z', mem, ?_⟩
  have bad (i) : z'.log.Corrupt i ↔ i ∈ C := by simp [Log.Corrupt, a, b, show .corrupt i ∉ z.log.events from up i]
  have fl : fallen z' = C := by ext i; rw [mem_fallen, bad]
  let rd : Event (onBytes T K G) → Event (layered (gear K G)) := fun | .step i r x y n => .step i r (x.map id fun _ => .copy 0 0) y n | .corrupt i => .corrupt i
  have ev : (asRead z').log.events = l.map rd ++ (asRead z).log.events := (congrArg (List.map _) a).trans (List.map_append ..)
  have idle {e} (m : e ∈ l.map rd) : (∃ i, e = .corrupt i) ∨ ∃ i, e = .step i 1 (.inl (.sign r)) {} [] := by
    obtain ⟨x, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨i, -, ⟨-, rfl⟩ | ⟨-, -, rfl⟩⟩ := (b x).1 m'
    exacts [.inl ⟨i, rfl⟩, .inr ⟨i, rfl⟩]
  have old {i run x y n} (m : .step i run x y n ∈ (asRead z').log.events) : .step i run x y n ∈ (asRead z).log.events ∨ x = .inl (.sign r) ∧ y = {} :=
    (List.mem_append.1 (ev ▸ m)).symm.imp_right fun m => by rcases idle m with ⟨_, v⟩ | ⟨_, v⟩ <;> cases v; exact ⟨rfl, rfl⟩
  have ran' {t rid} (v : Ran (asRead z').log t rid) : Ran (asRead z).log t rid := by
    obtain ⟨i, run, x, y, n, s, m, e⟩ := v
    exact (old m).elim (fun m => ⟨i, run, x, y, n, s, m, e⟩) fun v => by rw [v.2] at e; cases e
  have ran'' {t rid} (v : Ran (asRead z).log t rid) : Ran (asRead z').log t rid := let ⟨i, run, x, y, n, s, m, e⟩ := v; ⟨i, run, x, y, n, s, ev ▸ List.mem_append_right _ m, e⟩
  have ag (j rid) : ages (asRead z').log j rid = ages (asRead z).log j rid := by
    rw [ages, ev, List.filterMap_append, List.filterMap_eq_nil_iff.2 fun e m => by rcases idle m with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl]; rfl
  obtain ⟨g, mg⟩ := hG.2.1
  have out {j} (m : j ∈ C) : G.committee j = 1 := (mem_filter.1 (hS (hC m))).2
  refine ⟨fl, ⟨fun ρ => ?_, fun t rid v => ⟨g, ?_, fun u => ?_, ag g rid ▸ (plain t rid (ran' v)).2 g⟩⟩, ⟨?_, fun _ _ _ _ _ _ m => (old m).elim (cap.2.1 _ _ _ _ _ _) (nomatch ·.1), ?_⟩,
    key', S, [], ?_, no, home ▸ hS, home ▸ nS.ge, fun j m u => ⟨j, rfl, 1, {}, [], ?_⟩⟩
  · rw [read_fallen, fl]
    by_cases e : ρ = 1
    · exact e ▸ (card_le_card inter_subset_right).trans nC.le
    · exact (card_eq_zero.2 (eq_empty_of_forall_notMem fun j m => e ((mem_filter.1 (mem_inter.1 m).1).2.symm.trans (out (mem_inter.1 m).2)))).trans_le (Nat.zero_le _)
  · rcases (plain t rid (ran' v)).1 with rfl | rfl <;> exact mem_union_left _ mg
  · exact absurd ((mem_filter.1 mg).2.symm.trans (out ((bad g).1 (read_bad.1 u)))) (by decide)
  · simpa only [Caps, show ∀ t rid, Ran (asRead z').log t rid ↔ Ran (asRead z).log t rid from fun _ _ => ⟨ran', ran''⟩] using cap.1
  · intro l₁ i run x y n l₂ e w m
    rw [ev] at e
    rcases List.append_eq_append_iff.1 e with ⟨u, -, e⟩ | ⟨u, e₁, e₂⟩
    · exact cap.2.2 u i run x y n l₂ e w m
    · rcases u with _ | ⟨_, u⟩
      · exact cap.2.2 [] i run x y n l₂ e₂.symm w m
      · cases e₂
        rcases idle (e₁ ▸ List.mem_append_right _ (.head _)) with ⟨_, v⟩ | ⟨_, v⟩ <;> cases v
        cases m
  · obtain ⟨i, run, x, y, n, m, e⟩ := st
    exact ⟨i, run, x, y, n, ev ▸ List.mem_append_right _ m, e⟩
  · exact ev ▸ List.mem_append_left _ (List.mem_map.2 ⟨_, (b _).2 ⟨j, ⟨j, rfl⟩, .inr ⟨fun c => u (read_bad.2 ((bad j).2 c)), m, rfl⟩⟩, rfl⟩)
theorem newExcuses : NewExcuses := fun _ hG _ _ _ _ _ _ _ _ _ _ _ _ _ msg m _ hS _ hC nS nC =>
  excuses_of hG msg m.within.1.2.1 m.within.2.2.2.2.1 m.same.1 (congrArg Prod.fst m.same.2.1) (fun i u => by simpa using (m.fell i).1.1 u) m.plain.1 (fun i => m.plain.2 i 1) hS hC nS nC
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
