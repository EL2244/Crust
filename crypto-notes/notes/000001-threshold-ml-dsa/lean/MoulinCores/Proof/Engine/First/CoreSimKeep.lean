import MoulinCores.Proof.Engine.First.Core
import MoulinCores.Proof.Engine.Basic
import MoulinCores.Proof.Engine.Runs.ToRuns

/-! # The moves of batches keep the stored tag keys -/
noncomputable section
namespace MoulinCores.Run.CoreSide
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Over Common.Prog
section Leaves
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {x : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P x) (h' : ∀ a, P a → Leaves P' (f a)) :
    Leaves P' (x >>= f) := by
  induction x with
  | ret a => exact h' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun b => ih b (h b)
theorem leaves_map {P : β → Prop} {x : Prog Q R α} {f : α → β} (h : Leaves (fun a => P (f a)) x) : Leaves P (f <$> x) := by
  rw [map_eq_pure_bind]; exact leaves_bind h fun _ e => e
theorem leaves_all {P : α → Prop} (x : Prog Q R α) (h : ∀ a, P a) : Leaves P x := by
  induction x with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask z k ih => exact ih
theorem leaves_via {P : α → Prop} {x : Prog Q R α} (h : Leaves P x) (k : (z : Q) → Prog Q' R' (R z)) : Leaves P (x.via k) := by
  induction x with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b)
  | ask z f ih => exact leaves_bind (leaves_all (P := fun _ => True) (k z) fun _ => trivial) fun b _ => ih b (h b)
/-- A fact on the support of the left side joins a coupling. -/
theorem coupled_with {Rel : α → β → Prop} {P : α → Prop} {μ : PMF α} {μ' : PMF β} (c : Coupled Rel 1 0 μ μ') (h : ∀ a ∈ μ.support, P a) :
    Coupled (fun a b => Rel a b ∧ P a) 1 0 μ μ' := fun F F' h1 hF => by
  refine le_trans (mean_mono _ fun a ha => ?_) (c (fun a => if P a then F a else 0) F' (fun a => ?_) fun a b r => ?_)
  · rw [if_pos (h a ha)]
  · split_ifs; exacts [h1 a, zero_le_one]
  · split_ifs with z; exacts [hF a b ⟨r, z⟩, zero_le]
end Leaves
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {key : Key} {α : Type}

/-- The tag keys stay. -/
def Step (f f' : (F.setting C C').Func) : Prop := f'.store .low = f.store .low ∧ f'.store .high = f.store .high
theorem Step.refl (f : (F.setting C C').Func) : Step f f := ⟨rfl, rfl⟩
theorem Step.trans {f f' f'' : (F.setting C C').Func} (a : Step f f') (b : Step f' f'') : Step f f'' := ⟨b.1.trans a.1, b.2.trans a.2⟩
theorem Step.same {f f' : (F.setting C C').Func} (a : f'.store = f.store) : Step f f' := ⟨by rw [a], by rw [a]⟩
/-- The calls that store a tag key. -/
def Storing : (F.setting C C').Both → Bool | .inl (.store .low ..) | .inl (.store .high ..) => true | _ => false
theorem step_user (c : (F.setting C C').User) (hc : Storing (.inl c) = false) (f) : Leaves (fun r => Step f r.2) (user X.profile c f) := by
  cases c with
  | store k l v y =>
    have u (k' : Sort') (h : k' ≠ k) : (f.store.put k l v y) k' = f.store k' := by
      unfold Store.put; split_ifs
      exacts [update_of_ne h .., rfl]
    exact ⟨u _ (by rintro rfl; cases hc), u _ (by rintro rfl; cases hc)⟩
  | draw i =>
    simp only [user]; split_ifs
    · exact leaves_map (leaves_all _ fun a => ⟨rfl, rfl⟩)
    · exact .refl f
  | start i x w =>
    simp only [user]; split
    · exact .refl f
    · split_ifs
      · refine leaves_bind (leaves_all (P := fun _ => True) _ fun _ => trivial) fun rid _ => ?_
        show Step f _
        split_ifs <;> exact .same rfl
      · exact .refl f
  | give => exact .same rfl
  | result => exact .refl f
  | peek => exact .refl f
theorem step_adversary (z : (F.setting C C').Adv) (f) :
    Leaves (fun r => r.2.store = f.store) (adversary X.matching z f) := by
  cases z with
  | hash z => exact leaves_map (leaves_all _ fun _ => rfl)
  | enter i n e o =>
    simp only [adversary]
    repeat' split
    all_goals first | exact rfl | exact leaves_map (leaves_all _ fun _ => rfl)
  | _ =>
    simp only [adversary]
    show _ = _
    repeat' split
    all_goals exact rfl
theorem step_adv (z : (F.setting C C').Adv) (f) : Leaves (fun r => Step f r.2) (adv X z f) := by
  have plain : Leaves (fun r => Step f r.2) (adversary X.matching z f) := by
    rw [← bind_pure (adversary X.matching z f)]
    exact leaves_bind (step_adversary z f) fun _ h => Step.same h
  cases z with
  | «show» rid places => exact leaves_map (leaves_all _ fun _ => .refl f)
  | judge i n o =>
    refine leaves_map ?_
    rw [← bind_pure (adversary X.matching _ _)]
    refine leaves_bind (step_adversary _ _) fun _ h => Step.same (h.trans ?_)
    unfold fitted; split <;> rfl
  | _ => exact plain
theorem step_serve (c : F.Code (F.setting C C').Both (Both.Ans _) α) (hc : c.Calls (Swap.inCode Storing) 0) (f) :
    Leaves (fun r => Step f r.2) (serveRuns X c f) := by
  induction c generalizing f with
  | ret a => exact .refl f
  | draw l k ih => exact fun b => ih b (hc b) f
  | ask z k ih =>
    have z₀ : Swap.inCode (F := F) Storing z = false := by simpa using hc.1
    have next (b) : (k b).Calls (Swap.inCode Storing) 0 := by simpa using hc.2 b
    have go {y : O F C C' (_ × (F.setting C C').Func)} (h : Leaves (fun r => Step f r.2) y) :
        Leaves (fun r => Step f r.2) (y >>= fun r => serveRuns X (k r.1) r.2) := leaves_bind h fun r a => by
      rw [← bind_pure (serveRuns X _ _)]
      exact leaves_bind (ih r.1 (next _) r.2) fun _ b => a.trans b
    rcases z with ((u | z) | z) | z
    · exact go (leaves_via (step_user u z₀ f) _)
    · exact go (leaves_via (step_adv z f) _)
    · exact go (leaves_map (leaves_all _ fun _ => .refl f))
    · exact go (leaves_map (leaves_all _ fun _ => .refl f))
theorem step_left (x) (s : F.Home C C') (f) : Leaves (fun r => Step f r.2.2) (left N X key x (s, f)) := by
  have := Swap.calls_hosting (ν := Draws.law p) (o := Storing) (c := fun _ => false) N (F.runPorts C C') (fun _ _ _ => Calls.call_zero rfl _)
    (fun _ _ => Calls.call_zero rfl _) (fun _ => Calls.call_zero rfl _) (fun _ _ _ => Calls.call_zero rfl _) (fun z => by
      cases z <;> first | exact Calls.call_zero rfl _ | exact Calls.bind_le (a := 0) (b := 0) (Calls.call_zero rfl _) (fun _ => Calls.call_zero rfl _) le_rfl)
    key (.inr x) s
  exact leaves_map (step_serve _ this f)
theorem step_redraw {f : (F.setting C C').Func} {μ : PMF (F.setting C C').Func} (h : μ = pure f ∨ ∃ rid, μ = redraw f rid) {β} {k : _ → O F C C' β}
    {P : β → Prop} (hk : ∀ t, Leaves P (k { f with hid := t })) : ∀ T, ∀ r ∈ (law (sample μ >>= k) T).support, P r.1 := fun T r hr => by
  rw [law_sample_bind] at hr
  obtain ⟨g, hg, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨t, rfl⟩ : ∃ t, g = { f with hid := t } := by
    rcases h with rfl | ⟨rid, rfl⟩
    · exact ⟨f.hid, (PMF.mem_support_pure_iff _ _).1 hg⟩
    · obtain ⟨a, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hg; exact ⟨_, e.symm⟩
  exact lawWith_leaves (hk t) T r hr
/-- **Each move with late draws keeps the tag keys.** -/
theorem step_late (x) (s : F.Home C C') (f T) : ∀ r ∈ (law (lateLeft N X key x (s, f)) T).support, Step f r.1.2.2 := by
  have plain := lawWith_leaves (h := ro ν) (step_left (N := N) (X := X) (key := key) x s f) T
  rcases x with _ | _ | _ | ⟨j, o | x⟩ | _ | _ | _ | z <;> try exact plain
  · have go (s' : F.Front) : ∀ r ∈ (law (do
        match (← port (user X.profile (.start j (.inl o) 0) f) : Option (F.Dg × ℕ) × _) with
        | (none, f) => pure (none, s, f)
        | (some b, f) => (fun f => (some b, { s with toFront := s' }, f)) <$> sample (atJoin f o b.1) :
          O F C C' (Option (F.Dg × ℕ) × Left F C C')) T).support, Step f r.1.2.2 := fun r hr => by
      rw [law_bind] at hr
      obtain ⟨⟨⟨b, g⟩, T'⟩, hg, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      have a : Step f g := lawWith_leaves (leaves_via (step_user (X := X) (.start j (.inl o) 0) rfl f) _) T _ hg
      rcases b with _ | b
      · rw [show r = _ from (PMF.mem_support_pure_iff _ _).1 hr]; exact a
      · dsimp only at hr
        rw [map_eq_pure_bind] at hr
        refine step_redraw (f := g) (μ := atJoin g o b.1) (P := fun r : Option (F.Dg × ℕ) × Left F C C' => Step f r.2.2)
          (by unfold atJoin; split_ifs; exacts [.inr ⟨_, rfl⟩, .inl rfl]) (fun t => ?_) T' r hr
        exact a.trans (.same rfl)
    simp only [lateLeft]
    split_ifs
    · rcases s.join N C j o with _ | s'
      · intro r hr; rw [show r = _ from (PMF.mem_support_pure_iff _ _).1 hr]; exact .refl f
      · exact go s'
    · exact go _
  · cases z <;> try exact plain
    simp only [lateLeft]
    split_ifs with h
    · refine step_redraw (f := f) (μ := atTerms f h.choose) (P := fun r : F.Values × Left F C C' => Step f r.2.2) (by unfold atTerms; split_ifs; exacts [.inr ⟨_, rfl⟩, .inl rfl]) (fun t => ?_) T
      exact leaves_bind (leaves_all (P := fun _ => True) _ fun _ => trivial) fun y _ =>
        leaves_bind (leaves_via (step_adversary _ _) _) fun _ h => Step.same h
    · exact plain

end MoulinCores.Run.CoreSide
