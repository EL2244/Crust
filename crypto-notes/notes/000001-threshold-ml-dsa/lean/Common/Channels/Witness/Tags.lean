import Common.Channels.Witness.Game
/-! # Control: the term for tags is needed

If a tag has one value, the party that watches passes a check in which party 0 of `S` took no step. Over the board no
adversary can make that happen. -/
noncomputable section
namespace Common.Channels.Witness
open Classical Finset Function Common.Threshold Suite
variable {ρ : Rounds ℕ} (Γ : Suite ρ) (a : ρ.At) (δ : ℕ → ρ.D)

/-- Party 2 passed, and party 0 took no step. -/
def Alone (w : Log (checking a δ).onBoard) : Prop :=
  (∃ n notes, Event.step (τ := plainTypes) 2 n (.inr true) True notes ∈ w.events) ∧ ∀ n x o notes, Event.step (τ := plainTypes) 0 n x o notes ∉ w.events
def alone : LogGoal (checking a δ) Unit := fun _ w => pure (Alone a δ w)
/-- One step at party 2, with guessed tags. -/
def guess : Adversary (Real (checking a δ) Γ) Unit := fun _ =>
  .ask (.step 2 0 (.inr (true, .passed a (fun _ => default) []))) fun _ => .ret ()
variable {Γ a δ}
theorem guess_passes [Subsingleton Γ.Tag] (hS : a.2 = {0, 1}) (hW : ρ.watchers a.1 = {2}) (hN : 3 ≤ ρ.N) :
    (wired (free a δ)).adv .closed ∅ (alone a δ).onWire (guess Γ a δ) = 1 := by
  refine pr_one fun w h => ?_
  obtain ⟨x, hx, h⟩ := mem_lawWith_seq.1 h
  obtain rfl := mem_lawWith_pure.1 h
  replace hx : x ∈ results ((guess Γ a δ ((), fun _ => none)).serve (wired (free a δ)).answer
      ⟨⟨(), (∅ : Finset ℕ).toList.map .corrupt⟩, fun _ => ((), .init Γ), (), .init Γ, fun _ => none⟩) := hx
  have no {p : Prop} (h : false = true) : p := nomatch h
  obtain ⟨y, k, x₁⟩ := mem_move hx
  obtain ⟨⟨p, r, g⟩, -, -, f⟩ := mem_step (by simp [Log.Corrupt]) no k
  obtain rfl := mem_lawWith_pure.1 x₁
  obtain ⟨_, _, _, e, h, -⟩ := f _ (.refl _)
  have ok := at_watch (by simp [hS]) (by simp [hW]) (by rw [hS, hW]; exact le_trans (by decide) hN)
    (fun _ _ => Subsingleton.elim _ _) h
  erw [answer, if_pos ⟨ok, rfl⟩] at e
  cases r.symm.trans e
  simp only [Alone, plain, g, Log.add, toList_empty, List.map_nil, List.map_cons, List.mem_singleton]
  exact ⟨⟨0, [], rfl⟩, fun _ _ _ _ h => by cases h⟩
theorem board_refuses (h0 : 0 ∈ a.2) (A : Adversary (checking a δ).onBoard Unit) :
    (free a δ).adv .closed ∅ (alone a δ).onBoard A = 0 := by
  let I (g : Config (checking a δ).onBoard) : Prop := (∀ j, ¬ g.log.Corrupt j) ∧
    ((∀ n x o notes, Event.step (τ := plainTypes) 0 n x o notes ∉ g.log.events) →
      g.shared.2.counted a 0 = none ∧ ∀ n notes, Event.step (τ := plainTypes) 2 n (.inr true) True notes ∉ g.log.events)
  have keeps (x g) (u : Unit) (hg : I g) : ∀ r ∈ (lawWith Env.closed.answer ((free a δ).answer x g) u).support, I r.1.2 := by
    intro r hr
    have hb : g.log.Corrupt = fun _ => False := funext fun j => eq_false (hg.1 j)
    rcases x with x | ⟨i, n, x⟩ | i | ⟨c, y⟩
    · exact x.elim
    · rw [Model.answer] at hr
      split_ifs at hr
      swap
      · obtain rfl := mem_lawWith_pure.1 hr; exact hg
      obtain ⟨c, -, hr⟩ := mem_lawWith_seq.1 hr
      have e : ((checking a δ).onBoard.step i n x c.1 (g.state i)).serve ((checking a δ).onBoard.link g.log.Corrupt i) g.shared =
          pure (((verdictOf _ (g.shared.2.act g.log.Corrupt i (actOf a δ i x)).1, []), ()), g.shared.1,
            (g.shared.2.act g.log.Corrupt i (actOf a δ i x)).2) := by
        show (Prog.ret (ite _ _ _)).bind _ = _
        rw [if_neg (hg.1 i)]; rfl
      rw [e] at hr
      obtain rfl := mem_lawWith_pure.1 hr
      refine ⟨fun j c => hg.1 j ((List.mem_cons.1 c).resolve_left nofun), fun no => ?_⟩
      have ne : i ≠ 0 := fun e => no n x _ _ (by subst e; exact List.mem_cons_self)
      obtain ⟨k, k'⟩ := hg.2 fun n x o t m => no n x o t (.tail _ m)
      refine ⟨?_, fun n' t m => (List.mem_cons.1 m).elim (fun e => ?_) (k' n' t)⟩
      · rcases x with _ | _ | _ <;> simp only [actOf, Board.act]
        · exact k
        · split
          · split_ifs
            exacts [by simp [put, ne.symm, k], k]
          · exact k
        · split_ifs <;> exact k
      · obtain ⟨rfl, -, rfl, e, -⟩ := Event.step.inj e
        simp only [actOf, Board.act] at e
        split_ifs at e with c
        · obtain ⟨_, -, c⟩ := c.2
          obtain ⟨σ, hσ, -⟩ := c 0 (mem_filter.2 ⟨h0, hg.1 0⟩)
          cases k.symm.trans hσ
        · exact e.mp trivial
    · obtain rfl := mem_lawWith_pure.1 hr
      rw [if_neg fun h => h.1]; exact hg
    · rw [Model.answer] at hr
      split_ifs at hr with h
      swap
      · obtain rfl := mem_lawWith_pure.1 hr; exact hg
      obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hr
      rcases y with y | y | y
      · exact y.elim
      · cases c with
        | none => obtain rfl := mem_lawWith_pure.1 hv; exact hg
        | some i => exact absurd (h i rfl) (hg.1 i)
      · obtain rfl := mem_lawWith_pure.1 hv
        cases y <;> exact hg
  have : mean (lawWith Env.closed.answer ((free a δ).game ∅ (alone a δ).onBoard A) ()) (fun r => ind r.1) = 0 := by
    refine (mean_ind_eq_zero ..).2 fun w h => ?_
    obtain ⟨x, hx, h⟩ := mem_lawWith_seq.1 h
    obtain rfl := mem_lawWith_pure.1 h
    have := lawWith_serve_inv (Inv := fun g _ => I g) keeps _ (s := ⟨⟨(), (∅ : Finset ℕ).toList.map .corrupt⟩, fun _ => (), (), .init ρ⟩)
      (t := ()) ⟨by simp [Log.Corrupt], fun _ => ⟨rfl, by simp⟩⟩ x hx
    exact fun ⟨⟨n, t, m⟩, no⟩ => (this.2 no).2 n t m
  rw [Model.adv, Env.pr_eq_mean]
  erw [mean_pure, this]
  rfl
end Common.Channels.Witness
