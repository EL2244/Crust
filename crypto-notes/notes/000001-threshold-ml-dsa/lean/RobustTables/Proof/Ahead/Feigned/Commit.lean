import RobustTables.Proof.Ahead.Feigned.CommitSum

/-! # Commit gives one reply on both sides -/
noncomputable section
namespace RobustTables.Ahead.Feigned
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.After (Hasher Wires Lates rearBy wireBy Sound Gives)
open MoulinCores (coupled_binds)
open Pairs (gives_seq gives_each law_lift)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key} {τ : Type} {h : Hasher τ} {g : Values X} {ε : ℝ}

/-- The desk holds the points of the record and the matrix of the key on an attempt that waits. -/
theorem waits_named {F : X.Front} {W V j a} (i : Inv C C' key g F W V) (w : W.desk.Waits j a) :
    W.desk.at' (some (.attempt a)) = F.at' (some (.attempt a)) ∧ (W.desk.setting []).A = key.1.2 := by
  obtain ⟨-, -, n, -, k⟩ := i.sound.marks j (.attempt a) (by rw [show W.toCore.desk.book.mark j _ = _ from w.1]; nofun)
  obtain ⟨m, n⟩ := Option.ne_none_iff_exists'.1 n
  refine ⟨by rw [Desk.at', Front.at', i.named _ m n, show W.desk.named _ = _ from n], ?_⟩
  rw [Desk.setting, i.keyed.resolve_left k]; rfl
/-- The pads that the caller reads. -/
def padsAt (C : Finset p.Party) (g : Values X) (a : Name) (j l : p.Party) : Pad := if l ∈ (members a).erase j then
  (if l ∈ C then tableAt g (.pad a s(j, l) (keysAt g a (.inr s(j, l)))) else wiresOf g (.pads (.commit a)) s(j, l)) else 0
theorem ev_feign (F : X.Front) (V : Vault p) (a j) : ev C ν g (feign C C' key F V a j) =
    (ν (fun i => some ((centres C' F V a j).1 i).val, fun i => some ((centres C' F V a j).2 i).val)).map fun y => shaped C' key F V a j y (padsAt C g a j) := by
  rw [feign, ev_seq, ev_draw, PMF.map]
  refine congrArg _ (funext fun y => ?_)
  rw [ev_seq, ev_each (v := padsAt C g a j) fun l => by unfold padsAt; split_ifs <;> rfl, PMF.pure_bind]; rfl

theorem commits : Commits := by
  rintro p X C C' Q ε ν key τ h F g j a ⟨G, W, V, t⟩ ⟨G', ⟨U, W', V'⟩, t'⟩ i e
  obtain rfl : W' = W := e.held
  obtain rfl : V' = V := e.vault
  obtain rfl : t' = t := e.hash
  have mh : G'.front.MayHold j (.attempt a) = G.front.MayHold j (.attempt a) := by rw [show G'.front = _ from e.front]; rfl
  have fm : far C C' Q ν key h g (.inr (.commit j a)) (G', (U, W', V'), t') =
      (lawWith (aheadBy C C' Q ν key h g) (aheadMove C C' (.commit j a) G') ((U, W', V'), t')).map fun r => (r.1.1, r.1.2, r.2) := rfl
  rw [fm]
  simp only [near, Ahead.beside, host, aheadMove, mh]
  by_cases c : G.front.MayHold j (.attempt a)
  swap
  · rw [if_neg c, if_neg fun u => c u.1, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, fun _ => e⟩
  rw [if_pos c, lawWith_seq, by_mid]
  simp only [midMove, moveWith]
  rw [lawWith_map, law_lift]
  by_cases w : W'.desk.Waits j a
  swap
  · rw [if_neg w, if_neg fun u => w u.2, lawWith_pure, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
    exact (PMF.pure_map _ _).symm ▸ Coupled.pure ⟨rfl, fun _ => e⟩
  rw [if_pos w, if_pos ⟨c, w⟩, ev_seq, ev_rear, law_lift, lawWith_seq, booked_same (wiresOf g) (basesOf g)]
  simp only [PMF.map_bind, PMF.bind_bind]
  refine coupled_binds _ ?_
  rintro ⟨⟨⟨r, B⟩, V₁⟩, t₁⟩ -
  dsimp only
  by_cases b : a ∈ B.committed
  swap
  · rw [if_neg b, if_neg b, lawWith_pure, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
    exact (PMF.pure_map _ _).symm ▸ Coupled.pure ⟨rfl, fun w => e.grow w nofun e.front rfl e.leaf e.set rfl rfl rfl (fun _ => .inl) fun _ => .inl⟩
  rw [if_pos b, if_pos b, lawWith_sample_seq]
  simp only [PMF.map_bind, PMF.bind_bind, gives_seq (gives_send (wiresOf g) _ _ _ j a), lawWith_pure, PMF.pure_map, PMF.pure_bind]
  by_cases m : j ∈ members a
  swap
  · simp only [if_neg m, lawWith_pure, PMF.pure_map, PMF.bind_const]
    exact Coupled.pure ⟨rfl, fun w => e.grow w nofun e.front rfl e.leaf e.set rfl rfl rfl (fun _ => .inl) fun _ => .inl⟩
  obtain ⟨n, A⟩ := waits_named i w
  simp only [if_pos m]
  rw [ev_seq, ev_feign, PMF.bind_map, n]
  refine coupled_binds _ fun y _ => ?_
  rw [gives_seq (by_keys a), gives_seq (gives_each (v := fun l => if l ∈ (members a).erase j ∩ C then
    tableAt g (.pad a s(j, l) (keysAt g a (.inr s(j, l)))) else 0) fun l => by split_ifs; exacts [by_early _, fun _ => rfl]), lawWith_pure, PMF.pure_map]
  have s : (G'.front.formed j a).1 = saltAt g j a := e.salt j a (.inr (.inr c.1)) m
  have v := commit_sum (C := C) (C' := C') F.ok (W'.desk.setting []) (values key V') y j a (wiresOf g (.pads (.commit a)))
    fun l => tableAt g (.pad a s(j, l) (keysAt g a (.inr s(j, l))))
  rw [A, show (W'.desk.setting []).named (.attempt a) = _ from n] at v
  have u {x : Pad} (e : x = wired (C := C) (C' := C') (W'.desk.setting []) (values key V') y j a (wiresOf g (.pads (.commit a)))) :
      X.cut (x + X.commitTerms 0 a j 0 0 fun l => if l ∈ (members a).erase j ∩ C then tableAt g (.pad a s(j, l) (keysAt g a (.inr s(j, l)))) else 0) =
        shaped C' key G.front V' a j y (padsAt C g a j) := e ▸ congrArg X.cut v
  simp only [comp_def, ev_map, leave]
  erw [ev_salt, PMF.pure_map, PMF.pure_map]
  refine Coupled.pure ⟨congrArg (fun x => some (some x)) (Prod.ext s.symm (u (add_zero _)).symm),
    fun w => e.grow w nofun e.front rfl e.leaf ?_ rfl rfl rfl (fun _ => .inl) fun _ => .inl⟩
  show update G'.set (.leaf a j _ _) _ = update G.set (.leaf a j _ _) _
  rw [show G'.set = _ from e.set, show G'.leaf = _ from e.leaf, s, u]
  exact add_zero _

end RobustTables.Ahead.Feigned
