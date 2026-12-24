import Rime.Estimates.Repair.Proof.MoveLidStep
import Rime.Estimates.Repair.Proof.MoveLidTake
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Lidded
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (Twin)
open scoped ENNReal
variable {G : Setting} {T : Signer G} [M : Caps]
omit M in
theorem twin_offered (s : Over G) (m k gid q dk) (l : List (Party G × Parcel G)) :
    Twin loud Eq (l.mapM (offers (T := T) 6 s k gid q dk)) (l.mapM (offers 7 (re s m) k gid q dk)) := by
  rw [offers_top]; exact twin_mapM (twin_offers s _ _ _ _) _
theorem step_take (le_n : G.t ≤ G.n) (k r q l) : Step (T := T) (.take k r q l) := fun g s t m _ _ _ _ n h => by
  refine ite_le (fun hq => checked_le n.dead (n.tied _ _ _ _ _ _ h) fun p c hp hc f _ => ?_) fun _ => n.stay h _
  dsimp only
  replace h := h.near f r.publicValues
  by_cases room : l.length ≤ G.n ∧ s.takes < M.restores
  swap; · rw [if_neg room]; exact n.stay h _
  rw [if_pos room]
  rcases addPair s.pairs (k, c.gid, q) with _ | a
  · exact n.stay h _
  dsimp only
  rw [val_bind, val_bind]
  refine calm_le (Rl := Eq) (Twin.over (twin_side rfl) fun _ => rfl) h.2.off ?_
  rintro e _ X X' rfl c₁
  rw [val_bind, val_bind]
  let s₃ : Over G := { s with near := (c.gid, r.publicValues) :: s.near, pairs := a, takes := s.takes + 1 }
  have h₃ : Tied g s₃ t m X X' := h.keep c₁ adds_refl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine calm_le (twin_offered s₃ m _ _ _ _ _) h₃.2.off ?_
  rintro x _ Y Y' rfl c₂
  have hp : t.description = some p := h.1.params.trans hp
  rw [val_bind, val_bind, val_adoptL hp hq.2 hc, val_adoptR hp hq.2 hc, rest_succ room.2]
  have ad := adds_adopted (g := g) (t := t) c r q x.flatten
  have ld := loads_adopted (g := g) (t := t) (c := c) (r := r) (q := q) (l := x.flatten)
  generalize adopted g t c r q x.flatten = y at ad ld ⊢
  obtain ⟨⟨ok, y⟩, t₁⟩ := y
  cases ok
  · simp only [Bool.false_eq_true, if_false, val_pure]
    exact (n.tied _ s₃ _ _ _ _ (h₃.keep c₂ ad ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)).trans (add_le_add le_rfl le_self_add)
  have h₄ : Tied g { s₃ with count := s.count + 1 } t₁ m Y Y' := h₃.keep c₂ ad ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  replace ld : Loads g t₁ r.publicValues c.gid q s.count := h.1.count ▸ ld rfl
  simp only [if_true, val_map]
  refine cover_le le_n h₄.2 ld (fun o a => (h₄.1.lids o a).2.imp fun _ => And.right) (fun e => e.elim f fun e => e q hq.2 rfl)
    (fun _ _ => n.one _ _) (fun _ _ a => n.dead _ _ a) fun a z Z Z' b => n.tied _ _ _ _ _ _ ⟨{ h₄.1 with lids := fun o e => ?_ }, b⟩
  rcases List.mem_append.1 e with e | e
  · exact h₄.1.lids o e
  · cases List.mem_singleton.1 e; exact ⟨hq.2, r.publicValues, List.mem_cons_self, ld⟩
theorem step_reload (k r q b) : Step (T := T) (.reload k r q b) := fun g s t m _ _ _ _ n h => by
  refine ite_le (fun hq => checked_le n.dead (n.tied _ _ _ _ _ _ h) fun p c hp hc f one => ?_) fun _ => n.stay h _
  replace h := h.near f r.publicValues
  refine ite_le (fun _ => n.stay h _) fun len => ?_
  rw [if_neg (show ¬ 7 ≤ 6 by norm_num), if_pos (le_refl 7), val_bind]
  dsimp only
  rcases e : s.lids.find? _ with _ | o <;>
    rw [unshut_home h.2 (fun e => e.elim f fun e => e q hq.2 rfl) (not_not.1 len) e fun _ => decide_eq_true_iff]
  · exact n.stay h _
  obtain ⟨-, P, a, ld⟩ := h.1.lids o (List.mem_of_find?_eq_some e)
  obtain ⟨-, e₁, rfl, -⟩ : o.k = k ∧ o.gid = c.gid ∧ o.q = q ∧ o.b = b := by simpa using List.find?_some e
  rw [e₁] at a ld
  obtain rfl : P = r.publicValues := (List.mem_cons.1 a).elim (congrArg Prod.snd) fun a => one _ a rfl
  have hp : t.description = some p := h.1.params.trans hp
  simp only [Option.map_some, Option.elim_some, val_map]
  rw [val_adoptL hp hq.2 hc, val_adoptR hp hq.2 hc, (adopted_home ld).1]
  have ad := adds_adopted (g := g) (t := t) c r o.q ((held o.q).map (·, .inr (o.n, 0)))
  rw [(adopted_home ld).2] at ad ⊢
  exact n.tied _ _ _ _ _ _ (h.keep h.2.calm ad (join_keep (m := m) true (.inr k) c.gid o.q).1)
theorem labour_le {g : Fix T} {s t m U U' o gid} {x : Work G} {F F' : Option x.Reply × Over G → Wd T → ℝ≥0∞} (n : Next g F F')
    (h : Tied g s t m U U') (f : Foreign G s.far gid x.place) :
    Hop.val (KL g) F (labour 6 s o gid x) (t, U) ≤ Hop.val (KR g) F' (labour 7 (re s m) o gid x) (t, U') + rest s.takes := by
  cases x with
  | mend y => exact n.calm h (Twin.over (twin_side rfl) fun _ => ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩)
  | shut j x =>
    simp only [labour, val_map]
    exact shut_le h.2 (fun _ => h.1.home) f (fun _ _ a => n.dead _ _ a) fun r z X X' b =>
      n.tied _ { s with made := z :: s.made } _ _ _ _ ⟨{ h.1 with }, b⟩
  | unshut j a tail =>
    simp only [labour, val_map]
    exact unshut_le h.2 (fun _ => h.1.home) f (fun _ => n.tied _ _ _ _ _ _ h) _ _
theorem step_other (o w x) : Step (T := T) (.other o w x) := fun g s t m _ _ _ _ n h => by
  refine ite_le (fun c => ?_) fun _ => n.stay h _
  rw [val_bind, val_bind]
  refine calm_le (twin_text _ _) h.2.off ?_
  rintro a _ X X' rfl c₁
  simp only [Nat.reduceLeDiff, true_and]
  refine ite_le (fun _ => by rw [val_pure, n.dead _ _ rfl]; exact zero_le) fun l => ?_
  cases w with
  | corrupt gid =>
    exact labour_le n (s := { s with away := [] ++ s.away }) (h.keep c₁ adds_refl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (.inr (c.2.2.2 rfl))
  | foreign z V pub =>
    refine labour_le n (s := { s with away := (Abroad.foreign z V pub).params.toList ++ s.away, far := a.getD 0 :: s.far })
      (h.1.grow h.2 c₁ (List.append_nil _).symm h.1.live h.1.params h.1.vk (fun p e => List.mem_append_right _ (h.1.away p e)) rfl
        (fun y e b => ?_) (fun _ a => a) (fun _ => List.mem_cons_of_mem _) rfl rfl) (.inl List.mem_cons_self)
    exact (List.mem_cons.1 b).elim (fun b => l ⟨rfl, List.mem_map.2 ⟨y, e, b⟩⟩) (h.1.apart y e)
theorem step_all (le_n : G.t ≤ G.n) : ∀ x : Call T, Step x
  | .ora z => step_ora z | .name p => step_name p | .start i => step_start i | .step i r => step_step i r
  | .recover i r => step_recover i r | .request a l x => step_request a l x | .away i x => step_away i x
  | .publish k r q => step_publish k r q | .give a q ek => step_give a q ek | .take k r q l => step_take le_n k r q l
  | .reload k r q b => step_reload k r q b | .other o w x => step_other o w x | .bare k x => step_bare k x
end Rime.Estimates.Repair.Moves.Lidded
