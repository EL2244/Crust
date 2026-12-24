import Rime.Proof.Box.OneJoinBase
import Rime.Proof.End.Table
import Rime.Proof.Figures.Bridge
import Rime.Proof.Game.Face
import Rime.Proof.Game.KeyMove
import Rime.Proof.Game.RareUntil
import Rime.Proof.Game.SessAll
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
import Rime.Proof.KeyGeneration.ShellText
import Rime.Proof.OtherGroups.Open
open Common.Hop
noncomputable section
namespace Rime.Model.OtherGroups
open Classical Function Shared.Games Shared.GamesRime Common Rime.Model.Caps Rime.Model.End End
open Rime.Model.Sim (bare nested fixed_play val_aside val_serve)
open Shared.Games.Roster.Core.Sim (lawWith_map)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {β β' : Type} {g : Table ρ W} {k : Counts} {ks : List Key}

def Tied (g : Table ρ W) (s : State ρ W × Side ρ W) (u : Desk W × Model.Low ρ W) : Prop := ∃ b l, u.2 = put l b ∧
  Rel g s.1 u.1.links b ∧ (s.1.description = none → l = []) ∧ u.1.vk = s.1.vk ∧ u.1.named = s.1.description ∧ u.1.side = s.2
theorem avg_mapped (f : β → β') (q : Low W β) (t) (F : β' × Model.Low ρ W → ℝ≥0∞) :
    avg (lawWith (bare (held g)) (f <$> q) t) F = avg (lawWith (bare (held g)) q t) fun r => F (f r.1, r.2) := by
  rw [Roster.Core.Sim.lawWith_map, avg_map]; rfl
theorem step (all : ∀ y, Moves g k y) (sd : Sound W) (ret : Returns W ks) (y : Ask ρ W) (s) (u : Desk W × Model.Low ρ W)
    (F : y.Reply × State ρ W × Side ρ W → ℝ≥0∞) (F' : y.Reply × Desk W × Model.Low ρ W → ℝ≥0∞) (h : Tied g s u)
    (hF : ∀ r s u, Tied g s u → F (r, s) ≤ F' (r, u)) (dF : ∀ r s, Over k s.1 → F (r, s) = 0) :
    avg (fixed g (host strict y s)) F ≤ avg (nested (bare (held g)) (home W ks).host y u) F' := by
  refine le_of_le_of_eq ?_ (avg_map ..).symm
  obtain ⟨s, t⟩ := s; obtain ⟨u, _⟩ := u
  obtain ⟨b, l, rfl, rel, cl, hv, hn, rfl⟩ := id h
  dsimp only at rel cl hv hn
  rcases y with z | y | ⟨j, p, i, r⟩ | ⟨m, y⟩
  · refine (avg_pure _ F).trans_le ((hF _ _ _ h).trans_eq ?_)
    have e : lawWith (bare (held g)) ((home W ks).host (.inl z) u) (put l b) = .pure ((g z, u), put l b) := PMF.pure_bind ..
    exact ((congrArg (avg · (F' ∘ fun r => (r.1.1, r.1.2, r.2))) e).trans (avg_pure _ _)).symm
  · refine (avg_map' ..).trans_le (le_of_le_of_eq ?_ ((avg_mapped _ (passed (relay y u.links)) _ _).trans
      (passed_eq g _ _ b ⟨rel.away, fun e => cl (rel.params ▸ e)⟩)).symm)
    let P (s' : State ρ W) : Prop := s'.vk = u.vk ∧ s'.description = u.names y
    refine le_trans (avg_le_avg (F' := fun r => if P r.2 then F (r.1, r.2, u.side) else 0) fun r hr =>
      (if_pos (fixed_leaves g (answer_names strict y s u hv hn) r hr)).ge) ?_
    refine all y _ _ g s u.links b _ _ rel (fun r s' L b' e => ?_) fun r s' d => ?_
    · dsimp only
      split_ifs with c
      · exact hF _ (s', u.side) (_, _) ⟨b', l, rfl, e, fun n => cl (hn ▸ names_none (c.2 ▸ n)), c.1.symm, c.2.symm, rfl⟩
      · exact zero_le
    · dsimp only
      split_ifs
      exacts [dF r (s', u.side) d, rfl]
  · simp only [host, home]
    have e : Takes u.vk u.named j p i ↔ Takes s.vk s.description j p i := by rw [hv, hn]
    by_cases c : Takes s.vk s.description j p i
    · rw [if_pos c, if_pos (e.2 c)]
      obtain ⟨hj, ⟨p₀, h₀, ne⟩, -, key⟩ := c
      refine (avg_map' ..).trans_le (le_of_le_of_eq ?_ (avg_mapped _ (opened ks j p i r).run _ _).symm)
      rw [← rel.seed]
      refine opened_le ⟨hj, fun q hq => ?_⟩ sd ret i r ?_ _ _ (fun o l' => ?_) l
      · rw [rel.params, h₀] at hq; cases hq; exact ne
      · rw [rel.seed]; exact Option.some.inj (key.symm.trans (rel.hosts j hj))
      · exact hF _ (s, _) (_, _) ⟨b, l', rfl, rel, fun n => (by rw [h₀] at n; cases n), hv, hn, rfl⟩
    · rw [if_neg c, if_neg (mt e.1 c)]
      exact (avg_pure _ F).trans_le ((hF _ _ _ h).trans_eq (Eq.symm (avg_pure ((false, u), put l b) _)))
  · refine (avg_map' ..).trans_le (le_of_le_of_eq ?_ ((avg_mapped _ (own (u.side.request m y)) _ _).trans (own_eq ..)).symm)
    exact avg_mono fun r => hF _ (s, _) (_, _) ⟨b, l, rfl, rel, cl, hv, hn, rfl⟩
theorem stays (y : Ask ρ W) (s : State ρ W × Side ρ W) (d : Over k s.1) : Leaves (fun r => Over k r.2.1) (host strict y s) := by
  rcases y with z | y | ⟨j, p, i, r⟩ | ⟨m, y⟩
  · exact leaves_map _ fun _ => d
  · exact leaves_bind (answer_over strict k False y d) fun _ h => h
  · simp only [host]
    split_ifs
    exacts [leaves_map _ fun _ => d, d]
  · exact leaves_map _ fun _ => d
theorem opening_names : Leaves (fun y => y.2.vk = y.1 ∧ y.2.description = none) (setup (ρ := ρ) (W := W)) :=
  leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ⟨rfl, rfl⟩
theorem countable (z : Ora (signer ρ W)) : Countable z.Ans := (steadies ρ W).1.1 z
theorem same : Same := fun ρ hρ W k weak ks A sd ret un => by
  have := countable (W := W)
  rw [game, chance_on, chance_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Sim.lazy_mono _ fun g => ?_)
  refine (fixed_play rfl (fun _ _ => rfl) fun _ _ => rfl).trans_le (le_of_le_of_eq ?_
    (fixed_play (H := held g) rfl (fun c b => congrArg (fixed g) (raise_lower _)) fun _ _ => rfl).symm)
  rw [avg_map']
  refine le_trans (avg_le_avg fun y hy => (if_pos (fixed_leaves g opening_names y hy)).ge)
    (Plan.opening' ρ hρ W g k sd un _ (fun y => if y.2.vk = y.1 ∧ y.2.description = none then _ else 0) _ fun vk s b h => ?_)
  dsimp only
  split_ifs with c
  swap
  · exact zero_le
  refine le_of_le_of_eq ?_ ((val_aside _ _ _ _ b).trans (val_serve _ (home W ks).host (home W ks).last _ (A vk) _ b)).symm
  refine Roster.Core.Sim.live _ _ _ _ (Tied g) (Over k ·.1) (fun f s d => le_antisymm ((final_more g k False weak _ s.1 _).trans
      (Plan.loses ρ hρ W g k sd un weak (f, 0) s.1 d).le) zero_le) (fun y s d => fixed_leaves g (stays y s d)) ?_
    (step (fun y => ?_) sd ret) (A vk) (s, .empty) (_, b) ⟨b, [], by rw [put, ← h.away], h, fun _ => rfl, c.1.symm, c.2.symm, rfl⟩
  · rintro f s ⟨u, _⟩ ⟨b, l, rfl, rel, -⟩
    exact (final_more g k False weak _ s.1 _).trans ((Plan.final' ρ hρ W g k sd un weak f 0 s.1 _ b rel).trans_eq
      (val_ret (bare (held g)) (fun a t => fixed g (raise ((Rime.game (signer ρ W) (claim weak)).last a t)) true) _ (put l b)).symm)
  · exact Plan.every_of Plan.name Plan.start Plan.deliver Plan.recover' Plan.ack Plan.offer Plan.commit Plan.reveal Plan.sign
      ρ hρ W g k sd un y
theorem self (p : X (signer ρ W) β) : p.via (typed (signer ρ W)).text = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem serve_plain (x : Tests) (p : Prog (Ora (signer ρ W) ⊕ Move ρ W) (Replies (typed (signer ρ W))) β) (s : State ρ W) (t : Side ρ W) :
    (p.via fun | .inl z => call (Sum.inl z) | .inr y => call (Sum.inr (Sum.inl y)) : Prog (Ask ρ W) Ask.Reply β).serve (host x) (s, t) =
      (fun r => (r.1, r.2, t)) <$> p.serve (Model.host x (typed _)) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext fun a => ih a s)
  | ask y f ih =>
    rcases y with z | y
    · exact congrArg (Prog.ask z) (funext fun a => ih a s)
    · refine (Law.bind_assoc (answer x y s) _ _).trans (Eq.trans ?_ (later ..).symm)
      exact (congrArg _ (funext fun r : y.Reply × State ρ W => ih r.1 r.2)).trans (congrArg (· >>= _) (self _).symm)
theorem covers : Covers := fun ρ W x k least weak A => by
  rw [game, chance, Model.game, Rarely.chance_map, chance_on, chance_on]
  refine congrArg (fun p => (lazy Ora.law p (fun _ => none) true).toReal) ?_
  refine (bind_map_left ..).trans (Eq.trans (congrArg _ (funext fun y => ?_)) (congrArg (· >>= _) (self _).symm))
  refine (congrArg (· >>= _) (serve_plain x (A y.1) y.2 .empty)).trans ((bind_map_left ..).trans ?_)
  exact congrArg _ (funext fun r => (self _).symm)
end Rime.Model.OtherGroups
