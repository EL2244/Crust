import Rime.Proof.Identity.Game.AwayOpen
import Rime.Proof.OtherGroups.Same
open Common.Hop
noncomputable section
namespace Rime.Model.OtherGroups.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Model.Caps Rime.Model.End End
open Rime.Model.Sim (bare nested fixed_play val_aside val_serve)
open Shared.Games.Roster.Core.Sim (lawWith_map)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {g : Table ρ W} {k : Counts}

theorem live_slack {Q σ τ α : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q) → τ → PMF (R x × τ))
    (fin : α → σ → ℝ≥0∞) (fin' : α → τ → ℝ≥0∞) (Rel : σ → τ → Prop) (Dead : σ → Prop) (c : Q → Bool) (ε : ℝ≥0∞)
    (one : ∀ a s, fin a s ≤ 1) (dead : ∀ a s, Dead s → fin a s = 0) (stays : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2)
    (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t F F', Rel s t → (∀ y, F y ≤ 1) → (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) →
      (∀ r s', Dead s' → F (r, s') = 0) → avg (h x s) F ≤ avg (h' x t) F' + (c x).toNat * ε)
    (p : Prog Q R α) : ∀ n, Law.Calls c p n → ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t + n * ε := by
  induction p with
  | ret a => intro n _ s t r; rw [val_ret, val_ret]; exact (last a s t r).trans le_self_add
  | draw q k ih =>
    intro n hp s t r; rw [val_draw, val_draw]
    refine (avg_le_avg fun b hb => ih b n (hp b hb) s t r).trans (le_of_eq ?_)
    rw [Tool.Hyb.avg_add, Tool.Hyb.avg_const]
  | ask x k ih =>
    intro n hp s t r; rw [val_ask, val_ask]
    have hc : (c x).toNat ≤ n := hp.1
    refine (step x s t _ (fun y => val h' fin' (k y.1) y.2 + ((n - (c x).toNat : ℕ) : ℝ≥0∞) * ε) r
      (fun y => val_le_falls (fun _ => 1) one (fun _ _ => (avg_const ..).le) _ _)
      (fun y s' t' r' => ih y _ (hp.2 y) s' t' r') (fun y s' d => Sim.val_zero h dead stays _ s' d)).trans (le_of_eq ?_)
    rw [Tool.Hyb.avg_add, Tool.Hyb.avg_const, add_assoc, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hc]
theorem calls_sub {Q α : Type} {R : Q → Type} {c c' : Q → Bool} (e : ∀ x, c x → c' x) {p : Prog Q R α} {n : ℕ}
    (h : Law.Calls c' p n) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    have l : (c x).toNat ≤ (c' x).toNat := by cases hx : c x <;> simp [e x, hx]
    exact ⟨l.trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (by omega)⟩
def recovers : Ask ρ W → Bool | .inr (.inr (.recover ..)) => true | _ => false
theorem stepR (all : ∀ y, Moves g k y) (sd : Sound W) {δ : ℝ} (up : Identity.GivesUp W.identity δ) (y : Ask ρ W) (s)
    (u : Desk W × Model.Low ρ W) (F : y.Reply × State ρ W × Side ρ W → ℝ≥0∞) (F' : y.Reply × Desk W × Model.Low ρ W → ℝ≥0∞)
    (h : Tied g s u) (one : ∀ y, F y ≤ 1) (hF : ∀ r s u, Tied g s u → F (r, s) ≤ F' (r, u))
    (dF : ∀ r s, Over k s.1 → F (r, s) = 0) :
    avg (fixed g (host strict y s)) F ≤ avg (nested (bare (held g)) (homeR W).host y u) F' + (recovers y).toNat * .ofReal δ := by
  rw [show avg (nested (bare (held g)) (homeR W).host y u) F' =
    avg (lawWith (bare (held g)) ((homeR W).host y u.1) u.2) (fun r => F' (r.1.1, r.1.2, r.2)) from avg_map ..]
  obtain ⟨s, t⟩ := s; obtain ⟨u, _⟩ := u
  obtain ⟨b, l, rfl, rel, cl, hv, hn, rfl⟩ := id h
  dsimp only at rel cl hv hn
  rcases y with z | y | ⟨j, p, i, r⟩ | ⟨m, y⟩
  · refine le_trans ?_ le_self_add
    refine (avg_pure _ F).trans_le ((hF _ _ _ h).trans_eq ?_)
    have e : lawWith (bare (held g)) ((homeR W).host (.inl z) u) (put l b) = .pure ((g z, u), put l b) := PMF.pure_bind ..
    exact ((congrArg (avg · fun r => F' (r.1.1, r.1.2, r.2)) e).trans (avg_pure _ _)).symm
  · refine le_trans ?_ le_self_add
    refine (avg_map' ..).trans_le (le_of_le_of_eq ?_ ((avg_mapped _ (passed (relay y u.links)) _ _).trans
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
  · have e : Takes u.vk u.named j p i ↔ Takes s.vk s.description j p i := by rw [hv, hn]
    have hR : lawWith (bare (held g)) ((homeR W).host (.inr (.inr (.recover j p i r))) u) (put l b) =
        lawWith (bare (held g)) (if Takes u.vk u.named j p i then
          (fun o => (o.isSome, { u with side := u.side.add o })) <$> (openedR j p i r).run else pure (false, u)) (put l b) := rfl
    rw [hR]
    simp only [host, recovers]
    by_cases c : Takes s.vk s.description j p i
    · rw [if_pos c, if_pos (e.2 c)]
      obtain ⟨hj, ⟨p₀, h₀, ne⟩, -, key⟩ := c
      refine (avg_map' ..).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (avg_mapped _ (openedR j p i r).run _ _).symm))
      refine le_of_le_of_eq ?_ ((Tool.Hyb.avg_add _ _ fun _ => ENNReal.ofReal δ).trans
        (congrArg _ ((Tool.Hyb.avg_const _ _).trans (by simp))))
      rw [← rel.seed]
      refine openedR_le ⟨hj, fun q hq => ?_⟩ sd up i r ?_ _ (fun o => one _) _ (fun o l' => ?_) l
      · rw [rel.params, h₀] at hq; cases hq; exact ne
      · rw [rel.seed]; exact Option.some.inj (key.symm.trans (rel.hosts j hj))
      · exact hF _ (s, _) (_, _) ⟨b, l', rfl, rel, fun n => (by rw [h₀] at n; cases n), hv, hn, rfl⟩
    · rw [if_neg c, if_neg (mt e.1 c)]
      refine le_trans ?_ le_self_add
      exact (avg_pure _ F).trans_le ((hF _ _ _ h).trans_eq (Eq.symm (avg_pure ((false, u), put l b) _)))
  · refine le_trans ?_ le_self_add
    refine (avg_map' ..).trans_le (le_of_le_of_eq ?_ ((avg_mapped _ (own (u.side.request m y)) _ _).trans (own_eq ..)).symm)
    exact avg_mono fun r => hF _ (s, _) (_, _) ⟨b, l, rfl, rel, cl, hv, hn, rfl⟩
theorem recovers_le (y : Ask ρ W) (h : recovers y) : (!y.isLeft) = true := by
  rcases y with _ | _ | ⟨_, _, _, _⟩ | ⟨_, _⟩ <;> first | rfl | cases h
theorem lazy_le_add {Q : Type} {R : Q → Type} [∀ x, Countable (R x)] (ν : (x : Q) → PMF (R x)) (p p' : Prog Q R Bool) (d : ℝ≥0∞)
    (h : ∀ g, fixed g p true ≤ fixed g p' true + d) : lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true + d := by
  refine (lazy_le ν p p' (.ret false) 1 d fun g => ?_).trans_eq ?_
  · rw [one_mul]; exact (h g).trans (add_le_add le_self_add le_rfl)
  · rw [one_mul, show lazy ν (.ret false : Prog Q R Bool) (fun _ => none) true = 0 by simp [lazy], add_zero]
theorem same : Same := fun ρ hρ W k weak δ A N sd un ⟨δ0, up⟩ hN => by
  have := countable (W := W)
  rw [game, chance_on, chance_eq]
  have fin (x : ℝ≥0∞) (hx : x ≠ ⊤) : x.toReal + N * δ = (x + .ofReal (N * δ)).toReal := by
    rw [ENNReal.toReal_add hx ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) δ0)]
  rw [fin _ (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) ?_
  refine lazy_le_add _ _ _ _ fun g => ?_
  refine (fixed_play rfl (fun _ _ => rfl) fun _ _ => rfl).trans_le (le_of_le_of_eq ?_
    (congrArg (· + _) (fixed_play (H := held g) rfl (fun c b => congrArg (fixed g) (raise_lower _)) fun _ _ => rfl).symm))
  rw [avg_map']
  refine le_trans (avg_le_avg fun y hy => (if_pos (fixed_leaves g opening_names y hy)).ge)
    ((Plan.opening' ρ hρ W g k sd un _ (fun y => if y.2.vk = y.1 ∧ y.2.description = none then _ else 0) (fun y => _ + .ofReal (N * δ))
      fun vk s b h => ?_).trans_eq ((Tool.Hyb.avg_add _ _ fun _ => ENNReal.ofReal (N * δ)).trans (congrArg _ (Tool.Hyb.avg_const _ _))))
  dsimp only
  split_ifs with c
  swap
  · exact zero_le
  refine le_of_le_of_eq ?_ (congrArg (· + _) ((val_aside _ _ _ _ b).trans (val_serve _ (homeR W).host (homeR W).last _ (A vk) _ b)).symm)
  have calls : Law.Calls recovers (A vk) N := calls_sub (fun y h => recovers_le y h) (hN vk)
  refine (live_slack _ _ _ (fun a u => val (bare (held g)) (fun x y => fixed g (raise ((Rime.game (signer ρ W) (claim weak)).last x y)) true)
      ((homeR W).last a u.1) u.2) (Tied g) (Over k ·.1) recovers (.ofReal δ) (fun _ _ => PMF.coe_le_one _ _)
    (fun f s d => le_antisymm ((final_more g k False weak _ s.1 _).trans (Plan.loses ρ hρ W g k sd un weak (f, 0) s.1 d).le) zero_le)
    (fun y s d => fixed_leaves g (stays y s d)) ?_ (fun y s u F F' h one hF dF => stepR (fun y => ?_) sd up y s u F F' h one hF dF)
    (A vk) N calls (s, .empty) (⟨vk, none, ⟨0, fun _ => none, fun _ => none, fun _ => none⟩, .empty⟩, b)
    ⟨b, [], by rw [put, ← h.away], h, fun _ => rfl, c.1.symm, c.2.symm, rfl⟩).trans_eq ?_
  · rintro f s ⟨u, _⟩ ⟨b, l, rfl, rel, -⟩
    exact (final_more g k False weak _ s.1 _).trans ((Plan.final' ρ hρ W g k sd un weak f 0 s.1 _ b rel).trans_eq
      (val_ret (bare (held g)) (fun a t => fixed g (raise ((Rime.game (signer ρ W) (claim weak)).last a t)) true) _ (put l b)).symm)
  · exact Plan.every_of Plan.name Plan.start Plan.deliver Plan.recover' Plan.ack Plan.offer Plan.commit Plan.reveal Plan.sign
      ρ hρ W g k sd un y
  · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]; rfl
end Rime.Model.OtherGroups.Identity
