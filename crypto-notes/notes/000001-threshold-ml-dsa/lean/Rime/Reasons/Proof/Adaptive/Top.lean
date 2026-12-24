import Rime.Reasons.Proof.Adaptive.Forget
import Rime.Reasons.Proof.Adaptive.Guess
import Rime.Reasons.Proof.Adaptive.Lift
import Rime.Reasons.Proof.Adaptive.Met
import Rime.Reasons.Proof.Adaptive.Move
import Rime.Reasons.Proof.Adaptive.Narrow
open Common.Hop Rime.Encoding Rime.Model Rime.Model.Adaptive
noncomputable section
namespace Rime.Reasons.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
open Rime.Model.Adaptive (Guess guesses pairs Wins fitAt fits_some outside mem_pairs maskWhole maskFull)
open Rime.Model.Adaptive.Moves (wins_mv fits_mv fits_party)
variable {ρ : Row} {W : World ρ.n}

theorem Views.imp {P P' : View ρ W → Prop} (h : Views P) (i : ∀ V, P V → P' V) : Views P' :=
  ⟨i _ h.1, fun w hw => let ⟨a, b, c, d⟩ := h.2 w hw; ⟨i _ a, i _ b, i _ c, i _ d⟩⟩
theorem Views.and {P P' : View ρ W → Prop} (h : Views P) (h' : Views P') : Views fun V => P V ∧ P' V :=
  ⟨⟨h.1, h'.1⟩, fun w hw => let ⟨a, b, c, d⟩ := h.2 w hw; let ⟨a', b', c', d'⟩ := h'.2 w hw
    ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩, ⟨d, d'⟩⟩⟩

def View.One (V : View ρ W) : Prop :=
  ∀ x c k least weak cs A, (judged V.face x (fitAt c k least weak cs)).chance A ≤ V.static x k least weak cs A
theorem one_strings (w : Wire (setting ρ W)) : (strings w).One := fun x c k least weak cs A =>
  (judged_bytes cs x w (fun s gid msg y => Wins c k least weak s gid msg y ∧ Fits k least weak cs.1 s gid msg) A).symm.le.trans
    (within_le_guess x (Narrow.bytes_runs _) (Narrow.bytes_steady _ true) c k least weak _)
theorem one_streams (w : Wire (setting ρ W)) : (streams w).One := fun x c k least weak cs A =>
  (judged_full cs x w (fun s gid msg y => Wins c k least weak s gid msg y ∧ Fits k least weak cs.1 s gid msg) A).symm.le.trans
    (within_le_guess x (Narrow.full_runs _) (Narrow.full_steady _) c k least weak _)
theorem one : Views (View.One (W := W)) :=
  ⟨fun x c k least weak cs A =>
    (judged_move cs x (fun s gid msg y => Wins c k least weak s gid msg y ∧ Fits k least weak cs.1 s gid msg) A).symm.le.trans
      (within_le_guess x (typed_runs _) (steadies ρ _).1 c k least weak _),
  fun w _ => ⟨one_strings w, fun x c k least weak cs A => (whole_eq _ x _ A).le.trans (one_strings w x c k least weak cs _),
    one_streams w, fun x c k least weak cs A => (full_eq _ x _ A).le.trans (one_streams w x c k least weak cs _)⟩⟩

theorem guessed : Guessed := fun ρ W => one.imp fun V h x c k least weak A hc =>
  (judged_le_sum V.face x (guesses ρ.n c weak) _ (fun C => fitAt c k least weak (C, W.h)) (fun _ _ _ _ e =>
    let ⟨C, m, f⟩ := fits_some hc e
    ⟨C, m, (wins_mv (C, W.h) rfl ..).2 e, (fits_mv (C, W.h) rfl ..).2 f⟩) A).trans
    (sum_le_sum fun C _ => h x c k least weak (C, W.h) A)
theorem parties : Parties := fun ρ W => one.imp fun V h x c k least weak A hc => by
  refine (judged_le_sum V.face x (pairs W c least weak) _ (fitAt c k False weak) (fun s gid msg y e => ?_) A).trans
    (sum_le_sum fun cs _ => h x c k False weak cs A)
  obtain ⟨C, m, f⟩ := fits_some hc e
  by_cases l : least
  · obtain rfl := eq_true l
    obtain ⟨j, hj, a⟩ := fits_party c k weak C s gid msg y e f
    exact ⟨(C, j), mem_pairs.2 ⟨m, hj, .inl trivial⟩, a⟩
  · obtain rfl := eq_false l
    exact ⟨(C, W.h), mem_pairs.2 ⟨m, outside e f, .inr rfl⟩, (wins_mv (C, W.h) rfl ..).2 e, (fits_mv (C, W.h) rfl ..).2 f⟩
theorem factor : Factor := fun ρ W => (guessed ρ W).imp fun V h x k least A => by
  refine ⟨fun ht => (h x ρ.t k least true A fun _ => ht).trans ?_, (h x ρ.t k least false A nofun).trans ?_⟩
  · rw [← card_weak]
    refine sum_le_card_mul _ _ _ fun C m => ?_
    exact le_ciSup (f := fun C : {C : Finset (Fin ρ.n) // #C = ρ.t - 1} => V.static x k least true (C, W.h) A)
      (Set.finite_range _).bddAbove ⟨C, (mem_powersetCard.1 m).2⟩
  · rw [← card_released]
    refine sum_le_card_mul _ _ _ fun C m => ?_
    exact le_ciSup (f := fun C : {C : Finset (Fin ρ.n) // #C < ρ.t} => V.static x k least false (C, W.h) A)
      (Set.finite_range _).bddAbove ⟨C, (mem_filter.1 m).2⟩

def View.Costs (V : View ρ W) : Prop := ∀ x cs A N, Sends Sum.isLeft A N → Sends Sum.isLeft (V.reduce x cs A) N ∧
  (∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft (V.reduce x cs A i) (q + V.own N)) ∧
  ∀ v : Gains, v.Bounds Sum.isLeft A → (v.under id (V.own N)).Bounds Sum.isLeft (V.reduce x cs A)
theorem costs_strings (w : Wire (setting ρ W)) : (strings w).Costs := fun x cs A N hN =>
  have p := keeps_carry cs A; have n := p.2.1 N hN; have κ := Cost.bytes_one (code (Moves.wire cs w))
  ⟨guess_sends (Φ := bytes _ true) x κ n, fun q hq => guess_calls (Φ := bytes _ true) x κ (p.2.2 q hq) n,
    fun v hv => guess_bounds (Φ := bytes _ true) x κ (p.1 v hv) n⟩
theorem costs_streams (w : Wire (setting ρ W)) : (streams w).Costs := fun x cs A N hN =>
  have p := keeps_carry cs A; have n := p.2.1 N hN; have κ := Cost.full_thirty (code (Moves.wire cs w))
  ⟨guess_sends (Φ := Shake.full _) x κ n, fun q hq => guess_calls (Φ := Shake.full _) x κ (p.2.2 q hq) n,
    fun v hv => guess_bounds (Φ := Shake.full _) x κ (p.1 v hv) n⟩
theorem costs : Costs := fun ρ W =>
  ⟨fun x cs A N hN => have p := keeps_move cs A; have n := p.2.1 N hN
    ⟨guess_sends x Cost.typed_one n, fun q hq => guess_calls x Cost.typed_one (p.2.2 q hq) n,
      fun v hv => guess_bounds x Cost.typed_one (p.1 v hv) n⟩,
  fun w _ => ⟨costs_strings w, fun x cs A N hN =>
      have p := keeps_seen id (maskWhole (code w)) A; have c := costs_strings w x cs _ N (p.2.1 N hN)
      ⟨c.1, fun q hq => c.2.1 q (p.2.2 q hq), fun v hv => c.2.2 v (p.1 v hv)⟩,
    costs_streams w, fun x cs A N hN =>
      have p := keeps_seen _ (maskFull (code w)) A; have c := costs_streams w x cs _ N (p.2.1 N hN)
      ⟨c.1, fun q hq => c.2.1 q (p.2.2 q hq), fun v hv => c.2.2 v (p.1 v hv)⟩⟩⟩

theorem sides (H : Reasons.Each fun o A v => Pos v ∧ v.Bounds o A) (hρ : ρ ∈ allowed) : Views fun V : View ρ W =>
    ∀ (m : Notion W.identity) x k weak y (v : Gains) N cs B C' ld, m.Ok → Choice.Ok y → Tests.Ok x ρ → Counts.Under k W → Bound.Fit C' ld → Pos v →
    v.Bounds Sum.isLeft B → Sends Sum.isLeft B N →
    Reasons.chance (reasons (recast W cs)) x (V.low cs) k False weak B ≤ V.side m cs C' ld y weak B v N := by
  refine ⟨fun m x k weak y v N cs B C' ld om oy ox u f p b n => (H ρ hρ _ C' ld y f oy m x k weak v N om ox u).1 B ⟨p, b⟩ n,
    fun w hw => ?_⟩
  have a (m : Notion W.identity) x k weak y v N cs B C' ld om oy ox u f p b n :=
    ((H ρ hρ (recast W cs) C' ld y f oy m x k weak v N om ox u).2 _ (Moves.wired_mv cs w hw)).1 true B ⟨p, b⟩ n
  have c (m : Notion W.identity) x k weak y v N cs B C' ld om oy ox u f p b n :=
    ((H ρ hρ (recast W cs) C' ld y f oy m x k weak v N om ox u).2 _ (Moves.wired_mv cs w hw)).2.2 B ⟨p, b⟩ n
  exact ⟨a, a, c, c⟩
theorem bound_of (H : Reasons.Each fun o A v => Pos v ∧ v.Bounds o A) : Each fun o A v => Pos v ∧ v.Bounds o A := fun ρ hρ W =>
  (((parties ρ W).and (costs ρ W)).and (sides H hρ)).imp fun _ h m x k least weak y v N A C' ld om oy ox u f p n =>
    (h.1.1 x ρ.t k least weak A fun _ => (row_sizes ρ hρ).2.1).trans (sum_le_sum fun cs e =>
      have c := h.1.2 x cs A N n
      h.2 m x k weak y _ N cs _ (C' cs) (ld cs) om oy ox u (f cs e) (Cost.pos_under p.1 _ _) (c.2.2 v p.2) c.1)
theorem each_mono {P P' : Premise}
    (h : ∀ (I Q α : Type) (R : Q → Type) o (A : I → Prog Q R α) v, P' o A v → P o A v) (H : Each P) : Each P' :=
  fun ρ hρ W => (H ρ hρ W).imp fun _ b m x k least weak y v N A C' ld om oy ox u f p =>
    b m x k least weak y v N A C' ld om oy ox u f (h _ _ _ _ _ _ _ p)
open Rime.Tool in
theorem printed_le (Φ : Face (signer ρ W)) (x c) (k : Model.Counts) (least weak d) (A : Player Φ (Output ρ W)) :
    printed Φ x c k least weak A ≤ chance Φ x c k least weak (capped k d A) := by
  let Γ : Game (Model.Keys ρ W) (Replies Φ) (Output ρ W × ℕ) := Game.on Φ.ν (opening.via Φ.text) (host Φ x) fun f s =>
    (· && decide (f.2 ≤ k.qH)) <$> (Adaptive.final c k least weak f.1 s).via Φ.text
  have e : chance Φ x c k least weak (capped k d A) = Γ.chance fun vk => (·, 0) <$> capped k d A vk := by
    unfold chance game Γ
    rw [chance_on, chance_on]
    simp only [play, Adaptive.serve_map, bind_map_left, Nat.zero_le, decide_true, Bool.and_true, id_map']
  have fin (a : Output ρ W) (n : ℕ) (s : State ρ W × Tab Φ.V) : Γ.fin (a, n) s =
      avg (lazy Φ.ν ((Adaptive.final c k least weak a s.1).via Φ.text) s.2) fun b => indB (b && decide (n ≤ k.qH)) := by
    simp only [Game.fin, Γ, Game.on, raise_lower]
    rw [lazy_map, map_true]
  have pos : 0 ≤ Γ.chance fun vk => (·, 0) <$> capped k d A vk := ENNReal.toReal_nonneg
  show Γ.chance _ ≤ _
  rw [e, ← ENNReal.ofReal_le_ofReal_iff pos, valued, valued]
  refine avg_le_avg fun y _ => Roster.Core.val_cut (p := Sum.isLeft) (N := k.qH) d ?_ ?_ (A y.1.1) 0 _ (Nat.zero_le _)
  · intro a n (s : State ρ W × Tab Φ.V) e
    refine (fin a n s).trans (le_antisymm ((avg_le_avg fun b _ => ?_).trans (avg_const _ 0).le) bot_le)
    simp [indB, e.not_ge]
  · intro a n (s : State ρ W × Tab Φ.V)
    refine (fin a n s).le.trans ((avg_le_avg fun b _ => ?_).trans (fin a 0 s).ge)
    cases b <;> cases decide (n ≤ k.qH) <;> simp [indB]
theorem claims_of (H : Reasons.Each fun o A v => Pos v ∧ v.Bounds o A) : Claims :=
  have B := bound_of H
  have C : Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q :=
    each_mono (by rintro I Q α R o A _ ⟨q, rfl, c⟩; exact ⟨pos_counted q, (Pass.meets _ _ _ _ _).1 A q c⟩) B
  ⟨guessed, factor, parties, costs, ⟨B, C,
    each_mono (by rintro I Q α R o _ _ ⟨F, q, d, h, rfl, rfl, c⟩; exact ⟨pos_quantum q d h, (Pass.meets _ _ _ _ _).2 F q d h c⟩) B⟩,
    fun ρ hρ W => (C ρ hρ W).imp fun V b m x k least weak y N A d C' ld om oy ox u f n => (printed_le V.face x ρ.t k least weak d A).trans
      (b m x k least weak y _ N (capped k d A) C' ld om oy ox u f ⟨k.qH, rfl, fun _ => cut_calls _ _ _ _⟩ fun i => cut_keeps _ _ _ (n i)),
    hosts, lifts, forgets, stronger, met⟩
end Rime.Reasons.Adaptive
