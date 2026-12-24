import Glaze.Finer.Game.Proof.Generated.WireRunsLate
-- A copy of `Glaze.Game.Proof.Generated.WireRuns` for cells of 11 bits and more signers.
/-! # Key generation on signatures and a KEM: the honest run -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical Runs
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
namespace WireRuns
variable {Γ : Setting} {π : Suite Γ.ρ} {test : Pair → Prop} {K : Keys π} {R₀ Qa Qs Qr : ℕ} {z : Outer π test} {r : Said₆ π} {α β : Type}

/-! ## Keys that differ -/
/-- A program on the oracles of key generation, among all oracles. -/
def lift (p : Prog (Ora₅ Γ.ρ) Ora₅.Ans α) : Prog (Hash₆ Γ) (Hashes₆ Γ) α := p.via fun z => call (R := Hashes₆ Γ) (.inl (.inr z))
theorem law_lift (p : Prog (Ora₅ Γ.ρ) Ora₅.Ans α) (T : Whole Γ) :
    (lawWith (ro laws₆) (lift p) T).map (fun r => (r.1, five r.2)) = lawWith (ro Ora₅.law) p (five T) := by
  rw [lift, lawWith_via]
  refine lawWith_abs five (fun z T => ?_) p T
  rw [lawWith_call]
  rcases e : five T z with _ | v
  · rw [ro_none _ e, ro_none (z := .inl (.inr z)) (T := T) laws₆ e, PMF.map_comp]
    refine congrArg (PMF.map · z.law) (funext fun v => Prod.ext rfl (funext fun y => ?_))
    dsimp only [comp_apply, five]
    by_cases c : y = z
    · subst c; rw [update_self, update_self]
    · rw [update_of_ne (by simpa using c), update_of_ne c, five]
  · rw [ro_some _ e, ro_some (z := .inl (.inr z)) (T := T) (v := v) laws₆ e, PMF.pure_map]
theorem early_net {M : Model (scheme₆ π test)} (q : Prog (Hash₆ Γ) (Hashes₆ Γ) β) (p : Net₆ π test α) (φ : Config (scheme₆ π test) → ℝ≥0∞)
    (g : Config (scheme₆ π test)) (T : Whole Γ) : mean (lawWith (net M) p (g, T)) (fun r => φ r.2.1) =
      mean (lawWith (ro laws₆) q T) fun b => mean (lawWith (net M) p (g, b.2)) fun r => φ r.2.1 := by
  have e (T) := mean_lawWith_serve (ro laws₆) M.answer p g T fun r => φ r.1.2
  simp only [net, ← e]
  exact Runs.early q _ (fun r : α × Config (scheme₆ π test) => φ r.2) T
/-- **The frame.** The run lies beside a draw of matrix, deal and pair keys, and it ends in a key if and only if all rests pass. -/
theorem frame {a} (sure : K.Sure) (inj : Injective (K.listed · |>.1) ∧ Injective (K.listed · |>.2)) (lt : Γ.ρ.T < Γ.ρ.N) (pos : 0 < R₀)
    (un : Unweighted Γ.Δ) (h : Calm K z) (empty : z.1.log.events = []) (fresh : Fresh (five z.2)) (φ : Prop → ℝ≥0∞) :
    mean (lawWith (net (model₆ π test R₀ Qa Qs Qr)) (relay₆ a) z) (fun r => φ (Done r.2.1)) ≤
      mean (drawing (summed Γ.ρ Γ.ρ.N)) fun y => φ (∀ i, Clear Γ.Δ test y.2.1 i) := by
  rw [relay_eq, mean_lawWith_seq, mean_summed]
  refine mean_le _ fun r hr => ?_
  obtain ⟨e₁, e₂, e₃, e₄, sec, W, κ, x, o, fresh⟩ := four_steps sure inj lt pos h empty fresh r hr
  refine (early_net (lift (Runs.ahead e₁ (fun l => (e₄ l).bytes) x)) _ (fun g => φ (Done g)) r.2.1 r.2.2).trans_le ?_
  rw [← law_ahead (v := e₁) (c := fun l => (e₄ l).bytes) (x := x) fun z k => fresh z (by cases z <;> simp [rank] at k <;> trivial),
    ← law_lift, mean_map]
  refine mean_mono _ fun b hb => ?_
  have holds := holds_ahead (v := e₁) (c := fun l => (e₄ l).bytes) (x := x) (T := five r.2.2) (b.1, five b.2)
    (by rw [← law_lift]; exact (PMF.mem_support_map_iff ..).2 ⟨b, hb, rfl⟩)
  have o' : Opened K e₁ e₂ e₃ e₄ sec W κ x r.1 (r.2.1, b.2) :=
    ⟨⟨⟨o.stage.honest, o.stage.keys, o.stage.live, o.stage.secret⟩, o.stage.said, o.stage.valid, o.stage.run, o.stage.wire⟩, o.linked, o.seeds,
      fun i => five_keeps (keeps_run _ b hb) _ _ (o.coins i)⟩
  exact via_later sure lt un o' holds _ _ fun ψ r c => (congrArg φ (propext c)).le

/-! ## Keys that clash -/
/-- No party has a run, and none signed. -/
structure Idle (K : Keys π) (r : Said₆ π) (z : Outer π test) : Prop extends Calm K z where
  run : ∀ i, ((z.1.state i).2.1.1 0).1 = none
  sig : ∀ i, (r i).2 = none
theorem idle_relayed (clash : ¬ (Injective (K.listed · |>.1) ∧ Injective (K.listed · |>.2))) (pos : 0 < R₀) (h : Calm K z)
    (empty : z.1.log.events = []) (run : ∀ i, ((z.1.state i).2.1.1 0).1 = none) (n : ℕ) :
    Sat (net (model₆ π test R₀ Qa Qs Qr)) (relayed₆ n) z (Idle K) := by
  induction n with
  | zero =>
    refine (round (Adds fun _ => True) .refl (fun _ _ _ => .trans) (fun _ o s _ => (s.1.1 0).1 = none ∧ o.2 = none) h.honest (lets_keygen pos empty)
      still_keygen (fun _ _ _ _ _ _ => id) fun i bad w _ g => ?_).mono fun _ _ c => ⟨h.next c.1, fun i => (c.2 i).1, fun i => (c.2 i).2⟩
    rw [wired_keygen]
    refine (sat_describe (n := fun _ => True)).bind ?_
    rintro _ w' ⟨rfl, g'⟩
    rw [g.keys, h.keys, if_neg clash]
    exact sat_pure.2 ⟨g', run i, rfl⟩
  | succ n ih =>
    refine ih.bind fun r y h => (round (Adds fun _ => True) .refl (fun _ _ _ => .trans) (fun _ o s _ => (s.1.1 0).1 = none ∧ o.2 = none) h.honest
      (fun _ => lets_next) (fun _ _ _ _ _ _ _ => lets_next) (fun _ _ _ _ _ _ => id) fun i bad w _ g => ?_).mono
      fun _ _ c => ⟨h.toCalm.next c.1, fun i => (c.2 i).1, fun i => (c.2 i).2⟩
    rw [wired_next, h.secret, if_neg (by simp [h.run])]
    refine (sat_describe (n := fun _ => True)).bind ?_
    rintro _ w' ⟨rfl, g'⟩
    rw [pure_bind, g.keys, h.keys]
    refine (sat_inner (n := fun _ => True) (P := fun r _ => (r.1.2.1 0).1 = none ∧ r.2.sig = none) (only_fine _)
      (sat_turn (P := fun _ r _ u => r.1 = none ∧ u.1.sig = none) ?_)).bind fun a _ c => sat_map.2 ?_
    · rw [h.run]
      exact sat_pure.2 ⟨rfl, rfl⟩
    · rw [if_neg (by simp [c.1.1])]
      exact sat_pure.2 ⟨g'.trans c.2.1, c.1⟩
theorem sat_clash {a} (clash : ¬ (Injective (K.listed · |>.1) ∧ Injective (K.listed · |>.2))) (lt : Γ.ρ.T < Γ.ρ.N) (pos : 0 < R₀) (h : Calm K z)
    (empty : z.1.log.events = []) (run : ∀ i, ((z.1.state i).2.1.1 0).1 = none) :
    Sat (net (model₆ π test R₀ Qa Qs Qr)) (relay₆ a) z fun _ y => ¬ Done y.1 :=
  (idle_relayed clash pos h empty run 7).bind fun _ _ c => (last_fails c.toCalm (c.sig ⟨0, by omega⟩)).bind fun _ _ e =>
    sat_pure.2 fun ⟨_, _, _, _, c, _⟩ => by simp [e] at c

/-! ## The set-up -/
theorem closed_bind (p : Prog Empty Nil α) (f : α → Prog Empty Nil β) :
    Env.closed.law (p >>= f) = (Env.closed.law p).bind fun a => Env.closed.law (f a) := by
  simp only [Env.closed, Env.law_fixed]
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed _ (f a)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact x.elim
theorem each_closed {Q : Type} {R : Q → Type} {n} (p : Prog Empty Nil α) : (each n fun _ => closed p : Prog Q R _) = closed (each n fun _ => p) :=
  (Common.via_each ..).symm
theorem mean_closed_seq {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Empty Nil α) (f : α → Prog Q R β) (s φ) :
    mean (lawWith h (closed p >>= f) s) φ = mean (Env.closed.law p) fun a => mean (lawWith h (f a) s) φ := by
  rw [mean_lawWith_seq, lawWith_closed, mean_map]
theorem each_support {n} {p : Prog Empty Nil α} {v} (m : v ∈ (Env.closed.law (each n fun _ => p)).support) (i) : v i ∈ (Env.closed.law p).support :=
  (sat_each (h := fun x : Empty => (x.elim : Unit → PMF (Nil x × Unit))) (s := ()) (f := fun _ => closed p) (fun _ => True) (fun _ b _ => b ∈ (Env.closed.law p).support)
    (fun _ _ _ => sat_closed fun _ m => ⟨trivial, m, fun _ _ _ => id⟩) trivial (v, ())
    (by rw [each_closed, lawWith_closed]; exact (PMF.mem_support_map_iff ..).2 ⟨v, m, rfl⟩)).2 i
theorem sure_keys (sure : π.Sure) (id : ∀ i, K.id i ∈ (Env.closed.law π.sig.keygen).support)
    (kem : ∀ i, K.kem i ∈ (Env.closed.law π.kem.keygen).support) : K.Sure := by
  refine ⟨fun i x s m => ?_, fun i c m => ?_⟩
  · obtain ⟨t, rfl, e⟩ := sure.1 _ (id i) _ s m
    exact e
  · have zero := ((ENNReal.toReal_eq_zero_iff _).1 sure.2).resolve_right (PMF.apply_ne_top _ _)
    rw [← mean_ind_true] at zero
    refine not_not.1 ((mean_ind_eq_zero _ fun a => a).1 zero _ ?_)
    simp only [closed_bind, PMF.mem_support_bind_iff, Env.law_pure, PMF.mem_support_pure_iff]
    exact ⟨_, kem i, c, m, rfl⟩
/-- The state of the game after the set-up. -/
def start (test : Pair → Prop) (K : Keys π) : Outer π test :=
  (⟨⟨(), []⟩, fun i => (K.secret i, (fun _ => (none, {}), fun _ => none), fun _ => {}, 0), { keys := K.listed }⟩, fun _ => none)
theorem mean_start {a} (sure : K.Sure) (lt : Γ.ρ.T < Γ.ρ.N) (pos : 0 < R₀) (un : Unweighted Γ.Δ) :
    mean (lawWith (net (model₆ π test R₀ Qa Qs Qr)) (relay₆ a) (start test K)) (fun r => ind (Done r.2.1)) =
      ind (Injective (K.listed · |>.1) ∧ Injective (K.listed · |>.2)) * mean (drawing (summed Γ.ρ Γ.ρ.N)) fun y => ind (∀ i, Clear Γ.Δ test y.2.1 i) := by
  have calm : Calm K (start test K) := ⟨fun _ => List.not_mem_nil, rfl, rfl, fun _ => rfl⟩
  by_cases inj : Injective (K.listed · |>.1) ∧ Injective (K.listed · |>.2)
  · rw [ind_pos inj, one_mul]
    exact le_antisymm (frame sure inj lt pos un calm rfl (fun _ _ => rfl) ind)
      (le_of_not (frame sure inj lt pos un calm rfl (fun _ _ => rfl) fun b => ind ¬ b))
  · rw [ind_neg inj, zero_mul]
    exact (mean_ind_eq_zero _ _).2 (sat_clash inj lt pos calm rfl fun _ => rfl)
theorem one_sub_clash : 1 - π.clash = (mean (Env.closed.law (each Γ.ρ.N fun _ => π.sig.keygen)) fun id =>
    mean (Env.closed.law (each Γ.ρ.N fun _ => π.kem.keygen)) fun kem => ind (Injective (id · |>.1) ∧ Injective (kem · |>.1))).toReal := by
  have := Env.closed.pr_not (do
    let id ← each Γ.ρ.N fun _ => π.sig.keygen; let kem ← each Γ.ρ.N fun _ => π.kem.keygen
    pure (Injective (id · |>.1) ∧ Injective (kem · |>.1)))
  simp only [map_bind, map_pure] at this
  rw [Suite.clash, this, sub_sub_cancel, Env.Pr, ← mean_ind_true]
  simp only [closed_bind, mean_bind, Env.law_pure, mean_pure]
end WireRuns
open WireRuns

theorem completesWired : CompletesWired := fun Γ π test R₀ Qa Qs Qr _ lt un pos sure => by
  rw [pass_eq un, one_sub_clash, ← ENNReal.toReal_mul, ← mean_mul_const, Env.pr_eq_mean]
  refine congrArg _ ((mean_pure ..).trans ?_)
  simp only [Model.game, Model.play, bind_assoc, pure_bind, each_closed, toList_empty, List.map_nil]
  refine (mean_closed_seq ..).trans (mean_congr _ fun id a => (mean_closed_seq ..).trans ?_)
  rw [← mean_mul_const]
  refine mean_congr _ fun kem b => (mean_lawWith_seq ..).trans ((mean_lawWith_serve ..).trans ?_)
  simp only [mean_lawWith_pure]
  exact mean_start (K := ⟨id, kem⟩) (sure_keys sure (each_support a) (each_support b)) lt pos un

end Glaze.Game.Generated
