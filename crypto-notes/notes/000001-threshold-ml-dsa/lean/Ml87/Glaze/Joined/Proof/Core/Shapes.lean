import Ml87.Glaze.Joined.Proof.Core.Routing
import Ml87.Glaze.Centred.JointTest.Proof.Close
-- A copy of `Glaze.Joined.Proof.Core.Shapes` at the constants of ML-DSA-87.
/-! # The calls that the game and the simulator make, and the attempts that are not closed -/
noncomputable section
namespace Glaze.Game.Joined.Test
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest Core Units
open JointTest.Proof (lawWith_abs_inv only_bind only_each leaves_bind leaves_map lawWith_each pure_maps detach_attempt)
open JointTest.Units (run routed_map)
open Finset hiding image
open scoped ENNReal
variable {T : Test} {good : T.Known → Key → Prop} {F : Figures} (N : Counts)
attribute [local irreducible] picked givenPick Rules.pick
/-- The caps on steered attempts. -/
def caps (F : Figures) (N : Counts) : Caps := ⟨N.a, 1024, F.k / 2 ^ 6900⟩
theorem calls_challenges {Q : Type} {R : Q → Type} {ball : Dig → Prog Q R Out} (h : ∀ c, (ball c).Calls (fun _ => true) 1) (y : Fin 1024 → Out) :
    (challenges ball y).Calls (fun _ => true) 1024 := by
  rw [challenges]; exact Prog.Calls.each (a := 1) fun _ => (h _).map
theorem only_challenges {S : Type} {C : Caps} (y : Fin 1024 → Out) :
    Only C.Fit (challenges (fun ct => call (R := KeyOnly.Ask.Ans) (KeyOnly.Ask.ball (S := S) ct)) y) := by
  rw [challenges]; exact only_each fun _ => ⟨trivial, fun _ => trivial⟩
theorem detach_challenges {S : Type} {C : Caps} (ball) (y : Fin 1024 → Out) (s) :
    lawWith (detach C ball) (challenges (fun ct => call (R := KeyOnly.Ask.Ans) (KeyOnly.Ask.ball (S := S) ct)) y) s = .pure (chals ball y, s) := by
  rw [challenges]; exact lawWith_each fun _ => PMF.pure_bind ..
attribute [local irreducible] challenges List.ofFn
theorem leaves_weaken {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (l : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact l a h
  | draw _ k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
/-- A steered attempt fits the caps. -/
theorem last_fits (meets : T.Meets good F) {κ k} (hk : good κ k) {A i} (hi : i ∈ T.crew A) (tw shift) {m : ℕ} (hm : m < N.a) :
    (caps F N).Allow m ((T.draw κ k A i tw).map fun d => (List.ofFn ((T.rules A).high k.pub (cells (image k.1.2 d.2) + shift)), d)) := by
  refine ⟨hm, fun z hz => ?_, fun w => ?_⟩
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
    refine ⟨?_, ?_⟩
    · show (List.ofFn _).Nodup
      rw [List.nodup_ofFn]; exact high_injective _ _ _
    · show (List.ofFn _).length ≤ 1024
      rw [List.length_ofFn]
  · have a := (meets.flat κ k hk A i hi tw).mean_le fun u => ind (∃ j, (T.rules A).high k.pub (cells u + shift) j = w)
    have b := high_rare (T.rules A) k.pub w
    rw [← inside_shift shift] at b
    rw [mean_map] at a
    rw [← mean_ind_true, mean_map, mean_map]
    simp only [List.mem_ofFn]
    refine a.trans ((mul_le_mul_right b _).trans (le_of_eq ?_))
    show _ = ENNReal.ofReal (F.k / 2 ^ 6900)
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, mul_one_div]
section Shape
variable {σ Q : Type} {R : Q → Type} {G : Type → Type} {pub : Public} {shot : σ → T.Shot} {bare : {α : Type} → α → G α} {start : T.Team → T.Entries → Prog Q R (T.Toss × (ℕ → σ))}
  {go : T.Team → (x : T.Act) → σ → Prog Q R (G (Option x.Ans) × σ)}
/-- A property of programs that holds of each part holds of the dispatch. -/
theorem route_all {P : {α : Type} → Prog Q R α → Prop} (ret : ∀ {α : Type} (a : α), P (pure a)) (map : ∀ {α β : Type} (f : α → β) (p : Prog Q R α), P p → P (f <$> p))
    (first : ∀ A e, P (start A e)) (later : ∀ (p : T.Head) n x z, p.Allows n (shot z) x → P (go p.team x z)) (x s) : P (T.route N pub shot bare start go x s) := by
  obtain _ | _ | ⟨b, n, x⟩ := x <;> rw [route]
  · exact ret _
  · split_ifs
    exacts [map _ _ (first ..), ret _]
  · split
    · exact ret _
    · split_ifs with c
      exacts [map _ _ (later _ _ _ _ c.2.1), ret _]
end Shape
theorem fresh_caps (meets : T.Meets good F) (κ o key) : Fresh (T.signer κ o N key) (caps F N) (good κ) := by
  intro k x s hk
  show Only _ (T.route ..)
  refine route_all N (G := id) (P := fun p => Only (caps F N).Fit p) (fun _ => trivial) (fun _ _ h => only_bind h fun _ => trivial) (fun A e => ?_) (fun p n x z c => ?_) x s
  · exact fun _ _ => trivial
  cases x with
  | last i tw msg shift =>
    rw [act]
    refine only_bind ⟨fun m hm => last_fits N meets hk c.1 tw shift hm, fun _ => trivial⟩ fun r => ?_
    rcases r with _ | ⟨o, d⟩
    · trivial
    · exact only_bind (only_challenges _) fun _ => trivial
  | score i c =>
    rw [act]
    split
    · trivial
    · intro _ _
      show Only _ (ite ..)
      split_ifs
      · exact fun _ _ => trivial
      · trivial
  | release _ => trivial
  | draw _ _ => exact fun _ _ => trivial
theorem calls_round (o k A z shift p) : (T.round o k A z shift p).Calls (fun _ => true) 1024 := by
  unfold Test.round
  exact .sample_bind fun _ => .sample_bind fun _ => .sample_bind fun _ => (calls_challenges (fun _ => .call_one _) _).bind (b := 0) fun _ => trivial
theorem calls_picking (k A) : (T.picking A k).Calls (fun _ => true) 1024 := by
  unfold Test.picking
  exact .sample_bind fun _ => .sample_bind fun _ => (calls_challenges (fun _ => .call_one _) _).bind (b := 0) fun _ => trivial
theorem calls_planning (k A e) : (T.planning k A e).Calls (fun _ => true) (T.size A * 1024) := by
  have (c) (h : (T.picking A k).Calls (fun _ => true) c) : (T.planning k A e).Calls (fun _ => true) (T.size A * c) :=
    (Prog.Calls.each fun _ => h).bind (b := 0) fun _ _ => trivial
  exact this _ (calls_picking k A)
/-- The calls of one step of the simulator. -/
def spent (L : ℕ) : T.Act → ℕ | .last .. => L * 1024 | _ => 0
theorem calls_fake (o L k A x z) : (T.fake o L k A x z).Calls (fun _ => true) (spent L x) := by
  cases x with
  | last i tw msg shift =>
    suffices ∀ c, (∀ p, (firstSome (T.round o k A z.toShot shift p) L).Calls (fun _ => true) c) → (T.fake o L k A (.last i tw msg shift) z).Calls (fun _ => true) c from
      this _ fun p => (calls_round o k A z.toShot shift p).firstSome L
    intro c this
    refine Prog.Calls.bind (a := c) (b := 0) ?_ fun kept => ?_
    · cases z.pick with
      | none => trivial
      | some p => exact this p
    · cases kept with
      | none => exact fun _ => trivial
      | some _ => trivial
  | score => trivial
  | release => trivial
  | draw => exact fun _ => trivial
/-- The call closes an attempt. -/
def closes : T.Act → ℕ | .last .. => 1 | _ => 0
theorem leaves_fake (o L k A x z) : Leaves (fun r => r.1.2.length = closes x ∧ (r.2.closed = none → z.closed = none ∧ closes x = 0)) (T.fake o L k A x z) := by
  cases x with
  | last i tw msg shift => exact leaves_bind _ fun _ => leaves_bind _ fun _ => ⟨rfl, nofun⟩
  | score i c =>
    show (_ ∧ _)
    split_ifs <;> exact ⟨rfl, fun h => ⟨h, rfl⟩⟩
  | release => exact ⟨rfl, fun h => ⟨h, rfl⟩⟩
  | draw => exact fun _ => ⟨rfl, fun h => ⟨h, rfl⟩⟩
theorem light (small : ∀ A, T.size A ≤ N.L) (κ o key) : Light (T.signer κ o N key) (1024 * (N.L + 1) + 1) := by
  refine ⟨fun k x s => ?_, fun k x s => ⟨?_, ?_⟩⟩
  · show Prog.Calls _ (T.route ..) _
    generalize hc : 1024 * (N.L + 1) + 1 = c
    refine route_all N (G := id) (P := fun p => p.Calls (fun _ => true) c) (fun _ => trivial) (fun _ _ h => h.map) (fun A e => ?_) (fun p n x z _ => ?_) x s
    · exact fun _ => trivial
    cases x with
    | last i tw msg shift =>
      rw [act]
      refine Prog.Calls.bind_le (a := 1) (b := 1024) (.call_one _) (fun r => ?_) (by omega)
      rcases r with _ | ⟨o, d⟩
      · trivial
      · exact (calls_challenges (fun _ => .call_one _) _).bind (b := 0) fun _ => trivial
    | score i c =>
      rw [act]
      split
      · trivial
      · exact fun _ => Prog.Calls.ite (fun _ => trivial) trivial
    | release _ => trivial
    | draw _ _ => exact fun _ => trivial
  · rw [show (T.signer κ o N key).sim = T.simulator o N from rfl, simulator]
    generalize hc : 1024 * (N.L + 1) + 1 = c
    refine route_all N (G := Shows) (P := fun p => p.Calls (fun _ => true) c) (fun _ => trivial) (fun _ _ h => h.map) (fun A e => ?_) (fun p n x z _ => ?_) x s
    · exact (calls_planning k A e).mono (by have := small A; omega)
    · exact (calls_fake ..).mono (by cases x <;> simp only [spent] <;> omega)
  · rw [show (T.signer κ o N key).sim = T.simulator o N from rfl, simulator]
    obtain _ | _ | ⟨b, n, x⟩ := x <;> rw [route]
    · exact Nat.zero_le _
    · split_ifs
      exacts [leaves_bind _ fun _ => Nat.zero_le _, Nat.zero_le _]
    · split
      · exact Nat.zero_le _
      · split_ifs
        · exact leaves_map (leaves_weaken (leaves_fake ..) fun r h => h.1.trans_le (by cases x <;> simp [closes]))
        · exact Nat.zero_le _
/-- The set `O` holds each attempt that is not closed. -/
def Pending {σ : Type} (shot : σ → T.Shot) (s : T.Desk σ) (O : Finset (ℕ × ℕ)) : Prop :=
  ∀ b p z n, s.blocks b = some (p, z) → n < T.size p.team → (shot (z n)).closed = none → (b, n) ∈ O
section Pending
variable {σ : Type} {shot : σ → T.Shot} {s : T.Desk σ} {O : Finset (ℕ × ℕ)} (h : Pending shot s O) {b a r : ℕ}
include h
theorem Pending.start (p : T.Head) (z) : Pending shot ⟨update s.blocks b (some (p, z)), a, r⟩ (O ∪ {b} ×ˢ range (T.size p.team)) := fun b' p' z' n e l c => by
  dsimp only at e
  by_cases q : b' = b
  · subst q; rw [update_self] at e; cases e; simp [l]
  · exact mem_union_left _ (h b' p' z' n (by rwa [update_of_ne q] at e) l c)
theorem Pending.act {p z n} (e : s.blocks b = some (p, z)) (x : T.Act) {t : σ} (c : (shot t).closed = none → (shot (z n)).closed = none ∧ closes x = 0) :
    Pending shot ⟨update s.blocks b (some (p.after x, update z n t)), a, r⟩ (if closes x = 0 then O else O.erase (b, n)) := fun b' p' z' n' e' l d => by
  dsimp only at e'
  by_cases q : (b', n') = (b, n)
  · cases q
    rw [update_self] at e'; cases e'
    rw [update_self] at d
    rw [if_pos (c d).2]; exact h b p z n e l (c d).1
  have : (b', n') ∈ O := by
    by_cases q' : b' = b
    · subst q'; rw [update_self] at e'; cases e'
      exact h b' p z n' e l (by rwa [update_of_ne fun u => q (by rw [u])] at d)
    · exact h b' p' z' n' (by rwa [update_of_ne q'] at e') l d
  split_ifs
  exacts [this, mem_erase.2 ⟨q, this⟩]
end Pending
theorem card_start (O : Finset (ℕ × ℕ)) (b K : ℕ) : #(O ∪ {b} ×ˢ range K) ≤ #O + K := (card_union_le ..).trans (by simp)
theorem card_act {O : Finset (ℕ × ℕ)} {b n} {x : T.Act} (h : closes x ≠ 0 → (b, n) ∈ O) : closes x + #(if closes x = 0 then O else O.erase (b, n)) ≤ #O := by
  split_ifs with c
  · omega
  · have := card_erase_add_one (h c)
    have : closes x ≤ 1 := by cases x <;> simp [closes]
    omega
end Glaze.Game.Joined.Test
