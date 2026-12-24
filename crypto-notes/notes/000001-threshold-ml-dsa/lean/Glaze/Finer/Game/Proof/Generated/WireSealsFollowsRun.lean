import Glaze.Finer.Game.Proof.Generated.WireSealsFollowsDefs
-- A copy of `Glaze.Game.Proof.Generated.WireSealsFollowsRun` for cells of 11 bits and more signers.
/-! # The desk follows the game, from the claims for single steps -/
noncomputable section
namespace Glaze.Game.Generated.Seal.Follow
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Plant.Order WireService
open scoped ENNReal
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} (C : Finset (Party Γ.ρ)) {test : Pair → Prop} (n : Numbers) (Qr : ℕ) (z : Stock π R₀)
  (i : Party Γ.ρ) (run : ℕ) {α : Type}

/-! ## The host at level 0 is one table -/
def join (t : Tabs Γ) : Tab (Hashes₆ Γ) | .inl y => t.five y | .inr y => t.six y
theorem join_six (t : Tabs Γ) (y : Ora₆ Γ.ρ) (v) : join { t with six := update t.six y v } = update (join t) (.inr y) v := by
  funext x; rcases x with x | x
  · rw [update_of_ne (by simp)]; rfl
  · by_cases q : x = y
    · subst q; rw [update_self]; exact update_self x v t.six
    · rw [update_of_ne (by simpa using q)]; exact update_of_ne q v t.six
theorem join_five [DecidableEq (Hash₅ Γ)] [DecidableEq (Hash₆ Γ)] (t : Tabs Γ) (y : Hash₅ Γ) (v) : join { t with five := update t.five y v } = update (join t) (.inl y) v := by
  funext x; rcases x with x | x
  · by_cases q : x = y
    · subst q; rw [update_self]; exact update_self x v t.five
    · rw [update_of_ne (by simpa using q)]; exact update_of_ne q v t.five
  · rw [update_of_ne (by simp)]; rfl
theorem read_join (t : Tabs Γ) (y : Ora₆ Γ.ρ) : (t.read y).map (fun r => (r.1, join r.2)) = lawWith (ro laws₆) (six y) (join t) := by
  rw [six, lawWith_call, Tabs.read, PMF.map_comp]
  rcases e : t.six y with _ | v
  · rw [ro_none _ e, ro_none laws₆ (z := .inr y) e, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (join_six t y (some v)))
  · rw [ro_some _ e, ro_some laws₆ (z := .inr y) e, PMF.pure_map]; rfl
theorem low_join (y : Chan Γ) (t : Tabs Γ) : (low C 0 z y t).map (fun r => (r.1, join r.2)) = lawWith (ro laws₆) (tr C z y) (join t) := by
  have key (x s) (t : Tabs Γ) : (t.keyAt C 0 z x s).map (fun r => (r.1, join r.2)) = lawWith (ro laws₆) (keyOf C z x s) (join t) := by
    exact (congrArg _ (if_neg (by simp))).trans (read_join t (point C z x s))
  rcases y with y | y | ⟨x, s⟩ | ⟨x, j⟩
  · rw [low, tr, lawWith_call, PMF.map_comp]
    rcases e : t.five y with _ | v
    · rw [ro_none _ e, ro_none laws₆ (z := .inl y) e, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (@join_five _ (fun _ _ => propDecidable _) (fun _ _ => propDecidable _) t y (some v)))
    · rw [ro_some _ e, ro_some laws₆ (z := .inl y) e, PMF.pure_map]; rfl
  · exact read_join t y
  · simp only [low, tr]; split_ifs; exacts [PMF.pure_map .., key ..]
  · have e (t' : Tabs Γ) (h : join t' = join t) {f : B32 → On₆ Γ j.Ans}
        (u : ∀ κ (t : Tabs Γ), (t.under κ x j).map (fun r => (r.1, join r.2)) = lawWith (ro laws₆) (f κ) (join t)) :
        ((t'.keyAt C 0 z x 0).bind fun r => r.2.under r.1 x j).map (fun r => (r.1, join r.2)) = lawWith (ro laws₆) (keyOf C z x 0 >>= f) (join t) := by
      rw [lawWith_seq, ← h, ← key, PMF.map_bind, PMF.bind_map]; exact congrArg _ (funext fun r => u r.1 r.2)
    by_cases m : x.2.1 ∈ C ∨ x.2.2 ∈ C
    · cases j <;> simp only [low, tr, if_pos m] <;> exact PMF.pure_map ..
    · have (t' : Tabs Γ) (c : Prop) [Decidable c] : join (if c then { t with names := insert x t.names } else t) = join t := by split_ifs <;> rfl
      cases j <;> simp only [low, tr, if_neg m] <;> rw [if_neg (by simp)]
      · exact e _ (this t _) fun κ t => read_join t (.mask κ x.1 x.2.1 x.2.2)
      · exact e _ (this t _) fun κ t => read_join t (.pad κ _)
theorem value_eq (D : OnChan Γ Prop) : mean (lawWith (low C 0 z) D {}) (fun r => ind r.1) = ev laws₆ (D.via (tr C z)) (fun _ => none) fun a _ => ind a := by
  have e : join ({} : Tabs Γ) = fun _ => none := funext fun x => by cases x <;> rfl
  rw [ev, lawWith_via, ← e, ← lawWith_abs join (low_join C z), mean_map]

/-! ## One move -/
def Along (g : Real π test) (d : Desk π test) : Prop := g.log = d.log ∧ Tied C z g.state g.register g.signed d
variable {C z}
theorem Tied.seen {st g b} {d : Desk π test} (h : Tied C z st g b d) (s) : Tied C z st g b { d with seen := s } :=
  ⟨h.state, h.count, h.keys, h.fixed, h.live, h.coins, h.signed, fun i hi run r hr y hy =>
    let w := h.wires i hi run r hr y hy; ⟨w.mixed, w.sent, w.sealed, w.got, w.kept⟩⟩
theorem Tied.log {st g b} {d : Desk π test} (h : Tied C z st g b d) (s) : Tied C z st g b { d with log := s } :=
  ⟨h.state, h.count, h.keys, h.fixed, h.live, h.coins, h.signed, fun i hi run r hr y hy =>
    let w := h.wires i hi run r hr y hy; ⟨w.mixed, w.sent, w.sealed, w.got, w.kept⟩⟩
theorem move (step : Step (test := test) C n Qr z fun _ _ _ _ => True) (x : Move (scheme₆ π test)) {g d} (T) (s : Sane C z d) (c : ¬ d.clash) (h : Along C z g d) :
    Sim laws₆ T (fun a r => a.1 = r.1 ∧ (r.2.clash ∨ Along C z a.2 r.2)) (really C test n Qr z x g) ((desk C n Qr 0 z x d).via (tr C z)) := by
  rcases x with (y | y) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · rw [really, desk, via_map, via_ask C z (.hash y)]; exact Sim.both_map _ fun _ => ⟨rfl, .inr h⟩
  · cases y with
    | link v a b lo hi => rw [really, desk, via_map, via_ask C z (.pub (.link v a b lo hi))]; exacts [Sim.both_map _ fun _ => ⟨rfl, .inr h⟩, nofun]
    | pad κ U => rw [really, desk, via_map, via_ask C z (.pub (.pad κ U))]; exacts [Sim.both_map _ fun _ => ⟨rfl, .inr h⟩, nofun]
    | mask κ v a b =>
      simp only [really, desk]
      generalize (if _ ∈ C then _ else _ : Party Γ.ρ × Party Γ.ρ) = p
      split <;> rw [via_bind] <;> refine Sim.skip _ fun κ' _ _ => ?_ <;> rw [if_neg (by simp), via_map, via_ask C z (.pub (.mask κ v a b))] <;>
        exact Sim.both_map _ fun _ => ⟨rfl, .inr ⟨h.1, h.2.seen _⟩⟩
  · simp only [really, desk, h.1]
    split_ifs with a
    · rw [via_map, wired_eq C z i run a.1]
      exact Sim.map ((step _ _ _ d i run x T trivial s c a h.2).mono fun _ _ ⟨e, k⟩ => ⟨congrArg some e, k.imp id fun k => ⟨by simp only [e], k.log _⟩⟩)
    · exact Sim.pure ⟨rfl, .inr h⟩
  · exact Sim.pure ⟨rfl, .inr h⟩
  · simp only [really, desk]
    split_ifs with a
    · have t := h.2
      have reg (g' g'' : Register π) (k : g'.keys = g''.keys) (f : g'.fixed = g''.fixed) (l : g'.live = g''.live) (o : g'.coins = g.register.coins) :
          Along C z { g with register := g' } { d with register := g'' } := ⟨h.1, t.state, t.count, k, f, l, o.trans t.coins, t.signed, fun i hi run r hr y hy =>
        let w := t.wires i hi run r hr y hy; ⟨w.mixed, w.sent, w.sealed, w.got, w.kept⟩⟩
      cases x with
      | enrol vk ek =>
        refine Sim.pure ⟨rfl, .inr ?_⟩
        by_cases f : d.register.fixed
        · simp only [t.fixed, f, if_true]; exact h
        · simp only [t.fixed, f, if_false]
          cases c; exacts [h, reg _ _ (by simp [t.keys]) rfl t.live rfl]
      | describe => exact Sim.pure ⟨congrArg some t.keys, .inr (reg _ _ t.keys (by simp [t.fixed]) t.live rfl)⟩
      | live y =>
        refine Sim.pure ⟨rfl, .inr ?_⟩
        have : ¬ ∃ i ∈ c, i ∉ C := fun ⟨i, m, n⟩ => n (a i m)
        simp only [this, if_false]; exact h
      | coins y w =>
        simp only [register, t.live]
        split_ifs with l
        · simp only [Desk.ideal, board, if_pos (s.live y l), via_map, via_sample, Functor.map_map, t.coins]
          exact Sim.both_map _ fun r => ⟨rfl, .inr ⟨h.1, t.state, t.count, t.keys, t.fixed, rfl, rfl, t.signed, fun i hi run r hr y hy =>
            let w := t.wires i hi run r hr y hy; ⟨w.mixed, w.sent, w.sealed, w.got, w.kept⟩⟩⟩
        · simp only [via_map, via_sample, Functor.map_map]
          exact Sim.both_map _ fun r => ⟨rfl, .inr h⟩
    · exact Sim.pure ⟨rfl, .inr h⟩

/-! ## The run -/
variable (C) (R : ℕ)
def endReal (r : Claimed π × Real π test) : On₆ Γ Prop := do
  pure ((← accepts (fun b => call (R := Hashes₆ Γ) (.inl (.inl (.inl b)))) 55 r.1.1.k.pk r.1.2.2.1 r.1.2.2.2) ∧
    (∀ l ∉ C, (l, π.text (l, .inr r.1.1)) ∈ r.2.signed) ∧ Fresh test R (unsigned r.2.log) r.1.1 r.1.2.2.1)
def endDesk (r : Claimed π × Desk π test) : On₆ Γ Prop := do
  pure (((← accepts (fun b => call (R := Hashes₆ Γ) (.inl (.inl (.inl b)))) 55 r.1.1.k.pk r.1.2.2.1 r.1.2.2.2) ∧
    (∀ l ∉ C, .inr r.1.1 ∈ r.2.board.signed l) ∧ Fresh test R (unsigned r.2.log) r.1.1 r.1.2.2.1) ∨ r.2.clash)
variable {C}
theorem whole (keeps : Keeps) (step : Step (test := test) C n Qr z fun _ _ _ _ => True) (p : Prog (Move (scheme₆ π test)) Move.Reply (Claimed π)) {g d} (T)
    (s : Sane C z d) (h : d.clash ∨ Along C z g d) : ev laws₆ (p.serve (really C test n Qr z) g >>= endReal C R) T (fun a _ => ind a) ≤
      ev laws₆ ((p.serve (desk C n Qr 0 z) d).via (tr C z) >>= endDesk C R) T fun a _ => ind a := by
  induction p generalizing g d T with
  | ret a =>
    refine (Sim.both_map (S := fun a b => a → b) _ fun ok w => ?_) _ _ (fun _ => Steady.const _) fun _ _ _ => ind_mono
    exact h.elim .inr fun h => .inl ⟨w.1, fun l hl => (h.2.signed l hl _).1 (w.2.1 l hl), h.1 ▸ w.2.2⟩
  | draw l k ih => exact (ev_draw ..).trans_le ((mean_mono _ fun b _ => ih b T s h).trans_eq (ev_draw ..).symm)
  | ask x k ih =>
    by_cases c : d.clash
    · refine (mean_ind_le_one _ _).trans (le_of_eq ?_)
      have l : Leaves (fun a : Prop => a) (((Prog.ask x k).serve (desk C n Qr 0 z) d).via (tr C z) >>= endDesk C R) :=
        lv_bind (lv_via (serve_clash C n Qr 0 z _ c) _) fun r c => lv_seq _ fun _ => .inr c
      exact ((mean_congr _ fun r hr => ind_pos (lawWith_leaves l T r hr)).trans (mean_const _ 1)).symm
    · rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, via_bind, bind_assoc, bind_assoc, ev_seq, ev_seq]
      refine ((move n Qr step x T s c (h.resolve_left c)).right (lv_via ((keeps Γ π test R₀ C n Qr z).2 x d s) _)) _ _
        (fun a => Steady.run (fun _ => Steady.const _) _) fun a b T ⟨⟨e, h⟩, s⟩ => ?_
      rw [← e]; exact ih a.1 T s h
theorem run_rekey (A : Adversary (scheme₆ π test) (Claimed π)) (k f u) : Seal.run C n Qr R A k (rekey z u) f = Seal.run C n Qr R A k z f := rfl

theorem follows_of_steps (keeps : Keeps) (h₁ : StepOne) (h₂ : StepTwo) (h₃ : StepThree) (h₄ : StepLater) (h₅ : StepOther) : Follows :=
  fun Γ π test C n Qr R R₀ A _ _ => mean_mono _ fun z _ => mean_mono _ fun u _ => by
  rw [← run_rekey n Qr R A 0 _ u, value_eq]
  generalize rekey z u = z
  have step : Step (test := test) C n Qr z fun _ _ _ _ => True := fun st g b d i run x T _ => by
    rcases x with t | ⟨es, sigs⟩ | sigs | ⟨a, y⟩
    · by_cases e : ∃ c a, t = .keygen c a
      · obtain ⟨c, a, rfl⟩ := e; exact h₁ Γ π R₀ C test n Qr z st g b d i run _ T ⟨c, a, rfl⟩
      · exact h₅ Γ π R₀ C test n Qr z st g b d i run _ T (.inl ⟨t, rfl, fun c a q => e ⟨c, a, q⟩⟩)
    · rcases e : d.view (i, run) with _ | ⟨_ | ⟨v, _ | ⟨v', t⟩⟩, o⟩
      · exact h₄ Γ π R₀ C test n Qr z st g b d i run _ T ⟨es, sigs, rfl, fun t o q => by rw [e] at q; cases q⟩
      · exact h₂ Γ π R₀ C test n Qr z st g b d i run _ T ⟨es, sigs, o, rfl, e⟩
      · exact h₃ Γ π R₀ C test n Qr z st g b d i run _ T ⟨es, sigs, _, o, rfl, e, rfl⟩
      · exact h₄ Γ π R₀ C test n Qr z st g b d i run _ T ⟨es, sigs, rfl, fun t o q => by rw [e] at q; cases q; simp⟩
    · exact h₅ Γ π R₀ C test n Qr z st g b d i run _ T (.inr (.inr ⟨sigs, rfl⟩))
    · exact h₅ Γ π R₀ C test n Qr z st g b d i run _ T (.inr (.inl ⟨a, y, rfl⟩))
  refine (whole n Qr R keeps step (A (given₆ C test z)) (fun _ => none) (keeps Γ π test R₀ C n Qr z).1 (.inr ⟨rfl,
    fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, fun _ _ _ => by simp [start, Desk.board], fun _ _ _ _ hr => by cases hr⟩)).trans_eq ?_
  congr 1
  rw [Seal.run, via_bind]
  refine bind_congr fun r => ?_
  simp only [via_bind, via_accepts', via_pure, endDesk, if_true]; rfl

end Glaze.Game.Generated.Seal.Follow
