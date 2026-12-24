import Graupel.Proof.IdealKeygen.Resharing.Capsules
import Graupel.Proof.Strong.Release.Solvers
import Graupel.Reshare.Strong.Proof.Front
open Common.Hop Graupel.Proof
/-! # Graupel across resharing after the ideal key generation, by points: the calls of the caller of the key stores -/
noncomputable section
namespace Graupel.Reshare.Strong.Generated
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Layer Sends onBelow)
open Graupel.Proof.Whole (Pays sided costs_call costs_map costs_via costs_add costs_serve costs_right)
open Graupel.Proof.Solver (oracles messages)
open Graupel.Reshare.AfterKeygen (isOracle playing picking price price_le Pairs Seated)
open Graupel.Reshare.Keys (calls_aside)
open Graupel.Key (leaves_served)
open Graupel.Proof.Text (leaves_then leaves_via)
open Graupel.Tamper.Release (Opens)

/-! ## Layers whose last step pays for each step that came before -/
section
variable {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {L : Layer I R α I' R' α'}
  {L' : Layer I' R' α' I'' R'' α''} {w : Q → ℕ} {w' : Q' → ℕ} {w'' : Q'' → ℕ} {e a b c a' b' : ℕ} {φ : L.σ → ℕ}
/-- The form of Pays in which the last step costs c more for each unit of φ, which starts at 0 and grows by 1 at most. -/
structure Metered (L : Layer I R α I' R' α') (w' : Q' → ℕ) (e : ℕ) (w : Q → ℕ) (a b c : ℕ) (φ : L.σ → ℕ) : Prop where
  first : ∀ i, Whole.Costs (sided w' e) (L.first i) a ∧ Leaves (fun y => φ y.2 = 0) (L.first i)
  host : ∀ x s, Whole.Costs (sided w' e) (L.host x s) (w x) ∧ Leaves (fun y => φ y.2 ≤ φ s + 1) (L.host x s)
  last : ∀ y s, Whole.Costs (sided w' e) (L.last y s) (b + c * φ s)
theorem Metered.comp (h : Metered L w' e w a b c φ) (h' : Pays L' w'' e w' a' b') :
    Metered (L.comp L') w'' e w (a' + a) (b + b') c fun s => φ s.1 := by
  have inner : ∀ y t, Whole.Costs (sided w'' e) (L'.inner L.V y t) (sided w' e y) := by
    rintro (x | z) t; exacts [costs_right (h'.host x t), ⟨le_rfl, fun _ => trivial⟩]
  exact ⟨fun i => ⟨costs_add (costs_right (h'.first i)) fun y => costs_map (costs_serve inner (h.first _).1 _),
      leaves_bind (leaves_true _) fun y _ => leaves_then (leaves_served _ (h.first _).2 _) fun _ => id⟩,
    fun x s => ⟨costs_map (costs_serve inner (h.host x _).1 _), leaves_then (leaves_served _ (h.host x _).2 _) fun _ => id⟩,
    fun y s => (costs_add (costs_serve inner (h.last y _) _) fun r => costs_right (h'.last ..)).mono (by omega)⟩
theorem Metered.pays (h : Metered L w' e w a b 0 φ) : Pays L w' e w a b :=
  ⟨fun i => (h.first i).1, fun x s => (h.host x s).1, fun y s => (h.last y s).mono (by omega)⟩
theorem Metered.budget (h : Metered L w' e w a b c φ) {o : Q → Bool} {m : Q' ⊕ L.Z → Bool} {k M n : ℕ} (each : ∀ x, ¬ o x → w x ≤ k)
    (mark : ∀ y, (m y).toNat ≤ sided w' e y) (l : a + (k + c) * M + b ≤ n) :
    L.Budget o m (fun s j => (k + c) * j + c * φ s + b) M n :=
  ⟨fun i => Graupel.Out.Mu.spends_more ((h.first i).1.calls mark) (h.first i).2 (by omega) fun y j u v => by rw [u]; omega,
    fun x s j hx => Graupel.Out.Mu.spends_more (((h.host x s).1.mono (each x hx)).calls mark) (h.host x s).2
      (by rw [Nat.mul_succ]; omega) fun y i u v => by
        have := Nat.mul_le_mul_left c u
        rw [Nat.mul_succ] at this
        rw [Nat.mul_succ] at v; omega,
    fun y s j => Law.calls_mono ((h.last y s).calls mark) (by omega)⟩
end
variable {E : Evaluator} {L : Line} {kem : Kem} {β : Type} {b d e : ℕ} (F : Prims E L kem.CT) (C : Finset (Seat L))
attribute [local irreducible] rings AfterKeygen.dealing Tamper.Short

/-! ## The players -/
theorem calls_verdict (P f g l) : Law.Calls (fun _ => true) (verdict F P f g l) (4 + 8960 * Out.steps F g.log) :=
  Law.calls_map.2 (calls_beyond (j := 1) l g.log (fun _ _ _ _ => le_rfl) f)
theorem players_grow (x) (p : Players F) :
    Leaves (fun r => Out.steps F r.2.log ≤ Out.steps F p.log + 1) ((players F C fun _ _ => pure ()).host x p) := by
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact leaves_map _ fun _ => Nat.le_succ _
  · by_cases ok : Allowed F p.log i r x
    · exact (congrArg (Leaves _) (if_pos ok)).mpr (leaves_map _ fun _ => (List.countP_cons_of_pos rfl).le)
    · exact (congrArg (Leaves _) (if_neg ok)).mpr (Nat.le_succ _)
  · exact Nat.le_succ _
  · exact x.elim
theorem steps_start (pub) : Out.steps F ⟨pub, C.toList.map .corrupt⟩ = 0 :=
  List.countP_eq_zero.2 fun e m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; nofun
theorem metered_playing : Metered (playing F C (fun g => verdict (F.naming g) (Apart (F.naming g))) false)
    (Sum.elim (·.2.rate b e) fun _ => 0) d (price F d b e) (d * 3) (d * 4) (d * 8960) fun s => Out.steps _ s.2.2.2.2.1.log := by
  have p := AfterKeygen.pays_playing F C (fin := fun _ _ _ _ => pure false) (lost := false) (b := b) (e := e) (d := d)
    fun _ _ _ _ => trivial
  refine ⟨fun i => ⟨p.first i, ?_⟩, fun x s => ⟨?_, ?_⟩, fun f s => ?_⟩
  · refine leaves_then (leaves_then (leaves_then (P := fun y => Out.steps _ y.2.2.2.1.log = 0) (leaves_via ?_ _)
      fun _ => id) fun _ => id) fun _ => id
    exact leaves_map _ fun _ => steps_start ..
  · have := p.host x s
    rcases x with (x | c) | c <;> exact this
  · obtain ⟨t, u, g, s⟩ := s
    rcases x with (x | c) | c
    · simp only [playing, IdealKeygen.drawn, Tamper.late]
      split_ifs
      any_goals exact Nat.le_succ _
      refine leaves_then (leaves_then (leaves_via (leaves_then (P := fun r => Out.steps _ r.2.2.1.log ≤
        Out.steps _ s.2.1.log + 1) ?_ fun _ => id) _) fun _ => id) fun _ => id
      rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
      exacts [leaves_then (players_grow (F.naming g) C (.oracle z) _) fun _ => id, leaves_then (players_grow (F.naming g) C (.step i r x) _) fun _ => id,
        leaves_then (players_grow (F.naming g) C (.corrupt i) _) fun _ => id, x.elim]
    · simp only [playing, IdealKeygen.drawn, Tamper.late]
      split_ifs
      any_goals exact Nat.le_succ _
      exact fun _ => (steps_start ..).trans_le (Nat.zero_le _)
    · cases t; exacts [Nat.le_succ _, fun _ => Nat.le_succ _]
  · obtain ⟨t, _ | u, g, s⟩ := s
    · trivial
    have := costs_via (w' := sided (fun x : StoreCall L kem.CT => x.2.rate b e) d) (w := fun _ => d)
      (r := fun z => call (R := Two StoreCall.Ans Oracles.Ans) (Sum.inr z)) (fun z => costs_call _ le_rfl)
      (Whole.costs_of_calls (calls_verdict (F.naming g) (Apart (F.naming g)) f s.2.1 s.2.2) fun _ => (mul_one d).ge)
    rw [mul_add, ← mul_assoc] at this
    exact costs_map (Tamper.costs_widen this)
theorem metered_toStores : Metered (toStores F C Opens) (·.2.rate b e) d (price F d b e) (0 + d * 3) (d * 4 + 0) (d * 8960)
    fun s => Out.steps _ s.1.2.2.2.2.1.log := (metered_playing F C).comp (AfterKeygen.pays_picking F C _)
theorem pays_toStores : Pays (toStores F C Opens) (·.2.rate b e) 0 (price F 0 b e) (0 + 0 * 3) (0 * 4 + 0) :=
  (metered_toStores F C (d := 0)).pays
theorem profile_toStores : (toStores F C Opens).Profile (isOracle F) (fun _ => false) fun _ => 1 :=
  Pass.profile_comp (o' := fun _ => false) (c := fun _ => 1) (c' := id) (AfterKeygen.profile_playing F C) nofun

/-! ## Counts by the cap on requests -/
variable (B : Adversary F)
/-- A measure of the players that each step pays from, and that is at most N at each start, bounds the calls to the stores. -/
theorem caller_calls {w : StoreCall L kem.CT → Bool} (Φ : ∀ F' : Prims E L kem.CT, Players F' → ℕ) {N : ℕ}
    (step : ∀ F' y (p : Players F'), requests p.log ≤ 2 ^ 32 → Law.Spends (onBelow w) ((players F' C fun _ _ => pure ()).host y p) (Φ F' p)
      fun r m => requests r.2.log ≤ 2 ^ 32 ∧ Φ F' r.2 ≤ m)
    (first : ∀ F' ek t x, Φ F' ⟨⟨(t, ek), C.toList.map .corrupt⟩, cores F' ek t x, .first ek t⟩ ≤ N) (x) :
    Law.Calls w (caller F C B x) N := by
  have free {γ : Type} (p : Prog Oracles Oracles.Ans γ) : Law.Calls (onBelow w)
      (p.via fun z => call (Sum.inr z) : Over L kem.CT γ) 0 := calls_via (k := 0) (Out.calls_none _) fun z => calls_call _ (Nat.zero_le _)
  let P (s : Option Bool × Σ g, Seated F g) (j : ℕ) : Prop :=
    s.1.elim (N ≤ j) fun _ => requests s.2.2.2.1.log ≤ 2 ^ 32 ∧ Φ _ s.2.2.2.1 ≤ j
  rw [caller, toStores, composes]
  refine AfterKeygen.picking_calls F C (fun k => calls_aside _ (Law.calls_bind.2 (Law.spends_map.2 (Law.spends_map.2 (Law.spends_map.2
    (Tamper.spends_widen (Law.spends_map.2 (Law.spends_of_calls (k := 0) (calls_via (k := 0) (Out.calls_none _)
      fun z => calls_call _ (Nat.zero_le _)) (Nat.zero_le _) fun y m hm => ?_)))))))) x
  refine Law.calls_bind.2 ((AfterKeygen.spends_kept (P := fun (s : Option Unit × _) j => P s.2 j) ?_ _ _ _
    (show P (none, _) m from hm)).imp fun ⟨f, _, u, g, s⟩ m _ => ?_)
  swap
  · cases u
    exacts [trivial, Law.calls_map.2 (Tamper.calls_widen (Law.calls_mono (free _) (Nat.zero_le _)))]
  rintro ((y | d) | c) ⟨t, u, g, s⟩ j h
  · simp only [playing, IdealKeygen.drawn, Tamper.late]
    split_ifs with _ live
    any_goals exact h
    refine Law.spends_map.2 (Law.spends_map.2 (Tamper.spends_widen (Law.spends_map.2 ?_)))
    cases u with
    | none =>
      rcases y with z | _ | _ | _ <;> simp [Move.isOracle] at live
      exact ⟨Nat.zero_le _, fun _ => h⟩
    | some _ =>
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h.2
      have one (y) := ((step _ y s.2.1 h.1).add i).imp (P' := fun r m => requests r.2.log ≤ 2 ^ 32 ∧ Φ _ r.2 ≤ m)
        fun r m ⟨_, v, e⟩ => ⟨v.1, by omega⟩
      rcases y with z | ⟨i, run, x⟩ | i | ⟨_, x⟩
      exacts [Law.spends_map.2 (one (.oracle z)), Law.spends_map.2 (one (.step i run x)), Law.spends_map.2 (one (.corrupt i)), x.elim]
  · simp only [playing, IdealKeygen.drawn, Tamper.late]
    split_ifs with _ live
    any_goals exact h
    cases u; swap; · exact (live rfl).elim
    exact ⟨Nat.zero_le _, fun _ => ⟨(Keys.requests_start ..).trans_le (Nat.zero_le _), (first ..).trans h⟩⟩
  · cases t
    exacts [h, fun _ _ => h]
open Reshare.Keys in
theorem caller_sends (d : Option (Seat L)) (w : StoreCall L kem.CT → Bool)
    (hw : ∀ i a, (w (i, a)).toNat ≤ (isSendTo (E := E) d (.key a)).toNat) (x) : Law.Calls w (caller F C B x) (perRequest d * 2 ^ 32) :=
  caller_calls F C B (fun _ p => perRequest d * (2 ^ 32 - requests p.log)) (fun F' y p => host_spends F' C .opened d w hw y p)
    (fun _ _ _ _ => Nat.mul_le_mul_left _ (Nat.sub_le ..)) x
open Reshare.Keys in
theorem caller_keeps (x) : Law.Calls keepCall (caller F C B x) (2 ^ 32) :=
  caller_calls F C B (fun _ p => 2 ^ 32 - requests p.log + ∑ s, pending (p.core s)) (fun F' y p => host_keeps F' C .opened y p)
    (fun F' ek t x => by
      have none : ∑ s, pending (cores F' ek t x s) = 0 := sum_eq_zero fun s _ => if_neg fun ⟨_, _, z⟩ => z rfl
      exact (congrArg _ none).trans_le (Nat.sub_le ..)) x
end Graupel.Reshare.Strong.Generated
