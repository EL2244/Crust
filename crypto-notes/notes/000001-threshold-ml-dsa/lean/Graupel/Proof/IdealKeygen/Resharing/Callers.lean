import Graupel.Proof.IdealKeygen.Resharing.Counts
import Graupel.Proof.Resharing.KeyKeeps
import Graupel.Proof.Resharing.NumCosts
open Common.Hop Graupel.Proof
/-! # Graupel across resharing after the ideal key generation: the calls of the layers above the key stores -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Layer onBelow)
open Graupel.Proof.Whole (Pays costs_call costs_map costs_via costs_elim)
open Graupel.Reshare.Keys (calls_aside)
variable {E : Evaluator} {L : Line} {kem : Kem} {α β : Type} {b d e : ℕ} (F : Prims E L kem.CT) (C : Finset (Seat L))
  {fin : ∀ g, Forgery (types L kem.EK) → Players (F.naming g) → List (Release.Entry L) → Prog Oracles Oracles.Ans β} {lost : β}

/-! ## Weights and profiles -/
/-- The weight of a call, for the weight d of an oracle and the weights b and e of calls to the stores. -/
abbrev price (d b e : ℕ) : Call F → ℕ :=
  Sum.elim (Sum.elim (fun x => if x.isOracle then d else max (8960 * d + 14504 * b) (512 * e + d)) fun _ => 0) fun _ => 0
theorem price_le {k : ℕ} (h : max (8960 * d + 14504 * b) (512 * e + d) ≤ k) (x) (hx : ¬ isOracle F x) : price F d b e x ≤ k := by
  rcases x with (x | _) | _
  exacts [(if_neg hx).trans_le h, Nat.zero_le _, Nat.zero_le _]
theorem calls_dealing : Law.Calls (fun _ => true) (dealing L) 3 := fun _ _ _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp,
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩
attribute [local irreducible] dealing Whole.Costs in
theorem pays_recording (h : ∀ g f p l, Law.Calls (fun _ => true) (fin g f p l) 4) : Pays (recording F C fin) (·.2.rate b e) d
    (fun x => if x.isOracle then d else max (8960 * d + 14504 * b) (512 * e + d)) (d * 3) (d * 4) := by
  have p (g) := pays_players (F.naming g) C (fin := fun _ _ => pure ()) (b := b) (e := e) (d := d) fun _ _ => trivial
  exact pays_family F (fun _ => costs_map (costs_via (w := fun _ => d) (fun z => costs_call _ le_rfl)
    (Whole.costs_of_calls calls_dealing fun _ => (mul_one d).ge))) (fun g x s => costs_map ((p g).host x s.2.1))
    fun g f s => costs_via (w := fun _ => d) (fun z => costs_call _ le_rfl) (Whole.costs_of_calls (h g f _ _) fun _ => (mul_one d).ge)
theorem pays_playing (h : ∀ g f p l, Law.Calls (fun _ => true) (fin g f p l) 4) :
    Pays (playing F C fin lost) (Sum.elim (·.2.rate b e) fun _ => 0) d (price F d b e) (d * 3) (d * 4) := by
  have p := pays_recording F C (b := b) (e := e) (d := d) h
  have q : Pays (Tamper.wider (recording F C fin) Pairs) (Sum.elim (·.2.rate b e) fun _ => 0) d _ _ _ :=
    ⟨fun i => Tamper.costs_widen (p.first i), fun x s => Tamper.costs_widen (p.host x s), fun a s => Tamper.costs_widen (p.last a s)⟩
  unfold playing
  refine IdealKeygen.pays_drawn (Tamper.pays_late q fun _ _ => costs_map (costs_call _ le_rfl)) (fun i => costs_map (costs_map (q.first i))) ?_
  exact fun _ _ _ _ _ => trivial
/-- The layer for picked keys passes each call on at most once. -/
theorem pays_picking (w : StoreCall L kem.CT → ℕ) : Pays (picking F C α) w d (Sum.elim w fun _ => 0) 0 0 := by
  refine ⟨fun _ => trivial, fun x p => ?_, fun _ _ => trivial⟩
  rcases x with ⟨s, _ | _ | _ | _ | _ | ⟨_ | _⟩ | ⟨_ | _⟩ | _⟩ | K
  all_goals first
    | exact costs_map (costs_call _ le_rfl) | exact costs_elim (costs_map (costs_call _ le_rfl)) fun _ => trivial | trivial
theorem pays_picked (h : ∀ g f p l, Law.Calls (fun _ => true) (fin g f p l) 4) :
    Pays ((playing F C fin lost).comp (picking F C β)) (·.2.rate b e) d (price F d b e) (0 + d * 3) (d * 4 + 0) :=
  (pays_playing F C h).comp (pays_picking F C _)
theorem pays_toStores : Pays (toStores F C) (·.2.rate b e) d (price F d b e) (0 + d * 3) (d * 4 + 0) :=
  pays_picked F C fun _ _ _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩
theorem profile_playing : (playing F C fin lost).Profile (isOracle F) (fun _ => false) fun _ => 1 := by
  unfold playing
  refine IdealKeygen.profile_drawn (Tamper.profile_late ?_)
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr z), rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem profile_picked {I Q γ : Type} {R : Q → Type} (B : Layer (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) β I R γ) :
    (((playing F C fin lost).comp (picking F C β)).comp B).Profile (isOracle F) (fun _ => false) fun _ => 1 :=
  Pass.profile_comp (o' := fun _ => false) (c := fun _ => 1) (c' := id)
    (Pass.profile_comp (o' := fun _ => false) (c := fun _ => 1) (c' := id) (profile_playing F C) nofun) nofun

/-! ## Counts by the cap on requests -/
theorem spends_kept {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {P : σ → ℕ → Prop} (step : ∀ x t j, P t j → Law.Spends c (h x t) j fun r m => P r.2 m) (p : Prog Q R α) :
    ∀ t j, P t j → Law.Spends c (p.serve h t) j fun r m => P r.2 m := by
  induction p with
  | ret a => exact fun _ _ u => u
  | draw q f ih => exact fun t j u b _ => ih b t j u
  | ask x f ih => exact fun t j u => Law.spends_bind.2 ((step x t j u).imp fun r m v => ih r.1 r.2 m v)
theorem picking_calls {w : StoreCall L kem.CT → Bool} {B} {n : ℕ} (h : ∀ x, Law.Calls (onBelow w) (B x) n) (x) :
    Law.Calls w ((picking F C α).run B x) n := by
  refine calls_aside _ (calls_add (p := (B x).serve (picking F C α).host fun _ => none) (m := 0)
    (Graupel.Out.Mu.calls_serveBy (fun y p => ?_) (h x) _) fun _ => trivial)
  refine ((pays_picking F C (α := α) (d := 0) fun y => (w y).toNat).host y p).mono (m := _) ?_ |>.calls ?_
  · cases y <;> exact le_rfl
  · rintro (_ | _) <;> exact le_rfl
variable (A : Adversary F)
/-- A measure of the players that each step pays from, and that is at most N at each start, bounds the calls to the stores. No
machine runs before the change. -/
theorem caller_calls {w : StoreCall L kem.CT → Bool} (Φ : ∀ F' : Prims E L kem.CT, Players F' → ℕ) {N : ℕ}
    (step : ∀ F' y (p : Players F'), requests p.log ≤ 2 ^ 32 → Law.Spends (onBelow w) ((players F' C fun _ _ => pure ()).host y p) (Φ F' p)
      fun r m => requests r.2.log ≤ 2 ^ 32 ∧ Φ F' r.2 ≤ m)
    (first : ∀ F' ek t x, Φ F' ⟨⟨(t, ek), C.toList.map .corrupt⟩, cores F' ek t x, .first ek t⟩ ≤ N) (x) :
    Law.Calls w (caller F C A x) N := by
  have free {γ : Type} (p : Prog Oracles Oracles.Ans γ) : Law.Calls (onBelow w)
      (p.via fun z => call (Sum.inr z) : Over L kem.CT γ) 0 := calls_via (k := 0) (Out.calls_none _) fun z => calls_call _ (Nat.zero_le _)
  let P (s : Option Bool × Σ g, Seated F g) (j : ℕ) : Prop :=
    s.1.elim (N ≤ j) fun _ => requests s.2.2.2.1.log ≤ 2 ^ 32 ∧ Φ _ s.2.2.2.1 ≤ j
  rw [caller, toStores, composes]
  refine picking_calls F C (fun k => calls_aside _ (Law.calls_bind.2 (Law.spends_map.2 (Law.spends_map.2 (Law.spends_map.2
    (Tamper.spends_widen (Law.spends_map.2 (Law.spends_of_calls (k := 0) (calls_via (k := 0) (Out.calls_none _)
      fun z => calls_call _ (Nat.zero_le _)) (Nat.zero_le _) fun y m hm => ?_)))))))) x
  refine Law.calls_bind.2 ((spends_kept (P := fun (s : Option Unit × _) j => P s.2 j) ?_ _ _ _ (show P (none, _) m from hm)).imp
    fun ⟨f, _, u, g, s⟩ m _ => ?_)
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
    (hw : ∀ i a, (w (i, a)).toNat ≤ (isSendTo (E := E) d (.key a)).toNat) (x) : Law.Calls w (caller F C A x) (perRequest d * 2 ^ 32) :=
  caller_calls F C A (fun _ p => perRequest d * (2 ^ 32 - requests p.log)) (fun F' y p => host_spends F' C .opened d w hw y p)
    (fun _ _ _ _ => Nat.mul_le_mul_left _ (Nat.sub_le ..)) x
open Reshare.Keys in
theorem caller_from (x) : Law.Calls (sendFrom C) (caller F C A x) (255 * 2 ^ 32) :=
  caller_sends F C A none _ (fun i a => by cases a <;> simp [sendFrom, isSendTo]; exact Bool.toNat_le _) x
open Reshare.Keys in
theorem caller_keeps (x) : Law.Calls keepCall (caller F C A x) (2 ^ 32) :=
  caller_calls F C A (fun _ p => 2 ^ 32 - requests p.log + ∑ s, pending (p.core s)) (fun F' y p => host_keeps F' C .opened y p)
    (fun F' ek t x => by
      have none : ∑ s, pending (cores F' ek t x s) = 0 := sum_eq_zero fun s _ => if_neg fun ⟨_, _, z⟩ => z rfl
      exact (congrArg _ none).trans_le (Nat.sub_le ..)) x
end Graupel.Reshare.AfterKeygen
