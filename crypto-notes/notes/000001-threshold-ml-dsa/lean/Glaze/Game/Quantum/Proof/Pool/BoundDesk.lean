import Glaze.Game.Quantum.Proof.Pool.Match
/-! # A desk that takes honest commitments from a source of its own -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Seeds.Binding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call Slot lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling Paid)
open Sides (Hosts Obeys)
open scoped ENNReal
variable {Γ : Setting} {α Z Q Q' : Type} {V : Z → Type} {R : Q → Type} {R' : Q' → Type} {C : Finset (Party Γ.ρ)} {Qa Qs Qr : ℕ}

abbrev Base (Γ : Setting) (Z : Type) := (Bytes ⊕ Ora Γ) ⊕ Z ⊕ Mine₂ Γ
/-- Queries and extractions pass, and g answers the calls below. -/
def route (g : (y : Base Γ Z) → Prog Q R (Ground V y)) : (x : Call (Cell₂ Γ) (Label Γ × Dig) (Base Γ Z)) → On Γ R (x.Reply Dig (Ground V))
  | .hash c => call (R := Call.Reply Dig R) (.hash c) | .extract t => call (R := Call.Reply Dig R) (.extract t) | .other y => lift (g y)
def sealed (b : Bureau Γ) (h : Label Γ) (x : Ext) (v : Dig) : Bureau Γ :=
  { b with made := update b.made h (some v), value := update b.value h x, bad := b.bad ∨ 6 ≤ 4 ∧ (h, v) ∈ b.listed }
/-- The bureau of level 4, whose honest commitments come from src. -/
def noting (C : Finset (Party Γ.ρ)) (src : Label Γ → On Γ R Dig) (g : (y : Base Γ Z) → Prog Q R (Ground V y)) : Desk Γ V R :=
  { (desk C 4).via (route g) with
    serve := fun
      | .inr (.inr (.inl (.make h x))), b => (fun v => (v, sealed b h x v)) <$> src h
      | x, b => (Bureau.serve C 4 x b).via (route g) }
theorem serve_noting {src : Label Γ → On Γ R Dig} {g : (y : Base Γ Z) → Prog Q R (Ground V y)} (x b) : (∃ h y, x = .inr (.inr (.inl (.make h y)))) ∨
    (noting C src g).serve x b = (Bureau.serve C 4 x b).via (route g) ∧ ∀ r w, (moved x r w).1.made = w.1.made := by
  rcases x with x | x | x | x
  · exact .inr ⟨rfl, fun _ _ => rfl⟩
  · exact .inr ⟨rfl, fun _ _ => rfl⟩
  · cases x
    exacts [.inr ⟨rfl, fun _ _ => rfl⟩, .inl ⟨_, _, rfl⟩, .inr ⟨rfl, fun _ _ => rfl⟩, .inr ⟨rfl, fun _ _ => rfl⟩]
  · exact .inr ⟨rfl, fun _ _ => rfl⟩
theorem route_call : route (Γ := Γ) (V := V) call = call := funext fun x => by cases x <;> rfl
theorem abs_noting : Desk.Abs (desk (V := V) C 4) (noting C (fun _ => sample (Common.unif Dig)) call) id := by
  have e {β : Type} (p : Work V Γ β) : p = p.via (route call) := by rw [route_call, via_self]
  refine ⟨fun x b => (id_map' _).trans ?_, fun _ _ => e _, funext fun _ => e _, funext fun _ => e _, funext fun _ => e _, fun _ _ _ _ _ => (id_map _).trans (e _),
    fun _ _ _ _ _ => (id_map' _).trans (e _)⟩
  rcases serve_noting (C := C) (src := fun _ => sample (Common.unif Dig)) (g := call (R := Ground V)) x b with ⟨h, y, rfl⟩ | ⟨u, -⟩
  exacts [rfl, (e _).trans u.symm]
theorem via_lift (g : (y : Base Γ Z) → Prog Q R (Ground V y)) (p : Prog (Base Γ Z) (Ground V) α) :
    (lift p : Work V Γ α).via (route g) = lift (p.via g) := by
  simp only [lift, via_via, via_call]; rfl
/-- Up to level 4 no seed is drawn. -/
theorem settle_low {level : ℕ} (l : level ≤ 4) (k w id) (b : Bureau Γ) : settle (V := V) level k w id b = pure b := by
  unfold settle
  generalize List.finRange Γ.ρ.N = L
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldlM_cons]
    refine .trans (congrArg (· >>= _) (?_ : _ = pure b)) ((pure_bind ..).trans ih)
    generalize (do let p ← w.sheet k id i; pure (p, ← b.secrets (kind k) id p.set (p.cms k)) : Option _) = o
    rcases o with _ | ⟨p, x⟩
    · rfl
    · simp only [Option.elim_some, Bureau.draw, Bureau.fill, show ¬ 5 ≤ level by omega, show ¬ 6 ≤ level by omega, false_and, if_false, pure_bind]

/-! ## The flag of level 4 changes no reply -/
def erase (b : Bureau Γ) : Bureau Γ := { b with bad := False }
theorem abs_erase : Desk.Abs (desk (V := V) C 4) (desk C 3) erase := by
  have pad (b : Bureau Γ) (i l z) {β : Type} (e : ∀ k, (z k).Ans = β) :
      (fun r => (r.1, erase r.2)) <$> b.pad (V := V) C 4 i l z e = (erase b).pad C 3 i l z e := by
    simp only [Bureau.pad, show 1 ≤ 4 by decide, show 1 ≤ 3 by decide, true_and]
    split_ifs
    · show _ = (b.pairs (z 0)).elim _ _
      cases b.pairs (z 0)
      exacts [Functor.map_map .., rfl]
    · exact Functor.map_map ..
  have shown (b : Bureau Γ) (h) : (fun r => (r.1, erase r.2)) <$> b.show (V := V) 4 h = (erase b).show 3 h := by
    simp only [Bureau.show, Functor.map_map, erase, show 2 ≤ 4 by decide, show 2 ≤ 3 by decide, show ¬ 6 ≤ 3 by decide, if_true, false_and, or_false]
  refine ⟨fun x b => ?_, fun _ _ => rfl, rfl, rfl, rfl, fun k id S cms b => ?_, fun k w id i b => ?_⟩
  · rcases x with ⟨id, i, l, n⟩ | x | x | x
    · simp only [desk, Bureau.serve]; split_ifs; exacts [rfl, pad ..]
    · cases x <;> simp only [desk, Bureau.serve, show 1 ≤ 4 by decide, show 1 ≤ 3 by decide, true_and]
      · exact Functor.map_map ..
      · exact Functor.map_map ..
      · rfl
      · split_ifs; exacts [rfl, Functor.map_map .., Functor.map_map ..]
      · split_ifs; exacts [rfl, pad ..]
      · split_ifs; exacts [rfl, pad ..]
    · cases x <;> simp only [desk, Bureau.serve]
      · simp only [Bureau.look, Functor.map_map, erase, show ¬ 4 ≤ 3 by decide, false_and, or_false]
      · simp only [Bureau.make, Functor.map_map, erase, show 2 ≤ 4 by decide, show 2 ≤ 3 by decide, show ¬ 6 ≤ 3 by decide, if_true, false_and, or_false]
      · exact shown ..
      · rfl
    · cases x <;> simp only [desk, Bureau.serve]
      exacts [Functor.map_map .., rfl, rfl]
  · change Bureau Γ at b
    show erase <$> b.hold 4 k id S cms = (erase b).hold 3 k id S cms
    simp only [Bureau.hold, show 3 ≤ 4 by decide, le_refl, if_true]
    generalize S.toList = L
    induction L generalizing b with
    | nil => rfl
    | cons l L ih =>
      rw [List.foldlM_cons, List.foldlM_cons, bind_map_left, bind_map_left, _root_.map_bind]
      exact congrArg _ (funext fun t => ih _)
  · simp only [desk, settle_low (show 4 ≤ 4 by decide), settle_low (show 3 ≤ 4 by decide), map_pure, bind_pure_comp, Functor.map_map]
    exact (shown ..).trans (id_map' _).symm

/-! ## Two sources in step -/
variable {src : Label Γ → On Γ R Dig} {src' : Label Γ → On Γ R' Dig} {g : (y : Base Γ Z) → Prog Q R (Ground V y)} {g' : (y : Base Γ Z) → Prog Q' R' (Ground V y)}
theorem match_noting {H : Hosts R R'} (K : (Label Γ → Option Dig) → H.σ → H.σ' → Prop)
    (below : ∀ y e m t t', K m t t' → H.Sim (fun _ r r' => r.1 = r'.1 ∧ K m r.2 r'.2) e (lift (g y) : On Γ R _) t (lift (g' y)) t')
    (fresh : ∀ h e m t t', m h = none → K m t t' → H.Sim (fun _ r r' => r.1 = r'.1 ∧ K (update m h (some r.1)) r.2 r'.2) e (src h) t (src' h) t') :
    Match Qr H (noting C src g) (noting C src' g') fun _ _ w a a' => a.1 = a'.1 ∧ K w.made a.2 a'.2 := by
  have same {β : Type} (p : Work V Γ β) {e m t t'} (k : K m t t') :
      H.Sim (fun _ r r' => r.1 = r'.1 ∧ K m r.2 r'.2) e (p.via (route g)) t (p.via (route g')) t' :=
    Hosts.Sim.via (J := fun _ => K m) (fun x e t t' k => by
      cases x
      exacts [.hash _ fun _ => .pure ⟨rfl, k⟩, .extract _ fun _ => .pure ⟨rfl, k⟩, below _ _ _ _ _ k]) p k
  have twins {β : Type} {f : Work V Γ β} (s : Slot (fun _ => true) 1 f) {e t t'} {w : Scene Γ} {b : Bureau Γ} (k : K w.made t t') :
      H.Twins (fun _ t t' => b = b ∧ K w.made t t') e (f.via (route g)) t (f.via (route g')) t' := by
    rcases s with ⟨c, m, rfl⟩ | ⟨p, -, rfl⟩
    · exact .inl ⟨⟨c, m, rfl, rfl⟩, rfl, k⟩
    · exact .inr ⟨_, _, via_lift .., via_lift .., (same _ k).mono fun _ _ _ u => ⟨u.1, rfl, u.2⟩⟩
  have pair {β : Type} (p : Work V Γ (β × Bureau Γ)) {e m t t'} (k : K m t t') :
      H.Sim (fun _ r r' => r.1.1 = r'.1.1 ∧ r.1.2 = r'.1.2 ∧ K m r.2 r'.2) e (p.via (route g)) t (p.via (route g')) t' :=
    (same p k).mono fun _ _ _ u => ⟨congrArg _ u.1, congrArg _ u.1, u.2⟩
  refine ⟨fun _ _ _ _ _ _ j _ => j, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro z e n w b t _ t' ⟨rfl, k⟩; exact twins (slot_read _ z) k
  · rintro z e n w b t _ t' ⟨rfl, k⟩; exact twins (slot_ground _) k
  · rintro z e n w b t _ t' ⟨rfl, k⟩; exact twins (by cases z <;> exact slot_ground _) k
  · rintro z e n w b t _ t' ⟨rfl, k⟩; exact twins (slot_ground _) k
  · rintro x e n w b t _ t' ok ⟨rfl, k⟩
    rcases serve_noting (C := C) (src := src) (g := g) x b with ⟨h, y, rfl⟩ | ⟨u, v⟩
    · exact .map ((fresh h e _ t t' ok.1 k).mono fun _ _ _ u => ⟨u.1, congrArg (sealed b h y) u.1, u.2⟩)
    · rcases serve_noting (C := C) (src := src') (g := g') x b with ⟨h, y, rfl⟩ | ⟨u', -⟩
      · exact .map ((fresh h e _ t t' ok.1 k).mono fun _ _ _ u => ⟨u.1, congrArg (sealed b h y) u.1, u.2⟩)
      · rw [u, u']; simp only [v]; exact pair _ k
  · rintro id i p e n w w' b t _ t' o ⟨rfl, k⟩
    refine (same _ k).bind fun _ a _ a' _ u => ?_
    obtain ⟨rfl, u⟩ : a = a' ∧ _ := u
    refine (same _ u).bind fun _ a _ a' _ u => ?_
    obtain ⟨rfl, u⟩ : a = a' ∧ _ := u
    rw [← o.made] at u
    exact pair _ u
  · rintro id i p e n w w' b t _ t' o ⟨rfl, k⟩
    rw [← o.made] at k
    exact pair _ k
  · rintro id S cms e n w b t _ t' ⟨rfl, k⟩; exact same _ k

/-! ## Counts at a fixed table -/
theorem priced (hN : Γ.ρ.N ≤ 20) (T : Label Γ → Dig) (G : (y : Base Γ Z) → Ground V y) (o : Q → Bool) {m : Call (Cell₂ Γ) (Label Γ × Dig) Q → Bool} {a b : ℕ}
    (ha : ∀ c, (m (.hash c)).toNat ≤ a) (hb : ∀ t, (m (.extract t)).toNat ≤ b) :
    (noting (R := R) C (fun h => pure (T h)) fun y => pure (G y)).Priced o m a b 0 := by
  have cost {β : Type} {p : Work V Γ β} {n} (h : Paid (weighs a b 0) p n) : Law.Calls m (p.via (route (R := R) fun y => pure (G y))) n :=
    Hybrid.Count.calls (c := fun y => (m y).toNat) (fun _ => rfl) (Hybrid.Count.via (fun x => by
      cases x
      exacts [Hybrid.Count.one _ (ha _), Hybrid.Count.one _ (hb _), trivial]) h)
  have slot {β : Type} {f : Work V Γ β} (s : Slot (fun _ => true) 1 f) : Slot o 1 (f.via (route (R := R) fun y => pure (G y))) := by
    rcases s with ⟨c, m, rfl⟩ | ⟨p, hp, rfl⟩
    · exact .inl ⟨c, m, rfl⟩
    · refine .inr ⟨_, ?_, via_lift ..⟩
      generalize 1 = j at hp
      induction p generalizing j with
      | ret => trivial
      | draw => exact hp.elim
      | ask x k ih => exact (ih _ _ (hp.2.2 _)).mono (Nat.sub_le ..)
  refine ⟨⟨fun s z => slot (slot_read _ z), fun _ => slot (slot_ground _), fun z => slot (by cases z <;> exact slot_ground _), fun _ => slot (slot_ground _)⟩,
    fun x s => ?_, fun s z => cost (Tally.paid_read ..), fun _ => trivial, fun z => cost (Tally.paid_session _),
    fun k id S cms s => cost (Tally.paid_hold (level := 4) hN s k id S cms), fun k w id i s => cost ?_⟩
  · rcases serve_noting (C := C) (R := R) (src := fun h => pure (T h)) (g := fun y => pure (G y)) x s with ⟨h, y, rfl⟩ | ⟨u, -⟩
    · trivial
    · rw [u]; exact cost (Tally.paid_bureau ..)
  · simp only [desk, settle_low le_rfl]
    exact Hybrid.Count.free (Hybrid.Count.map (Tally.paid_cell ..)) fun _ => trivial

end Glaze.Game.Quantum.Pool.Seeds.Binding
