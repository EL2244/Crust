import Glaze.Game.Quantum.Proof.Pool.TiedDefs
/-! # The base of the layered game, read from one table -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}
open Hybrid (KeySt SecSt TossSt BaseSt base padHost keyHost secHost tossHost peek ro_peek)
open Hybrid.Lay (Runs)
namespace House
def masking : Ora Γ → Prop | .mask .. => True | _ => False
section See
variable (tz : Tab (Two V (Mine₂.Ans (Γ := Γ)))) (th : Bytes → Option Out) (o : Tab (Ora.Ans (Γ := Γ))) (pub hid : Tab (Ora₂.Ans (Γ := Γ)))
  (names : Label Γ → Option B32) (table : Hybrid.Point Γ → Option Dig)
/-- The tables of the layered game as one table. -/
def see : Tab (Full (Γ := Γ) V)
  | .inl (.inl (.inl (.inl y))) => th y
  | .inl (.inl (.inl (.inr z))) => if masking z then none else o z
  | .inl (.inl (.inr z)) => tz z
  | .inl (.inr (.salt h)) => names h
  | .inl (.inr (.hidden z)) => hid z
  | .inl (.inr (.mask z)) => if masking z then o z else none
  | .inl (.inr (.pub z)) => pub z
  | .inr p => table p
theorem see_z (z v) : see (update tz z v) th o pub hid names table = update (see tz th o pub hid names table) (.inl (.inl (.inr z))) v :=
  eq_update_iff.2 ⟨by simp only [see, update_self], fun y c => by
    rcases y with ((((y | y) | y) | (y | y | y | y)) | y) <;> first | rfl | (simp only [see]; refine update_of_ne ?_ _ _; rintro rfl; exact c rfl)⟩
theorem see_h (z v) : see tz (update th z v) o pub hid names table = update (see tz th o pub hid names table) (.inl (.inl (.inl (.inl z)))) v :=
  eq_update_iff.2 ⟨by simp only [see, update_self], fun y c => by
    rcases y with ((((y | y) | y) | (y | y | y | y)) | y) <;> first | rfl | (simp only [see]; refine update_of_ne ?_ _ _; rintro rfl; exact c rfl)⟩
theorem see_pub (z v) : see tz th o (update pub z v) hid names table = update (see tz th o pub hid names table) (.inl (.inr (.pub z))) v :=
  eq_update_iff.2 ⟨by simp only [see, update_self], fun y c => by
    rcases y with ((((y | y) | y) | (y | y | y | y)) | y) <;> first | rfl | (simp only [see]; refine update_of_ne ?_ _ _; rintro rfl; exact c rfl)⟩
theorem see_hid (z v) : see tz th o pub (update hid z v) names table = update (see tz th o pub hid names table) (.inl (.inr (.hidden z))) v :=
  eq_update_iff.2 ⟨by simp only [see, update_self], fun y c => by
    rcases y with ((((y | y) | y) | (y | y | y | y)) | y) <;> first | rfl | (simp only [see]; refine update_of_ne ?_ _ _; rintro rfl; exact c rfl)⟩
theorem see_name (z v) : see tz th o pub hid (update names z v) table = update (see tz th o pub hid names table) (.inl (.inr (.salt z))) v :=
  eq_update_iff.2 ⟨by simp only [see, update_self], fun y c => by
    rcases y with ((((y | y) | y) | (y | y | y | y)) | y) <;> first | rfl | (simp only [see]; refine update_of_ne ?_ _ _; rintro rfl; exact c rfl)⟩
theorem see_entry (z v) : see tz th o pub hid names (update table z v) = update (see tz th o pub hid names table) (.inr z) v :=
  eq_update_iff.2 ⟨by simp only [see, update_self], fun y c => by
    rcases y with ((((y | y) | y) | (y | y | y | y)) | y) <;> first | rfl | (simp only [see]; refine update_of_ne ?_ _ _; rintro rfl; exact c rfl)⟩
theorem see_mask {z} (m : masking z) (v) : see tz th (update o z v) pub hid names table =
    update (see tz th o pub hid names table) (.inl (.inr (.mask z))) v :=
  eq_update_iff.2 ⟨(if_pos m).trans (update_self ..), fun y c => by
    rcases y with ((((y | y) | y) | (y | y | y | y)) | y) <;> try rfl
    · simp only [see]; split_ifs with e; exacts [rfl, update_of_ne (a := y) (by rintro rfl; exact e m) v o]
    · simp only [see]; split_ifs with e; exacts [update_of_ne (a := y) (by rintro rfl; exact c rfl) v o, rfl]⟩
theorem see_ora {z} (m : ¬ masking z) (v) : see tz th (update o z v) pub hid names table =
    update (see tz th o pub hid names table) (.inl (.inl (.inl (.inr z)))) v :=
  eq_update_iff.2 ⟨(if_neg m).trans (update_self ..), fun y c => by
    rcases y with ((((y | y) | y) | (y | y | y | y)) | y) <;> try rfl
    · simp only [see]; split_ifs with e; exacts [rfl, update_of_ne (a := y) (by rintro rfl; exact c rfl) v o]
    · simp only [see]; split_ifs with e; exacts [update_of_ne (a := y) (by rintro rfl; exact m e) v o, rfl]⟩
end See
variable (C : Finset (Party Γ.ρ)) (ν : (z : Z) → PMF (V z)) (K : Party Γ.ρ → Party Γ.ρ → B32)
  (tz : Tab (Two V (Mine₂.Ans (Γ := Γ)))) (th : Bytes → Option Out)
/-- The states of the two bases. -/
def Based (a : Tab (Ora₂.Ans (Γ := Γ)) × Tab (Full (Γ := Γ) V)) (b : BaseSt Γ) : Prop :=
  b.1.K = K ∧ a.2 = see tz th b.1.ora b.1.pub b.1.hidden b.2.1.names b.2.1.table ∧ b.2.2.table = a.1 ∧ b.2.2.tossed = fun _ => none
/-- The base over one table. -/
def baseL := under (ro (fullLaws (Γ := Γ) ν)) (lowest C K)
variable {K tz th} {a : Tab (Ora₂.Ans (Γ := Γ)) × Tab (Full (Γ := Γ) V)} {b : BaseSt Γ}
/-- A read of the one table against a read in the part for keys. -/
def KeyRead {β : Type} (p : OnFull V Γ β) (q : KeySt Γ → PMF (β × KeySt Γ)) : Prop := ∀ tz th a b, Based K tz th a b →
  Cp (fun r r' => r.1 = r'.1 ∧ Based K tz th (a.1, r.2) (r'.2, b.2)) (lawWith (ro (fullLaws ν)) p a.2) (q b.1)
theorem read_pub (z) : KeyRead ν (K := K) (extra (.pub z)) (·.readPub z) := fun tz th a b ⟨k, e, e'⟩ => by
  simp only [extra, lawWith_call, KeySt.readPub, ro_peek, PMF.map_comp, e]
  exact Cp.maps _ fun v _ => ⟨rfl, k, (see_pub ..).symm, e'⟩
theorem read_hid (z) : KeyRead ν (K := K) (extra (.hidden z)) (·.readHidden z) := fun tz th a b ⟨k, e, e'⟩ => by
  simp only [extra, lawWith_call, KeySt.readHidden, ro_peek, PMF.map_comp, e]
  exact Cp.maps _ fun v _ => ⟨rfl, k, (see_hid ..).symm, e'⟩
theorem read_mask {z} (m : masking z) : KeyRead ν (K := K) (extra (.mask z)) (·.readOra z) := fun tz th a b ⟨k, e, e'⟩ => by
  simp only [extra, lawWith_call, KeySt.readOra, ro_peek, PMF.map_comp, e]
  rw [show see tz th b.1.ora b.1.pub b.1.hidden b.2.1.names b.2.1.table (.inl (.inr (.mask z))) = b.1.ora z from if_pos m]
  exact Cp.maps _ fun v _ => ⟨rfl, k, (see_mask _ _ _ _ _ _ _ m _).symm, e'⟩
theorem read_ora {z} (m : ¬ masking z) : KeyRead ν (K := K) (floor (.inl (.inr z))) (·.readOra z) := fun tz th a b ⟨k, e, e'⟩ => by
  simp only [floor, lawWith_call, KeySt.readOra, ro_peek, PMF.map_comp, e]
  rw [show see tz th b.1.ora b.1.pub b.1.hidden b.2.1.names b.2.1.table (.inl (.inl (.inl (.inr z)))) = b.1.ora z from if_neg m]
  exact Cp.maps _ fun v _ => ⟨rfl, k, (see_ora _ _ _ _ _ _ _ m _).symm, e'⟩
theorem read_pure {β : Type} (v : β) : KeyRead ν (K := K) (pure v) fun s => .pure (v, s) := fun _ _ _ _ e => Cp.pure ⟨rfl, e⟩
theorem KeyRead.lift {β : Type} {p : OnFull V Γ β} {q : KeySt Γ → PMF (β × KeySt Γ)} (h : KeyRead ν (K := K) p q) (e : Based K tz th a b) :
    Cp (fun r r' => r.1 = r'.1 ∧ Based K tz th r.2 r'.2) ((lawWith (ro (fullLaws ν)) ((·, a.1) <$> p) a.2).map fun r => (r.1.1, r.1.2, r.2))
      ((q b.1).map fun r => (r.1, r.2, b.2)) := by
  rw [lawWith_map, PMF.map_comp]; exact Cp.map (h tz th a b e)
theorem read_pad (id a b n) : KeyRead ν (K := K) (if a = b then pure 0 else if a ∉ C ∧ b ∉ C then extra (.hidden (.pads 0 id (min a b) (max a b) n))
    else extra (.pub (.pads (pairKey K a b) id (min a b) (max a b) n))) (padHost C true (id, a, b, n)) := fun tz th s t e => by
  obtain rfl : K = t.1.K := e.1.symm
  simp only [padHost, true_and]
  split_ifs
  exacts [read_pure ν _ tz th s t e, read_hid ν (.pads ..) tz th s t e, read_pub ν (.pads (t.1.pair a b) id (min a b) (max a b) n) tz th s t e]
/-- Each call of the base but the list of seen points has one answer on both sides. -/
theorem base_step (x : PadOp Γ ⊕ Rest Γ) (ok : x ≠ .inr (.inr (.inl .seen))) (e : Based K tz th a b) :
    Hybrid.Lay.Sim (baseL C ν K) (base C true false) (call x) a (call x) b fun r s r' t => r = r' ∧ Based K tz th s t := by
  refine Hybrid.Lay.Sim.of_laws (lawWith_call ..) (lawWith_call ..) ?_
  obtain rfl : K = b.1.K := e.1.symm
  rcases x with ⟨id, i, l, n⟩ | (z | z | ⟨i, l⟩ | ⟨i, l, ct, n⟩ | ⟨id, v, i, l⟩ | ⟨id, i, l, n⟩) | (z | ⟨h, x⟩ | h | _) | (z | _ | _)
  · exact (read_pad C ν id i l n).lift ν e
  · cases z
    exacts [(read_ora ν (z := .padCommit ..) id).lift ν e, (read_ora ν (z := .cellPad ..) id).lift ν e, (read_ora ν (z := .content ..) id).lift ν e,
      (read_mask ν (z := .mask ..) trivial).lift ν e]
  · exact (read_pub ν z).lift ν e
  · simp only [baseL, under, lowest, base, keyHost, lawWith_pure, PMF.pure_map]
    exact Cp.pure ⟨rfl, e⟩
  · simp only [baseL, under, lowest, base, keyHost]
    split_ifs
    exacts [(read_pure ν _).lift ν e, (read_mask ν (z := .mask _ ct n) trivial).lift ν e]
  · simp only [baseL, under, lowest, base, keyHost, true_and]
    split_ifs
    exacts [(read_pure ν _).lift ν e, (read_hid ν (.checkPad ..)).lift ν e, (read_pub ν (.checkPad ..)).lift ν e]
  · simp only [baseL, under, lowest, base, keyHost, padHost, true_and]
    by_cases c : i ∈ C ∨ l ∈ C
    · by_cases c' : i = l
      · rw [if_pos c, if_pos c', if_neg (by simp [c'])]; exact (read_pure ν _).lift ν e
      · rw [if_pos c, if_neg c', if_pos ⟨c', c⟩, if_neg (by tauto)]; exact (read_pub ν (.pads ..)).lift ν e
    · rw [if_neg c, if_neg (by tauto)]; exact (read_pure ν _).lift ν e
  · obtain ⟨k, e, e'⟩ := e
    simp only [baseL, under, lowest, base, secHost, entry, lawWith_map, lawWith_call, ro_peek, PMF.map_comp, e]
    exact Cp.maps _ fun v _ => ⟨rfl, k, (see_entry ..).symm, e'⟩
  · obtain ⟨k, e, e'⟩ := e
    simp only [baseL, under, lowest, base, secHost, entry, extra, lawWith_map, lawWith_seq, lawWith_call, ro_peek, PMF.map_comp, e, PMF.bind_map,
      PMF.map_bind, comp_def, ← see_name]
    exact Cp.draw _ fun s _ => Cp.maps _ fun v _ => ⟨rfl, k, (see_entry ..).symm, e'⟩
  · obtain ⟨k, e, e'⟩ := e
    simp only [baseL, under, lowest, base, secHost, extra, lawWith_map, lawWith_call, ro_peek, PMF.map_comp, e]
    exact Cp.maps _ fun v _ => ⟨rfl, k, (see_name ..).symm, e'⟩
  · exact (ok rfl).elim
  · obtain ⟨k, e, e', e''⟩ := e
    have r (z) : Cp (fun r r' => r.1 = r'.1 ∧ r'.2.table = r.2 ∧ r'.2.tossed = fun _ => none) (ro Ora₂.law z a.1) (b.2.2.read z) := by
      rw [TossSt.read, e']; exact Cp.map_right (Cp.same _ fun _ _ => ⟨rfl, rfl, e''⟩)
    simp only [baseL, under, lowest, base, lawWith_sample, PMF.map_comp]
    have := r z
    cases z <;> simp only [tossHost, e'', PMF.map_comp] <;> refine Cp.map (this.mono fun _ _ m => ?_) <;> exact ⟨m.1, k, e, m.2⟩
  · simp only [baseL, under, lowest, base, tossHost, lawWith_pure, PMF.pure_map, Bool.false_eq_true, false_and, if_false]
    exact Cp.pure ⟨trivial, e⟩
  · simp only [baseL, under, lowest, base, tossHost, lawWith_pure, PMF.pure_map, Bool.false_eq_true, if_false]
    exact Cp.pure ⟨trivial, e⟩
end House
end Glaze.Game.Quantum.Pool
