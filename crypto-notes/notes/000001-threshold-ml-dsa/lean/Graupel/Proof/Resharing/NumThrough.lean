import Graupel.Proof.Resharing.Plan
import Graupel.Proof.Top.NumCostsPrf
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: the calls of the parties' code and of the layer toWide -/
noncomputable section
namespace Graupel.Reshare
open Classical Finset Function Common Common.Threshold
open Common (Layer Gains Sends onBelow onSide)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Whole (Pays Tallied sided costs_call costs_map costs_then costs_add costs_ite costs_elim costs_each costs_via costs_serve costs_drawn costs_sample)
open Graupel.Proof.Two.Whole
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Z β γ : Type} {V : Z → Type} {d g e s n k : ℕ}

/-! ## The code of resharing -/
/-- A call of the key store weighs b for signing, 64 e if it keeps keys, and else e. -/
def KeyCall.rate (b e : ℕ) : KeyCall L CT → ℕ | .sign .. => b | .keep .. => 64 * e | _ => e
/-- An oracle z weighs o z, and a call of the hash is free. -/
def Ask.rate (o : Oracles → ℕ) (b e : ℕ) : Ask E L CT → ℕ | .oracle z => o z | .hash _ => 0 | .key x => x.rate b e
variable {o : Oracles → ℕ} {b : ℕ}
abbrev Rated (o : Oracles → ℕ) (b e : ℕ) (p : Steps E L CT β) (n : ℕ) : Prop := Whole.Costs (Ask.rate o b e) p n
theorem rated_keys (x : KeyCall L CT) (h : x.rate b e = e := by rfl) : Rated (E := E) o b e (keys x) e := costs_call _ h.le
theorem rated_keep (r a a' x N) : Rated (E := E) (L := L) (CT := CT) o b e (keys (.keep r a a' x N)) (64 * e) := costs_call _ le_rfl
theorem rated_digestOf (x : RunInput L) : Rated (E := E) (CT := CT) o b e (digestOf x) 0 := costs_call _ le_rfl
theorem rated_whenever {m : ℕ} {p : Fin m → Prop} {f : Fin m → Steps E L CT β} (h : ∀ i, Rated o b e (f i) n) :
    Rated o b e (whenever p f) (m * n) := costs_each fun _ => costs_ite (fun _ => costs_map (h _)) costs_pure
theorem rated_tags (r) (a : Role L) (P rid name view) : Rated (E := E) (CT := CT) o b e (a.tags r P rid name view) (256 * e) :=
  rated_whenever fun _ => rated_keys _
/-- A loop that runs at the places of S alone. -/
theorem rated_among {m : ℕ} {p : Fin m → Prop} {f : Fin m → Steps E L CT β} (S : Finset (Fin m)) (sub : ∀ i, p i → i ∈ S)
    (h : ∀ i, Rated o b e (f i) n) : Rated o b e (whenever p f) (#S * n) :=
  (Whole.costs_sum (b := fun i => if i ∈ S then n else 0) fun i =>
    costs_ite (fun u => costs_map ((h i).mono (if_pos (sub i u)).ge)) costs_pure).mono (by simp)
theorem rated_new (r) (a : Role L) (rid name view) :
    Rated (E := E) (CT := CT) o b e (a.tags r a.q.New rid name view) (128 * e) := by
  have few : #(univ.image newNo) * e ≤ 128 * e := Nat.mul_le_mul_right _ (card_image_le.trans (by simp))
  refine Whole.Costs.mono ?_ few
  exact rated_among _ (fun k u => mem_image.2 ⟨Number.party k, mem_univ _, Fin.ext (by
    have := u.1.1; simp [newNo, Number.party, Fin.ofNat]; omega)⟩) fun _ => rated_keys _
theorem rated_heard (r) (a : Role L) (P rid name view t) :
    Rated (E := E) (CT := CT) o b e (a.heard r P rid name view t) (255 * e) := by
  have few : #(univ.erase a.me) * e ≤ 255 * e := by simp
  refine costs_map (Whole.Costs.mono ?_ few)
  exact rated_among _ (fun k u => mem_erase.2 ⟨u.2, mem_univ _⟩) fun _ => rated_keys _
theorem rated_greet (c : Core E L) (r q me) : Rated (CT := CT) o b e (greet c r q me) (257 * e) :=
  costs_drawn fun _ => costs_next (rated_digestOf _) (by omega) fun _ => costs_next (rated_keys _) (by omega) fun _ =>
    costs_next (rated_whenever fun _ => rated_keys _) (by omega) fun _ => costs_pure
/-- A round makes at most 512 calls of the key store, and one call of the oracle for weights. -/
theorem rated_advance (h : ∀ v, o (.inr v) ≤ k) (c : Core E L) (r) (x : Msg CT) : Rated o b e (advance c r x) (512 * e + k) := by
  unfold advance
  dsimp only
  repeat' first
    | with_reducible exact costs_pure
    | with_reducible refine costs_ite (fun _ => ?_) ?_
    | (with_reducible first | apply costs_next | apply costs_then
       · first
         | exact rated_keep .. | exact rated_keys _ | exact rated_digestOf _ | exact rated_new .. | exact rated_tags .. | exact rated_heard ..
         | exact rated_whenever fun _ => rated_keys _
         | exact costs_each fun _ => costs_elim costs_pure fun _ => rated_keys _
         | exact costs_call _ (h _)
       · omega
       try intro _)
    | split
theorem rated_core {EK : Type} (c : Core E L) (r) (x : Command (types L EK) ⊕ Input ⊕ Msg CT) :
    Rated (fun _ => d) b e (c.step r x) (max (8960 * d + 14504 * b) (512 * e + d)) := by
  unfold Core.step
  dsimp only
  split
  · exact costs_pure
  · refine costs_elim costs_pure fun _ => costs_then (costs_via ?_ (rated_step (d := d) (e := b) ..)) (le_max_left ..)
    rintro (_ | _ | _) <;> exact costs_call _ le_rfl
  · exact costs_ite (fun _ => costs_elim costs_pure fun me => costs_then (rated_greet c r _ me) (by omega)) costs_pure
  · exact costs_then (rated_advance (fun _ => le_rfl) c r _) (le_max_right ..)

/-! ## The key stores -/
variable {F : Prims E L kem.CT} {C : Finset (Seat L)} {moment : Moment} {w : Z → ℕ}
theorem costs_closed (p : Closed β) : Whole.Costs w (closed p : Prog Z V β) n :=
  (costs_via (w := fun _ => 0) (fun x => x.elim) (Whole.costs_of_calls (c := fun _ => false) (d := 0) (n := 0)
    (by induction p with
      | ret => trivial
      | draw _ _ ih => exact fun b _ => ih b
      | ask x => exact x.elim) fun _ => le_rfl)).mono (by omega)
/-- A call of a store makes or opens one capsule at most, and uses hidden keys twice at most, or 128 times to keep keys. -/
theorem costs_vault {level strict} {m : Means L kem V} (enc : ∀ x, Whole.Costs w (m.enc x) k) (dec : ∀ x c, Whole.Costs w (m.dec x c) k)
    (use : ∀ a t x, Whole.Costs w (m.use a t x) s) (l : k + 2 * s ≤ e) (l' : s ≤ b) (x v) :
    Whole.Costs w (vault F C level strict m x v) (x.2.rate b e) := by
  have ev (y : Hidden L kem.CT) (t x) : Whole.Costs w (y.elim (fun y => pure (F.prf y x)) (m.use · t x) : Prog Z V x.Ans) s := by
    cases y; exacts [costs_pure, use ..]
  obtain ⟨i, x⟩ := x
  cases x <;> dsimp only [vault, KeyCall.rate]
  case send => exact costs_map (costs_ite (fun _ => (enc _).mono (by omega)) (costs_then (ev ..) (by omega)))
  case link =>
    refine costs_elim costs_pure fun y => costs_map (costs_ite (fun _ => costs_pure) ?_)
    refine costs_ite (fun _ => costs_next (n := k) costs_pure (by omega) fun _ => ?_)
      (costs_next (n := k) (costs_map (dec ..)) (by omega) fun _ => ?_) <;>
    exact costs_next (n := s) (ev ..) (by omega) fun _ => costs_next (n := s) (ev ..) (by omega) fun _ => costs_pure
  case test => exact costs_ite (fun _ => costs_pure) (costs_then (ev ..) (by omega))
  case keep =>
    refine costs_then (costs_each (n := s) fun j => costs_ite (fun _ => costs_ite (fun _ => costs_pure) (costs_map (ev ..))) ?_)
      (by omega)
    split
    exacts [costs_pure, costs_map (ev ..)]
  all_goals exact costs_then (ev ..) (by omega)
theorem costs_hidden {stage} {read : (c : Spot L CT) → Prog Z V c.Ans} (h : ∀ c, Whole.Costs w (read c) s) (a t x) :
    Whole.Costs w (hidden stage read a t x) s := costs_ite (fun _ => costs_sample _) (h _)

/-! ## The public work of one step -/
def Oracles.rate (d e : ℕ) : Oracles → ℕ | .inl z => z.rate d e | .inr _ => e
abbrev Priced (d g e : ℕ) (p : Mixed (E := E) L kem C β) (n : ℕ) : Prop :=
  Whole.Costs (Sum.elim (Ask.rate (Oracles.rate d e) e e) (rateBelow d g)) p n
theorem priced_own {p : Steps E L kem.CT β} (h : Rated (Oracles.rate d e) e e p n) : Priced (C := C) d g e (own p) n :=
  costs_via (fun x => costs_call (Sum.inl x) le_rfl) h
theorem priced_hand (x) : Priced (L := L) (kem := kem) (C := C) (E := E) d g e (hand x) g := costs_map (costs_call _ le_rfl)
theorem priced_lean (c y u r x) : Priced d g e (lean F C c y u r x) (g + 513 * e) := by
  have adv (x : Msg kem.CT) : Priced (C := C) d g e (own (advance c r x)) (512 * e + e) := priced_own (rated_advance (fun _ => le_rfl) ..)
  unfold lean
  dsimp only
  repeat' first
    | with_reducible exact costs_pure
    | with_reducible refine costs_ite (fun _ => ?_) ?_
    | (with_reducible first | apply costs_next | apply costs_then
       · first
         | exact adv _ | exact costs_map (adv _) | exact priced_hand _ | exact priced_own (rated_heard ..)
         | exact priced_own (rated_keys _) | exact priced_own (rated_new ..) | exact costs_call (n := g) _ le_rfl
       · omega
       try intro _)
    | split
theorem priced_slim (f c y u r x) : Priced d g e (slim F C f c y u r x) (16 * d + 112 * g + 513 * e) := by
  unfold slim
  dsimp only
  split
  · exact costs_pure
  · refine costs_elim costs_pure fun p => costs_then (costs_via ?_ (priced_thin (d := d) (g := g) (e := e) ..)) (by omega)
    rintro ((z | x | ⟨j, x⟩) | y)
    iterate 3 exact priced_own (costs_call _ le_rfl)
    refine costs_via (w := rateBelow d g) (fun z => costs_call (Sum.inr z) le_rfl) ?_
    cases y <;> exact costs_call _ le_rfl
  · refine costs_ite (fun _ => costs_elim costs_pure fun me => ?_) costs_pure
    refine costs_next (n := 257 * e) (priced_own (rated_greet c r _ me)) (by omega) fun _ => ?_
    refine costs_ite (fun _ => ?_) ?_ <;> exact costs_next (n := g) (costs_map (priced_hand _)) (by omega) fun _ => costs_pure
  · exact costs_then (priced_lean ..) (by omega)
theorem priced_steer (f c y u r x) : Priced d g e (steer F C f c y u r x) (8960 * d + 112 * g + 23464 * e) := by
  refine costs_ite (fun _ => (priced_slim ..).mono (by omega)) (costs_then (costs_via (w := Ask.rate (fun _ => d + e) e e)
    (fun z => costs_call (Sum.inl z) ?_) (rated_core ..)) (by omega))
  rcases z with (z | z) | z | z
  · cases z <;> first | exact Nat.le_add_left .. | exact Nat.le_add_right ..
  · exact Nat.le_add_left ..
  all_goals exact le_rfl

/-! ## The layer -/
attribute [local irreducible] rings
theorem costs_relay (l : s ≤ e) (z : Oracles) :
    Whole.Costs (sided (rateBelow d g) s) (relay (E := E) (kem := kem) C z) (z.rate d e) := by
  rcases z with z | z
  · cases z <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | exact ⟨l, fun _ => trivial⟩
  · exact ⟨l, fun _ => trivial⟩
/-- A call of a side oracle weighs s. -/
theorem pays_toWide : Pays (toWide F C) (rateBelow d g) s
    (fun x => if x.isOracle then max d s else 8960 * d + 112 * g + 46928 * s) (3 * d + g) 0 := by
  refine ⟨fun _ => Whole.Costs.mono (n := 0 + (d + (d + (d + (g + 0))))) (costs_add (costs_closed _) fun _ =>
    costs_add (costs_relay le_rfl _) fun _ => costs_add (costs_relay le_rfl _) fun _ => costs_add (costs_relay le_rfl _) fun _ =>
      costs_add (costs_call _ le_rfl) fun _ => costs_pure) (by omega), fun x t => ?_, fun _ _ => costs_pure⟩
  cases x with
  | oracle z =>
    refine costs_then (costs_relay le_rfl z) ?_
    rcases z with z | z
    · cases z <;> simp [Oracles.rate, Oracle.rate, Move.isOracle]
    · simp [Oracles.rate, Move.isOracle]
  | step i run x =>
    refine costs_ite (fun _ => costs_then (costs_serve ?_ (priced_steer (d := d) (g := g) (e := 2 * s) ..) _) (by simp [Move.isOracle]; omega))
      costs_pure
    rintro ((z | x | x) | y) v
    · exact costs_map (costs_relay (s := s) (e := 2 * s) (by omega) z)
    · exact costs_pure
    · refine costs_vault (k := 0) (s := s) (fun _ => costs_map (costs_sample _)) (fun _ _ => costs_pure) (fun a t x => ?_)
        (by omega) (by omega) (i, x) v
      exact costs_ite (fun _ => costs_call _ le_rfl) (costs_hidden (fun c => costs_call (Sum.inr (Sum.inr (_, c.2))) le_rfl) ..)
    · exact costs_map (costs_call _ le_rfl)
  | corrupt _ => exact costs_pure
  | ideal _ x => exact x.elim
theorem profile_toWide : (toWide F C).Profile Move.isOracle Wide.Call.isOra (max · 1) := by
  rintro (z | _ | _ | _) t hx <;> try cases hx
  refine ⟨relay C z, rfl, fun k => ?_⟩
  rcases z with z | z
  · cases z <;> first
      | exact weigh_below rfl (le_max_left ..) | exact weigh_map _ (weigh_below rfl (le_max_left ..))
      | exact weigh_side _ (le_max_right ..)
  · exact weigh_side _ (le_max_right ..)
theorem steps_toWide {c : Below E C ⊕ Side L kem.CT → Bool} (mark : ∀ y, (c y).toNat ≤ sided (rateBelow d g) s y)
    (l : 8960 * d + 112 * g + 46928 * s ≤ k) : (toWide F C).Steps Move.isOracle c (fun _ => True) k :=
  have p := pays_toWide (F := F) (C := C) (d := d) (g := g) (s := s)
  Up.steps_of (fun i => ((p.first i).mono (by omega)).calls mark)
    (fun x t hx => ((p.host x t).mono ((if_neg hx).trans_le l)).calls mark) fun a t => ((p.last a t).mono (by omega)).calls mark
/-- A step makes at most 8,960 calls of oracles below, 112 other calls below, and 46,928 calls of the layer's own cells. -/
theorem tallied_toWide : Tallied (toWide F C) Move.isOracle Wide.Call.isOra (max · 1) 8960 112 46928 := by
  refine ⟨profile_toWide, steps_toWide (d := 1) (g := 0) (s := 0) ?_ le_rfl, steps_toWide (d := 0) (g := 1) (s := 0) ?_ le_rfl,
    steps_toWide (d := 0) (g := 0) (s := 1) ?_ le_rfl⟩ <;> rintro (y | y) <;>
    first | exact le_rfl | exact Nat.zero_le _ | cases y <;> exact le_rfl
/-- A closed program has a result. -/
theorem closed_some (p : Closed β) : Nonempty β := by
  induction p with
  | ret a => exact ⟨a⟩
  | draw p _ ih => exact ih p.support_nonempty.some
  | ask x => exact x.elim
theorem counts_toWide : Up.Counts (toWide F C) Move.isOracle Wide.Call.isOra (max · 1) 8960 112 :=
  let t : Table := .above (Classical.arbitrary _)
  have ⟨k⟩ := closed_some (rings L kem)
  ⟨⟨(k, ⟨⟨(t, k.1), []⟩, cores F k.1 t 0, ⟨fun _ => ⟨0, 0⟩, 0, [], 0⟩, .start C 6 k.2, ⟨[], [], []⟩⟩)⟩, profile_toWide, tallied_toWide.2.1,
    tallied_toWide.2.2.1⟩

theorem limits_pass : Through := fun _ _ _ F C moment A _ v x e M gains parts sends pos signs =>
  have c := counts_toWide (F := F) (C := C)
  ⟨c.gains sends (by omega) gains,
    (Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ A _ x e c.some c.profile (c.own sends (by omega)) parts,
    fun i => Law.calls_mono (c.sent sends i) (by omega), fun _ _ _ _ u => pos _ _ _ _ u, fun _ _ => signs ..⟩
end Graupel.Reshare
