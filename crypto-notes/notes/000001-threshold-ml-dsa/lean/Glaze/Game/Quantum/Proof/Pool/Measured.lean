import Glaze.Game.Quantum.Proof.Pool.Desk
/-! # The pool against quantum calls: extraction disturbs little

At level 3 no reply reads what was measured. So the adversary behind that world is blind, and with a true oracle the world is that of level 2. -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call Slot Deaf)
open Finset hiding image
namespace Seeds.Measure
section
variable {C T Q Y α : Type} {R : Q → Type}
/-- An extraction whose answer is dropped, and one that is left out. -/
def deaf : (x : Call C T Q) → Extract.Code C T Y R (x.Reply Y R)
  | .hash c => call (R := Call.Reply Y R) (.hash c) | .extract t => .ask (.extract t) fun _ => .ret none | .other x => call (R := Call.Reply Y R) (.other x)
def mute : (x : Call C T Q) → Extract.Code C T Y R (x.Reply Y R)
  | .hash c => call (R := Call.Reply Y R) (.hash c) | .extract _ => pure none | .other x => call (R := Call.Reply Y R) (.other x)
theorem deaf_via (p : Extract.Code C T Y R α) : Deaf (p.via deaf) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => cases x; exacts [ih, ⟨fun _ => rfl, ih none⟩, ih]
/-- The route passes queries and other calls on. -/
def Passes (r : (x : Call C T Q) → Extract.Code C T Y R (x.Reply Y R)) : Prop :=
  (∀ c, r (.hash c) = call (R := Call.Reply Y R) (.hash c)) ∧ ∀ x, r (.other x) = call (R := Call.Reply Y R) (.other x)
theorem passes_deaf : Passes (deaf (C := C) (T := T) (Y := Y) (R := R)) := ⟨fun _ => rfl, fun _ => rfl⟩
theorem passes_mute : Passes (mute (C := C) (T := T) (Y := Y) (R := R)) := ⟨fun _ => rfl, fun _ => rfl⟩
theorem law_aside {P Z : Type} {RP : P → Type} {V : Z → Type} (E : Env Q R) (ν : (z : Z) → PMF (V z)) (r : (x : P) → Prog (Q ⊕ Z) (Two R V) (RP x))
    {p p' : Prog P RP α} (h : Alike p p') : E.law (aside ν (p.via r)) = E.law (aside ν (p'.via r)) := by
  have v (p : Prog P RP α) : p.via r = Prod.fst <$> p.serve (fun x (s : Unit) => (·, s) <$> r x) () := by rw [serve_still, Functor.map_map, id_map']
  rw [v, v]
  exact congrArg E.start.bind (funext fun s => congrArg _ (((((h.serve_left _ _).fmap _).serve_left _ _).fmap _).lawWith_eq _ s))
theorem Passes.slot {r : (x : Call C T Q) → Extract.Code C T Y R (x.Reply Y R)} (h : Passes r) {o k} {f : Extract.Code C T Y R α} (u : Slot o k f) : f.via r = f := by
  rcases u with ⟨c, e, rfl⟩ | ⟨g, -, rfl⟩
  · rw [Prog.via, h.1]; rfl
  · simp only [Extract.lift, via_via, via_call, h.2]
end
variable {Γ : Setting} {Z : Type} {V : Z → Type} {C : Finset (Party Γ.ρ)} {l l' : ℕ}
theorem slot_ground (x) : Slot (fun _ => true) 1 (ground (V := V) (Γ := Γ) x) := .inr ⟨call x, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
theorem slot_session (z : Ora Γ) : Slot (fun _ => true) 1 (Bureau.session (V := V) z) := by cases z <;> exact slot_ground _
theorem slot_commitment (s : Lists Γ) (h x salt) : Slot (fun _ => true) 1 (lifted (V := V) (s.commitment h x salt)) := by
  unfold Lists.commitment
  dsimp only
  cases (s.opened h).filter (·.1 = salt) with
  | none => exact .inl ⟨_, id, rfl⟩
  | some y => rw [Option.elim_some]; split_ifs; exacts [.inr ⟨pure _, trivial, rfl⟩, .inl ⟨_, id, rfl⟩]
theorem settle_low (low : l < 5) (k w id) (s : Bureau Γ) : settle (V := V) l k w id s = pure s := by
  simp only [settle, Bureau.draw, Bureau.fill, show ¬ 5 ≤ l by omega, show ¬ 6 ≤ l by omega, false_and, if_false, pure_bind]
  generalize List.finRange _ = L
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldlM_cons]
    generalize (w.sheet k id i >>= _) = o
    cases o <;> exact ih
/-- A change of the measured lists alone. -/
def wipe (f : (Label Γ × Dig → Option (Option (Ext × Option B32))) → Label Γ × Dig → Option (Option (Ext × Option B32)))
    (g : Set (Label Γ × Dig) → Set (Label Γ × Dig)) (b : Bureau Γ) : Bureau Γ := { b with found := f b.found, listed := g b.listed }
variable {r : (x : Call (Cell₂ Γ) (Label Γ × Dig) _) → Work V Γ (x.Reply Dig (Ground V))} {f g} (b : Bureau Γ)
theorem read_wipe (z) : (wipe f g b).read z = b.read z := by cases z <;> rfl
theorem show_via (h) : (b.show (V := V) l h).via r = b.show l h := by
  unfold Bureau.show cell; cases b.salts h <;> rfl
theorem serve_via (p : Passes r) (x) : (Bureau.serve C l x b).via r = Bureau.serve C l x b := by
  have pad (i j z) {δ : Type} (e : ∀ k, (z k).Ans = δ) : (b.pad (V := V) C l i j z e).via r = b.pad C l i j z e := by
    unfold Bureau.pad; split
    · cases b.pairs (z 0) <;> rfl
    · rw [via_map, p.slot (slot_read ..)]
  rcases x with ⟨id, i, j, n⟩ | x | x | x
  · rw [Bureau.serve]; split; exacts [rfl, pad ..]
  · cases x <;> rw [Bureau.serve]
    · rw [via_map, p.slot (slot_session _)]
    · rw [via_map, p.slot (slot_read ..)]
    · rfl
    · split_ifs
      · rfl
      · unfold cell; cases b.masks _ <;> rfl
      · rw [via_map, p.slot (slot_session _)]
    · split; exacts [rfl, pad ..]
    · split; exacts [rfl, pad ..]
  · cases x <;> rw [Bureau.serve]
    · rw [Bureau.look, via_map, p.slot (slot_commitment ..)]
    · unfold Bureau.make; split
      · rfl
      · unfold cell; cases b.salts _ <;> simp only [Option.elim, via_bind, via_map, via_sample, via_pure, p.slot (slot_commitment ..)]
    · exact show_via ..
    · rfl
  · cases x <;> rw [Bureau.serve]
    · rw [via_map, p.slot (slot_read ..)]
    all_goals rfl
variable (two : 2 ≤ l) (low : l < 4) (two' : 2 ≤ l') (low' : l' < 4)
include two low two' low'
theorem show_wipe (h) : (fun r => (r.1, wipe f g r.2)) <$> b.show (V := V) l h = (wipe f g b).show l' h := by
  simp only [Bureau.show, Functor.map_map, two, two', show ¬ 6 ≤ l by omega, show ¬ 6 ≤ l' by omega]; rfl
theorem serve_wipe (x) : (fun r => (r.1, wipe f g r.2)) <$> Bureau.serve (V := V) C l x b = Bureau.serve C l' x (wipe f g b) := by
  have pad (i j z) {δ : Type} (e : ∀ k, (z k).Ans = δ) :
      (fun r => (r.1, wipe f g r.2)) <$> b.pad (V := V) C l i j z e = (wipe f g b).pad C l' i j z e := by
    simp only [Bureau.pad, show 1 ≤ l by omega, show 1 ≤ l' by omega, true_and, read_wipe]
    split
    · show _ = (b.pairs (z 0)).elim _ _
      cases b.pairs (z 0) <;> rfl
    · rw [Functor.map_map]; rfl
  rcases x with ⟨id, i, j, n⟩ | x | x | x
  · rw [Bureau.serve, Bureau.serve]; split; exacts [rfl, pad ..]
  · cases x <;> rw [Bureau.serve, Bureau.serve]
    · exact Functor.map_map ..
    · rw [read_wipe]; exact Functor.map_map ..
    · rfl
    · simp only [show 1 ≤ l by omega, show 1 ≤ l' by omega, true_and]
      split_ifs
      exacts [rfl, Functor.map_map .., Functor.map_map ..]
    · split; exacts [rfl, pad ..]
    · split; exacts [rfl, pad ..]
  · cases x <;> rw [Bureau.serve, Bureau.serve]
    · simp only [Bureau.look, Functor.map_map, show ¬ 4 ≤ l by omega, show ¬ 4 ≤ l' by omega, false_and]; rfl
    · simp only [Bureau.make, Functor.map_map, two, two', if_true, show ¬ 6 ≤ l by omega, show ¬ 6 ≤ l' by omega, false_and]; rfl
    · exact show_wipe b two low two' low' _
    · rfl
  · cases x <;> rw [Bureau.serve, Bureau.serve]
    · rw [read_wipe]; exact Functor.map_map ..
    all_goals rfl
theorem opening_wipe (k w id i) :
    (fun r => (r.1, wipe f g r.2)) <$> (desk (V := V) C l).opening k w id i b = (desk C l').opening k w id i (wipe f g b) := by
  simp only [desk, settle_low (show l < 5 by omega), settle_low (show l' < 5 by omega), map_pure, Prod.mk.eta, bind_pure]
  exact show_wipe b two low two' low' _
omit two low two' low'
theorem opening_via (low : l < 5) (k w id i) : ((desk (V := V) C l).opening k w id i b).via r = (desk C l).opening k w id i b := by
  simp only [desk, settle_low low, map_pure, Prod.mk.eta, bind_pure]; exact show_via ..
/-- Forgets what was measured, and keeps where. -/
def blank : Bureau Γ → Bureau Γ := wipe (fun t x => (t x).map fun _ => none) id
theorem hold_deaf (k id S cms) : blank <$> b.hold (V := V) 3 k id S cms = ((blank b).hold 3 k id S cms).via deaf := by
  simp only [Bureau.hold, le_refl, if_true]
  generalize S.toList = L
  induction L generalizing b with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldlM_cons, List.foldlM_cons, _root_.map_bind, via_bind]
    simp only [ih]
    unfold Lists.find
    have e : (blank b).made (k, id, i) = some (cms i) ∨ (blank b).found ((k, id, i), cms i) ≠ none ↔
        b.made (k, id, i) = some (cms i) ∨ b.found ((k, id, i), cms i) ≠ none := by simp [blank, wipe]
    by_cases c : b.made (k, id, i) = some (cms i) ∨ b.found ((k, id, i), cms i) ≠ none
    · rw [if_pos c, if_pos (e.2 c)]; rfl
    · rw [if_neg c, if_neg (mt e.1 c)]
      refine congrArg (Prog.ask (Call.extract _)) (funext fun y => congrArg (fun s => Prog.via deaf (List.foldlM _ s L)) ?_)
      simp only [blank, wipe, _root_.id, Bureau.mk.injEq, Lists.mk.injEq, true_and, and_true]
      funext x; simp only [update_apply]; split <;> rfl
theorem abs_deaf : Desk.Abs (desk (V := V) C 3) ((desk C 3).via deaf) blank where
  serve x b := (serve_wipe (l := 3) (l' := 3) b (by omega) (by omega) (by omega) (by omega) x).trans (serve_via (l := 3) _ passes_deaf x).symm
  read b z := (congrArg lifted (read_wipe b z).symm).trans (passes_deaf.slot (slot_read ..)).symm
  hash := rfl
  session := funext fun z => (passes_deaf.slot (slot_session z)).symm
  own := rfl
  hold k id S cms b := hold_deaf b k id S cms
  opening k w id i b := (opening_wipe (l := 3) (l' := 3) b (by omega) (by omega) (by omega) (by omega) k w id i).trans
    (opening_via (l := 3) _ (by omega) k w id i).symm
/-- Forgets all that was measured. -/
def bare : Bureau Γ → Bureau Γ := wipe (fun _ _ => none) fun _ => ∅
theorem hold_mute (k id S cms) : bare <$> (b.hold (V := V) 3 k id S cms).via mute = pure (bare b) := by
  simp only [Bureau.hold, le_refl, if_true]
  generalize S.toList = L
  induction L generalizing b with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldlM_cons, via_bind, _root_.map_bind]
    simp only [ih]
    unfold Lists.find
    split <;> rfl
theorem abs_mute : Desk.Abs ((desk (V := V) C 3).via mute) (desk C 2) bare where
  serve x b := (congrArg _ (serve_via (l := 3) _ passes_mute x)).trans (serve_wipe (l := 3) (l' := 2) b (by omega) (by omega) (by omega) (by omega) x)
  read b z := (passes_mute.slot (slot_read ..)).trans (congrArg lifted (read_wipe b z).symm)
  hash := rfl
  session := funext fun z => passes_mute.slot (slot_session z)
  own := rfl
  hold k id S cms b := hold_mute b k id S cms
  opening k w id i b := (congrArg _ (opening_via (l := 3) _ (by omega) k w id i)).trans
    (opening_wipe (l := 3) (l' := 2) b (by omega) (by omega) (by omega) (by omega) k w id i)
variable {Qa Qs Qr : ℕ} (u : Setup Γ)
theorem blind (𝒜 : Quantal (scheme₂ Γ) V) (i) : Extract.Blind ((world C Qa Qs Qr 3 u).player 𝒜 i) := by
  have e := (abs_deaf (C := C)).player (C := C) (Qa := Qa) (Qs := Qs) (Qr := Qr) (start := opens C 3 u) (fin := clean) (fin' := clean) (u := u) (fun _ _ => rfl) 𝒜 i
  rw [world_eq]
  refine e ▸ Extract.blind_serve (fun x s => ?_) (fun x s => ?_) _ _
  exacts [Desk.host_via deaf x s ▸ deaf_via _, Desk.last_via deaf x s ▸ deaf_via _]
theorem run_mute (p) : ((world (V := V) C Qa Qs Qr 3 u).run p).via mute = (world C Qa Qs Qr 2 u).run p := by
  have e : opens C 2 u = bare (opens C 3 u) := by simp [opens, bare, wipe]
  rw [world_eq, world_eq, e]
  refine .trans ?_ ((abs_mute (C := C)).run (C := C) (Qa := Qa) (Qs := Qs) (Qr := Qr) (start := opens C 3 u) (fin := clean) (fin' := clean) (u := u) (fun _ _ => rfl) p)
  rw [Extract.Front.run, via_bind, via_serve]
  exact congrArg₂ (· >>= ·) (congrArg (Prog.serve · p _) (funext fun x => funext fun s => (Desk.host_via (D := desk C 3) mute x s).symm))
    (funext fun r => (Desk.last_via (D := desk C 3) mute r.1 r.2).symm)
theorem rare : Extract.Rare (mark₂ (Γ := Γ)) (1 / 2 ^ 512) := by
  refine ⟨by positivity, fun c τ => ?_⟩
  rw [Textbook.pr_eq]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have := mean_unif_set ({τ.2} : Set Dig) 1 (by simp)
  rw [card_Dig] at this
  refine le_trans (Common.mean_mono _ fun y _ => ?_) (this.trans_eq ?_)
  · by_cases e : mark₂ c y = τ
    · simp [Textbook.ind, e, ← e, mark₂]
    · simp [Textbook.ind, e]
  · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; simp
end Seeds.Measure
open Seeds.Measure

theorem measured : Measured := by
  intro Γ C n Qr Z V _ ν 𝒜 q d h M row _ cnt
  let t : Extract.Player 𝒜.S (Cell₂ Γ) (Label Γ × Dig) Dig (Ground (Γ := Γ) V) Prop :=
    .draw (setup Γ) fun u => (world C n.Qa n.Qs Qr 3 u).player 𝒜 (handed C u)
  have fits : Extract.Fits (fun _ => true) 1 q d (poolReads h M) (2 ^ 6 * (M + 1)) t :=
    ⟨fun u _ => (fits_player row u cnt _).1.mono (fun _ => id) le_rfl le_rfl (by unfold poolReads; omega), fun u _ => (fits_player row u cnt _).2⟩
  have := (((Extract.mixed.1 _ _ _ _ _ _ _ mark₂ t 𝒜.start _ 1 q d _ _ _ (Env.random (laws ν)) cnt.1.1 fits rare
    (Lifting.tabled_random _ _)).1 fun u => blind u 𝒜 _) id).2.1
  have pr (p : PMF Prop) : Textbook.pr p id = (p True).toReal := by rw [Textbook.pr_eq, ← mean_ind_true]; rfl
  rw [pr, pr, add_zero] at this
  refine le_of_eq_of_le (congrArg _ ?_) (this.trans_eq ?_)
  · refine congrArg (fun p : PMF Prop => (p True).toReal) ?_
    refine (Env.law_sample_seq ..).trans (.trans (congrArg _ (funext fun u => ?_)) (Env.law_sample_seq ..).symm)
    have a := ((Extract.fronts _ _ _ _ _ _ _ _ _ _ (fun _ => mark₂) (world C n.Qa n.Qs Qr 3 u) 𝒜 isCall _ 1 q d h M cnt.1 cnt.2 (answers u)).2.2.1
      (handed C u))
    refine .trans ?_ (law_aside _ _ _ a).symm
    rw [← run_mute, via_via]
    refine congrArg (fun r => Env.law _ (aside _ (Prog.via r _))) (funext fun x => ?_)
    cases x <;> rfl
  · rw [mul_one_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_succ]; rfl

end Glaze.Game.Quantum.Pool
