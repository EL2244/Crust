import RobustTables.Witness.JoinedBlame.Reach
import RobustTables.Witness.Joined.PlayedShown

/-! # Blame with joined accounts: on the network, points on `û` may read `e_u` -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit Bench
open Firm.Joint (Net Dossier ending noted fails Adds Gathers)
open RobustTables.Knitting (Fns Hid)
open RobustTables.Sworn (Keys)
set_option linter.unusedSectionVars false
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {ε : ℝ} {n : Name} {K : Finset Name}
namespace Hearing
open Clerk Fellow
open RobustTables.Witness.Run (blankKnown blankOffer)

/-- A rule for points on `û`, by the attempt and its `e_u`. -/
abbrev Rule (p : Profile) := Name → (Fin 256 → Short) → Fin 256 → p.Party → Fp
variable (φ : Rule p)
/-- The points that the rule gives. All others are zero. -/
def points (X : Firm p) (φ : Rule p) (a : Name) (e : Fin 256 → Short) : Named X.R := { second := fun i j => X.R.up (φ a e i j) }
/-- The value `e`, kept as the first reply of a view. -/
def kept (e : Fin 256 → Short) : J.R.Sight := ⟨default, default, [(.first (fun _ => e) ∅, 0)]⟩
variable (J C) in
/-- The cheaters that take part in runs, but that they keep the value which the making of a nonce shows, and name their points on `û` by the rule from it. -/
@[reducible] def heeding (U : Sets p.Party p.f) : J.Cheats C := ⟨Option J.R.Sight, none, fun
  | .word (.hear (.nonce ..) r), _ => pure ((), some (kept (r.getD 0)))
  | .word (.name (some (.attempt a))), s => pure ((points X φ a ((recalled s).first.1 a), 0), s)
  | x, s => (rooted (fellow J C U)).act x s⟩
theorem talks_heeding (k u said m N) : talks (heeding J C φ U) n K k u said m N = talks (rooted (fellow J C U)) n K k u said m N := by
  induction k generalizing u said m N with
  | zero => rw [talks, talks]; rfl
  | succ k ih =>
    have e (u said) : talks (heeding J C φ U) n K k u said = talks (rooted (fellow J C U)) n K k u said := funext₂ (ih u said)
    rw [talks, talks]
    simp only [e]; rfl
theorem run_heeding (N) : Knit.run (heeding J C φ U) n K N = Knit.run (rooted (fellow J C U)) n K N := by
  simp only [Knit.run, Knit.opening, talks_heeding]; rfl
/-- The record of the holders has the points of the rule on the true `e_u`, for the attempts in `D`. -/
def Read (D : Set Item) (v : Run.World J.R C) : Prop := ∀ a, .attempt a ∈ D →
  (v.1.1.1.at' (some (.attempt a))).second = fun i j => X.R.up (φ a (v.1.1.2.2.nonces a).reply i j)
variable {φ}
theorem trimmed_points (ok : X.Ok ε) (a e) : Ledger.trimmed (.name (some (.attempt a)) (J.placed (some (.attempt a)) (points X φ a e)) 0 : X.Move) =
    .name (some (.attempt a)) (J.placed (some (.attempt a)) (points X φ a e)) 0 := by
  simp only [Ledger.trimmed, placed, points, ok.rings.back]
  congr 2 <;> funext <;> simp
/-- The making of a nonce shows the true `e_u`. -/
theorem nonce_shows {a : Name} {pre : Run.World J.R C → Prop} (h : ∀ v, pre v → v.1.1.2.1.desk.book.key = some key.pub ∧ .attempt a ∉ v.1.1.2.1.desk.book.made) :
    Goes U w Q key g t pre (does (.move (.inl (.late (.call (.nonce a 0) fun _ => {}))))) fun r v => r.map (·.1) = some (some (v.1.1.2.2.nonces a).reply) := by
  rintro ⟨⟨⟨⟨F, W, V⟩, T⟩, S⟩, K, O⟩ b e
  refine on_plain (x := .late (.call (.nonce a 0) _)) id fun v hv r hr => ?_
  simp only [Bench.settled, Course.shownMoved, Run.move_eq] at hv
  obtain ⟨z, hz, rfl⟩ := (Controls.nonce_ends (r := {}) (C := C) (C' := U.1) (Q := Q) (G := (fixedOf w g).G) (known := 0) (h _ e)).1 hv
  obtain rfl := eq_of_heq hr
  simp only [Vault.answer, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at hz
  obtain ⟨x, -, u, -, μ, -, rfl⟩ := hz
  clear hv hr
  simp only [update_self]
  rfl
theorem Goes.and {β : Type} {pre : Run.World J.R C → Prop} {c : J.Player C β} {P P' : β → Run.World J.R C → Prop} (h : Goes U w Q key g t pre c P) (h' : Goes U w Q key g t pre c P') :
    Goes U w Q key g t pre c fun a v => P a v ∧ P' a v := fun u b e => (h u b e).and (h' u b e)
variable {D : Set Item} {st : p.Party → Name → Firm.Stage}
/-- The state after an item was made, before it is named. -/
def Made (φ : Rule p) (key : Key) (D : Set Item) (st : p.Party → Name → Firm.Stage) (y : Item) (v : Run.World J.R C) : Prop := ∀ m : Named X.R, m.x₁ = 0 ∧ m.x₂ = 0 →
  (∀ a, y = .attempt a → m.second = fun i j => X.R.up (φ a (v.1.1.2.2.nonces a).reply i j)) →
  Run.Ends {} U Q key (fixedOf w g) (fun _ v => (Clerk.Laid key (insert y D) v ∧ v.1.1.1.stage = st) ∧ Read φ (insert y D) v) (Run.mv (.name (some y) (J.placed (some y) m) 0)) v
theorem made_ends {y : Item} (fresh : y ∉ D) {v : Run.World J.R C} (h : (Clerk.Laid key D v ∧ v.1.1.1.stage = st) ∧ Read φ D v) :
    Run.Ends {} U Q key (fixedOf w g) (fun _ => Made (U := U) (w := w) (Q := Q) (g := g) φ key D st y) (Run.calling (Run.making y)) v := by
  obtain ⟨⟨⟨F, W, V⟩, _⟩, _⟩ := v
  obtain ⟨⟨⟨h, rfl, rfl⟩, rfl⟩, rd⟩ := h
  refine Run.on_make ⟨h.keyed, h.made ▸ fresh⟩ fun _ V' same now m z sec => Run.ends_mv fun x hx => ?_
  have new : F.names (some y) = none ∧ ∀ z ∈ some y, z ∈ (MoulinTables.Witness.made y W.desk.book).made :=
    ⟨by_contra fun c => fresh ((h.names.2 y).1 c), by simp [MoulinTables.Witness.made]⟩
  obtain ⟨m', k, e, z', sec'⟩ : ∃ (m' : Named X.R) (k : _), x = ((), { F with names := update F.names (some y) (some m'), points := k },
      { W with desk := { W.desk with book := MoulinTables.Witness.made y W.desk.book } }, V') ∧ (m'.x₁ = 0 ∧ m'.x₂ = 0) ∧ m'.second = m.second := by
    rcases y with _ | _ | _ <;>
    · simp only [Course.moved, placed, Firm.move, Front.note, if_pos new, fixed_pure, PMF.mem_support_pure_iff] at hx
      exact ⟨_, _, hx, z, rfl⟩
  rw [e]
  refine ⟨⟨⟨⟨h.keyed, congrArg (insert y) h.made, ⟨by simpa using h.names.1, fun x => ?_⟩, fun a => ?_, h.calm, fun a ha => ?_⟩, rfl, rfl⟩, rfl⟩, fun a ha => ?_⟩
  · by_cases c : x = y
    · simp [c]
    · simpa [c] using h.names.2 x
  · by_cases c : .attempt a = y
    · subst c; simpa [Front.at'] using z'
    · simpa [Front.at', c] using h.zero a
  · by_cases c : y = .attempt a
    · exact now a c
    · simpa [Course.trueUnder, Run.trueReply, same a c] using h.true a (ha.resolve_left (Ne.symm c))
  · by_cases c : y = .attempt a
    · subst c; simpa [Front.at', sec'] using sec a rfl
    · simpa [Front.at', Ne.symm c, same a c] using rd a (ha.resolve_left (Ne.symm c))
/-- One item is made and named. -/
theorem item_goes (ok : X.Ok ε) {y : Item} (fresh : y ∉ D) {N : J.Net (heeding J C φ U).σ} (hN : Blank (heeding J C φ U) D N) :
    Goes U w Q key g t (fun v => (Clerk.Laid key D v ∧ v.1.1.1.stage = st) ∧ Read φ D v) (do naming (heeding J C φ U) (some y) (← making (heeding J C φ U) y N))
      fun r v => Blank (heeding J C φ U) (insert y D) r.2 ∧ (Clerk.Laid key (insert y D) v ∧ v.1.1.1.stage = st) ∧ Read φ (insert y D) v := by
  have named {M : J.Net (heeding J C φ U).σ} (hM : Blank (heeding J C φ U) D M) {m : Named X.R} (say : tell (heeding J C φ U) (.word (.name (some y))) M = pure ((m, 0), M))
      (trim : Ledger.trimmed (.name (some y) (J.placed (some y) m) 0 : X.Move) = .name (some y) (J.placed (some y) m) 0) {pre P : Run.World J.R C → Prop}
      (h : ∀ v, pre v → Run.Ends {} U Q key (fixedOf w g) (fun _ => P) (Run.mv (.name (some y) (J.placed (some y) m) 0)) v) :
      Goes U w Q key g t pre (naming (heeding J C φ U) (some y) M) fun r v => Blank (heeding J C φ U) (insert y D) r.2 ∧ P v := by
    rw [Knit.naming, say, pure_bind]
    exact Goes.bind (mid := fun _ => P) (Goes.move ⟨id, trim⟩ h) fun _ => Goes.pure fun _ e =>
      ⟨⟨⟨names_note _ _ _ _ _ (.inr hM.1.1), fun x hx => names_note _ _ _ _ _ (hx.imp (congrArg some) (hM.1.2 x))⟩, hM.2⟩, e⟩
  have other (ne : ∀ a, y ≠ .attempt a) (e : making (heeding J C φ U) y N = Prod.snd <$> aloud (rooted (fellow J C U)) (Run.making y) N)
      (say : tell (heeding J C φ U) (.word (.name (some y))) N = pure (({}, 0), N)) : Goes U w Q key g t (fun v => (Clerk.Laid key D v ∧ v.1.1.1.stage = st) ∧ Read φ D v)
      (do naming (heeding J C φ U) (some y) (← making (heeding J C φ U) y N))
      fun r v => Blank (heeding J C φ U) (insert y D) r.2 ∧ (Clerk.Laid key (insert y D) v ∧ v.1.1.1.stage = st) ∧ Read φ (insert y D) v := by
    rw [e]
    refine Goes.bind (mid := fun M v => M = N ∧ Made (U := U) (w := w) (Q := Q) (g := g) φ key D st y v)
      (Goes.map (aloud_goes (n := 0) meek_fellow (post := fun _ => Made (U := U) (w := w) (Q := Q) (g := g) φ key D st y) fun v k => (made_ends fresh k).mono fun _ _ c _ _ => c)) fun M => Goes.fact ?_
    rintro v ⟨rfl, k⟩
    exact named hN say (trimmed_laid _) fun _ c => c ▸ k {} ⟨rfl, rfl⟩ fun a c => (ne a c).elim
  cases y with
  | kit κ => exact other nofun rfl rfl
  | coin c => exact other nofun rfl rfl
  | attempt a =>
    have e : making (heeding J C φ U) (.attempt a) N = (fun r : Option ((Call.nonce a 0 : Call p).Reply × Option (Message X.R × Tags)) =>
        { N with own := some (kept (((r.map (·.1)).getD none).getD 0)) }) <$> does (.move (.inl (.late (.call (.nonce a 0) fun _ => {})))) := by
      rw [Knit.making]
      show Prod.snd <$> aloud _ (.nonce a 0) N = _
      rw [Knit.aloud, Knit.signers, Firm.signers, passed_play, bind_map_left, _root_.map_bind, ← bind_pure_comp]
      rfl
    rw [e, bind_map_left]
    refine Goes.bind (Goes.and (Goes.shown (post := fun _ => Made (U := U) (w := w) (Q := Q) (g := g) φ key D st (.attempt a)) ⟨id, rfl⟩ fun v k => (made_ends fresh k).mono fun _ _ c _ _ => c)
      (nonce_shows fun v k => ⟨k.1.1.1.keyed, k.1.1.1.made ▸ fresh⟩)) fun r => Goes.fact fun v ⟨k, true'⟩ => ?_
    rw [true']
    exact named (M := { N with own := some (kept (v.1.1.2.2.nonces a).reply) }) hN (m := points X φ a (v.1.1.2.2.nonces a).reply) rfl (trimmed_points ok ..)
      fun _ c => c ▸ k (points X φ a (v.1.1.2.2.nonces a).reply) ⟨rfl, rfl⟩ fun _ c => by cases c; rfl
/-- The order that makes the items. -/
theorem stock_heard (ok : X.Ok ε) {l : List Item} (nd : l.Nodup) (new : ∀ y ∈ l, y ∉ D) {s : (Name → X.R.Slot) × J.Net (heeding J C φ U).σ} (hN : Blank (heeding J C φ U) D s.2) :
    Goes U w Q key g t (fun v => (Clerk.Laid key D v ∧ v.1.1.1.stage = st) ∧ Read φ D v) (l.foldlM (fun (s : (Name → X.R.Slot) × J.Net (heeding J C φ U).σ) y => do
      let (t, N) ← naming (heeding J C φ U) (some y) (← making (heeding J C φ U) y s.2); pure (fun a => if y = .attempt a then t else s.1 a, N)) s)
      fun r v => Blank (heeding J C φ U) (D ∪ {y | y ∈ l}) r.2 ∧ (Clerk.Laid key (D ∪ {y | y ∈ l}) v ∧ v.1.1.1.stage = st) ∧ Read φ (D ∪ {y | y ∈ l}) v := by
  induction l generalizing D s with
  | nil => exact Goes.pure fun _ e => ⟨by simpa using hN, by simpa using e⟩
  | cons y l ih =>
    obtain ⟨hy, nd⟩ := List.nodup_cons.1 nd
    have e : D ∪ {x | x ∈ y :: l} = insert y D ∪ {x | x ∈ l} := by ext; simp [or_assoc, or_left_comm]
    rw [List.foldlM_cons, e]
    refine Goes.bind (mid := fun r v => Blank (heeding J C φ U) (insert y D) r.2 ∧ (Clerk.Laid key (insert y D) v ∧ v.1.1.1.stage = st) ∧ Read φ (insert y D) v) ?_ fun r => Goes.fact fun v k =>
      (ih nd (fun x hx c => c.elim (fun e => hy (e ▸ hx)) (new x (List.mem_cons_of_mem _ hx))) k.1).mono (fun _ c => c ▸ k.2) fun _ _ => id
    rw [← LawfulMonad.bind_assoc]
    exact Goes.bind (item_goes ok (new y List.mem_cons_self) hN) fun _ => Goes.pure fun _ => id
/-- The orders for the key and for the items of a batch. -/
def making' (Z : J.Cheats C) (n : Name) : J.Player C (J.Net Z.σ) := do
  let (_, N) ← network Z (.inr .key) { own := Z.start }
  Prod.snd <$> network Z (.inr (.make n)) N
theorem making_goes (ok : X.Ok ε) (hk : KeyTest key.2) : Goes U w Q key g t (· = Run.World.first J.R C) (making' (heeding J C φ U) n) fun M v =>
    Blank (heeding J C φ U) (itemsOf X n) M ∧ (Clerk.Laid key (itemsOf X n) v ∧ v.1.1.1.stage = fun _ _ => .fresh) ∧ Read φ (itemsOf X n) v :=
  Goes.bind (key_goes (Z := rooted (fellow J C U)) (N := { own := none }) (n := n) meek_fellow hk ⟨rfl, id⟩) fun r₀ => Goes.fact fun v₀ ⟨_, b₀, k₀⟩ => Goes.map
    ((stock_heard ok (ok.items n).1 (D := ∅) (by simp) (s := (fun _ => default, r₀.2)) b₀).mono (fun _ e => e ▸ ⟨k₀, nofun⟩) fun _ _ => id)
theorem leadUp_heard (ok : X.Ok ε) (hk : KeyTest key.2) :
    Goes U w Q key g t (· = Run.World.first J.R C) (leadUp (heeding J C φ U) n) fun M v => Blank (heeding J C φ U) (itemsOf X n) M ∧ Unoffered key n v := by
  have all : ∀ y ∈ X.items n, y ∈ itemsOf X n := fun _ => .inr
  have m : Meek (rooted (fellow J C U)) n := meek_fellow
  have e : leadUp (heeding J C φ U) n = making' (heeding J C φ U) n >>= fun N => (do
      let (_, N) ← network (rooted (fellow J C U)) (.inr (.settle n none)) N
      let (_, N) ← network (rooted (fellow J C U)) (.inr (.round (X.crew n) (.lock n))) N
      Prod.snd <$> network (rooted (fellow J C U)) (.inr (.notice (X.crew n) (.ready n))) N) := by
    simp only [leadUp, making', LawfulMonad.bind_assoc, bind_map_left]; rfl
  rw [e]
  refine Goes.bind (making_goes ok hk) fun N₁ => Goes.fact fun v₁ c₁ => ?_
  obtain ⟨b₁, k₁, -⟩ := c₁
  rw [Knit.network, m.settle, pure_bind]
  dsimp only
  rw [if_neg (by simp), pure_bind]
  refine Goes.bind ((lock_goes m all b₁).mono (fun _ e => e ▸ k₁) fun _ _ => id) fun r₂ => Goes.fact fun v₂ ⟨_, b₂, k₂⟩ => ?_
  exact Goes.map ((ready_goes m all).mono (fun _ e => e ▸ k₂) fun _ _ e => ⟨e.1 ▸ b₂, e.2⟩)
end Hearing
open Clerk Fellow Hearing
variable (fine : X.Fine C U.1 ε) (hk : KeyTest key.2) (φ : Rule p) (w : Hid J C) (Q : ℕ) (g : Fns J C) (t : J.Streams C) (b : Keys J.Y)
include fine hk

/-- **On the network the cheaters hear the true `e_u` before they name the points of an attempt.** The network carries out the orders for the key and for the items of a batch. The cheaters
name their points on `û` by any rule from what they have heard. The record of the holders then has, for each attempt, the points that the rule gives on the true `e_u`. -/
theorem joined_points_heard (n : Name) : ∀ y ∈ (Bench.run U w Q key g t (making' (heeding J C φ U) n) (State.first J C) b).support, let s := y.1.2.1.1.1
    ∀ a ∈ X.attempts n, (s.1.at' (some (.attempt a))).second = fun i j => X.R.up (φ a (s.2.2.nonces a).reply i j) := by
  intro y hy s a ha
  refine (making_goes fine.ok hk _ b rfl y hy).2.2 a (.inr ?_)
  obtain ⟨z, hz, e⟩ := List.mem_filterMap.1 ha
  cases z <;> simp_all
/-- **The run passes beside cheaters whose points on `û` read `e_u`.** The same cheaters, on a batch with no fold, go on with a root at the lock and with what their named zeros give in the run. The
order on a set `K` of attempts reports no event and notes nobody, the run is not broken, and all honest preparers have passed with `K`. -/
theorem joined_passes_heard (ok : J.R.Ok) (flat : J.R.blocks n = none) (sub : K ⊆ (X.attempts n).toFinset) : let Z := heeding J C φ U
    ∀ y ∈ (Bench.run U w Q key g t (leadUp Z n >>= network Z (.inr (.settle n (some K)))) (State.first J C) b).support, let F := y.1.2.1.1.1.1
      y.1.1.1 = none ∧ y.1.1.2.off = ∅ ∧ ¬ y.1.1.2.stalled ∧ ¬ y.1.2.1.1.2.2 ∧ F.chosen n = some K ∧ ∀ j ∈ X.crew n \ C, F.stage j n = .passed := fun y hy => by
  have all : Goes U w Q key g t (· = Run.World.first J.R C) (leadUp (heeding J C φ U) n >>= network (heeding J C φ U) (.inr (.settle n (some K)))) fun r v =>
      r.1 = none ∧ r.2.off = ∅ ∧ ¬ r.2.stalled ∧ Run.Passed n (fun _ => K) (X.crew n \ C) v := by
    refine Goes.bind (leadUp_heard fine.ok hk) fun M => Goes.fact fun _ e => (from_unoffered (Z := heeding J C φ U) rfl fun μ => ?_).mono (fun _ c => c ▸ e.2) fun _ _ => id
    rw [run_heeding, run_rooted]
    refine (beside_goes fine ok flat sub).mono (fun _ => id) ?_
    rintro _ _ ⟨⟨s, rfl⟩, c⟩
    exact ⟨rfl, e.1.2.1, e.1.2.2, c⟩
  obtain ⟨a, c, d, h⟩ := all _ b rfl y hy
  obtain ⟨j₀, h₀⟩ := card_pos.1 (show 0 < #(X.crew n \ C) by
    have := Passes.wide fine.ok U.2 (b := n); have := le_card_sdiff C (X.crew n); have := card_le_card fine.sub; have := fine.card; omega)
  obtain ⟨K₁, e⟩ := Option.ne_none_iff_exists'.1 (h.done j₀ h₀).1
  obtain ⟨_, -, rfl⟩ := h.first K₁ e
  exact ⟨a, c, d, fun c => (h.broken.1 c).elim fun _ x => x.2 e, e, fun j hj => (h.done j hj).2 e⟩

end RobustTables.Witness.Knitted
