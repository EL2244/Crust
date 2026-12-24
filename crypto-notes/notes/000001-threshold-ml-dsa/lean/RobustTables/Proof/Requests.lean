import RobustTables.Statement.Requests
import RobustTables.Proof.Ahead.Bare.Counts
import RobustTables.Proof.After.Counts
import RobustTables.Proof.Ends.Counts
import MoulinTables.Proof.Counts

/-! # The calls of the forger, counted by requests -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Function Classical Firm
open MoulinCores (Costs costs_iff bits)
open MoulinTables.Wire.Ends (Brief Tally.each Tally.mapM Tally.serve Tally.mapped costs_look costs_secrets costs_fake costs_unlock costs_foldlM)
namespace Requests
variable {p : Profile} {X : Firm p} {α : Type} (C C' : Finset p.Party) (Q : ℕ)

/-- A step of the book on another call makes no call of the hash, of Commit or of a complete list. -/
theorem light {c : Bytes ⊕ Ask p → ℕ} (hc : ∀ y, (∀ a D s, y ≠ .commit a D s) → (∀ l, y ≠ .complete l) → c (.inr y) = 0) {x : Call p} (hx : Hashes x = false)
    (B : Book p) : Costs c (Book.step C C' Q x B) 0 := by
  have v (y : Ask p) (h₁ h₂) : Costs c (vault y) 0 := Costs.call (hc y h₁ h₂).le
  unfold Book.step
  split
  · cases x with
    | commit | list | step => cases hx
    | nonce | kit | coin => simp only [Book.act]; exact Costs.ite trivial (v _ (fun _ _ _ e => by cases e) (fun _ e => by cases e)).map
    | plus => exact (v _ (fun _ _ _ e => by cases e) (fun _ e => by cases e)).map
    | ask m =>
      simp only [Book.act]
      cases B.records m with
      | none => trivial
      | some r =>
        simp only [Option.elim]
        split
        · exact Costs.ite (v _ (fun _ _ _ e => by cases e) (fun _ e => by cases e)).map trivial
        · trivial
    | _ => trivial
  · split
    · exact Costs.ite trivial (v _ (fun _ _ _ e => by cases e) (fun _ e => by cases e)).map
    · trivial

/-- The prices of calls, layer by layer. -/
def onCalls : Bytes ⊕ Call p → ℕ | .inl _ => 1 | .inr x => 544 * (Hashes x).toNat
def onBase : Bytes ⊕ Base p → ℕ | .inl _ => 1 | .inr (.call x) => 544 * (Hashes x).toNat | _ => 0
def onWire : Wire.Move X.R → ℕ | .commit .. => 1088 | .call x _ => 1088 * (Hashes x).toNat | _ => 0
def onLow : Bytes ⊕ X.Low → ℕ | .inl _ => 1 | .inr (.wire x) => onWire x | _ => 0
def onStep : X.Step → ℕ | .call x _ => 1088 * (Hashes x).toNat | _ => 0
def onMid : Bytes ⊕ X.Mid → ℕ | .inl _ => 1 | .inr (.late x) => onStep x | .inr (.commit ..) => 1088 | _ => 0
def onMoves : Bytes ⊕ X.Move → ℕ | .inl _ => 1 | .inr x => 1088 * x.Requests.toNat

theorem costs_forger {A : Adversary p (Bytes × Sig)} {n} (hA : Costs onCalls A n) (k : Public) : Costs (fun _ => 1) (forger C C' Q A k) n := by
  have one : Costs Counted.price (around C C' Q A) n := by
    refine Counted.serve_kept (I := Counted.Short) ?_ hA _ fun _ _ _ e => nomatch e
    rintro (x | x) B i
    · exact ⟨(Costs.call le_rfl).map, Counted.leaves_map fun _ => i⟩
    · have all : Costs Counted.price (Book.step C C' Q x B) 544 ∧ Leaves (Counted.Short ·.2) (Book.step C C' Q x B) := by
        unfold Book.step
        split
        · exact Counted.act_kept (j := 1) (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
            (fun x => by cases x <;> simp [Counted.price]) le_rfl _ x i
        · split
          · split_ifs; exacts [⟨trivial, i⟩, ⟨(Costs.call (by simp [Counted.price])).map, Counted.leaves_map fun _ => i⟩]
          · exact ⟨trivial, i⟩
      refine ⟨?_, all.2⟩
      show Costs _ (Book.step C C' Q x B) (544 * (Hashes x).toNat)
      cases hx : Hashes x
      · exact light C C' Q (fun y h₁ h₂ => by cases y <;> first | rfl | exact (h₁ _ _ _ rfl).elim | exact (h₂ _ rfl).elim) hx B
      · exact all.1
  exact (Costs.serve (Counted.costs_simHost k) one.map _).map

theorem costs_bare {A : BasePlayer p α} {n} (hA : Costs onBase A n) : Costs onCalls (bare A) n := by
  rw [Bare.bare_eq]
  refine Costs.map (After.costs_aside _ (Costs.serve ?_ hA _))
  rintro (z | x | y | m) ⟨⟨U, said⟩, made⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · simp only [Bare.bareHost]; split_ifs
    · exact ⟨le_rfl, fun _ => trivial⟩
    · trivial
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · trivial

theorem costs_copy (F : Finset p.Party) (x : Call p) (r) {B : Book p} (h : Brief B) :
    Costs (Sum.elim onCalls fun _ => 0) (copy (R := X.R) C Q F x r B) (544 * (Hashes x).toNat) := by
  have a : Costs (fun | .inl _ => 1 | _ => 0) (Book.step C F Q x B) (544 * (Hashes x).toNat) := by
    cases hx : Hashes x
    · exact light C F Q (fun _ _ _ => rfl) hx B
    · exact (Wire.Ends.costs_step C F Q (j := 1) (u := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => rfl) h x).1
  refine Costs.via ?_ a
  rintro (z | z)
  · exact Costs.call le_rfl
  · cases z <;> cases x <;> first | trivial | exact Costs.call le_rfl
theorem costs_relay (x : Wire.Move X.R) (W : Desk X.R) (M : Notes X.R) (h : Brief W.book) :
    Costs (Sum.elim onCalls fun _ => 0) (relay C C' Q x (W, M)) (onWire x) := by
  have ps (x : Call p) : Costs (Sum.elim onCalls fun _ => 0) (pass (R := X.R) (.inr x)) (544 * (Hashes x).toNat) := Costs.call le_rfl
  have cp (F x r) := costs_copy (X := X) C Q F x r h
  cases x with
  | hash z =>
    refine Costs.map ?_
    cases M.set z with
    | none => exact costs_look _
    | some v => trivial
  | commit j a =>
    simp only [Wire.relay]
    refine Costs.ite (Costs.bind (a := 544) (b := 544) (ps (.commit a _)) (fun e => Costs.bind (b := 0) (cp C' (.commit a _) e) (fun o => ?_) le_rfl) le_rfl) trivial
    refine Costs.ite (Costs.bind (a := 0) (b := 0) (costs_fake C C' ..) (fun _ => ?_) le_rfl) ?_ <;> trivial
  | «show» j n i k =>
    simp only [Wire.relay]
    cases W.kitAt j n i with
    | none => trivial
    | some κ =>
      exact Costs.bind (a := 0) (b := 0) (costs_look _) (fun _ => Costs.ite (Costs.bind (a := 0) (b := 0) (ps (.reclaim j n i))
        (fun _ => (cp Finset.univ (.reclaim j n i) ()).map) le_rfl) trivial) le_rfl
  | call x named =>
    simp only [Wire.relay]
    refine Costs.ite (Costs.bind (b := 544 * (Hashes x).toNat) (ps x) (fun e => Costs.bind (b := 0) (cp C' x e) (fun o => ?_) le_rfl)
      (by show _ ≤ 1088 * _; omega)) trivial
    split
    · next j l chals _ =>
      refine Costs.bind (a := 0) (b := 0) (costs_fake C C' ..) (fun o => ?_) le_rfl
      cases l with
      | step v =>
        refine Costs.bind (a := 0) (b := 0) ((costs_foldlM (a := 0) (fun M i => Costs.ite
          (Costs.bind (a := 0) (b := 0) (ps (.ask _)) (fun z => ?_) le_rfl) ?_) _ _).le (by simp)) (fun _ => ?_) le_rfl
        · cases z with
          | none => trivial
          | some z => exact costs_unlock C C' ..
        · trivial
        · trivial
      | _ => trivial
    · trivial
theorem costs_wire (x : Wire.Move X.R) (W : X.Core) (M : Notes X.R) (h : Brief W.desk.book) (U : Spare) :
    let d := (fun r => (r.1, U, W.after r.2.1 x r.1, r.2.2)) <$> relayed (relay C C' Q x (W.desk, M))
    Costs (Sum.elim onBase fun _ => 0) d (onWire x) ∧ Leaves (Brief ·.2.2.1.desk.book) d := by
  refine ⟨Costs.map (Costs.via ?_ (costs_relay C C' Q x W.desk M h)),
    (Ends.Tallies.costs_wire C C' Q (c := fun _ => 0) (u := 0) (w := 0) (fun _ => le_rfl) (fun _ => le_rfl) x W M h U (n := 0) fun _ => le_rfl).2⟩
  rintro ((z | y) | z)
  exacts [Ends.Tallies.costs_base le_rfl, Ends.Tallies.costs_base le_rfl, costs_look z]
theorem costs_lower {A : X.LowPlayer α} {n} (hA : Costs onLow A n) : Costs onBase (lower C C' Q A) n := by
  refine Costs.map (Wire.Ends.costs_aside (Tally.serve (I := fun s : Spare × X.Core × Notes X.R => Brief s.2.1.desk.book) ?_ hA _ nofun))
  rintro (z | x | ⟨v, i, j, k⟩ | _ | ⟨j, m, i, k⟩ | y) ⟨U, W, M⟩ h
  · exact ⟨Costs.map (Ends.Tallies.costs_base le_rfl), Tally.mapped _ fun _ => h⟩
  · cases x with
    | call x named =>
      simp only [lowerMove]
      split
      · exact costs_wire C C' Q _ W M h _
      · exact ⟨trivial, h⟩
    | _ => exact costs_wire C C' Q _ W M h _
  · simp only [lowerMove, probed]
    have := costs_secrets (R := X.R) (Y := Two (fun _ => Out) Base.Reply) (c := onBase (p := p)) (.step v)
    generalize secretsOf (R := X.R) (A := Two (fun _ => Out) Base.Reply) (.step v) = d at this
    exact ⟨this.map.map.le (Nat.zero_le _), Tally.mapped _ fun _ => h⟩
  · exact ⟨trivial, h⟩
  · refine ⟨Costs.map ?_, Tally.mapped _ fun _ => h⟩
    simp only [peeked]
    cases W.seen j m with
    | none => trivial
    | some o =>
      exact Costs.ite ((costs_look _).bind (b := 0) (fun _ => Costs.ite (Costs.ite (Ends.Tallies.costs_base le_rfl) trivial) trivial) (Nat.zero_le _)) trivial
  · exact ⟨Costs.map (Ends.Tallies.costs_base (Nat.zero_le _)), Tally.mapped _ fun _ => h⟩

theorem costs_moving (μ : PMF Shift) {A : X.LowPlayer α} {n} (hA : Costs onLow A n) : Costs onLow (Firm.moving μ A) n := by
  refine Costs.via (fun x => ?_) hA
  split
  · exact (Costs.sample _ 0).bind (b := 0) (fun _ => Costs.call le_rfl) (Nat.zero_le _)
  · exact Costs.call le_rfl

section After
open After (priv costs_low costs_late costs_masks costs_ownTag costs_tags)
theorem costs_showing {β : Type} (j n i k) (W : X.Held) {f : Open p → Vec 5 Fq → X.AfterCode (β × X.Held)} (hf : ∀ o z, Costs (priv onLow) (f o z) 0) :
    Costs (priv onLow) (showing C' j n i k W f) 0 := by
  refine (costs_low (x := .core) le_rfl).bind (b := 0) (fun D => ?_) le_rfl
  cases D.seen j n with
  | none => trivial
  | some o =>
    have tail (z : Option (Vec 5 Fq)) : Costs (priv onLow) (z.elim (pure (none, W)) fun z => do
        let _ ← low (.wire (.show j n i k))
        (fun r => (some r.1, r.2)) <$> f o (places C' (D.desk.at' none) (D.desk.at' (some (.attempt (position o.view i).attempt))) 0 z (o.chals.getD i 0) j)) 0 := by
      cases z with
      | none => trivial
      | some z => exact (costs_low (n := 0) le_rfl).bind (b := 0) (fun _ => (hf ..).map) le_rfl
    exact Costs.ite (Costs.ite (tail _) ((costs_low (n := 0) le_rfl).bind tail le_rfl)) trivial
theorem costs_step (x : X.Step) (s : X.Held × After.Mail X) : Costs (priv onLow) (afterStep C C' x s) (onStep x) := by
  obtain ⟨W, mail⟩ := s
  have z {y : X.Low} (h : onLow (.inr y) = 0) : Costs (priv onLow) (low y) 0 := costs_low h.le
  cases x with
  | hash y => exact (z rfl).map
  | ask y =>
    cases y with
    | tag v i j k => exact (z rfl).bind (b := 0) (fun _ => Costs.map (Costs.ite (costs_ownTag C' ..) (costs_late ..))) le_rfl
    | _ => exact (costs_late ..).map
  | masks d => exact (costs_masks ..).map
  | pads l e => exact Costs.ite (costs_late ..).map trivial
  | probe v i j k => exact (z rfl).map
  | call x named =>
    refine Costs.ite ((costs_low le_rfl).bind (b := 0) (fun r => ?_) le_rfl) trivial
    split
    · exact (z rfl).bind (b := 0) (fun _ => (costs_late _ 0).bind (b := 0) (fun _ => (costs_tags C' ..).bind (b := 0) (fun _ => trivial) le_rfl) le_rfl) le_rfl
    · trivial
  | «show» j n i k => exact (z rfl).map
  | dispute j n t dl ch =>
    refine (z rfl).bind (b := 0) (fun D => ?_) le_rfl
    cases D.seen j n with
    | none => trivial
    | some o =>
      refine Costs.ite (Costs.ite (Costs.le (a := 0) ?_ le_rfl) (Costs.ite (Costs.le (a := 0) ?_ le_rfl) ((z rfl).bind (b := 0) (fun _ => ?_) le_rfl))) trivial
      all_goals
        refine Costs.ite ((z rfl).bind (b := 0) (fun _ => (costs_late _ 0).bind (b := 0) (fun _ => (costs_masks _ 0).bind (b := 0) (fun _ =>
          Costs.bind (a := 0) (b := 0) (Costs.map ((Tally.mapM (a := 0) (fun _ => (costs_late _ 0).map) _).le (by simp))) (fun _ =>
            Costs.bind (a := 16 * 0) (b := 0) (Tally.each fun _ => Costs.ite (z rfl) trivial) (fun _ => by trivial) le_rfl)
          le_rfl) le_rfl) le_rfl) le_rfl) trivial
  | sign j n l => trivial
  | pair j l d ψ ψ' => exact Costs.ite (costs_masks ..).map trivial
  | lanes j n i k s => exact (costs_showing C' _ _ _ _ _ fun _ _ => (costs_late _ 0).bind (b := 0) (fun _ => by trivial) le_rfl).map
  | places j n i k => exact (costs_showing C' _ _ _ _ _ fun _ _ => by trivial).map
  | dismiss j n => trivial
  | judge j y =>
    refine Costs.ite ((z rfl).bind (b := 0) (fun D => ?_) (Nat.zero_le _)) trivial
    cases y with
    | lanes => exact (costs_late _ 0).bind (b := 0) (fun _ => trivial) le_rfl
    | row => exact (costs_late _ 0).bind (b := 0) (fun _ => (costs_masks _ 0).bind (b := 0) (fun _ => trivial) le_rfl) le_rfl
theorem costs_after {A : X.MidPlayer α} {n} (hA : Costs onMid A n) : Costs onLow (after C C' A) n := by
  refine Costs.map (After.costs_aside _ (After.costs_aside _ (Costs.serve ?_ hA _)))
  rintro (z | x | ⟨j, x⟩ | _ | y) s
  · exact Costs.map (p := lift (lift (call _))) ⟨le_rfl, fun _ => trivial⟩
  · exact costs_step C C' x s
  all_goals exact (costs_low le_rfl).map
end After

theorem costs_aheadMove (x : X.Move) (G : X.Grove) : Costs (Sum.elim onMid fun _ => 0) (aheadMove C C' x G) (1088 * x.Requests.toNat) := by
  have early (z : X.Early) : Costs (Sum.elim onMid fun _ => 0) (drawnEarly z) 0 := ⟨le_rfl, fun _ => trivial⟩
  have keys (a : Name) : Costs (Sum.elim onMid fun _ => 0) (drawnKeys (X := X) a) 0 := ⟨le_rfl, fun _ => trivial⟩
  have passes (y : X.Mid) : Costs (Sum.elim onMid fun _ => 0) (mid y) (onMid (.inr y)) := ⟨le_rfl, fun _ => trivial⟩
  have made (A : Mat) (a j c) : Costs (Sum.elim onMid fun _ => 0) (remake (X := X) drawnEarly A a j c) 0 :=
    (early _).bind (b := 0) (fun _ => Costs.bind (a := 0) (b := 0) (Wire.Ends.each0 fun _ => Costs.ite (early _) (Costs.pure _ _)) (fun _ => Costs.pure _ _) le_rfl) le_rfl
  cases x with
  | ask z => refine Costs.map ?_; cases G.set z; exacts [early z, trivial]
  | keys a => exact (keys a).map
  | name y m k => exact (passes .core).map
  | spoil | ready | pass | dismiss => trivial
  | shown y => exact Costs.map (Costs.ite (passes (.reveal y)) trivial)
  | lock j b =>
    refine Costs.ite (Costs.bind (a := 0) (b := 0) ((Tally.mapM (a := 0) (fun _ => ?_) _).le (by simp)) (fun _ => (early _).bind (b := 0) (fun _ => trivial) le_rfl) le_rfl) trivial
    exact fun _ _ _ _ => trivial
  | hold j y => exact Costs.ite (passes (.late (.call (.hold j y) _))).map trivial
  | commit j a =>
    refine Costs.ite ((passes (.commit j a)).bind (b := 0) (fun r => ?_) le_rfl) trivial
    split
    · exact Costs.ite ((keys a).bind (b := 0) (fun _ => Costs.bind (a := 0) (b := 0) (Wire.Ends.each0 fun _ => Costs.ite (early _) (Costs.pure _ _)) (fun _ => Costs.pure _ _) le_rfl) le_rfl) trivial
    · trivial
  | audit j a =>
    exact Costs.ite ((passes .core).bind (b := 0) (fun _ => (passes (.reveal (.attempt a))).map.bind (b := 0) (fun _ =>
      (keys a).bind (b := 0) (fun _ => (made ..).bind (b := 0) (fun _ => trivial) le_rfl) le_rfl) le_rfl) le_rfl) trivial
  | sums j a s =>
    exact Costs.ite ((passes (.reveal (.attempt a))).map.bind (b := 0) (fun _ =>
      (keys a).bind (b := 0) (fun _ => (early _).bind (b := 0) (fun _ => trivial) le_rfl) le_rfl) le_rfl) trivial
  | single j a => exact Costs.ite (keys a).map trivial
  | judge j c =>
    refine Costs.ite ?_ trivial
    cases c; exacts [(early _).map, trivial]
  | late x =>
    have := (passes (.late x)).map (f := (·, { G with front := G.front.note ∅ (.late x) }))
    cases x with
    | call y named => cases y <;> first | exact this | trivial
    | _ => exact this
theorem costs_ahead (ν : Shares → PMF Pair) {A : X.Player α} {n} (hA : Costs onMoves A n) : Costs onMid (ahead C C' ν A) n := by
  refine Costs.map (After.costs_aside _ (Costs.serve ?_ hA _))
  rintro (z | x) G
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact costs_aheadMove C C' x G
attribute [local irreducible] Costs in
/-- All layers in a row. -/
theorem costs_all (ν : Shares → PMF Pair) (μ : PMF Shift) {A : KeyShown → X.Player (Bytes × Sig)} {n} (hA : ∀ w, Costs onMoves (A w) n) (k : Public) :
    Costs (fun _ => 1) (forger C C' Q (reduce C C' Q ν μ A) k) n :=
  costs_forger C C' Q (costs_bare (costs_lower C C' Q (costs_moving μ (costs_after C C' (costs_ahead C C' ν
    ((Costs.sample _ 0).bind hA (zero_add _).le)))))) k
end Requests
open Requests

attribute [local irreducible] Costs Law.Calls in
theorem requestCalls : RequestCalls := fun _ _ C C' Q ν μ _ _ _ hh hr k => costs_iff.1 (costs_all C C' Q ν μ (fun w =>
  ((costs_iff.2 (hh w)).add ((costs_iff.2 (hr w)).times 1088)).mono (fun x => by rcases x with z | x <;> simp [onMoves]) le_rfl) k)

set_option exponentiation.threshold 600 in
attribute [local irreducible] Law.Calls Pr in
theorem byRequests_of (t : ToLattices) (n : InNumbers) : ByRequests := by
  intro p X d C C' Q a A fine hN fit dev hQ calls req B
  refine ⟨(t p X d C C' Q _ a A _ _ _ fine fit dev hQ calls).1.trans ?_,
    fun k => Bare.calls_mono (requestCalls p X C C' Q _ _ A _ _ (fun w => (calls w).1) req k) (by norm_num)⟩
  have nat (k : ℕ) : bits k = 1 / 2 ^ k := by rw [bits, Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div]
  have b (k : ℕ) [k.AtLeastTwo] : bits (OfNat.ofNat k) = 1 / 2 ^ (OfNat.ofNat k : ℕ) := by rw [← nat]; rfl
  have pos (x : ℝ) : 0 < bits x := Real.rpow_pos_of_pos two_pos _
  have f : factors p.N ≤ 1.002 := le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (pos _).le)) (by norm_num)) n.2.2
  have f0 : 0 ≤ factors p.N := by unfold factors; positivity
  have q : (Q : ℝ) ≤ 2 ^ 65 := by exact_mod_cast hQ
  have low : (3 * (2 ^ 128 : ℕ) + 34 * (2 ^ 128 : ℕ)) * bits 256 + floor Q (2 ^ 128 + 1088 * 2 ^ 128) (66 * 2 ^ 128) ≤ 1.0005 * bits 94 := by
    simp only [floor, Row.floor, Row.farBits, b]
    push_cast
    linarith
  have last : latticeTerm B (2 ^ 128 + 1088 * 2 ^ 128) (66 * 2 ^ 128) ≤
      World.rom.mlwe65 (Ladder.toMlwe .rom true 55 B) + World.rom.stmsis65 (Ladder.toStmsis .rom true B) + bits 207 := by
    refine add_le_add le_rfl ?_
    simp only [b]; norm_num
  have top := max_le_max last (le_refl (bits a))
  have m0 := (pos a).le.trans (le_max_right (latticeTerm B (2 ^ 128 + 1088 * 2 ^ 128) (66 * 2 ^ 128)) _)
  have r0 : (0 : ℝ) ≤ 2 ^ (0.19 + a / 256) := (Real.rpow_pos_of_pos two_pos _).le
  have x := mul_le_mul_of_nonneg_left top r0
  have y := mul_nonneg r0 m0
  have := pos 94
  refine (mul_le_mul_of_nonneg_left (add_le_add low x) f0).trans ((mul_le_mul_of_nonneg_right f (by linarith)).trans ?_)
  rw [mul_add, mul_assoc]
  linarith

end RobustTables
