import Graupel.Turns.Keys.Proof.Tokens.Mirror
import Graupel.Turns.Keys.Strong.Proof.Tokens.MirrorStore
open Common.Hop Graupel.Proof
/-! # After key generation, the strong forms with tokens: the simulation -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror.Booked
open Classical Finset Function Common Common.Threshold
open Graupel.Turns.Whole.Mirror.Ground hiding noting
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (fix_comp first_under avg_under)
open Graupel.Proof.Two.Up (start)
open Graupel.Tamper (Short pure_of_avg)
open Graupel.IdealKeygen (blank bare halves before)
open Graupel.IdealKeygen.Mirrored (late_ora)
open Graupel.Turns.Keys (Origin Dealt)
open Graupel.Turns.Keys.WithTokens (Shift Forger silent low)
export Picked (waiting split upAt downAt changed changed_T changed_disk links_pick)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {o : Origin} {C : Finset Party} (G : Ground F Z C)
attribute [local irreducible] Short

/-! ## The stages keep a property of all outputs -/
section
variable {I Q D ρ α τ τ' : Type} {R : Q → Type} {P : α → Prop} (o : Q → Bool) (no : (x : Q) → R x) {M M' : Up.Fix I R α}
theorem leaves_via {Q' : Type} {R' : Q' → Type} {p : Prog Q R α} (h : Leaves P p) (v : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via v) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (leaves_true _) fun r _ => ih r (h r)
theorem early_leaves {mv : D → M.σ → PMF (Bool × M.σ)} {mv' : D → M'.σ → PMF (Bool × M'.σ)} {s t}
    (ora : ∀ x, o x → ∃ r, M.host x s = .pure (r, s) ∧ M'.host x t = .pure (r, t))
    (moved : ∀ d q, Leaves P q → avg (mv d s) (Tamper.after M q) ≤ avg (mv' d t) (Tamper.after M' q)) (p) (hp : Leaves P p) :
    Hop.val (M.late o no mv).host (M.late o no mv).fin p (none, s) ≤ Hop.val (M'.late o no mv').host (M'.late o no mv').fin p (none, t) := by
  simpa using Tamper.early_le o no (M := M) (M' := M') (mv := mv) (mv' := mv') (fun s' t' => s = s' ∧ t = t') (c := 1) (e := 0) (Leaves P)
    (fun x _ _ hx h => h.1 ▸ h.2 ▸ ora x hx) (fun d _ _ q h u => by simpa using h.1 ▸ h.2 ▸ moved d q u) (Leaves P)
    (fun _ _ _ u b _ => u b) (fun _ _ u r => u r) (fun _ u => leaves_via u _) p hp ⟨rfl, rfl⟩
theorem before_leaves {mv : D → τ → M.σ → PMF (ρ × M.σ)} {mv' : D → τ' → M'.σ → PMF (ρ × M'.σ)} {s s' t t'} (fin : ∀ a, M.fin a s = 0)
    (ora : ∀ x F F', o x → (∀ r, F (r, s) ≤ F' (r, s')) → avg (M.host x s) F ≤ avg (M'.host x s') F')
    (moved : ∀ d (q : ρ → Prog Q R α), (∀ r, Leaves P (q r)) → avg (mv d t s) (fun r => Hop.val M.host M.fin (q r.1) r.2) ≤
      avg (mv' d t' s') fun r => Hop.val M'.host M'.fin (q r.1) r.2) (p) (hp : Leaves P p) :
    before M o no mv p t s ≤ before M' o no mv' p t' s' := by
  simpa using IdealKeygen.before_le o no (c := 1) (e := 0) (Leaves P) (fun _ _ _ u b _ => u b) (fun _ _ u r => u r) fin
    (fun x F F' h u => by simpa using ora x F F' h fun r => by simpa using u r)
    (fun d q u => by simpa using moved d (fun r => IdealKeygen.erase (q r)) fun r => leaves_via (u r) _) p hp
end
abbrev Light {Q : Type} {R : Q → Type} (p : Prog Q R (Forgery types)) := Leaves (fun f : Forgery types => Common.weight f.sig.h ≤ 55) p

/-! ## The states at the change -/
abbrev lower := G.low.ledger.under (silent F Z C) G.side
variable (d : Shift) (κ : Graupel.Keys) (a : Fin Z.f → RQ) (K : Party × Party → Key) (b : Fin Z.f → Vec 5 Fq) (s1 : Party → Vec 5 Fq)
theorem listing_changed (part : ∀ i, Z.exact → s1 i = away C i • modq κ.s.1 + zeros Z b i) :
    Listing (changed G d κ a K b) (conf _ ((dealer F Z C).changed d κ (upAt F C κ a K s1 κ.table))) [] []
      (hold _ (shifted F Z C d (downAt F C κ a K b κ.table))) ([], []) (floor E Z C) := by
  have none {F' : Primitives E} {i r x y n} : Event.step i r x y n ∉ (C.toList.map (Event.corrupt (S := scheme F Z))).map (event F') := fun m => by
    obtain ⟨_, m, e⟩ := List.mem_map.1 m
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
    cases e
  exact ⟨Picked.freeing_changed G d κ a K b s1 part, ⟨fun _ _ _ _ _ _ _ _ m => (none m).elim, fun _ _ u => (u rfl).elim,
    fun _ _ _ _ _ _ m => (none m).elim, fun _ _ _ _ m => (none m).elim, nofun, nofun, nofun, nofun⟩, nofun, nofun⟩

/-! ## The two games at one family of tables -/
variable (mv : Shift → (lower G).σ → PMF (Bool × (lower G).σ))
/-- What the change does below. -/
def Moves : Prop := ∀ d H κ z Φ, avg (mv d (H, G.low.booked (waiting G κ z) ([], []))) Φ = Φ (d.passes κ, shifted F Z C d H,
  (((d.low κ).table, (floor E Z C).mem), [], []), ((d.low κ, (held E Z C, d.records E (Z.f + 1) Z.N C κ z), []), fun _ => .new, fun _ => none), [])
abbrev leftMove (d : Shift) (s : (left G).σ) : Bool × (left G).σ := (dealer F Z C).moved (fun _ u => u) d s
theorem val_lower (q) (s : Holding F Z × G.low.ledger.σ) :
    Hop.val (above F G.low G.side).host (above F G.low G.side).fin q s = Hop.val (lower G).host (lower G).fin q s :=
  Tamper.val_first _ (Whole.toWide F Z C) _ _ q s
variable {mv s1}
theorem changed_le (move : Moves G mv) (part : ∀ i, Z.exact → s1 i = away C i • modq κ.s.1 + zeros Z b i) (q) (light : Light q) :
    Tamper.after (left G) q (leftMove G d ((κ, upAt F C κ a K s1 κ.table, []), [])) ≤
      avg (mv d (downAt F C κ a K b κ.table, G.low.booked (waiting G κ.below (split E Z C κ a).2) ([], []))) (Tamper.after (lower G) q) := by
  refine le_of_le_of_eq ?_ (move ..).symm
  by_cases ok : Short (d.moved κ)
  swap; · exact (if_neg fun h => ok (of_decide_eq_true h)).trans_le zero_le
  refine (if_pos (decide_eq_true ok)).trans_le (le_of_le_of_eq ?_ (if_pos (decide_eq_true ok)).symm)
  have sound : (changed G d κ a K b).Dealt := ⟨fun j u v => Option.isSome_iff_exists.2 ⟨_, changed_disk G d κ a K b u v⟩, held_e.2,
    (changed_T G d κ a K b).symm ▸ Tamper.Short.low (Z.f + 1) Z.N C (κ := d.low κ.below) ok⟩
  have cells : (plain (changed G d κ a K b)).cells = G.cells := by
    funext z; rcases z with (z | _) | ⟨_, z | z⟩ <;> first | (cases z <;> rfl) | rfl
  have low : (changed G d κ a K b).low.cells = G.low.cells := by funext z; cases z <;> rfl
  refine le_of_eq_of_le (congrArg (fun g => Hop.val ((recording F Z C true).fix g).host ((recording F Z C true).fix g).fin _ _) cells.symm)
    ((list_run (κ := d.moved κ) sound rfl q light _ _ _ _ _ _ (listing_changed G d κ a K b s1 part) nofun).trans_eq ?_)
  refine (congrArg₂ (fun N g => let M := (Low.ledgerOn (rosters E Z C) N 0 G.stream g).under (toWide F Z C) G.side
    Hop.val M.host M.fin q (_, ((_, _), _), (_, _), _)) (links_pick (F := F)) low).trans ?_
  exact val_lower G ..
theorem free_relay (z : Oracle) (Y) (u l) :
    Hop.val (Up.beside G.side G.low.ledger.host) Y (relay Z C z) (G.low.booked u l) = Y (G.ora z) (G.low.booked u l) :=
  relay_on (fun _ _ => (G.low.ledger_ask (fun _ _ _ e => by cases e) ..).trans (below_ora ..)) z Y
theorem left_ora (z s) : (left G).host (.oracle z) s = .pure (G.ora z, s) := by
  obtain ⟨⟨κ, c, l⟩, k⟩ := s
  exact pure_of_avg fun Φ => (left_ask ..).trans ((congrArg (avg · _) (Up.host_on ..)).trans (avg_pure ..))
theorem right_ora (z H u l) : (lower G).host (.oracle z) (H, G.low.booked u l) = .pure (G.ora z, H, G.low.booked u l) :=
  pure_of_avg fun _ => (avg_under ..).trans ((val_map _ _ (relay Z C z) (·, _) _).trans (free_relay ..))
theorem drawn_le (move : Moves G mv) (part : ∀ i, Z.exact → s1 i = away C i • modq κ.s.1 + zeros Z b i) (g H)
    (e : ∀ d, (dealer F Z C).changed d κ g = (dealer F Z C).changed d κ (upAt F C κ a K s1 κ.table))
    (e' : ∀ d, shifted F Z C d H = shifted F Z C d (downAt F C κ a K b κ.table)) (q) (light : Light q) :
    let M := (left G).late Move.isOracle (dealer F Z C).refusal fun d s => .pure (leftMove G d s)
    let M' := (lower G).late Move.isOracle (dealer F Z C).refusal mv
    Hop.val M.host M.fin q (none, (κ, g, []), []) ≤
      Hop.val M'.host M'.fin q (none, H, G.low.booked (waiting G κ.below (split E Z C κ a).2) ([], [])) := by
  refine early_leaves Move.isOracle (dealer F Z C).refusal (M := left G) (M' := lower G) (fun x hx => ?_) (fun d q u => ?_) _ light
  · rcases x with y | _ | _ | _ <;> try cases hx
    exact ⟨G.ora y, left_ora G y _, right_ora G y _ _ ([], [])⟩
  · refine (avg_pure ..).trans_le (le_of_eq_of_le (congrArg (fun c => Tamper.after (left G) q
      (decide (Short (d.moved κ)), (d.moved κ, c, []), [])) (e d)) ((changed_le G d κ a K b move part q u).trans_eq
        ((move ..).trans (Eq.trans ?_ (move d H κ.below _ _).symm))))
    exact congrArg (fun h => Tamper.after (lower G) q (_, h, _)) (e' d).symm
theorem ahead_le (move : Moves G mv) (part : ∀ i, Z.exact → s1 i = away C i • modq κ.s.1 + zeros Z b i) (t)
    (ht : t = IdealKeygen.fill 0 κ.table) (p p') (hp : p = p') (light : Light p) : let w := waiting G κ.below (split E Z C κ a).2
    IdealKeygen.ahead (left G) Move.isOracle (dealer F Z C).early (leftMove G) (fun (c : o.Choice) (_ : Unit) s => Dealt.law o c s)
      (dealer F Z C).put p () ((κ, upAt F C κ a K s1 κ.table, []), []) ≤
    before ((lower G).late Move.isOracle (dealer F Z C).refusal mv) (onBelow Move.isOracle) (dealer F Z C).early
      (fun (c : o.Choice) _ s => (low o c s.2.2.2.1.1.1).map fun κ => (halves κ, s.1, filled F Z C (halves κ) s.2.1, redrawn F Z C κ s.2.2))
      p' () (none, downAt F C κ a K b t, G.low.booked ((blank w.1.1, w.1.2), w.2) ([], [])) := by
  intro w
  subst ht hp
  refine before_leaves _ _ (fun _ => rfl) (fun x X Y hx le => ?_) (fun c q hq => ?_) p light
  · rcases x with (y | _ | _ | _) | _ <;> try cases hx
    exact (late_ora rfl (left_ora G y _) X).trans_le ((le _).trans_eq (late_ora rfl (right_ora G y _ _ ([], [])) Y).symm)
  refine (Hyb.avg_map ..).trans_le (le_of_le_of_eq (avg_le_avg fun k m => ?_) ((Hyb.avg_map ..).trans (Hyb.avg_map ..)).symm)
  obtain ⟨⟨u, u'⟩, Γ, v, rfl⟩ := Origin.of_draw m
  exact drawn_le G { κ with table := IdealKeygen.fill (u, u') κ.table, Γ, sk := (κ.sk.1, v) } a K b move part
    ((dealer F Z C).filled (u, u') (upAt F C κ a K s1 κ.table)) (filled F Z C (u, u') (downAt F C κ a K b (IdealKeygen.fill 0 κ.table)))
    (fun _ => rfl) (fun _ => rfl) (q (u, u')) (hq _)

/-! ## The first step -/
omit d κ a K b
theorem left_first (X) : avg (left G).first X = avg (fixed G.dealer keyGen) fun κ => avg (unif _) fun a => avg (unif _) fun K =>
    avg (unif _) fun b => let c := upAt F C κ a K (parts Z κ b) κ.table
      X ((κ.table, fun i => if i ∈ C then some (c.state i) else none), (κ, c, []), []) := by
  have e : raise (((dealer F Z C).opening C).via fun z => (call (Sum.inr (Sum.inl z)) : Prog (Empty ⊕ Cell) (Two Nothing Cell.Ans) _)) =
    ((dealer F Z C).opening C).via fun z => call (Sum.inl z) := Common.via_via ..
  refine (congrArg (avg · X) ((congrArg _ (raise_map ..)).trans ((fixed_map ..).trans (congrArg _ ((congrArg _ (raise_map ..)).trans
    ((fixed_map ..).trans (congrArg _ ((congrArg _ e).trans ((Graupel.Mirror.fixed_inl ..).trans (fixed_map ..)))))))))).trans
      ((Hyb.avg_map ..).trans ((Hyb.avg_map ..).trans ((Hyb.avg_map ..).trans ?_)))
  refine (congrArg (avg · _) (fixed_bind ..)).trans ((Hyb.avg_bind' ..).trans (congrArg₂ avg (Graupel.Mirror.fixed_inl ..) (funext fun κ => ?_)))
  exact (Hyb.avg_bind' ..).trans (congrArg _ (funext fun a => (Hyb.avg_bind' ..).trans (congrArg _ (funext fun K =>
    (Hyb.avg_bind' ..).trans (congrArg _ (funext fun b => avg_pure ..))))))
variable (F Z o C) in
/-- The ideal game, as a choice and then a change. -/
def upper := IdealKeygen.twice (recording F Z C true) Move.isOracle (dealer F Z C).early false ((dealer F Z C).moved fun _ u => u)
  (fun i => (fun y => ((dealer F Z C).hide y.1, (), y.2)) <$> (recording F Z C true).first i) (fun (c : o.Choice) _ s => Dealt.law o c s)
  (dealer F Z C).put
theorem upper_fix (A : Forger F Z o) : (Game.fix (upper F Z o C) G.cells).worth A = avg (left G).first fun y =>
    IdealKeygen.ahead (left G) Move.isOracle (dealer F Z C).early (leftMove G) (fun (c : o.Choice) (_ : Unit) s => Dealt.law o c s)
      (dealer F Z C).put (A ((dealer F Z C).hide y.1)) () y.2 :=
  IdealKeygen.worth_mapped (Γ := recording F Z C true) (M := left G) rfl (φ := fun y => ((dealer F Z C).hide y.1, (), y.2)) rfl
    (leftMove G) (fun y => ((dealer F Z C).hide y.1, (), y.2)) _ _ .rfl .rfl .rfl .rfl A
omit G
variable (F Z C) in
def rightPart : Up.Part ((toWide F Z C).comp (under F Z C)) (stored F Z C).ν :=
  ⟨fun | .inl z => .inl z | .inr z => .inr (.inr z), fun | .inl _ => id | .inr _ => id,
    by rintro (a | a) (b | b) h <;> cases h <;> rfl, fun | .inl _ => PMF.map_id _ | .inr _ => PMF.map_id _⟩
variable (g : (z : Joint F Z C) → (stored F Z C).V z) (κ₀ : Up.Keys engine)
abbrev pulled := (rightPart F Z C).pull g
theorem under_fix : Game.fix (under F Z C) (fun z => pulled g (.inr z)) = (ground g κ₀).low.ledger :=
  (fix_comp ..).trans (congrArg₂ (fun X h => Up.Fix.under X (booking (rosters E Z C) (links F Z C) caps) h)
    ((fix_comp ..).trans (congrArg (Up.Fix.under _ (kept F Z C)) (funext fun z => by cases z <;> rfl))) (funext fun e => e.elim))
theorem sent_fix : Moves (ground g κ₀) fun d s => fixed (pulled g) (raise (sent F Z C d s)) := fun d H κ z Φ => by
  refine (congrArg (avg · Φ) ((congrArg _ (raise_map ..)).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans ?_)
  refine (congrArg (avg · _) ((congrArg _ (raise_bind ..)).trans (fixed_bind ..))).trans ((Hyb.avg_bind' ..).trans ?_)
  refine (congrArg (avg · _) (Up.fixed_right ..)).trans ((Tamper.host_of_eq (under_fix g κ₀) (.pass (.add 0)) _ ((ground g κ₀).low.booked
    (waiting (ground g κ₀) (d.low κ) (d.records E (Z.f + 1) Z.N C κ z)) ([], [])) HEq.rfl _ _ HEq.rfl).trans ?_)
  exact (Low.ledger_ask _ (fun _ _ _ e => by cases e) ..).trans (((ground g κ₀).below_add (d.low κ) (d.records E (Z.f + 1) Z.N C κ z) _).trans (avg_pure ..))
theorem changing_fix : Game.fix (changing F Z C) (pulled g) = (lower (ground g κ₀)).late Move.isOracle (dealer F Z C).refusal
    fun d s => fixed (pulled g) (raise (sent F Z C d s)) := by
  refine (Tamper.fix_late ((silent F Z C).comp (under F Z C)) Move.isOracle (dealer F Z C).refusal (sent F Z C) _).trans ?_
  have same {M M' : Up.Fix (Given E) (Whole.Moves F Z) (Forgery types)} (e : M = M') {mv mv'} (h : HEq mv mv') :
    M.late (D := Shift) Move.isOracle (dealer F Z C).refusal mv = M'.late Move.isOracle (dealer F Z C).refusal mv' := by
    subst e; cases h; rfl
  exact same ((fix_comp (silent F Z C) (under F Z C) _).trans
    (congrArg (fun X => Up.Fix.under X (silent F Z C) _) (under_fix g κ₀))) .rfl
theorem joined_fix (A : Forger F Z o) : let G := ground g κ₀
    ((joined F Z o C).fix (pulled g)).worth A = avg (fixed G.low.top (start engine)) fun κ => avg (unif _) fun a =>
      avg (unif (Party × Party → Key)) fun K => avg (unif (Fin Z.f → Vec 5 Fq)) fun b =>
      let z := (rosters E Z C).targets.shared ((setup E Z C).whole κ) a; let w := waiting G κ z.2
      let t := Table.above ⟨bare κ.table.toPublic, G.dealer (.expandA κ.table.rho), G.dealer (.halvesSk κ.table.seed),
        G.dealer (.halvesOk κ.table.seed)⟩
      let s := dealt F Z t z.1 (zeros Z b) K
      before ((lower G).late Move.isOracle (dealer F Z C).refusal fun d s => fixed (pulled g) (raise (sent F Z C d s)))
        (onBelow Move.isOracle) (dealer F Z C).early (fun (c : o.Choice) _ s => (low o c s.2.2.2.1.1.1).map fun κ =>
          (halves κ, s.1, filled F Z C (halves κ) s.2.1, redrawn F Z C κ s.2.2))
        (A ((dealer F Z C).hide (t, fun i => if i ∈ C then some (s i) else none))) ()
        (none, ⟨⟨t, C.toList.map .corrupt⟩, s, fun _ => ⟨0, 0⟩⟩, G.low.booked ((blank w.1.1, w.1.2), w.2) ([], [])) := by
  intro G
  refine (congrArg (Up.Fix.worth · A) (IdealKeygen.fix_drawn (changing F Z C) _ _ _ _ _)).trans
    ((IdealKeygen.Mirrored.worth_eq (changing_fix g κ₀) .rfl .rfl A).trans ?_)
  refine (IdealKeygen.avg_first (under F Z C) (pulled g) (under_fix g κ₀) (β := Two.Up.Given (setup E Z C) × Unit × (under F Z C).σ)
    (δ := Given E × Unit × Option Bool × Holding F Z × (under F Z C).σ) _ (fun y => (silent F Z C).first y.1) (·.2.2)
    (fun _ r => ((dealer F Z C).hide r.1.1, (), none, r.1.2, r.2)) (·.2.2)
    (fun _ r => ((dealer F Z C).hide r.1.1, (), none, r.1.2, r.2)) .rfl .rfl _).trans ?_
  refine (IdealKeygen.Mirrored.avg_mapped (under F Z C) _ (under_fix g κ₀) (blanked F Z C) (blanked F Z C) .rfl _).trans
    ((Low.ledger_first ..).trans ((first_under ..).trans ((G.ops_first _).trans ?_)))
  refine congrArg _ (funext fun κ => congrArg _ (funext fun a => (val_pure ..).trans ?_))
  refine (val_bind ..).trans ((free_relay G _ _ ((blank κ.table, _), _) ([], [])).trans ((val_bind ..).trans
    ((free_relay G _ _ ((blank κ.table, _), _) ([], [])).trans ((val_bind ..).trans ((free_relay G _ _ ((blank κ.table, _), _) ([], [])).trans ?_)))))
  refine (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun K => (val_bind ..).trans ?_)))
  exact (val_sample ..).trans (congrArg _ (funext fun b => val_pure ..))
theorem fixed_le (few : #C ≤ Z.f) (A : Forger F Z o) (light : ∀ i, Light (A i)) :
    (Game.fix (upper F Z o C) (ground g κ₀).cells).worth A ≤ ((joined F Z o C).fix (pulled g)).worth A := by
  let G := ground g κ₀
  refine ((upper_fix G A).trans (left_first G _)).trans_le (le_of_le_of_eq ?_ (joined_fix g κ₀ A).symm)
  rw [← G.keyGen_below, Hyb.avg_map]
  refine avg_le_avg fun κ m => ?_
  obtain ⟨d, part⟩ := parts_shift few κ
  refine avg_le_avg fun a _ => avg_le_avg fun K _ => (avg_shift d _).trans_le (avg_le_avg fun b _ => ?_)
  have t : Table.above ⟨bare κ.below.table.toPublic, G.dealer (.expandA κ.table.ρ), G.dealer (.halvesSk κ.table.seed),
    G.dealer (.halvesOk κ.table.seed)⟩ = IdealKeygen.fill 0 κ.table := congrArg (IdealKeygen.fill 0) (G.keyGen_table m)
  let view (t : Graupel.Table) := (dealer F Z C).hide (t, fun i => if i ∈ C then some ((downAt F C κ a K b t).state i) else none)
  have e : (dealer F Z C).hide (κ.table, fun i => if i ∈ C then some (dealt F Z κ.table (shares Z κ a) (parts Z κ (b + d)) K i) else none) =
      view (IdealKeygen.fill 0 κ.table) := by
    refine (congrArg (fun v => (dealer F Z C).hide (κ.table, v)) (given_eq κ a K b fun i => (part b i).2)).trans ?_
    exact Prod.ext rfl (funext fun i => by by_cases u : i ∈ C <;> simp only [view, Dealt.hide, u] <;> rfl)
  exact ahead_le G κ a K b (sent_fix g κ₀) (fun i => (part b i).1) _ t _ _ (congrArg A (e.trans (congrArg view t.symm))) (light _)
end Graupel.Turns.Whole.Mirror.Booked
namespace Graupel.Turns.Whole.Mirror
open Common
theorem _root_.Graupel.Turns.Keys.Strong.Tokens.mirrors : Keys.Strong.Tokens.Mirrors := fun E F Z o C A _ few light => by
  have := countable_joint F Z C
  refine le_trans ?_ ((Booked.joined_eq F Z o C A).symm.trans_le ((Moment.renames.1 ..).symm.trans_le (Booked.streamed F Z o C _)))
  refine (congrArg (Game.chance · A) (Keys.Dealt.playing_twice ..)).trans_le ?_
  let P := Booked.rightPart F Z C
  refine Up.compare' (ν := (stored F Z C).ν) (Γ := Booked.upper F Z o C)
    ⟨place F Z C, reading F Z C, place_inj F Z C, place_law F Z C⟩ (Γ' := Booked.joined F Z o C) ⟨P.e, P.m, P.inj, P.law⟩ A A fun g => ?_
  obtain ⟨κ, -⟩ := (fixed (fun z => g (topCell z)) (Two.Up.start engine)).support_nonempty
  have a := Booked.fixed_le g κ few A light
  rw [← left_fix g κ] at a
  exact a
end Graupel.Turns.Whole.Mirror
