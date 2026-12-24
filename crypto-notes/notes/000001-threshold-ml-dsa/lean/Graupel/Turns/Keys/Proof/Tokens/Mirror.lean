import Graupel.Turns.Keys.Proof.Stages
import Graupel.Turns.Keys.Proof.Tokens.MirrorStore
open Common.Hop Graupel.Proof
/-! # After key generation, Graupel with tokens: the simulation -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror.Picked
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
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {o : Origin} {C : Finset Party} (G : Ground F Z C)
attribute [local irreducible] Short

/-! ## The states at the change -/
abbrev lower := G.low.freeing.under (silent F Z C) G.side
/-- The states below before the change. -/
def waiting (κ : Up.Keys engine) (z : Two.Up.Held.Disks (setup E Z C)) : G.low.beneath.σ :=
  ((κ.table, ⟨none, 0, fun _ => .none, 0, fun _ _ => .new, []⟩), ((κ, (.start, z), []), fun _ => .new, fun _ => none), [])
variable (d : Shift) (κ : Graupel.Keys) (a : Fin Z.f → RQ) (K : Party × Party → Key) (b : Fin Z.f → Vec 5 Fq) (s1 : Party → Vec 5 Fq)
variable (E Z C) in
abbrev split := (rosters E Z C).targets.shared ((setup E Z C).whole κ.below) a
variable (F C) in
abbrev upAt (t : Graupel.Table) : Config (scheme F Z) := ⟨⟨t, C.toList.map .corrupt⟩, dealt F Z t (shares Z κ a) s1 K, ()⟩
variable (F C) in
abbrev downAt (t : Graupel.Table) : Holding F Z :=
  ⟨⟨t, C.toList.map .corrupt⟩, dealt F Z t (split E Z C κ a).1 (zeros Z b) K, fun _ => ⟨0, 0⟩⟩
/-- The same tables with the changed keys, under the hash that gives the new handle. -/
def changed : Ground (pick F (d.handle.getD (F.hash (.inr (.key (d.table κ.table).toPublished Z))))) Z C :=
  ⟨G.below, G.spot, G.stream, G.side, d.low κ.below, (held E Z C, d.records E (Z.f + 1) Z.N C κ.below (split E Z C κ a).2),
    fun p => if p.1 ∈ C ∨ p.2 ∈ C then d.keys p else K p, fun i => zeros Z b i + d.s1 i⟩
theorem changed_T : (changed G d κ a K b).low.T = (d.low κ.below).table := by
  show Up.Held.added (d.low κ.below).table (held E Z C).e = _
  rw [held_e.1, Up.Held.added, add_zero]
theorem changed_table : (changed G d κ a K b).table = d.table κ.table := congrArg Table.above (changed_T G d κ a K b)
theorem changed_disk {i : Party} (lt : i.val < Z.N) (hi : i ∉ C) :
    (changed G d κ a K b).store.2.disk 0 0 i = some (d.share C (ringElement κ.ok) i (shares Z κ a i)) :=
  congrArg (Option.map (d.share C (ringElement κ.ok) i)) (if_pos ⟨rfl, rfl, lt, hi⟩)
theorem freeing_changed (part : ∀ i, Z.exact → s1 i = away C i • modq κ.s.1 + zeros Z b i) :
    Freeing (changed G d κ a K b) (conf _ ((dealer F Z C).changed d κ (upAt F C κ a K s1 κ.table))) [] []
      (hold _ (shifted F Z C d (downAt F C κ a K b κ.table))) [] (floor E Z C) := by
  have none {F' : Primitives E} {i r x y n} : Event.step i r x y n ∉ (C.toList.map (Event.corrupt (S := scheme F Z))).map (event F') := fun m => by
    obtain ⟨_, m, e⟩ := List.mem_map.1 m
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
    cases e
  refine ⟨⟨rfl, (changed_table ..).symm, fun i => (mem_log (w := ⟨d.table κ.table, C.toList.map .corrupt⟩) (.corrupt i)).trans ?_,
    fun _ _ _ _ _ m => (none m).elim, ?_, Nat.zero_le _,
    ⟨congrArg some held_e.1.symm, Nat.zero_le _, fun _ _ => ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl, nofun, nofun, nofun⟩,
    fun i hi => ⟨?_, ?_⟩, nofun⟩, ⟨nofun, nofun, fun _ _ _ _ _ _ _ _ _ _ _ _ m => (none m).elim,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m => (none m).elim⟩, nofun⟩
  · exact ⟨fun m => let ⟨j, a, e⟩ := List.mem_map.1 m; by cases e; exact mem_toList.1 a, fun m => List.mem_map.2 ⟨i, mem_toList.2 m, rfl⟩⟩
  · refine (congrArg _ (Set.eq_empty_of_forall_notMem ?_)).trans_le (Set.ncard_empty _ ▸ Nat.zero_le _)
    rintro _ ⟨_, _, _, _, _, _, ⟨_, _, m⟩, -⟩
    exact none m
  · exact congrArg (fun x : RQ => (⟨{ (d.state F Z C 0 i (dealt F Z κ.table 0 0 K i)).secrets with share := x }, zeros Z b i + d.s1 i,
      fun _ => .idle, fun _ => .none⟩ : State E)) ((add_zero _).trans (if_neg hi))
  · by_cases lt : i.val < Z.N
    swap; · exact .inr ⟨Nat.not_lt.1 lt, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
    refine .inl ⟨?_, fun u => (congrArg (· + d.s1 i) (part i u)).trans (add_assoc ..), fun _ => trivial, nofun,
      fun _ _ => False.elim, fun _ _ _ _ => False.elim⟩
    unfold Ground.secrets
    rw [changed_table, changed_disk G d κ a K b lt hi]
    refine congrArg (fun k => (⟨i, Z.f + 1, Z.N, _, _, _, k⟩ : Secrets)) (funext fun j => if_congr ?_ rfl rfl)
    rcases le_total i j with h | h <;> simp [h, hi]

/-! ## The two games at one family of tables -/
variable (mv : Shift → (lower G).σ → PMF (Bool × (lower G).σ))
/-- What the change does below. -/
def Moves : Prop := ∀ d H κ z Φ, avg (mv d (H, G.low.beside (waiting G κ z) [])) Φ = Φ (d.passes κ, shifted F Z C d H,
  (((d.low κ).table, (floor E Z C).mem), []), ((d.low κ, (held E Z C, d.records E (Z.f + 1) Z.N C κ z), []), fun _ => .new, fun _ => none), [])
abbrev leftMove (d : Shift) (s : (left G).σ) : Bool × (left G).σ := (dealer F Z C).moved (fun _ u => u) d s
theorem val_lower (q) (s : Holding F Z × G.low.freeing.σ) :
    Hop.val (above F G.low G.side).host (above F G.low G.side).fin q s = Hop.val (lower G).host (lower G).fin q s :=
  Tamper.val_first _ (Whole.toWide F Z C) _ _ q s
variable {mv s1}
theorem changed_le (move : Moves G mv) (part : ∀ i, Z.exact → s1 i = away C i • modq κ.s.1 + zeros Z b i) (q) :
    Tamper.after (left G) q (leftMove G d ((κ, upAt F C κ a K s1 κ.table, []), [])) ≤
      avg (mv d (downAt F C κ a K b κ.table, G.low.beside (waiting G κ.below (split E Z C κ a).2) [])) (Tamper.after (lower G) q) := by
  refine le_of_le_of_eq ?_ (move ..).symm
  by_cases ok : Short (d.moved κ)
  swap; · exact (if_neg fun h => ok (of_decide_eq_true h)).trans_le zero_le
  refine (if_pos (decide_eq_true ok)).trans_le (le_of_le_of_eq ?_ (if_pos (decide_eq_true ok)).symm)
  have sound : (changed G d κ a K b).Dealt := ⟨fun j u v => Option.isSome_iff_exists.2 ⟨_, changed_disk G d κ a K b u v⟩, held_e.2,
    (changed_T G d κ a K b).symm ▸ Tamper.Short.low (Z.f + 1) Z.N C (κ := d.low κ.below) ok⟩
  have cells : (plain (changed G d κ a K b)).cells = G.cells := by
    funext z; rcases z with (z | _) | ⟨_, z | z⟩ <;> first | (cases z <;> rfl) | rfl
  have low : (changed G d κ a K b).low.cells = G.low.cells := by funext z; cases z <;> rfl
  refine le_of_eq_of_le (congrArg (fun g => Hop.val ((recording F Z C).fix g).host ((recording F Z C).fix g).fin _ _) cells.symm)
    ((free_run (κ := d.moved κ) sound rfl q _ _ _ _ _ _ (freeing_changed G d κ a K b s1 part) nofun).trans_eq ?_)
  refine (congrArg₂ (fun N g => let M := (Low.freeingOn (rosters E Z C) N 0 G.stream g).under (toWide F Z C) G.side
    Hop.val M.host M.fin q (_, ((_, _), _), (_, _), _)) (links_pick (F := F)) low).trans ?_
  exact val_lower G ..
theorem free_relay (z : Oracle) (Y) (u l) :
    Hop.val (Up.beside G.side G.low.freeing.host) Y (relay Z C z) (G.low.beside u l) = Y (G.ora z) (G.low.beside u l) :=
  relay_on (fun _ _ => (Low.freeing_ask ..).trans (below_ora ..)) z Y
theorem left_ora (z s) : (left G).host (.oracle z) s = .pure (G.ora z, s) := by
  obtain ⟨⟨κ, c, l⟩, k⟩ := s
  exact pure_of_avg fun Φ => (left_ask ..).trans ((congrArg (avg · _) (Up.host_on ..)).trans (avg_pure ..))
theorem right_ora (z H u l) : (lower G).host (.oracle z) (H, G.low.beside u l) = .pure (G.ora z, H, G.low.beside u l) :=
  pure_of_avg fun _ => (avg_under ..).trans ((val_map _ _ (relay Z C z) (·, _) _).trans (free_relay ..))
theorem drawn_le (move : Moves G mv) (part : ∀ i, Z.exact → s1 i = away C i • modq κ.s.1 + zeros Z b i) (g H)
    (e : ∀ d, (dealer F Z C).changed d κ g = (dealer F Z C).changed d κ (upAt F C κ a K s1 κ.table))
    (e' : ∀ d, shifted F Z C d H = shifted F Z C d (downAt F C κ a K b κ.table)) (q) :
    let M := (left G).late Move.isOracle (dealer F Z C).refusal fun d s => .pure (leftMove G d s)
    let M' := (lower G).late Move.isOracle (dealer F Z C).refusal mv
    Hop.val M.host M.fin q (none, (κ, g, []), []) ≤
      Hop.val M'.host M'.fin q (none, H, G.low.beside (waiting G κ.below (split E Z C κ a).2) []) := by
  refine Tamper.early_le' Move.isOracle (dealer F Z C).refusal (M := left G) (M' := lower G) (fun s u => s = ((κ, g, []), []) ∧
    u = (H, G.low.beside (waiting G κ.below (split E Z C κ a).2) [])) (fun x s u hx h => ?_) (fun d s u q h => ?_) _ ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := h
    rcases x with y | _ | _ | _ <;> try cases hx
    exact ⟨G.ora y, left_ora G y _, right_ora G y _ _ []⟩
  · obtain ⟨rfl, rfl⟩ := h
    refine (avg_pure ..).trans_le (le_of_eq_of_le (congrArg (fun c => Tamper.after (left G) q
      (decide (Short (d.moved κ)), (d.moved κ, c, []), [])) (e d)) ((changed_le G d κ a K b move part q).trans_eq
        ((move ..).trans (Eq.trans ?_ (move d H κ.below _ _).symm))))
    exact congrArg (fun h => Tamper.after (lower G) q (_, h, _)) (e' d).symm
theorem ahead_le (move : Moves G mv) (part : ∀ i, Z.exact → s1 i = away C i • modq κ.s.1 + zeros Z b i) (t)
    (ht : t = IdealKeygen.fill 0 κ.table) (p p') (hp : p = p') : let w := waiting G κ.below (split E Z C κ a).2
    IdealKeygen.ahead (left G) Move.isOracle (dealer F Z C).early (leftMove G) (fun (c : o.Choice) (_ : Unit) s => Dealt.law o c s)
      (dealer F Z C).put p () ((κ, upAt F C κ a K s1 κ.table, []), []) ≤
    before ((lower G).late Move.isOracle (dealer F Z C).refusal mv) (onBelow Move.isOracle) (dealer F Z C).early
      (fun (c : o.Choice) _ s => (low o c s.2.2.2.1.1.1).map fun κ => (halves κ, s.1, filled F Z C (halves κ) s.2.1, redrawn F Z C κ s.2.2))
      p' () (none, downAt F C κ a K b t, G.low.beside ((blank w.1.1, w.1.2), w.2) []) := by
  intro w
  subst ht hp
  refine IdealKeygen.before_all _ _ (fun _ => rfl) (fun x X Y hx le => ?_) (fun c q => ?_) p
  · rcases x with (y | _ | _ | _) | _ <;> try cases hx
    exact (late_ora rfl (left_ora G y _) X).trans_le ((le _).trans_eq (late_ora rfl (right_ora G y _ _ []) Y).symm)
  refine (Hyb.avg_map ..).trans_le (le_of_le_of_eq (avg_le_avg fun k m => ?_) ((Hyb.avg_map ..).trans (Hyb.avg_map ..)).symm)
  obtain ⟨⟨u, u'⟩, Γ, v, rfl⟩ := Origin.of_draw m
  exact drawn_le G { κ with table := IdealKeygen.fill (u, u') κ.table, Γ, sk := (κ.sk.1, v) } a K b move part
    ((dealer F Z C).filled (u, u') (upAt F C κ a K s1 κ.table)) (filled F Z C (u, u') (downAt F C κ a K b (IdealKeygen.fill 0 κ.table)))
    (fun _ => rfl) (fun _ => rfl) (q (u, u'))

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
def upper := IdealKeygen.twice (recording F Z C) Move.isOracle (dealer F Z C).early false ((dealer F Z C).moved fun _ u => u)
  (fun i => (fun y => ((dealer F Z C).hide y.1, (), y.2)) <$> (recording F Z C).first i) (fun (c : o.Choice) _ s => Dealt.law o c s)
  (dealer F Z C).put
theorem upper_fix (A : Forger F Z o) : (Game.fix (upper F Z o C) G.cells).worth A = avg (left G).first fun y =>
    IdealKeygen.ahead (left G) Move.isOracle (dealer F Z C).early (leftMove G) (fun (c : o.Choice) (_ : Unit) s => Dealt.law o c s)
      (dealer F Z C).put (A ((dealer F Z C).hide y.1)) () y.2 :=
  IdealKeygen.worth_mapped (Γ := recording F Z C) (M := left G) rfl (φ := fun y => ((dealer F Z C).hide y.1, (), y.2)) rfl
    (leftMove G) (fun y => ((dealer F Z C).hide y.1, (), y.2)) _ _ .rfl .rfl .rfl .rfl A
omit G
variable (g : (z : Joint F Z C) → (stored F Z C).V z) (κ₀ : Up.Keys engine)
abbrev pulled := (rightPartFree F Z C).pull g
theorem under_fix : Game.fix (under F Z C) (fun z => pulled g (.inr z)) = (ground g κ₀).low.freeing :=
  (fix_comp ..).trans (congrArg₂ (fun X h => Up.Fix.under X (Pass.control (rosters E Z C) (links F Z C) caps) h)
    ((fix_comp ..).trans (congrArg (Up.Fix.under _ (kept F Z C)) (funext fun z => by cases z <;> rfl))) (funext fun e => e.elim))
theorem sent_fix : Moves (ground g κ₀) fun d s => fixed (pulled g) (raise (sent F Z C d s)) := fun d H κ z Φ => by
  refine (congrArg (avg · Φ) ((congrArg _ (raise_map ..)).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans ?_)
  refine (congrArg (avg · _) ((congrArg _ (raise_bind ..)).trans (fixed_bind ..))).trans ((Hyb.avg_bind' ..).trans ?_)
  refine (congrArg (avg · _) (Up.fixed_right ..)).trans ((Tamper.host_of_eq (under_fix g κ₀) (.pass (.add 0)) _ ((ground g κ₀).low.beside
    (waiting (ground g κ₀) (d.low κ) (d.records E (Z.f + 1) Z.N C κ z)) []) HEq.rfl _ _ HEq.rfl).trans ?_)
  exact (Low.freeing_ask ..).trans (((ground g κ₀).below_add (d.low κ) (d.records E (Z.f + 1) Z.N C κ z) _).trans (avg_pure ..))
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
        (none, ⟨⟨t, C.toList.map .corrupt⟩, s, fun _ => ⟨0, 0⟩⟩, G.low.beside ((blank w.1.1, w.1.2), w.2) []) := by
  intro G
  refine (congrArg (Up.Fix.worth · A) (IdealKeygen.fix_drawn (changing F Z C) _ _ _ _ _)).trans
    ((IdealKeygen.Mirrored.worth_eq (changing_fix g κ₀) .rfl .rfl A).trans ?_)
  refine (IdealKeygen.avg_first (under F Z C) (pulled g) (under_fix g κ₀) (β := Two.Up.Given (setup E Z C) × Unit × (under F Z C).σ)
    (δ := Given E × Unit × Option Bool × Holding F Z × (under F Z C).σ) _ (fun y => (silent F Z C).first y.1) (·.2.2)
    (fun _ r => ((dealer F Z C).hide r.1.1, (), none, r.1.2, r.2)) (·.2.2)
    (fun _ r => ((dealer F Z C).hide r.1.1, (), none, r.1.2, r.2)) .rfl .rfl _).trans ?_
  refine (IdealKeygen.Mirrored.avg_mapped (under F Z C) _ (under_fix g κ₀) (blanked F Z C) (blanked F Z C) .rfl _).trans
    ((Low.freeing_first _).trans ((first_under ..).trans ((G.ops_first _).trans ?_)))
  refine congrArg _ (funext fun κ => congrArg _ (funext fun a => (val_pure ..).trans ?_))
  refine (val_bind ..).trans ((free_relay G _ _ ((blank κ.table, _), _) []).trans ((val_bind ..).trans
    ((free_relay G _ _ ((blank κ.table, _), _) []).trans ((val_bind ..).trans ((free_relay G _ _ ((blank κ.table, _), _) []).trans ?_)))))
  refine (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun K => (val_bind ..).trans ?_)))
  exact (val_sample ..).trans (congrArg _ (funext fun b => val_pure ..))
theorem fixed_le (few : #C ≤ Z.f) (A : Forger F Z o) :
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
  exact ahead_le G κ a K b (sent_fix g κ₀) (fun i => (part b i).1) _ t _ _ (congrArg A (e.trans (congrArg view t.symm)))
end Graupel.Turns.Whole.Mirror.Picked
namespace Graupel.Turns.Whole.Mirror
open Common
theorem _root_.Graupel.Turns.Keys.WithTokens.mirrors : Keys.WithTokens.Mirrors := fun E F Z o C A _ few => by
  have := countable_joint F Z C
  refine le_trans ?_ ((Picked.joined_eq F Z o C A).symm.trans_le ((Moment.renames.1 ..).symm.trans_le (Picked.streamed F Z o C _)))
  refine (congrArg (Game.chance · A) (Keys.Dealt.playing_twice ..)).trans_le ?_
  let P := rightPartFree F Z C
  refine Up.compare' (ν := (stored F Z C).ν) (Γ := Picked.upper F Z o C)
    ⟨place F Z C, reading F Z C, place_inj F Z C, place_law F Z C⟩ (Γ' := Picked.joined F Z o C) ⟨P.e, P.m, P.inj, P.law⟩ A A fun g => ?_
  obtain ⟨κ, -⟩ := (fixed (fun z => g (topCell z)) (Two.Up.start engine)).support_nonempty
  have a := Picked.fixed_le g κ few A
  rw [← left_fix g κ] at a
  exact a
end Graupel.Turns.Whole.Mirror
