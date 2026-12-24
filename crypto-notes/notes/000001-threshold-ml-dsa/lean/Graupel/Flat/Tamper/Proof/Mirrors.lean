import Graupel.Flat.Tamper.Proof.MirrorHandle
import Graupel.Flat.Tamper.Proof.Tools
open Common.Hop
/-! # Flat Graupel after a choice and a change: the ideal game gives no more than the acts on shares -/
noncomputable section
namespace Graupel.Flat.Tamper.Mirrored
open Classical Finset Function Common Common.Threshold
open Graupel.Proof
open Graupel.Proof.Up (Fix first_under first_on fix_comp)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Tamper (Change Named Short any late fix_late early_all mm mb bm)
open Graupel.IdealKeygen (drawn run_drawn drawn_abs late_host late_last fix_drawn worth_drawn before ahead ahead_all partDrawn avg_first)
open Graupel.Flat.Mirror
open Keygen (hide fill blank)
open scoped ENNReal
attribute [local irreducible] Short Drawing.draw rowsUnderSk rowsUnderOk

section
variable {I Q α I' Q' D D₀ τ ρ κ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {no : (x : Q ⊕ D) → Named R D x}
/-- A layer that takes the choice and the change, above a box. -/
theorem chance_boxed (L : Layer I R α I' R' Bool) (Γ : Game I' R' Bool) (ends : Bool → Γ.σ → Bool)
    (quiet : ∀ a t, Γ.last a t = pure (ends a t)) (keeps : ∀ t, ends false t = false) {no₁}
    (mv : D → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) (Bool × L.σ)) (shown : I → I) (μ : D₀ → L.σ → PMF κ) (put : κ → L.σ → ρ × L.σ) (B) :
    Γ.chance ((drawn (late L o no₁ false mv) (onBelow o) no (fun i => (fun y => (shown y.1, (), none, y.2)) <$> L.first i)
      fun c _ s => (fun k => ((put k s.2).1, s.1, (put k s.2).2)) <$> sample (μ c s.2)).run B) =
    Game.chance (drawn (late (L.comp Γ) o no₁ false fun d s => (fun r => (r.1.1, r.1.2, r.2)) <$> (mv d s.1).serve (Γ.inner L.V) s.2)
      (onBelow o) no (fun i => (fun y => (y.1, y.2.1, none, y.2.2)) <$> (fun y => (shown y.1, (), y.2)) <$> (L.comp Γ).first i)
      fun c _ s => (fun r => (r.1, s.1, r.2)) <$> (fun k => ((put k s.2.1).1, (put k s.2.1).2, s.2.2)) <$> sample (μ c s.2.1)) B := by
  refine congrArg odds (congrFun ((run_drawn _ Γ _ _ _ _ B).trans (drawn_abs (fun s : Option Bool × L.σ × Γ.σ => ((s.1, s.2.1), s.2.2))
    (late_host L Γ o _ false false _) (late_last L Γ o _ false false ends quiet keeps _) (fun i => ?_) (fun d t s => rfl) B)) ())
  refine Eq.trans (bind_congr fun y => ?_) ((mm ..).trans ((mm ..).trans (mb ..))).symm
  refine (congrArg _ (Common.serve_map ..)).trans ((mm ..).trans (Eq.symm ?_)); exact (mm ..).trans rfl
/-- The worth at a fixed table, at which the change makes no draw. -/
theorem worth_both {Γ : Game I R α} {g} {M : Fix I R α} (e : Γ.fix g = M) {mv : D → Γ.σ → _} {first : Unit → _}
    {choose : D₀ → τ → Option Bool × Γ.σ → Prog _ _ (ρ × Option Bool × Γ.σ)} (mv' : D → M.σ → Bool × M.σ)
    (start : PMF (I × τ × Option Bool × M.σ)) (μ : D₀ → τ → M.σ → PMF κ) (put : κ → M.σ → ρ × M.σ)
    (h : HEq (fun d s => fixed g (raise (mv d s))) fun d s => PMF.pure (mv' d s)) (h₀ : HEq (fixed g (raise (first ()))) start)
    (h₁ : HEq (fun c t s => fixed g (raise (choose c t s))) fun c t (s : Option Bool × M.σ) =>
      (μ c t s.2).map fun k => ((put k s.2).1, s.1, (put k s.2).2)) (A) :
    (Game.fix (drawn (late Γ o (fun x => no (.inl x)) false mv) (onBelow o) no first choose) g).worth A = avg start fun y =>
      before (M.late o (fun x => no (.inl x)) fun d s => .pure (mv' d s)) (onBelow o) no
        (fun c t s => (μ c t s.2).map fun k => ((put k s.2).1, s.1, (put k s.2).2)) (A y.1) y.2.1 y.2.2 := by
  subst e; cases h₀
  have late' := (fix_late Γ o (fun x => no (.inl x)) mv g).trans (congrArg _ (eq_of_heq h))
  refine (congrArg (Fix.worth · A) (fix_drawn ..)).trans ((worth_drawn ..).trans (congrArg _ (funext fun y => ?_)))
  have same {M M' : Fix I (Named R D) α} (e : M = M') {m m' s s'} (a : HEq m m') (b : HEq s s') :
      before (D := D₀) (ρ := ρ) M (onBelow o) no m (A y.1) y.2.1 s = before M' (onBelow o) no m' (A y.1) y.2.1 s' := by
    subst e; cases a; cases b; rfl
  exact same late' h₁ .rfl
end

variable {G : Drawing} {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} (g : Mirror.Tables)
/-- The new M_w at the tables. -/
abbrev matrixAt (d : Change) (t : Table) : WMatrix := g (.inl (.inl (.inr (place d F.name t))))
def leftMove (d : Change) (s : (leftGame F T N C g).σ) : Bool × (leftGame F T N C g).σ :=
  (decide (Short (d.moved s.2.1)), board F T N C d (ringElement s.2.1.ok) (matrixAt (F := F) g d s.1.1.pub) s.1, d.moved s.2.1, s.2.2)
def rightMove (d : Change) (s : (rightGame F T N C g).σ) : Bool × (rightGame F T N C g).σ :=
  (decide (Short (d.moved s.2.1.1.κ)), (board F T N C d 0 (matrixAt (F := F) g d s.1.1.1.pub) s.1.1, s.1.2),
    (moveDealt C d (matrixAt (F := F) g d s.2.1.1.table) s.2.1.1, s.2.1.2), s.2.2)
def leftPut (y : Values) (s : (leftGame F T N C g).σ) : Bodies × (leftGame F T N C g).σ :=
  (y.1, ({ s.1.1 with pub := fill y.1 s.1.1.pub }, s.1.2), put s.2.1 y, s.2.2)
def rightPut (y : Values) (s : (rightGame F T N C g).σ) : Bodies × (rightGame F T N C g).σ :=
  (y.1, (({ s.1.1.1 with pub := fill y.1 s.1.1.1.pub }, s.1.1.2), s.1.2), (putDealt y s.2.1.1, s.2.1.2), s.2.2)
theorem low_first (Y) : avg (low F T C g).first Y = avg (keysAt F g) fun κ => avg (zeroShares T) fun z =>
    Y ((κ.2, z), under F T C g ⟨κ.1, κ.2, z⟩ [] [] fun _ => .new) := by
  refine (first_under ..).trans ((congrArg (avg · _) (first_on ..)).trans ((avg_pure ..).trans ?_))
  refine (val_map ..).trans ((val_bind ..).trans ((congrArg (val _ _ · _) (keyGen_via ..)).trans
    ((val_via (H := base g) (fun z => gives_top (.inr z)) ..).trans (congrArg _ (funext fun κ => ?_)))))
  exact (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun z => val_pure ..)))
/-- After the change both games stand in the relation, on the moved keys and with the new handle. -/
theorem changed_le (x : Dealt) (K) (y : Values) (d : Change) (q) :
    let s := (leftPut g y ((begin F T N C x.table (Flat.dealt F T N x.table (x.share C) K)).2, x.κ, [])).2
    let t := (rightPut g y (((begin F T N C (blank x.table) (Flat.dealt F T N (blank x.table) x.z K)).2, 0),
      under F T C g x [] [] fun _ => .new)).2
    val (leftGame F T N C g).host (leftGame F T N C g).fin q (leftMove g d s).2 ≤
      val (rightGame F T N C g).host (rightGame F T N C g).fin q (rightMove g d t).2 := by
  intro s t
  let x' := moveDealt C d (matrixAt (F := F) g d (fill y.1 x.table)) (putDealt y x)
  let K' (p : Party × Party) : Key := if p.1 ∈ C ∨ p.2 ∈ C then d.keys p else K p
  let G : Ground F T N C := ⟨g, x', K'⟩
  let k := d.handle.getD (F.hash (.sharing x'.table.toPublished T N))
  have keys (i : Party) : (fun j => if i ∈ C ∨ j ∈ C then d.keys (min i j, max i j) else K (min i j, max i j)) =
      fun j => K' (min i j, max i j) := funext fun j => if_congr (by rcases le_total i j with e | e <;> simp [e, or_comm]) rfl rfl
  have share (i : Party) : d.share C (ringElement x.κ.ok) i (x.share C i) = x'.share C i := by
    show (if d.whole then _ else _) + _ = _ + ((if d.whole then _ else _) + _)
    split_ifs
    exacts [congrArg _ ((congrArg (· + _) ((Algebra.smul_def ..).trans (mul_zero _))).trans (zero_add _)).symm, add_assoc ..]
  let s' (i : Party) : State E := hand k (Flat.dealt F T N x'.table (x'.share C) K' i)
  have left : (leftMove g d s).2 = G.leftState ⟨x'.table, C.toList.map .corrupt⟩ s' [] :=
    Prod.ext (Prod.ext rfl (funext fun i => congrArg₂ (fun a b => State.mk (E := E) ⟨i, T, N, x'.table, k, a, b⟩ (fun _ => .idle)
      fun _ => none) (share i) (keys i))) rfl
  have right : (rightMove g d t).2 = G.rightState ⟨x'.table, C.toList.map .corrupt⟩ s' 0 [] [] fun _ => .new :=
    Prod.ext (Prod.ext (Prod.ext rfl (funext fun i => congrArg (fun b => State.mk (E := E) ⟨i, T, N, x'.table, k, x'.z i, b⟩
      (fun _ => .idle) fun _ => none) (keys i))) rfl) rfl
  rw [left, right]
  with_reducible exact Ground.run_hand (G := G) k q (rel_first G)
theorem oracle_le {s : (leftGame F T N C g).σ} {b d l cl u} (x : Move (scheme F T N)) (X Y) (hx : x.isOracle)
    (h : ∀ r, X (r, s) ≤ Y (r, b, under F T C g d l cl u)) :
    avg ((leftGame F T N C g).host x s) X ≤ avg ((rightGame F T N C g).host x (b, under F T C g d l cl u)) Y := by
  rcases x with z | _ | _ | _ <;> try cases hx
  refine ((avg_pure ..).trans_le (h _)).trans_eq (Eq.symm ((Up.avg_under ..).trans ?_))
  exact (val_map _ _ (op (.ora z)) (·, _) _).trans ((op_ora z).val _)
variable (G F T N C) in
abbrev leftAhead := ahead (leftGame F T N C g) Move.isOracle (Keygen.refusal F T N) (leftMove g)
  (fun (c : G.X) (_ : Unit) s => G.draw c s.2.1) (leftPut g)
variable (G F T N C) in
abbrev rightAhead := ahead (rightGame F T N C g) Move.isOracle (Keygen.refusal F T N) (rightMove g)
  (fun (c : G.X) (_ : Unit) s => G.draw c s.2.1.1.κ) (rightPut g)
theorem ahead_le (few : #C < T) (A : Keygen.Adversary G F T N) :
    (avg (leftGame F T N C g).first fun y => leftAhead G F T N C g (A (hide y.1)) () y.2) ≤
    avg (low F T C g).first fun y => avg (unif (Party × Party → Key)) fun K =>
      let b := begin F T N C (blank y.1.1) (Flat.dealt F T N (blank y.1.1) y.1.2 K)
      rightAhead G F T N C g (A (hide b.1)) () ((b.2, 0), y.2) := by
  rw [left_first, low_first]
  refine avg_le_avg fun κ _ => (avg_shares few (ringElement κ.1.ok) fun share => avg (unif (Party × Party → Key)) fun K =>
    let b := begin F T N C κ.2 (Flat.dealt F T N κ.2 share K); leftAhead G F T N C g (A (hide b.1)) () (b.2, κ.1, [])).trans_le
    (avg_le_avg fun z _ => avg_le_avg fun K _ => ?_)
  have e : hide (begin F T N C κ.2 (Flat.dealt F T N κ.2 (fun i => away C i • ringElement κ.1.ok + z i) K)).1 =
      hide (begin F T N C (blank κ.2) (Flat.dealt F T N (blank κ.2) z K)).1 := congrArg (blank κ.2, ·) (funext fun i => by
    by_cases m : i ∈ C
    · have zero : away C i • ringElement κ.1.ok + z i = z i := (congrArg (· • ringElement κ.1.ok + z i) (away_zero few m)).trans
        ((congrArg (· + z i) (zero_smul ZQ _)).trans (zero_add _))
      simp only [begin, if_pos m, Option.map_some, Flat.dealt, zero]; rfl
    · simp only [begin, if_neg m, Option.map_none])
  dsimp only
  rw [e]
  exact ahead_all (fun x X Y => oracle_le g x X Y) (fun _ => rfl) (fun c y _ => ⟨rfl, fun q => early_all
    (fun x X Y => oracle_le g x X Y) (fun d q h => ⟨h, changed_le g ⟨κ.1, κ.2, z⟩ K y d q⟩) q⟩) _
variable (G F T N C)
/-- The acts on shares over real commitments. -/
abbrev lower := (Flat.shares F T C).comp (Commit.real seals)
def lowMove (d : Change) (s : (lower F T C).σ) := (fun r => (r.1.1, r.1.2, r.2)) <$> ((fun W =>
  (decide (Short (d.moved s.1.1.κ)), moveDealt C d W s.1.1, s.1.2)) <$> call (R := Two (Commit.Call.Reply seals) PrfCall.Ans)
    (Sum.inl (.ora (.inl (.inr (place d F.name s.1.1.table)))))).serve ((Commit.real seals).inner PrfCall.Ans) s.2
def lowFirst (i : Unit) := (fun y => (Prod.map blank id y.1, (), y.2)) <$> (lower F T C).first i
def lowChoose (c : G.X) (_ : Unit) (s : (lower F T C).σ) :
    Prog (Empty ⊕ (lower F T C).Z) (Two Nothing (lower F T C).V) (Bodies × (lower F T C).σ) :=
  (fun y => (y.1, (putDealt y s.1.1, s.1.2), s.2)) <$> sample (G.draw c s.1.1.κ)
def upMove (d : Change) (s : (Flat.toSteps F T N C).σ) :
    Prog (Op E ⊕ Empty) (Two Op.Reply Nothing) (Change × (Flat.toSteps F T N C).σ) :=
  (fun W => (d, board F T N C d 0 W s.1, s.2)) <$> op (.ora (.inl (.inr (place d F.name s.1.1.pub))))
def upStore (b : Bodies) (s : (Flat.toSteps F T N C).σ) : (Flat.toSteps F T N C).σ := (({ s.1.1 with pub := fill b s.1.1.pub }, s.1.2), s.2)
def whole : Game (Given E) (Keygen.Reply G F T N) (Forgery types) :=
  drawn (joined (Flat.toSteps F T N C) (lower F T C) Move.isOracle (refusal F T N) false (upMove F T N C) (lowMove F T C))
    (onBelow Move.isOracle) (Keygen.refusal F T N) (fun i => right (lowFirst F T C i) >>= fun y =>
      (fun r => (hide r.1.1, y.2.1, none, r.1.2, r.2)) <$>
        ((Flat.toSteps F T N C).first y.1).serve ((lower F T C).inner (Flat.toSteps F T N C).V) y.2.2)
    fun x t s => (fun u => (id u.1, s.1, upStore F T N C u.1 s.2.1, u.2)) <$> right (lowChoose G F T C x t s.2.2)
def boxed : Game (Table × (Party → RQ)) (IdealKeygen.Drawn (Named (Op.Reply (E := E)) Change) G.X Bodies) Signer.Output :=
  drawn (late (lower F T C) Op.isOra any false (lowMove F T C)) (onBelow Op.isOra) any
    (fun i => (fun y => (y.1, y.2.1, none, y.2.2)) <$> lowFirst F T C i) fun x t s => (fun r => (r.1, s.1, r.2)) <$> lowChoose G F T C x t s.2
theorem boxed_eq (B) : (Commit.real seals).chance ((shares G F T C).run B) = (boxed G F T C).chance B :=
  chance_boxed (Flat.shares F T C) (Commit.real seals) (fun b _ => b) (fun _ _ => rfl) (fun _ => rfl) _ _
    (fun (c : G.X) s => G.draw c s.1.κ) (fun y s => (y.1, putDealt y s.1, s.2)) B
theorem steps_eq : toSteps G F T N C = IdealKeygen.relayed (sending (Flat.toSteps F T N C) Move.isOracle (refusal F T N) none
    (upMove F T N C)) (onBelow Move.isOracle) (Keygen.refusal F T N) hide id fun r s => (s.1, upStore F T N C r s.2) := rfl
theorem whole_eq (A) : (boxed G F T C).run ((toSteps G F T N C).run A) = (whole G F T N C).run A := by
  rw [steps_eq]
  unfold boxed whole
  with_reducible
    refine run_both (Flat.toSteps F T N C) (lower F T C) Move.isOracle Op.isOra (refusal F T N) any none false (c := id) ?_
      (upMove F T N C) ?_ (lowMove F T C) (Keygen.refusal F T N) any ?_ ?_ hide id (upStore F T N C) (lowFirst F T C)
      (lowChoose G F T C) A
  · rintro (z | _ | _ | _) s hx <;> try cases hx
    exact ⟨op (.ora z), rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  exacts [fun _ _ => ⟨rfl, fun _ => trivial⟩, fun _ _ => trivial, fun _ _ => trivial]
def wholePart : Up.Part (whole G F T N C) Cell.dist :=
  have : IsEmpty (Flat.toSteps F T N C).Z := inferInstanceAs (IsEmpty Empty)
  let P := (lowPart F T C).bare (Flat.toSteps F T N C); ⟨P.e, P.m, P.inj, P.law⟩
def leftRead (d : Change) (s : (Flat.ideal F T N C true).σ) : Prog (Empty ⊕ Cell) (Two Nothing Cell.Ans) (Bool × (Flat.ideal F T N C true).σ) :=
  (fun W => (decide (Short (d.moved s.2.1)), board F T N C d (ringElement s.2.1.ok) W s.1, d.moved s.2.1, s.2.2)) <$>
    call (Sum.inr (Sum.inl (Sum.inl (Sum.inr (place d F.name s.1.1.pub)))))
def leftChoose (c : G.X) (_ : Unit) (s : Option Bool × (Flat.ideal F T N C true).σ) :
    Prog (Empty ⊕ Cell) (Two Nothing Cell.Ans) (Bodies × Option Bool × (Flat.ideal F T N C true).σ) :=
  (fun y => (y.1, s.1, ({ s.2.1.1 with pub := fill y.1 s.2.1.1.pub }, s.2.1.2), put s.2.2.1 y, s.2.2.2)) <$> sample (G.draw c s.2.2.1)
theorem left_eq : randomised G F T N C true = drawn (late (Flat.ideal F T N C true) Move.isOracle (refusal F T N) false
    (leftRead F T N C)) (onBelow Move.isOracle) (Keygen.refusal F T N)
    (fun i => (fun y => (hide y.1, (), none, y.2)) <$> (Flat.ideal F T N C true).first i) (leftChoose G F T N C) := rfl
def leftPart : Up.Part (randomised G F T N C true) Cell.dist := ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩
theorem left_worth (A) : ((randomised G F T N C true).fix ((leftPart G F T N C).pull g)).worth A =
    avg (leftGame F T N C g).first fun y => leftAhead G F T N C g (A (hide y.1)) () y.2 := by
  have e := worth_both (Γ := Flat.ideal F T N C true) (M := leftGame F T N C g) (o := Move.isOracle) (no := Keygen.refusal F T N)
    (mv := leftRead F T N C) (first := fun i => (fun y => (hide y.1, (), none, y.2)) <$> (Flat.ideal F T N C true).first i)
    (choose := leftChoose G F T N C) rfl (leftMove g) ((leftGame F T N C g).first.map fun y => (hide y.1, (), none, y.2))
    (fun (c : G.X) _ s => G.draw c s.2.1) (leftPut g) (heq_of_eq (funext fun _ => funext fun _ => rfl))
    (heq_of_eq ((congrArg _ (raise_map ..)).trans (fixed_map ..))) (heq_of_eq (funext fun c => funext fun _ => funext fun s => rfl)) A
  have same {Γ Γ' : Game (Given E) (Keygen.Reply G F T N) (Forgery types)} (e : Γ = Γ') {g g'} (h : HEq g g') :
      (Γ.fix g).worth A = (Γ'.fix g').worth A := by subst e; cases h; rfl
  exact (same (left_eq G F T N C) .rfl).trans (e.trans (Hops.Tool.Hyb.avg_map ..))
theorem right_worth (A) : ((whole G F T N C).fix ((wholePart G F T N C).pull g)).worth A =
    avg (low F T C g).first fun y => avg (unif (Party × Party → Key)) fun K =>
      let b := begin F T N C (blank y.1.1) (Flat.dealt F T N (blank y.1.1) y.1.2 K)
      rightAhead G F T N C g (A (hide b.1)) () ((b.2, 0), y.2) := by
  let g' : (z : (Flat.toSteps F T N C).Z ⊕ (lower F T C).Z) → Two (Flat.toSteps F T N C).V (lower F T C).V z :=
    (wholePart G F T N C).pull g
  have lo : Game.fix (lower F T C) (fun z => g' (.inr z)) = low F T C g := fix_comp ..
  have e : Game.fix ((Flat.toSteps F T N C).comp (lower F T C)) g' = rightGame F T N C g :=
    (fix_comp ..).trans (congrArg₂ (fun X h => Fix.under X (Flat.toSteps F T N C) h) lo (funext fun e => e.elim))
  have one := worth_both (o := Move.isOracle) (no := Keygen.refusal F T N) (mv := fun d s =>
      (upMove F T N C d s.1).serve ((lower F T C).inner (Flat.toSteps F T N C).V) s.2 >>= fun r =>
        (fun u => (u.1, r.1.2, u.2)) <$> right (lowMove F T C r.1.1 r.2))
    (first := fun i => right (lowFirst F T C i) >>= fun y => (fun r => (hide r.1.1, y.2.1, none, r.1.2, r.2)) <$>
      ((Flat.toSteps F T N C).first y.1).serve ((lower F T C).inner (Flat.toSteps F T N C).V) y.2.2)
    (choose := fun x t s => (fun u => (id u.1, s.1, upStore F T N C u.1 s.2.1, u.2)) <$> right (lowChoose G F T C x t s.2.2))
    e (rightMove g) _ (fun (c : G.X) _ s => G.draw c s.2.1.1.κ) (rightPut g) (heq_of_eq (funext fun _ => funext fun _ => rfl)) .rfl
    (heq_of_eq (funext fun c => funext fun _ => funext fun s => rfl)) A
  refine one.trans ((avg_first (lower F T C) g' lo (lowFirst F T C ()) _ _ _ (·.2.2) _ .rfl .rfl _).trans ?_)
  refine (congrArg (avg · _) ((congrArg _ (raise_map ..)).trans (fixed_map ..))).trans ((Hops.Tool.Hyb.avg_map ..).trans ?_)
  have first : HEq (Game.fix (lower F T C) fun z => g' (.inr z)).first (low F T C g).first := by rw [lo]
  exact congrArg₂ avg (eq_of_heq first) (funext fun y => (val_map ..).trans (val_sample ..))
theorem whole_le (few : #C < T) (A) : (randomised G F T N C true).chance A ≤ (whole G F T N C).chance A := by
  have := countable_cell
  refine Up.compare' (leftPart G F T N C) (wholePart G F T N C) A A fun g => ?_
  rw [left_worth, right_worth]
  exact ahead_le g few A
theorem below_eq (A) : (Commit.real seals).chance ((shares G F T C).run ((toSteps G F T N C).run A)) = (whole G F T N C).chance A :=
  (boxed_eq ..).trans (congrArg (fun p : Unit → _ => odds (p ())) (whole_eq G F T N C A))
end Mirrored
theorem mirrors_holds : Mirrors := fun G _ F T N C A _ _ few =>
  (Mirrored.whole_le G F T N C few A).trans_eq (Mirrored.below_eq G F T N C A).symm
end Graupel.Flat.Tamper
