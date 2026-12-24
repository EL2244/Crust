import Glaze.Game.Quantum.Proof.Pool.Counts
import Glaze.Game.Quantum.Proof.Pool.Sides
/-! # Desks: what may stand in place of the bureau

A desk answers the calls of the coins and of the upper layer, measures lists and opens secrets. It sees the seats through a scene alone. -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Seeds
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Databases.Proof (played)
open scoped ENNReal
variable {Γ : Setting} {α Z Q Q' : Type} {V : Z → Type} {R : Q → Type} {R' : Q' → Type}

/-! ## Scenes -/
/-- The kind of the secret for the toss, and for the check. -/
def kind : Bool → Fin 3 | false => 0 | true => 1
/-- The list that a party has accepted. Seed and links are zero up to the check. -/
structure Sheet (Γ : Setting) where
  (tr : Bytes) (set : Finset (Party Γ.ρ)) (lines : Party Γ.ρ → Line) (size : ℕ) (seed : Dig) (links : ℕ → Four)
namespace Sheet
variable (p : Sheet Γ)
def cms : Bool → Party Γ.ρ → Dig | false, l => (p.lines l).2.1 | true, l => (p.lines l).2.2
/-- The point of the seed, for the secrets x. -/
def point : Bool → B32 → (Party Γ.ρ → B32) → {z : Ora₂ Γ // z.Ans = Dig}
  | false, id, x => ⟨.toss p.tr id (onSet p.set fun l => ((p.lines l).1, (p.lines l).2.1, x l)), rfl⟩
  | true, id, x => ⟨.checkSeed id p.seed (onSet p.set fun l => ((p.lines l).2.2, x l)), rfl⟩
/-- The points under a seed that all holders of the list read, and those that depend on the links. -/
def under : Bool → Dig → List (Ora₂ Γ)
  | false, seed => .link seed :: p.set.toList.flatMap fun l => (List.range p.size).map (.tossOut seed l)
  | true, seed => (List.range p.size).map (.weights seed)
def views : Bool → Dig → List (Ora₂ Γ) | false, _ => [] | true, seed => [.view p.seed seed ((List.range p.size).map p.links)]
end Sheet
/-- The honest commitments, the secrets and salts that have opened, and the lists of the parties that have opened a secret. -/
structure Scene (Γ : Setting) where
  (made : Label Γ → Option Dig) (shown : Set (Label Γ)) (sheet : Bool → B32 → Party Γ.ρ → Option (Sheet Γ))
def scene (u : Up Γ) : Scene Γ where
  made h := (u.seats h.2.2 h.2.1).bind fun p => if ![1, 1, 5] h.1 ≤ p.step then some (![p.own.2.1, p.own.2.2, p.commit] h.1) else none
  shown := {h | ∃ p ∈ u.seats h.2.2 h.2.1, ![2, 4, 6] h.1 ≤ p.step}
  sheet
    | false, id, i => ((u.seats i id).filter (2 ≤ ·.step)).map fun p => ⟨u.tr.getD [], p.set, p.lines, p.size, 0, 0⟩
    | true, id, i => ((u.seats i id).filter (4 ≤ ·.step)).map fun p => ⟨u.tr.getD [], p.set, p.lines, p.size, p.seed, p.links⟩
/-- After a secret of the pool id has opened: seeds for all lists whose secrets are known. -/
def settle (level : ℕ) (k : Bool) (w : Scene Γ) (id : B32) (s : Bureau Γ) : Work V Γ (Bureau Γ) :=
  (List.finRange Γ.ρ.N).foldlM (fun s i => (do let p ← w.sheet k id i; pure (p, ← s.secrets (kind k) id p.set (p.cms k))).elim (pure s) fun (p, x) => do
    let s ← s.draw level (p.point k id x) (p.under k)
    s.fill level (p.views k (cast (p.point k id x).2 <$> s.written (p.point k id x).1 |>.getD 0))) s

theorem tree_abs {P α β σ τ : Type} {RP : P → Type} {S : Regs} (abs : σ → τ) {h : (x : P) → σ → Prog Q R (RP x × σ)} {h' : (x : P) → τ → Prog Q R (RP x × τ)}
    {fin : α → σ → Prog Q R β} {fin' : α → τ → Prog Q R β} (e : ∀ x s, (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s))
    (e' : ∀ a s, fin a s = fin' a (abs s)) (t : Tree S P RP α) (s : σ) : t.serve h fin s = t.serve h' fin' (abs s) := by
  induction t generalizing s with
  | ret a => rw [Tree.serve, Tree.serve, e']
  | draw p k ih => exact congrArg (Tree.draw p) (funext fun b => ih b s)
  | ask x k ih =>
    rw [Tree.serve, Tree.serve, ← e, Prog.map_eq, after_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
  | act m op k ih => exact congrArg (Tree.act m op) (funext fun i => ih i s)
  | layer l f k ih =>
    refine congrArg₂ (Tree.layer l) (funext fun x => ?_) (ih s)
    rw [← serve_abs abs e, Functor.map_map]
theorem run_abs {P α β X T Y : Type} {RP : P → Type} {F F' : Extract.Front RP α X T Y R β} (abs : F.σ → F'.σ) (s : abs F.start = F'.start)
    (e : ∀ x s, (fun r => (r.1, abs r.2)) <$> F.host x s = F'.host x (abs s)) (e' : ∀ a s, F.last a s = F'.last a (abs s)) (p) : F.run p = F'.run p := by
  simp only [Extract.Front.run, ← s, ← serve_abs abs e, bind_map_left, e']
theorem played_start {X T Y α σ : Type} [Fintype X] [LinearOrder X] [Fintype Y] [Inhabited Y] (mark : X → Y → T) (host : (x : Q) → σ → PMF (R x × σ))
    {S : Regs} (t : Extract.Player S X T Y R α) (ψ s) : played mark host t (Extract.empty ψ, ∅, s) = lawWith host (Extract.simulated mark t ψ) s := rfl

/-! ## Desks -/
abbrev On (Γ : Setting) (R : Q → Type) := Extract.Code (Cell₂ Γ) (Label Γ × Dig) Dig R
structure Desk (Γ : Setting) (V : Z → Type) (R : Q → Type) where
  β : Type
  serve : (x : PadOp Γ ⊕ Rest Γ) → β → On Γ R (Two (fun _ => Coin) Rest.Ans x × β)
  read : β → (z : Ora₂ Γ) → On Γ R z.Ans
  hash : Bytes → On Γ R Out
  session : (z : Ora Γ) → On Γ R z.Ans
  own : (z : Z) → On Γ R (V z)
  hold : Fin 3 → B32 → Finset (Party Γ.ρ) → (Party Γ.ρ → Dig) → β → On Γ R β
  opening : Bool → Scene Γ → B32 → Party Γ.ρ → β → On Γ R (B32 × β)
/-- The upper layer after step 2, and after step 4. -/
def second (u : Up Γ) (i : Party Γ.ρ) (tr : Bytes) (id : B32) (p : Seat Γ) (lines : Party Γ.ρ → Line) : Up Γ :=
  { u.sit i id { p with step := 2, lines } with
    board := { u.board with bound := fun r => if r.1 = id ∧ r.2.1 ∈ p.set ∧ r.2.2 = (lines r.2.1).1 then (u.board.bound r).or (some none) else u.board.bound r }
    tr := some (u.tr.getD tr), lists := if u.lists id = none ∧ p.set = ∅ then update u.lists id (some lines) else u.lists }
def fourth (u : Up Γ) (i : Party Γ.ρ) (tr : Bytes) (id : B32) (p : Seat Γ) (links : ℕ → Four) : Up Γ :=
  { u.sit i id { p with step := 4, links } with tr := some (u.tr.getD tr) }
namespace Desk
variable (D : Desk Γ V R) (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ)
def through (x : Mid Γ) (s : Up Γ × CoinSt Γ × D.β) : On Γ R (x.Ans × Up Γ × CoinSt Γ × D.β) := (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$>
  ((upper C Qa Qr x s.1).serve (coinLayer C false) s.2.1).serve D.serve s.2.2
/-- Both lists of commitments are measured, and then the secret for the toss opens. -/
def accept (w : Scene Γ) (id : B32) (i : Party Γ.ρ) (S : Finset (Party Γ.ρ)) (lines : Party Γ.ρ → Line) (b : D.β) : On Γ R (B32 × D.β) := do
  D.opening false w id i (← D.hold 1 id S (fun l => (lines l).2.2) (← D.hold 0 id S (fun l => (lines l).2.1) b))
def middle : (x : Mid Γ ⊕ Bytes) → Up Γ × CoinSt Γ × D.β → On Γ R (Two Mid.Ans (fun _ => Out) x × Up Γ × CoinSt Γ × D.β)
  | .inr y, s => (·, s) <$> D.hash y
  | .inl (.ora z), s => (·, s) <$> D.session z
  | .inl (.ora₂ z), s => (·, s) <$> D.read s.2.2 z
  | .inl (.pool i tr id x), s => (s.1.seats i id).elim (pure (none, s)) fun p => match x with
    | .pool2 _ lines => if i ∉ C ∧ p.step = 1 ∧ lines i = p.own then let u := second s.1 i tr id p lines
        (fun r => (some (.secret r.1), u, s.2.1, r.2)) <$> D.accept (scene u) id i p.set lines s.2.2 else pure (none, s)
    | .pool3 .. => if p.step = 2 then D.through C Qa Qr (.pool i tr id x) s else pure (none, s)
    | .pool4 _ links => if i ∉ C ∧ p.step = 3 then let u := fourth s.1 i tr id p links
        (fun r => (some (.secret r.1), u, s.2.1, r.2)) <$> D.opening true (scene u) id i s.2.2 else pure (none, s)
    | .pool5 .. => if p.step = 4 then D.through C Qa Qr (.pool i tr id x) s else pure (none, s)
    | .pool6 _ commits => if i ∉ C ∧ p.step = 5 ∧ commits i = p.commit then do
        D.through C Qa Qr (.pool i tr id x) (s.1, s.2.1, ← D.hold 2 id p.set commits s.2.2) else pure (none, s)
    | .pool7 .. => if p.step = 6 then D.through C Qa Qr (.pool i tr id x) s else pure (none, s)
    | _ => pure (none, s)
  | .inl x, s => D.through C Qa Qr x s
/-- The world around a desk, where fin reads the verdict and the last state of the desk. -/
def world (start : D.β) (fin : Prop → D.β → Prop) (u : Setup Γ) :
    Extract.Front (Two (Move.Reply (S := scheme₂ Γ)) V) (Forgery (types Γ)) (Cell₂ Γ) (Label Γ × Dig) Dig R Prop where
  σ := (Log (scheme₂ Γ) × (Party Γ.ρ → Hybrid.Own Γ)) × Up Γ × CoinSt Γ × D.β
  start := ((⟨(handed C u).1, C.toList.map .corrupt⟩, fun i => ({}, { key := u.2.1.heldBy i, pair := 0 })), {}, {}, start)
  host
    | .inl x, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (calling C Qa Qs Qr u.key x s.1).serve (D.middle C Qa Qr) s.2
    | .inr z, s => (·, s) <$> D.own z
  last f s := (fun r => fin r.1 s.2.2.2) <$> (((model₂ Γ Qa Qs Qr).unapproved 0 f ⟨s.1.1, fun i => (dealt u.key u.2.1 0 i, fun _ => none), {}⟩).via
    Hybrid.oracles).serve (D.middle C Qa Qr) s.2
/-- The chance of a win with the database, over a host for the other calls. -/
def odds {σ : Type} (start : D.β) (fin : Prop → D.β → Prop) (u : Setup Γ) (𝒜 : Quantal (scheme₂ Γ) V) (host : (x : Q) → σ → PMF (R x × σ)) (t : σ) : ℝ≥0∞ :=
  Common.mean (played mark₂ host ((D.world C Qa Qs Qr start fin u).player 𝒜 (handed C u)) (Extract.empty 𝒜.start, ∅, t)) fun r => ind r.1
/-- The desk whose calls take the route r. -/
def via (r : (x : Call (Cell₂ Γ) (Label Γ × Dig) Q) → On Γ R' (x.Reply Dig R)) : Desk Γ V R' :=
  ⟨D.β, fun x b => (D.serve x b).via r, fun b z => (D.read b z).via r, fun y => (D.hash y).via r, fun z => (D.session z).via r, fun z => (D.own z).via r,
    fun k id S cms b => (D.hold k id S cms b).via r, fun k w id i b => (D.opening k w id i b).via r⟩
/-- The second desk is the first, read through a map of states. -/
structure Abs (D D' : Desk Γ V R) (abs : D.β → D'.β) : Prop where
  serve : ∀ x b, (fun r => (r.1, abs r.2)) <$> D.serve x b = D'.serve x (abs b)
  read : ∀ b z, D.read b z = D'.read (abs b) z
  hash : D.hash = D'.hash
  session : D.session = D'.session
  own : D.own = D'.own
  hold : ∀ k id S cms b, abs <$> D.hold k id S cms b = D'.hold k id S cms (abs b)
  opening : ∀ k w id i b, (fun r => (r.1, abs r.2)) <$> D.opening k w id i b = D'.opening k w id i (abs b)
variable {D C Qa Qs Qr} {D' : Desk Γ V R} {abs : D.β → D'.β} {start fin fin'} {u : Setup Γ}
theorem Abs.middle (h : Abs D D' abs) (x s) : (fun r => (r.1, r.2.1, r.2.2.1, abs r.2.2.2)) <$> D.middle C Qa Qr x s =
    D'.middle C Qa Qr x (s.1, s.2.1, abs s.2.2) := by
  have pass (x s) : (fun r => (r.1, r.2.1, r.2.2.1, abs r.2.2.2)) <$> D.through C Qa Qr x s = D'.through C Qa Qr x (s.1, s.2.1, abs s.2.2) := by
    simp only [through, ← serve_abs abs h.serve, Functor.map_map]
  rcases x with x | y
  swap; · simp only [Desk.middle, h.hash, Functor.map_map]
  cases x with
  | ora z => simp only [Desk.middle, h.session, Functor.map_map]
  | ora₂ z => simp only [Desk.middle, h.read, Functor.map_map]
  | pool i tr id x =>
    simp only [Desk.middle]
    rcases s.1.seats i id with _ | p
    · rfl
    cases x <;> simp only [Option.elim_some] <;> (try split_ifs) <;> first
      | rfl | exact pass ..
      | (simp only [accept, ← h.hold, ← h.opening, bind_map_left, _root_.map_bind, Functor.map_map]; try exact congrArg _ (funext fun _ => pass ..))
  | _ => exact pass ..
theorem Abs.host (h : Abs D D' abs) (x s) : (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, abs r.2.2.2.2)) <$> (D.world C Qa Qs Qr start fin u).host x s =
    (D'.world C Qa Qs Qr (abs start) fin' u).host x (s.1, s.2.1, s.2.2.1, abs s.2.2.2) := by
  rcases x with x | z
  · simp only [world, ← serve_abs (fun s : Up Γ × CoinSt Γ × D.β => (s.1, s.2.1, abs s.2.2)) h.middle, Functor.map_map]
  · simp only [world, h.own, Functor.map_map]
theorem Abs.last (h : Abs D D' abs) (e : ∀ r b, fin r b = fin' r (abs b)) (f s) : (D.world C Qa Qs Qr start fin u).last f s =
    (D'.world C Qa Qs Qr (abs start) fin' u).last f (s.1, s.2.1, s.2.2.1, abs s.2.2.2) := by
  simp only [world, ← serve_abs (fun s : Up Γ × CoinSt Γ × D.β => (s.1, s.2.1, abs s.2.2)) h.middle, Functor.map_map, e]
theorem Abs.player (h : Abs D D' abs) (e : ∀ r b, fin r b = fin' r (abs b)) (𝒜 : Quantal (scheme₂ Γ) V) (i) :
    (D.world C Qa Qs Qr start fin u).player 𝒜 i = (D'.world C Qa Qs Qr (abs start) fin' u).player 𝒜 i :=
  tree_abs (fun s : (D.world C Qa Qs Qr start fin u).σ => ((s.1, s.2.1, s.2.2.1, abs s.2.2.2) : (D'.world C Qa Qs Qr (abs start) fin' u).σ))
    h.host (h.last e) _ _
theorem Abs.run (h : Abs D D' abs) (e : ∀ r b, fin r b = fin' r (abs b)) (p) :
    (D.world C Qa Qs Qr start fin u).run p = (D'.world C Qa Qs Qr (abs start) fin' u).run p :=
  run_abs (F := D.world C Qa Qs Qr start fin u) (F' := D'.world C Qa Qs Qr (abs start) fin' u) (fun s => (s.1, s.2.1, s.2.2.1, abs s.2.2.2)) rfl
    h.host (h.last e) p
theorem middle_via (r : (x : Call (Cell₂ Γ) (Label Γ × Dig) Q) → On Γ R' (x.Reply Dig R)) (x s) :
    (D.via r).middle C Qa Qr x s = (D.middle C Qa Qr x s).via r := by
  have pass (x s) : (D.via r).through C Qa Qr x s = (D.through C Qa Qr x s).via r := by
    simp only [through, via_map, via_serve]; rfl
  rcases x with x | y
  swap; · exact (via_map ..).symm
  cases x with
  | ora z => exact (via_map ..).symm
  | ora₂ z => exact (via_map ..).symm
  | pool i tr id x =>
    simp only [Desk.middle]
    rcases s.1.seats i id with _ | p
    · rfl
    cases x <;> simp only [Option.elim_some] <;> (try split_ifs) <;> first
      | rfl | exact pass .. | (simp only [accept, pass, via_bind, via_map]; rfl)
  | _ => exact pass ..
theorem host_via (r : (x : Call (Cell₂ Γ) (Label Γ × Dig) Q) → On Γ R' (x.Reply Dig R)) (x s) :
    ((D.via r).world C Qa Qs Qr start fin u).host x s = ((D.world C Qa Qs Qr start fin u).host x s).via r := by
  rcases x with x | z
  · simp only [world, via_map, via_serve, funext₂ (middle_via (D := D) (C := C) (Qa := Qa) (Qr := Qr) r)]; rfl
  · exact (via_map ..).symm
theorem last_via (r : (x : Call (Cell₂ Γ) (Label Γ × Dig) Q) → On Γ R' (x.Reply Dig R)) (f s) :
    ((D.via r).world C Qa Qs Qr start fin u).last f s = ((D.world C Qa Qs Qr start fin u).last f s).via r := by
  simp only [world, via_map, via_serve, funext₂ (middle_via (D := D) (C := C) (Qa := Qa) (Qr := Qr) r)]; rfl
end Desk

/-! ## The bureau as a desk -/
variable (C : Finset (Party Γ.ρ)) (Qa Qs Qr level : ℕ)
def desk : Desk Γ V (Ground (Γ := Γ) V) where
  β := Bureau Γ
  serve := Bureau.serve C level
  read b z := lifted (b.read z)
  hash y := ground (.inl (.inl y))
  session := Bureau.session
  own z := ground (.inr (.inl z))
  hold k id S cms b := b.hold level k id S cms
  opening k w id i b := do let r ← b.show level (kind k, id, i); (r.1, ·) <$> settle level k w id r.2
/-- The first state of the bureau, and the verdict. -/
def opens (u : Setup Γ) : Bureau Γ := { K := u.2.2, bad := 6 ≤ level ∧ ¬ Lone C u.2.2 }
def clean (r : Prop) (b : Bureau Γ) : Prop := r ∧ ¬ b.bad
theorem tosses_eq (u : Up Γ) (id) (b : Bureau Γ) : b.tosses (V := V) level u (u.tr.getD []) id = settle level false (scene u) id b := by
  refine congrArg (List.foldlM · b _) (funext fun s => funext fun i => ?_)
  simp only [scene]
  rcases (u.seats i id).filter _ with _ | p
  · rfl
  show Option.elim (s.secrets 0 id p.set (fun l => (p.lines l).2.1) >>= _) _ _ = Option.elim (s.secrets 0 id p.set (fun l => (p.lines l).2.1) >>= _) _ _
  rcases s.secrets 0 id p.set _ with _ | x
  · rfl
  refine (bind_pure _).symm.trans (congrArg _ (funext fun s => ?_))
  simp only [Sheet.views, Bureau.fill, List.foldlM_nil, ite_self]
theorem checks_eq (u : Up Γ) (id) (b : Bureau Γ) : b.checks (V := V) level u id = settle level true (scene u) id b := by
  refine congrArg (List.foldlM · b _) (funext fun s => funext fun i => ?_)
  simp only [scene]
  rcases (u.seats i id).filter _ with _ | p
  · rfl
  show Option.elim (s.secrets 1 id p.set (fun l => (p.lines l).2.2) >>= _) _ _ = Option.elim (s.secrets 1 id p.set (fun l => (p.lines l).2.2) >>= _) _ _
  rcases s.secrets 1 id p.set _ with _ | x
  · rfl
  refine congrArg (Prog.bind _) (funext fun s => ?_)
  simp only [Sheet.views, Sheet.point]
  cases s.written _ <;> rfl
theorem middle_eq : middle (V := V) C Qa Qr level = (desk C level).middle C Qa Qr := by
  funext x s
  rcases x with x | y
  swap; · rfl
  cases x with
  | ora z => cases z <;> rfl
  | pool i tr id x =>
    simp only [middle, Desk.middle]
    rcases e : s.1.seats i id with _ | p
    · rfl
    cases x <;> simp only [Option.elim_some] <;> (try split_ifs with c) <;> try rfl
    · rename_i id' lines
      have one (b : Bureau Γ) : through (V := V) C Qa Qr level (.pool i tr id (.pool2 id' lines)) (s.1, s.2.1, b) =
          (fun r => (some (.secret r.1), second s.1 i tr id p lines, s.2.1, r.2)) <$> b.show level (0, id, i) := by
        simp only [through, upper, c.1, not_false_eq_true, if_true, e, Option.elim_some, Hybrid.pooling, c.2, and_self, Hybrid.completing, Hybrid.sec,
          serve_seq, serve_call, Common.serve_map, coinLayer, bind_map_left, Bureau.serve, _root_.map_bind, pure_bind]
        rw [map_eq_pure_bind]
        refine congrArg _ (funext fun r => ?_)
        by_cases k : s.1.lists id = none ∧ p.set = ∅
        · rw [dif_pos ⟨k.1, by simp [k.2], 0, by simp [k.2]⟩, second, if_pos k]; rfl
        · rw [dif_neg fun k' => k ⟨k'.1, eq_empty_of_forall_notMem fun l hl => by obtain ⟨sd, k⟩ := k'.2.2; cases k l hl⟩, second, if_neg k]; rfl
      simp only [one, Desk.accept, desk, bind_map_left, _root_.map_bind, Functor.map_map, ← tosses_eq]; rfl
    · rename_i id' links
      have one : through (V := V) C Qa Qr level (.pool i tr id (.pool4 id' links)) s =
          (fun r => (some (.secret r.1), fourth s.1 i tr id p links, s.2.1, r.2)) <$> s.2.2.show level (1, id, i) := by
        simp only [through, upper, c.1, not_false_eq_true, if_true, e, Option.elim_some, Hybrid.pooling, c.2, Hybrid.sec, serve_call, Common.serve_map,
          coinLayer, Bureau.serve, Functor.map_map]
        rfl
      simp only [one, desk, bind_map_left, _root_.map_bind, Functor.map_map, ← checks_eq]; rfl
  | _ => rfl
theorem world_eq (u : Setup Γ) : world (V := V) C Qa Qs Qr level u = (desk C level).world C Qa Qs Qr (opens C level u) clean u := by
  unfold world Desk.world
  rw [← middle_eq]
  congr 1
  funext x s; cases x <;> rfl
theorem deeply_eq (ν : (z : Z) → PMF (V z)) (𝒜 : Quantal (scheme₂ Γ) V) : deeply C Qa Qs Qr level ν 𝒜 = (Common.mean (setup Γ) fun u =>
    (desk C level).odds C Qa Qs Qr (opens C level u) clean u 𝒜 (ro (laws ν)) fun _ => none).toReal := by
  rw [deeply, Env.pr_eq_mean]
  refine congrArg _ ((Common.mean_pure ..).trans ((mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun u => ?_))))
  rw [world_eq]; unfold Desk.odds; rw [played_start]; rfl

end Glaze.Game.Quantum.Pool.Seeds
