import Graupel.Keygen.Links.Proof.Own.Plan
/-! # Both games with tests as calls, and the number of tests -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Probed
open Common Common.Channels Moulin.Engine Classical Finset Function
variable {G : Setup} {α β X : Type} {RX : X → Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α)

theorem ground_forget (x) (z : Held Γ) : (groundP (F := F) ρ s x z).via (forget (·.1.1)) = Named.ground ρ s x z := by
  have other (p : Named.Lines F Γ (Asked F Γ x × Held Γ)) : ((p.via fun | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (.inl y)) .ret :
      LinesP F Γ _).via (forget (·.1.1))) = p := by
    rw [via_via]; exact (congrArg p.via (funext fun y => by cases y <;> rfl)).trans (via_self p)
  unfold groundP; split
  · simp only [Named.ground, primitives, stream, test]; split_ifs <;> rfl
  · exact other _
theorem lines_forget (x) (w : Whole Γ) : (linesP (F := F) Φ ρ L s x w).via (forget (·.1.1)) = Named.lines Φ ρ L s x w := by
  rw [linesP, Named.lines, via_map, via_serve]
  congr 2; funext y z
  rcases y with y | y
  · simp only [carriedP, Named.carried, via_map, via_serve, ground_forget]
  · rfl
theorem left_forget (p : Prog K.Z K.V β) : (p.via fun y => (.ask (.inl y) .ret : OpenP K Γ RX _)).via (forgetO K) =
    p.via fun y => .ask (.inl y) .ret := via_via ..
theorem host_forget (x) (t : Whole Γ × K.σ) : (hostP (RX := RX) Φ ρ L s K x t).via (forgetO K) = Named.host Φ ρ L s K x t := by
  rcases x with x | x
  swap; · rfl
  rw [hostP, Named.host, via_map, via_serve, ← lines_forget, serve_via]
  congr 2; funext y k
  rcases y with y | y | y
  exacts [(left_forget K _).trans (serve_call (Named.atop K) (.inl y) k).symm, rfl, rfl]
theorem constants_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x)) : (constants (G := G)).via r = constants := by
  have := congrArg (Prod.fst <$> ·) ((serve_still r (constants (G := G)) ()).symm.trans (Apart.serve_constants _ ()))
  simpa only [Functor.map_map, id_map'] using this
attribute [local irreducible] constants in
theorem opened_forget (A : Named.Beside F Γ RX α) :
    Graupel.Keygen.Links.Cut.opened Φ ρ L K A = (openedP Φ ρ L K A).via (forgetO K) := by
  simp only [Graupel.Keygen.Links.Cut.opened, openedP, via_bind, via_map, constants_via, left_forget, via_serve, host_forget]

theorem tests_test (k : Named Γ) (i j x t) : (test k i j x t).Calls Sum.isRight 1 := .ite trivial ⟨le_rfl, fun _ => trivial⟩
theorem tests_lines (x : Move F Γ ⊕ Small Γ) (w : Whole Γ) : (linesP Φ ρ L s x w).Calls (Sum.elim (fun _ => false) Sum.isRight)
    (256 * (Sum.elim isMessage (fun _ => false) x).toNat) := by
  refine Prog.Calls.map (Prog.Calls.serve (fun y z => ?_) (Apart.calls_padding Φ (o := Sum.elim isMessage fun _ => false)
    (fun _ _ _ _ _ _ => rfl) x w.1) _)
  rcases y with y | y
  swap; · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  refine Prog.Calls.map ((Prog.Calls.serve (k := 1) (o := Sum.elim (onPrim isTest) fun _ => false) (fun y b => ?_) ?_ _).mono (one_mul _).le)
  · unfold groundP; split
    · exact Prog.Calls.map (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (tests_test ..))
    · exact (Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)).mono
        (Nat.zero_le _)
  · rcases y with y | y
    · exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩)
        (calls_wire (o := isTest) (a := 1) (b := 0) (c := 0) (fun x => by simp) L _ y z.1)).mono (by simp)
    · exact ⟨le_rfl, fun _ => trivial⟩
theorem tests_left (p : Prog K.Z K.V β) : (p.via fun y => (.ask (.inl y) .ret : OpenP K Γ RX _)).Calls (isTestO K) 0 :=
  Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)
abbrev message : (Move F Γ ⊕ Small Γ) ⊕ X → Bool := Sum.elim (Sum.elim isMessage fun _ => false) fun _ => false
theorem tests_host (x) (t : Whole Γ × K.σ) : (hostP (RX := RX) Φ ρ L s K x t).Calls (isTestO K) (256 * (message x).toNat) := by
  rcases x with x | x
  swap; · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  refine Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun y k => ?_) (tests_lines Φ ρ L s x t.1) _).mono (one_mul _).le)
  rcases y with y | y
  exacts [tests_left K _, ⟨(one_mul _).ge, fun _ => trivial⟩]
attribute [local irreducible] constants in
theorem tests_opened {A : Named.Beside F Γ RX α} {m} (h : ∀ y, (A y).Calls message m) : (openedP Φ ρ L K A).Calls (isTestO K) (256 * m) :=
  (Apart.constants_free _).bind_le (b := 256 * m) (fun s => (tests_left K _).bind_le (b := 256 * m) (fun y =>
    Prog.Calls.bind_le (a := 256 * m) (b := 0) (Prog.Calls.serve (tests_host Φ ρ L s K) (h _) _) (fun _ => (tests_left K _).map) le_rfl)
      (by simp)) (by simp)
end MoulinUnaided.EngineWire.Probed

namespace Graupel.Keygen.Links.Own
open Classical Finset Function Common Common.Threshold Common.Channels Whole
open MoulinUnaided MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Probed
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}
  {Q : ℕ} (L : Limits) (n : ℕ) {X : Type} {RX : X → Type}

theorem via_mapM {Z Z' ι β : Type} {V : Z → Type} {V' : Z' → Type} (g : (x : Z) → Prog Z' V' (V x)) (f : ι → Prog Z V β) (l : List ι) :
    (l.mapM f).via g = l.mapM fun y => (f y).via g := by
  induction l with
  | nil => rfl
  | cons y l ih => simp only [List.mapM_cons, via_bind, via_pure, ih]
theorem own_forget (s x u) : (ownP (RX := RX) J loads F Q L n s x u).via (forgetO _) = host J loads F Q L n s x u := by
  obtain ⟨⟨w, k⟩, p⟩ := u
  have net (x) : ((fun r => (r.1, r.2, p)) <$> netP (RX := RX) J loads F Q L n s x (w, k)).via (forgetO _) =
      (fun r => (r.1, r.2, p)) <$> Named.host J.wider (Program.rules T N C R n) L s (Later J loads F Q) x (w, k) := by
    rw [via_map, host_forget]
  rcases x with ((y | _ | _ | _ | ⟨c, v, tags⟩ | _ | _) | _) | _
  case inl.inl.base =>
    rcases y with (y | y | ⟨s, y | y | y | ⟨i, ⟨_, _, _, _⟩ | ⟨_, _, _⟩⟩⟩) | y
    case inl.name => rfl
    case inl.within.inr.inr.inr.begin =>
      rw [ownP, host]
      cases p (s, i)
      exacts [rfl, net _]
    all_goals exact net _
  case inl.inl.pass =>
    rw [ownP, host]
    rcases w.2.2.1.runs[c]? with _ | a
    · rfl
    dsimp only [Option.elim_some]
    rcases e : a.kept with _ | y
    · rw [if_neg (by simp)]; rfl
    rcases e' : y.out with _ | o
    · rw [if_neg (by simp [e'])]; simp only [Option.bind_some, e']; rfl
    simp only [Option.bind_some, e', Option.map_some, Option.isSome_some, true_and, Probed.Bare, and_assoc, rows, e, Option.elim_some]
    split_ifs
    swap; · rfl
    rw [via_map, via_via, via_mapM, bind_pure_comp]
    congr 2; funext j
    unfold test expected; dsimp only; split_ifs <;> rfl
  all_goals exact net _
theorem tests_own (h : N ≤ 128) (s x u) : (ownP (RX := RX) J loads F Q L n s x u).Calls (isTestO _) (256 * (message x).toNat) := by
  unfold ownP; split
  · rename_i c _ _ w k p
    cases w.2.2.1.runs[c]? with
    | none => trivial
    | some a =>
      refine .ite (Prog.Calls.map ((Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩)
        (calls_mapM (fun _ => tests_test ..) _)).mono ?_)) trivial
      have : #(univ.erase a.party) ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin N)
      show 1 * (_ * 1) ≤ 256 * 1
      rw [length_sort]
      omega
  · trivial
  · split
    exacts [(tests_host ..).map, trivial]
  · exact (tests_host ..).map
attribute [local irreducible] constants in
theorem opens : Opens := fun T N C R J loads E F Q L n X υ RX H A => by
  refine ⟨?_, opened_forget .., fun m h hA => ?_⟩
  · rw [opened, ownOpened, via_bind, constants_via]
    refine congrArg _ (funext fun s => ?_)
    rw [via_bind, via_serve, funext₂ (own_forget L n s)]
    exact congrArg _ (funext fun r => ((via_map ..).trans (congrArg _ (left_forget (Later J loads F Q) _))).symm)
  have hA (y) : (A y).Calls message m := (hA y).of_le fun y => by rcases y with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> exact id
  exact ⟨(Apart.constants_free _).bind_le (b := 256 * m) (fun s => Prog.Calls.bind_le (a := 256 * m) (b := 0)
    (Prog.Calls.serve (tests_own L n h s) (hA _) _) (fun _ => (tests_left _ _).map) le_rfl) (by simp), tests_opened _ _ _ _ hA⟩
end Graupel.Keygen.Links.Own
