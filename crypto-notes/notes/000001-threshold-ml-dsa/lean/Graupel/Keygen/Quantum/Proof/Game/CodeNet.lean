import Graupel.Keygen.Quantum.Statement.Game
import Graupel.Keygen.Links.Proof.PricesMoves
import Graupel.Keygen.Links.Proof.JoinCalls
/-! # The calls of a move in the network with G as an oracle -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Quantum.Game
open Classical Finset Function Common MoulinUnaided MoulinUnaided.EngineWire
open Moulin.Engine (Setup Face After Rules Crs Top)
open Links.Counts (calls_off)

section
variable {P : Tosses.Plan}
theorem calls_total (s k r) (l : List P.Id) (m) :
    (Tosses.Lifted.total (call : (x : Tosses.Hash P) → Prog _ (Tosses.Hash.Ans P) _) s k r l m).Calls (fun _ => true) l.length := by
  induction l generalizing m with
  | nil => trivial
  | cons j l ih => exact ⟨Nat.le_add_left .., fun y => .ite (ih _) trivial⟩
theorem calls_real (x : Tosses.Call P) (z) : (Tosses.Lifted.real x z).Calls (fun _ => true) (P.N + 2) := by
  cases x with
  | G x => exact ⟨Nat.le_add_left .., fun _ => trivial⟩
  | commit s j =>
    rw [Tosses.Lifted.real]; split
    exacts [trivial, fun _ _ => ⟨Nat.le_add_left .., fun _ => trivial⟩]
  | reveal => trivial
  | read s k r =>
    refine (calls_total s k r _ 0).bind_le (b := 2) (fun m => Prog.Calls.map ?_) (by rw [length_sort]; have := P.few s; omega)
    cases m with
    | none => trivial
    | some m => exact ⟨one_le_two, fun _ => Prog.Calls.map (.ite ⟨le_rfl, fun _ => trivial⟩ trivial)⟩
end
variable {G : Setup} {α X : Type} {RX : X → Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α)
theorem lower {β : Type} {p : Named.Lines F Γ β} {o o' m} (h : p.Calls o m) (e : ∀ y, o' (Sum.inl y) → o y) :
    (p.via fun y => (.ask (.inl y) .ret : Lines F Γ _)).Calls o' m :=
  (Prog.Calls.via (k := 1) (fun y => by exact ⟨by cases h : o' (.inl y) <;> simp [h, e y], fun _ => trivial⟩) h).mono (one_mul _).le
theorem hashing {β : Type} {p : Prog (Tosses.Hash Γ.plan) (Tosses.Hash.Ans _) β} {o} (e : ∀ y, o (Sum.inr y) = false) :
    (p.via fun y => (.ask (.inr (.inl y)) .ret : Lines F Γ _)).Calls o 0 :=
  Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨by simp [e], fun _ => trivial⟩) (.none _ 0)
theorem reads_ground (x : Op F ⊕ Prim Γ) (z) : (ground ρ s (.inl x) z).Calls (onBelow Sum.isRight) (streamsOf x) := by
  rcases x with x | _ | _ | _ | _ | x | _
  case inr.toss => exact .map (hashing fun _ => rfl)
  all_goals exact lower (EngineWire.reads_ground ρ s _ z) fun _ => id
theorem hashes_ground (x : Op F ⊕ Prim Γ) (z) :
    (ground ρ s (.inl x) z).Calls Sum.isRight (130 * (onPrim (· matches .toss _) x).toNat) := by
  rcases x with x | _ | _ | _ | _ | x | _
  case inr.toss => exact .map ((Prog.Calls.via (k := 1) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (calls_real x _)).mono le_rfl)
  all_goals exact lower (.none _ _) fun _ => id
/-- A move before the later protocol answers it. -/
abbrev lines (y : Move F Γ ⊕ Small Γ) (w : EngineWire.Whole Γ) := (Named.padding Φ y w.1).serve (carried ρ L s) w.2
theorem hashes_lines (y w) : (lines (F := F) Φ ρ L s y w).Calls Sum.isRight 520 := by
  refine Prog.Calls.serve (k := 520) (m := 1) (fun x z => ?_) (Active.calls_padding Φ (o := fun _ => true) (fun _ _ _ _ _ _ => rfl) y w.1) _
  rcases x with (x | x) | x
  · refine Prog.Calls.map ?_
    rw [wiring, serve_via]
    refine (Prog.Calls.serve (k := 130) (fun x h => by exact (hashes_ground ρ s x h).bind_le (b := 0) (fun _ => by exact trivial) le_rfl)
      (calls_wire (a := 0) (b := 1) (c := 1) (o := (· matches .toss _)) (fun x => ?_) L _ x z.1) _).mono ?_
    · rcases x with _ | _ | _ | _ | (_ | _ | _ | _) | _ <;> exact le_rfl
    · cases x <;> simp [isMessage, isG]
  · exact ⟨show 1 ≤ 520 * 1 by decide, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem reads_lines (y w) : (lines (F := F) Φ ρ L s y w).Calls (onBelow Sum.isRight) 1280 := by
  have car (x : Move F Γ) (z) : (carried ρ L s (.inl (.inl x)) z).Calls (onBelow Sum.isRight) 1024 := by
    refine Prog.Calls.map ?_
    rw [wiring, serve_via]
    exact (Costs.serve (fun x h => by exact (reads_ground ρ s x h).bind_le (b := 0) (fun _ => by exact trivial) le_rfl)
      (costs_wire L _ x z.1) _).mono (Nat.mul_le_mul_left 1024 (Bool.toNat_le _))
  have mv (x : Move F Γ) (z) : ((Named.pass x).serve (carried ρ L s) z).Calls (onBelow Sum.isRight) 1024 :=
    (car x z).bind_le (b := 0) (fun _ => trivial) le_rfl
  have kept {γ : Type} (x : Move F Γ) (f : x.Reply → γ) (z) :
      (Prog.serve (carried ρ L s) (f <$> Named.pass x) z).Calls (onBelow Sum.isRight) 1280 := by
    rw [Common.serve_map]; exact (mv x z).map.mono (by decide)
  rcases y with y | y
  swap; · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  cases y with
  | reply c r held sum tags =>
    simp only [lines, Named.padding]
    split
    swap; · exact kept ..
    split_ifs with h
    swap; · exact kept ..
    rw [serve_seq]
    refine Prog.Calls.bind_le (a := 256) (b := 1024) ?_ (fun z => ?_) le_rfl
    · refine (Costs.serve (w := Sum.elim (fun _ => 1024) fun _ => 1) (fun x z => ?_) (Costs.map (Costs.mapM (a := 1) (fun j => Costs.map ?_) _)) _).mono
        (peers_le _ subset_union_left h.2.2)
      · rcases x with (x | x) | x
        exacts [car x z, ⟨Nat.zero_le _, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩]
      · split_ifs
        exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
    · rw [Common.serve_map]; exact (mv ..).map
  | _ => exact kept ..
theorem quiet_lines {y : Move F Γ ⊕ Small Γ} (hy : ∀ x, y ≠ .inl (.base x)) (w) :
    (lines Φ ρ L s y w).Calls (onBelow (onBelow (· matches .base _))) 0 := by
  let o : Move F Γ ⊕ Small Γ → Bool | .inl (.base _) => true | _ => false
  have := Active.calls_padding Φ (o := o) (fun _ _ _ _ _ _ => rfl) y w.1
  rw [show (o y).toNat = 0 by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd rfl (hy _)] at this
  refine Prog.Calls.serve (k := 1) (m := 0) (fun x z => ?_) this _
  rcases x with x | x
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  refine Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun x h => ?_) (JoinedWhole.calls_wiring L (b := fun _ => true) (t := false) s.W x z.1) _).mono ?_)
  · rcases x with (x | x) | x
    · refine lower (o := onBelow (· matches .base _)) ?_ fun _ => id
      rw [Named.ground]
      exact Prog.Calls.map (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩)
        (coins_calls (JoinedWhole.cnt_parties ρ s (fun _ _ => rfl) (fun _ _ => rfl) x h.1)))
    · refine Prog.Calls.mono (a := 0) ?_ (Nat.zero_le _)
      cases x with
      | toss x => exact .map (hashing fun _ => rfl)
      | _ => exact lower (o := onBelow (· matches .base _)) (Prog.Calls.map (Prog.Calls.via (o := fun _ => false) (k := 0)
          (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0))) fun _ => id
    · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · rcases x with (_ | _ | _ | _ | _ | _ | _) | _ <;> exact le_rfl
theorem net_base (x : F.Q) (t) : net (RX := RX) Φ ρ L s K (.inl (.inl (.base x))) t = if F.outer x then
    (fun r => (some r.1, t.1, r.2)) <$> (K.answer x t.2).via (fun y => .ask (.inl y) .ret) else pure (none, t) := by
  have g (h : EngineWire.Held Γ) : ground ρ s (.inl (.inl (.base x))) h =
      if F.outer x then .ask (.inl (.inl (Top.base x))) fun r => .ret (some r, h) else pure (none, h) := by
    show (Named.ground ρ s (.inl (.inl (.base x))) h).via _ = _
    rw [Named.ground, parties, Moulin.Engine.answer]; split_ifs <;> rfl
  have e : lines Φ ρ L s (.inl (.base x)) t.1 =
      if F.outer x then .ask (.inl (.inl (Top.base x))) fun r => .ret ((some r, t.1.1), t.1.2) else pure ((none, t.1.1), t.1.2) := by
    show (_ <$> ((ground ρ s (.inl (.inl (.base x))) _).bind _)).bind _ = _
    rw [g]; split_ifs <;> rfl
  show _ <$> (lines Φ ρ L s (.inl (.base x)) t.1).serve _ _ = _
  rw [e]; split_ifs
  · exact _root_.map_bind _ ((K.answer x t.2).via _) _
  · rfl
theorem calls_other {o : K.Z ⊕ (X ⊕ Hashing Γ) ⊕ EngineWire.Read G → Bool} (hK : ∀ v e k, (K.enter v e k).Calls (fun _ => true) 0) {y m c}
    (hy : ∀ x, y ≠ .inl (.base x)) (t : EngineWire.Whole Γ × K.σ) (h : (lines Φ ρ L s y t.1).Calls c m)
    (r : ∀ y, o (.inr (.inr y)) → c (.inl (.inr y))) (g : ∀ y, o (.inr (.inl (.inr y))) → c (.inr y)) :
    (net (RX := RX) Φ ρ L s K (.inl y) t).Calls o m := by
  refine Prog.Calls.map (calls_off (fun x k e => ?_) (quiet_lines Φ ρ L s hy _) h _)
  rcases x with ((x | _ | ⟨v, a⟩) | x) | x
  · exact nomatch e
  · exact fun _ => trivial
  · refine (Prog.Calls.via (k := 1) (m := 0) (fun _ => ?_) (hK ..)).mono (Nat.zero_le _)
    exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  · exact Links.Join.asks (r x)
  · exact Links.Join.asks (g x)
theorem leaves_net {I : K.σ → Prop} (h : ∀ x k, I k → Leaves (fun r => I r.2) (K.around x k)) (y t) (i : I t.2) :
    Leaves (fun r => I r.2.2) (net (RX := RX) Φ ρ L s K y t) := by
  rcases y with y | y
  · refine Hop.leaves_bind (Hop.leaves_serve (atop K) (Inv := I) (fun x k i => ?_) _ _ i) fun _ => id
    rcases x with (_ | _) | _
    exacts [WireKeys.leaves_via (h _ k i) _, fun _ => i, fun _ => i]
  · exact fun _ => i
end Graupel.Keygen.Quantum.Game
