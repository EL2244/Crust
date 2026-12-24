import Graupel.Keygen.Quantum.Statement.Claim
import Graupel.Keygen.Links.Proof.Own.Calls
/-! # A move draws coins once at most, in the game with G as an oracle -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Quantum.Claim
open Classical Function Common Common.Threshold Common.Channels Whole Links MoulinUnaided
open MoulinUnaided.EngineWire (Limits Small Asking Move Wider Suite)
open MoulinUnaided.Joined (serve_calls via_calls)
open Moulin.Engine (Top Crs Setup Face Rules)
open Program (wireMark rules)
open Links.Own (coin later coins_around coins_left moveMark either Later)

section
variable {G : Setup} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G)
abbrev lines (x : Move F Γ ⊕ Small Γ) (w : EngineWire.Whole Γ) := (EngineWire.Named.padding Φ x w.1).serve (Game.carried ρ L s) w.2
theorem lines_base (x : F.Q) (w) : lines Φ ρ L s (.inl (.base x)) w = if F.outer x then
    .ask (.inl (.inl (Top.base x))) fun r => .ret ((some r, w.1), w.2) else pure ((none, w.1), w.2) := by
  have g (h : EngineWire.Held Γ) : Game.ground ρ s (.inl (.inl (.base x))) h =
      if F.outer x then .ask (.inl (.inl (Top.base x))) fun r => .ret (some r, h) else pure (none, h) := by
    rw [Game.ground, EngineWire.Named.ground, EngineWire.parties, Moulin.Engine.answer]
    · split_ifs <;> rfl
    · nofun
  show (_ <$> ((Game.ground ρ s (.inl (.inl (.base x))) _).bind _)).bind _ = _
  rw [g]; split_ifs <;> rfl
theorem calls_lines {e : Top F → Bool} (hd : ∀ x l, e (.draw x l) = false) (he : ∀ v x, e (.enter v x) = false)
    {y : Move F Γ ⊕ Small Γ} (hy : ∀ x, y ≠ .inl (.base x)) (w) : Law.Calls (onBelow (onBelow e)) (lines Φ ρ L s y w) 0 := by
  let o : Move F Γ ⊕ Small Γ → Bool | .inl (.base _) => true | _ => false
  have := (Active.calls_padding Φ (o := o) (fun _ _ _ _ _ _ => rfl) y w.1).law
  rw [show (o y).toNat = 0 by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd rfl (hy _)] at this
  have none {Q γ : Type} {R : Q → Type} {g : (x : Q) → Game.Lines F Γ (R x)} (hg : ∀ x, Law.Calls (onBelow (onBelow e)) (g x) 0)
      (p : Prog Q R γ) : Law.Calls (onBelow (onBelow e)) (p.via g) 0 := via_calls (c := fun _ => false) hg (Prog.Calls.none _ 0).law
  refine serve_calls (fun x z => ?_) this _
  rcases x with x | x
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  refine Law.calls_map.2 (serve_calls (fun x h => ?_) ((JoinedWhole.calls_wiring L (b := fun _ => true) (t := false) s.W x z.1).mono ?_).law _)
  · rcases x with (x | x) | x
    · rw [Game.ground, EngineWire.Named.ground]
      · exact via_calls (c := onBelow e) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (Law.calls_map.2
          (via_calls (c := e) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (JoinedWhole.cnt_parties ρ s hd he x h.1)))
      · nofun
    · refine Law.calls_mono ?_ (Nat.zero_le _)
      cases x with
      | toss x => exact Law.calls_map.2 (none (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _)
      | _ => exact via_calls (c := onBelow e) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (Law.calls_map.2
          (via_calls (c := fun _ => false) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (Prog.Calls.none _ 0).law))
    · exact ⟨le_rfl, fun _ => trivial⟩
  · rcases x with (_ | _ | _ | _ | _ | _ | _) | _ <;> exact le_rfl
end

variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator}
  {F : Primitives E} {Q : ℕ} (L : Limits) (n : ℕ) {X : Type} {RX : X → Type}
theorem coins_net (s : Crs (Program.setup T N C R)) (x t) : Law.Calls Own.coinO
    (Game.net (RX := RX) J.wider (rules T N C R n) L s (Later J loads F Q) x t) (Join.wide moveMark x).toNat := by
  rcases x with x | x
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  refine Law.calls_map.2 (serve_calls (c := onBelow (onBelow (later J loads F Q))) ?_ ?_ _)
  · rintro ((y | y) | y) k
    exacts [coins_left (coins_around y k), ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩]
  by_cases b : ∃ y, x = .inl (.base y)
  · obtain ⟨y, rfl⟩ := b
    refine (congrArg (Law.Calls _ · _) (lines_base (F := J.face loads F Q) _ _ L s y t.1)).mpr ?_
    rcases y with y | y
    · exact either ⟨le_rfl, fun _ => trivial⟩ trivial
    · rw [if_neg nofun]; trivial
  · exact Law.calls_mono (calls_lines _ _ L s (fun _ _ => rfl) (fun _ _ => rfl) (fun y e => b ⟨y, e⟩) _) (Nat.zero_le _)
attribute [local irreducible] Game.net Own.host in
theorem coins_host (s : Crs (Program.setup T N C R)) (x t) :
    Law.Calls Own.coinO (Game.host (RX := RX) J loads F Q L n s x t) (Join.wide moveMark x).toNat := by
  unfold Game.host; split
  · exact Own.coins_host L n s _ _
  · trivial
  · split
    exacts [Law.calls_map.2 (coins_net L n s _ _), trivial]
  · exact Law.calls_map.2 (coins_net L n s _ _)
attribute [local irreducible] EngineWire.constants Game.host in
theorem coins_real {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] (party : Fin σ.U → Fin N) (G)
    {A : Game.Adversary J loads F Q κ σ} {M} (h : ∀ y, Law.Calls (Join.wide moveMark) (A y) M) :
    Law.Calls Sum.isRight (Game.real L n party G A) M := by
  refine Own.calls_real _ _ _ _ (via_calls (c := Own.coinO) ?_ (Hop.calls_le (EngineWire.Apart.constants_free _).law (fun s =>
    Hop.calls_le (m := 0) (serve_calls (coins_host L n s) (h _) _) (fun r => Law.calls_map.2
      (coins_left (Law.calls_map.2 (Law.calls_map.2 (Prog.Calls.law ?_))))) le_rfl) (Nat.zero_add _).le))
  · rintro ((_ | _ | _) | (_ | _ | ⟨_ | _, _⟩) | _) <;> exact ⟨le_rfl, fun _ => trivial⟩
  · exact EngineWire.Join.calls_mapM (fun y => (Prog.Calls.via (o := fun _ => false) (k := 0)
      (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)).map) _
end Graupel.Keygen.Quantum.Claim
