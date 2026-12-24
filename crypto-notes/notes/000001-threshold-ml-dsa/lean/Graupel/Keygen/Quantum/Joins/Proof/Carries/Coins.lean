import Graupel.Keygen.Quantum.Joins.Statement.Claim
import Graupel.Keygen.Quantum.Proof.Claim.Coins
import Graupel.Keygen.Joins.Proof.Own.Calls
/-! # A move draws coins once at most, in the game with all oracles open -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Function Common Common.Channels Whole Links MoulinUnaided _root_.Graupel.Keygen.Joins
open MoulinUnaided.EngineWire (Limits Small Asking Move)
open MoulinUnaided.Joined (serve_calls via_calls)
open Moulin.Engine (Top Crs)
open Program (rules)
open Links.Own (coin either)
open Links.Joins (face)
open Links.Joins.Own (moveMark coins_around)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Links.Joint (Program.setup T N C R)} {loads : Table → Prop} {O α : Type} {RO : O → Type}
  {F : Later O RO J.late.Hist α} {ρ : Routing O RO} {Q : ℕ} (L : Limits) (n : ℕ) {X : Type} {RX : X → Type}

abbrev coinZ : (later J loads F ρ Q).Z → Bool := Sum.elim coin fun _ => false
abbrev coinO : (later J loads F ρ Q).Z ⊕ X ⊕ EngineWire.Read (Program.setup T N C R) → Bool := Sum.elim coinZ fun _ => false
theorem coins_up {β : Type} {p : Base J.late β} {k} (h : Law.Calls coin p k) :
    Law.Calls (coinZ (loads := loads) (F := F) (Q := Q)) (p.via fun z => (.ask (.inl z) .ret : Prog (_ ⊕ ρ.Z) (Two _ ρ.V) _)) k :=
  via_calls (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) h
theorem coins_routed {Z Z' β : Type} {V : Z → Type} {V' : Z' → Type} {c : Z' → Bool} (p : Prog Z V β) {g : (z : Z) → Prog Z' V' (V z)}
    (e : ∀ z, Law.Calls c (g z) 0) (k) : Law.Calls c (p.via g) k :=
  Law.calls_mono (via_calls (c := fun _ => false) e (Prog.Calls.none _ 0).law) (Nat.zero_le _)
theorem coins_open (x) (k : (later J loads F ρ Q).σ) :
    Law.Calls coinZ ((later J loads F ρ Q).around x k) (Links.Joins.Own.later J loads (F.over ρ) Q x).toNat := by
  rcases x with ((z | s | ⟨s, x⟩ | x) | y) | _ | _
  · exact coins_up (coins_around (.base (.inl (.pub z))) k)
  · exact coins_up (coins_around (.base (.inl (.name s))) k)
  · exact coins_up (coins_around (.base (.inl (.within s x))) k)
  · exact Law.calls_map.2 (coins_routed _ (by rintro (_ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩) _)
  · exact coins_up (coins_around (.base (.inr y)) k)
  · exact fun _ _ => trivial
  · rename_i v e; exact coins_up (coins_around (.enter v e) k)
theorem coins_left {β : Type} {p : Prog (later J loads F ρ Q).Z (later J loads F ρ Q).V β} {k} (h : Law.Calls coinZ p k) :
    Law.Calls coinO (p.via fun y => (.ask (.inl y) .ret : EngineWire.Named.Open (later J loads F ρ Q) J.engine RX _)) k :=
  via_calls (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) h
theorem coins_net (s : Crs (Program.setup T N C R)) (x t) : Law.Calls coinO
    (Game.net (RX := RX) J.wider (rules T N C R n) L s (later J loads F ρ Q) x t) (Links.Joins.Join.wide moveMark x).toNat := by
  rcases x with x | x
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  refine Law.calls_map.2 (serve_calls (c := onBelow (onBelow (Links.Joins.Own.later J loads (F.over ρ) Q))) ?_ ?_ _)
  · rintro ((y | y) | y) k
    exacts [coins_left (coins_open y k), ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩]
  by_cases b : ∃ y, x = .inl (.base y)
  · obtain ⟨y, rfl⟩ := b
    refine (congrArg (Law.Calls _ · _) (Claim.lines_base (F := face J loads (F.over ρ) Q) _ _ L s y t.1)).mpr ?_
    rcases y with y | y
    · exact either ⟨le_rfl, fun _ => trivial⟩ trivial
    · rw [if_neg nofun]; trivial
  · exact Law.calls_mono (Claim.calls_lines _ _ L s (fun _ _ => rfl) (fun _ _ => rfl) (fun y e => b ⟨y, e⟩) _) (Nat.zero_le _)
attribute [local irreducible] Game.net Links.Joins.Own.host in
theorem coins_host (s : Crs (Program.setup T N C R)) (x t) : Law.Calls coinO (host (RX := RX) J loads F ρ Q L n s x t) (Links.Joins.Join.wide moveMark x).toNat := by
  unfold host; split
  · exact via_calls (c := Links.Joins.Own.coinO) (by rintro (_ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩) (Links.Joins.Own.coins_host L n s _ _)
  · trivial
  · split
    exacts [Law.calls_map.2 (coins_net L n s _ _), trivial]
  · exact Law.calls_map.2 (coins_net L n s _ _)
attribute [local irreducible] EngineWire.constants host in
theorem coins_real {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] (party : Fin σ.U → Fin N) (G)
    {A : Adversary J loads F ρ Q κ σ} {M} (h : ∀ y, Law.Calls (Links.Joins.Join.wide moveMark) (A y) M) : Law.Calls Sum.isRight (real L n party G A) M := by
  refine Links.Own.calls_real _ _ _ _ (via_calls (c := coinO) ?_ ?_)
  swap
  · let K := code J loads F ρ Q L n (Crossed.Asks.Ans J.plan κ σ (Written.Sender (OnKem.format J) κ) Key)
    have a (x u) : Law.Calls coinO (K.host x u) (Links.Joins.Join.wide moveMark x).toNat := Law.calls_map.2 (coins_host L n u.1 x u.2)
    have b (a u) : Law.Calls coinO (K.last a u) 0 := Law.calls_map.2 (coins_left (Law.calls_map.2
      (coins_routed _ (by rintro (_ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩) _)))
    have c : Law.Calls coinO (K.first ()) 0 := Law.calls_map.2 (EngineWire.Apart.constants_free _).law
    exact Hop.calls_le c (fun y => Hop.calls_le (m := 0) (serve_calls a (h _) _) (fun r => b _ _) le_rfl) (Nat.zero_add _).le
  · rintro (((_ | _ | _) | _) | (_ | _ | ⟨_ | _, _⟩) | _) <;> exact ⟨le_rfl, fun _ => trivial⟩
end Graupel.Keygen.Quantum.Joins
