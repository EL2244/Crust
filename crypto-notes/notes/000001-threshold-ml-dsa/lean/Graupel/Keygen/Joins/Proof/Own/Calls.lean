import Graupel.Keygen.Joins.Proof.Own.Plan
import Graupel.Keygen.Joins.Proof.Many.JoinCalls
import Graupel.Keygen.Links.Proof.Own.Calls
/-! # The layer that makes the least honest party pass adds no move, and a move draws coins once at most -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Joins.Own
open Classical Function Common Common.Channels Whole MoulinUnaided _root_.Graupel.Keygen.Joins
open MoulinUnaided.EngineWire (Limits Small Asking)
open MoulinUnaided.Joined (serve_calls via_calls)
open Moulin.Engine (Top Crs)
open Program (wireMark rules)
open Joins.Join (Mark fewer_kept)
open Links.Join (asks Fewer)
open Links.Own (either coin calls_real)
open Counts (paid reads)
open Graupel.Proof.Whole (costs_map costs_then costs_ite costs_serve)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {α : Type}
  {F : After J.late.Hist α} {Q : ℕ} (L : Limits) (n : ℕ) {X : Type} {RX : X → Type}

/-! ## Moves -/
theorem fewer_passed {o : Mark J loads F Q} (pass : ∀ c v t c' t', o (.inl (.pass c' v t')) → o (.inl (.pass c v t)))
    (A : Player J loads F Q RX) (y) : Fewer (Join.wide o) (Join.wide o) (A y) (passed A y) := by
  refine .serve (fun x w => ?_) _ _
  unfold passing; split
  · split
    · refine .ite (Prog.Calls.map (.ite trivial ?_)) trivial
      generalize Option.bind _ _ = h
      cases h
      exacts [trivial, asks (pass _ _ _ _ _)]
    · trivial
  · exact .ite (asks id) trivial
  all_goals exact asks id
theorem bounded_passed {A : Player J loads F Q RX} {qH q₂ M m q₁} (b : Bounded A qH q₂ M m q₁) : Bounded (passed A) qH q₂ M m q₁ := by
  refine ⟨fun y => (fewer_passed (fun _ _ _ _ _ => id) A y _).2 (b.oracles y), fun y => (fewer_passed (fun _ _ _ _ _ => id) A y _).2 (b.vows y),
    fun y => (fewer_passed (fun _ _ _ _ _ => id) A y _).2 (b.moves y),
    fun y => ((fewer_passed (o := (· matches .inl (.begin ..) | .inl (.reply ..) | .inl (.pass ..))) (fun _ _ _ _ _ => id) A y m).1
      ((b.messages y).of_le ?_)).of_le ?_,
    fun y => ((fewer_passed (o := (· matches .inl (.G _) | .inr _)) (fun _ _ _ _ _ => id) A y q₁).1 ((b.hashes y).of_le ?_)).of_le ?_, b.tosses⟩
  all_goals rintro (((_ | _ | _ | _ | _ | _ | _) | _) | _) <;> exact id
theorem messages_kept {A : Player J loads F Q RX} {qH q₂ M m q₁} (b : Bounded A qH q₂ M m q₁) (y) :
    (kept A y).Calls (· matches .inl (.inl (.begin ..)) | .inl (.inl (.reply ..)) | .inl (.inl (.pass ..))) m := by
  refine ((fewer_kept (o := (· matches .inl (.begin ..) | .inl (.reply ..) | .inl (.pass ..)))
    (o' := (· matches .inl (.begin ..) | .inl (.reply ..) | .inl (.pass ..))) (fun _ => rfl)
    (fun _ _ _ _ _ _ _ _ => id) (fun _ _ => id) A y m).1 ((b.messages y).of_le ?_)).of_le ?_
  all_goals rintro (((_ | _ | _ | _ | _ | _ | _) | _) | _) <;> exact id

/-! ## Coins -/
theorem coins_public {Λ : Tools} {β : Type} (p : Prog Oracle Oracle.Ans β) (k) :
    Law.Calls coin (p.via fun z => (.ask (.inl (.inl (.inl z))) .ret : Base Λ _)) k :=
  ((Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)).mono (Nat.zero_le _)).law
theorem coins_wire {Λ : Tools} {F : After Λ.Hist α} (x) (y : (wire Λ T N C loads F).S) :
    Law.Calls coin ((wire Λ T N C loads F).answer x y) (isMessage (.inl x)).toNat := by
  obtain ⟨⟨s, g, e⟩, w⟩ := y
  rcases x with x | z | x | ⟨i, o⟩
  · refine Law.calls_map.2 ?_
    rw [front, serve_map, onOracles, Active.passed (g' := fun z => (.ask (.inl (.inl (.inl z))) .ret : Base Λ _)) fun _ _ => rfl]
    exact Law.calls_map.2 (Law.calls_map.2 (coins_public ..))
  all_goals refine Proof.Whole.Costs.calls (w := reads 0 0 1 1) (costs_map (costs_serve Counts.weighs_below ?_ w)) (by
    rintro (_ | _ | x)
    exacts [le_rfl, le_rfl, by cases x <;> exact le_rfl])
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact costs_ite (fun _ => trivial) (costs_map (((paid 0 0 1 1).rated ..).step (k := 1) (n := 1) (by simp [Counts.Rates.Fits, paid]) o))
variable (J loads F Q) in
def later : Top (face J loads F Q) → Bool | .base (.inl x) => among' isMessage (.inl x) | _ => false
theorem coins_around (x) (k : (Later J loads F Q).σ) : Law.Calls coin ((Later J loads F Q).around x k) (later J loads F Q x).toNat := by
  have hand (v e) : Law.Calls coin ((Program.rest (many J.late T N C loads F Q) T N C R).handOver v e k) 0 :=
    either (Law.calls_map.2 (Law.calls_map.2 trivial)) trivial
  rcases x with ((z | s | ⟨s, x⟩ | x) | ⟨_ | v, _ | _⟩) | _ | _
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · trivial
  · refine Law.calls_map.2 ?_
    dsimp only; split
    exacts [either (Law.calls_map.2 (Law.calls_map.2 (coins_wire ..))) trivial, trivial]
  · exact Law.calls_map.2 (Law.calls_map.2 (coins_public ..))
  · exact either (fun _ _ => trivial) trivial
  · trivial
  · trivial
  · exact either (fun _ _ => hand _ _) trivial
  · exact fun _ _ => trivial
  · exact hand _ _
abbrev coinO : (Later J loads F Q).Z ⊕ X ⊕ EngineWire.Read (Program.setup T N C R) → Bool := Sum.elim coin fun _ => false
abbrev moveMark : Mark J loads F Q := wireMark (among' isMessage ∘ .inl) true
theorem coins_left {β : Type} {p : Prog (Later J loads F Q).Z (Later J loads F Q).V β} {k} (h : Law.Calls coin p k) :
    Law.Calls coinO (p.via fun y => (.ask (.inl y) .ret : EngineWire.Named.Open (Later J loads F Q) J.engine RX _)) k :=
  via_calls (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) h
attribute [local irreducible] EngineWire.Named.lines in
theorem coins_net (s : Crs (Program.setup T N C R)) (x t) : Law.Calls coinO
    (EngineWire.Named.host (RX := RX) J.wider (rules T N C R n) L s (Later J loads F Q) x t) (Join.wide moveMark x).toNat := by
  rcases x with x | x
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  refine Law.calls_map.2 (serve_calls (c := Sum.elim (later J loads F Q) fun _ => false) ?_ ?_ _)
  · rintro (y | y) k
    exacts [coins_left (coins_around y k), ⟨le_rfl, fun _ => trivial⟩]
  by_cases b : ∃ y, x = .inl (.base y)
  · obtain ⟨y | y, rfl⟩ := b
    · rw [Active.lines_base (F := face J loads F Q) (x := .inl y) _ _ _ _ rfl]; exact ⟨le_rfl, fun _ => trivial⟩
    · rw [Links.Split.lines_inner (F := face J loads F Q) (x := .inr y) _ _ _ _ nofun]; trivial
  · exact Law.calls_mono (Active.calls_lines _ L _ s (fun _ _ => rfl) (fun _ _ => rfl) (fun y e => b ⟨y, e⟩) _) (Nat.zero_le _)
attribute [local irreducible] EngineWire.Named.host in
theorem coins_host (s : Crs (Program.setup T N C R)) (x t) : Law.Calls coinO (host (RX := RX) J loads F Q L n s x t) (Join.wide moveMark x).toNat := by
  unfold host; split
  · split
    swap; · trivial
    split
    swap; · trivial
    refine either (Hop.calls_le (m := 0) (Prog.Calls.law (EngineWire.Join.calls_mapM (fun j => Prog.Calls.map ?_) _))
      (fun _ => trivial) (Nat.zero_le _)) trivial
    exact .ite trivial ⟨le_rfl, fun _ => trivial⟩
  · trivial
  · split
    exacts [Law.calls_map.2 (coins_net L n s _ _), trivial]
  · exact Law.calls_map.2 (coins_net L n s _ _)
attribute [local irreducible] EngineWire.constants host in
theorem coins_opened {A : Player J loads F Q RX} {M} (h : ∀ y, Law.Calls (Join.wide moveMark) (A y) M) : Law.Calls coinO (opened L n A) M := by
  exact Hop.calls_le (EngineWire.Apart.constants_free _).law (fun s => Hop.calls_le (m := 0) (serve_calls (coins_host L n s) (h _) _)
    (fun r => Law.calls_map.2 (coins_left (Law.calls_map.2 (Law.calls_map.2 (coins_public ..))))) le_rfl) (Nat.zero_add _).le
/-- Each stream names its side. -/
def outward : (y : (Later J loads F Q).Z ⊕ X ⊕ EngineWire.Read (Program.setup T N C R)) →
    Prog ((Outer J ⊕ X) ⊕ Bool × J.Plain) (Two (Two Outer.Ans RX) fun _ => Broad)
      (Two (Later J loads F Q).V (Two RX fun _ => EngineWire.Wide.Ans J.engine) y)
  | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret
  | .inl (.inr (.inl y)) => .ask (.inr (y.1.1 = some y.1.2.2, .inr y.2)) fun r => .ret r.2
  | .inl (.inr (.inr y)) => .ask (.inl (.inl (.inr y))) .ret
  | .inr (.inl z) => .ask (.inl (.inr z)) .ret
  | .inr (.inr y) => .ask (.inr (y.1 = some (Cut.session y.2).2.2, .inl y.2)) fun r => .ret r.1
attribute [local irreducible] EngineWire.constants host in
theorem reading_own (A : Player J loads F Q RX) : reading L n A = (opened L n A).via outward := by
  unfold reading opened
  congr 1
attribute [local irreducible] Cut.opened in
theorem reading_joined (A : Player J loads F Q RX) :
    Joins.reading L n A = (Cut.opened J.wider (rules T N C R n) L (Later J loads F Q) (kept A)).via outward := by
  unfold Joins.reading
  congr 1
attribute [local irreducible] opened in
theorem coins_real {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] (party : Fin σ.U → Fin N) (G) {A qH q₂ M m q₁}
    (b : Bounded A qH q₂ M m q₁) : Law.Calls Sum.isRight (real (J := J) (loads := loads) (F := F) (Q := Q) (κ := κ) L n party G A) M := by
  rw [real, reading_own]
  refine calls_real _ _ _ _ (via_calls ?_ (coins_opened L n b.moves))
  rintro ((_ | _ | _) | _ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩
end Graupel.Keygen.Links.Joins.Own
