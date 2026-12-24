import Graupel.Keygen.Links.Proof.Own.Plan
import Graupel.Keygen.Links.Proof.JoinCalls
import Graupel.Keygen.Links.Proof.Costs
import Graupel.Keygen.Links.Proof.Split
/-! # The layer that makes the least honest party pass adds no move, and a move draws coins once at most -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Own
open Classical Function Common Common.Threshold Common.Channels Whole MoulinUnaided
open MoulinUnaided.EngineWire (Limits Small Asking)
open MoulinUnaided.Joined (serve_calls via_calls)
open Moulin.Engine (Top Crs)
open Program (wireMark rules)
open Join (Mark asks)
open Counts (paid reads)
open Graupel.Proof.Whole (costs_map costs_then costs_ite costs_serve)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator}
  {F : Primitives E} {Q : ℕ} (L : Limits) (n : ℕ) {X : Type} {RX : X → Type}

/-! ## Moves -/
theorem fewer_passed {o : Mark J loads F Q} (pass : ∀ c v t c' t', o (.inl (.pass c' v t')) → o (.inl (.pass c v t)))
    (A : Player J loads F Q RX) (y) : Join.Fewer (Join.wide o) (Join.wide o) (A y) (passed A y) := by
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
  refine ((Join.fewer_kept (o := (· matches .inl (.begin ..) | .inl (.reply ..) | .inl (.pass ..)))
    (o' := (· matches .inl (.begin ..) | .inl (.reply ..) | .inl (.pass ..))) (fun _ => rfl)
    (fun _ _ _ _ _ _ _ _ => id) (fun _ _ => id) A y m).1 ((b.messages y).of_le ?_)).of_le ?_
  all_goals rintro (((_ | _ | _ | _ | _ | _ | _) | _) | _) <;> exact id

/-! ## Coins -/
theorem either {Z α : Type} {V : Z → Type} {o : Z → Bool} {p p' : Prog Z V α} {b : Prop} {_ : Decidable b} {k} (h : Law.Calls o p k)
    (h' : Law.Calls o p' k) : Law.Calls o (if b then p else p') k := by split_ifs <;> assumption
def coin {Λ : Tools} : Public ⊕ Λ.Secret Λ.Name Λ.Hist → Bool | .inr (.inr _) => true | _ => false
theorem coins_wire {Λ : Tools} (x) (y : (wire Λ T N C loads F).S) :
    Law.Calls coin ((wire Λ T N C loads F).answer x y) (isMessage (.inl x)).toNat := by
  obtain ⟨⟨s, g, e⟩, w⟩ := y
  refine Proof.Whole.Costs.calls (w := reads 0 0 1 1) (costs_map (costs_serve Counts.weighs_below ?_ w)) ?_
  · rcases x with x | z | x | ⟨i, o⟩
    · exact costs_ite (fun _ => costs_then (Counts.weighs_oracles (fun _ => le_rfl) (Counts.weighs_move 0 x g)) (by simp)) trivial
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact costs_ite (fun _ => trivial) (costs_map (((paid 0 0 1 1).rated ..).step (k := 1) (n := 1) (by simp [Counts.Rates.Fits, paid]) o))
  · rintro (_ | _ | x)
    exacts [le_rfl, le_rfl, by cases x <;> exact le_rfl]
variable (J loads F Q) in
def later : Top (J.face loads F Q) → Bool | .base (.inl x) => among' isMessage (.inl x) | _ => false
theorem coins_around (x) (k : (Later J loads F Q).σ) : Law.Calls coin ((Later J loads F Q).around x k) (later J loads F Q x).toNat := by
  have hand (v e) : Law.Calls coin ((Program.rest (many J.late T N C loads F Q) T N C R).handOver v e k) 0 :=
    either (Law.calls_map.2 (Law.calls_map.2 (either trivial trivial))) trivial
  rcases x with ((z | s | ⟨s, x⟩) | ⟨_ | v, _ | _⟩) | _ | _
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · trivial
  · refine Law.calls_map.2 ?_
    dsimp only; split
    exacts [either (Law.calls_map.2 (coins_wire ..)) trivial, trivial]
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
    · rw [Active.lines_base (F := J.face loads F Q) (x := .inl y) _ _ _ _ rfl]; exact ⟨le_rfl, fun _ => trivial⟩
    · rw [Split.lines_inner (F := J.face loads F Q) (x := .inr y) _ _ _ _ nofun]; trivial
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
  refine Hop.calls_le (EngineWire.Apart.constants_free _).law (fun s => Hop.calls_le (m := 0) (serve_calls (coins_host L n s) (h _) _)
    (fun r => Law.calls_map.2 (coins_left (Law.calls_map.2 (Law.calls_map.2 (Prog.Calls.law ?_))))) le_rfl) (Nat.zero_add _).le
  exact EngineWire.Join.calls_mapM (fun y => (Prog.Calls.via (o := fun _ => false) (k := 0)
    (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)).map) _
theorem calls_real {O K₀ K W Y Z : Type} {RO : O → Type} {π : KeyChain.Plan} {κ : Capsule K₀} {σ : Slots} (party : Fin σ.U → π.Id) [Inhabited Y]
    [AddCommGroup K] (F₀ F) (hashed : π.H → W) {D : Crossed.Reader π κ σ O RO Z K Y} {o : O → Bool} {k}
    (h : Law.Calls (Sum.elim (Sum.elim o fun _ => false) fun _ => false) D k) : Law.Calls o (Crossed.real party F₀ F hashed D) k := by
  refine fun w _ => via_calls (c := Sum.elim (Sum.elim o fun _ => false) fun _ => false) ?_ (Law.calls_map.2 (serve_calls ?_ h _))
  · rintro ((y | _ | _ | _) | _)
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial, trivial, trivial, trivial]
  · rintro ((y | y | y) | y) t
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact either ⟨le_rfl, fun _ => trivial⟩ trivial
    · simp only [Crossed.gate]; split
      exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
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
    Links.reading L n A = (Cut.opened J.wider (rules T N C R n) L (Later J loads F Q) (kept A)).via outward := by
  unfold Links.reading
  congr 1
attribute [local irreducible] opened in
theorem coins_real {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] (party : Fin σ.U → Fin N) (G) {A qH q₂ M m q₁}
    (b : Bounded A qH q₂ M m q₁) : Law.Calls Sum.isRight (real (J := J) (loads := loads) (F := F) (Q := Q) (κ := κ) L n party G A) M := by
  rw [real, reading_own]
  refine calls_real _ _ _ _ (via_calls ?_ (coins_opened L n b.moves))
  rintro ((_ | _ | _) | _ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩
end Graupel.Keygen.Links.Own
