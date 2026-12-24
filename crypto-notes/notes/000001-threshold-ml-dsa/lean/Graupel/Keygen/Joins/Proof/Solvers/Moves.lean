import Graupel.Keygen.Joins.Statement.Solvers
import Graupel.Keygen.Joins.Proof.Own.Calls
import Graupel.Keygen.Links.Proof.PricesMoves
/-! # The calls of the game of all rounds, by the kind of move -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Joins.Paths
open Classical Finset Function Common Whole MoulinUnaided MoulinUnaided.EngineWire _root_.Graupel.Keygen.Joins
open Program (rest rules wireMark)
open Graupel.Proof.Whole (costs_map costs_serve)
open Links.Counts (Full Fit Rates reads paid weighs_below full_seat full_below paths_of_calls paths_add paths_le paths_calls host_base
  calls_other both_ways fit_host)
open Apart (leaves_all leaves_bind leaves_map)

/-- An order makes n marked calls at most, if the weights cover the mark. -/
theorem calls_order {Λ : Tools} {T N C loads} {α : Type} {F : After Λ.Hist α} {a b d e k n o} (h : ∀ z, (o z).toNat ≤ reads a b d e z)
    (f : (paid a b d e).Fits k n) (x) (hx : ∀ y, x ≠ .inl y) (s) :
    ((wire Λ T N C loads F).answer x s).Calls o (if isMessage (.inl x) then n else a) := by
  obtain ⟨⟨s, g, u⟩, w⟩ := s
  rcases x with x | z | x | ⟨i, y⟩
  · exact (hx x rfl).elim
  · exact ⟨h _, fun _ => trivial⟩
  · exact ⟨h _, fun _ => trivial⟩
  · refine Full.calls (.map (.serve ?_ full_below _)) (Graupel.Proof.Whole.Costs.calls (costs_map (costs_serve weighs_below ?_ _)) h)
    · exact .ite trivial (.map (full_seat ..))
    exact Graupel.Proof.Whole.costs_ite (fun _ => trivial) (costs_map (((paid a b d e).rated ..).step f y))

variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {α : Type} {F : After J.late.Hist α}
  {Q : ℕ} {L : Limits} {n : ℕ} {X : Type} {RX : X → Type} {a p l k : ℕ} {e : X → ℕ} {A : Player J loads F Q RX}
/-- The weights a for a call of an oracle or of G in the later rounds, p for another move there, l for a message in rounds 0 to 22, and
e for further calls. -/
def charge (a p l : ℕ) (e : X → ℕ) : (Move (face J loads F Q) J.engine ⊕ Small J.engine) ⊕ X → ℕ
  | .inl (.inl (.base (.inl (.pub _)))) => a
  | .inl (.inl (.base (.inl (.within _ x)))) => if Joins.isMessage (.inl x) then p else a
  | .inl (.inl (.base (.inl (.later x)))) => if F.isOracle x then a else p
  | .inl y => l * (Sum.elim EngineWire.isMessage (fun _ => false) y).toNat
  | .inr z => e z
theorem charged {qH q₂ M m y} (h₁ : (A y).Calls (Sum.elim (wireMark (among' isOracle ∘ .inl) false) fun _ => false) qH)
    (h₂ : (A y).Calls (Sum.elim (wireMark (among' isHash ∘ .inl) false) fun _ => false) q₂)
    (h₃ : (A y).Calls (Sum.elim (wireMark (among' Joins.isMessage ∘ .inl) true) fun _ => false) M)
    (h₄ : (A y).Calls (Sum.elim (Sum.elim EngineWire.isMessage fun _ => false) fun _ => false) m) (a p l) :
    EngineWire.Costs (charge a p l fun _ => 0) (A y) (a * qH + a * q₂ + p * M + l * m) := by
  refine paths_le (paths_add (paths_add (paths_add (paths_of_calls h₁ a) (paths_of_calls h₂ a)) (paths_of_calls h₃ p)) (paths_of_calls h₄ l)) ?_
  rintro ((x | x) | x)
  · cases x with
    | base x =>
      rcases x with ((z | z) | _ | ⟨s, x⟩ | x) | x
      · exact show a ≤ a * 1 + _ + _ + _ by omega
      · exact show a ≤ _ + a * 1 + _ + _ by omega
      · exact Nat.zero_le _
      · show ite _ _ _ ≤ a * (isOracle (.inl x)).toNat + a * (isHash (.inl x)).toNat + p * (Joins.isMessage (.inl x)).toNat + _
        unfold Joins.isMessage
        cases isOracle (.inl x) <;> cases isHash (.inl x) <;> simp [add_assoc]
      · show ite _ _ _ ≤ a * (F.isOracle x).toNat + a * false.toNat + p * (!F.isOracle x && !false).toNat + _
        cases F.isOracle x <;> simp
      · exact Nat.zero_le _
    | _ => exact Nat.le_add_left ..
  · exact Nat.zero_le _
  · exact Nat.zero_le _
theorem charged_further {c : X → Bool} {y} (h : (A y).Calls (Sum.elim (fun _ => false) c) k) :
    EngineWire.Costs (charge 0 0 0 fun z => (c z).toNat) (A y) k :=
  (paths_le (paths_of_calls h 1) fun x => by unfold charge; split <;> simp).mono (one_mul k).le
variable {o : (Own.Later J loads F Q).Z ⊕ X ⊕ EngineWire.Read (Program.setup T N C R) → Bool} {z : ℕ}
/-- A program on the oracles of signing, among the calls of the later rounds. -/
abbrev raised {β : Type} (q : Prog Oracle Oracle.Ans β) : Base J.late β := q.via fun y => .ask (.inl (.inl (.inl y))) .ret
/-- A move makes no more marked calls than its weight, and the last step makes z, if this holds for the public oracles, the later rounds,
the later game, the streams of the engine and further calls. -/
structure Charges (o : (Own.Later J loads F Q).Z ⊕ X ⊕ EngineWire.Read (Program.setup T N C R) → Bool) (a p l z : ℕ) (e : X → ℕ) : Prop where
  pub : ∀ y, (o (.inl (.inl y))).toNat ≤ a
  late : ∀ x, (∀ y, x ≠ .inl y) → ∀ u, ((wire J.late T N C loads F).answer x u).Calls (fun y => o (.inl y)) (if Joins.isMessage (.inl x) then p else a)
  later : ∀ x g, (raised (F.answer x g)).Calls (fun y => o (.inl y)) (if F.isOracle x then a else p)
  last : ∀ y g, (raised (F.last y g)).Calls (fun y => o (.inl y)) z
  lines : ∀ ρ L s y w, (Named.lines (F := face J loads F Q) J.wider ρ L s y w).Calls
    (Sum.elim (fun _ => false) fun r => o (.inr (.inr r))) (l * (Sum.elim EngineWire.isMessage (fun _ => false) y).toNat)
  further : ∀ y, (o (.inr (.inl y))).toNat ≤ e y
  tags : (∀ i x, o (.inr (.inr (i, .inl x))) = false) ∨ 256 ≤ l
theorem Charges.host (h : Charges o a p l z e) (s y t) :
    (Named.host (RX := RX) J.wider (rules T N C R n) L s (Own.Later J loads F Q) y t).Calls o (charge a p l e y) := by
  have other (y hy) := calls_other (RX := RX) J.wider (rules T N C R n) L s (Own.Later J loads F Q) (y := y)
    (fun _ _ _ => both_ways (P := (Prog.Calls _ · 0)) (fun _ => .map (.map trivial)) trivial) hy t (h.lines ..)
  rcases y with (y | y) | y
  · cases y with
    | base x =>
      rw [host_base]; split_ifs with u
      swap; · trivial
      refine .map ((Prog.Calls.via (k := 1) (o := fun y => o (.inl y)) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) ?_).mono (one_mul _).le)
      rcases x with (y | _ | ⟨a, x⟩ | x) | x
      · exact ⟨h.pub y, fun _ => trivial⟩
      · trivial
      · refine .map ?_
        dsimp only; split
        · exact both_ways (P := (Prog.Calls _ · _)) (fun f => (h.late x (fun y c => by subst c; exact f) _).map.map) trivial
        · trivial
      · exact (h.later ..).map.map
      · exact nomatch u
    | _ => exact other _ nofun
  · exact other _ nofun
  · exact ⟨h.further y, fun _ => trivial⟩
attribute [local irreducible] Named.host Program.held Program.unlisted constants
theorem Charges.own (h : Charges o a p l z e) (s y) (t : Own.State J loads F Q) (i : Fit t.1.1.2.2.1.runs) :
    (Own.host (RX := RX) J loads F Q L n s y t).Calls o (charge a p l e y) := by
  have base (x u) := h.host (RX := RX) (L := L) (n := n) s x u
  unfold Own.host; split
  · rename_i w k p
    have tag {c} (l : ∀ i x, (o (.inr (.inr (i, .inl x)))).toNat ≤ c) (k i j d) : (Own.expected (RX := RX) J loads F Q k i j d).Calls o c :=
      .ite trivial ⟨l .., fun _ => trivial⟩
    split
    swap; · trivial
    split
    swap; · trivial
    rename_i a ha _ _ _ hk
    refine both_ways (P := (Prog.Calls o · _)) (fun u => ?_) trivial
    rcases h.tags with v | v
    · exact (WireKeys.calls_mapM (fun _ => (tag (c := 0) (by simp [v]) ..).map) _).bind_le (b := 0) (fun _ => trivial) (by simp)
    · refine (WireKeys.calls_mapM (fun _ => (tag (fun _ _ => Bool.toNat_le _) ..).map) _).bind_le (b := 0) (fun _ => trivial)
        (le_trans ?_ (v.trans (mul_one l).ge))
      have := i a (List.mem_of_getElem? ha) (Option.isSome_of_isSome_bind (Option.isSome_of_eq_some hk))
      rw [u.2.1] at this
      rw [length_sort, mul_one]; exact card_erase_le.trans this
  · trivial
  · split; exacts [(base ..).map, trivial]
  · exact (base ..).map
theorem leaves_own (s y) (t : Own.State J loads F Q) (i : Fit t.1.1.2.2.1.runs) :
    Leaves (fun r => Fit r.2.1.1.2.2.1.runs) (Own.host (RX := RX) J loads F Q L n s y t) := by
  have base (x u) (i : Fit u.1.2.2.1.runs) := fit_host (RX := RX) J.wider (rules T N C R n) L s (Own.Later J loads F Q) x u i
  unfold Own.host; split
  · split
    swap; · exact i
    split
    swap; · exact i
    refine both_ways (P := Leaves _) (fun _ => leaves_bind (leaves_all (P := fun _ => True) _ fun _ => trivial) fun _ _ => ?_) i
    exact both_ways (P := fun r : _ × Own.State J loads F Q => Fit r.2.1.1.2.2.1.runs) (fun _ => i) i
  · exact i
  · split; exacts [leaves_map (base _ _ i), i]
  · exact leaves_map (base _ _ i)
theorem Charges.game (h : Charges o a p l z e) (hA : ∀ y, EngineWire.Costs (charge a p l e) (A y) k) : (Own.opened L n A).Calls o (k + z) :=
  have start (s) : Fit (Program.Fixed.start (Γ := J.engine) L s).2.2.1.runs := nofun
  (Apart.constants_free _).bind_le (fun s => (paths_calls (fun x t i => ⟨h.own s x t i, leaves_own s x t i⟩) (hA _) (start s)).bind
    fun _ => ((Prog.Calls.via (k := 1) (o := fun y => o (.inl y)) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩)
      (h.last ..).map.map).mono (one_mul _).le).map) (Nat.zero_add _).le
end Graupel.Keygen.Links.Joins.Paths
