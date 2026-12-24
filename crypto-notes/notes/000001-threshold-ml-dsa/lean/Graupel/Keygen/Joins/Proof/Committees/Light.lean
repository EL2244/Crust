import Graupel.Keygen.Joins.Statement.Committees
import Graupel.Keygen.Links.Proof.CommitteesLight
/-! # The calls of the public oracles in one move of a committee, by the kind of the move -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Joins.Counts
open Classical Function Common Common.Channels Whole MoulinUnaided MoulinUnaided.EngineWire _root_.Graupel.Keygen.Joins
open Moulin.Engine (Crs)
open Program (rules wireMark)
open Graupel.Proof.Whole (sided costs_le costs_map costs_then costs_ite costs_via costs_serve costs_of_calls)
open Links.Many (low low_below mid_step)
open Links.Counts (Weighs direct low_open host_base calls_other both_ways weighs_lookup weighs_keeps)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {α : Type} {F : After J.late.Hist α}
  {Q : ℕ} {L : Limits} {n : ℕ} {X : Type} {RX : X → Type} {a b k j : ℕ}

theorem low_later {Λ : Tools} {F : After Λ.Hist α} (h : F.Calls j) (l : j * a ≤ k) (x g) : Weighs (fun _ => a) (F.answer x g)
    (a * (isOracle (F := F) (.inl (.inl x))).toNat + b * (isHash (F := F) (.inl (.inl x))).toNat + k * (isMessage (F := F) (.inl (.inl x))).toNat) := by
  refine (costs_of_calls (d := a) (h x g) fun _ => (mul_one _).ge).mono ?_
  cases e : F.isOracle x <;> simp [isOracle, isHash, isMessage, e, mul_comm a, l]
theorem low_answer {Λ : Tools} {F : After Λ.Hist α} (h : F.Calls j) (three : 3 ≤ j) (l : j * a + 128 * b ≤ k) (x : Call Λ F) (y) :
    Weighs (low a b) ((wire Λ T N C loads F).answer x y)
      (a * (isOracle (.inl x)).toNat + b * (isHash (.inl x)).toNat + k * (isMessage (.inl x)).toNat) := by
  obtain ⟨⟨s, f, g⟩, w⟩ := y
  refine costs_map (costs_serve (w := Many.mid a b) low_below ?_ w)
  rcases x with x | z | x | ⟨i, o⟩
  · exact costs_map (costs_via (fun _ => ⟨le_rfl, fun _ => trivial⟩) (low_later h (by omega) x g))
  · exact ⟨by simp [Many.mid, isOracle, isHash], fun _ => trivial⟩
  · exact ⟨by simp [Many.mid, isOracle, isHash], fun _ => trivial⟩
  · have := Nat.mul_le_mul_right a three
    exact costs_ite (fun _ => trivial) (costs_then (mid_step ..) (by simp [isOracle, isHash, isMessage]; omega))
variable (a b k) in
/-- A move that is one such call has its weight, a message weighs k, and all other moves are free. -/
def price (y : (Move (face J loads F Q) J.engine ⊕ Small J.engine) ⊕ X) : ℕ :=
  a * (Sum.elim (wireMark (among' isOracle ∘ .inl) false) (fun _ => false) y).toNat +
  b * (Sum.elim (wireMark (among' isHash ∘ .inl) false) (fun _ => false) y).toNat +
  k * (Sum.elim (wireMark (among' isMessage ∘ .inl) true) (fun _ => false) y).toNat
theorem price_pub (z) : price (J := J) (loads := loads) (F := F) (Q := Q) (X := X) a b k (.inl (.inl (.base (.inl (.pub z))))) = direct a b z := by
  cases z <;> rfl
theorem weighs_quiet {β : Type} {p : Named.Open (Own.Later J loads F Q) J.engine RX β} {m}
    (h : p.Calls (· matches .inl (.inl _)) 0) : Weighs (sided (low a b) 0) p m := by
  refine (costs_of_calls (d := a + b) h.law ?_).mono (Nat.zero_le _)
  rintro (((_ | _) | _) | _)
  exacts [(Nat.le_add_right a b).trans (mul_one _).ge, (Nat.le_add_left b a).trans (mul_one _).ge, le_rfl, le_rfl]
theorem weighs_net (h : F.Calls j) (three : 3 ≤ j) (l : j * a + 128 * b ≤ k) (s : Crs (Program.setup T N C R)) (y t) : Weighs (sided (low a b) 0)
    (Named.host (RX := RX) J.wider (rules T N C R n) L s (Own.Later J loads F Q) y t) (price a b k y) := by
  have other (y hy) := calls_other (RX := RX) (o := (· matches .inl (.inl _))) J.wider (rules T N C R n) L s (Own.Later J loads F Q) (y := y)
    (fun _ _ _ => both_ways (P := (Prog.Calls _ · 0)) (fun _ => .map (.map trivial)) trivial) hy t
    ((Prog.Calls.none _ 0).of_le (by rintro (_ | _) <;> exact id))
  rcases y with (y | y) | z
  · cases y with
    | base x =>
      rw [host_base]; split_ifs with u
      swap; · trivial
      refine costs_map (costs_via (w := low a b) (fun _ => ⟨le_rfl, fun _ => trivial⟩) ?_)
      rcases x with (z | _ | ⟨m, x⟩ | x) | x
      · exact ⟨((low_open z).trans (price_pub z).symm).le, fun _ => trivial⟩
      · trivial
      · refine costs_map ?_
        dsimp only; split; exacts [costs_ite (fun _ => costs_map (costs_map (low_answer h three l ..))) trivial, trivial]
      · exact costs_map (costs_map (costs_via (fun _ => ⟨le_rfl, fun _ => trivial⟩) (low_later h (by omega) x _)))
      · exact nomatch u
    | _ => exact weighs_quiet (other _ nofun)
  · exact weighs_quiet (other _ nofun)
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
attribute [local irreducible] Named.host Program.held Program.unlisted in
theorem weighs_own (h : F.Calls j) (three : 3 ≤ j) (l : j * a + 128 * b ≤ k) (s : Crs (Program.setup T N C R)) (y t) :
    Weighs (sided (low a b) 0) (Own.host (RX := RX) J loads F Q L n s y t) (price a b k y) := by
  unfold Own.host; split
  · split
    swap; · trivial
    split
    swap; · trivial
    refine weighs_quiet (.ite ((WireKeys.calls_mapM (k := 0) (fun j => Prog.Calls.map ?_) _).bind_le (b := 0) (fun _ => trivial) (by simp)) trivial)
    exact .ite trivial ⟨le_rfl, fun _ => trivial⟩
  · trivial
  · split; exacts [costs_map (weighs_net h three l ..), trivial]
  · exact costs_map (weighs_net h three l ..)

variable {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] {party : Fin σ.U → Fin N} {G : K₀ → Written.Input (OnKem.format J) κ → Key}
  {Φ : Rooted J.late}
/-- The keys add no call of a public oracle. -/
theorem weighs_keying {β : Type} {p : Named.Open (Own.Later J loads F Q) J.engine (Exchange.Ans J (κ := κ) (σ := σ)) β} {m}
    (h : Weighs (sided (low a b) 0) p m) (u) : Weighs (direct a b) (keying J loads F Q party G Φ p u) m := by
  refine costs_map (costs_serve (w := sided (direct a b) 0) (fun y t => ?_) (costs_serve (w := sided (sided (direct a b) 0) 0) (fun y t => ?_)
    (costs_via (w := sided (direct a b) 0) (fun y => ?_) (costs_via (w := sided (sided (sided (direct a b) 0) 0) 0) (fun y => ?_)
      (costs_serve (w := sided (sided (sided (direct a b) 0) 0) 0) (fun y t => ?_) (costs_via (fun y => ?_) h) _))) _) _)
  · rcases y with y | y; exacts [⟨le_rfl, fun _ => trivial⟩, costs_map (weighs_lookup ..)]
  · exact weighs_keeps ..
  · rcases y with y | _ | _ | _ | _ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · rcases y with ((_ | _) | _ | _ | _) | ⟨⟨_, _⟩, _, _, _⟩ <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
  · rcases y with ((_ | _) | _ | ⟨_, _, _, _⟩) | ⟨_, _⟩
    iterate 3 exact ⟨le_rfl, fun _ => trivial⟩
    · exact costs_ite (fun _ => ⟨le_rfl, fun _ => trivial⟩) trivial
    · unfold Crossed.gate; dsimp only; split; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · rcases y with (z | _ | _) | _ | _
    · exact ⟨(low_open z).ge, fun _ => trivial⟩
    all_goals exact ⟨le_rfl, fun _ => trivial⟩
theorem committee_light (h : F.Calls j) (three : 3 ≤ j) (l : j * a + 128 * b ≤ k) : (committee (κ := κ) J loads F Q L n party G Φ).Light (direct a b) (price a b k) :=
  fun _ => ⟨fun _ _ => trivial, fun _ _ => costs_map (weighs_keying (weighs_own h three l ..) _)⟩
end Graupel.Keygen.Links.Joins.Counts
