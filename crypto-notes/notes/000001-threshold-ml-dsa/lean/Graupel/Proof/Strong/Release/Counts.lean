import Graupel.Proof.Release.Counts
import Graupel.Proof.Strong.Release.SignBase
open Common.Hop Graupel.Proof Graupel.Proof.Sign Graupel.Reductions
/-! # Graupel: the calls of the layers that keep the record of picked points -/
noncomputable section
namespace Graupel.Release.Marks
open Classical Finset Function Common Common.Threshold
open Common (Layer Gains Sends onBelow)
open Graupel.Proof.Hops.Tool

section
variable {Z γ β I I' Q' ρ κ σ T α δ : Type} {V : Z → Type} {R' : Q' → Type}
  {L : Layer I (Sign.Call.Reply (β := γ) V ρ) Sign.Output I' R' α} {view : L.σ → κ × Tries β × σ} {key : κ → PK}
  {last : Sign.Output → L.σ → Points → Prog (Q' ⊕ L.Z) (Two R' L.V) δ} {o' : Q' → Bool}
theorem pointed_reads {data : L.σ → T} {ans c} (h : L.Reads Sign.Call.isOra o' data ans c) :
    (pointed L view key last).Reads Sign.Call.isOra o' (fun s => data s.1) ans c :=
  ⟨fun s x hx => by simp only [pointed, recorded, h.host _ _ hx, Functor.map_map, Points.next_ora _ _ _ _ _ hx]; rfl, h.weigh⟩
theorem pointed_profile {c} (h : L.Profile Sign.Call.isOra o' c) : (pointed L view key last).Profile Sign.Call.isOra o' c :=
  recorded_profile h fun _ _ _ _ => Points.next_ora _ _ _ _ _
theorem pointed_steps {c : Q' ⊕ L.Z → Bool} {Inv w} (h : L.Steps Sign.Call.isOra c Inv w) (l : ∀ o s n, Law.Calls c (last o s n) w) :
    (pointed L view key last).Steps Sign.Call.isOra c (fun s => Inv s.1) w := recorded_steps h fun _ _ _ _ => l ..
theorem pointed_shaped {data : L.σ → T} {c Inv w} (h : Shaped L Sign.Call.isOra o' data c Inv w)
    (l : ∀ o s n, Law.Calls (Sum.elim o' fun _ => true) (last o s n) w) :
    Shaped (pointed L view key last) Sign.Call.isOra o' (fun s => data s.1) c (fun s => Inv s.1) w :=
  ⟨h.1.imp fun _ => pointed_reads, recorded_steps h.2 fun _ _ _ _ => l ..⟩
end

section
open Graupel.Proof.Two.Sign
open Common.Law (Calls)
variable {Q : Type} {R : Q → Type} (C : Caps) (E : Two.Sign.Engine)
/-- The signing steps on a table from below, with the record. -/
abbrev tabling (rows : Holder → Prog Q R (Rowed E)) := pointed (tabled C E rows) id (·.2.1.pk) fun o s n =>
  n.beaten ((Sign.planted C E s.1).hash s.2.2) s.1.2.1.pk o
theorem tabled_sends (rows : Holder → Prog Q R (Rowed E)) (one : ∀ k, Calls (fun _ => true) (rows k) 1) (B) :
    Sends (fun _ => false) ((tabling C E rows).run B) 1 := by
  have b := planted_counts (R := R) C E (onBelow fun _ => !false) 0 fun _ => le_rfl
  refine (Hops.tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (Hops.tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (pointed_reads (Two.Sign.tabled_reads C E rows))).1).2.1 B _ ?_
  exact recorded_own (L := tabled C E rows) (fun _ => 0) (fun i => Law.spends_of_calls (Two.Sign.tabled_first C E rows _ (1 * 1)
      (fun k => calls_via (one k) fun _ => calls_one _) i) le_rfl fun _ _ _ => Nat.zero_le _)
    (fun x s k hx _ => Law.spends_of_calls (Law.calls_map.2 ((b s.1).serve s.1.2.1.pk x hx s.2)) (Nat.zero_le _)
      fun _ _ _ => Nat.zero_le _) (fun o s n => calls_beaten (d := 0) n _ ((b s.1).hash _) o) B
theorem tabling_shaped (rows : Holder → Prog Q R (Rowed E)) (one : ∀ k, Calls (fun _ => true) (rows k) 1) :
    Shaped (tabling C E rows) Sign.Call.isOra (fun _ => false) (·.1.1.1) (fun _ => 1) (fun _ => True) 35 :=
  pointed_shaped (Two.Sign.tabled_shaped C E rows one).1 fun o s n => Law.calls_mono
    (calls_beaten n _ ((planted_counts (R := R) C E _ 1 (fun _ => le_rfl) s.1).hash _) o) (by decide)
theorem blocks_shaped : Shaped (toBlocks C E) Sign.Call.isOra (fun _ => false) (·.1.2.2) (fun _ => 1) (fun s => Few C s.1) 35 :=
  pointed_shaped (Two.Sign.labelled_shaped C E _ fun _ => calls_one _).1 fun o s n => Law.calls_mono
    (calls_beaten n _ ((marking_use C E (fun _ => call ()) _ 1 (fun _ => le_rfl) s.1).hash s.2.2) o) (by decide)
theorem blocks_sends (B) : Sends (fun _ => false) ((toBlocks C E).run B) C.blocks := by
  let make : GeneratorSeed → Prog Unit (fun _ => Streams × E.Block) (Streams × E.Block) := fun _ => call ()
  have few (K) : Calls (fun _ => true) (make K) 1 := calls_one _
  refine (Hops.tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (Hops.tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (pointed_reads (Two.Sign.labelled_reads C E make))).1).2.1 B _ ?_
  exact recorded_own (L := labelled C E make) (fun s => C.blocks - s.2.1.blocks.length) (fun _ _ _ _ _ => le_rfl)
    (fun x s k hx l => marking_step C E make _ 0 (1 * 1) k (fun _ => le_rfl) (fun K => calls_via (few K) fun _ => calls_one _)
      x hx s (fun s j => C.blocks - s.2.1.blocks.length ≤ j) ⟨Nat.zero_le _, fun s' _ a _ i => by rw [a]; omega⟩
      fun n room => ⟨by omega, fun s' _ a _ i => by rw [a]; omega⟩)
    (fun o s n => Law.calls_mono (calls_beaten n _ ((marking_use C E make _ 0 (fun _ => le_rfl) s.1).hash s.2.2) o)
      (Nat.zero_le _)) B
theorem lock_shaped : Shaped (toLock C E) Sign.Call.isOra Lock.Call.isOracle (·.1.2.2) id (fun s => Small C s.1) 6 ∧
    (toLock C E).Steps Sign.Call.isOra (onBelow (!Lock.Call.isOracle ·)) (fun _ => True) 1 := by
  have a := locking_counts C E (Sum.elim Lock.Call.isOracle fun _ => true) 1 0 6 (fun _ => le_rfl) (fun x h => by simp [h]) le_rfl
  have b := locking_counts C E (onBelow (!Lock.Call.isOracle ·)) 0 1 1 (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) le_rfl
  obtain ⟨c, d, -⟩ := (Two.Sign.profiles C E).2.2.2.2.2.1
  refine ⟨pointed_shaped c fun o s n => calls_beaten n _ ((a s.1).hash _) o, pointed_steps d fun o s n => ?_⟩
  exact Law.calls_mono (calls_beaten n _ ((b s.1).hash _) o) (Nat.zero_le _)
end
theorem opening_shaped : Shaped toOpening Sign.Call.isOra (fun _ => false) (·.1.1.1) (fun _ => 1) (fun _ => True) 35 := by
  refine tabling_shaped caps engine _ ?_
  exact fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem circular_shaped : Shaped toCircular Sign.Call.isOra (fun _ => false) (·.1.1.1) (fun _ => 1) (fun _ => True) 35 := by
  refine tabling_shaped caps engine _ ?_
  exact fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩
theorem opening_asks (B) : Asks (toOpening.run B ()) 1 := by
  refine tabled_sends caps engine _ ?_ B ()
  exact fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem circular_asks (B) : Asks (toCircular.run B ()) 1 := by
  refine tabled_sends caps engine _ ?_ B ()
  exact fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩
section
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)
theorem asks_blocks : Asks ((toBlocks caps engine).run (tableless F T N C A) ()) (2 ^ 64) := blocks_sends caps engine _ ()
end
end Graupel.Release.Marks
