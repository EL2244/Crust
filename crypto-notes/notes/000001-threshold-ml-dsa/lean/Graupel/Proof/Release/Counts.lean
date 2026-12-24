import Graupel.Proof.LastMessage.NumSolvers
import Graupel.Proof.Release.Plan
import Graupel.Proof.Top.NumCostsPrf
open Common.Hop Graupel.Proof Graupel.Proof.Sign Graupel.Reductions
/-! # Graupel: the calls of the layers that the count at a true release changes -/
noncomputable section
namespace Graupel.Release
open Classical Finset Function Common Common.Threshold
open Common (Layer Gains Sends onBelow)
open Graupel.Proof.Hops.Tool

/-! ## A record changes no count -/
section
variable {I Q α β I' Q' α' β' ν : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {start : ν}
  {next : (x : Q) → L.σ → R x × L.σ → ν → ν} {last : β → L.σ → ν → Prog (Q' ⊕ L.Z) (Two R' L.V) β'} {o : Q → Bool}
theorem recorded_profile {o' : Q' → Bool} {c} (h : L.Profile o o' c) (still : ∀ x s r n, o x → next x s r n = n) :
    (recorded L start next last).Profile o o' c := fun x s hx => by
  obtain ⟨f, e, w⟩ := h x s.1 hx
  exact ⟨f, by simp only [recorded, e, Functor.map_map, still _ _ _ _ hx]; rfl, w⟩
theorem recorded_steps {c : Q' ⊕ L.Z → Bool} {Inv : L.σ → Prop} {w} (h : L.Steps o c Inv w)
    (l : ∀ a s n, Inv s → Law.Calls c (last a s n) w) : (recorded L start next last).Steps o c (fun s => Inv s.1) w :=
  ⟨fun i => Law.spends_map.2 (h.first i), fun x s hx i => Law.spends_map.2 (h.host x s.1 hx i), fun a s i => l a s.1 s.2 i⟩
theorem recorded_own {c : Q' ⊕ L.Z → Bool} (left : L.σ → ℕ) {n : ℕ} (first : ∀ i, Law.Spends c (L.first i) n fun y m => left y.2 ≤ m)
    (step : ∀ x s k, ¬ o x → left s ≤ k → Law.Spends c (L.host x s) k fun r m => left r.2 ≤ m)
    (l : ∀ a s n, Law.Calls c (last a s n) (left s)) (A) : (recorded L start next last).Own o c A n :=
  Sign.SetAt.own_of (recorded L start next last) o c (fun s => left s.1) n (fun i => Law.spends_map.2 (first i))
    (fun x s k hx u => Law.spends_map.2 (step x s.1 k hx u)) (fun a s => l a s.1 s.2) A
end
section
variable {Z γ β : Type}
theorem Freed.next_ora (n : Freed) (t t' : Tries β) {x : Sign.Call Z γ} (h : x.isOra) : n.next t t' x = n := by
  cases x <;> first | rfl | cases h
variable {I I' Q' ρ κ σ T : Type} {V : Z → Type} {R' : Q' → Type} {L : Layer I (Sign.Call.Reply (β := γ) V ρ) Sign.Output I' R' Bool}
  {view : L.σ → κ × Tries β × σ} {back : κ × Tries β × σ → L.σ} {o' : Q' → Bool}
theorem noted_reads {data : L.σ → T} {ans c} (h : L.Reads Sign.Call.isOra o' data ans c) :
    (noted L view back).Reads Sign.Call.isOra o' (fun s => data s.1) ans c :=
  ⟨fun s x hx => by simp only [noted, recorded, h.host _ _ hx, Functor.map_map, Freed.next_ora _ _ _ hx]; rfl, h.weigh⟩
theorem noted_steps {c : Q' ⊕ L.Z → Bool} {Inv w} (h : L.Steps Sign.Call.isOra c Inv w)
    (keep : ∀ s l, Inv s → Inv (back (relisted (view s) l))) : (noted L view back).Steps Sign.Call.isOra c (fun s => Inv s.1) w :=
  recorded_steps h fun _ _ _ i => h.last _ _ (keep _ _ i)
theorem noted_shaped {data : L.σ → T} {c Inv w} (h : Shaped L Sign.Call.isOra o' data c Inv w)
    (keep : ∀ s l, Inv s → Inv (back (relisted (view s) l))) :
    Shaped (noted L view back) Sign.Call.isOra o' (fun s => data s.1) c (fun s => Inv s.1) w :=
  ⟨h.1.imp fun _ => noted_reads, noted_steps h.2 keep⟩
end

/-! ## The solvers that play the ideal signer -/
section
open Graupel.Proof.Two.Sign
open Common.Law (Calls)
variable {Q : Type} {R : Q → Type} (C : Caps) (E : Two.Sign.Engine)
theorem tabled_sends (rows : Holder → Prog Q R (Rowed E)) (one : ∀ k, Calls (fun _ => true) (rows k) 1) (B) :
    Sends (fun _ => false) ((noted (tabled C E rows) id id).run B) 1 := by
  have b := planted_counts (R := R) C E (onBelow fun _ => !false) 0 fun _ => le_rfl
  refine (Hops.tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (Hops.tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (noted_reads (Two.Sign.tabled_reads C E rows))).1).2.1 B _ ?_
  exact recorded_own (L := tabled C E rows) (fun _ => 0) (fun i => Law.spends_of_calls (Two.Sign.tabled_first C E rows _ (1 * 1)
      (fun k => calls_via (one k) fun _ => calls_one _) i) le_rfl fun _ _ _ => Nat.zero_le _)
    (fun x s k hx _ => Law.spends_of_calls (Law.calls_map.2 ((b s.1).serve s.1.2.1.pk x hx s.2)) (Nat.zero_le _)
      fun _ _ _ => Nat.zero_le _) (fun o s n => (b s.1).forges s.1.2.1.pk o _) B
theorem blocks_shaped : Shaped (toBlocks C E) Sign.Call.isOra (fun _ => false) (·.1.2.2) (fun _ => 1) (fun s => Few C s.1) 35 :=
  noted_shaped (Two.Sign.labelled_shaped C E _ fun _ => calls_one _).1 fun _ _ i => i
theorem labelled_sends (make : GeneratorSeed → Prog Q R (Streams × E.Block)) (few : ∀ K, Calls (fun _ => true) (make K) 1) (B) :
    Sends (fun _ => false) ((noted (labelled C E make) id id).run B) C.blocks := by
  refine (Hops.tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (Hops.tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (noted_reads (Two.Sign.labelled_reads C E make))).1).2.1 B _ ?_
  exact recorded_own (L := labelled C E make) (fun s => C.blocks - s.2.1.blocks.length) (fun _ _ _ _ _ => le_rfl)
    (fun x s k hx l => marking_step C E make _ 0 (1 * 1) k (fun _ => le_rfl) (fun K => calls_via (few K) fun _ => calls_one _)
      x hx s (fun s j => C.blocks - s.2.1.blocks.length ≤ j) ⟨Nat.zero_le _, fun s' _ a _ i => by rw [a]; omega⟩
      fun n room => ⟨by omega, fun s' _ a _ i => by rw [a]; omega⟩)
    (fun o s n => Law.calls_mono ((marking_use C E make _ 0 (fun _ => le_rfl) s.1).forges s.1.1.pk o _) (Nat.zero_le _)) B
theorem blocks_sends (B) : Sends (fun _ => false) ((toBlocks C E).run B) C.blocks :=
  labelled_sends C E _ (fun _ => calls_one _) B
theorem lock_shaped : Shaped (toLock C E) Sign.Call.isOra Lock.Call.isOracle (·.1.2.2) id (fun s => Small C s.1) 6 ∧
    (toLock C E).Steps Sign.Call.isOra (onBelow (!Lock.Call.isOracle ·)) (fun _ => True) 1 :=
  let ⟨a, b, _⟩ := (Two.Sign.profiles C E).2.2.2.2.2.1
  ⟨noted_shaped a fun _ _ i => i, noted_steps b fun _ _ i => i⟩
end
theorem opening_shaped : Shaped toOpening Sign.Call.isOra (fun _ => false) (·.1.1.1) (fun _ => 1) (fun _ => True) 35 :=
  noted_shaped Graupel.opening_shaped.1 fun _ _ i => i
theorem circular_shaped : Shaped toCircular Sign.Call.isOra (fun _ => false) (·.1.1.1) (fun _ => 1) (fun _ => True) 35 :=
  noted_shaped Graupel.circular_shaped.1 fun _ _ i => i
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

/-! ## The layer above the ideal signer -/
section
open Graupel.Proof.Two.Up Graupel.Proof.Two.Up.Held
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (C : Caps) (H : ℕ) (α : Type)
theorem steps_toSign {c w} (h : (Reductions.toSign R C H α).Steps Held.Call.isOra c (fun _ => True) w) :
    (toSign R C H α).Steps Held.Call.isOra c (fun _ => True) w := ⟨h.first, fun x s hx i => by
  rcases x with _ | ⟨_ | _ | _ | _ | _, _, _⟩ | _
  case sum.close => exact h.host (.sum (.close ..) ..) s Bool.false_ne_true i
  all_goals exact h.host _ s hx i, h.last⟩
theorem counts_toSign : Up.Counts (toSign R C H α) Held.Call.isOra Sign.Call.isOra id 133 1 :=
  have k := counts_sign R C H α
  ⟨k.some, fun x s hx => (by
    rcases x with _ | ⟨_ | _ | _ | _ | _, _, _⟩ | _ <;> first | exact k.profile _ s hx | cases hx),
    steps_toSign R C H α k.calls, steps_toSign R C H α k.sends⟩
end
end Graupel.Release
