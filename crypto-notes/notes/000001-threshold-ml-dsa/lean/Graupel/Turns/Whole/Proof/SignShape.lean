import Graupel.Turns.Whole.Proof.SignWins
open Common.Hop
/-! # Graupel with tokens: the calls of the solvers below the ideal signer -/
noncomputable section
namespace Graupel.Proof.Sign.Tokens
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops (tools)
open Common.Law (Calls)
attribute [local irreducible] Signer.least offsetPoint firstGood
variable {Q : Type} {R : Q → Type} (C : Caps) (E : Two.Sign.Engine)
theorem tabled_reads (rows : Holder → Prog Q R (Rowed E)) : ∃ ans, (tabled C E rows).Reads Sign.Call.isOra (fun _ => false) (·.1.1)
    ans fun _ => 1 :=
  let ⟨_, r⟩ := (⟨_, Two.Sign.Blind.tabled_reads C E rows⟩ : ∃ ans, Layer.Reads _ _ _ _ ans _); ⟨_, r.host, r.weigh⟩
theorem tabled_shaped (rows : Holder → Prog Q R (Rowed E)) (one : ∀ k, Calls (fun _ => true) (rows k) 1) :
    Shaped (tabled C E rows) Sign.Call.isOra (fun _ => false) (·.1.1) (fun _ => 1) (fun _ => True) 35 ∧
      ∀ B, Sends (fun _ => false) ((tabled C E rows).run B) 1 := by
  have a := (Two.Sign.Blind.tabled_shaped C E rows one).1.2
  have b := planted_counts (R := R) C E (onBelow fun _ => !false) 0 fun _ => le_rfl
  obtain ⟨ans, r⟩ := tabled_reads C E rows
  refine ⟨⟨⟨_, r⟩, a.first, a.host, fun o s i => calls_wins (a.last o s i)⟩, fun B =>
    (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1).2.1 B _ ?_⟩
  exact Lock.own_of (tabled C E rows) _ _ (fun _ => 0) 1 (fun i => Law.spends_of_calls (Two.Sign.Blind.tabled_first C E rows _ (1 * 1)
      (fun k => calls_via (one k) fun _ => calls_one _) i) le_rfl fun _ _ _ => Nat.zero_le _)
    (fun x s k hx _ => Law.spends_of_calls (Law.calls_map.2 ((b s.1).serve s.1.2.1.pk x hx s.2)) (Nat.zero_le _) fun _ _ _ => Nat.zero_le _)
    (fun o s k => calls_wins (Law.calls_mono ((b s.1).forges s.1.2.1.pk o (blank s.2)) (Nat.zero_le _))) B
variable (make : GeneratorSeed → Prog Q R (Streams × E.Block))
theorem labelled_reads : ∃ ans, (labelled C E make).Reads Sign.Call.isOra (fun _ => false) (·.2.2) ans fun _ => 1 :=
  let ⟨_, r⟩ := (⟨_, Two.Sign.Blind.labelled_reads C E make⟩ : ∃ ans, Layer.Reads _ _ _ _ ans _); ⟨_, r.host, r.weigh⟩
theorem labelled_shaped (few : ∀ K, Calls (fun _ => true) (make K) 1) :
    Shaped (labelled C E make) Sign.Call.isOra (fun _ => false) (·.2.2) (fun _ => 1) (Few C) 35 ∧
      ∀ B, Sends (fun _ => false) ((labelled C E make).run B) C.blocks := by
  have a := (Two.Sign.Blind.labelled_shaped C E make few).1.2
  obtain ⟨ans, r⟩ := labelled_reads C E make
  refine ⟨⟨⟨_, r⟩, a.first, a.host, fun o s i => calls_wins (a.last o s i)⟩, fun B =>
    (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1).2.1 B _ ?_⟩
  refine Lock.own_of (labelled C E make) _ _ (fun s => C.blocks - s.2.1.blocks.length) _ (fun _ _ _ _ _ => le_rfl)
    (fun x s k hx l => Two.Sign.marking_step C E make _ 0 (1 * 1) k (fun _ => le_rfl) (fun K => calls_via (few K) fun _ => calls_one _)
      x hx s (fun s j => C.blocks - s.2.1.blocks.length ≤ j) ⟨Nat.zero_le _, fun s' _ a _ i => by rw [a]; omega⟩
      fun n room => ⟨by omega, fun s' _ a _ i => by rw [a]; omega⟩)
    (fun o s k => calls_wins (Law.calls_mono ((marking_use C E make _ 0 (fun _ => le_rfl) s.1).forges s.1.1.pk o (blank s.2))
      (Nat.zero_le _))) B
theorem blocks_shaped : Shaped (toBlocks C E) Sign.Call.isOra (fun _ => false) (·.2.2) (fun _ => 1) (Few C) 35 ∧
    ∀ B, Sends (fun _ => false) ((toBlocks C E).run B) C.blocks := labelled_shaped C E _ fun _ => calls_one ()
theorem lock_shaped : Shaped (toLock C E) Sign.Call.isOra Lock.Call.isOracle (·.2.2) id (Small C) 6 ∧
    (toLock C E).Steps Sign.Call.isOra (onBelow (!Lock.Call.isOracle ·)) (fun _ => True) 1 :=
  let ⟨⟨⟨ans, r⟩, a⟩, b, _⟩ := (Two.Sign.profiles C E).2.2.2.2.2.1
  ⟨⟨⟨ans, r.host, r.weigh⟩, a.first, a.host, fun o s i => calls_wins (a.last o (s.1, blank s.2) i)⟩,
    b.first, b.host, fun o s i => calls_wins (b.last o (s.1, blank s.2) i)⟩
end Graupel.Proof.Sign.Tokens
