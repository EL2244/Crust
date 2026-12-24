import Graupel.Proof.SignTopShape
import Graupel.Proof.TwoSignTopBuilt
open Common.Hop Graupel.Lock Graupel.Reductions
namespace Graupel.Proof.Two.Sign
export Graupel.Proof.Sign (Caps Few Holder Inner Marks Mid Positive Premises Shaped Small Tries answering calls_rewrite code core_shaped inner_shaped locking locking_counts locking_writes marking marking_use outer own phi_nonneg reading real_keeps rewrite_few serve_grows serve_more setup simulated_counts simulating_shaped start_small use_calls weigh_marks weigh_reading xb)
export Graupel (GeneratorSeed Streams firstGood)
end Graupel.Proof.Two.Sign
noncomputable section
namespace Graupel.Proof.Two.Sign
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops (tools)
open Common (onBelow Sends Layer Nothing)
open Common.Hop (Weigh)
open Graupel.Proof.Hops.Keygen (leaves_fmap leaves_mono)
open Common.Law (Calls Spends)
open Graupel.Proof.Sign.Boxed (calls_read calls_written calls_fresh calls_arm)
attribute [local irreducible] Signer.least offsetPoint firstGood
variable {Q α : Type} {R : Q → Type} (C : Caps) (E : Engine)

variable (make : GeneratorSeed → Prog Q R (Streams × E.Block))
theorem labelled_reads : (labelled C E make).Reads Sign.Call.isOra (fun _ => false) (·.2.2) (fun T => answering fun
    | .inl z => call (Sum.inr (Sum.inl z)) | .inr z => T.read (fun z => call (Sum.inr (Sum.inr z))) z) fun _ => 1 := by
  refine ⟨fun s x h => ?_, fun T x k h => ?_⟩ <;> rcases x with (z | z) | x | x
  case refine_1.ora.inl => rfl
  case refine_1.ora.inr => exact Functor.map_map ..
  case refine_2.ora.inl => exact ⟨le_rfl, fun _ => trivial⟩
  case refine_2.ora.inr => exact weigh_marks T (fun z => weigh_side (V := Sign.Mid.Ans) (Sum.inr z) le_rfl) z
  all_goals cases h
theorem marking_step (mark : Q ⊕ Mid → Bool) (d m w) (h : ∀ z, (mark (.inr z)).toNat ≤ d)
    (hm : ∀ K, Calls mark ((make K).via fun y => call (Sum.inl y) : Prog _ (Two R Sign.Mid.Ans) _) m) (x) (hx : ¬ x.isOra)
    (s : (Holder × GeneratorSeed) × Tries E.Block × Marks) (P : (Holder × GeneratorSeed) × Tries E.Block × Marks → ℕ → Prop)
    (use : 35 * d ≤ w ∧ ∀ s' j, s'.2.1.blocks = s.2.1.blocks → s'.2.2 = s.2.2 → w - 35 * d ≤ j → P s' j)
    (more : ∀ n, s.2.1.blocks.length + n ≤ C.blocks → n * m ≤ w ∧ ∀ s' j, s'.2.1.blocks.length = s.2.1.blocks.length + n →
      {z | s'.2.2 z ≠ none}.encard ≤ {z | s.2.2 z ≠ none}.encard + (3 * n : ℕ) → w - n * m ≤ j → P s' j) :
    Law.Spends mark ((labelled C E make).host x s) w fun r j => P r.2 j := by
  obtain ⟨k, t, T⟩ := s
  rcases x with z | x | u
  · exact (hx rfl).elim
  · refine Law.spends_map.2 ((congrArg (Law.Spends mark · w _) (serve_more ..)).mpr (Law.spends_map.2 ?_))
    by_cases room : t.blocks.length + x.nb < C.blocks
    · obtain ⟨a, b⟩ := more (x.nb + 1) room
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le a
      refine (congrArg (Law.Spends mark · _ _) (if_pos room)).mpr ?_
      exact Law.spends_map.2 (((spends_of (calls_rewrite (hm _) x T) (rewrite_few _ x T)).add j).imp fun r i ⟨_, u, v⟩ =>
        b (k, { t with blocks := t.blocks ++ r.2.1 }, r.2.2) _ (List.length_append.trans (congrArg _ u.1)) u.2 (by omega))
    · exact (congrArg (Law.Spends mark · _ _) (if_neg room)).mpr (use.2 _ _ rfl rfl (Nat.sub_le ..))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le use.1
    have c := marking_use C E make mark d h k
    have keeps : Leaves (fun r => r.2.1.blocks = t.blocks ∧ r.2.2 = T) ((marking C E make k).serve C k.1.pk (.use u) (t, T)) :=
      real_keeps k.1 k.1.pk u (t, T)
    exact Law.spends_map.2 (((spends_of (use_calls (c := marking C E make k) c.hash c.split c.opens c.closes c.room.1 k.1.pk u
      (t, T)) keeps).add j).imp fun r i ⟨_, u, v⟩ => use.2 _ _ u.1 u.2 (by omega))
theorem labelled_shaped (few : ∀ K, Calls (fun _ => true) (make K) 1) :
    Shaped (labelled C E make) Sign.Call.isOra (fun _ => false) (·.2.2) (fun _ => 1) (Few C) 35 ∧
      ∀ B, Sends (fun _ => false) ((labelled C E make).run B) C.blocks := by
  refine ⟨⟨⟨_, labelled_reads C E make⟩, fun _ _ _ _ _ => ⟨by simp, Nat.zero_le _⟩, fun x s h f => marking_step C E make _ 1 0 35
    (fun _ => le_rfl) (fun _ => Lock.calls_none (r := fun y => call (Sum.inl y)) (fun _ => calls_call _ le_rfl) _) x h s
    (fun s _ => Few C s) ⟨le_rfl, fun s' _ a b _ => by unfold Few; rwa [a, b]⟩ fun n room => ⟨by omega, fun s' _ a b _ =>
      ⟨b.trans ((add_le_add_left f.1 _).trans_eq (by rw [a]; push_cast; ring)), a ▸ room⟩⟩,
    fun o s _ => (marking_use C E make _ 1 (fun _ => le_rfl) s.1).forges s.1.1.pk o s.2⟩, fun B =>
    (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (labelled_reads C E make)).1).2.1 B _ ?_⟩
  refine Lock.own_of (labelled C E make) _ _ (fun s => C.blocks - s.2.1.blocks.length) _ (fun _ _ _ _ _ => le_rfl)
    (fun x s k hx l => marking_step C E make _ 0 (1 * 1) k (fun _ => le_rfl) (fun K => calls_via (few K) fun _ => calls_one _)
      x hx s (fun s j => C.blocks - s.2.1.blocks.length ≤ j) ⟨Nat.zero_le _, fun s' _ a _ i => by rw [a]; omega⟩
      fun n room => ⟨by omega, fun s' _ a _ i => by rw [a]; omega⟩)
    (fun o s k => Law.calls_mono ((marking_use C E make _ 0 (fun _ => le_rfl) s.1).forges s.1.1.pk o s.2) (Nat.zero_le _)) B
theorem profiles : Profiles := fun C E => by
  have out (z : Inner) : Calls (Sum.elim (fun _ => true) fun _ => true) (outer z) 1 := by
    rcases z with (_ | _) | _ <;> exact calls_one _
  have a := locking_counts C E (Sum.elim Call.isOracle fun _ => true) 1 0 6 (fun _ => le_rfl) (fun x h => by simp [h]) le_rfl
  have b := locking_counts C E (onBelow (!Call.isOracle ·)) 0 1 1 (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) le_rfl
  refine ⟨core_shaped E, inner_shaped, tabled_shaped C E _ fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩,
    tabled_shaped C E _ fun _ => ⟨le_rfl, fun _ _ _ => trivial⟩, labelled_shaped C E _ fun _ => calls_one _,
    ⟨⟨⟨fun set => answering (reading (fun z => call (Sum.inl (Call.oracle (S := setup C E) z))) set), fun s x h => ?_,
      fun T x k h => ?_⟩, fun _ k _ => start_small C k, fun x s hx i => Sign.Counts.hosting (code := locking C E) (key := (·.pk))
      (Inv := Small C) a x hx s (leaves_mono (serve_grows (locking_writes C E s.1) ..) fun r g => g.small i),
      fun o s _ => (a s.1).forges s.1.pk o s.2⟩, ⟨fun _ _ _ => trivial, fun x s hx _ => Sign.Counts.hosting (code := locking C E)
      (key := (·.pk)) (Inv := fun _ => True) b x hx s (leaves_true _), fun o s _ => (b s.1).forges s.1.pk o s.2⟩,
      fun x y => Law.calls_map.2 (calls_each (n := 1) fun j => Law.calls_map.2 ?_)⟩,
    simulating_shaped C E _ _ (fun z _ => weigh_side (V := Sign.Inner.Ans) z le_rfl) (fun _ => calls_one _) fun o s =>
      (simulated_counts (C := C) (d := 1) (fun z => calls_one (R := Two Nothing Sign.Inner.Ans) (Sum.inr z)) le_rfl s.1).forges s.1.pk o s.2,
    simulating_shaped C E _ _ (fun z k => ?_) out fun o s => ?_⟩
  · rcases x with z | x | x <;> try cases h
    exact Functor.map_map ..
  · rcases x with z | x | x <;> try cases h
    exact weigh_reading T (fun z => weigh_below (x := Call.oracle (S := setup C E) z) rfl le_rfl) z
  · beta_reduce; cases x.1 (take 48 (y j)); exacts [calls_one _, trivial]
  · rcases z with (_ | _) | _
    exacts [⟨rfl, le_max_left .., fun _ => trivial⟩, ⟨le_max_right .., fun _ => trivial⟩, ⟨le_max_right .., fun _ => trivial⟩]
  · cases o
    exacts [trivial, Law.calls_map.2 (calls_le (m := 1) (Sign.Boxed.calls_digest (calls_read _ out) _)
      (fun _ => calls_add (m := 0) (calls_read _ out _) fun _ => trivial) (by omega))]
end Graupel.Proof.Two.Sign
