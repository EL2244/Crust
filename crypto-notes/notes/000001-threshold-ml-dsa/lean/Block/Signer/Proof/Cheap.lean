import Block.Signer.Proof.Lattices
import Common.Hops.Proof.Reduction
/-! # The solvers are cheap -/
noncomputable section
namespace BlockSigner
open Common Moulin Classical Function
open IdealSigner (Oracle Run Stage Attempt wide Output ValidKey Fresh Table Code width Instance fixed_digest fixed_verify val_via
  modq_shift okAt muAt fixed_ok fixed_mu pure_le up aside_up Side simLaw real fixed_balls lazy_mul Written write_ne digest_length calls_read
  left random_law rom_pr aside_then lazy_aside pure_true rom_map length_pk Fixed plainH seenH read_at seen_free ok_iff mu_eq fixed_left ok_free
  pkOf Rare rare_of Log Met logs check fixed_check watched mark law_flat)
variable [S : Setting]
set_option linter.unusedSectionVars false
open Common.Hop (spends_of leaves_bind calls_add)

section
variable {β : Type} (last : Output → Instance → State × Table → Code β)
theorem reduction_reads : (reduction S.D S.R S.C last).Reads Call.isOracle (fun _ => true) (fun u => (u.1, u.2.2)) reading (max · 1) := by
  refine ⟨?host, ?weigh⟩
  case host =>
    rintro u ((y | r | ⟨s, d⟩) | _ | _ | _ | _ | _ | _ | _ | _ | _) hx <;> (try cases hx) <;> obtain ⟨⟨i, sd⟩, σ, T⟩ := (u : Held)
    · simp only [reduction, simulate, reading, Functor.map_map]; rfl
    · simp only [reduction, simulate, reading]; split_ifs <;> rfl
    · rfl
  case weigh =>
    rintro ⟨d, T⟩ ((y | r | ⟨s, w⟩) | _ | _ | _ | _ | _ | _ | _ | _ | _) k hx <;> try cases hx
    · simp only [reading, Table.read]; cases T y; exacts [⟨rfl, le_max_left .., fun _ => trivial⟩, trivial]
    · simp only [reading]; split_ifs; exacts [trivial, ⟨by omega, fun _ => trivial⟩]
    · exact ⟨by omega, fun _ => trivial⟩
theorem reduction_steps (h : ∀ c o i u, Law.Calls c (last o i u) 64) :
    (reduction S.D S.R S.C last).Steps Call.isOracle (Sum.elim (fun _ => true) fun _ => true) (fun u => Sound u.1.1 u.2) 64 :=
  ⟨fun i => spends_of (fun _ _ => trivial) fun _ => sound_empty .., fun x u _ hu => spends_of
    (Shared.Gauss.Core.calls_map _ (Law.calls_mono (calls_simulate _ _ _ x _) (by omega))) (leaves_bind (sound _ _ x _ hu) fun _ h => h),
    fun o u _ => h _ _ _ _⟩
theorem Sound.fits {i u} (h : Sound i u) : {x | u.2 x ≠ none}.encard ≤ (16 * S.C.attempts : ℕ) :=
  h.few.trans (by exact_mod_cast Nat.mul_le_mul_left 16 h.cap)
theorem small_calls : Hop.Small Call.isOracle Call.Reply := by
  refine Hop.small_of_kinds [Out, Mat, Weights]
    (by simp only [List.forall_mem_cons]; exact ⟨inferInstance, inferInstance, inferInstance, nofun⟩) ?_
  rintro ((_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _) hx <;> (try cases hx) <;> simp
theorem light [Nonempty β] (h : ∀ c o i u, Law.Calls c (last o i u) 64) :
    Hop.Reduction (reduction S.D S.R S.C last) Call.isOracle (fun _ => true) (reduction S.D S.R S.C last).run (fun u => (u.1, u.2.2))
      (fun d => {x | d.2 x ≠ none}.encard ≤ (16 * S.C.attempts : ℕ)) reading [Out, Mat, Weights] 1 64 1 := by
  refine Hop.reduces_layer _ _ _ _ _ _ _ _ _ (reduction S.D S.R S.C last) _ _ _ _ reading _ (max · 1) _ 64 1 (reduction_reads last)
    (reduction_steps last h) (fun _ => Sound.fits) ⟨law_flat, fun z => by cases z <;> simp [reduction]⟩ small_calls
    (Hop.small_const Out) (.inr (.inr ⟨?forwards, le_rfl⟩))
  case forwards =>
    rintro ((y | r | ⟨s, d⟩) | _ | _ | _ | _ | _ | _ | _ | _ | _) u hx <;> (try cases hx) <;> obtain ⟨⟨i, sd⟩, σ, T⟩ := (u : Held)
    · simp only [reduction, simulate, Table.read]; cases T y; exacts [.inr ⟨.inl y, rfl, rfl, rfl⟩, .inl ⟨_, rfl⟩]
    · simp only [reduction, simulate]; split_ifs; exacts [.inl ⟨_, rfl⟩, .inr ⟨.inr (.expandA r), rfl, rfl, rfl⟩]
    · exact .inr ⟨.inr (.weights s d), rfl, rfl, rfl⟩
end
theorem lasts_short : (∀ c o i u, Law.Calls c (lastForgery o i u) 64) ∧ (∀ c o i u, Law.Calls c (lastKey o i u) 64) ∧
    (∀ c o i u, Law.Calls c (lastVerdict o i u) 64) ∧ ∀ c o i u, Law.Calls c (lastTarget o i u) 64 := by
  refine ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun c o i u => ?_, fun c o i u => ?_⟩
  · refine Shared.Gauss.Core.calls_map _ ?_
    unfold wins; split
    · trivial
    refine calls_add (n := 6) (m := 58) ?_ fun _ => trivial
    cases o.forgery with
    | none => trivial
    | some f =>
      exact calls_add (n := 4) (m := 2) (calls_add (m := 0) (calls_add (n := 3) (m := 1) (Shared.Gauss.Core.calls_recompute (calls_read c _) ..)
        fun _ => calls_add (m := 0) (calls_read ..) fun _ => trivial) fun _ => trivial) fun _ =>
        calls_add (m := 0) (Moulin.Proof.Chain.calls_digest (calls_read c _) ..) fun _ => trivial
  · unfold lastTarget; split
    exacts [Shared.Gauss.Core.calls_map _ (Law.calls_mono (Shared.Gauss.Core.calls_recompute (calls_read c _) ..) (by omega)), trivial]
end BlockSigner
