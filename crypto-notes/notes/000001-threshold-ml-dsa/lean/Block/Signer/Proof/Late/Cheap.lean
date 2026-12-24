import Block.Signer.Proof.Late.Keeps
/-! # The solvers for late approval are cheap, and lead to the standard's game -/
noncomputable section
set_option linter.unusedSectionVars false
namespace BlockSigner.Late
open Moulin Moulin.IdealSigner
open Common Classical Function
open Common.Hop (spends_of leaves_bind calls_add)
variable [S : Setting]

theorem light {β : Type} [Nonempty β] (last : Last β) (h : ∀ c o i u, Law.Calls c (last o i u) 64) :
    Hop.Reduction (lateReduction S.D S.R S.C last) Call.isOracle (fun _ => true) (lateReduction S.D S.R S.C last).run (fun u => (u.1, u.2.1.2))
      (fun d => {x | d.2 x ≠ none}.encard ≤ (16 * S.C.attempts : ℕ)) reading [Out, Mat, Weights] 1 64 1 := by
  refine Hop.reduces_layer _ _ _ _ _ _ _ _ _ (lateReduction S.D S.R S.C last) _ _ _ _ reading _ (max · 1) (fun u => Sound u.1.1 u.2.1) 64 1
    ⟨?host, ?weigh⟩ ⟨fun i => spends_of (fun _ _ => trivial) fun _ => sound_empty .., fun x u _ hu => spends_of
      (Shared.Gauss.Core.calls_map _ (Law.calls_mono (Second.calls_simulate _ _ _ x _) (by omega)))
      (leaves_bind (Second.sound _ _ x _ hu) fun _ h => h), fun o u _ => h _ _ _ _⟩
    (fun u hu => hu.few.trans (by exact_mod_cast Nat.mul_le_mul_left 16 hu.cap)) ⟨?flat, fun z => by cases z <;> simp [lateReduction]⟩
    (Hop.small_of_kinds [Out, Mat, Weights] (by simp only [List.forall_mem_cons]; exact ⟨inferInstance, inferInstance, inferInstance, nofun⟩) ?small)
    (Hop.small_const Out) (.inr (.inr ⟨?forwards, le_rfl⟩))
  case host =>
    rintro u ((y | r | ⟨s, d⟩) | _ | _ | _ | _ | _ | _ | _ | _ | _) hx <;> (try cases hx) <;> obtain ⟨⟨i, sd⟩, ⟨σ, T⟩, D⟩ := (u : Kept)
    · simp only [lateReduction, simulateLate, BlockSigner.simulate, reading, Functor.map_map]; rfl
    · simp only [lateReduction, simulateLate, BlockSigner.simulate, reading]; split_ifs <;> rfl
    · rfl
  case weigh =>
    rintro ⟨d, T⟩ ((y | r | ⟨s, w⟩) | _ | _ | _ | _ | _ | _ | _ | _ | _) k hx <;> try cases hx
    · simp only [reading, Table.read]; cases T y; exacts [⟨rfl, le_max_left .., fun _ => trivial⟩, trivial]
    · simp only [reading]; split_ifs; exacts [trivial, ⟨by omega, fun _ => trivial⟩]
    · exact ⟨by omega, fun _ => trivial⟩
  case flat => rintro (_ | _ | _) <;> exact ⟨inferInstanceAs (Fintype (_ → _)), inferInstanceAs (Nonempty (_ → _)), rfl⟩
  case small => rintro ((_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _) hx <;> (try cases hx) <;> simp
  case forwards =>
    rintro ((y | r | ⟨s, d⟩) | _ | _ | _ | _ | _ | _ | _ | _ | _) u hx <;> (try cases hx) <;> obtain ⟨⟨i, sd⟩, ⟨σ, T⟩, D⟩ := (u : Kept)
    · simp only [lateReduction, simulateLate, BlockSigner.simulate, Table.read]; cases T y; exacts [.inr ⟨.inl y, rfl, rfl, rfl⟩, .inl ⟨_, rfl⟩]
    · simp only [lateReduction, simulateLate, BlockSigner.simulate]; split_ifs; exacts [.inl ⟨_, rfl⟩, .inr ⟨.inr (.expandA r), rfl, rfl, rfl⟩]
    · exact .inr ⟨.inr (.weights s d), rfl, rfl, rfl⟩
omit S in
theorem cheap : Cheap := fun D R C => by
  letI S : Setting := ⟨D, R, C⟩
  obtain ⟨a, b, c, d⟩ := lasts_short
  have e c o i u : Law.Calls c (lastUnwritten o i u) 64 := Law.calls_mono (calls_unwritten c o i u) (by omega)
  exact ⟨⟨BlockSigner.light _ a, light _ a⟩, ⟨BlockSigner.light _ b, light _ b⟩, ⟨BlockSigner.light _ c, light _ c⟩,
    ⟨BlockSigner.light _ e, light _ e⟩, BlockSigner.light _ d, light _ d⟩
end BlockSigner.Late
