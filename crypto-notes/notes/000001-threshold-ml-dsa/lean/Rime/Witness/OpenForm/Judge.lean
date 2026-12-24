import Rime.Witness.OpenForm.Step
open Common Rime.OpenForm.Blame
noncomputable section
namespace Rime.Witness.OpenForm
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
open Rime.Live (fine)
variable {ok tw : Bool} (off : Option Rule) (v : Fin 256)
theorem fx_hash (x : Open.Point two (world ok tw)) : fixed (α := no_index x.Ans) low (OpenForm.Blame.hash x) = PMF.pure (sess x) := rfl
theorem fx_stock (y) : fixed (low (ok := ok) (tw := tw)) (stock y) = PMF.pure fine := rfl
theorem fx_content (S) (c : Asked two) : fixed low (content (grp (ok := ok) (tw := tw) v) S c) =
    PMF.pure ⟨take 64 fine, c.pick, tag 9 0 (bit c.sealed), c.cms, c.sealed⟩ := by
  simp only [content, fx_bind, fx_digest _ _ fx_stock, fx_hash, PMF.pure_bind, fx_pure]; rfl
theorem judge_commit (u salt S b w) : fixed low (judge off (grp (ok := ok) (tw := tw) v) 0 (.commit u salt S) b (.commit w)) =
    PMF.pure (Holds off .handle (tag 4 0 ((w.2.2.1 0).1 2) = u)) := by
  simp only [judge, fx_bind, fx_hash, PMF.pure_bind, fx_pure]; rfl
theorem holds_iff {r} {p q : Prop} (h : p ↔ q) : Holds off r p ↔ Holds off r q := or_congr_right h
theorem audited_ne : ∃ k, k ∈ audited 9 0 := List.exists_mem_of_length_pos (by rw [length_audited]; decide)
theorem judge_reveal (u₀ p₀ c₀ s₀ x₀ y₀ u salt) (sw : Index two → Wrap 2) (a b : Fin 256) (cms sealed o sd sig) :
    fixed low (judge off (grp (ok := ok) (tw := tw) v) 0 (.reveal u₀ p₀ c₀ s₀ x₀ y₀)
      (some ⟨u, salt, S0, some (cm0, sw, listOf a), some ⟨0, cms, sealed, [], []⟩, o⟩) (.reveal (sd, nsOf b, sig))) =
    PMF.pure (Holds off .cm (sd 0 = 0) ∧ Holds off .range (∀ k, (unwrap (sw k)).isSome) ∧
      Holds off .sig (sig = (0, ctxOpen, signed (tag 6 0 v) 1 (tag 9 0 (bit sealed)))) ∧ Holds off .seed (b = a) ∧
      Holds off .nonce (∀ k ∈ audited 9 0, sw k = 0)) := by
  simp only [judge, fx_bind, fx_hash, fx_content, PMF.pure_bind]
  rw [fx_mapM _ _ (fun y => (y.2 0 = b → Holds off .seed (b = a)) ∧ (y.2 0 ≠ b → Holds off .seed (y.2 0 = a)) ∧
    Holds off .nonce (sw y.1 = 0)) _ fun y _ => ?_, PMF.pure_bind, fx_pure]
  · congr 1
    obtain ⟨k₀, h₀⟩ := audited_ne
    have z : (audited 9 0).zip (nsOf b) = (audited 9 0).map fun k => (k, fun _ => b) := by
      rw [nsOf, List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map]; rfl
    refine propext ⟨fun ⟨_, h₁, h₂, h₃, h₄⟩ => ?_, fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · erw [z] at h₄
      simp only [List.map_map, List.mem_map, comp_apply, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h₄
      refine ⟨h₁.imp_right fun e => (tag_inj.1 e).2.2, h₂.imp_right fun e k => by simpa [sess] using e k,
        h₃.imp_right fun ⟨_, e, e'⟩ => by obtain rfl := Option.some.inj e; exact of_decide_eq_true e', (h₄ k₀ h₀).1 trivial, ?_⟩
      by_cases e : off = some .nonce
      · exact .inl e
      · exact .inr fun k hk => ((h₄ k hk).2.2.resolve_left e)
    · rw [nsOf, List.length_map, length_audited]
    · exact h₁.imp_right fun e => tag_inj.2 ⟨rfl, rfl, e⟩
    · exact h₂.imp_right fun e k => by simpa [sess] using e k
    · exact h₃.imp_right fun e => ⟨0, rfl, decide_eq_true e⟩
    · erw [z]
      simp only [List.map_map, List.mem_map, comp_apply, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun k hk => ⟨fun _ => h₄, fun e => (e rfl).elim, h₅.imp_right fun e => e k hk⟩
  · obtain ⟨k, x⟩ := y
    simp only [fx_bind, fx_hash, PMF.pure_bind, fx_pure, place_two, nonce_zero]
    congr 1
    have e₁ : ((sess (ok := ok) (tw := tw) (.ns (grp (ok := ok) (tw := tw) v).gid 0 k x)).1 = (listOf a k).1) ↔ x 0 = a := by
      simp [sess, listOf, tag_inj]
    have e₂ : (∃ y ∈ some (0 : Pair), (encodeHigh (Common.image (grp (ok := ok) (tw := tw) v).A y)).wrap =
        sw k - (sess (ok := ok) (tw := tw) (.cm (grp (ok := ok) (tw := tw) v).gid 0 S0 sd)).2 k) ↔ sw k = 0 := by
      simp only [Option.mem_def, Option.some.injEq, exists_eq_left', Live.Sign.image_zero, enc_zero, wrap_zero, sess,
        Pi.zero_apply, sub_zero]
      exact eq_comm
    refine propext ((and_congr (holds_iff off e₁) (holds_iff off e₂)).trans ?_)
    by_cases h : x 0 = b <;> simp [h]
def Per (a e : Fin 256) (m : Fin 9) : Outcome → Prop
  | .idle => Holds off .idle False
  | .answer z => Holds off .short (short P0 z Live.low)
  | .excuse cs => Holds off .opens (cs 0 = a) ∧ Holds off .floor (P0.Phi ≤ le (xor (upOf (live 9 0 m)) (flo e)))
  | .mark => True
def answers (w : Fin 9 → Outcome) : List (Challenge × Vec 5 ℤ × Vec 6 ℤ) := (List.finRange 9).filterMap fun m =>
  match w m with | .answer z => some (sampleInBall fine, z, Live.low) | _ => none
theorem unwrap_zero : (unwrap (t := 2) 0).getD 0 = 0 := by rw [← wrap_zero, unwrap_wrap (by decide)]; rfl
theorem judge_sign (u₀ sig u salt cm) (a : Fin 256) (cms sealed o w) :
    fixed low (judge off (grp (ok := ok) (tw := tw) v) 0 (.sign u₀ (fun _ => 0) sig)
      (some ⟨u, salt, S0, some (cm, 0, listOf a), some ⟨0, cms, sealed, [], []⟩, o⟩) (.sign w)) =
    PMF.pure ((∀ m, Per off a (bit sealed) m (w m)) ∧ Holds off .sum (sumTest P0 (answers w))) := by
  obtain ⟨x, hx⟩ := fx_picks low stock fx_stock (grp (ok := ok) (tw := tw) v) ⟨take 64 fine, 0, tag 9 0 (bit sealed), cms, sealed⟩
    (∑ _j : Fin 2, 0)
  have hr (z : Vec 5 ℤ) (k : Index two) : centred ((grp (ok := ok) (tw := tw) v).A.app (modq z) -
      scale (sampleInBall fine) (rowImage (grp (ok := ok) (tw := tw) v) 0 S0) -
      decodeHigh ((unwrap ((0 : Index two → Wrap 2) k - (0 : Index two → Wrap 2) k)).getD 0)) = Live.low := by
    rw [row_zero, Pi.zero_apply, sub_zero, unwrap_zero]; exact res_zero _ z
  simp only [judge, fx_bind, fx_content, PMF.pure_bind]
  rw [fx_each _ _ _ (fun _ => (cm0, 0)) fun j => by rw [if_pos (mem_S0 j)]; rfl, PMF.pure_bind]
  erw [hx]
  simp only [PMF.pure_bind, place_two]
  rw [fx_each _ _ _ (fun m => Per off a (bit sealed) m (w m)) fun m => ?_, PMF.pure_bind, fx_pure]
  · refine congrArg (fun l => PMF.pure (_ ∧ Holds off .sum (sumTest P0 l = true))) (List.filterMap_congr fun m _ => ?_)
    cases w m <;> dsimp only
    exact congrArg (fun r => some (_, _, r)) (hr _ _)
  · cases w m with
    | excuse cs =>
      simp only [fx_bind, fx_hash, PMF.pure_bind, fx_pure, Per]
      refine congrArg PMF.pure (propext (and_congr (holds_iff off ?_) ?_))
      · simp only [sess, listOf, tag_inj, true_and]
      · simp only [sess, tag2]
    | answer z =>
      simp only [fx_pure, Per]
      exact congrArg (fun r => PMF.pure (Holds off .short (short P0 z r = true))) (hr z (live 9 0 m))
    | _ => simp only [fx_pure, Per]
end Rime.Witness.OpenForm
