import Common.Tools.Challenge
import Graupel.Witness.RunStep
/-! # Graupel: the forger with unbounded time -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} {F : Primitives E} {T N n : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {pk : PK} {msg : Bytes}
  {pub : Table} {cmd : Party → ℕ → Command types → Prop} {w : Log (scheme F T N)}

/-! ## The signature is valid -/
theorem high_zero {r : Fq} (h : r.valMinAbs.natAbs ≤ 245000) : useHint false r = 0 := by
  have lt : r.val < 8380417 := ZMod.val_lt r
  have e : (decompose r).1 = 0 := by
    rw [ZMod.valMinAbs_def_pos] at h
    simp only [decompose_form, modpm, q] at h ⊢
    split_ifs at h ⊢ <;> first | rfl | omega
  simp [useHint_form, e]
variable (g T N pk msg) in
def forged : Forgery types :=
  let ct := take 48 (g (.H (digestOf g pk msg ++ w1Encode 0)))
  ⟨⟨pk, committee T N⟩, msg, ⟨ct, scale (sampleInBall (g (.H ct))) (epsilon (Opens pk)), fun _ => false⟩⟩
theorem plays_breaker (w : Conf F T N) : Plays g (breaker F T N pk msg) w fun y => y.1 = forged T N g pk msg ∧ y.2 = w :=
  have first : Sure g (digest (fun x => call (Oracle.H x)) pk msg) (· = digestOf g pk msg) := rfl
  plays_asks (P := (· = forged T N g pk msg)) (first.next ((sure_ask _).next ((sure_ask _).next (sure_pure.2 rfl)))) w
theorem sure_verify (σ : Sig) (short : size (centred σ.z) < 524288 - 196) (ct : σ.ct = take 48 (g (.H (digestOf g pk msg ++
    w1Encode fun i => useHint (σ.h i) ((pk.A.app σ.z - scale (sampleInBall (g (.H σ.ct))) fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)) i))))) :
    Sure g (verify (fun x => call (Oracle.H x)) pk msg σ) id := ⟨short, ct⟩
theorem forged_valid (h : ∃ s, Opens pk s) : Sure g (verify (fun x => call (Oracle.H x)) pk msg (forged T N g pk msg).sig) id := by
  have o := epsilon_spec h
  refine sure_verify _ ((size_scale_challenge _ o.1).trans_lt (by decide)) (congrArg (fun v => take 48 (g (.H (digestOf g pk msg ++ w1Encode v))))
    (funext fun i => (high_zero ?_).symm))
  simp only [forged]
  rw [app_scale, ← scale_sub]
  exact size_le_iff.1 (size_scale_challenge _ o.2) i
theorem forged_accepted (h : ∃ s, Opens pk s) :
    Sure g (accepts (fun x => call (Oracle.H x)) 55 pk msg (forged T N g pk msg).sig) id :=
  sure_bind.2 ((forged_valid h).mono fun _ v => sure_pure.2 ⟨v, by simp [forged, weight]⟩)

/-! ## The message is new -/
theorem honest_iff (h : Shape pub C n cmd w) (k c) : (model F T N).Honest w k c ↔ c ∉ C := by
  simp [Model.Honest, Log.Party, scheme, model, ← h.corrupt]
theorem never_agreed (h : Shape pub C n cmd w) (few : #C < T) (no : ∀ i r k new aux, ¬ cmd i r (.reshare k new aux)) {key new} :
    ¬ (model F T N).Agreed w true ⟨key, committee T N⟩ new := fun ⟨aux, enough⟩ => by
  refine (few.trans_le (le_trans enough (card_le_card fun c m => ?_))).false
  rcases (mem_filter.1 m).2 with ⟨i, -, r, s⟩ | bad
  exacts [(no _ _ _ _ _ (h.started _ _ _ s)).elim, not_not.1 ((honest_iff h ..).not.1 bad)]
theorem reach_eq (h : Shape pub C n cmd w) (few : #C < T) (no : ∀ i r k new aux, ¬ cmd i r (.reshare k new aux)) {key k}
    (l : (model F T N).Reach w true ⟨key, committee T N⟩ k) : k = ⟨key, committee T N⟩ := by
  induction l with
  | first => rfl
  | next _ s ih => exact (never_agreed h few no (ih ▸ s)).elim
theorem line_eq (h : Shape pub C n cmd w) (no : ∀ i r k new aux, ¬ cmd i r (.reshare k new aux)) {b k k'}
    (l : (model F T N).Line w b k k') : k' = k := by
  cases l with
  | first => rfl
  | next _ _ _ s => obtain ⟨i, -, r, aux, s, -⟩ := s; exact (no _ _ _ _ _ (h.started _ _ _ s)).elim
/-- The forger wins if each request that was sent has an honest signer that did not get it. -/
theorem sure_wins {w : Conf F T N} (h : Shape pub C n cmd w.log) (few : #C < T) (opens : ∃ s, Opens pub.pk s)
    (no : ∀ i r k new aux, ¬ cmd i r (.reshare k new aux))
    (left : ∀ i run r, cmd i run (.sign r) → ∃ j ∈ r.signers, j ∉ C ∧ ∀ run, ¬ cmd j run (.sign r)) :
    Sure g ((model F T N).unreleased 4 (forged T N g pub.pk msg) w) id := by
  refine sure_map.2 (sure_map.2 ((forged_accepted opens).mono fun _ v => ⟨⟨v, .inl (h.pub ▸ rfl), fun k l => ?_⟩, fun y k l => ?_⟩))
  · rw [reach_eq h few no l]
    exact (card_le_card fun c m => not_not.1 ((honest_iff h ..).not.1 (mem_filter.1 m).2)).trans_lt few
  · rw [line_eq h no l]
    rintro ⟨r, -, enough, all, -⟩
    by_cases some : ∃ i run, cmd i run (.sign r)
    · obtain ⟨i, run, s⟩ := some
      obtain ⟨j, m, good, miss⟩ := left i run r s
      obtain ⟨_, rfl, run, s, -⟩ := all j m ((honest_iff h ..).2 good)
      exact miss run (h.started _ _ _ s)
    · refine (few.trans_le (enough.trans (card_le_card fun c m => ?_))).false
      rcases (mem_filter.1 m).2 with ⟨i, -, run, s, -⟩ | bad
      exacts [(some ⟨i, run, h.started _ _ _ s⟩).elim, not_not.1 ((honest_iff h ..).not.1 bad)]
theorem won : Won := fun _ F T N C msg few =>
  ⟨fun _ => ⟨⟨Nat.le_add_left 1 3, fun _ => ⟨Nat.le_add_left 1 2, fun _ => ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩,
    chance_one _ fun _ => sure_game fun D _ opens => Sure.mono (plays_breaker _) (by
      rintro _ ⟨e, e'⟩; rw [e, e']; exact sure_wins (shape_start D) few opens (fun _ _ _ _ _ => id) nofun)⟩
end Graupel.Control
