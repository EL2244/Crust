import Graupel.Witness.Resharing.Named
import Graupel.Witness.Strong.Release.Honest
/-! # Graupel: the last round of a lucky honest run with the record, for a sharing under any name -/
noncomputable section
namespace Graupel.Control.Trace
open Classical Finset Function Common Common.Threshold Graupel.Live Graupel.Proof
open Graupel.Release (padInputs)
open Graupel.Release.Marks.Up (spot)
open Graupel.OneMore.Up (Fine)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {g : (z : Oracle) → z.Ans} {t : Task} {I : Finset Attempt} {msg : Bytes} {hd : Digest}
  {κ : Keys} {a₀ : Fin (T - 1) → RQ} {K : Party × Party → Key} {r : Record} {w : Conf F T N} {view kept l}
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood
/-- All signers send their last message and note the lucky attempt, and the candidate is valid at the point of the pick. -/
theorem noted_last (h : Told F T N g (C := ∅) (dealtBy (named F hd) T N κ a₀ K) t I msg r w view kept)
    (held : Kept' (dealtBy (named F hd) T N κ a₀ K) w) (few : #(∅ : Finset Party) < T) (most : N ≤ 128) (many : T ≤ #t.signers)
    (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ (∅ : Finset Party)) (exact : Two.Up.Setup.Exact (setup E T N ∅) κ.below) (alike : E.Alike)
    (key : κ.table.t = _root_.Common.image κ.table.A κ.s) {a} (luck : Lucky F g κ t r w a) :
    Noted g (lastRound F T N κ.table.pk t r) w l fun z => w.log.events ⊆ z.2.1.log.events ∧ (r.values a).isSome ∧
      (∀ j ∈ t.signers, ∃ y, Event.step (S := scheme F T N) j 1 (.inr (Input.values r.values)) (Output.responseShares y) [] ∈ z.2.1.log.events) ∧
      (∃ c : Context × Context, c.1.attempt = a ∧ ∀ j ∈ t.signers, (j, 1, c) ∈ z.2.2) ∧ ∃ y ∈ r.picks a, ∃ s ∈ z.1 a,
        Fine (fun y => g (.H y)) κ.table.pk msg s ∧
          spot g κ.table.pk msg s = digestOf g κ.table.pk msg ++ w1Encode (highPart κ.table.A y.1 y.2.1) := by
  obtain ⟨y, pick, v', value, k, α, view', live, acc, quiet, fits⟩ := luck
  replace pick : r.picks a = some y := pick
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  have told j (m : j ∈ t.signers) : view' = view ∧ kept j a = some (k j) := by
    obtain ⟨l, run, e⟩ := (live j m).2
    obtain ⟨-, -, ev, el⟩ := Run.told.inj (run.symm.trans (h.run j m))
    rw [el] at e
    dsimp only at e
    rw [pick] at e
    refine ⟨ev, ?_⟩
    cases u : kept j a with
    | none => rw [u] at e; cases e
    | some v => rw [u] at e; exact congrArg some (congrArg Prod.fst (Option.some.inj e))
  obtain rfl := (told j₀ m₀).1
  obtain ⟨formed, p, found, values⟩ := h.scene' (v' := v') (α := α) many good pick fun j m => ⟨(told j m).2, (live j m).1⟩
  have passes : E.passes (E.eval κ.table α) := by
    obtain ⟨b, u, ok, -, made, -⟩ := h.made a (by_contra fun n => by rw [h.out a n] at pick; cases pick)
    have : b = E.eval κ.table α := (congrArg Kept.block (Option.some.inj ((made j₀ m₀).symm.trans (told j₀ m₀).2))).trans (live j₀ m₀).1
    exact this ▸ ok
  have sound : (sceneOf F g κ t r w a y v' k α view').Sound T N ∅ := ⟨few, most, exact, passes, (offsetOf_spec found).1, alike⟩
  have right : v' = (sceneOf F g κ t r w a y v' k α view').value :=
    (Option.some.inj (value.symm.trans (values alike.value))).trans (value_decodes (F := named F hd) formed sound quiet :)
  have block j (m : j ∈ t.signers) : (k j).block = E.eval κ.table α := (live j m).1
  have full j (m : j ∈ t.signers) : On (fun a => ((kept j a).bind fun k => (r.picks a).map (k, ·.2.2)).isSome) r.values := fun b => by
    rw [h.values b]
    by_cases n : b ∈ I
    · obtain ⟨_, _, -, -, made, -⟩ := h.made b n
      dsimp only
      rw [made j m]; cases r.picks b <;> simp
    · simp [h.out b n]
  obtain ⟨cmd, sh⟩ := h.shape
  have room : T ≤ N := many.trans ((card_le_card_of_injOn (t := range N) (·.val) (fun j m => mem_coe.2 (mem_range.2 (good j m).1))
    fun _ _ _ _ e => Fin.ext e).trans_eq (card_range N))
  have marks := round_once (g := g) (l := l) (D := dealtBy (named F hd) T N κ a₀ K) (k := fun j => (k j, y.2.2)) value _ t.signers.nodup_toList held
    (fun j m u => (good j (mem_toList.1 m)).2 ((sh.corrupt j).1 u))
    (by have := sh.short; have : t.signers.toList.length ≤ 128 := by simpa using card_le_univ t.signers
        omega) (fun j m => ⟨h.run j (mem_toList.1 m), h.alive j (mem_toList.1 m), full j (mem_toList.1 m),
      by simp [(told j (mem_toList.1 m)).2, pick]⟩) fun w' held' j m => by
    have sum := Release.phase_sum (state := w'.state) (c := a₀) (ok := κ.ok) (by omega) many fun i _ => (held' i).secrets ▸ ⟨rfl, rfl⟩
    obtain ⟨one, two⟩ := exact.const α a.position y.2.2.2 j passes (offsetOf_spec found).1
    unfold Release.Opens Release.plaintext
    rw [sum, sum, block j (mem_toList.1 m)]
    refine (Release.reads_both (S := setup E T N ∅) (κ := κ.below) (Two.Actual.fits _ _ _ E.host T N ∅ room most few).unit one (two _)).2
      ⟨right, ?_⟩
    rw [right]; exact acc
  unfold lastRound
  refine Noted.bind (Sure.and ((round_message sh (by omega) (fun j m => (good j m).2) fun j m =>
    ⟨_, rfl, step_responses (h.run j m) (h.alive j m) (full j m)⟩).lift held) marks) ?_
  rintro ⟨z, w', l'⟩ ⟨⟨⟨-, yes, -, grows⟩, held', -⟩, -, got⟩
  refine Sure.mono ((plays_asks (sure_each_eq (v := fun b => (r.picks b).map fun c =>
    combined g κ.table.pk t.signers r.rid b c fun j => (responsesIn (z j) b).getD 0) fun b => ?_) w').lift held') ?_
  · cases r.picks b
    exacts [rfl, Sure.image (sure_combine ..)]
  rintro ⟨σ, _, l''⟩ ⟨⟨rfl, rfl⟩, -, sub⟩
  dsimp only at yes grows got sub ⊢
  have sent j (m : j ∈ t.signers) : let s := sceneOf F g κ t r w a y v' k α view'; let x := (responsesIn (z j) a).getD 0
      x.1 = s.lockShare F j ∧ x.2 = s.responseShare F j + g (.zMask s.rid s.a j (s.unlock F j)) := by
    obtain ⟨_, e', e, -⟩ := yes j m
    have table : ((sceneOf F g κ t r w a y v' k α view').p j).table = κ.table := by rw [p j m]; rfl
    have id : ((sceneOf F g κ t r w a y v' k α view').p j).id = j := by rw [p j m]; rfl
    have := responseOf_eq (F := F) (g := g) (ct := y.2.2.1) table id (live j m).1 alike rfl
    rw [show z j = _ from e', show _ = _ from e]
    dsimp only [responsesIn]
    rw [(told j m).2, pick, show r.values a = some v' from value]
    exact this
  have ok := fine_of w (scene_accepted (F := named F hd) (shares := fun j => (responsesIn (z j) a).getD 0) formed sound key right acc quiet fits found sent)
  have same := scene_high (F := named F hd) (shares := fun j => (responsesIn (z j) a).getD 0) formed sound key right acc quiet fits found sent
  refine ⟨grows, Option.isSome_of_mem value, fun j m => ?_, ⟨padInputs F ((dealtBy (named F hd) T N κ a₀ K).state E T N j₀).secrets
    (F.hash (.values view' r.values)) a (k j₀, y.2.2) v', rfl, fun j m => sub ?_⟩, y, pick, _, ?_, ok, same⟩
  · obtain ⟨o, -, e, ev⟩ := yes j m
    rw [show o = _ from e] at ev
    exact ⟨_, ev⟩
  · have := got j (mem_toList.2 m)
    simpa only [padInputs, Evaluator.lockInput, alike.value, alike.reject, alike.switch, Dealt.state, block j m, block j₀ m₀] using this
  · rw [pick, Option.map_some]
    exact Option.mem_some_self _
end Graupel.Control.Trace
