import MoulinMajority.Adaptive.Counted.Proof.TablesBase
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyStub
/-! # The messages of a party along a transcript -/
open Common Cost Moulin
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
namespace MoulinMajority.Adaptive.Code.Pads
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {γ : Type}

/-- Replies as the events of a run. -/
def replies (l : List (Got G)) : List (Event G Empty) := l.map fun r => .reply r.1 r.2
theorem play_replies : ∀ (l : List (Got G)) (p : PreCommit G γ), (play (fun x _ => x.elim) (replies l) p).1 = p.after l
  | [], p => by cases p <;> rfl
  | r :: l, .send _ f => play_replies l (f r.1 r.2)
  | _ :: _, .done _ => rfl | _ :: _, .fail => rfl | _ :: _, .ask x _ => x.elim
/-- The message that is in flight. -/
def spoken : PreCommit G γ → Option (Outgoing G (PartyState G)) | .send s _ => some s | _ => none
theorem sent_at : ∀ (l : List (Got G)) (p : PreCommit G γ) (n : ℕ), (p.sent l)[n]? = if n ≤ l.length then spoken (p.after (l.take n)) else none
  | _, .ask x _, _ => x.elim
  | [], .done _, _ | [], .fail, _ | [], .send .., 0 | [], .send .., _ + 1 | _ :: _, .send .., 0 => by simp [PartySteps.sent, PartySteps.after, spoken]
  | _ :: _, .done _, n | _ :: _, .fail, n => by cases n <;> simp [PartySteps.sent, PartySteps.after, spoken]
  | r :: l, .send _ f, n + 1 => by simpa [PartySteps.sent, PartySteps.after] using sent_at l (f r.1 r.2) n
theorem gots_made : Made 100 fun c => ∀ (G : Setup) E β (d : Transcript G) w, digest β d w →
    Ev E w (replies d.gots) (events β never) c (2 ^ 12) :=
  ⟨_, fun G E β d w h => ((Ev.revMap (f := fun r => Event.reply r r.list) (s := event β never)
    (((ev_id h).place 1 (r' := many (common β) 44) fun _ u => u.2.1)) fun z => (ev_pair (ev_snd z.ok)
      (have := ev_snd (E := E) (v := w) z.ok; (inferInstance : Ev E _ z.a.list _ _ _))).tag 0 fun _ p => ⟨rfl, p⟩).as
    fun _ p => by simpa [replies, Transcript.gots, Function.comp_def] using p.le (k' := 64) (p.1.trans (by decide))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem sum_made : Made 100 fun c => ∀ (G : Setup) E β t o (r : Cost.Rep (PrepResult G)) (y : PreCommit G (PrepResult G) × List (Event G Empty)) w,
    front β t o never never r y w → Ev E w ((spoken y.1).elim {} (·.body o)).sum vals c 30 := by
  apply Exists.intro; refine ⟨fun G E β t o r ⟨p, l⟩ w h => ?_, ?_⟩
  · have A (i : ℕ) (e : w.fst.fst = num i) (l : i < 4) {x : Vals} (g : i = 2 → vals x w.fst.snd.fst.fst) (g' : ¬ i = 2 → x = 0) :=
      have : Ev E w i (sized 3) (.comp .fst .fst) 3 := ⟨_, _, rfl, ⟨e, e ▸ size_le_of_lt (d := 2) l⟩, le_rfl⟩
      ((inferInstance : Ev E w (i = 2) (sized 2) _ _).branch (e := x) (r := vals) (fun _ => test_zero)
        (fun q => Early.ev_at' (.comp .fst (.comp .fst (.comp .snd .fst))) 7 (g q)) fun q => g' q ▸ ev_vals0).le (n := 30) (by decide +kernel)
    cases p with
    | done => exact A 0 h.2.1 (by omega) (by omega) fun _ => rfl
    | fail => exact A 1 h.2 (by omega) (by omega) fun _ => rfl
    | ask x => exact x.elim
    | send => obtain ⟨-, e, _, _, _, e', ⟨_, _, _, _, _, _, rfl, g, -⟩, -⟩ := h; exact A 2 e (by omega) (fun _ => e' ▸ g) (by omega)
  · exact Sized.out.trans (by decide +kernel)
/-- The sum in message n of party i, on the streams T. -/
theorem speech_made (H : Holds k) : Part k (2 ^ 24 + 2 ^ 15) (100 * 2 ^ 42) (2 ^ 9 + 2 ^ 4)
    (fun t => Cost.both (Cost.both (streams t) (Cost.both (dithsAt t) seat)) (sized (α := Fin 32) (wd 32))) (fun _ => vals)
    (fun _ _ d x => x.1.2.2 ∈ seats d.task) fun D _ S d x => (Patch.speech D S d x.1.1 x.1.2.1 x.1.2.2 x.2).sum := by
  unfold Holds at H
  apply Exists.intro; refine ⟨fun E β π _ D j S d w ⟨⟨T, e, i⟩, n⟩ u g h p => ?_, ?_⟩
  · have := g.readSaid
    have d₀ : Ev E (pair w u) d (digest β) _ _ := inferInstance
    have L := d₀.comp (gots_made.spec G E β d)
    have N : Ev E (pair w u) n.val (sized (wd 32)) _ _ := Early.ev_at' (.comp .snd .snd) 3 h.2
    have M : Ev E (pair w u) (n.val - 1) _ _ _ := inferInstance
    have O := Part.ev (E := E) H g (Early.ev_at' (v := pair w u) .fst 1 rfl) (Early.ev_at' (.comp .fst .snd) 3 h.1) p
    have A := use2 (ev_three (inferInstance : Ev E _ d.task task _ _) (Early.ev_at' (.comp .snd (.comp .snd (.comp .fst .snd))) 7 h.1.2.2) O)
      (L.firsts M (by decide) (by omega)) fun _ y ⟨a, _, b, e₁, p₁, ⟨e₂, _⟩, p₃⟩ q => e₁ ▸ e₂ ▸
        (((memberAt_made k).spec E β π _ i _ a b p₁ p p₃).out _ y q).comp (sum_made.spec G E β _ _ _ _)
    refine ((inferInstance : Ev E _ (n.val - 1 ≤ (replies d.gots).length) _ _ _).branch (fun _ => test_zero) (fun l => A.as fun _ q => ?_)
      fun l => ev_vals0.as fun _ q => ?_).le (Lin.le π (by decide +kernel))
    all_goals rw [replies, List.length_map] at l; simp only [Patch.speech]; rw [sent_at]
    · rwa [if_pos l, ← play_replies, replies, List.map_take]
    · rwa [if_neg l]
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Pads
