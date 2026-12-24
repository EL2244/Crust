-- Counterpart under static corruption: `MoulinMajority.Proof.Invariants.Grow`.
import MoulinMajority.Adaptive.Static.Proof.Invariants.Defs
import MoulinMajority.Adaptive.Static.Proof.Invariants.ReplyLemmas
import MoulinMajority.Adaptive.Static.Proof.Invariants.ReplyTakes
import MoulinMajority.Adaptive.Static.Proof.Invariants.Set
open Common MoulinMajority.Adaptive.Packed
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games
variable {G : Setup} {ρ : Task G → Plan} {w w' : World G} {c : ℕ} {a b : PrepRun G}

theorem grows_set (ha : w.runs[c]? = some a) (hr : w'.runs = w.runs.set c b) (ht : w.tables <:+ w'.tables)
    (htg : w.tags <:+ w'.tags) (hp : w.committed <+: w'.committed)
    (hb : b.party = a.party ∧ b.transcript.task = a.transcript.task ∧ a.transcript.past <:+ b.transcript.past ∧ a.log <:+ b.log ∧
      (a.transcript.past ≠ [] → b.own.1.named = a.own.1.named) ∧
      (2 ≤ a.transcript.past.length → (a.transcript.task.slots = 0 → b.own.1.received = a.own.1.received) ∧ b.own.2 = a.own.2) ∧
      (a.result.isSome → b.result = a.result) ∧ (a.wait = none → b = a))
    (hh : a.transcript.task.slots ≠ 0 → ∀ d j x, x < place a.transcript.task d (a.transcript.past.length + 1) ∨ place a.transcript.task d 11 ≤ x →
      b.own.1.received d j x = a.own.1.received d j x) : w.Grows w' := by
  have hlt := (List.getElem?_eq_some_iff.1 ha).1
  refine ⟨ht, htg, hp, fun c' x hx => ?_, fun c' x z hx hz => ?_⟩
  swap
  · by_cases e : c' = c
    · subst e; rw [ha] at hx; cases hx
      rw [hr, List.getElem?_set_self hlt] at hz; cases hz; exact hh
    · rw [hr, List.getElem?_set_ne (Ne.symm e), hx] at hz; cases hz; exact fun _ _ _ _ _ => rfl
  by_cases e : c' = c
  · subst e; rw [ha] at hx; cases hx
    exact ⟨b, by rw [hr]; exact List.getElem?_set_self hlt, hb⟩
  · exact ⟨x, by rw [hr, List.getElem?_set_ne (Ne.symm e)]; exact hx, rfl, rfl, List.suffix_refl _, List.suffix_refl _,
      fun _ => rfl, fun _ => ⟨fun _ => rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩

theorem grows_quiet (ha : w.runs[c]? = some a) : w.Grows { w with runs := w.runs.set c { a with wait := none } } :=
  grows_set ha rfl (List.suffix_refl _) (List.suffix_refl _) (List.prefix_refl _)
    ⟨rfl, rfl, List.suffix_refl _, List.suffix_refl _, fun _ => rfl, fun _ => ⟨fun _ => rfl, rfl⟩, fun _ => rfl,
      fun h => by cases a; simp_all⟩ fun _ _ _ _ _ => rfl

theorem grows_begun {j : Party G} {t : Task G} : w.Grows (w.begun ρ j t) := by
  refine ⟨List.suffix_refl _, List.suffix_refl _, List.prefix_refl _, fun c' x hx => ⟨x, ?_, rfl, rfl, List.suffix_refl _,
    List.suffix_refl _, fun _ => rfl, fun _ => ⟨fun _ => rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩, fun c' x z hx hz _ _ _ _ _ => ?_⟩
  · show (w.runs ++ _)[c']? = some x
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1]; exact hx
  · change (w.runs ++ _)[c']? = some z at hz
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1, hx] at hz; cases hz; rfl

theorem grows_next (hw : w.Sane ρ) {r : Broadcast G} {p : Private G} {q : PreCommit G (PrepResult G)} (T : Takes ρ w c a r p q)
    {W1 : World G} (e1 : W1.runs = w.runs) (e2 : W1.tags = w.tags) (e3 : W1.committed = w.committed) (hT : TablesGrow w W1)
    {v : ℕ → Pair} (hv : ¬ Draws a → v = a.own.2) (μ : Mode G Id) : w.Grows (W1.settle μ c (heard a r p v) q).2 := by
  obtain ⟨sf1, sf2, sf3, sf4⟩ := settle_form μ (W := W1) (c := c) (b := heard a r p v) q
  obtain ⟨fs, fd, fo⟩ := finish_fields W1 (heard a r p v) q
  have f := hw.runs c a T.get
  obtain ⟨s, k, bd, hk, h0, hl, hq, hc⟩ := T.step
  have hpre : w.committed <+: (W1.settle μ c (heard a r p v) q).2.committed := by
    rcases sf4 with ⟨hp, -⟩ | ⟨κ, I, v', -, -, -, hp⟩
    · rw [hp, e3]
    · rw [hp, e3]; exact List.prefix_append _ _
  refine grows_set T.get (by rw [sf1, e1]) (by rw [sf2]; exact hT.suffix) (by rw [sf3, e2]; exact List.suffix_append _ _)
    hpre ⟨fs, by rw [fd]; rfl,
      by rw [fd]; exact List.suffix_cons _ _, ?_, fun hp => ?_, fun h2 => ?_, fun hk' => ?_, fun hw' => by rw [hk] at hw'; cases hw'⟩
    fun h0 d j x hx => by rw [fo]; exact hands_keep h0 hx _ _ _
  · cases q with
    | send s' k' => exact List.suffix_cons _ _
    | _ => exact List.suffix_refl _
  · rw [fo]; simp only [heard, if_neg (fun e => hp (List.length_eq_zero_iff.1 e))]
  · have hv' : v = a.own.2 := hv (fun hd' => by unfold Draws at hd'; omega)
    rw [fo]
    exact ⟨fun h0 => by simp only [heard, Task.hands_plain h0, if_neg (show a.transcript.past.length ≠ 1 by omega)], hv'⟩
  · rcases e : a.result with _ | κ
    · rw [e] at hk'; simp at hk'
    · have := (f.kept κ).1 e; rw [h0] at this; cases this
theorem grows_move (hG : G.Ok) (hρ : Fitting ρ) (hw : w.Sane ρ) {x : Move G} {y : x.Reply × World G} (h : Moves ρ w x y) :
    w.Grows y.2 := by
  obtain ⟨μ, rfl⟩ := h
  cases x with
  | start j t =>
    rw [answer_start]
    show w.Grows (if w.Starts j t (μ.takes t j) then ((.sent {}, w.begun ρ j t) : Response G × World G) else (.quiet, w)).2
    split_ifs
    · exact grows_begun
    · exact .refl w
  | abort c =>
    rw [answer_stop]
    rcases ha : w.runs[c]? with _ | a
    · exact .refl w
    · exact grows_quiet ha
  | look => exact .refl w
  | online x => exact .refl w
  | reply c r p =>
    rcases hh : w.hears c r p with _ | (x | q)
    · rw [answer_reply_none ρ μ w hh]; exact .refl w
    · obtain ⟨a, ha⟩ := hears_inl hh
      rw [answer_reply_word ρ μ w ha hh]; exact grows_quiet ha
    · obtain ⟨a, T⟩ := takes_of_hears hw.toTidy hh
      rw [answer_reply_id μ T.get hh]
      obtain ⟨I, hI⟩ : ∃ I, (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I :=
        Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 (List.cons_ne_nil _ _))
      obtain ⟨d1, d2, d3, d4⟩ := drawn_form μ (w := w) ⟨a.transcript.task, r :: a.transcript.past⟩ I hI
      refine grows_next hw T d1 d2 d3 ?_ (fun hd => if_neg hd) μ
      rcases d4 with ⟨e, -⟩ | ⟨hn, T0, e⟩
      · exact .inl e
      · exact .inr ⟨I, T0, hn, e⟩
end MoulinMajority.Adaptive
