import RobustTables.Proof.After.Stable
import RobustTables.Proof.After.Eval

/-! # After the message: List, later requests and the other calls of the book -/
noncomputable section
namespace RobustTables.After
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Wire.Ends (Names Steps)
open scoped ENNReal
open MoulinCores (coupled_binds)
variable {p : Profile} {X : Firm p} {τ : Type} {C C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {ν : Shares → PMF Pair} {key : Key} {G : Hasher τ}
  {γ : Wires X} {α : Lates X} {c : Cells p}
namespace Sending

/-! ## The message and its tags -/
theorem padded_split {j : p.Party} (hj : j ∉ C) (σ : Setting X.R) (o : Values X.R) (l : Label p) :
    padded C C' γ α σ o j l = paddedLow C C' γ σ o j l + l.gather j fun O => ∑ i ∈ (O ∩ C).erase j, signed j i (α (.inl (.known l)) s(j, i)) := by
  rw [padded, paddedLow, ← gather_add]
  refine congrArg _ (funext fun O => ?_)
  have meets (i : p.Party) : Meets C s(j, i) ↔ i ∈ C := by simp [Meets, hj]
  rw [add_assoc, ← sum_filter_add_sum_filter_not (O.erase j) (· ∉ C)]
  refine congrArg _ (congrArg₂ _ (sum_congr (by ext i; simp [and_assoc]) fun i hi => ?_) (sum_congr (by ext i; simp [and_assoc]) fun i hi => ?_))
  · rw [pad, if_neg (mt (meets i).1 (mem_sdiff.1 (mem_of_mem_erase hi)).2)]
  · rw [pad, if_pos ((meets i).2 (mem_inter.1 (mem_of_mem_erase hi)).2)]
theorem padded_turned (σ : Setting X.R) (o : Values X.R) (j l) : padded C C' γ (turned C C' γ α c) σ o j l = padded C C' γ α σ o j l := by
  simp only [padded, pad_turned]
theorem tags_turned (D : X.Core) (chals : List Chal) (j : p.Party) (l : Label p) (s : Secrets X.R) :
    tagsOf C' (D.desk.setting chals) j (fun v i k => turned C C' γ α c (.inl (.tag v i j k))) (secsOf γ l) l =
      tagsOf C' (D.still.desk.setting []) j (fun v i k => if j ∈ C' then α (.inl (.tag v i j k)) else c (v, i, j, k.kind)) s l := by
  cases l with
  | step v =>
    by_cases hj : j ∈ C'
    · have ch (i) : (D.still.desk.setting []).chain C' v s i j = (D.desk.setting chals).chain C' v (secs γ v) i j := by
        rw [still_chain, chain_chals _ [] chals, chain_mem hj _ _ s (secs γ v)]
      have ac (i : Fin 16) : ((D.still.desk.setting []).kit v i).accept C' (s.2 i) j =
          ((D.desk.setting chals).kit v i).accept C' ((secs γ v).2 i) j := (still_accept D _ _).trans (accept_mem hj ..)
      have se (i : Fin 16) : ((D.still.desk.setting []).kit v i).seeds C' (s.2 i) j =
          ((D.desk.setting chals).kit v i).seeds C' ((secs γ v).2 i) j := (still_seeds D _ _).trans (by simp only [Named.seeds, if_pos hj]; rfl)
      have e : (fun v i k => turned C C' γ α c (.inl (.tag v i j k)) : View p → Fin 16 → X.Keyed → Tag) =
          fun v i k => if j ∈ C' then α (.inl (.tag v i j k)) else c (v, i, j, k.kind) := funext₃ fun v i k => by
        rw [tag_turned C C' γ α c (D.desk.setting chals), if_neg fun a => a.1 hj, if_pos hj]
      rw [e]
      generalize (fun v i k => if j ∈ C' then α (.inl (.tag v i j k)) else c (v, i, j, k.kind) : View p → Fin 16 → X.Keyed → Tag) = f
      simp only [tagsOf, secsOf, ch, ac, se]
    · simp only [tagsOf, secsOf, tag_turned C C' γ α c (D.desk.setting chals), hj, not_false_iff, true_and, if_false, Keyed.Right, if_true, Keyed.kind,
        Bool.false_eq_true]
  | _ => rfl

/-! ## The list on which a party sends -/
/-- The coin of the list that a label names. -/
def coinOf : Label p → Option Name | .commit _ => none | .list l => some l.coin | .step v => some v.list.coin
theorem coinOf_trail {v : View p} {l : Label p} (h : l ∈ trail v) : coinOf l = some v.list.coin := by
  rcases mem_trail.1 h with rfl | ⟨n, -, -, rfl⟩ <;> rfl
/-- Party `j` sends under the label `l`, which ends the labels of the list `o` that it keeps now under the coin `n`. -/
structure Ends (C : Finset p.Party) (W : X.Core) (j : p.Party) (n : Name) (o : Open p) (l : Label p) : Prop where
  honest : j ∉ C
  coin : coinOf l = some n
  trail : trail o.view = [l] ∨ ∃ o' more, W.seen j n = some o' ∧ trail o.view = trail o'.view ++ [l] ∧ l ∉ trail o'.view ∧ o.chals = o'.chals ++ more
theorem note_sends {W : X.Core} (b : Booked C W) {x : Call p} {r B'} (h : Sent W.desk.book B' x r) {named j l chals}
    (e : (W.desk.note named B' x r).2 = some (j, l, chals)) :
    ∃ n o, listOf x = some (j, n) ∧ B'.lists j n = some o ∧ o.chals = chals ∧ Ends C W j n o l := by
  cases x with
  | list i L =>
    cases r with
    | none => cases e
    | some r =>
      obtain ⟨rfl, rfl, rfl⟩ : i = j ∧ Label.list L = l ∧ [] = chals := by simpa [Desk.note] using e
      exact ⟨L.coin, _, rfl, h.2, rfl, (b.marks i (.coin L.coin) (by simp [h.1.coin])).1, rfl, .inl (trail_base L)⟩
  | step i n toss reply more =>
    cases r with
    | none => cases e
    | some r =>
      obtain ⟨o, ch, ho, -, -, h'⟩ := h
      simp only [Desk.note, h', Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have s := b.lists _ _ _ ho
      obtain ⟨co, st, -⟩ := b.seen _ _ _ s
      exact ⟨n, _, rfl, h', rfl, (b.marks i _ (st.marked _ (.inl rfl))).1, congrArg some co,
        .inr ⟨o, ch, s, trail_next .., next_not_mem _ _ _ _, rfl⟩⟩
  | _ => cases e
/-- The translator keeps the new message beside the earlier ones. -/
theorem mailed_sent {W D : X.Core} {V V' : Vault p} {mail : Mail X} (h : Mailed C C' key γ α W V mail) (b : Booked C W) (g : Grows W.desk V D.desk V')
    {j n o l} (e : Ends C W j n o l) (seen : ∀ i m, D.seen i m = if (j, n) = (i, m) then some o else W.seen i m) :
    Mailed C C' key γ α D V' (update mail j (update (mail j) l (mailOf C C' γ α (D.desk.setting o.chals) (values key V') j l))) := by
  have old {i m o' l'} (s : W.seen i m = some o') (hl : l' ∈ trail o'.view) :
      mail i l' = mailOf C C' γ α (D.desk.setting o'.chals) (values key V') i l' :=
    (h i m o' s l' hl).trans (g.mailOf b.marks (b.seen i m o' s).2.1 _ hl).symm
  intro i m o' s l' hl
  rw [seen] at s
  split_ifs at s with a
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj a
    obtain rfl := Option.some.inj s
    rw [update_self]
    by_cases k : l' = l
    · subst k; rw [update_self]
    rw [update_of_ne k]
    rcases e.trail with t | ⟨o', more, s', t, -, ch⟩
    · rw [t] at hl; exact (k (List.mem_singleton.1 hl)).elim
    · rw [t, List.mem_append, List.mem_singleton] at hl
      have hl := hl.resolve_right k
      rw [old s' hl, ch, mailOf_chals _ _ (b.seen _ _ _ s').2.2.1 _ hl]
  · by_cases k : i = j
    · subst k
      rw [update_self, update_of_ne, old s hl]
      rintro rfl
      have := (coinOf_trail hl).symm.trans e.coin
      rw [(b.seen _ _ _ s).1] at this
      exact a (by rw [Option.some.inj this])
    · rw [update_of_ne k, old s hl]

/-! ## The laws of the two games -/
theorem listed_marked {W : X.Core} (b : Booked C W) (j n o) (e : W.desk.book.lists j n = some o) (y) (hy : y ∈ o.view.list.items) :
    W.desk.book.mark j y ≠ none := (b.seen _ _ _ (b.lists _ _ _ e)).2.1.marked y (.inr hy)
theorem after_note (W : X.Core) (named B') (x : Call p) (r : x.Reply) (u : Option (Message X.R))
    (h : u.isSome = (W.desk.note named B' x r).2.isSome) :
    W.after (W.desk.note named B' x r).1 (.call x named) (r, u) = (W.note named B' x r).1 := by
  simp only [Core.after, Core.note, note_book, h]
end Sending
open Sending

/-- **A call of the book gives one reply in both games,** with its message and tags. -/
theorem matches_call (out : Outcomes) (_fine : X.Fine C C' ε) (y : Call p) (named) : Matches C C' Q ν key G γ α c (.inr (.late (.call y named))) := by
  rintro ⟨⟨U, W, V⟩, t⟩ ⟨⟨W', mail⟩, u⟩ ⟨⟨e₁, e₂⟩, ml⟩ snd
  dsimp only at e₁ e₂ ml snd
  subst e₁ e₂
  rw [right_late]
  simp only [left, under, midHost, midMove, afterStep]
  by_cases al : X.Allows y
  swap
  · have hU : U.after y = U := by
      cases y with
      | list => rfl
      | _ => exact (al trivial).elim
    simp only [step, al, and_false, if_false, map_pure, hU, ite_self, lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, ⟨rfl, rfl⟩, ml⟩
  rw [if_pos al, lawWith_seq, law_low]
  simp only [lowMove]
  by_cases go : U.Lets y ∧ W.desk.Admits y
  swap
  · have hs : {z ∈ W.holds | y ≠ .restart z.1} = W.holds := by
      ext z
      refine and_iff_left ?_
      rintro rfl
      exact go ⟨trivial, trivial⟩
    simp only [if_neg go, lawWith_pure, PMF.pure_map, PMF.pure_bind, hs]
    exact .pure ⟨rfl, ⟨rfl, rfl⟩, ml⟩
  have mw : moveWith ν C C' Q key (.call y named) (W.desk, V) = Wire.move C C' Q key (.call y named) (W.desk, V) := rfl
  simp only [if_pos go, mw, step, Wire.move, if_pos go.2, if_pos (And.intro go.2 al), lawWith_map, lawWith_seq, law_lift, PMF.map_bind, PMF.bind_bind, PMF.bind_map]
  refine coupled_binds _ ?_
  rintro ⟨⟨⟨r, B⟩, V'⟩, t'⟩ ho
  have w := out p X.R C C' Q key τ _ y W.desk V t (listed_marked snd.toBooked) _ ho
  dsimp only at w ⊢
  have g := w.grows named
  have e₁ : (W.toCore.note named B y r).2 = (W.desk.note named B y r).2 := rfl
  rw [e₁]
  rcases hs : (W.desk.note named B y r).2 with _ | ⟨j, l, chals⟩
  · simp only [lawWith_pure, PMF.pure_map, PMF.pure_bind, comp_apply, after_note W.toCore named B y r none (by rw [hs]; rfl)]
    refine .pure ⟨rfl, ⟨rfl, rfl⟩, ml.grows snd.toBooked g ?_⟩
    funext i m
    simp [Core.note, hs]
  obtain ⟨n, o, ln, lo, rfl, en⟩ := note_sends snd.toBooked w.sent hs
  have aft (m) := after_note W.toCore named B y r (some m) (by rw [hs]; rfl)
  have g₁ (σ o t) := gives_send C C' G γ (turned C C' γ α c) σ o j l t
  have g₂ (σ o t) := gives_sendLow C C' G γ σ o j l t
  have g₃ (z t) := gives_drawnLate C C' Q ν key G γ α c z t
  have g₄ (σ s t) := gives_tags C' (gives_ownTag C C' Q ν key G γ α c j) σ s j l t
  simp only [lawWith_seq, lawWith_map, g₁, g₂, lawWith_pure, PMF.pure_map, PMF.pure_bind, comp_apply, aft, ln, g₃, g₄]
  have msg : ((paddedLow C C' γ ((W.desk.note named B y r).1.setting o.chals) (values key V') j l,
        lockOf C' γ ((W.desk.note named B y r).1.setting o.chals) (values key V') j l) + streamOf C' γ ((W.desk.note named B y r).1.setting o.chals) j l).1 +
      (l.gather j fun O => ∑ i ∈ (O ∩ C).erase j, signed j i (α (.inl (.known l)) s(j, i))) =
      mailOf C C' γ (turned C C' γ α c) ((W.desk.note named B y r).1.setting o.chals) (values key V') j l := by
    rw [mailOf, padded_turned, padded_split en.honest, Prod.fst_add, add_right_comm]
  rw [msg]
  erw [law_core]
  rw [PMF.pure_bind, PMF.pure_map]
  refine .pure ⟨?_, ⟨?_, rfl⟩, mailed_sent ml snd.toBooked g en fun i m => ?_⟩
  · rw [← tags_turned _ o.chals]; rfl
  · have : W.holds ∪ {z | some (j, n) = some z} = insert (j, n) W.holds := by ext z; simp [or_comm, eq_comm]
    simp only [this]
  · simp only [Core.note, hs, Option.isSome_some, true_and, ln, Option.some.injEq]
    split_ifs with a
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj a; exact lo
    · rfl

end RobustTables.After
