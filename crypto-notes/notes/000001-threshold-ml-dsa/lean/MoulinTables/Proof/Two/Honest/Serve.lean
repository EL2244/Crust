import MoulinTables.Proof.Two.Honest.Guided
import MoulinTables.Proof.Honest.Serve

/-! # One list in two rounds, from List to the last request -/
noncomputable section
namespace MoulinTables.Two.Honest
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal commitment Valid)
open MoulinTables.Honest (enter enter_apply split_toList only_bind only_call only_mapM law_digest law_each law_challenge range_add')
variable {p : Profile} {α : Type} (H : Bytes → Out) (key : Key) (G : Guide p) (V : Vault p) (l : Listing p)

/-- The shift, the pick and the challenge of a position, and its verdict. -/
def plusAt (i : ℕ) : Plus := G (V.coins l.coin, l, i)
def pickAt (i : ℕ) : Option Chal := l.positions[i]?.bind fun x => firstAdmitted (chalAt H key l x (plusAt G V l i))
def cAt (i : ℕ) : Chal := (pickAt H key G V l i).getD 0
def PassAt (i : ℕ) : Prop := ∃ x ∈ l.positions[i]?, V.Passes x (cAt H key G V l i)
def Drawn (W : Vault p) (i : ℕ) : Prop := W.shifts (V.coins l.coin, l, i) ≠ none
/-- A position with a drawn shift has no pick. -/
def Bad (W : Vault p) : Prop := ∃ i < l.positions.length, Drawn V l W i ∧ pickAt H key G V l i = none
/-- The marks of a signer that has joined the list. -/
def marks (m : Item → Option Mark) (y : Item) : Option Mark :=
  if y = .coin l.coin then some .spent else if ∃ a ∈ l.positions.map (·.attempt), y = .attempt a then some (.listed l.coin) else m y
def viewAt (steps : List ℕ) : View p := ⟨l, if steps = [] then 0 else V.coins l.coin, steps⟩
/-- The memory of signer `j` on the list. -/
structure Local (B₀ B : Book p) (steps : List ℕ) (done : ℕ) (j : p.Party) : Prop where
  list : B.lists j l.coin = some ⟨viewAt V l steps, done⟩
  mark : B.mark j = marks l (B₀.mark j)
  sent : viewAt V l steps ∈ B.called j
  short : ∀ v ∈ B.called j, v.list.coin = l.coin → v.steps.length ≤ steps.length
/-- The record of the list. -/
def Noted (B : Book p) (done asked : ℕ) (passed : Prop) : Prop := ∃ t : Prop, (t ↔ passed) ∧ B.records l.coin =
  some ⟨l, V.coins l.coin, (List.range done).map (cAt H key G V l), asked, t⟩
/-- What serving the list leaves alone. -/
structure Frame (S : Finset p.Party) (B₀ B : Book p) : Prop where
  (key : B.key = B₀.key) (took : B.took = B₀.took) (mark : ∀ j ∉ S, B.mark j = B₀.mark j)
  called : ∀ j, ∀ v ∈ B.called j, v ∈ B₀.called j ∨ v.list.coin = l.coin
/-- The book before the list. -/
structure Ready (C : Finset p.Party) (B : Book p) : Prop where
  key : B.key = some key.pub
  form : l.signers ⊆ p.preparers ∧ #l.signers = p.T ∧ l.positions.map (·.attempt) ≠ [] ∧ (l.positions.map (·.attempt)).length ≤ 16 ∧
    (l.positions.map (·.attempt)).Nodup
  some : (l.signers \ C).Nonempty
  free : ∀ j ∈ l.signers \ C, B.mark j (.coin l.coin) = .some .free ∧
    ∀ x ∈ l.positions, x.kit = x.attempt ∧ B.mark j (.attempt x.attempt) = .some .free ∧ B.took j x.attempt = x.commit
  new : ∀ j, ∀ v ∈ B.called j, v.list.coin ≠ l.coin

variable {H key G V l} {C C' : Finset p.Party} {Q : ℕ} {g : Draws p} {B₀ B : Book p} {W : Vault p}
theorem law_vault (x : Ask p) (W : Vault p) : lawWith (steered H key G g) (vault x) W = steered H key G g (.inr x) W := lawWith_call ..
theorem law_pick {i : ℕ} (hi : i < l.positions.length) (W : Vault p) : lawWith (steered H key G g) (pick key.pub l (V.coins l.coin) i) W =
    PMF.pure (pickAt H key G V l i, draw G W (V.coins l.coin, l, i)) := by
  have e := List.getElem?_eq_getElem hi
  simp only [pick, pickAt, e, Option.bind_some]
  rw [lawWith_seq, law_vault]
  show (PMF.pure _).bind _ = _
  rw [PMF.pure_bind, lawWith_seq, law_digest law_hash, PMF.pure_bind, lawWith_map, law_each (a := chalAt H key l l.positions[i] (plusAt G V l i)) fun j => by
    rw [lawWith_map, law_challenge law_hash, PMF.pure_map]; simp only [chalAt, hashAt, commitment, plusAt, Key.pub], PMF.pure_map]
theorem picks_run (is : List ℕ) (hi : ∀ i ∈ is, i < l.positions.length) (W : Vault p) :
    ∀ r ∈ (lawWith (steered H key G g) (is.mapM (pick key.pub l (V.coins l.coin))) W).support,
      r.1 = is.map (pickAt H key G V l) ∧ ∀ i ∈ is, Drawn V l r.2 i := by
  induction is generalizing W with
  | nil => intro r hr; rw [List.mapM_nil] at hr; rw [mem_lawWith_pure.1 hr]; simp
  | cons i is ih =>
    intro r hr
    rw [List.mapM_cons, lawWith_seq, law_pick (hi i (by simp)), PMF.pure_bind] at hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨a, b⟩ := ih (fun j h => hi j (by simp [h])) _ y hy
    rw [mem_lawWith_pure.1 hr]
    refine ⟨by simp [a], fun j hj => (List.mem_cons.1 hj).elim (fun e => ?_) (b j)⟩
    exact (quiet_keeps {} (only_mapM (pick_quiet _ _ _) _) _ y hy).drawn _ (by simp [e, draw, enter_apply])

theorem Frame.refl (S) (B : Book p) : Frame l S B B := ⟨rfl, rfl, fun _ _ => rfl, fun _ _ h => .inl h⟩
theorem Frame.marks {S j} (h : Frame l S B₀ B) (hj : j ∈ S) (f) : Frame l S B₀ (B.setMarks j f) :=
  ⟨h.key, h.took, fun i hi => (update_of_ne (ne_of_mem_of_not_mem hj hi).symm ..).trans (h.mark i hi), h.called⟩
/-- A signer sends on a view of the list. -/
theorem Frame.send {S} (h : Frame l S B₀ B) (j) {o : Open p} (ho : o.view.list = l) : Frame l S B₀ (B.send j l.coin o) :=
  ⟨h.key, h.took, h.mark, fun i v hv => by
    by_cases e : i = j
    · subst e
      simp only [Book.send, update_self] at hv
      exact hv.elim (fun e => .inr (by rw [e, ho])) (h.called _ v)
    · exact h.called i v (by simpa only [Book.send, update_of_ne e] using hv)⟩
theorem Local.marks {steps done i j} (h : Local V l B₀ B steps done i) (e : i ≠ j) (f) : Local V l B₀ (B.setMarks j f) steps done i :=
  ⟨h.list, (update_of_ne e ..).trans h.mark, h.sent, h.short⟩
theorem Local.other {steps done i j} (h : Local V l B₀ B steps done i) (e : i ≠ j) (o) : Local V l B₀ (B.send j l.coin o) steps done i := by
  obtain ⟨a, b, c, d⟩ := h
  constructor <;> simpa only [Book.send, update_of_ne e]
theorem Local.note {steps done i} (h : Local V l B₀ B steps done i) (n r) : Local V l B₀ (B.note n r) steps done i :=
  ⟨h.list, h.mark, h.sent, h.short⟩
theorem Frame.note {S} (h : Frame l S B₀ B) (n r) : Frame l S B₀ (B.note n r) := ⟨h.key, h.took, h.mark, h.called⟩

/-- Round 1. -/
theorem list_round (h : Ready key l C B₀) : All H key C C' Q G g ((l.signers \ C).toList.mapM fun j => ask (.list j l)) (B₀, V) fun o s =>
    s.2 = V ∧ Frame l (l.signers \ C) B₀ s.1 ∧ (∀ j ∈ l.signers \ C, Local V l B₀ s.1 [] 0 j) ∧ Noted H key G V l s.1 0 0 False ∧
      l.msg ∈ s.1.signed ∧ (o.getLastD none).join.getD 0 = V.coins l.coin := by
  let S := l.signers \ C
  refine (All.mapM (Inv := fun d o s => s.2 = V ∧ Frame l S B₀ s.1 ∧ (∀ j ∈ d, Local V l B₀ s.1 [] 0 j) ∧
      (∀ j ∉ d, s.1.mark j = B₀.mark j ∧ s.1.called j = B₀.called j) ∧ ((∀ j ∈ S, j ∈ d) → Noted H key G V l s.1 0 0 False ∧
      l.msg ∈ s.1.signed ∧ (o.getLastD none).join.getD 0 = V.coins l.coin)) S.toList [] [] (fun d j rest o t e i => ?_)
    ⟨rfl, .refl _ _, by simp, fun _ _ => ⟨rfl, rfl⟩, fun a => absurd (a _ h.some.choose_spec) (by simp)⟩).mono
    fun o s i => ⟨i.1, i.2.1, fun j hj => i.2.2.1 j (mem_toList.2 hj), by simpa using i.2.2.2.2 fun j hj => mem_toList.2 hj⟩
  obtain ⟨hj, hd, hr, mem, -⟩ := split_toList e
  obtain ⟨B, W⟩ := t
  obtain ⟨rfl, fr, loc, rest', -⟩ := i
  obtain ⟨m, c⟩ : B.mark j = B₀.mark j ∧ B.called j = B₀.called j := rest' j hd
  obtain ⟨f1, f2⟩ := h.free j hj
  refine .ask (fr.key.trans h.key) fun r hr' => ?_
  simp only [Book.act] at hr'
  rw [if_pos ⟨h.form.1, h.form.2.1, (mem_sdiff.1 hj).1, h.form.2.2.1, h.form.2.2.2.1, h.form.2.2.2.2, m ▸ f1,
    fun x hx => ⟨(f2 x hx).1, m ▸ (f2 x hx).2.1, fr.took ▸ (f2 x hx).2.2⟩⟩] at hr'
  set B' := (B.setMarks j _).send j l.coin { view := { list := l } } with hB
  have fr' : Frame l S B₀ B' := (fr.marks hj _).send _ rfl
  have loc' : ∀ i ∈ d ++ [j], Local W l B₀ B' [] 0 i := fun i hi => by
    rcases List.mem_append.1 hi with hi | hi
    · exact ((loc i hi).marks (j := j) (fun e => hd (e ▸ hi)) _).other (j := j) (fun e => hd (e ▸ hi)) _
    · obtain rfl := List.mem_singleton.1 hi
      refine ⟨by simp [hB, Book.send, viewAt], ?_, by simp [hB, Book.send, viewAt], fun v hv e => ?_⟩
      · simp only [hB, Book.send, Book.setMarks, update_self, m]; funext y; simp only [marks]; congr
      simp only [hB, Book.send, Book.setMarks, update_self, c] at hv
      exact hv.elim (fun e => by rw [e]) fun hv => absurd e (h.new _ v hv)
  have rest'' : ∀ i ∉ d ++ [j], B'.mark i = B₀.mark i ∧ B'.called i = B₀.called i := fun i hi => by
    simp only [List.mem_append, List.mem_singleton, not_or] at hi
    simpa only [hB, Book.send, Book.setMarks, update_of_ne hi.2] using rest' i hi.1
  split_ifs at hr' with ag
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr'
    rw [law_vault] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
    exact ⟨rfl, ⟨fr'.key, fr'.took, fr'.mark, fr'.called⟩, fun i hi => ⟨(loc' i hi).list, (loc' i hi).mark, (loc' i hi).sent, (loc' i hi).short⟩, rest'',
      fun _ => ⟨⟨False, Iff.rfl, by simp [Book.note]⟩, by simp, by simp⟩⟩
  · rw [mem_lawWith_pure.1 hr']
    exact ⟨rfl, fr', loc', rest'', fun a => absurd (fun i hi => (loc' i (a i hi)).sent) ag⟩

/-- The state between two requests: the bodies of `done` positions were sent. -/
structure Phase (H : Bytes → Out) (key : Key) (G : Guide p) (V : Vault p) (l : Listing p) (C : Finset p.Party) (B₀ : Book p)
    (done asked : ℕ) (passed : Prop) (s : Book p × Vault p) : Prop where
  keeps : Keeps G (B₀, V) s
  frame : Frame l (l.signers \ C) B₀ s.1
  loc : ∃ steps, ∀ j ∈ l.signers \ C, Local V l B₀ s.1 steps done j
  noted : Noted H key G V l s.1 done asked passed
  le : done ≤ l.positions.length
  picked : ∀ i < done, Drawn V l s.2 i ∧ pickAt H key G V l i ≠ none

theorem filterMap_picks {is : List ℕ} (h : none ∉ is.map (pickAt H key G V l)) :
    (is.map (pickAt H key G V l)).filterMap id = is.map (cAt H key G V l) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (Ne.symm h.1)
    simp only [List.map_cons, e, List.filterMap_cons_some (show id (some c) = some c from rfl), ih h.2, cAt, Option.getD_some]

/-- A request for Answer, on the true coin. -/
theorem step_round (hk : B₀.key = some key.pub) (ne : (l.signers \ C).Nonempty) {done more : ℕ} {s}
    (h : Phase H key G V l C B₀ done done False s) (hm : done + more ≤ l.positions.length) (hp : 0 < more) :
    All H key C C' Q G g ((l.signers \ C).toList.mapM fun j => ask (.step j l.coin (V.coins l.coin) more)) s fun _ t =>
      Bad H key G V l t.2 ∨ Phase H key G V l C B₀ (done + more) done False t := by
  let S := l.signers \ C
  obtain ⟨steps, loc⟩ := h.loc
  let steps' := steps ++ [more]
  refine (All.mapM (Inv := fun d o t => Bad H key G V l t.2 ∨ (Keeps G (B₀, V) t ∧ Frame l S B₀ t.1 ∧
      (∀ j ∈ S, if j ∈ d then Local V l B₀ t.1 steps' (done + more) j else Local V l B₀ t.1 steps done j) ∧
      (∀ i < done, Drawn V l t.2 i ∧ pickAt H key G V l i ≠ none) ∧
      (d ≠ [] → ∀ i < done + more, Drawn V l t.2 i ∧ pickAt H key G V l i ≠ none) ∧
      if ∀ j ∈ S, j ∈ d then Noted H key G V l t.1 (done + more) done False else Noted H key G V l t.1 done done False))
    S.toList [] [] (fun d j rest o t e i => ?_) (.inr ⟨h.keeps, h.frame, fun j hj => by simpa using loc j hj, h.picked, by simp,
      by rw [if_neg fun a => absurd (a _ ne.choose_spec) (by simp)]; exact h.noted⟩)).mono fun o t i => i.imp_right fun i => ?_
  swap
  · obtain ⟨a, b, c, -, d, e⟩ := i
    rw [if_pos fun j hj => by simpa using hj] at e
    exact ⟨a, b, ⟨steps', fun j hj => by simpa [hj, S] using c j hj⟩, e, hm, d (by simpa [S] using ne.ne_empty)⟩
  have late := All.late (H := H) (key := key) (C := C) (C' := C') (Q := Q) (G := G) (g := g)
    (m := ask (.step j l.coin (V.coins l.coin) more)) (only_call trivial) t
  rcases i with ⟨i, a, b, c⟩ | ⟨kp, fr, lo, pk, -, no⟩
  · exact late.mono fun _ u k => .inl ⟨i, a, k.drawn _ b, c⟩
  obtain ⟨hj, hd, hr, mem, -⟩ := split_toList e
  obtain ⟨B, W⟩ := t
  have lj := lo j hj
  rw [if_neg hd] at lj
  rw [if_neg fun a => hd (a j hj)] at no
  obtain ⟨tr, htr, no⟩ := no
  refine (late.and (P' := fun a u => Keeps G (B, W) u → _) (.ask (fr.key.trans hk) fun r hr' kp' => ?_)).mono fun _ _ x => x.2 x.1
  have ll : B.lists j l.coin = _ := lj.list
  simp only [Book.act, ll, Option.elim_some] at hr'
  rw [if_pos ⟨hm, hp⟩] at hr'
  have tv : (if (viewAt V l steps).steps = [] then V.coins l.coin else (viewAt V l steps).toss) = V.coins l.coin := by
    simp only [viewAt]; split_ifs <;> rfl
  have vl : (viewAt V l steps).list = l := rfl
  simp only [tv, vl] at hr'
  obtain ⟨y, hy, hr'⟩ := mem_lawWith_seq.1 hr'
  obtain ⟨e1, dr⟩ := picks_run _ (fun i hi => by simp at hi; omega) _ y hy
  have ky := quiet_keeps B (only_mapM (pick_quiet _ _ _) _) _ y hy
  have v' : (⟨l, V.coins l.coin, (viewAt V l steps).steps ++ [more]⟩ : View p) = viewAt V l steps' := by simp [viewAt, steps']
  rw [e1, v'] at hr'
  by_cases bad : none ∈ (List.range' done more).map (pickAt H key G V l)
  · obtain ⟨i, hi, e⟩ := List.mem_map.1 bad
    rw [if_pos bad] at hr'
    rw [mem_lawWith_pure.1 hr']
    exact .inl ⟨i, by simp at hi; omega, dr i hi, e⟩
  rw [if_neg bad, filterMap_picks bad] at hr'
  set B' := B.send j l.coin ⟨viewAt V l steps', done + more⟩ with hB
  have fr' : Frame l S B₀ B' := fr.send _ rfl
  have lo' : ∀ i ∈ S, if i ∈ d ++ [j] then Local V l B₀ B' steps' (done + more) i else Local V l B₀ B' steps done i := by
    intro i hi
    by_cases e : i = j
    · subst e
      rw [if_pos (by simp)]
      refine ⟨by simp [hB, Book.send], lj.mark, by simp [hB, Book.send], fun v hv e => ?_⟩
      simp only [hB, Book.send, update_self] at hv
      exact hv.elim (fun e => by rw [e]; rfl) fun hv => (lj.short v hv e).trans (by simp [steps'])
    · have := lo i hi
      simp only [List.mem_append, List.mem_singleton, e, or_false]
      split_ifs at this ⊢ <;> exact this.other e _
  have pk' : ∀ i < done + more, Drawn V l y.2 i ∧ pickAt H key G V l i ≠ none := fun i hi => by
    by_cases e : i < done
    · exact ⟨ky.drawn _ (pk i e).1, (pk i e).2⟩
    · have m : i ∈ List.range' done more := by simp; omega
      exact ⟨dr i m, fun e => bad (List.mem_map.2 ⟨i, m, e⟩)⟩
  have ag : B'.Agreed C (viewAt V l steps') ↔ ∀ i ∈ S, i ∈ d ++ [j] := by
    refine forall₂_congr fun i hi => ?_
    have := lo' i hi
    split_ifs at this with e
    · exact iff_of_true this.sent e
    · exact iff_of_false (fun hv => by have := this.short _ hv rfl; simp [viewAt, steps'] at this) e
  have re : B'.records l.coin = _ := no
  simp only [re, Option.elim_some, and_true] at hr'
  by_cases a : B'.Agreed C (viewAt V l steps')
  · rw [if_pos a] at hr'
    obtain rfl := mem_lawWith_pure.1 hr'
    refine .inr ⟨kp.trans kp', fr'.note _ _, fun i hi => ?_, fun i hi => pk' i (by omega), fun _ => pk', ?_⟩
    · have := lo' i hi
      split_ifs at this ⊢ <;> exact this.note _ _
    · rw [if_pos (ag.1 a)]
      exact ⟨tr, htr, by simp only [Book.note, update_self, range_add']⟩
  · rw [if_neg a] at hr'
    obtain rfl := mem_lawWith_pure.1 hr'
    exact .inr ⟨kp.trans kp', fr', lo', fun i hi => pk' i (by omega), fun _ => pk', by rw [if_neg (mt ag.2 a)]; exact ⟨tr, htr, no⟩⟩

end MoulinTables.Two.Honest
