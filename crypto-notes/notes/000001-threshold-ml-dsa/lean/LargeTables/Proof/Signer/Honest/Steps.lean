import LargeTables.Proof.Signer.Honest.Serve

/-! # One list: the rounds of Number and Release -/
noncomputable section
namespace LargeTables.Signer.Honest
open MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal commitment Valid)
variable {p : Profile} {α : Type} {H : Bytes → Out} {key : Key} {G : Guide p} {V : Vault p} {l : Listing p}
  {C : Finset p.Party} {Q : ℕ} {g : Draws p} {B₀ : Book p} {s : Book p × Vault p}

variable (H key G V l C B₀) in
/-- The state between two requests of step 3. -/
structure Phase (counts : List ℕ) (asked : ℕ) (passed : Option ℕ) (s : Book p × Vault p) : Prop where
  keeps : Keeps G (B₀, V) s
  frame : Frame (l.signers \ C) B₀ s.1
  loc : p.chain ∨ counts = [] → ∀ j ∈ l.signers \ C, Local H key G V l B₀ s.1 counts j
  noted : Noted H key G V l s.1 counts.sum asked passed
  le : counts.sum ≤ l.positions.length ∧ (counts ≠ [] → 0 < counts.sum)
  drawn : ∀ i < l.positions.length, Drawn V l s.2 i

/-- Step 2, where each position has a pick. -/
theorem number_round (hk : B₀.key = some key.pub) (ne : (l.signers \ C).Nonempty) (full : Full H key G V l) (kp : Keeps G (B₀, V) s)
    (fr : Frame (l.signers \ C) B₀ s.1) (loc : ∀ j ∈ l.signers \ C, Listed l B₀ s.1 j) (op : Opened V l s.1) :
    All H key C Q G g ((l.signers \ C).toList.mapM fun j => ask (.number j l.coin (V.coins l.coin))) s fun o t =>
      Phase H key G V l C B₀ [] 0 none t ∧ ((o.getLastD none).bind (·.2)).getD [] = numbers H key G V l := by
  let S := l.signers \ C
  refine (All.mapM (Inv := fun d o t => Keeps G (B₀, V) t ∧ Frame S B₀ t.1 ∧
      (∀ j ∈ S, if j ∈ d then Local H key G V l B₀ t.1 [] j ∧ viewAt H key G V l [] ∈ t.1.called j else Listed l B₀ t.1 j) ∧
      (d ≠ [] → ∀ i < l.positions.length, Drawn V l t.2 i) ∧ (∃ n b, t.1.records l.coin = some ⟨l, V.coins l.coin, n, b, 0, 0, none⟩) ∧
      ((∀ j ∈ S, j ∈ d) → Noted H key G V l t.1 0 0 none ∧ ((o.getLastD none).bind (·.2)).getD [] = numbers H key G V l))
    S.toList [] [] (fun d j rest o t e i => ?_) ⟨kp, fr, fun j hj => by simpa using loc j hj, by simp, ⟨_, _, op⟩,
      fun a => absurd (a _ ne.choose_spec) (by simp)⟩).mono fun o t i => ?_
  swap
  · obtain ⟨a, b, c, d, -, e⟩ := i
    obtain ⟨e1, e2⟩ := e fun j hj => by simpa using hj
    exact ⟨⟨a, b, fun _ j hj => by have := c j hj; rw [if_pos (by simpa [S] using hj)] at this; exact this.1, e1, by simp,
      d (by simpa [S] using ne.ne_empty)⟩, by simpa using e2⟩
  obtain ⟨hj, hd, -⟩ := split_toList e
  obtain ⟨B, W⟩ := t
  obtain ⟨kp, fr, lo, -, ⟨n, b, re⟩, -⟩ := i
  have lj := lo j hj
  rw [if_neg hd] at lj
  refine .ask (fr.key.trans hk) fun r hr => ?_
  obtain ⟨U, ku, dr, hr⟩ := number_picks lj.1 hr
  rw [if_pos full] at hr
  have re : B.records l.coin = _ := re
  simp only [re, Option.elim_some] at hr
  set B' := B.send j l.coin ⟨viewAt H key G V l [], _⟩ with hB
  have fr' : Frame S B₀ B' := fr.marks hj rfl rfl fun _ _ => rfl
  have kp' : Keeps G (B₀, V) (B', U) := { kp.trans ku with }
  have lo' : ∀ i ∈ S, if i ∈ d ++ [j] then Local H key G V l B₀ B' [] i ∧ viewAt H key G V l [] ∈ B'.called i else Listed l B₀ B' i := by
    intro i hi
    by_cases e : i = j
    · subst e
      rw [if_pos (by simp)]
      exact ⟨⟨by simp [hB, Book.send], lj.2.1⟩, by simp [hB, Book.send]⟩
    · simpa only [List.mem_append, List.mem_singleton, e, or_false, Local, Listed, hB, Book.send, update_of_ne e] using lo i hi
  split_ifs at hr with ag
  · erw [lawWith_seq, numbers_run, PMF.pure_bind, zip_all kp'.nonces kp'.kits] at hr
    obtain rfl := mem_lawWith_pure.1 hr
    refine ⟨{ kp' with }, ⟨fr'.key, fr'.took, fr'.mark⟩, lo', fun _ => dr, ⟨_, _, update_self ..⟩, fun _ => ⟨⟨True, trivial, ?_⟩, by simp⟩⟩
    simp only [Book.note, update_self, numbers, List.zip_map']
  · obtain rfl := mem_lawWith_pure.1 hr
    refine ⟨kp', fr', lo', fun _ => dr, ⟨n, b, re⟩, fun a => absurd (fun i hi => ?_) ag⟩
    have := lo' i hi
    rw [if_pos (a i hi)] at this
    exact this.2

variable (V l C B₀) in
/-- All signers have closed the list at step 2. -/
def Closed (s : Book p × Vault p) : Prop := s.1.key = B₀.key ∧ (∀ j ∈ l.signers \ C, s.1.lists j l.coin = none) ∧ Opened V l s.1
/-- Step 2, where some position has no pick. -/
theorem number_closed (hk : B₀.key = some key.pub) (bad : ¬ Full H key G V l) (fr : s.1.key = B₀.key) (loc : ∀ j ∈ l.signers \ C, Listed l B₀ s.1 j)
    (op : Opened V l s.1) : All H key C Q G g ((l.signers \ C).toList.mapM fun j => ask (.number j l.coin (V.coins l.coin))) s fun _ t => Closed V l C B₀ t := by
  refine (All.mapM (Inv := fun d _ t => t.1.key = B₀.key ∧ (∀ j ∈ l.signers \ C, t.1.lists j l.coin = if j ∈ d then none else some { view := { list := l } }) ∧
    Opened V l t.1) _ [] [] (fun d j rest o t e i => ?_) ⟨fr, fun j hj => by simpa using (loc j hj).1, op⟩).mono
      fun o t i => ⟨i.1, fun j hj => by simpa [hj, -mem_sdiff] using i.2.1 j hj, i.2.2⟩
  obtain ⟨hj, hd, -⟩ := split_toList e
  obtain ⟨B, W⟩ := t
  obtain ⟨k, lo, op⟩ := i
  refine .ask (k.trans hk) fun r hr => ?_
  obtain ⟨U, -, -, hr⟩ := number_picks ((lo j hj).trans (if_neg hd)) hr
  rw [if_neg bad] at hr
  subst hr
  refine ⟨k, fun i hi => ?_, op⟩
  by_cases e : i = j
  · subst e; simp [Book.leave]
  · simpa only [List.mem_append, List.mem_singleton, e, or_false, Book.leave, update_of_ne e] using lo i hi

/-- A request of step 3 that all signers refuse changes nothing. -/
theorem release_idle {k : Public} (hk : s.1.key = some k) {S : List p.Party} {n : Name} {D : List Long} {count : ℕ}
    (h : ∀ j ∈ S, s.1.next j n D count = none) : All H key C Q G g (S.forM fun j => do let _ ← ask (.release j n D count)) s fun _ t => t = s := by
  refine All.forM (Inv := fun _ t => t = s) S [] (fun d j rest t e i => ?_) rfl
  subst i
  refine All.bind (M := fun _ u => u = t) (.ask hk fun r hr => ?_) fun _ _ e => .pure e
  simp only [Book.act, h j (by rw [List.nil_append] at e; simp [e]), Option.elim_none] at hr
  rw [mem_lawWith_pure.1 hr]
theorem next_zero (B : Book p) (j n D) : B.next j n D 0 = none := by
  simp only [Book.next]
  cases B.lists j n <;> simp

/-- A request of step 3 for one or more bodies. -/
theorem release_round (hk : B₀.key = some key.pub) (ne : (l.signers \ C).Nonempty) (most : l.positions.length ≤ p.most) {counts : List ℕ} {count asked : ℕ}
    (h : Phase H key G V l C B₀ counts asked none s) (h0 : 0 < count) (hm : counts.sum + count ≤ l.positions.length) :
    All H key C Q G g ((l.signers \ C).toList.forM fun j => do let _ ← ask (.release j l.coin (numbers H key G V l) count)) s fun _ t =>
      Phase H key G V l C B₀ (counts ++ [count]) asked none t := by
  let S := l.signers \ C
  have can : p.chain ∨ counts = [] := by
    by_contra no
    rw [not_or] at no
    have := h.le.2 no.2
    simp only [Profile.most, no.1] at most
    simp at most; omega
  have sum : (counts ++ [count]).sum = counts.sum + count := by simp
  refine (All.forM (Inv := fun d t => Keeps G (B₀, V) t ∧ t.2 = s.2 ∧ Frame S B₀ t.1 ∧
      (∀ j ∈ S, if j ∈ d then viewAt H key G V l (counts ++ [count]) ∈ t.1.called j ∧ (p.chain → Local H key G V l B₀ t.1 (counts ++ [count]) j)
        else Local H key G V l B₀ t.1 counts j) ∧
      ∃ ready, Noted H key G V l t.1 ready asked none ∧ ((∀ j ∈ S, j ∈ d) → ready = counts.sum + count))
    S.toList [] (fun d j rest t e i => ?_) ⟨h.keeps, rfl, h.frame, fun j hj => by simpa using h.loc can j hj, _, h.noted,
      fun a => absurd (a _ ne.choose_spec) (by simp)⟩).mono fun _ t i => ?_
  swap
  · obtain ⟨a, b, c, d, ready, e, f⟩ := i
    obtain rfl := f fun j hj => by simpa using hj
    refine ⟨a, c, fun x j hj => ?_, sum ▸ e, ⟨sum ▸ hm, fun _ => by omega⟩, b ▸ h.drawn⟩
    have := d j hj
    rw [if_pos (by simpa [S] using hj)] at this
    exact this.2 (x.resolve_right (by simp))
  obtain ⟨hj, hd, -⟩ := split_toList e
  obtain ⟨B, W⟩ := t
  obtain ⟨kp, rfl, fr, lo, ready, ⟨tr, htr, re⟩, -⟩ := i
  have lj := lo j hj
  rw [if_neg hd] at lj
  refine All.bind (.ask (fr.key.trans hk) fun r hr => ?_) fun _ _ e => .pure e
  let o : Open p := ⟨viewAt H key G V l (counts ++ [count]), (List.range l.positions.length).map (cAt H key G V l)⟩
  have nx : B.next j l.coin (numbers H key G V l) count = some o := by
    have l1 : B.lists j l.coin = _ := lj.1
    simp only [Book.next, l1, Option.bind_some]
    rw [if_pos ⟨by simp [viewAt], fun _ => by simp [viewAt, numbers], h0, hm⟩]
    simp only [o, viewAt]; split_ifs <;> simp_all
  have re : (B.send j l.coin o).records l.coin = _ := re
  simp only [Book.act, nx, Option.elim_some, re] at hr
  have lo' (B' : Book p) (a : B'.lists = (B.send j l.coin o).lists) (b : B'.mark = B.mark) (c : B'.called = (B.send j l.coin o).called) :
      ∀ i ∈ S, if i ∈ d ++ [j] then o.view ∈ (if p.chain then B' else B'.leave j l.coin fun _ => False).called i ∧
        (p.chain → Local H key G V l B₀ (if p.chain then B' else B'.leave j l.coin fun _ => False) (counts ++ [count]) i)
        else Local H key G V l B₀ (if p.chain then B' else B'.leave j l.coin fun _ => False) counts i := by
    intro i hi
    by_cases e : i = j
    · subst e
      rw [if_pos (by simp)]
      refine ⟨by split_ifs <;> simp [Book.leave, Book.setMarks, c, Book.send], fun ch => ?_⟩
      rw [if_pos ch]
      exact ⟨by simp [a, Book.send, o], b ▸ lj.2⟩
    · have := lo i hi
      simp only [List.mem_append, List.mem_singleton, e, or_false]
      by_cases ch : p.chain <;> simpa only [ch, if_true, if_false, Bool.false_eq_true, Local, Book.leave, Book.setMarks, a, b, c, Book.send, update_of_ne e] using this
  have fr' (B' : Book p) (a : B'.key = B.key) (a' : B'.took = B.took) (b : B'.mark = B.mark) :
      Frame S B₀ (if p.chain then B' else B'.leave j l.coin fun _ => False) := by
    split_ifs
    · exact fr.marks hj a a' fun _ _ => congrFun b _
    · exact fr.marks hj a a' fun i hi => (update_of_ne hi ..).trans (congrFun b _)
  have kp' (B' : Book p) (a : B'.signed = B.signed) : Keeps G (B₀, V) ((if p.chain then B' else B'.leave j l.coin fun _ => False), s.2) :=
    { kp with signed := by split_ifs <;> exact a ▸ kp.signed }
  have rc (B' : Book p) : (if p.chain then B' else B'.leave j l.coin fun _ => False).records = B'.records := by split_ifs <;> rfl
  by_cases ag : (B.send j l.coin o).Agreed C o.view
  · have hc : (B.send j l.coin o).Agreed C o.view ∧ tr ∧ o.view.numbers =
        ((List.range l.positions.length).map fun i => (cAt H key G V l i, dAt H key G V l i)).map (·.2) := ⟨ag, htr, by simp [o, viewAt, numbers]⟩
    rw [if_pos hc] at hr
    obtain rfl := mem_lawWith_pure.1 hr
    exact ⟨kp' _ rfl, rfl, fr' _ rfl rfl rfl, lo' _ rfl rfl rfl, _, ⟨tr, htr, by rw [rc]; exact update_self ..⟩, fun _ => sum⟩
  · have hc : ¬ ((B.send j l.coin o).Agreed C o.view ∧ tr ∧ o.view.numbers =
        ((List.range l.positions.length).map fun i => (cAt H key G V l i, dAt H key G V l i)).map (·.2)) := fun x => ag x.1
    rw [if_neg hc] at hr
    obtain rfl := mem_lawWith_pure.1 hr
    refine ⟨kp' _ rfl, rfl, fr' _ rfl rfl rfl, lo' _ rfl rfl rfl, ready, ⟨tr, htr, by rw [rc]; exact re⟩, fun a => absurd (fun i hi => ?_) ag⟩
    have := lo' (B.send j l.coin o) rfl rfl rfl i hi
    rw [if_pos (a i hi)] at this
    have x := this.1
    split_ifs at x <;> exact x

/-- Step 2 draws all shifts. -/
theorem number_drawn (hk : s.1.key = some key.pub) (ne : (l.signers \ C).Nonempty) (loc : ∀ j ∈ l.signers \ C, Listed l B₀ s.1 j) :
    All H key C Q G g ((l.signers \ C).toList.mapM fun j => ask (.number j l.coin (V.coins l.coin))) s
      fun _ t => ∀ i < l.positions.length, Drawn V l t.2 i := by
  obtain ⟨j, rest, e⟩ := List.exists_cons_of_ne_nil (toList_eq_nil.not.2 ne.ne_empty)
  have hj : j ∈ l.signers \ C := mem_toList.1 (e ▸ List.mem_cons_self)
  rw [e, List.mapM_cons]
  obtain ⟨B, W⟩ := s
  refine All.bind (M := fun _ t => ∀ i < l.positions.length, Drawn V l t.2 i) (.ask hk fun r hr => ?_) fun a t dr =>
    (All.late (only_bind (only_mapM (fun j => show Only Late (ask (.number j l.coin (V.coins l.coin))) from only_call trivial) _) fun _ => only_pure _) t).mono
      fun _ u k i hi => k.drawn _ (dr i hi)
  have lj : B.lists j l.coin = some { view := { list := l } } := (loc j hj).1
  simp only [Book.act, lj, Option.elim_some, if_true] at hr
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨-, dr⟩ := picks_run _ (fun i hi => List.mem_range.1 hi) _ y hy
  refine fun i hi => (quiet_keeps B ?_ _ _ hr).drawn _ (dr i (List.mem_range.2 hi))
  by_cases c : none ∈ y.1
  · rw [if_pos c]; exact only_pure _
  rw [if_neg c]
  generalize (B.send j l.coin _).records l.coin = z
  cases z with
  | none => exact only_pure _
  | some t =>
    simp only [Option.elim_some]
    split_ifs
    · exact only_bind (only_mapM (fun x : Position × Chal => show Only Quiet (vault (.number x.1.attempt x.1.kit x.2)) from only_call trivial) _) fun _ => only_pure _
    · exact only_pure _

end LargeTables.Signer.Honest
