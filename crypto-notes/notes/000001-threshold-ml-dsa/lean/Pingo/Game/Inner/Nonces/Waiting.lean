import Pingo.Game.Inner.Nonces.Spread
import Pingo.Game.Inner.Nonces.Order

/-! # Pingo: the nonces that wait to be drawn

An attempt waits from its leaf until its state opens. `waiting` draws the secrets of these attempts. -/
noncomputable section
namespace Pingo.Game
open Classical Function
open Common Ledger Order
variable {Γ : Family}

theorem St.keep_eq (s : St Γ) (pid b k j x) : s.keep pid b k j x = s.fill (update s.cell (pid, b, k, j) (some x)) := by
  simp only [St.keep, St.fill, update_apply]; rfl
theorem St.late_mix {P : Idx Γ → Prop} {pid b k j} (h : ¬ P (pid, b, k, j)) (s : St Γ) (f) :
    (s.mix P f).late pid b k j = s.late pid b k j := if_neg h
theorem St.keep_mix {P : Idx Γ → Prop} {pid b k j} (h : ¬ P (pid, b, k, j)) (s : St Γ) (f x) :
    (s.mix P f).keep pid b k j x = (s.keep pid b k j x).mix P f := by
  simp only [St.keep_eq, St.mix, St.cell_fill, St.fill_fill]
  refine congrArg s.fill (funext fun i => ?_)
  by_cases e : i = (pid, b, k, j)
  · subst e; simp only [update_self, if_neg h]
  · simp only [update_of_ne e]

section
variable (key : KeyOnly.Public) (part : Parts Γ)
/-- The draw of a nonce on the secrets of one attempt. -/
def drawn (L : Layout Γ) (b : Serial) (j : Place Γ) (w : Γ.tw.W) (x : Option (Late Γ)) : PMF (Option (Late Γ)) :=
  x.elim (.pure none) fun a => (lateCommit Γ key.1.2 (part (L.S j) (L.team b)) w a.u a.held).map
    fun y => some { a with nonce := y.1, held := y.2 }
/-- The secrets of an attempt at its leaf. -/
def start : PMF (Option (Late Γ)) :=
  Scores.shift.map fun u => some { u, held := Γ.draws.start }
/-- The draws for an attempt with a leaf. -/
def due (l : Ledger Γ) (i : Idx Γ) : Option (Late Γ) → PMF (Option (Late Γ)) := (l.layout i.1).elim PMF.pure fun L =>
  if i.2.2.1 < L.size ∧ l.Has (.leaf i.1 i.2.1 i.2.2.1 i.2.2.2) then
    fun _ => start.bind ((l.twist i.1 i.2.1 i.2.2.1 i.2.2.2).elim PMF.pure (drawn key part L i.2.1 i.2.2.2)) else PMF.pure
def waiting (l : Ledger Γ) : Kers Γ := fun i => if l.Opened i.1 i.2.1 i.2.2.2 then PMF.pure else due key part l i
end
def Waits (l : Ledger Γ) (i : Idx Γ) : Prop := l.Has (.leaf i.1 i.2.1 i.2.2.1 i.2.2.2) ∧ ¬ l.Opened i.1 i.2.1 i.2.2.2

variable {key : KeyOnly.Public} {part : Parts Γ} {C : Finset (Party Γ)} {T : Tapes Γ} {pick : Dig → Serial → Serial → Option Challenge}
  {l : Ledger Γ} {x : Inner Γ} {a : x.Ans}
theorem St.commit_eq {n} (hn : ¬ n < 7) (s : St Γ) (L pid b k j w) : s.commit key part n L pid b k j w =
    s.spread (update (fun _ => PMF.pure) (pid, b, k, j) (drawn key part L b j w)) := by
  rw [St.spread_one, St.commit, if_neg hn, drawn]
  show _ = PMF.map _ (Option.elim (s.late pid b k j) _ _)
  cases e : s.late pid b k j with
  | none => rw [Option.elim_none, Option.elim_none, PMF.pure_map, ← e]; exact congrArg (fun f => PMF.pure (s.fill f)) (update_eq_self (pid, b, k, j) s.cell).symm
  | some a => simp only [Option.elim_some, PMF.map_comp, St.keep_eq]; rfl
theorem St.draw_eq (s : St Γ) (L pid b k j w) : s.draw key part L pid b k j w =
    s.spread (update (fun _ => PMF.pure) (pid, b, k, j) fun _ => start.bind (drawn key part L b j w)) := by
  simp only [St.spread_one, start, PMF.bind_map, PMF.map_bind, comp_def, drawn, Option.elim_some, PMF.map_comp, St.draw, St.keep_eq]
  rfl
theorem St.start_eq (s : St Γ) (pid b k j) : Scores.shift.map (fun u => s.keep pid b k j
      { u, held := Γ.draws.start }) =
    s.spread (update (fun _ => PMF.pure) (pid, b, k, j) fun _ => start) := by
  simp only [St.spread_one, start, PMF.map_comp, comp_def, St.keep_eq]
theorem due_none {i : Idx Γ} (h : ¬ l.Has (.leaf i.1 i.2.1 i.2.2.1 i.2.2.2)) : due key part l i = PMF.pure := by
  rw [due]; cases l.layout i.1 <;> simp only [Option.elim_none, Option.elim_some, h, and_false, if_false]
theorem waiting_off (i : Idx Γ) (h : ¬ Waits l i) : waiting key part l i = PMF.pure := by
  rw [waiting]; split_ifs with o
  · rfl
  · exact due_none fun n => h ⟨n, o⟩
theorem waiting_cons (g : Good l) (ok : l.Allows C T pick x) (i : Idx Γ) (h₀ : x ≠ .leaf i.1 i.2.1 i.2.2.1 i.2.2.2)
    (h : ∀ w, x ≠ .cells i.1 i.2.1 i.2.2.1 i.2.2.2 w)
    (h' : ∀ ct last L, x = .opens ct i.2.2.2 last → l.place ct ≠ some (i.1, i.2.1, L)) :
    waiting key part (⟨x, a⟩ :: l) i = waiting key part l i := by
  have o : Opened (⟨x, a⟩ :: l) i.1 i.2.1 i.2.2.2 ↔ l.Opened i.1 i.2.1 i.2.2.2 :=
    (g.opened ok).trans (or_iff_left fun ⟨ct, last, L, e, p⟩ => h' ct last L e p)
  have e := (has_cons (l := l) (a := a)).trans (or_iff_right h₀.symm)
  simp only [waiting, o]
  by_cases n : l.Has (.leaf i.1 i.2.1 i.2.2.1 i.2.2.2)
  · simp only [due, e, twist_cons h, layout_keep ok (g.leaf _ _ _ _ n)]
  · rw [due_none n, due_none (mt e.1 n)]
theorem waiting_leaf (g : Good l) {pid b k j a} (ok : l.Allows C T pick (.leaf pid b k j)) :
    waiting key part (⟨.leaf pid b k j, a⟩ :: l) = fun i y =>
      (waiting key part l i y).bind (update (fun _ => PMF.pure) (pid, b, k, j) (fun _ => start) i) := by
  funext i
  by_cases e : i = (pid, b, k, j)
  · subst e
    obtain ⟨n, L, hL, -, -, -, hk⟩ := id ok
    replace hL : l.layout pid = some L := hL
    have tw : l.twist pid b k j = none := by_contra fun h => n (g.twist _ _ _ _ h).2
    have shut : ¬ Opened (⟨.leaf pid b k j, a⟩ :: l) pid b j := fun o =>
      ((g.opened ok).1 o).elim (g.shut hL hk tw) fun ⟨_, _, _, e, _⟩ => nomatch e
    rw [waiting_off (l := l) _ fun h => n h.1, waiting, if_neg shut, due, layout_keep ok (by simp [hL]),
      twist_cons (x := .leaf pid b k j) fun _ h => nomatch h]
    simp only [hL, tw, Option.elim_some, Option.elim_none, hk, has_cons, true_or, and_self, if_true, update_self, PMF.pure_bind,
      PMF.bind_pure]
  · rw [waiting_cons g ok i (fun h => e (by cases h; rfl)) (fun _ h => nomatch h) fun _ _ _ h => nomatch h]
    simp only [update_of_ne e, PMF.bind_pure]
theorem waiting_cells (g : Good l) {pid b k j w L a} (ok : l.Allows C T pick (.cells pid b k j w)) (hL : l.layout pid = some L) :
    waiting key part (⟨.cells pid b k j w, a⟩ :: l) = fun i y =>
      (waiting key part l i y).bind (update (fun _ => PMF.pure) (pid, b, k, j) (drawn key part L b j w) i) := by
  funext i
  by_cases e : i = (pid, b, k, j)
  · subst e
    obtain ⟨n, c, L', hL', -, -, -, hk⟩ := id ok
    obtain rfl : L = L' := Option.some.inj (hL.symm.trans hL')
    obtain ⟨L', hL', all⟩ := g.commit _ _ _ c
    obtain rfl : L = L' := Option.some.inj (hL.symm.trans hL')
    have shut : ¬ Opened (⟨.cells pid b k j w, a⟩ :: l) pid b j := fun o =>
      ((g.opened ok).1 o).elim (g.shut hL hk n) fun ⟨_, _, _, e, _⟩ => nomatch e
    rw [waiting, waiting, if_neg shut, if_neg (g.shut hL hk n), due, due, layout_keep ok (by simp [hL]), twist_self]
    simp only [hL, n, Option.elim_some, Option.elim_none, hk, has_cons, all k hk, or_true, and_self, if_true, update_self,
      PMF.bind_pure]
  · rw [waiting_cons g ok i (fun h => nomatch h) (fun w h => e (by cases h; rfl)) fun _ _ _ h => nomatch h]
    simp only [update_of_ne e, PMF.bind_pure]
/-- The attempts of signer `j` in a block. -/
def InBlock (pid : Dig) (b : Serial) (j : Place Γ) (i : Idx Γ) : Prop := i.1 = pid ∧ i.2.1 = b ∧ i.2.2.2 = j
theorem waiting_opens (g : Good l) {ct j last pid b L a} (ok : l.Allows C T pick (.opens ct j last))
    (p : l.place ct = some (pid, b, L)) : waiting key part (⟨.opens ct j last, a⟩ :: l) = fun i =>
      if InBlock pid b j i then PMF.pure else waiting key part l i := by
  funext i
  split_ifs with h
  · obtain ⟨rfl, rfl, rfl⟩ := h
    exact if_pos ((g.opened ok).2 (.inr ⟨ct, last, L, rfl, p⟩))
  · refine waiting_cons g ok i (fun h => nomatch h) (fun _ h => nomatch h) fun _ _ _ e q => h ?_
    cases e; cases p.symm.trans q; exact ⟨rfl, rfl, rfl⟩
/-- The draws of the call opens, in a row. -/
theorem fold_due {σ Q : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (t : σ) {pid b j L} (hL : l.layout pid = some L)
    (g : Good l) (all : ∀ k < L.size, l.twist pid b k j ≠ none) {ks : List Serial} (nd : ks.Nodup) (s : St Γ) :
    lawWith h (ks.foldlM (fun s k => if k < L.size then
      (l.twist pid b k j).elim (pure s) fun w => sample (s.draw key part L pid b k j w) else pure s) s) t =
    (s.spread fun i => if InBlock pid b j i ∧ i.2.2.1 ∈ ks then due key part l i else PMF.pure).map (·, t) := by
  induction ks generalizing s with
  | nil => simp only [List.foldlM_nil, List.not_mem_nil, and_false, if_false, St.spread_pure, lawWith_pure, PMF.pure_map]
  | cons k ks ih =>
    have one : lawWith h (if k < L.size then (l.twist pid b k j).elim (pure s) fun w => sample (s.draw key part L pid b k j w)
        else pure s) t = (s.spread (update (fun _ => PMF.pure) (pid, b, k, j) (due key part l (pid, b, k, j)))).map (·, t) := by
      simp only [due, hL, Option.elim_some]
      by_cases hk : k < L.size
      · obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 (all k hk)
        simp only [hk, (g.twist _ _ _ _ (all k hk)).2, and_self, if_true, e, Option.elim_some, lawWith_sample, St.draw_eq]
      · simp only [hk, false_and, if_false, update_eq_self, St.spread_pure, lawWith_pure, PMF.pure_map]
    rw [List.foldlM_cons, lawWith_seq, one, PMF.bind_map]
    simp only [comp_def, ih (List.nodup_cons.1 nd).2]
    rw [← PMF.map_bind, St.spread_bind]
    congr 2
    funext i y
    by_cases e : i = (pid, b, k, j)
    · subst e
      simp only [update_self, (List.nodup_cons.1 nd).1, and_false, if_false, PMF.bind_pure, List.mem_cons_self, InBlock, and_self, if_true]
    · have : InBlock pid b j i ∧ i.2.2.1 ∈ k :: ks ↔ InBlock pid b j i ∧ i.2.2.1 ∈ ks :=
        and_congr_right fun ⟨h1, h2, h3⟩ => List.mem_cons.trans (or_iff_right fun h4 => e (by rw [← h1, ← h2, ← h3, ← h4]))
      simp only [update_of_ne e, PMF.pure_bind, this]
end Pingo.Game
