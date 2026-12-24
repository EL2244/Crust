import Aggregate.Outer.Proof.Opening.Frame
import Aggregate.Outer.Proof.Opening.Local
import Aggregate.Outer.Statement.Reading

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.CompileOuter

open Aggregate.Iop.Compile Aggregate.Iop.Chains

variable {T : Sorts} {U Row : Type}

theorem doomedBy_sends {S : Type} {R : S → Prop} {ks : List ℚ} {p p' : Prot S} (h : Sends p p') :
    DoomedBy R ks p → DoomedBy R ks p' := by
  induction h with
  | refl => exact id
  | step m _ ih => exact fun hd => ih (hd m)

theorem walk_append {Y S : Type} (ws : ℕ → ℕ → Row) (a : (ℕ → U) × Y) :
    ∀ (tr : List ((ℕ → U) × Y)) (q : FlatQ U Y Row S),
      q.walk ws (tr ++ [a]) = (q.walk ws tr).step ws a.2 a.1
  | [], _ => rfl
  | b :: tr, q => walk_append ws a tr (q.step ws b.2 b.1)

theorem fair_walk {Y S : Type} [Fintype Y] [Nonempty Y] (ws : ℕ → ℕ → Row) :
    ∀ (tr : List ((ℕ → U) × Y)) (q : FlatQ U Y Row S), q.Fair → (q.walk ws tr).Fair
  | [], _, h => h
  | b :: tr, q, h => fair_walk ws tr _ ((Local.walk_sends ws q b.1 h).2 b.2)

namespace Reading
variable (c : Reading T U Row) (fill : T.Row)

def Before (r j : ℕ) : Prop := ∃ i ∈ c.commits (c.number j), i.val < r

theorem Before.mono {r r' j : ℕ} (h : c.Before r j) (hr : r ≤ r') : c.Before r' j :=
  let ⟨i, hi, hl⟩ := h; ⟨i, hi, lt_of_lt_of_le hl hr⟩

theorem step_before {ws ws' : ℕ → ℕ → Row} {r : ℕ} (h : ∀ j, c.Before (r + 1) j → ws' j = ws j)
    (y : T.Y) (q : FlatQ U T.Y Row Unit) : ∀ n m, q.iop.Ordered n → c.Timed q.iop r →
    (∀ j < n, c.Before (r + 1) j) → q.step ws' y m = q.step ws y m ∧
      ∃ n', (q.step ws y m).iop.Ordered n' ∧ c.Timed (q.step ws y m).iop (r + 1) ∧
        ∀ j < n', c.Before (r + 1) j := by
  induction q with
  | done o => exact fun n _ _ _ hb => ⟨rfl, n, trivial, trivial, hb⟩
  | send M parse k ih => exact fun n m ho ht hb => ih _ n _ (ho _) (ht _) hb
  | commit i M parse k ih =>
      intro n m ho ht hb
      refine ih _ (n + 1) _ (ho.2 _) (ht.2 _) fun j hj => ?_
      by_cases e : j = n
      · obtain ⟨i', hi', hr⟩ := ht.1
        rw [e, ← ho.1]
        exact ⟨i', hi', by omega⟩
      · exact hb j (by omega)
  | chal C μ take k ih => exact fun n m ho ht hb => ⟨rfl, n, ho _, ht _, hb⟩
  | read i t xs k ih =>
      intro n m ho ht hb
      have e : ws' i = ws i := h i (hb i ho.1)
      simp only [FlatQ.step, e]
      exact ih _ n m (ho.2 _) (ht _) hb

theorem walk_before {ws ws' : ℕ → ℕ → Row} : ∀ (tr : List ((ℕ → U) × T.Y))
    (q : FlatQ U T.Y Row Unit) (n r : ℕ), tr ≠ [] → q.iop.Ordered n → c.Timed q.iop r →
    (∀ j < n, c.Before (r + 1) j) → (∀ j, c.Before (r + tr.length) j → ws' j = ws j) →
    q.walk ws' tr = q.walk ws tr ∧
      ∃ n', (q.walk ws tr).iop.Ordered n' ∧ ∀ j < n', c.Before (r + tr.length) j
  | [], _, _, _, h, _, _, _, _ => absurd rfl h
  | [a], q, n, r, _, ho, ht, hb, h => by
      obtain ⟨h1, n', h2, -, h4⟩ := c.step_before h a.2 q n a.1 ho ht hb
      exact ⟨h1, n', h2, h4⟩
  | a :: b :: tr, q, n, r, _, ho, ht, hb, h => by
      have hl : r + (a :: b :: tr).length = r + 1 + (b :: tr).length := by
        simp only [List.length_cons]; omega
      obtain ⟨h1, n', h2, h3, h4⟩ := c.step_before (ws := ws) (ws' := ws')
        (fun j hj => h j (hj.mono c (by simp only [List.length_cons]; omega))) a.2 q n a.1 ho ht hb
      obtain ⟨h5, h6⟩ := walk_before (b :: tr) (q.step ws a.2 a.1) n' (r + 1) (by simp) h2 h3
        (fun j hj => (h4 j hj).mono c (by omega)) (by rw [← hl]; exact h)
      rw [hl]
      refine ⟨?_, h6⟩
      show (q.step ws' a.2 a.1).walk ws' (b :: tr) = _
      rw [h1]
      exact h5

theorem words_append (ms : List (Flat T)) (m : Flat T) {j : ℕ}
    (h : c.Before ms.length j) : c.words fill (ms ++ [m]) j = c.words fill ms j := by
  obtain ⟨i, hi, hl⟩ := h
  funext x
  have hi' : c.commits (c.number j) = some i := hi
  simp only [words, hi', Option.bind_some, List.getElem?_append_left hl]

end Reading

theorem chance_step {Y : Type} [Fintype Y] [Nonempty Y] {q : FlatQ U Y Row Unit} (hq : q.Fair)
    {ws : ℕ → ℕ → Row} {κ : ℚ} {ks : List ℚ} (hκ : 0 ≤ κ) (m : ℕ → U)
    (hd : DoomedBy (fun _ => True) (κ :: ks) (q.iop.tree ws)) :
    Compressed.chance {y | ¬ DoomedBy (fun _ => True) ks ((q.step ws y m).iop.tree ws)} ≤ κ := by
  rcases (Local.walk_sends ws q m hq).1 with ⟨-, hn⟩ | ⟨C, μ, k, take, hs, hμ, -, hk⟩
  · have h0 : {y | ¬ DoomedBy (fun _ => True) ks ((q.step ws y m).iop.tree ws)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun y hy => hy (by rw [hn y]; trivial)
    rw [h0, OpFrame.chance_eq]
    simpa using hκ
  · have h3 : Pr μ {x | ¬ DoomedBy (fun _ => True) ks (k x)} ≤ ENNReal.ofReal κ :=
      doomedBy_sends hs hd
    rw [← hμ, Pr_map, Pr_uniform_eq_chance,
      ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast hκ)] at h3
    simp only [hk]
    exact_mod_cast h3

theorem walk_rb_of [Fintype T.Y] [Nonempty T.Y] (c : Reading T U Row) (fill : T.Row) (n : ℕ) (fd wit ok)
    (h0 : ∀ j < n, c.commits (c.number j) = some 0) (hl : ∀ x ∈ c.lines, 0 ≤ x)
    (hq : ∀ l m, (c.q l m).Fair ∧ (c.q l m).iop.Ordered n ∧ c.Timed (c.q l m).iop 0)
    (hd : ∀ l (m : Flat T) ws, (∀ j < n, ∀ x, ws j x = c.row j (m.words (c.number j) (leaf x))) → ¬ fd l m →
      DoomedBy (fun _ => True) c.lines ((c.q l m.msg).iop.tree ws)) :
    Verifier.RB { c.V fill with finds := fd, wit := wit, witnessed := ok } ∧ (c.V fill).Exact := by
  refine ⟨⟨fun l a ha => by simp at ha, fun l tr m hlen hdoom hfind => ?_,
    fun l tr m hlen hdoom => ?_⟩, ?_⟩
  · have hlen' : tr.length < c.lines.length := hlen
    have hdrop : c.lines.drop tr.length =
        c.lines[tr.length] :: c.lines.drop (tr.length + 1) := List.drop_eq_getElem_cons hlen'
    have hline : (c.V fill).line tr.length = c.lines[tr.length] := by
      show c.lines.getD tr.length 0 = _
      rw [List.getD_eq_getElem _ _ hlen']
    show _ ≤ (c.V fill).line tr.length
    rw [hline]
    have hκ := hl _ (List.getElem_mem hlen')
    set ws' := c.words fill (tr.map Prod.fst ++ [m]) with hws'
    obtain ⟨m₀, hm₀, hdq⟩ : ∃ m₀ : T.Msg, (∀ y, ∀ a ∈ (tr ++ [(m, y)]).head?, a.1.msg = m₀) ∧
        DoomedBy (fun _ => True) (c.lines.drop tr.length)
          (((c.q l m₀).walk ws' (c.parsed (Reading.clear tr))).iop.tree ws') := by
      cases tr with
      | nil =>
          refine ⟨m.msg, fun y a ha => ?_, ?_⟩
          · simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at ha
            rw [← ha]
          · refine hd l m ws' (fun j hj x => ?_) hfind
            simp [hws', Reading.words, h0 j hj]
      | cons a tr =>
          refine ⟨a.1.msg, fun y b hb => ?_, ?_⟩
          · simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
            rw [← hb]
          · have h00 := hdoom a rfl
            obtain ⟨-, ho, ht⟩ := hq l a.1.msg
            have hlen2 : (c.parsed (Reading.clear (a :: tr))).length = (a :: tr).length := by
              simp [Reading.parsed, Reading.clear]
            have hagree : ∀ j, c.Before (0 + (c.parsed (Reading.clear (a :: tr))).length) j →
                ws' j = c.words fill ((a :: tr).map Prod.fst) j := fun j hj =>
              c.words_append fill _ m (by simpa [hlen2] using hj)
            obtain ⟨h1, n', h2, h3⟩ := c.walk_before (c.parsed (Reading.clear (a :: tr)))
              (c.q l a.1.msg) n 0 (by simp [Reading.parsed, Reading.clear]) ho ht
              (fun j hj => ⟨0, h0 j hj, by simp⟩) hagree
            rw [h1, Local.tree_congr _ n' _ ws' h2 fun j hj => hagree j (h3 j hj)]
            exact h00
    rw [hdrop] at hdq
    refine le_trans (OpFrame.chance_le_of_injOn id (fun y hy => ?_) (Set.injOn_id _) rfl)
      (chance_step (fair_walk ws' _ _ (hq l m₀).1) hκ (c.items m.msg) hdq)
    intro hy'
    refine hy fun a ha => ?_
    rw [hm₀ y a ha]
    have e1 : (tr ++ [(m, y)]).map Prod.fst = tr.map Prod.fst ++ [m] := by simp
    have e2 : c.parsed (Reading.clear (tr ++ [(m, y)])) =
        c.parsed (Reading.clear tr) ++ [(c.items m.msg, y)] := by
      simp [Reading.parsed, Reading.clear]
    rw [e1, e2, walk_append, List.length_append]
    exact hy'
  · rintro ⟨a, ha, hacc⟩
    have h0 := hdoom a ha
    have hlen' : tr.length = c.lines.length := hlen
    rw [hlen', List.drop_length] at h0
    unfold FlatQ.Accepts at hacc
    rcases (Local.walk_sends _ _ (c.items m) (fair_walk _ _ _ (hq l a.1.msg).1)).1 with
      ⟨hs, -⟩ | ⟨C, μ, k, take, -, -, he, -⟩
    · have h1 := doomedBy_sends hs h0
      obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.1 hacc
      rw [hs'] at h1
      exact h1.2 trivial
    · rw [he] at hacc
      cases hacc
  · rintro l tr m rows ⟨a, ha, hacc, hrows⟩ hw
    cases tr with
    | nil => simp at ha
    | cons b tr =>
        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at ha
        subst ha
        refine ⟨b, rfl, ?_⟩
        have := (Local.walk_local (ws := c.hashed fill rows)
          (ws' := c.words fill ((b :: tr).map Prod.fst)) (c.items m)
          (c.parsed (Reading.clear (b :: tr))) (c.q l b.1.msg) fun p hp => ?_).2.2
        · unfold FlatQ.Accepts
          rw [this]
          exact hacc
        · obtain ⟨row, hrow⟩ := Option.ne_none_iff_exists'.1 (hrows p hp)
          obtain ⟨i, a, hi, ha, he⟩ := hw _ _ _ hrow
          have hi' : c.commits (c.number p.1) = some i := hi
          simp only [Reading.words, Reading.hashed, hi', hrow, Option.bind_some, List.getElem?_map,
            ha, Option.map_some, Option.elim_some, he, Option.getD_some]

theorem walk_rb : WalkRbStmt := fun _ _ _ _ _ c fill hn hc hl hq hd =>
  walk_rb_of c fill 1 _ _ (c.V fill).witnessed (fun j hj => by obtain rfl : j = 0 := by omega
                                                               rw [hn, hc]) hl hq
    fun l m ws h => hd l m ws fun x => hn ▸ h 0 one_pos x

end Aggregate.Iop.CompileOuter
