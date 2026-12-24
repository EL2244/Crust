import Ml87.Nilas.Proof.Steps.LateFinish
-- A copy of `Nilas.Proof.Steps.LateAnswer` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Answer -/
noncomputable section
namespace Nilas.Steps
open Common Common.Hop ShortLived Classical Function Finset Nilas.Plan
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {g : Table P I} {u ℓ : ℕ} {X : ℕ → ℕ → Prop}
  {s : Held P I} {c : VBox P U} {d : Desk P I} {st : ShortLived.State (signer P)} {r r' : Run I.PK P.b} {a : Rho × Mat}

theorem answer_none {n ops} (h : ∀ e, r.nonces n = some e → e.bound = none) :
    answer P a n ops r = pure (.error .ownCommitment, r) := by
  unfold answer; split
  next e => cases h _ e
  · rfl
/-- Two records that agree on the share and on the bound nonce give one reply and take one change. -/
theorem answer_pair (o : (x : Point I.PK P.b) → x.Ans) {n ops k e β op' ns} (ho : r.opened = some k) (hn : r.nonces n = some e)
    (hb : e.bound = some β) (hn' : ns n = some e) :
    let r' : Run I.PK P.b := { r with op := op', nonces := ns }
    (eval o (answer P a n ops r')).1 = (eval o (answer P a n ops r)).1 ∧
      ((eval o (answer P a n ops r)).2 = r ∧ (eval o (answer P a n ops r')).2 = r' ∨ ∃ le an,
      (eval o (answer P a n ops r)).2 = { r with nonces := update r.nonces n none, spent := e :: r.spent, ledger := le, answered := an } ∧
      (eval o (answer P a n ops r')).2 = { r' with nonces := update ns n none, spent := e :: r.spent, ledger := le, answered := an }) := by
  obtain ⟨y, op, cm, _⟩ := e
  cases hb
  simp only [answer, ho, hn, hn']
  by_cases h1 : ops.length ≠ P.T
  · rw [if_pos h1, if_pos h1]; exact ⟨rfl, .inl ⟨rfl, by rw [← ho]; rfl⟩⟩
  rw [if_neg h1, if_neg h1]
  by_cases h2 : ¬ r.answered < r.count
  · rw [if_pos h2, if_pos h2]; exact ⟨rfl, .inl ⟨rfl, by rw [← ho]; rfl⟩⟩
  rw [if_neg h2, if_neg h2, eval_bind, eval_bind]
  generalize eval o ((k.S.zip ops).mapM fun x => G (.nonce k.kid x.1 x.2)) = got
  by_cases h3 : got.map (·.1) ≠ β.ds
  · rw [if_pos h3, if_pos h3]; exact ⟨rfl, .inr ⟨_, _, rfl, rfl⟩⟩
  rw [if_neg h3, if_neg h3, eval_bind, eval_bind]
  generalize eval o (challengeOf hashH β.mu _) = x
  by_cases h4 : ¬ ∀ j, r.ledger j + worst * (r.count - r.answered - 1) + charge x.2 j ≤ P.B * 2 ^ 32
  · rw [if_pos h4, if_pos h4]; exact ⟨rfl, .inr ⟨_, _, rfl, rfl⟩⟩
  · rw [if_neg h4, if_neg h4, eval_pure, eval_pure]; exact ⟨rfl, .inr ⟨_, _, rfl, rfl⟩⟩
theorem asked_answer {o : (x : Point I.PK P.b) → x.Ans} {n ops k y op cm β z} (ho : r.opened = some k)
    (hn : r.nonces n = some ⟨y, op, cm, some β⟩) (ok : (eval o (answer P a n ops r)).1 = .ok z) {x} (m : x ∈ k.S.zip ops) :
    .nonce k.kid x.1 x.2 ∈ asked o (answer P a n ops r) := by
  simp only [answer, ho, hn] at ok ⊢
  by_cases h1 : ops.length ≠ P.T
  · rw [if_pos h1] at ok; cases ok
  rw [if_neg h1] at ok ⊢
  by_cases h2 : ¬ r.answered < r.count
  · rw [if_pos h2] at ok; cases ok
  rw [if_neg h2, asked_bind]
  exact List.mem_append_right _ (asked_mapM o _ m (List.mem_singleton_self _))

theorem follows_answer (h : Match g (Exposed s.2) u s c d st) (ℓ n ops) :
    Follows g u s.1.1 (left g u (boxHost P I U (.answer ℓ n ops) s) c)
      (right' g (coreHost P I U u s.1.1 (.answer ℓ n ops) d) (s.1.1, st)) := by
  simp only [boxHost, coreHost]
  rw [plain, Plan.step, Plan.right_bind, right_generic]
  by_cases off : ∀ r, s.2.runs ℓ = some r → r.p ∈ s.2.corrupt
  · rw [host, host, onRun_off off, onRun_off (h.off off)]
    exact (PMF.pure_map ..).symm ▸ (PMF.pure_bind ..).symm ▸ follows_pure rfl h
  obtain ⟨r, hr, hp⟩ : ∃ r, s.2.runs ℓ = some r ∧ r.p ∉ s.2.corrupt := by simpa using off
  obtain ⟨r', hr', w⟩ := h.pair hr
  have wp : r'.p = r.p := (congrArg Run.p w :)
  obtain ⟨L, el, cl⟩ := left_eval g u (noDraw_answer (a := s.1.1) n ops r) c
  obtain ⟨same, wq⟩ := both (o := seen g c.cells) (m := id) (answer_wipe (a := s.1.1) n ops) w
  rw [host, host, via_onRun hr hp, via_onRun hr' (by rw [h.same.2.1, wp]; exact hp), Functor.map_map, Hop.via_map, left_map, el,
    PMF.pure_map, fixed_map, h.cells, fixed_eval _ (noDraw_answer n ops r'), PMF.pure_map, PMF.pure_map, PMF.pure_bind]
  dsimp only
  by_cases l : L
  · exact .lost fun y hy => by rw [PMF.mem_support_pure_iff] at hy; subst hy; exact .inl l
  have kp := leaves_fixed (seen g c.cells) (keeps_answer (a := s.1.1) n ops r) _
    (by rw [fixed_eval _ (noDraw_answer n ops r), PMF.mem_support_pure_iff])
  have mk : r.made ≤ (eval (seen g c.cells) (answer P s.1.1 n ops r)).2.made := by
    rcases eval_answer (a := s.1.1) (seen g c.cells) n ops r with ⟨e, he⟩ | ⟨_, _, _, _, _, -, -, -, ⟨e, he⟩ | ⟨-, -, he⟩⟩ <;> rw [he]
  have used {α : Type} {f : ℕ → Option α} {k e} (c : update f n none k = some e) : k ≠ n ∧ f k = some e := by
    by_cases ne : k = n
    · subst ne; rw [update_self] at c; cases c
    · exact ⟨ne, (update_of_ne ne ..).symm.trans c⟩
  by_cases mine : ℓ = u
  swap
  · have ot := ((h.flag L).others ℓ r r' mine hr hr').free (Y' := fun _ => False) (not_exposed hr hp) fun _ => id
    have key : (eval (seen g c.cells) (answer P s.1.1 n ops r')).1 = (eval (seen g c.cells) (answer P s.1.1 n ops r)).1 ∧
        Other (fun _ => False) s.1.1 ℓ (eval (seen g c.cells) (answer P s.1.1 n ops r)).2
          (eval (seen g c.cells) (answer P s.1.1 n ops r')).2 { c with lost := L } d := by
      obtain ⟨s', op', ns, sp, rfl, hns⟩ := wipe_cases w
      by_cases b : ∀ e, ns n = some e → e.bound = none
      · rw [answer_none b, answer_none fun e c => ?_]
        · exact ⟨rfl, ot⟩
        obtain ⟨y, op, k⟩ := wipe_some ((hns n).trans (congrArg _ c))
        exact (b _ k :)
      obtain ⟨e, hn', hb⟩ : ∃ e, ns n = some e ∧ e.bound ≠ none := by simpa using b
      obtain ⟨-, o, ho, -⟩ := ot.held' n e hn'
      obtain ⟨β, hβ⟩ := Option.ne_none_iff_exists'.1 hb
      obtain rfl : r.s = s' := (ot.shown (.inl (by rw [ho]; exact Option.some_ne_none _))).1
      obtain rfl : r.spent = sp := ot.spent
      obtain ⟨e1, ⟨e2, e3⟩ | ⟨le, an, e2, e3⟩⟩ := answer_pair (r := r) (a := s.1.1) (ops := ops) (op' := op') (seen g c.cells) ho
        (ot.shown' n e hn' (.inl hb)) hβ hn'
      · exact ⟨e1, by rw [e2, e3]; exact ot⟩
      · refine ⟨e1, ?_⟩
        rw [e2, e3]
        exact ⟨rfl, ot.shown, ot.held, fun k e c b => (update_of_ne (used c).1 ..).trans (ot.shown' k e (used c).2 b),
          fun k e c => ot.held' k e (used c).2⟩
    have M := (h.flag L).record hr hp kp mk wq (fun _ => key.2) fun e => absurd e mine
    rw [key.1]
    cases (eval (seen g c.cells) (answer P s.1.1 n ops r)).1 with
    | ok z => dsimp only; rw [if_pos mine]; exact follows_pure rfl M
    | error e => exact follows_pure rfl M
  subst mine
  obtain ⟨D, msgs, lv⟩ := (h.flag L).live r hr
  have rec' (D') (k : Live g ℓ s.1.1 (eval (seen g c.cells) (answer P s.1.1 n ops r)).2 s.2.log { c with lost := L } d st D' msgs) :=
    (h.flag L).record hr hp kp mk wq (fun c => absurd rfl c) fun _ => ⟨D', msgs, k⟩
  rcases eval_answer (a := s.1.1) (seen g c.cells) n ops r with ⟨e, he⟩ | ⟨o, y, op, cm, β, ho, hn, len, ⟨e, he⟩ | ⟨hd, rule, he⟩⟩
  · have M := rec' D (by rw [he]; exact lv)
    rw [he] at same M ⊢
    rw [refused same]; exact follows_pure rfl M
  · have M := rec' D (by
      rw [he]
      exact ⟨lv.closed, lv.opened, fun k e c => lv.nonces k e (used c).2, fun k k' e e' c hb c' hb' =>
        lv.slots k k' e e' (used c).2 hb (used c').2 hb', lv.unused, lv.light, lv.ledger, lv.early, lv.log⟩)
    rw [he] at same M ⊢
    rw [refused same]; exact follows_pure rfl M
  obtain ⟨-, o', ho', -, bound⟩ := lv.nonces n _ hn
  obtain rfl := Option.some.inj (ho.symm.trans ho')
  obtain ⟨a1, a2, a3, a4, pd, a5, a6⟩ := bound β rfl
  obtain ⟨-, b2, b3, -⟩ := lv.opened o ho
  obtain ⟨sl, rise, -, mem⟩ := ((h.good ℓ r hr).2.2.2 o ho).1
  have clean (x) (m : x ∈ o.S.zip ops) := (cl l).2 _ (asked_answer ho hn (congrArg Prod.fst he) m)
  have key := turned_at (val := fun j op => cellAt g c.cells (.nonce o.kid j, op)) (pad := fun j => padNow g d (.nonce o.kid j))
    (own := pd) β.g rise mem (len.trans sl.symm) hd (fun x m ne => pad_clean h hr ne (clean x m)) fun op k =>
      let ⟨e, m⟩ := own_digest mem k hd a1; (clean _ m pd (by rw [show (cellAt g c.cells (.nonce o.kid r.i, op)).1 = cm from e]; exact a5)).symm
  have ch : chAt (seen g c.cells) β.mu (steered P.R s.1.1.2 (dec (β.sum - turned β.g
      (((o.S.zip ops).map fun x => seen g c.cells (.nonce o.kid x.1 x.2)).map (·.2))))) = chOf g d s.1.1.2 o (r.place o.S) β pd := by
    rw [chOf, sub_sub, ch_bare]
    exact congrArg (fun z => chAt (bare g) β.mu (steered P.R s.1.1.2 (dec (β.sum - z)))) key
  simp only [ch] at rule he
  generalize chOf g d s.1.1.2 o (r.place o.S) β pd = ch' at rule he a6
  have fits (j) : load st.sessions (d.slots n) j ≤ (signer P).B * 2 ^ 32 :=
    load_of_rule lv.light lv.ledger.1 a2 a3 a6 (lv.ledger.2.2 j) (by rw [lv.ledger.2.1]; exact rule j)
  have ans : right' g (core P I (.answer (d.slots n))) (s.1.1, st) =
      .pure (some (rot (turn β.g (r.place o.S)) y.1 + scale ch' (rot (turn o.r (r.place o.S)) r.s.1)), s.1.1, st) := by
    rw [right_core, coreStep, fixed_map, lateStep]
    · simp only [ShortLived.step, a6, fixed_pure, PMF.pure_map]
      rw [if_pos fits, b2, b3]
    · exact fun _ _ c => nomatch c
  have M := rec' (insert (d.slots n) D) (by
    rw [he]
    refine ⟨lv.closed, lv.opened, fun k e c => ?_, fun k k' e e' c hb c' hb' => lv.slots k k' e e' (used c).2 hb (used c').2 hb',
      lv.unused, lv.light, ⟨insert_subset (mem_range.2 a2) lv.ledger.1, by rw [card_insert_of_notMem a3, lv.ledger.2.1],
      fun j => ?_⟩, lv.early, lv.log⟩
    · obtain ⟨l, o', ho', n1, n2⟩ := lv.nonces k e (used c).2
      refine ⟨l, o', ho', n1, fun β' hβ => ?_⟩
      obtain ⟨c1, c2, c3, c4⟩ := n2 β' hβ
      refine ⟨c1, c2, fun m => (mem_insert.1 m).elim (fun q => (used c).1 ?_) c3, c4⟩
      exact lv.slots k n e _ (used c).2 (by rw [hβ]; exact Option.some_ne_none _) hn (Option.some_ne_none _) q
    · rw [sum_insert a3, a6, Option.elim_some, add_comm]
      exact add_le_add (lv.ledger.2.2 j) le_rfl)
  rw [he] at same M ⊢
  cases e : (eval (seen g c.cells) (answer P s.1.1 n ops r')).1 with
  | error e' => rw [e] at same; cases same
  | ok z =>
    dsimp only
    rw [if_neg (not_not.2 rfl), Plan.right_bind, ans, PMF.pure_bind]
    exact follows_pure rfl M
end Nilas.Steps
