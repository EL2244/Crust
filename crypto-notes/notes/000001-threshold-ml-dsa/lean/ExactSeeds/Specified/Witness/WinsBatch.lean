import SeedEngine.Specified.Witness.PassesAbove
import SeedEngine.Proof.HonestIdeal
/-! # The honest batch up to Verdict, on streams that no test refuses -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Common Finset Function Classical Setting
open SeedEngine.Proof.Honest SeedEngine.Proof.Game
open Keyed.Proof (IsFix)
variable {G : Setting} [G.Chosen] {X : G.Profile} {I : Intake G} {N : G.Matching} {p : G.Plan} {wrap : G.H → ℕ → G.Msg → G.Str}

variable (X p wrap) in
/-- Join, the rounds and the replies to Verdict. The mark says that these were given. -/
def toVerdict (x : Opened G) : Prog G.Call (Call.Ans G) (G.Dg × G.Replies × Bool) := do
  let P := p.prog
  let mac (j v : G.H) := if p.Honest j then ((x.2.2 j).map (·.2 v)).getD 0 else p.known.join x.2.1 j v
  let o ← p.sends X x.1 ⟨x.2.1, []⟩ (fun v => call (Call.join v 1 (∑ j ∈ P.targets.erase v, mac j v) (p.first v)))
    fun j => p.first j (P.early j (Program.held j (p.known.src x.2.1)))
  let y ← rounds X p wrap x.1 P.last ⟨x.2.1, []⟩ o 0
  match y.2 with
  | none => pure (x.2.1, y.1, false)
  | some z => (fun _ => (x.2.1, y.1, true)) <$> p.ask () fun w => call (Call.verdict w 1 (∑ j, (z.2 j).toward w))
variable (p) in
/-- The reads of the results. -/
def results (z : G.Dg × G.Replies × Bool) : Prog G.Call (Call.Ans G) (Outcome G) :=
  if z.2.2 then (z.1, z.2.1, ·) <$> p.ask none fun w => call (Call.result w 1) else pure (z.1, z.2.1, fun _ => none)
theorem finishing_eq (x : Opened G) : finishing X p wrap x = toVerdict X p wrap x >>= results p := by
  simp only [finishing, toVerdict, LawfulMonad.bind_assoc]
  iterate 2 refine bind_congr fun _ => ?_
  split <;> simp [closing, results, *]
variable (X p wrap) in
/-- The batch up to Verdict. -/
def untilVerdict : Prog G.Call (Call.Ans G) (G.Dg × G.Replies × Bool) := opening p >>= toVerdict X p wrap

omit [G.Chosen] in
theorem calls_first {Q α β : Type} {R : Q → Type} {q : Prog Q R α} {g : α → Prog Q R β} {o n} (h : (q >>= g).Calls o n) : q.Calls o n := by
  induction q generalizing n with
  | ret a => trivial
  | draw l u ih => exact fun b => ih b (h b)
  | ask c u ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem untilVerdict_count (hP : p.prog.Shape X) (o : G.Call → Bool) : (untilVerdict X p wrap).Calls o p.calls := by
  let n := Fintype.card G.H
  have op : (opening p).Calls o (Fintype.card ((s : G.S) × G.Las s) * 1 + (n * 1 + (1 + n * 1))) := by
    refine .bind (inTurn_calls fun l => ?_) fun _ => .bind (ask_calls _ fun _ => .call_one _) fun _ => .bind (.call_one _) fun _ =>
      .map (ask_calls _ fun _ => .call_one _)
    cases p.lasting l.1 l.2
    exacts [trivial, .call_one _]
  have fi (x) : (toVerdict X p wrap x).Calls o (n * (2 + n * parts G.deep) +
      (p.prog.last * ((n + 1) * (2 + n * parts G.deep)) + n * 1)) := by
    refine .bind (sends_calls hP (fun _ => .call_one _) _) fun _ => .bind (rounds_count hP ..) fun y => ?_
    rcases y with ⟨a, _ | z⟩
    · trivial
    · exact .map (ask_calls _ fun _ => .call_one _)
  refine .bind_le op fi ?_
  unfold Plan.calls
  nlinarith [Nat.zero_le (n * parts G.deep), Nat.zero_le (n * Fintype.card G.Place)]
/-- The batch has one name. -/
theorem untilVerdict_names : Few Call.taken 1 (untilVerdict X p wrap) ∅ := by
  have ho : ∀ c r, (Call.taken (G := G) c r).isSome → startsOn (fun _ => true) c := fun c r h => by
    cases c <;> first | rfl | exact absurd h (by simp [Call.taken])
  have round {t} (ν n v s a) : (rounds X p wrap ν n v s a).Calls (startsOn t) 0 := by
    induction n generalizing v s a with
    | zero => trivial
    | succ n ih =>
      refine .bind (b := 0) (hashing_none _) fun y => ?_
      cases y
      exacts [trivial, .bind (b := 0) (sends_none (fun _ => .call_zero rfl _) _) fun _ => ih ..]
  simp only [untilVerdict, opening, LawfulMonad.bind_assoc]
  refine .bind ho (inTurn_calls (m := 0) fun l => ?_) fun _ =>
    .bind ho (ask_calls (m := 0) _ fun j => .call_zero (x := Call.draw j) rfl _) fun d => ?_
  · cases p.lasting l.1 l.2
    exacts [trivial, .call_zero rfl _]
  refine (Few.only (x := p.name fun j => (d j).getD (p.salt j))
    (o := startsOn fun y => y ≠ p.name fun j => (d j).getD (p.salt j)) (fun c r y e ne => ?_) ?_).mono (empty_subset _) le_rfl
  · cases c with
    | start i x a => cases r <;> cases e; simpa [startsOn] using ne
    | _ => cases e
  · refine .bind (a := 0) (b := 0) (.call_zero rfl _) fun _ => .bind (b := 0) (a := 0)
      (.map (ask_calls (m := 0) _ fun _ => .call_zero (by simp [startsOn]) _)) fun _ =>
      .bind (b := 0) (sends_none (fun _ => .call_zero rfl _) _) fun _ => .bind (b := 0) (round ..) fun y => ?_
    rcases y with ⟨a, _ | z⟩
    · trivial
    · exact .map (ask_calls (m := 0) _ fun _ => .call_zero rfl _)
/-- The batch makes only these calls. -/
theorem untilVerdict_only (none₁ : ∀ s l, p.lasting s l = none) {o : G.Call → Bool} (h₁ : ∀ z, o (.hash z) = false)
    (h₂ : ∀ j, o (.draw j) = false) (h₃ : ∀ j x v, o (.start j x v) = false) (h₄ : ∀ j n y v, o (.join j n y v) = false)
    (h₅ : ∀ j n y v, o (.reply j n y v) = false) (h₆ : ∀ j n y, o (.verdict j n y) = false) : (untilVerdict X p wrap).Calls o 0 := by
  have turn {ι γ : Type} [Fintype ι] {f : ι → Prog G.Call (Call.Ans G) γ} (h : ∀ i, (f i).Calls o 0) :
      (inTurn f).Calls o 0 := .map (.each (a := 0) fun _ => h _)
  have ask {γ : Type} {z : γ} {f} (h : ∀ i, (f i).Calls o 0) : (p.ask z f).Calls o 0 := turn fun _ => .ite (h _) trivial
  have hash {γ : Type} (q : Prog G.Hash (Hash.Ans G) γ) : (hashing q).Calls o 0 :=
    via_none (k := fun z => call (R := Call.Ans G) (Call.hash z)) (fun z => .call_zero (h₁ z) _) q
  have sends {ν v f y} (h : ∀ i, (f i).Calls o 0) : (p.sends X ν v f y).Calls o 0 :=
    turn fun _ => .ite (h _) (.ite (hash _).map trivial)
  have round (ν n v s a) : (rounds X p wrap ν n v s a).Calls o 0 := by
    induction n generalizing v s a with
    | zero => trivial
    | succ n ih =>
      refine (hash _).bind (b := 0) fun y => ?_
      cases y
      exacts [trivial, (sends fun _ => .call_zero (h₅ ..) _).bind (b := 0) fun _ => ih ..]
  have seq {α β : Type} {q : Prog G.Call (Call.Ans G) α} {f : α → Prog G.Call (Call.Ans G) β} (h : q.Calls o 0)
      (k : ∀ x, (f x).Calls o 0) : (q >>= f).Calls o 0 := h.bind k
  refine seq (seq (turn fun l => by rw [none₁]; trivial) fun _ => seq (ask fun j => .call_zero (h₂ j) _) fun d =>
    seq (.call_zero (h₁ _) _) fun rid => .map (ask fun j => .call_zero (h₃ ..) _)) fun x => ?_
  refine seq (sends fun j => .call_zero (h₄ ..) _) fun s => seq (round ..) fun y => ?_
  split
  · trivial
  · exact .map (ask fun j => .call_zero (h₆ ..) _)

variable {hid : G.Table} {σ : Type} {H : (c : G.Call) → σ → PMF (Call.Ans G c × σ)} {abs : σ → G.Real} {J : σ → Prop}
  {g : (z : G.Hash) → Hash.Ans G z} {s : σ}
theorem finishing_at (A : Acts X I H abs J p.prog g) (ok : G.Ok) (hP : p.prog.Good N X) (fits : p.Fits X) (hw : Wraps p wrap I)
    (miss : ∀ r d e, ¬ Hits p.prog r (p.prog.coins r (g (.chain r d e)).2)) {x : Opened G}
    (no : ∀ a, ¬ p.Refused ((hid.mix p.known).src x.2.1) a) (hs : Stands p hid abs J s) (b3 : Waiting p hid x (abs s)) :
    ∀ r ∈ (lawWith H (finishing X p wrap x) s).support, p.Passed ((hid.mix p.known).src x.2.1) r.1.1 r.1.2.1 r.1.2.2 := by
  intro r hr
  obtain ⟨ν, rid, b⟩ := x
  obtain ⟨o, ho, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨g4, rd⟩ := sends_all A (v := ⟨rid, []⟩) (a := 0) _ _ (fun j l => l.2.2 1 = .joining (p.live ν j ⟨rid, []⟩))
    (fun j hj => by rw [held_known (hid := hid) ok hj]; rfl)
    (fun w hw s hs (hu : (abs s).runs w 1 = _) r hr => by
      obtain ⟨i, hx⟩ := A.call hs.inv (fun ⟨_, e⟩ => nomatch e)
        (fun Q e => by simp only [Call.program, hu] at e; exact (Option.some.inj e).symm) hr
      simp only [taken, engine, hu] at hx
      rw [if_pos (by
        refine sum_congr rfl fun j hj => ?_
        by_cases c : p.Honest j
        · rw [if_pos c, show b j = _ from (b3 j c).1, hs.table]
          exact if_pos ⟨hw.1, (ne_of_mem_erase hj).symm⟩
        · rw [if_neg c, hs.table]
          exact (mix_join (by_contra fun n => c ⟨mem_of_mem_erase hj, n⟩) _ _).symm)] at hx
      obtain ⟨x1, h1, hx⟩ := mem_lawWith_seq.1 hx
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj (mem_lawWith_pure.1 hx)
      obtain ⟨e₁, e₃⟩ := Prod.mk.inj e₁
      refine ⟨i, 0, _, x1.1, ?_, e₁, e₃⟩
      have z : gotTo p (0 : G.Replies) w (View.len (⟨rid, []⟩ : G.View)) = fun _ => none := funext fun y => if_neg fun c => by
        have := idle_of_zero hP.shape (Nat.le_zero.1 c.2)
        simp only [Program.target, this] at c
        cases c.1
      rw [entryAt, ← hs.table (P := p.prog), z]
      rw [show x1 = (x1.1, full g) from Prod.ext rfl e₂.symm] at h1
      exact h1) hs (fun j hj => (b3 j hj).2) o ho
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨-, k⟩ | ⟨v, o', e, el, ep, al, hs, rd⟩ :=
    rounds_all A ok hP.shape fits hw miss (rid := rid) _ (zero_add _) rfl (along_first hP.shape _) g4 rd y hy
  · exact absurd k (no _)
  rw [e] at hr
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
  subst ep
  exact closing_all A ok hP fits el al (fun l => by_contra fun c => no _ (.inr ⟨follows_depth hP.shape al el, l, c⟩)) hs rd z hz

/-- Among honest holders the batch passes on the values of the table, and the runs hold the results. -/
theorem untilVerdict_all (hon : G.corrupt = ∅) {t : G.Table} (A : Acts X I H abs J p.prog g) (ok : G.Ok) (hP : p.prog.Good N X)
    (fits : p.Fits X) (hw : Wraps p wrap I) (miss : ∀ r d e, ¬ Hits p.prog r (p.prog.coins r (g (.chain r d e)).2))
    (no : ∀ rid a, ¬ p.Refused (t.src rid) a) (hs : J s) (first : abs s = { Real.first t with known := some fun _ => t }) :
    ∀ r ∈ (lawWith H (untilVerdict X p wrap) s).support, ∃ rid out, p.Passed (t.src rid) r.1.1 r.1.2.1 out ∧
      ∀ j, p.Honest j → out j = ((abs r.2).runs j 1).result := by
  intro r hr
  let p' : G.Plan := { p with known := t }
  have fits' : p'.Fits X := ⟨fits.parse, fits.fresh, fits.allowed, fits.needs, fits.shared, fits.read, fits.back⟩
  obtain ⟨⟨⟨ν, rid, b⟩, u⟩, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨st, wt⟩ := opening_all (p := p') A fits' hs first _ hx
  have jr : J r.2 := lawWith_inv A.keep _ st.inv r hr
  obtain ⟨y, hy⟩ := (lawWith H (results p r.1) r.2).support_nonempty
  have full : y ∈ (lawWith H (finishing X p' wrap (ν, rid, b)) u).support := by
    rw [← finishing_congr (p := p) (t := p.known) (t' := t) hP.shape fun j hj => absurd (hon ▸ hj) (notMem_empty j)]
    exact finishing_eq (p := p) _ ▸ mem_lawWith_seq.2 ⟨r, hr, hy⟩
  have pass := finishing_at (p := p') (hid := t) A ok hP fits' hw miss (fun a => by rw [Keyed.Proof.mix_self]; exact no rid a) st wt y full
  rw [show (t.mix p'.known) = t from Keyed.Proof.mix_self t] at pass
  unfold results at hy
  split_ifs at hy
  · obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hy
    refine ⟨rid, x.1, pass, (inTurn_support _ (fun v => J v ∧ abs v = abs r.2) (fun _ _ => True)
      (fun j b _ => p.Honest j → b = ((abs r.2).runs j 1).result) (fun j v hv _ w hw => ?_) ⟨jr, rfl⟩ (fun _ => trivial) x hx).2⟩
    split_ifs at hw with c
    · obtain ⟨i, e₁, e₂⟩ := A.pure (c := .result j 1) hv.1 (fun ⟨_, e⟩ => nomatch e) (fun _ e => by cases e) rfl hw
      exact ⟨⟨i, e₂.trans hv.2⟩, fun _ => hv.2 ▸ e₁, fun _ _ => ⟨id, fun _ => id⟩⟩
    · obtain rfl := mem_lawWith_pure.1 hw
      exact ⟨hv, fun k => absurd k c, fun _ _ => ⟨id, fun _ => id⟩⟩
  · obtain rfl := mem_lawWith_pure.1 hy
    obtain ⟨a, b', d, y, e, out⟩ := pass
    exact ⟨rid, fun j => ((abs r.2).runs j 1).result, ⟨a, b', d, y, e, fun j hj => nomatch out j hj⟩, fun _ _ => rfl⟩
end SeedEngine.Specified.Witness
