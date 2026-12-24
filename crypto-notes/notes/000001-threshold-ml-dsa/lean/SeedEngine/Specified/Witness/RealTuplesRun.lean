import SeedEngine.Witness.GameNoRow
/-! # The engine as specified: a run in which each tuple of coins is zero

The program of `SeedEngine.Witness.GameNoRow` draws a residue, keeps its square and reads its coins from the tuple. If each answer of the chain
holds zeros there, each weight is zero, and two honest holders pass with points of the square plus 1. -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Common Finset Function Classical Setting Proof.Promise SeedEngine.Witness SeedEngine.Witness.Small
open NoRow (D X square ask mac term toward name value none₀ Next next_put drawn)

/-- The calls of the environment after it has named the known streams. -/
def realRest : Prog D.Call (Call.Ans D) Prop := do
  let a ← ask (.draw 1)
  let b ← ask (.draw 2)
  let c ← ask (.draw 3)
  let m₁ ← ask (.start 1 (name a b c) 0)
  let m₂ ← ask (.start 2 (name a b c) 0)
  let m₃ ← ask (.start 3 (name a b c) 0)
  let s₁ ← ask (.join 1 1 (mac m₂ 1 + mac m₃ 1) fun _ => ())
  let s₂ ← ask (.join 2 1 (mac m₁ 2 + mac m₃ 2) fun _ => ())
  let _ ← ask (.join 3 1 (mac m₁ 3 + mac m₂ 3) fun _ => ())
  let v₁ ← ask (.reply 1 1 (term s₁ + term s₂ + 1) ())
  let v₂ ← ask (.reply 2 1 (term s₁ + term s₂ + 1) ())
  let v₃ ← ask (.reply 3 1 (term s₁ + term s₂ + 1) ())
  let _ ← ask (.verdict 1 1 (toward v₂ 1 + toward v₃ 1))
  let _ ← ask (.verdict 2 1 (toward v₁ 2 + toward v₃ 2))
  let r₁ ← ask (.result 1 1)
  let r₂ ← ask (.result 2 1)
  pure (∃ rid o₁ o₂, m₁.map Prod.fst = some rid ∧ m₂.map Prod.fst = some rid ∧ m₃.map Prod.fst = some rid ∧
    r₁ = some o₁ ∧ r₂ = some o₂ ∧ value o₁ o₂ false ≠ value o₁ o₂ true * value o₁ o₂ true)

/-- The environment, which names the tables kn. -/
def realAttack (kn : D.Program → D.Table) : Prog D.Call (Call.Ans D) Prop := ask (.fix kn) >>= fun _ => realRest

/-- The table holds each answer of the chain, with zeros in the tuple. -/
def RealZero (T : Tb D) : Prop := ∀ r g e, ∃ a, T (.chain r g e) = some a ∧ a.2.1 = 0

/-- A larger table keeps this. -/
theorem RealZero.grows {T T' : Tb D} (h : RealZero T) (g : Grows T T') : RealZero T' := fun r d e =>
  let ⟨a, k, z⟩ := h r d e
  ⟨a, g _ _ k, z⟩

/-- The program has one round. -/
theorem real_last : square.last = 1 := by simp [Program.last, Program.closing, Program.span, Program.height]

/-- With the coin zero each tested value is zero. -/
theorem real_blinded (o W v b) (hv : (Seen.step v 1).coins = 0) : square.blinded (.odd ()) o W v b = 0 := by
  have row : ∀ l, square.omega (.odd ()) v l = 0 := fun l => by
    rw [Program.omega, show (Seen.step v square.depth).coins = 0 from hv]
    simp
  have : ∀ i s, square.tested (.odd ()) o W v i s = 0 := fun i s => by
    rcases i with _ | i
    · exact if_neg NoRow.not_linked
    · rw [Program.tested, if_neg (by simp [Program.Folds])]
      split_ifs
      · rw [List.sum_eq_zero, show (square.batch (.odd ()) o W v).Z s = 0 from neg_eq_zero.2 (List.sum_eq_zero ?_), sub_zero]
        · intro x hx
          obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
          simp [row]
        · intro x hx
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
          obtain ⟨l, -, ha⟩ := List.mem_flatMap.1 ha
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
          simp [row]
      · rfl
  simp [Program.blinded, this]

/-- A run with the salts ν, after Join. -/
def realRun (ν : Fin 4 → Dg) (v : D.View) (sent : D.Msg) : D.Live :=
  ⟨⟨square, ν, fun _ _ => default⟩, 0, fun _ _ => none, 0, 0, v, sent, fun _ => none⟩

/-- The reply that the string e holds. -/
def realReply (e : Z) : D.Msg := square.keep 1 fun | .prog _ => e | _ => 0

variable {s : D.Real} {T : Tb D} {i : D.H} {ν : Fin 4 → Dg} {rid : D.Dg}

/-- The step at Join. -/
theorem real_join {y Q tb} (ht : s.table square = tb) (hL : s.runs i 1 = .joining (realRun ν ⟨rid, []⟩ 0))
    (hy : y = ∑ j ∈ univ.erase i, tb.join rid j i)
    (h : ∀ s' m, m = (realRun ν ⟨rid, []⟩ 0).message tb i () 0 → Next s s' i (.live (realRun ν ⟨rid, []⟩ m)) → Q (.round m, s') T) :
    Ends (engine X (.join i 1 y fun _ => ()) s) T Q := by
  subst ht
  refine ends_join (X := X) hL rfl hy ?_
  rw [sending, if_pos (by exact real_last.ge)]
  exact h _ _ rfl (next_put s i _ rfl rfl)

/-- The step at the reply, which reads the coin zero. -/
theorem real_reply {e sent Q} (hz : RealZero T) (hL : s.runs i 1 = .live (realRun ν ⟨rid, []⟩ sent))
    (h : ∀ d T' s', T' (.chain 1 rid e) = some d → Grows T T' →
      let L := realRun ν (View.snoc ⟨rid, []⟩ (realReply e) (d.1, 0)) sent
      Next s s' i (.live L) → Q (.verdict fun w =>
        if i ∈ square.preparers ∧ w ∈ square.targets ∧ w ≠ i then L.toward X (s.table square) w i else 0, s') T') :
    Ends (engine X (.reply i 1 e ()) s) T Q := by
  refine ends_reply (X := X) hL rfl (fun _ => rfl) (show 0 < square.last from real_last.ge) rfl (fun x a o => ?_)
    (fun _ _ => trivial) fun d T' k g => ?_
  · cases x with
    | nbit j t _ => exact t.2.elim0
    | note j t => exact t.2.elim0
    | kbit j t _ => exact t.2.elim0
    | part j i => exact i.elim0
    | _ => cases o
  · obtain ⟨a, ka, za⟩ := hz 1 rid e
    obtain rfl : d = a := g.eq ka k
    obtain ⟨d₁, d₂, d₃⟩ := d
    obtain rfl : d₂ = 0 := za
    rw [sending, if_neg (by exact real_last.not_gt)]
    exact h _ T' _ k g (next_put s i _ rfl rfl)

/-- The step at Verdict. -/
theorem real_verdict {y e d sent Q} (hL : s.runs i 1 = .live (realRun ν (View.snoc ⟨rid, []⟩ (realReply e) d) sent))
    (hy : y (.odd ()) + (realRun ν (View.snoc ⟨rid, []⟩ (realReply e) d) sent).toward X (s.table square) i i (.odd ()) = 0)
    (h : ∀ s', Next s s' i (.passed rid ((realRun ν (View.snoc ⟨rid, []⟩ (realReply e) d) sent).result (s.table square) i)) →
      Q ((), s') T) : Ends (engine X (.verdict i 1 y) s) T Q :=
  ends_verdict (X := X) hL (show 1 = square.last from real_last.symm) (fun _ k => by cases k)
    (fun c hc => by rw [mem_singleton.1 hc]; exact hy) (h _ (next_put s i _ rfl rfl))

/-- The messages of Verdict are pads only, and those of the honest holders cancel. -/
theorem real_toward (t : D.Table) (e : Z) (g : D.Dg) (m₁ m₂ m₃ : D.Msg) (w : Fin 4) :
    let v := View.snoc ⟨rid, []⟩ (realReply e) (g, 0)
    (realRun ν v m₁).toward X (t.mix none₀) w 1 (.odd ()) + (realRun ν v m₂).toward X (t.mix none₀) w 2 (.odd ()) +
      (realRun ν v m₃).toward X (t.mix none₀) w 3 (.odd ()) = 0 := by
  intro v
  have ends : ∀ j, square.ends w j = univ.erase j := fun j => by simp [Program.ends]
  have z : ∀ j, (t.mix none₀).verdict v.now w s(j, 0) (.odd ()) = 0 := fun j => by
    simp only [Table.mix]; rw [if_neg fun k => (NoRow.quiet.1 k).2 rfl]; rfl
  have one (j m) : (realRun ν v m).toward X (t.mix none₀) w j (.odd ()) =
      ∑ l ∈ univ.erase j, signed j l ((t.mix none₀).verdict v.now w s(j, l) (.odd ())) :=
    (if_pos (mem_singleton_self _)).trans ((congrArg₂ (· + ·) ((if_pos (mem_univ j)).trans (real_blinded _ _ _ _ rfl))
      (congrArg (Finset.sum · _) (ends j))).trans (zero_add _))
  rw [one, one, one]
  exact NoRow.cancel (fun a => (t.mix none₀).verdict v.now w a (.odd ())) z

/-- The two honest messages sum to the true reply. -/
theorem real_terms (t : D.Table) : let u := t.mix none₀
    (realRun ν ⟨rid, []⟩ 0).message u 1 () 0 (.prog ()) + (realRun ν ⟨rid, []⟩ 0).message u 2 () 0 (.prog ()) =
      drawn (u.src rid) * drawn (u.src rid) - ∑ U, (u.src rid U).2 := NoRow.terms_sum (ν := ν) t

/-- The values that the points give at a pass. -/
theorem real_value (u : D.Table) (e d m₁ m₂ b) :
    value ((realRun ν (View.snoc ⟨rid, []⟩ (realReply e) d) m₁).result u 1)
        ((realRun ν (View.snoc ⟨rid, []⟩ (realReply e) d) m₂).result u 2) b =
      if b then drawn (u.src rid) else ∑ U, (u.src rid U).2 + e := NoRow.value_eq (ν := ν) u e d m₁ m₂ b

/-- Each holder takes the request. -/
theorem real_fits {x : Name} (priv address t) :
    Request.Fits (G := D) ⟨square, x.salt, fun _ _ => x.source⟩ i (some (x.salt i)) priv address t :=
  ⟨mem_univ _, rfl, trivial, fun _ l => l.elim, nofun, fun _ _ _ _ _ _ => rfl⟩

/-- If known streams are zero and each tuple of the chain is zero, the event is sure in the engine on tables. -/
theorem real_runs (t : D.Table) (kn : D.Program → D.Table) (hm : t.mix (kn square) = t.mix none₀) (hz : RealZero T) :
    Runs (engine X) (realAttack kn) (begin t) T fun a _ _ => a := by
  refine runs_call.2 (ends_fix (X := X) (runs_call.2 ?_))
  refine ends_draw (X := X) (by decide) rfl fun a => runs_call.2 ?_
  refine ends_draw (X := X) (by decide) rfl fun b => runs_call.2 ?_
  refine ends_draw (X := X) (by decide) rfl fun c => runs_call.2 ?_
  dsimp only [begin]
  refine ends_start (X := X) rfl (real_fits (x := name (some a) (some b) (some c)) _ _ _) fun rid T₁ k₁ g₁ => runs_call.2 ?_
  dsimp only
  refine ends_start (X := X) rfl (real_fits (x := name (some a) (some b) (some c)) _ _ _) fun rid' T₂ k₂ g₂ => runs_call.2 ?_
  obtain rfl := g₂.eq k₁ k₂
  dsimp only
  refine ends_start (X := X) rfl (real_fits (x := name (some a) (some b) (some c)) _ _ _) fun rid T₃ k₃ g₃ => runs_call.2 ?_
  obtain rfl := g₃.eq k₂ k₃
  have z₃ := ((hz.grows g₁).grows g₂).grows g₃
  dsimp only [NoRow.mac, Option.map_some, Option.getD_some, Option.getD_none, Real.table]
  rw [if_pos (by decide), if_pos (by decide), if_pos (by decide), if_pos (by decide), if_pos (by decide), if_pos (by decide), hm]
  refine real_join (ν := (name (some a) (some b) (some c)).salt) (rid := rid) (tb := t.mix none₀) hm rfl
    (NoRow.join_sum t (by decide) (by decide)) fun s₁ m₁ h₁ n₁ => runs_call.2 ?_
  have t₁ : s₁.table square = t.mix none₀ := (congrFun n₁.table _).trans hm
  refine real_join (ν := (name (some a) (some b) (some c)).salt) (rid := rid) t₁ (n₁.other 2 (by decide))
    (NoRow.join_sum t (by decide) (by decide)) fun s₂ m₂ h₂ n₂ => runs_call.2 ?_
  have t₂ : s₂.table square = t.mix none₀ := (congrFun n₂.table _).trans t₁
  refine real_join (ν := (name (some a) (some b) (some c)).salt) (rid := rid) t₂
    ((n₂.other 3 (by decide)).trans (n₁.other 3 (by decide))) (NoRow.join_sum t (by decide) (by decide))
    fun s₃ m₃ _ n₃ => runs_call.2 ?_
  have t₃ : s₃.table square = t.mix none₀ := (congrFun n₃.table _).trans t₂
  have o₁ := (n₃.other 1 (by decide)).trans ((n₂.other 1 (by decide)).trans n₁.own)
  have o₂ := (n₃.other 2 (by decide)).trans n₂.own
  have he := (congrArg₂ (· + ·) (congrFun h₁ (.prog ())) (congrFun h₂ (.prog ()))).trans (real_terms t)
  clear n₁ n₂ h₁ h₂
  dsimp only [term]
  generalize he' : m₁ (.prog ()) + m₂ (.prog ()) + 1 = e
  refine real_reply z₃ o₁ fun d T₄ s₄ k₄ g₄ n₄ => runs_call.2 ?_
  refine real_reply (z₃.grows g₄) ((n₄.other 2 (by decide)).trans o₂) fun d' T₅ s₅ k₅ g₅ n₅ => runs_call.2 ?_
  obtain rfl := g₅.eq k₄ k₅
  refine real_reply ((z₃.grows g₄).grows g₅) ((n₅.other 3 (by decide)).trans ((n₄.other 3 (by decide)).trans n₃.own))
    fun d T₆ s₆ k₆ g₆ n₆ => runs_call.2 ?_
  obtain rfl := g₆.eq k₅ k₆
  have t₄ : s₄.table square = t.mix none₀ := (congrFun n₄.table _).trans t₃
  have t₅ : s₅.table square = t.mix none₀ := (congrFun n₅.table _).trans t₄
  have t₆ : s₆.table square = t.mix none₀ := (congrFun n₆.table _).trans t₅
  dsimp only [toward]
  refine real_verdict ((n₆.other 1 (by decide)).trans ((n₅.other 1 (by decide)).trans n₄.own)) (by
    rw [Pi.add_apply, if_pos (by decide), if_pos (by decide), t₄, t₅, t₆, ← real_toward t _ _ m₁ m₂ m₃ 1]; ring)
    fun s₇ n₇ => runs_call.2 ?_
  have t₇ : s₇.table square = t.mix none₀ := (congrFun n₇.table _).trans t₆
  refine real_verdict ((n₇.other 2 (by decide)).trans ((n₆.other 2 (by decide)).trans n₅.own)) (by
    rw [Pi.add_apply, if_pos (by decide), if_pos (by decide), t₃, t₅, t₇, ← real_toward t _ _ m₁ m₂ m₃ 2]; ring)
    fun s₈ n₈ => runs_call.2 ?_
  refine ends_result (X := X) (runs_call.2 (ends_result (X := X) (runs_pure.2 ?_)))
  dsimp only
  rw [n₈.own, n₈.other 1 (by decide), n₇.own, t₆, t₇]
  refine ⟨rid, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rw [real_value, real_value, ← he', he, if_neg Bool.false_ne_true, if_pos rfl]
  exact fun k => one_ne_zero (α := Z) (by linear_combination k)

/-- The event never comes in a use of the functionality, whatever tables the environment names. -/
theorem real_always (kn : D.Program → D.Table) (t) :
    Always X NoRow.matching (realAttack kn) (first t, fun _ => none) fun a _ => ¬ a := NoRow.ideal t

end SeedEngine.Specified.Witness
