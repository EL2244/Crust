import Faest.QAll
/-! `QRowsWitness` meets the hypotheses as `QRowsHold` and `QRowsHoldG` state them: in every row and mode, whatever the games are, the
conclusion is reached for the copy of any forger within the bounds. -/
open Faest Ctx

theorem advLe_mono {C : Ctx} {d α qs mode η a₂ a b₂ b} {F : C.QFam d α} {fin} (h : C.AdvLe qs mode η a₂ a F fin)
    (h₂ : a₂ ≤ b₂) (h₁ : a ≤ b) : C.AdvLe qs mode η b₂ b F fin :=
  ⟨by
    cases mode
    · exact Rat.le_trans h.1 h₂
    · exact fun l hl => Rat.le_trans (h.1 l hl) h₂
    · exact fun l hl J hJ => Rat.le_trans (h.1 l hl J hJ) h₂, Rat.le_trans h.2 h₁⟩

def sprLe (C : Ctx) {d : Nat} (F : C.QFam d (Bits × Bits)) (qs : Nat) : Prop :=
  C.advQSPR (C.qSprAdv F) ≤ (1 + 2 * C.P.lam * C.P.L * C.D * qs : Nat) / 2 ^ C.P.lam

def Reached (C : Ctx) (A : C.QForger) (r : QRow) (adv : (C : Ctx) → C.QForger → Rat)
    (advDet : (C : Ctx) → C.Key → C.QForger → Rat) (advSecret : (C : Ctx) → C.QForger → Rat) : Prop :=
  ∃ B, C.advQEUF B = 1 / 2 ^ C.P.lam * C.advQEUF A ∧ match r.game with
    | .rand => adv C B ≤ r.target C.P.lam
    | .det => advDet C 0 B ≤ r.target C.P.lam
    | .once => adv C B ≤ r.target C.P.lam ∧ advSecret C B ≤ r.target C.P.lam

theorem rows_reached {fin adv advDet advSecret} (mode : TreeMode) (r) (hr : r ∈ qRows) (s T b)
    (hT : (faest s T b).TablesOK) (hm : mode = .prp ↔ r.prp = true) (e) (he : r.logQ (faest s T b).P.lam = some e)
    (A) (hA : (faest s T b).QBounded A (qBudget (2 ^ e) (2 ^ r.lqs)) (2 ^ r.lqs)) (once : (faest s T b).QRepeats A 1)
    (rows : QRowsHoldG fin sprLe adv advDet advSecret ∨
      QRowsHold fin sprLe adv advDet advSecret ∧ (faest s T b).Unguessable (r.g (faest s T b).P.lam)) :
    Reached (faest s T b) A r adv advDet advSecret := by
  have row := rows.imp (· r hr s T b hT mode hm e he) fun x => And.intro (x.1 r hr s T b hT mode hm e he) x.2
  clear rows
  generalize faest s T b = C at *
  obtain ⟨B, hB, hR, hE, _, h, v⟩ := qRowsWitness C A
  obtain ⟨η, g, a⟩ := v r hr
  obtain ⟨win, find⟩ := h (qBudget (2 ^ e) (2 ^ r.lqs)) (2 ^ r.lqs) mode _ η
  have spr : (1 / 2 ^ C.P.lam : Rat) ≤ (1 + 2 * C.P.lam * C.P.L * C.D * 2 ^ r.lqs : Nat) / 2 ^ C.P.lam :=
    div_le_div_right' (Rat.pow_nonneg (by decide)) (by exact_mod_cast Nat.le_add_right 1 _)
  have up {α} {F : C.QFam B.d α} {fin} (w : C.AdvLe (2 ^ r.lqs) mode r.eta _ _ F fin) :=
    advLe_mono w (a (if r.prp then 4 else r.lf) (2 ^ e)) (a r.lf (2 ^ e))
  have W F hF := (fun w => And.intro (up w.1) <| And.intro (fun _ : C.P.em = true => Rat.le_trans w.2.1 (a r.lf (2 ^ e))) <|
    And.intro (Rat.le_trans w.2.2.1 spr) (Rat.le_trans w.2.2.2 g)) (win F hF (fin C))
  have W' F hF := (fun w => And.intro w.1 (And.intro w.2.1 w.2.2.1)) (W F hF)
  have Fd F hF := (fun w => And.intro (up w.1) (Rat.le_trans w.2 g)) (find (2 ^ e) F hF)
  refine ⟨B, hE, ?_⟩
  rcases row with row | ⟨row, hg⟩
  · have row := row B (hB _ _ hA)
    cases hg : r.game <;> simp only [hg] at row ⊢
    · exact row (W _ (by simp)) (Fd _ (by simp))
    · exact row (W _ (by simp)) (Fd _ (by simp)) 0
    · exact ⟨row.1 (hR _ once) (W _ (by simp)), row.2 (W _ (by simp))⟩
  · have row := row B (hB _ _ hA) hg
    cases hg : r.game <;> simp only [hg] at row ⊢
    · exact row (W' _ (by simp)) (Fd _ (by simp)).1
    · exact row (W' _ (by simp)) (Fd _ (by simp)).1 0
    · exact ⟨row.1 (hR _ once) (W' _ (by simp)), row.2 (W' _ (by simp))⟩

/-- Ask for `n` signatures and compute their IVs, then query the oracle `t` classically `k` times, and output the IVs. -/
def readIVs (C : Ctx) (pk : PK C.P) (t : Tag) : (n k : Nat) → Bits → QProg C.WSig C.P.M 1 (Bits × Bits)
  | n + 1, k, ivs =>
    let msg := List.replicate n false
    .query (.sign msg) fun σ => .query (.ro ⟨.H20, C.z0 pk msg⟩) fun mu =>
      .query (.ro ⟨.H4, C.zH4 (Signature.read C.P (σ.getD [])).ivpre (mu.setWidth _)⟩) fun iv =>
        readIVs C pk t n k (toBits (iv.setWidth 128) ++ ivs)
  | 0, k + 1, ivs => .query (.ro ⟨t, []⟩) fun _ => readIVs C pk t 0 k ivs
  | 0, 0, ivs => .pure ([], ivs)

theorem query_counts {C : Ctx} {α P P' q c} {k : C.WSig.R q → QProg C.WSig C.P.M 1 α} (b) (e : P q = b)
    (h : ∀ r j, (k r).AtMost P P' j ↔ c ≤ j) (j) : (QProg.query q k).AtMost P P' j ↔ b.toNat + c ≤ j := by
  have r : C.WSig.R q := by cases q; exact (0 : C.Ans); exact none
  have all j : (∀ r, (k r).AtMost P P' j) ↔ c ≤ j := ⟨fun x => (h r _).1 (x r), fun x r => (h r _).2 x⟩
  rw [QProg.atMost_query, all, e]
  cases b <;> simp <;> omega

theorem readIVs_counts (C : Ctx) (pk t n k ivs) :
    (∀ u j, (readIVs C pk t n k ivs).AtMost (WQ.isRO u) (·.tag = u) j ↔ qBudget 0 n u + (if t = u then k else 0) ≤ j) ∧
    (∀ j, (readIVs C pk t n k ivs).AtMost WQ.isSign (fun _ => false) j ↔ n ≤ j) ∧
    ∀ msg j, (readIVs C pk t n k ivs).AtMost (WQ.isSignOf msg) (fun _ => false) j ↔
      (List.range n).countP (List.replicate · false == msg) ≤ j := by
  fun_induction readIVs C pk t n k ivs with
  | case1 n k ivs msg ih =>
    refine ⟨fun u j => ?_, fun j => ?_, fun m j => ?_⟩
    · refine (query_counts false rfl fun σ => query_counts (Tag.H20 = u) rfl fun mu => query_counts (Tag.H4 = u) rfl fun iv =>
        (ih σ mu iv).1 u) j |>.trans ?_
      cases u <;> simp [qBudget] <;> omega
    · refine (query_counts true rfl fun σ => query_counts false rfl fun mu => query_counts false rfl fun iv =>
        (ih σ mu iv).2.1) j |>.trans ?_
      simp; omega
    · refine (query_counts (msg == m) rfl fun σ => query_counts false rfl fun mu => query_counts false rfl fun iv =>
        (ih σ mu iv).2.2 m) j |>.trans ?_
      simp only [List.range_succ, List.countP_append, List.countP_singleton, msg]
      cases List.replicate n false == m <;> simp <;> omega
  | case2 k ivs ih =>
    refine ⟨fun u j => ?_, fun j => ?_, fun m j => ?_⟩
    · refine (query_counts (t = u) rfl (fun _ => ih.1 u) j).trans ?_
      by_cases e : t = u <;> simp [e] <;> omega
    · exact (query_counts false rfl (fun _ => ih.2.1) j).trans (by simp)
    · exact (query_counts false rfl (fun _ => ih.2.2 m) j).trans (by simp)
  | case3 ivs => exact ⟨fun u j => by cases u <;> simp [QProg.AtMost, qBudget], by simp [QProg.AtMost], by simp [QProg.AtMost]⟩

/-- The budget of the rows admits a forger that computes the IVs of all its signatures, on distinct messages. Its other
classical queries count towards `q`, whichever oracle they go to. -/
theorem ivs_fit_and_classical_queries_count (C : Ctx) (t : Tag) (q qs k : Nat) :
    let A : C.QForger := ⟨1, fun pk => readIVs C pk t qs k []⟩
    (C.QBounded A (qBudget q qs) qs ↔ k ≤ q) ∧ C.QRepeats A 1 := by
  refine ⟨⟨fun h => ?_, fun h pk => ⟨fun u => ((readIVs_counts C pk t qs k []).1 u _).2 ?_,
    ((readIVs_counts C pk t qs k []).2.1 _).2 (Nat.le_refl _)⟩⟩, fun pk msg => ((readIVs_counts C pk t qs k []).2.2 msg _).2 ?_⟩
  · have := ((readIVs_counts C ⟨0, 0⟩ t qs k []).1 t _).1 ((h _).1 t)
    cases t <;> simp [qBudget] at this <;> omega
  · cases u <;> simp only [qBudget] <;> split <;> omega
  · refine Nat.le_trans (List.countP_mono_left (q := (· == msg.length)) fun i _ e => ?_) (List.nodup_iff_count.1 List.nodup_range _)
    simp [← beq_iff_eq.1 e]
