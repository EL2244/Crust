import KeyMoves.Proof.FactsFine

/-! # Names and transcripts of runs -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st s s' : State T} {tr : List (State T)} {p q n m : ℕ} {r r' : Run T} {x : Act T}

theorem nodup_fst {α β : Type} {l : List (α × β)} (h : (l.map Prod.fst).Nodup) {a b c} (hb : (a, b) ∈ l) (hc : (a, c) ∈ l) : b = c :=
  congrArg Prod.snd (List.inj_on_of_nodup_map h hb hc rfl)
/-- One name of a run has one invitation, list and task, and one run for each role. -/
theorem Trace.same_rid (hH : Injective D.H) (h : Trace D C k tr) (a : Was tr p n r) (b : Was tr q m r') (h2 : 2 ≤ r.step) (h2' : 2 ≤ r'.step)
    (e : r.rid = r'.rid) : r.invite = r'.invite ∧ r.list = r'.list ∧ r.task = r'.task ∧ (r.me = r'.me → p = q ∧ n = m) := by
  have f := h.fine a; have f' := h.fine b
  obtain ⟨t, a1, a2, -⟩ := f.task h2
  obtain ⟨t', b1, b2, -⟩ := f'.task h2'
  obtain ⟨rfl, e⟩ := Word.rid.inj (hH (a2.symm.trans (e.trans b2)))
  obtain ⟨e1, e2⟩ := Word.heard.inj (hH e)
  refine ⟨e1, e2, a1.trans b1.symm, fun e => ?_⟩
  obtain ⟨c, -, d⟩ := f.list (by omega)
  exact Prod.mk.inj (nodup_fst c d (e ▸ e2 ▸ (f'.list (by omega)).2.2))
theorem Trace.same_sets (hH : Injective D.H) (h : Trace D C k tr) (a : Was tr p n r) (b : Was tr q m r') (h2 : 2 ≤ r.step) (h2' : 2 ≤ r'.step)
    (e : r.rid = r'.rid) : r.sets = r'.sets := by simp only [Run.sets, (h.same_rid hH a b h2 h2' e).2.2.1]

/-- What a line wrote at Accept comes from a run that has ended. -/
theorem Trace.accepted_from (h : Trace D C k (st :: tr)) {su j y} (e : st.past.accepted su j = some y) : ∃ p n r list K kind I, Was tr p n r ∧ r.step = 4 ∧
    r.invite = .setup K kind I ∧ su = D.H (.su r.rid list) ∧ j = r.me.index ∧ y = r.written D K kind ∧ (st.place p).runs n = none := by
  obtain ⟨x, s₀, s₁, pre, i, a, b, -⟩ := h.first (P := fun s => s.past.accepted su j = some y) (by simp) (.head _) e
  obtain c | ⟨p, n, list, r, K, kind, I, -, c, d⟩ := i.did.accepted b
  · exact (a c).elim
  refine ⟨p, n, r, list, K, kind, I, ⟨s₀, ?_, c.run⟩, d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, i.ended h c.run d.2.2.2.2.2⟩
  rcases List.suffix_cons_iff.1 i.suffix with f | f
  · cases f; exact .head _
  · exact f.subset (by simp)
theorem Did.keeps_accepted (hH : Injective D.H) (h : Trace D C k (st :: tr)) (d : Did D C k st x s') {su j y} (e : st.past.accepted su j = some y) :
    s'.past.accepted su j = some y := by
  cases d <;> first | exact e | skip
  rename_i p n list r K kind I su' live step invite _ _ name
  by_cases a : su = su'
  · subst a
    obtain ⟨q, m, r', list', K', kind', I', a, b, c, f, g, -, i⟩ := h.accepted_from e
    have lv : Was (st :: tr) p n r := .head live.run
    by_cases o : j = r.me.index
    · have me : r.me = r'.me := by
        have := (h.fine lv).setup_old invite; have := (h.fine a.cons).setup_old c
        rcases e : r.me with ⟨_, _⟩; rcases e' : r'.me with ⟨_, _⟩; simp_all
      obtain ⟨rfl, rfl⟩ := (h.same_rid hH lv a.cons (by omega) (by omega) (Word.su.inj (hH (name.symm.trans f))).1).2.2.2 me
      cases live.run.symm.trans i
    · exact (congrFun (update_self ..) j).trans ((update_of_ne o ..).trans e)
  · exact (congrFun (update_of_ne a ..) j).trans e
theorem Trace.earlier (hH : Injective D.H) (h : Trace D C k (st :: tr)) (hs : s ∈ st :: tr) : Earlier s st :=
  ⟨h.before hs, fun su j y e => Trace.ind (P := fun st tr => s ∈ st :: tr → st.past.accepted su j = some y)
    (fun m => List.mem_singleton.1 m ▸ e) (fun _ _ _ ih m => ih (by simpa using m))
    (fun _ _ _ _ h d ih m => (List.mem_cons.1 m).elim (fun m => m ▸ e) fun m => d.keeps_accepted hH h (ih m)) h hs⟩

/-- The transcript of a run at each step. -/
inductive Run.Script (D : Design T) (p n : ℕ) (r : Run T) : Prop
  | early (step : r.step ≤ 3 ∨ ∃ K kind I, r.invite = .setup K kind I) (th : r.th = r.rid)
  | four {old new seeds} (rows : r.Rows old new) (own : r.me.new = false → seeds r.me.index = .seed p n) (step : r.step = 4)
      (th : r.th = D.H (.seeds r.rid (listed r.sets.1 seeds)))
  | five {old new seeds} (rows : r.Rows old new) (own : r.me.new = false → seeds r.me.index = .seed p n) (step : r.step = 5)
      (th : r.th = D.H (.seals (D.H (.seeds r.rid (listed r.sets.1 seeds))) r.seals))
  | six {old new seeds c} (rows : r.Rows old new) (own : r.me.new = false → seeds r.me.index = .seed p n) (step : r.step = 6) (coin : r.coin = c.headD 0)
      (th : r.th = D.H (.coins (D.H (.seals (D.H (.seeds r.rid (listed r.sets.1 seeds))) r.seals)) c))
  | seven {old new seeds c c' row} (rows : r.Rows old new) (own : r.me.new = false → seeds r.me.index = .seed p n) (step : 7 ≤ r.step)
      (coin : r.coin = c.headD 0) (listed_rows : r.rows = listed (least (new.f + 1) r.sets.2) row)
      (th : r.th = D.H (.combs (D.H (.coins (D.H (.seals (D.H (.seeds r.rid (listed r.sets.1 seeds))) r.seals)) c)) c' (listed r.sets.2 row)))
theorem Run.Next.script (b : r.Next D s p n x r') (f : r.Script D p n) : r'.Script D p n := by
  have e : ∀ {old new}, r.Rows old new → r.step ≤ 3 ∨ (∃ K kind I, r.invite = .setup K kind I) → r.step ≤ 3 :=
    fun a b => b.elim id fun ⟨_, _, _, b⟩ => (a.not_setup b).elim
  cases b
  case takeTask => exact .early (.inl (by simp)) rfl
  case roots invite _ _ =>
    cases f <;> first | exact .early (.inr ⟨_, _, _, invite⟩) ‹_› | exact (Run.Rows.not_setup ‹_› invite).elim
  all_goals cases f <;> first | omega | (have := e ‹_› ‹_›; omega) | (refine .early (.inl ?_) ‹_›; dsimp only; omega) | skip
  case bindNew.early seeds _ _ _ rows me _ _ th =>
    exact .four (seeds := seeds) rows (fun h => by rw [me] at h; cases h) rfl (congrArg (fun t => D.H (.seeds t _)) th)
  case bindOld.early rows _ seed _ th => exact .four rows (fun _ => seed) rfl (congrArg (fun t => D.H (.seeds t _)) th)
  case openCoin.four rows own _ th => exact .five rows own rfl (congrArg (fun t => D.H (.seals t _)) th)
  case combine.five rows own _ th => exact .six rows own rfl rfl (congrArg (fun t => D.H (.coins t _)) th)
  case commit.six rows' _ _ _ _ _ _ _ _ _ _ own _ coin th => exact .seven rows' own (by simp) coin rfl (congrArg (fun t => D.H (.combs t _ _)) th)
  all_goals exact .seven ‹_› ‹_› (by simp) ‹_› ‹_› ‹_›
theorem Trace.script (h : Trace D C k tr) (a : Was tr p n r) : r.Script D p n :=
  h.run_ind (fun _ _ _ _ r _ b _ _ => .early (.inl (by rw [b.run]; exact Nat.zero_le _)) (by rw [b.run]; rfl)) (fun _ _ _ _ _ _ _ _ b _ => b.script) a
theorem listed_inj {X : Type} {S : Finset ℕ} {u v : ℕ → X} (h : listed S u = listed S v) {j} (hj : j ∈ S) : u j = v j :=
  (mem_listed.1 (h ▸ mem_listed.2 (⟨hj, rfl⟩ : (j, u j).1 ∈ S ∧ (j, u j).2 = u (j, u j).1))).2
theorem listed_congr {X : Type} {S : Finset ℕ} {u v : ℕ → X} (h : ∀ j ∈ S, u j = v j) : listed S u = listed S v :=
  List.map_congr_left fun j hj => by rw [h j (mem_rising.1 hj)]
/-- Equal transcripts of two runs at one step have equal parts. -/
theorem Trace.same_th (hH : Injective D.H) (h : Trace D C k tr) (a : Was tr p n r) (b : Was tr q m r') (h2 : 2 ≤ r.step) (h2' : 2 ≤ r'.step)
    (e : r.th = r'.th) : r.rid = r'.rid ∧ (7 ≤ r.step → 7 ≤ r'.step ∧ r.seals = r'.seals ∧ r.coin = r'.coin ∧ r.rows = r'.rows) := by
  obtain ⟨t, -, a2, -⟩ := (h.fine a).task h2
  obtain ⟨t', -, b2, -⟩ := (h.fine b).task h2'
  have low : ∀ {K kind I}, r.invite = .setup K kind I → r.step ≤ 4 := (h.fine a).setup_step
  cases h.script a <;> rename_i th <;> cases h.script b <;> rename_i th' <;> rw [th, th'] at e <;>
    first | (rw [a2] at e; have := hH e; contradiction) | (rw [b2] at e; have := hH e; contradiction) | (have := hH e; contradiction) | skip
  case early.early step _ => exact ⟨e, fun h => step.elim (by omega) fun ⟨_, _, _, i⟩ => by have := low i; omega⟩
  case four.four => exact ⟨(Word.seeds.inj (hH e)).1, by omega⟩
  case five.five => exact ⟨(Word.seeds.inj (hH (Word.seals.inj (hH e)).1)).1, by omega⟩
  case six.six => exact ⟨(Word.seeds.inj (hH (Word.seals.inj (hH (Word.coins.inj (hH e)).1)).1)).1, by omega⟩
  case seven.seven rows _ _ coin lr _ _ _ _ _ _ rows' _ step' coin' lr' =>
    obtain ⟨e, -, e1⟩ := Word.combs.inj (hH e)
    obtain ⟨e, e2⟩ := Word.coins.inj (hH e)
    obtain ⟨e, e3⟩ := Word.seals.inj (hH e)
    have e := (Word.seeds.inj (hH e)).1
    refine ⟨e, fun _ => ⟨step', e3, by rw [coin, coin', e2], ?_⟩⟩
    have i := (h.same_rid hH a b h2 h2' e).1
    have j := h.same_sets hH a b h2 h2' e
    have o := (rows.unique (by unfold Run.Rows at rows' ⊢; rwa [i])).2
    rw [lr, lr', ← j, ← o]; rw [← j] at e1
    exact listed_congr fun j hj => listed_inj e1 (least_subset _ _ hj)

end KeyMoves
