import Sylvanite.Proof.Math.Passwords.WebProbeTwin
import Sylvanite.Proof.Math.Passwords.WebProbeInst
import Sylvanite.Proof.Math.Passwords.Login.Script
/-! The game of WebProbe is the game on cells, until a check passes. -/
open ENNReal
namespace Sylvanite.Pw.Probe
open Final Final.Model Harden Web
open Sylvanite.Comp hiding pure
section
variable {K St SK τ : Type} {h : ∀ q : Call K St SK, τ → PMF (q.Ans × τ)} (shape : Bytes → Option Shape) {b : Bool} {k : Block}
  {w w' : Watch} {s s' : Box K St} {t : Bytes → Option Block}

private theorem rel_at {α β} {P : α → β → Prop} {a e} (h : List.Forall₂ (Option.Rel P) a e) (i : ℕ) :
    Option.Rel P a[i]?.join e[i]?.join ∧ List.Forall₂ (Option.Rel P) (a.set i none) (e.set i none) := by
  induction h generalizing i with
  | nil => exact ⟨.none, .nil⟩
  | cons x y ih => cases i; exacts [⟨x, .cons .none y⟩, ⟨(ih _).1, .cons x (ih _).2⟩]

theorem ours_twin (T : Twin b k w s w' s' t) (e) : ours w' s' e = ours w s e := by
  cases e <;> try rfl
  rename_i j _
  have x := (rel_at T.jobs j).1
  simp only [ours, T.asked]
  generalize s.jobs[j]?.join = p at x
  generalize s'.jobs[j]?.join = p' at x
  rcases x with ⟨m, ⟨x, rfl⟩ | ⟨x, p, env, rc, new, mv, rfl, rfl, q⟩⟩ | _ <;> rfl

theorem serve_pair (hs : Still h) (T : Twin b k w s w' s' t) {c d e} (n : ∀ a ∈ e.name, a ∈ w.used ∧ w.asked a = none)
    (z : e.tries = none) (ok : ours w s e → d.get ≠ .fails) (u) :
    Lift (fun o o' => (b = false ∧ ours w s e ∧ o.1.1.any (opens ·.1)) ∨ Pair b k w w' t o o') 0
      ((serve shape c d e s).run h u) ((serve shape c d e s').run h u) := by
  rcases e with (⟨a, pw⟩ | _ | _) | j | ⟨j, r⟩ | a | ⟨pk, kref⟩
  · refine (run_pair (G := id) T c d rfl ⟨rfl, T, rfl⟩ fun v _ _ _ => ?_).mono (fun _ _ => .inr) le_rfl
    exact free_pair T (n a rfl).1 (n a rfl).2 (.begin shape _ (.enrol a pw) rfl) (.begin shape _ (.enrol a pw) rfl) { d with written := [], stored := false } u
  · cases z
  · cases z
  · simp only [serve, T.renewals.1]
    cases e : s.renewals[j]?.join with
    | none => exact .pure (.inr ⟨rfl, T, rfl⟩)
    | some x =>
      have m := T.renewals.2 x (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))
      have T' : Twin b k w { s with renewals := s.renewals.set j none } w' { s' with renewals := s.renewals.set j none } t :=
        { T with renewals := ⟨rfl, fun n y => T.renewals.2 n ((List.mem_or_eq_of_mem_set y).resolve_right nofun)⟩ }
      refine (run_pair (G := id) T' c d rfl ⟨rfl, T', rfl⟩ fun v _ _ _ => ?_).mono (fun _ _ => .inr) le_rfl
      exact free_pair T' m.1 m.2 (.renew shape v x) (.renew shape v x) { d with written := [], stored := false } u
  · obtain ⟨x, y⟩ := rel_at T.jobs j
    have T' : Twin b k w { s with jobs := s.jobs.set j none } w' { s' with jobs := s'.jobs.set j none } t := { T with jobs := y }
    simp only [serve, ours] at ok ⊢
    generalize s.jobs[j]?.join = p at x ok
    generalize s'.jobs[j]?.join = p' at x
    rcases x with ⟨m, ⟨x, rfl⟩ | ⟨x, p, env, rc, new, mv, rfl, rfl, q⟩⟩ | _
    · refine (run_pair (G := id) T' c d rfl ⟨rfl, T', rfl⟩ fun v _ _ _ => ?_).mono (fun _ _ => .inr) le_rfl
      exact free_pair T' m x (.resume r _) (.resume r _) { d with written := [], stored := false } u
    · refine run_pair (G := id) T' c d rfl (.inr ⟨rfl, T', rfl⟩) fun v _ _ _ => ?_
      simp only [id, run_map]
      refine Lift.map_iff ((asked_answer hs p env rc new mv r { d with written := [], stored := false } s.records s'.records u).mono ?_ le_rfl)
      rintro ⟨⟨r, D⟩, _⟩ ⟨⟨_, _⟩, _⟩ (⟨g, z⟩ | ⟨e, rfl, rfl, rfl, g, rfl⟩)
      · refine .inl ⟨by cases b; exacts [rfl, absurd (q rfl) g], by simpa [Option.isSome_iff_ne_none] using x, ?_⟩
        rcases z with z | rfl | ⟨rfl, z⟩
        · rcases r with _ | _ | _ | _ <;> first | rfl | cases z
        · rfl
        · exact absurd z (ok (by simpa [Option.isSome_iff_ne_none] using x))
      · exact .inr ⟨rfl, by simp only [Box.after]; erw [g]; exact T', rfl⟩
    · exact .pure (.inr ⟨rfl, T, rfl⟩)
  · exact .pure (.inr ⟨rfl, T.put (n a rfl).1 (n a rfl).2 none, rfl⟩)
  · simp only [serve, run_map]
    exact Lift.of_map _ _ _ fun _ _ => .inr ⟨rfl, { T with keys := congrArg (· ++ _) T.keys }, rfl⟩

/-- The cells under the secret `k`. -/
noncomputable def cellsAt (h : ∀ q : Call K St SK, τ → PMF (q.Ans × τ)) (f : Bytes → Block) (k : Block) :
    ∀ q : Call K St SK ⊕ Bytes, τ → PMF (SumR Call.Ans (fun _ => Block) q × τ)
  | .inl q, u => h q u
  | .inr a, u => .pure (f (frame "decoy handle" [first 32 k, a]), u)

theorem step_pair (hs : Still h) {f : Bytes → Block} (hf : ∀ s u, h (.block s) u = .pure (f s, u)) (T : Twin b k w s w' s' t) (c d e u) :
    Lift (fun o o' => (b = false ∧ o.1.2.1.passed) ∨
        o.1.1 = o'.1.1 ∧ Twin b k o.1.2.1 o.1.2.2 o'.1.2.1.1 o'.1.2.1.2 o'.1.2.2 ∧ o.2 = o'.2) 0
      ((probe shape b (.step c d e) (w, s)).run h u) ((cellStep shape (!b) (.step c d e) ((w', s'), t)).run (cellsAt h f k) u) := by
  have l : w'.lets s' c d e = w.lets s c d e := by
    have : s'.ref = s.ref := funext fun _ => by rw [Box.ref, T.keys]; rfl
    simp only [Watch.lets, T.asked, this, ours_twin T]
  have hon {α} (p : Hon K St SK α) (u) : (Reads.hon p).run (cellsAt h f k) u = p.run h u := by
    rw [Reads.hon, run_subst]; congr 1; funext q u; exact run_ask ..
  simp only [probe, cellStep, l]
  cases y : w.lets s c d e
  · exact .pure (.inr ⟨rfl, T, rfl⟩)
  have T' := T.more e.name.toList w.passed
  simp only [Watch.lets, Bool.and_eq_true, Option.all_eq_true] at y
  obtain ⟨y₀, y⟩ := y
  simp only [Bool.not_true, Bool.false_eq_true, if_false, run_map]
  refine Lift.map_iff (Lift.mono (Φ := fun o o' => (b = false ∧ ours w s e ∧ o.1.1.any (opens ·.1)) ∨ Pair b k { w with used := e.name.toList ++ w.used }
    { w' with used := e.name.toList ++ w'.used } t o o') ?_ ?_ le_rfl)
  swap
  · rintro o o' (⟨x, y, z⟩ | ⟨x, y, z⟩)
    · refine .inl ⟨x, ?_⟩
      cases e <;> simp_all [ours]
    · exact .inr ⟨x, { y with }, z⟩
  cases z : e.tries with
  | none =>
    rw [hon]
    refine serve_pair shape hs T' (fun a x => ⟨by simp [show e.name = _ from x], ?_⟩) z
      (fun x => by have x : ours w s e := by cases e <;> exact x
                   simpa [x] using y₀) u
    cases g : w.asked a
    · rfl
    · simpa [z] using y a x _ g
  | some a =>
    obtain ⟨v, rfl⟩ : ∃ v, e = .visit v := by cases e <;> first | exact ⟨_, rfl⟩ | cases z
    have n : (Event.visit v).name = some a := by cases v <;> first | exact z | cases z
    have : ((t a).elim (Reads.cell a) pure : Reads K St SK _).run (cellsAt h f k) u =
        .pure ((t a).getD (f (frame "decoy handle" [first 32 k, a])), u) := by
      cases t a; exacts [run_ask .., rfl]
    rw [run_bind, this, PMF.pure_bind, hon]
    exact (try_pair shape hs hf T' z (by simp [n]) (fun κ g => by simpa using (by simpa using y a n κ g : _ ∧ _).2) u).mono
      (fun _ _ => .inr) le_rfl

theorem seed_pair {f : Bytes → Block} (T : Twin b k w s w' s' t) (c a x u) (env : Bytes → PMF Bytes) :
    Lift (fun (o : (Unit × Watch × Box K St) × τ) o' => Twin b k o.1.2.1 o.1.2.2 o'.1.2.1.1 o'.1.2.1.2 o'.1.2.2 ∧ o.2 = o'.2) 0
      ((bytes 32).bind fun y => (env y).bind fun z => (probe (SK := SK) shape b (.seed c a (y, z)) (w, s)).run h u)
      ((cellStep shape (!b) (.seed c a x) ((w', s'), t)).run (cellsAt h f k) u) := by
  have r : s'.ref c.key = s.ref c.key := by simp only [Box.ref, T.keys]
  rw [← map_first (by decide), PMF.bind_map]
  simp only [probe, cellStep, r, T.used, Function.comp]
  have same : Lift (fun o o' => Twin b k o.1.2.1 o.1.2.2 o'.1.2.1.1 o'.1.2.1.2 o'.1.2.2 ∧ o.2 = o'.2) 0
    (PMF.pure (((), w, s), u)) (PMF.pure (((), (w', s'), t), u)) := .pure ⟨T, rfl⟩
  cases s.ref c.key with
  | none => exact .bind_left fun _ _ => .bind_left fun _ _ => same
  | some κ =>
  by_cases l : κ.length < 256
  swap
  · simp only [Record.bytes, put8, l, not_lt.1 l, or_true, if_true, if_false]
    exact .bind_left fun _ _ => .bind_left fun _ _ => same
  have rb (y z) : ∃ r, Record.bytes ⟨κ, y, c.stretch, z⟩ = .ok r := by
    simp [Record.bytes, put8, l, Bind.bind, Except.bind, Pure.pure, Except.pure]
  choose rb e using rb
  simp only [e, Except.toOption, not_le.2 l, or_false]
  by_cases g : a ∈ w.used ∨ (!c.stretch.ok) = true
  · simp only [if_pos g]
    exact .bind_left fun _ _ => .bind_left fun _ _ => same
  · simp only [if_neg g]
    have na : a ∉ w.used := fun x => g (.inl x)
    have q : w.asked a = none := by
      cases q : w.asked a; rfl; exact absurd (T.held a _ q).1 na
    have ne {x} (y : x ∈ w.used) : x ≠ a := fun e => na (e ▸ y)
    have new {s₁ : Box K St} {t₁} (e₁ : s₁ = { s with records := s₁.records }) (o : ∀ x ≠ a, s₁.records x = s.records x ∧ t₁ x = t x)
        (y : if b then s₁.records a = none ∧ t₁ a = none else
          ∃ x c env r, t₁ a = some x ∧ s₁.records a = some r ∧ Record.read.all r = .ok ⟨κ, first 32 x, c, env⟩) :
        Twin b k { w with used := a :: w.used, asked := Function.update w.asked a (some κ) } s₁
          { w' with used := a :: w.used, asked := Function.update w'.asked a (some κ) } s' t₁ := by
      rw [e₁]
      exact { T with
        used := rfl
        asked := by rw [T.asked]
        free := fun x z => by
          have n : x ≠ a := by rintro rfl; simp at z
          simp only [Function.update_of_ne n] at z
          simpa only [o x n] using T.free x z
        held := fun x κ' z => by
          by_cases n : x = a
          · subst n; simp only [Function.update_self, Option.some.injEq] at z; subst z
            exact ⟨.head _, l, T.fresh _ na, y⟩
          · simp only [Function.update_of_ne n] at z
            have := T.held x κ' z
            exact ⟨.tail _ this.1, by simpa only [o x n] using this.2⟩
        fresh := fun x z => T.fresh x fun m => z (.tail _ m)
        jobs := T.jobs.imp fun _ _ x => by
          rcases x with ⟨x⟩ | _
          exacts [.some ⟨.tail _ x.1, by simpa only [Function.update_of_ne (ne x.1)] using x.2⟩, .none]
        renewals := ⟨T.renewals.1, fun n z => have := T.renewals.2 n z
          ⟨.tail _ this.1, (Function.update_of_ne (ne this.1) ..).trans this.2⟩⟩ }
    cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false] at new ⊢
    · rw [run_map, run_coin, PMF.map_comp, PMF.map]
      refine .bind_same _ fun y _ => .bind_left fun z _ => .pure ⟨new rfl (fun x n => by simp [n]) ?_, rfl⟩
      have l := first_length (n := 32) (by decide) y
      exact ⟨y, _, _, _, by simp, Function.update_self .., (Obl.record_round (e ..) (by simp [l])
        (by simpa using fun x => g (.inr x)) (by simp)).trans (by rw [List.take_of_length_le l.le])⟩
    · rw [run_map, Reads.cell, run_ask]
      simp only [cellsAt, PMF.pure_map]
      exact .bind_left fun y _ => .bind_left fun z _ => .pure ⟨new rfl (fun _ _ => ⟨rfl, rfl⟩)
        ⟨(T.free a q).1.trans (T.fresh a na), (T.free a q).2⟩, rfl⟩
end

variable {Leak : Type} {M : Model Bytes H} (shape : Bytes → Option Shape) (S : Scheme Bytes H Leak) (hard)

noncomputable def realH (b : Bool) : ∀ q : (M.E ⊕ Bytes) ⊕ (Op (Bytes × Bytes) ⊕ Unit), (Watch × Box S.CK S.St) × List Leak →
    M.Prog (Adv.R M Leak Op.Ans q × (Watch × Box S.CK S.St) × List Leak)
  | .inl q, s => (·, s) <$> Comp.ask q
  | .inr (.inl q), s => hon ((fun o => (o.1.1, o.1.2, o.2)) <$> (probe shape b q s.1).sim (world S hard) s.2)
  | .inr (.inr _), s => pure (s.2, s)

private theorem real_alone {α} (b) (c : M.Prog α) (s) : (alone c).sim (realH shape S hard b) s = (·, s) <$> c := by
  induction c with
  | pure => rfl
  | query q k ih => exact congrArg (Comp.query q) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

private theorem all_sim {Q Q' R R' α σ} {c : Comp Q R α} {P} (h : c.All P) (k : ∀ q, σ → Comp Q' R' (R q × σ)) (s) :
    (c.sim k s).All fun o => P o.1 := by
  induction h generalizing s with
  | pure a h => exact .pure _ h
  | query q _ _ ih => exact (Comp.All.triv (k q s)).bind fun o _ => ih _ _
  | sample p _ _ ih => exact .sample p _ fun b e => ih b e s

private theorem stays (b q s) (z : s.1.1.passed) : (realH (M := M) shape S hard b q s).All (·.2.1.1.passed) := by
  rcases q with q | q | q
  · exact .map (.of_forall _ fun _ => z)
  · refine .subst (.map (all_sim (P := fun o : _ × Watch × Box _ _ => o.2.1.passed) ?_ ..)) _
    obtain ⟨⟨w, s⟩, l⟩ := s
    cases q <;> simp only [probe]
    · split_ifs; exacts [.pure _ z, .map (.of_forall _ fun _ => by simp [show w.passed from z])]
    · refine .pure _ ?_
      repeat' split
      all_goals exact z
  · exact .pure _ z

theorem near (N : M.Slices) (b past) (A : Adv M Leak _ _ Bool) (E : Bool → Prop) :
    Pr ((probing shape b fun x _ => x).play S hard (unseen past A)) E ≤ Pr (keyedRun shape S hard (!b) A) E +
      if b then 0 else (probing shape b fun _ w => w.passed).play S hard (unseen past A) true := by
  let G := realH (M := M) shape S hard b
  let c : M.Prog _ := Comp.coin (PMF.uniformOfFintype Block) >>= fun k => (unseen past A).sim G (({}, { decoy := first 32 k }), [])
  let c' : M.Prog _ := Comp.coin (PMF.uniformOfFintype Block) >>= fun k => keyedBy k (onCells shape S hard (!b) A)
  have e (j) : (probing shape b j).play S hard (unseen past A) = (M.run c).map fun o => j o.1 o.2.1.1 := by
    have : (probing shape b j).handle (M := M) S hard = G := by funext q; rcases q with _ | _ | _ <;> rfl
    rw [Game.play_eq, this, Model.run, Model.run, PMF.map_bind]
    refine congrArg _ (funext fun t => ?_)
    simp only [c, run_bind, run_coin, PMF.bind_map, PMF.map_bind, run_map, PMF.map_comp]
    have : (hon (sim (world S hard) (probing shape b j).init []) : M.Prog _) =
      (fun d => ((({}, { decoy := d }) : Watch × Box S.CK S.St), [])) <$> Comp.coin (bytes 32) := rfl
    rw [this]
    erw [run_map, run_coin, ← map_first (n := 32) (by decide), PMF.map_comp, PMF.map_comp, PMF.bind_map]
    rfl
  have e' : keyedRun shape S hard (!b) A = M.run c' := by
    simp only [keyedRun, Model.run, c', run_bind, run_coin, PMF.bind_map, PMF.map_bind]
    exact PMF.bind_comm ..
  have key : Pr (M.run c) (fun o => E o.1 ∧ ¬ (b = false ∧ o.2.1.1.passed)) ≤ Pr (M.run c') E := by
    rw [← N.mean, ← N.mean]
    refine MeasureTheory.lintegral_mono fun O => ?_
    have hM := N.fixed O
    refine (Lift.pr_le (Φ := fun o o' => (b = false ∧ o.2.1.1.passed) ∨ o.1 = o') (ε := 0) (run_lift_of fun t => ?_)
      fun _ _ x y => (x.resolve_left y.2) ▸ y.1).trans_eq (add_zero _)
    simp only [c, c', run_bind, run_coin, PMF.bind_map]
    refine Lift.bind_same _ fun k _ => ?_
    simp only [Function.comp, unseen, keyedBy, onCells, sim_subst, subst_map, subst_sim, run_map, run_sim, PMF.map_comp]
    have hn {α} (x : Comp Bytes H α) (t) : Comp.run (N.step O) (hon (M := M) x) t = (x.eval O).map (·, t) := hM.hon x t
    let W : ∀ q : Call S.CK S.St S.SK, List Leak → PMF (q.Ans × List Leak) := fun q l => (world S hard q l).eval O
    have hf : ∀ s u, W (.block s) u = .pure (O (domain ++ s), u) := fun _ _ => by simp [W, world, PMF.pure_map]
    have hs : Still W := ⟨fun s => ⟨_, hf s⟩, fun _ _ => by simp [W, world], fun c s x => ⟨hard c s x, fun _ => by simp [W, world]⟩⟩
    have low {α} (p : Reads S.CK S.St S.SK α) (l t) : Comp.run (N.step O) (keyedBy k (p.sim (lowerC (M := M) S hard) l)) t =
        (p.run (cellsAt W (fun s => O (domain ++ s)) k) l).map (·, t) := by
      rw [keyedBy, subst_sim, run_sim]
      change PMF.map _ (Comp.run (compose (fun q l => keyedBy k (lowerC (M := M) S hard q l)) (N.step O)) p (l, t)) = _
      induction p generalizing l with
      | pure => simp [PMF.pure_map]
      | sample p f ih => simp only [run_sample, PMF.map_bind, ih]
      | query q f ih =>
        have : compose (fun q l => keyedBy k (lowerC (M := M) S hard q l)) (N.step O) q (l, t) =
            (cellsAt W (fun s => O (domain ++ s)) k q l).map fun o => (o.1, o.2, t) := by
          rcases q with q | a
          · simp only [compose, keyedBy, lowerC, alone, subst_subst, cellsAt]
            erw [subst_ask_id, hn, PMF.map_comp]; rfl
          · simp only [compose, keyedBy, lowerC, subst_map, Model.call, subst_ask, run_map, hn, cellsAt, eval_ask, PMF.pure_map]; rfl
        simp only [run_query, this, PMF.map_bind, PMF.bind_map, Function.comp_def, ih]
    refine Lift.map_iff ((run_until_bad (fun (x : ((Watch × Box S.CK S.St) × List Leak) × N.σ)
      (y : (((Watch × Box S.CK S.St) × (Bytes → Option Block)) × List Leak) × N.σ) => Twin b k x.1.1.1 x.1.1.2 y.1.1.1.1 y.1.1.1.2 y.1.1.2 ∧ x.1.2 = y.1.2 ∧ x.2 = y.2)
      (fun x => b = false ∧ x.1.1.1.passed) (fun _ => False) ?_ nofun ?_ A ⟨?_, rfl, rfl⟩).mono
      (fun _ _ x => x.imp_right fun x => (x.resolve_left id).1) le_rfl)
    · rintro q ⟨y, t⟩ ⟨x, z⟩ o ho
      obtain ⟨o, hp, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
      exact ⟨x, (Comp.All.sim (fun s : (Watch × Box S.CK S.St) × List Leak => s.1.1.passed) (stays shape S hard b) _ z).run _ _ _ hp⟩
    · rintro (q | (⟨c, d, e⟩ | ⟨c, a, x⟩) | q) ⟨⟨⟨w, s⟩, l⟩, t⟩ ⟨⟨⟨⟨w', s'⟩, tb⟩, _⟩, _⟩ ⟨T, rfl, rfl⟩ - - <;>
        simp only [compose, cellsH, G, real_alone, sim_bind, sim_coin, subst_map, run_map, run_bind, run_coin, PMF.map_comp, PMF.bind_map]
      · exact Lift.of_map _ _ _ fun _ _ => .inr (.inr ⟨rfl, T, rfl, rfl⟩)
      · erw [low, sim_ask]
        simp only [realH, hn, eval_map, eval_sim, PMF.map_comp]
        exact Lift.map_iff ((step_pair shape hs hf T c d e l).mono
          (fun _ _ y => y.imp_right fun y => .inr ⟨y.1, y.2.1, y.2.2, rfl⟩) le_rfl)
      · erw [low]
        have := seed_pair (h := W) (f := fun s => O (domain ++ s)) shape T c a x l fun y => (past x y).eval O
        simp only [Model.call, Function.comp_def, hn, PMF.bind_map, PMF.map_comp, PMF.map_bind]
        refine Lift.map_right (Lift.mono (Φ := fun o o' => Twin b k o.2.1.1.1 o.2.1.1.2 o'.1.2.1.1 o'.1.2.1.2 o'.1.2.2 ∧
          o.2.1.2 = o'.2 ∧ o.2.2 = t) ?_ (fun _ _ y => .inr (.inr ⟨trivial, y⟩)) le_rfl)
        refine (congrArg (Lift _ 0 · _) ?_).mp (Lift.map_left (u := fun o => (o.1.1, (o.1.2, o.2), t))
          (this.mono (fun _ _ y => ⟨y.1, y.2, rfl⟩) le_rfl))
        simp only [PMF.map_bind]
        refine congrArg _ (funext fun y => congrArg _ (funext fun z => ?_))
        erw [sim_ask]
        simp only [realH, hn, eval_map, eval_sim, PMF.map_comp]; rfl
      · exact Lift.map_iff (Lift.pure (.inr (.inr ⟨rfl, T, rfl, rfl⟩)))
    · exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, nofun, fun _ _ => rfl, .nil, rfl, nofun⟩
  rw [e, e, e', Privacy.Pr_map]
  refine (Privacy.Pr_mono _ (F := fun o : Bool × (Watch × Box S.CK S.St) × List Leak => (E o.1 ∧ ¬ (b = false ∧ o.2.1.1.passed)) ∨ (b = false ∧ o.2.1.1.passed))
    fun _ _ x => (em _).symm.imp_left (⟨x, ·⟩)).trans ((Privacy.Pr_or ..).trans (add_le_add key ?_))
  cases b
  · rw [if_neg nofun, ← pr_true_eq, Privacy.Pr_map]; exact Privacy.Pr_mono _ fun _ _ x => x.2
  · exact (pr_eq_zero fun _ _ x => nomatch x.1).trans_le zero_le

theorem parts (N : M.Slices) : Parts shape S hard M where
  absent past A := close_zero (Close.of_le fun E => near shape S hard N true past A E)
  present past A := adv_le_of_close (Close.of_le fun E => near shape S hard N false past A E)

end Sylvanite.Pw.Probe
