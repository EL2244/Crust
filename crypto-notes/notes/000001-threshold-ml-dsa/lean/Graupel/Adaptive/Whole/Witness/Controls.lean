import Graupel.Adaptive.Whole.Witness.Claims
import Graupel.Proof.SignBall
import Graupel.Proof.Top.LiveTop
import Graupel.Proof.Top.OutBase
/-! # The witnesses of the adaptive game: a served corruption, one more corruption, and the record of releases -/
noncomputable section
namespace Graupel.Adaptive.Control
open Classical Finset Function Common Common.Threshold Graupel.Control
open Graupel.Luck.Every (Short)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {α β : Type} {g : (z : Query) → z.Ans} {prf : Key → (x : PrfInput) → x.Ans}

/-! ## A corruption in the middle of a run -/
theorem answer_step {w : Conf F T N} {i run x'} {x : Command types ⊕ (scheme F T N).In} {Q : Output × State E → Prop} (clean : ¬ w.log.Corrupt i)
    (short : w.log.events.length < 2 ^ 40) (fresh : x.isLeft → ∀ t, ¬ w.log.Started i run t) (hx : input (w.state i).1.secrets x = some x')
    (h : Sure (Graupel.Control.answers (keyed F (prfOf g)) (oraOf g) (w.state i).1.secrets.keys) (step (w.state i).1 run x') Q) :
    Sure g ((model F T N).answer (.step i run x) w) fun r => ∃ o s, Q (o, s) ∧ r.2.state i = (s, (w.state i).1 :: (w.state i).2) ∧
      r.2.log = w.log.add (.step i run x o (notes o)) := by
  rw [Model.answer, if_pos ⟨clean, (allows_down (prf := prfOf g)).1 (allows_short (by simpa [downLog] using short) ..), fresh⟩]
  refine fun b _ => sure_bind.2 (sure_pure.2 (sure_bind.2 ((sure_aside fun _ => rfl).2 ?_)))
  show Sure _ ((input (w.state i).1.secrets x).elim _ _) _
  rw [hx]
  exact sure_map.2 ((code_down (sure_code h)).mono fun y u => ⟨y.1, y.2, u, dif_pos rfl, rfl⟩)
theorem step_string {F : Primitives E} {g : (z : Oracle) → z.Ans} {keys} {s : State E} {r t} (run : s.run r = .idle)
    (ok : s.secrets.id ∈ t.signers ∧ s.secrets.T ≤ #t.signers ∧ ∀ j ∈ t.signers, j.val < s.secrets.N) :
    Sure (Graupel.Control.answers F g keys) (step s r (.start t)) fun y => ∃ u tid c,
      y.2 = s.put r (.coinCommitted t u tid (F.prf (keys s.secrets.id) (.coins s.secrets.id u .coinOpener ⟨tid, 0, 0⟩)) c) := by
  unfold step; simp only [run]; rw [if_pos ok]
  exact fun u _ => ⟨u, _, _, rfl⟩
theorem step_stop {F : Primitives E} {g : (z : Oracle) → z.Ans} {keys} {s : State E} {r t u tid o c}
    (run : s.run r = .coinCommitted t u tid o c) :
    Sure (Graupel.Control.answers F g keys) (step s r (.coinCommitments fun _ => none)) fun y => y.2 = s.put r .idle := by
  unfold step; simp only [run]; rw [if_neg fun c => nomatch c.2]; rfl
theorem served : Served := fun E F T N i t two many m good => chance_one _ fun g => sure_game fun D _ => by
  unfold probe
  refine sure_bind.2 ((answer_step (x' := .start t) List.not_mem_nil (by simp [start]) (fun _ _ ⟨_, _, e⟩ => nomatch e) rfl
    (step_string rfl ⟨m, many, good⟩)).mono ?_)
  rintro ⟨_, w₁⟩ ⟨_, _, ⟨u, tid, c, rfl⟩, s₁, l₁⟩
  dsimp only at s₁ l₁
  refine sure_bind.2 ((answer_step (w := w₁) (x' := .start t) (by simp [l₁, Log.Corrupt, Log.add, start]) (by simp [l₁, Log.add, start])
    (fun _ _ ⟨_, _, e⟩ => by rw [l₁] at e; rcases List.mem_cons.1 e with e | e <;> cases e) rfl (step_string (by rw [s₁]; rfl) (by rw [s₁]; exact ⟨m, many, good⟩))).mono ?_)
  rintro ⟨_, w₂⟩ ⟨_, _, ⟨u', tid', c', rfl⟩, s₂, l₂⟩
  dsimp only at s₂ l₂
  rw [s₁] at s₂
  refine sure_bind.2 ((answer_step (w := w₂) (x' := .coinCommitments fun _ => none) (by simp [l₂, l₁, Log.Corrupt, Log.add, start])
    (by simp [l₂, l₁, Log.add, start]) (fun c => by cases c) rfl (step_stop (by rw [s₂]; rfl))).mono ?_)
  rintro ⟨_, w₃⟩ ⟨_, _, rfl, s₃, l₃⟩
  dsimp only at s₃ l₃
  rw [s₂] at s₃
  have clean (j) : ¬ w₃.log.Corrupt j := by simp [l₃, l₂, l₁, Log.Corrupt, Log.add, start]
  refine sure_bind.2 (sure_pure.2 ?_)
  rw [if_pos ⟨can_real _ _ (by rw [eq_empty_of_forall_notMem (s := fallen _) fun j m => clean j (mem_fallen.1 m), card_empty]; omega), clean i⟩]
  refine (sure_serve_bind (p := recomputes F T N i (some (w₃.state i)))).2 (Sure.mono
    (P := fun y => y.1 ∧ y.2 = { w₃ with log := w₃.log.add (.corrupt i) }) (by rw [s₃]; exact ⟨rfl, rfl⟩) ?_)
  rintro ⟨k, _⟩ ⟨known, rfl⟩
  refine sure_bind.2 ?_
  erw [Model.answer.eq_2, if_neg fun c => c.1 (corrupt_fall.2 (.inl rfl))]
  exact ⟨_, _, congrArg some s₃, s₃, rfl, by simp [State.put, start], ⟨_, _, _, _, rfl⟩, rfl, known, rfl⟩

/-! ## One more corruption -/
theorem opens_short {κ : Keys} (h : Short κ) : Opens κ.table.pk (modq κ.s.1) := by
  have a : size κ.s.1 ≤ 900 := size_le_iff.2 fun i => by have := abs_le.1 (h.key.1 i); omega
  have b : size κ.s.2 ≤ 900 := size_le_iff.2 fun i => by have := abs_le.1 (h.key.2 i); omega
  refine ⟨(size_modq a).trans (by decide), ?_⟩
  rw [Table.pk, h.image]
  have e : (κ.table.A.app (modq κ.s.1) - fun i => ((high (image κ.table.A κ.s) i).val * 2 ^ 13 : Fq)) =
      (fun i => image κ.table.A κ.s i - ((high (image κ.table.A κ.s) i).val * 2 ^ 13 : Fq)) + -modq κ.s.2 := by
    funext i; simp only [_root_.Common.image, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  have low : size (centred fun i => image κ.table.A κ.s i - ((high (image κ.table.A κ.s) i).val * 2 ^ 13 : Fq)) ≤ 4096 :=
    size_le_iff.2 (low_short _)
  have := size_modq b
  exact e ▸ (size_add ..).trans (by rw [size_neg]; omega)
theorem read_key {κ : Keys} (h : Short κ) : readKey κ.table (ringElement κ.ok) = modq κ.s.1 := by
  obtain ⟨e, -, ⟨v, hv, ev⟩, -, b⟩ := h.sub
  have row : κ.table.bodiesOk.2.1 = -(κ.table.halvesOk.2.1 * ringElement κ.ok) + e.2.1 +
      (ringElement (padded κ.s.1) * roundedQuotient q + 0 + 0 * ringElement κ.ok) := congrArg (fun z : rowsOk.R => z.2.1) b
  have sum : κ.table.bodiesOk.2.1 + κ.table.halvesOk.2.1 * ringElement κ.ok = ringElement (v + (roundedQuotient q : ℤ) • padded κ.s.1) := by
    rw [Proof.Bind.red_add, Proof.Bind.red_smul, ← ev, Int.cast_natCast]; linear_combination row
  funext i
  have s := abs_le.1 (h.key.1 i); have u := abs_le.1 (hv (i.castLE (by decide)))
  have D : 90000 < (roundedQuotient q : ℤ) ∧ 10 * (roundedQuotient q : ℤ) < Q := by decide +kernel
  simp only [readKey, sum, Proof.Actual.coef_red, Pi.add_apply, Pi.smul_apply, smul_eq_mul, padded, Fin.val_castLE, i.2, dif_pos, Fin.eta]
  generalize (roundedQuotient q : ℤ) = d at D
  rw [(ZMod.valMinAbs_spec _ (v (i.castLE (by decide)) + d * κ.s.1 i)).2 ⟨rfl, by constructor <;> nlinarith⟩,
    show 2 * (v (i.castLE (by decide)) + d * κ.s.1 i) + d = 2 * v (i.castLE (by decide)) + d + 2 * d * κ.s.1 i by ring,
    Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]; rfl
instance (z : Query) : Countable z.Ans := by
  rcases z with z | ⟨_, ⟨_, _, _ | _ | _ | _, _⟩ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _, _⟩⟩ <;> infer_instance
def dealer : Prog Query Query.Ans Keys := keyGen.via fun z => call (R := Query.Ans) (.inl z)
theorem long_le : (Env.random Query.law).Pr (dealer >>= fun κ => pure (¬ Short κ)) ≤ 2 ^ (-990 : ℝ) := by
  have e : lazy Query.law dealer (fun _ => none) = keyGenDist := Hop.Moment.tables.1 _ _ _ _ _ Oracle.dist Query.law
    Sum.inl (fun _ v => v) keyGen Sum.inl_injective fun _ => PMF.map_id _
  rw [Env.Pr, Out.law_random, bind_pure_comp, lazy_map, e, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg zero_le_two _) (le_trans (MeasureTheory.measure_mono ?_) Luck.Every.rare)
  exact fun κ bad short => of_eq_true bad short.1
/-- In the real game, a corruption that is served leaves fewer than T corrupted parties. -/
theorem falls_few : ∀ (l : List Party) (w : Conf F T N), #(fallen w.log) < T → Sure g ((falls F T N l).serve (model F T N).answer w)
    fun r => #(fallen r.2.log) < T ∧ fallen w.log ⊆ fallen r.2.log ∧ ∀ j, (r.1 j).isSome → j ∈ fallen r.2.log
  | [], _, h => ⟨h, Subset.rfl, nofun⟩
  | j :: l, w, h => by
    refine sure_bind.2 (sure_pure.2 ?_)
    split_ifs with c
    · refine (sure_serve_bind (p := falls F T N l)).2 ((falls_few l { w with log := w.log.add (.corrupt j) }
        (count_fall.trans_lt c.1)).mono fun r u => ⟨u.1, fun i m => u.2.1 (mem_fallen.2 (corrupt_fall.2 (.inr (mem_fallen.1 m)))), fun i m => ?_⟩)
      by_cases e : i = j
      exacts [u.2.1 (mem_fallen.2 (corrupt_fall.2 (.inl e))), u.2.2 i ((congrArg Option.isSome (update_of_ne e ..)).symm.trans m)]
    · refine (sure_serve_bind (p := falls F T N l)).2 ((falls_few l w h).mono fun r u => ⟨u.1, u.2.1, fun i m => ?_⟩)
      by_cases e : i = j
      · subst e
        have m : (update r.1 i none i).isSome := m
        rw [update_self] at m; cases m
      · exact u.2.2 i ((congrArg Option.isSome (update_of_ne e ..)).symm.trans m)
theorem sure_valid {M : Model (scheme F T N)} {level Q f P} {c : Conf F T N}
    (h : Sure (oraOf g) (accepts (fun x => call (Oracle.H x)) 55 f.origin.key f.msg f.sig)
      fun v => P ((v ∧ M.Protects c.log (strictAt level) f.origin) ∧ Q c.log f)) : Sure g (M.forged level Q f c) P :=
  sure_bind.2 (sure_bind.2 (sure_left (g := g) h))
theorem steal_run {S : Finset Party} {msg κ handle share K} (size : #S = T) (h : Short κ)
    (key : ∑ j ∈ S, lagrange S j • share j = ringElement κ.ok) :
    Sure g ((thief F T N S msg (κ.table, fun _ => none)).serve (loose F T N).answer
      (start F T N (κ.table, Dealt.state E T N ⟨κ.table, handle, share, K⟩))) fun r => Sure g ((loose F T N).unapproved 0 r.1 r.2) id := by
  generalize hw : start F T N (κ.table, Dealt.state E T N ⟨κ.table, handle, share, K⟩) = w
  have e : w.log.events = [] := hw ▸ rfl
  have clean (j) : ¬ w.log.Corrupt j := by simp [Log.Corrupt, e]
  unfold thief
  refine sure_serve_bind.2 ((sure_falls (M := loose F T N) (b := T) (fun _ _ => id) _ w S.nodup_toList (fun j _ => clean j) (by
    rw [eq_empty_of_forall_notMem (s := fallen _) fun j m => clean j (mem_fallen.1 m)]; simp [size])).mono ?_)
  rintro r ⟨f, got⟩
  have got (j) (m : j ∈ S) := got j (mem_toList.2 m)
  rw [if_pos fun j m => by rw [got j m]; rfl, sum_congr rfl (g := fun j => lagrange S j • share j) fun j m => by rw [got j m, ← hw]; rfl,
    key, read_key h]
  refine sure_serve_bind.2 ((sure_asks (P := fun σ => Sure (oraOf g) (accepts (fun x => call (Oracle.H x)) 55 κ.table.pk msg σ) id)
    ((Reuse.sure_signZero _).mono fun _ e => e ▸ Reuse.signedZero_accepted (opens_short h)) _).mono ?_)
  rintro ⟨σ, _⟩ ⟨valid, rfl⟩
  have idle (i run c) : ¬ r.2.log.Started i run c := fun ⟨_, _, u⟩ => by simp [f.events, e] at u
  have pub : r.2.log.pub = κ.table := f.pub.trans (hw ▸ rfl)
  refine (sure_pure (g := g) (a := (_, r.2))).2 ?_
  refine sure_valid (M := loose F T N) (level := 0) (P := id) (Q := fun w => (loose F T N).New w w.Approved false 0)
    (Sure.mono valid fun _ v => ?_)
  refine ⟨⟨v, .inl (by rw [pub]; rfl), fun k l => ?_⟩, fun k l => ?_⟩
  · obtain rfl : k = ⟨κ.table.pk, committee T N⟩ := by
      cases l with
      | first => rfl
      | next _ s => obtain ⟨_, _, _, _, _, _, s⟩ := s; exact (idle _ _ _ s).elim
    refine (card_le_card fun c m => ?_).trans size.le
    have : r.2.log.Corrupt c := by simpa [Model.Honest, Log.Party, scheme, loose, model] using (mem_filter.1 m).2
    simpa [Log.Corrupt, f.events, e] using this
  · rintro ⟨_, -, _, -, _, -, _, s⟩; exact idle _ _ _ s
theorem steals : Steals := fun E F T N S msg one size => by
  refine ⟨?_, chance_zero _ fun g => sure_unreleased fun D _ => ?_, fun y => ?_⟩
  · let rest (κ : Keys) : Prog Query Query.Ans Prop := do
      let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
      let D : Dealt := ⟨κ.table, F.hash (.sharing κ.table.toPublished T N), shares T (ringElement κ.ok) a, K⟩
      let r ← (thief F T N S msg (D.table, fun _ => none)).serve (loose F T N).answer (start F T N (D.table, D.state E T N))
      (loose F T N).unapproved 0 r.1 r.2
    have e : (loose F T N).game ∅ ((loose F T N).unapproved 0) (thief F T N S msg) = dealer >>= rest := by
      rw [game_eq, deal, Hop.via_bind, LawfulMonad.bind_assoc]; rfl
    have wins (g) (κ) (h : Short κ) : Sure g (rest κ) id := sure_skip fun a => sure_skip fun K =>
      sure_bind.2 (steal_run size h (lagrange_shares one _ a size.ge))
    have one := chance_one Query.law (p := dealer >>= fun _ => pure True) fun _ => sure_skip fun _ => trivial
    have two := Live.random_le Query.law fun g => Live.fixed_le (p := dealer) (f := fun _ => pure True) (f' := rest)
      (f'' := fun κ => pure (¬ Short κ)) (sure_all _ fun κ => (PMF.coe_le_one ..).trans (by
        by_cases s : Short κ
        · rw [Live.fixed_one (wins g κ s)]; exact le_self_add
        · rw [Live.fixed_one (p := pure (¬ Short κ)) s]; exact le_add_self))
    have three := long_le
    rw [Model.adv, e]
    linarith
  · refine sure_serve_bind.2 ((falls_few _ _ (by
      rw [eq_empty_of_forall_notMem (s := fallen _) fun j m => List.not_mem_nil (mem_fallen.1 m)]; exact one)).mono fun r u => ?_)
    rw [if_neg fun all => (size.ge.trans (card_le_card fun j m => u.2.2 j (all j m))).not_gt u.1]
    exact fun l => sure_valid (Reuse.void_rejected.mono fun _ v c => v c.1.1)
  · rw [← size, ← length_toList]
    refine few_falls (m := 0) _ fun r => ?_
    have : Law.Calls (fun _ => true) (if ∀ j ∈ S, (r j).isSome then Reuse.signZero y.1.pk msg
        (readKey y.1 (∑ j ∈ S, lagrange S j • (r j).elim 0 (·.1.secrets.share))) else pure Reuse.void) 4 :=
      Hop.calls_ite ⟨Nat.le_add_left 1 3, fun _ => ⟨Nat.le_add_left 1 2, fun _ => ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩ trivial
    exact ⟨Hop.calls_add (m := 0) (few_asks this).1 fun _ => trivial, Hop.calls_add (m := 0) (few_asks this).2 fun _ => trivial⟩
theorem weaker : Weaker := fun _ F T N A => by
  let M := model F T N
  have e (level Q) : M.game ∅ (M.forged level Q) A = (fun x : Prop × Forgery types × Conf F T N =>
      (x.1 ∧ M.Protects x.2.2.log (strictAt level) x.2.1.origin) ∧ Q x.2.2.log x.2.1) <$>
      (M.play ∅ A >>= fun y => (·, y) <$> (scheme F T N).verify y.2.log.pub y.1.origin.key y.1.msg y.1.sig) := by
    simp only [Model.game, Model.forged, Model.valid, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  unfold forge Model.adv Model.unapproved
  rw [e, e]
  refine pr_mono _ _ ?_
  rintro ⟨v, f, w⟩ ⟨⟨ok, born, fit⟩, new⟩
  have some {k} {P : Party → Prop} (l : M.Reach w.log false f.origin k) (h : M.Enough w.log k P) : ∃ c ∈ k.com.parties, P c := by
    by_contra n
    exact (h.trans (card_le_card fun c m => mem_filter.2 ((mem_filter.1 m).imp_right fun u =>
      u.resolve_left fun p => n ⟨c, (mem_filter.1 m).1, p⟩))).not_gt (fit k l)
  have reach {k} (l : M.Reach w.log true f.origin k) : M.Reach w.log false f.origin k := by
    induction l with
    | first => exact .first
    | next _ s ih => exact .next ih (s.imp fun _ => some ih)
  have line {k} (l : M.Line w.log true f.origin k) : M.Line w.log false f.origin k ∧ M.Reach w.log false f.origin k := by
    induction l with
    | first => exact ⟨.first, .first⟩
    | next _ s m u ih => exact ⟨.next ih.1 (s.imp fun _ => some ih.2) m u, .next ih.2 (s.imp fun _ => some ih.2)⟩
  refine ⟨⟨ok, born, fun k l => fit k (reach l)⟩, fun y k l ⟨r, a, enough, _⟩ => new k (line l).1 ⟨r, a, ?_⟩⟩
  obtain ⟨c, m, i, u, run, s, -⟩ := some (line l).2 enough
  exact ⟨c, m, i, u, run, s⟩

/-! ## The record of releases -/
theorem relay_stopped (lie pk t I msg l) :
    (stopped (keyed F prf) T N lie pk t I msg l).via relay' = lifted F T N (stopped F T N lie pk t I msg l) := by
  have r := @relay_round E F T N prf; have r' := @relay_requested E F T N prf; have r'' := @relay_asks E F T N
  have u (r j a) : (unmask r j a : Code E _).via (primitives (keyed F prf) fun _ => 0) = (unmask r j a).via (primitives F fun _ => 0) := by
    unfold unmask; cases (openersIn (r j)).2.1 a <;> rfl
  have d (pk msg) : (digest shake pk msg : Code E _).via (primitives (keyed F prf) fun _ => 0) =
      (digest shake pk msg).via (primitives F fun _ => 0) := rfl
  have o (S rid a L r) : (openAll S (fun j o => oracle (E := E) (.wCommit rid a j o)) L r).via (primitives (keyed F prf) fun _ => 0) =
      (openAll S (fun j o => oracle (.wCommit rid a j o)) L r).via (primitives F fun _ => 0) := by
    simp only [openAll, via_map, via_each, via_ite]; rfl
  have p (A μ w) : (pickChallenge A μ w : Code E _).via (primitives (keyed F prf) fun _ => 0) =
      (pickChallenge A μ w).via (primitives F fun _ => 0) := by
    simp only [pickChallenge, via_bind, via_map, via_each]; rfl
  simp only [lifted] at r r' r''
  simp only [stopped, lifted, via_bind, via_map, r, r', r'', via_each, via_ite, u, d, o]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => congrArg (· >>= _) (congrArg (fun x => Prog.via _ (asks F T N x))
    (congrArg _ (funext fun a => if_congr Iff.rfl (bind_congr fun y => ?_) rfl)))
  cases y; exacts [rfl, p ..]
theorem noted_game {B : Table → Graupel.Control.Player (keyed F (prfOf g)) T N α} {Q}
    (h : Sure (oraOf g) (Release.play (keyed F (prfOf g)) T N ∅ fun i => B i.1) Q) : Sure g (scheme F T N).setup fun d =>
      Sure g (((B d.1).via relay').serve (answer F T N) (⟨⟨d.1, []⟩, d.2.1, d.2.2⟩, [])) fun r => Q (r.1, down (prfOf g) r.2.1, r.2.2) := by
  refine sure_map.2 (sure_left ((sure_map.1 (sure_bind.1 h)).mono fun d u => sure_relay (abs := fun c : Conf F T N × List Release.Entry => (down (prfOf g) c.1, c.2))
    noted_down ?_))
  simp only [toList_empty] at u; exact u
theorem lt_one {p : Prog Query Query.Ans Prop} (h : Sure g p Not) : (Env.random Query.law).Pr p < 1 := by
  have full (z : Query) : g z ∈ z.law.support := by
    rcases z with z | ⟨_, ⟨_, _, _ | _ | _ | _, _⟩ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _, _⟩⟩ <;>
      first | exact law_full (oraOf g) z | exact PMF.mem_support_uniformOfFintype _
  refine lt_of_le_of_ne (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)) fun e => ?_
  obtain ⟨_, u, -⟩ := (h.and (sure_of_one _ full e)).may.exists
  exact u.1 u.2
/-- If each value of the hash gives a good challenge, some attempt has one. -/
theorem plays_picks {F : Primitives E} {g : (z : Oracle) → z.Ans} {t : Task} {I : Finset Attempt} {msg lie l} (D : Dealt)
    (passes : ∀ id, E.passes (E.eval D.table (g (.streams id)))) (one : 1 ≤ T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N)
    (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a) (lucky : ∀ x, g (.H x) = Proof.Sign.Ball.stream) :
    Plays g (stopped F T N lie D.table.pk t I msg l) (D.start F ∅) fun r => ∃ a, (r.1 a).isSome := by
  unfold stopped
  refine (plays_requested D passes one many (fun j m => ⟨good j m, notMem_empty j⟩) any has).bind ?_
  rintro ⟨⟨⟨rid, x⟩, r⟩, w⟩ ⟨-, no, view, h⟩
  choose! k h using h
  dsimp only at no h ⊢
  refine (plays_asks (sure_code (sure_each_eq fun a => sure_each_eq fun j => sure_unmask D no h j a)) w).bind ?_
  rintro ⟨o, _⟩ ⟨eo, rfl⟩
  have fit a (u : a ∈ I) j (m : j ∈ t.signers) : (x a).2 j = some (g (.wCommit rid a j ((o a j).getD 0))).1 := by
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (((h j m).has a).2 u)
    rw [show o a j = _ from (congrFun₂ eo a j).trans (if_pos m), e]; exact (h j m).fit a v e
  clear eo
  refine (plays_asks (sure_code (sure_digest ..)) _).bind ?_
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  refine (plays_asks (sure_code (sure_each_eq (v := fun a => if a ∈ I then
    chosen g D.table.pk.A (digestOf g D.table.pk msg) t.signers rid x o a else none) fun a => ?_)) _).bind ?_
  · split_ifs with u
    · with_reducible refine Sure.next (sure_openAll (fun _ _ => sure_oracle _) (fit a u)) ?_
      delta chosen
      dsimp only
      with_reducible exact sure_pick ..
    · rfl
  rintro ⟨c, w⟩ ⟨ec, rfl⟩
  obtain ⟨a, u⟩ := any
  have : (c a).isSome := by
    rw [show c a = _ from (congrFun ec a).trans (if_pos u), chosen]
    delta Graupel.Control.pickOf
    simp only [lucky, Option.isSome_map, firstGood, List.find?_isSome]
    exact ⟨0, List.mem_finRange _, by rw [Proof.Sign.Ball.sampled]; exact decide_eq_true Proof.Sign.cok_chal⟩
  exact Plays.bind (P := fun _ => True) (sure_all _ fun _ => trivial) fun _ _ => Plays.map (sure_all _ fun _ => ⟨a, this⟩)
theorem releases : Releases := fun E F T N t I msg one many good any has passes x y fixed v' => by
  have static (g : (z : Query) → z.Ans) := countsRelease E (keyed F (prfOf g)) T N ∅ t I msg one many
    (fun j m => ⟨good j m, notMem_empty j⟩) any has passes x y fixed v'
  have back (g : (z : Query) → z.Ans) (l) (c : Conf F T N) (f) : (∀ y z, (Graupel.model (keyed F (prfOf g)) T N).New (downLog (prfOf g) c.log)
      (Release.Released _ T N l (downLog (prfOf g) c.log) y z) true 4 f) ↔
      ∀ y z, (model F T N).New c.log (Released F T N l c.log y z) true 4 f := by
    rw [released_down]; exact forall₂_congr fun _ _ => alike.new.symm
  have held (g : (z : Query) → z.Ans) (opens) := sure_bind.1 (sure_of_zero _ (law_full (oraOf g)) ((static g).2 opens))
  refine ⟨fun shut => chance_one _ fun g => ?_, fun opens => ⟨lt_one (g := fun
    | .inl (.H _) => Proof.Sign.Ball.stream | z => (Query.law z).support_nonempty.some) ?_, chance_zero _ fun g => ?_⟩⟩
  · have s := noted_game (B := fun tab => do
      let _ ← stopped _ T N (fun _ => v') tab.pk t I msg t.signers; breaker _ T N tab.pk msg)
      (sure_bind.1 (sure_of_one _ (law_full (oraOf g)) ((static g).1 shut)))
    refine sure_bind.2 (s.mono fun d u => sure_bind.2 ?_)
    rw [via_bind, relay_stopped] at u
    simp only [relay_breaker] at u
    simp only [lifted, via_bind]
    exact u.mono fun r => sure_forged (back g ..)
  · generalize eg : (fun | .inl (.H _) => Proof.Sign.Ball.stream | z => (Query.law z).support_nonempty.some : (z : Query) → z.Ans) = g
    have s := noted_game (B := fun tab => do
      let c ← stopped _ T N (fun _ => v') tab.pk t I msg t.signers; (c, ·) <$> breaker _ T N tab.pk msg) ((held g opens).and
      (sure_bind.1 (Graupel.Control.sure_noted (win := fun r : (ByAttempt Pick × _) × _ => pure (∃ a, (r.1.1 a).isSome)) (P := id) fun D _ _ => Sure.mono
        (Plays.lift (P := fun r : (ByAttempt Pick × _) × _ => ∃ a, (r.1.1 a).isSome) ((plays_picks D (fun _ => passes ..) one many good any has
          fun _ => eg ▸ rfl).bind fun _ u => Plays.map (sure_all _ fun _ => u)) Kept'.start) fun _ u => u.1)))
    refine sure_bind.2 (s.mono fun d u => sure_bind.2 ?_)
    simp only [via_bind, via_map, relay_stopped, relay_breaker] at u
    simp only [lifted, via_bind]
    exact sure_serve_bind.2 ((sure_serve_bind.1 u).mono fun c u => (sure_serve_bind.1 u).mono fun r u =>
      sure_forged (back g ..) ((sure_map.1 u.1).mono fun _ v w => v ⟨w, u.2⟩))
  · have s := noted_game (B := fun tab => do
      let c ← stopped _ T N (fun _ => v') tab.pk t I msg t.signers; (c, ·) <$> breaker _ T N tab.pk msg) (held g opens)
    refine sure_bind.2 (s.mono fun d u => sure_bind.2 ?_)
    simp only [via_bind, via_map, relay_stopped, relay_breaker] at u
    simp only [lifted, via_bind, via_pure]
    refine sure_serve_bind.2 ((sure_serve_bind.1 u).mono fun c u => sure_serve_bind.2 ((sure_serve_bind.1 u).mono fun r u => ?_))
    show Sure g (Model.forged _ _ _ (if _ then _ else _) _) _
    split_ifs with some
    · exact sure_forged (back g ..) ((sure_map.1 u).mono fun _ v w => v ⟨w, some⟩)
    · exact sure_valid (Reuse.void_rejected.mono fun _ v c => v c.1.1)
end Graupel.Adaptive.Control
