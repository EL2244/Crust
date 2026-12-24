import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyPlain
import Refine.MoulinMajorityFull.Proof.CoordinatorLateAsk
import Refine.MoulinMajorityFull.Proof.CoordinatorLateMain
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Committed
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.ByteBlame.Road (Batch Counts lively wordsOf pointsAt)
open MoulinMajority.Linking.Keep (mem_olds)
variable {G : Setup} {O α β γ δ : Type} {X : Tables} {k : Kit G} {out : Turn → Session G → Option O} {T U t : MoulinMajority.Task G} {i : Party G}
  {wv : Prop} {E : Option γ → δ → Prop} {fin : Last δ × RunState G → Prg (Ended G)} {f : RoundsEnd G O → Host G α}
  {g : Finding G ⊕ Option γ × Link G × (Party G → ℕ) → ByteBlame.Coordinator G β} {Q : List Point → α → β → Prop} {log₀ : List Point}
  {past₀ : List Bytes} {e : ℕ} {D : RunState G} {s : Session G} {b : Board G} {κ : Got → Prg (Ended G)}

theorem indexed_mem (S : Indexed k t i) : i ∈ t.parties := mem_olds.1 (List.mem_of_mem_head? S.least)
theorem indexed_inj (S : Indexed k t i) : Set.InjOn G.point t.parties := (point_injOn S.ok.1 _).mono (coe_subset.2 S.batch.1.1)
theorem indexed_few (S : Indexed k t i) (p : Party G → Bool) : ((t.partyList.filter p).map G.point).length ≤ 128 := by
  rw [List.length_map]
  refine (List.length_filter_le _ _).trans ?_
  rw [Task.partyList, length_sort]
  simpa using card_le_card_of_injOn (t := Icc 1 128) G.point (fun a _ => mem_coe.2 (mem_Icc.2 (point_le S.ok.1 a))) (indexed_inj S)
theorem speaks_plain {l : Link G} {kp m} (k0 : l.task.slots = 0) (on : (boardOf l kp).On l) : Speaks (boardOf l kp) l.task m [] := fun f u => by
  have := unpacked k0 f (on.fields ▸ u)
  cases f <;> first | trivial | rfl | cases this
theorem calm_of (W : Waits X s b κ) (ht : s.t = t) (k0 : t.slots = 0) (wh : s.whole = U) : Calm t U { s with log := none, round := none } :=
  ⟨ht, W.live, rfl, W.done, W.ready, W.inquiry, W.found, W.noted, W.failed, rfl, ht ▸ k0, wh⟩
theorem rest_cargo (W : Waits X s b κ) (ht : s.t = t) {F : Round G} {m} (Fb : F.b = b) (Fm : F.m = m) :
    Rest X s.job.run (tapeOf { s with log := none, round := none } F) (κ (b.cargo t m).got) := by
  subst Fb Fm ht
  simpa using W.rest.trade _
theorem round_mid (step : Step) (forms : Forms) (Fr : Frame k T U t i past₀) (ex : Exits X k.K out T U t i wv E fin f g Q log₀ past₀)
    {sn : Outgoing G OutputShares} {p : Broadcast G → (Party G → Vals) → PostCommit G γ} {p' : Broadcast G → (Party G → Vals) → PostCommit G δ}
    (he : e ≤ 4 ∨ e = 17 ∨ e = 18) (echo : sn.echo ≠ ∅) (spread : sn.spread ↔ e = 1 ∨ e = 17) (lists : e = 0 → ¬ sn.lists)
    (next : ∀ r l, (sn.lists → (fit G.point t.parties t.f l).isSome) → Lands X k.K out T U t i fin f g Q log₀ past₀ (e + 1) (p r l) (p' r l))
    {l : Link G} {log n v x opens c past} (A : At t i e D) (hl : D.l = lively l sn) (hlog : log₀ <:+ log) (hpast : past₀ <+: past)
    (live : e = 3 → D.l.live ≤ 32)
    (fuel : Fuel (e + 1) n) (ht : s.t = t) (wh : s.whole = U) (lg : s.log = none) (len : past.length = stagedBy D.l D.kept)
    (W : Waits X s (boardOf D.l D.kept) fun got => (RunState.landing (boardOf D.l D.kept) sn.spread got >>= onRound sn p').run D >>= fin) :
    Trk X log (rounds ofModel T i (Session.calls k.K out) (n + 1) s v x opens c past >>= f)
      (ByteBlame.coordAfterCommit U.partyList (.send sn p) l v x opens opens c D.due >>= g) Q := by
  have S := Fr.indexed
  have eT := A.t
  subst eT
  have eU := Fr.signers
  obtain ⟨on, aw, wf⟩ := A.on S.batch S.plain (by omega)
  rw [Road.late_fly, LawfulMonad.bind_assoc, ← Road.gather_congr (l' := D.l) (by rw [hl]; rfl), ← hl]
  refine step G k X O α β out s _ _ D.l T U i n v x opens c past log f _ Q S.sited Fr.whole (eU ▸ after_sub U) ht wh
    (Fr.stage _ hpast.length_le) W on aw (fun w at' log' y h1 h2 h3 => ?_)
    fun w at' log' F lg' h1 h2 Fb Fm rel => ?_
  · rw [Road.flown, if_pos h2, pure_bind]; exact ex.found _ _ _ _ _ (hlog.trans h1) hpast (by rw [partiesFor_none rfl, ← U.after_f, ← eU]; exact h3)
  rw [lg] at rel
  cases rel
  have fit' := Road.fitted_words h2
  have seat : D.l.party ∈ D.l.task.parties := A.party ▸ indexed_mem S
  have last : (boardOf D.l D.kept).last = false := by rw [A.last]; exact decide_eq_false (by omega)
  obtain ⟨e1, e2, e3, -, -, land⟩ := forms G k X (boardOf D.l D.kept) D.l i _ [] S.sited on fit' wf (speaks_plain S.plain on)
  rw [S.kind2.formed] at e1 e2 e3 land
  rw [readers_plain S.plain] at e3
  obtain ⟨l', r, x', ev, cp⟩ := land D sn.spread rfl seat last
  obtain ⟨⟨dg, rfl⟩, rfl, rl⟩ := taking_late (by have := A.n; omega) ev
  have R := (rest_cargo W ht Fb Fm).step cp
  have calm := calm_of W ht S.plain wh
  obtain ⟨nn, cnt⟩ := A.counts
  have pts : (if sn.spread then (fun j => MoulinMajority.unpack [firstForm D.l.fields] (((boardOf D.l D.kept).cargo D.l.task (wordsOf D.l w)).entry D.l.task 0 j))
      else r.list) = pointsAt sn D.l (wordsOf D.l w) ∧ (sn.lists → ∀ j, ∃ d, pointsAt sn D.l (wordsOf D.l w) j = MoulinMajority.unpack [firstForm D.l.fields] d) := by
    unfold pointsAt
    rcases kinds S.batch S.plain cnt (by omega) with ⟨a, w₀, y, F⟩ | ⟨a, -, w₀, y, F, u⟩ | ⟨a, -⟩
    · simp only [spread.2 a, if_true, true_or]
      exact ⟨held_spread F rfl fit', fun _ j => by rw [F]; exact told_vector F (.inl ⟨_, rfl⟩) fit' j⟩
    · have : sn.spread = false := by simpa using mt spread.1 a
      simp only [this, Bool.false_eq_true, if_false, false_or, echo]
      refine ⟨rl.trans (funext fun j => list_echo S.batch F fit' seat j), fun h j => ?_⟩
      obtain ⟨y, rfl⟩ := u.resolve_left fun z => lists z h
      rw [F]; exact echo_vector F fit' j
    · omega
  have late : ¬ (D.l.attempts = 0 ∧ D.l.n + 1 ≤ if D.l.task.slots = 0 then 17 else 18) := by have := A.n; rw [if_pos S.plain]; omega
  have R' := R.of_eq (after_late late sn.lists sn.spread _ fin)
  dsimp only at R'
  rw [pts.1] at R'
  rw [Road.flown, if_neg h2]
  change Trk X log' (landed k.K out T i n _ F _ past f) _ Q
  dsimp only
  simp only [echo, or_false, if_false]
  have hlog' := hlog.trans h1
  by_cases nm : (D.l.task.partyList.filter fun j => ∃ d ∈ D.due, pointsAt sn D.l (wordsOf D.l w) j ≠ codeword D.l.task.f d (G.point j)) ≠ []
  · rw [if_pos nm] at R' ⊢
    rw [pure_bind]
    exact landed_found calm R' rfl rfl (indexed_few S _) fun l h => ex.found _ _ _ _ _ (hlog'.trans h) hpast (as_up (eU ▸ is_names S.few _))
  rw [if_neg nm] at R' ⊢
  generalize ho : (if sn.lists = true then fit G.point D.l.task.parties D.l.task.f (pointsAt sn D.l (wordsOf D.l w)) else some 0) = o at R' ⊢
  rcases o with _ | y
  · have ls : sn.lists = true := by by_contra z; rw [if_neg z] at ho; cases ho
    rw [Option.elim, pure_bind]
    exact landed_found calm R' rfl rfl (Nat.zero_le _) fun l h => ex.found _ _ _ _ _ (hlog'.trans h) hpast (as_up (eU ▸ is_columns (first_short S.batch S.plain cnt (by omega) A.small.1 (fun _ _ => by have := A.small.2.1; omega) (by omega)) (pts.2 ls)))
  rw [Option.elim, LawfulMonad.bind_assoc]
  refine Trk.skip ev ?_
  have lst : (if sn.spread then (fun j => codeword D.l.task.f (MoulinMajority.unpack [firstForm D.l.fields]
      (((boardOf D.l D.kept).cargo D.l.task (wordsOf D.l w)).entry D.l.task 0 j)) (G.point D.l.party)) else r.list) =
      if sn.spread then (fun j => codeword D.l.task.f (pointsAt sn D.l (wordsOf D.l w) j) (G.point D.l.party)) else r.list := by
    rw [← pts.1]; split_ifs <;> rfl
  rw [Option.elim, lst] at R'
  have num := A.number
  have go {D' : RunState G} {lst c} (R : Rest X s.job.run (tapeOf { s with log := none, round := none } F) ((lateP role 0 serve (p' r lst)).run D' >>= fin))
      (u) (A) (sends) (op) := next r lst u log' D' _ F (ByteBlame.formReply D.l (wordsOf D.l w) []) c past n hlog' hpast A fuel calm sends op R
  refine go R' (fun ls => ?_) ⟨rfl, A.party, ⟨nn, ?_⟩, ?_, fun z => ?_, A.start, A.plain, A.small.1, fun a b => ?_, fun a => ?_⟩
    ⟨W.last.trans last, W.opened.trans (by rw [len]; rfl), by rw [Fb, Fm]; exact e1, fun j => by rw [Fb, Fm]; exact e2 j, fun j u => e3 j (mt mem_olds.1 u), rfl⟩ ?_
  · rw [if_pos ls] at ho
    have u : (fit G.point D.l.task.parties D.l.task.f (pointsAt sn D.l (wordsOf D.l w))).isSome := by rw [ho]; rfl
    split_ifs with sp
    · exact symbols_fit u _
    · rwa [← pts.1, if_neg sp] at u
  · rcases cnt with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact .inl ⟨a, by dsimp only; omega, by omega, d⟩
    · exact .inr ⟨a, by dsimp only; omega, by omega, d⟩
  · have := A.n; dsimp only; omega
  · by_cases sp : sn.spread = true
    · have := spread.1 sp; omega
    · exact (z (if_neg sp)).elim
  · have := A.small.2.1; show D.l.live ≤ 32; omega
  · have := A.small.2.1; refine List.countP_le_length.trans ?_; rw [List.length_range]; omega
  · have : D.l.start ≤ D.l.n := by
      rcases cnt with ⟨a, -⟩ | ⟨-, b, -⟩
      · rw [A.start a]; omega
      · omega
    refine W.opened.trans ?_
    show D.l.n - D.l.start + _ + 1 = D.l.n + 1 - D.l.start + _
    dsimp only; omega
theorem round_last (step : Step) (forms : Forms) (Fr : Frame k T U t i past₀) (ex : Exits X k.K out T U t i wv E fin f g Q log₀ past₀)
    {sn : Outgoing G OutputShares} {p : Broadcast G → (Party G → Vals) → PostCommit G γ} {p' : Broadcast G → (Party G → Vals) → PostCommit G δ}
    (hw : wv) (echo : sn.echo = ∅) {l : Link G} {log n v x opens c past} (A : At t i 5 D) (hl : D.l = lively l sn) (hlog : log₀ <:+ log)
    (hpast : past₀ <+: past) (ht : s.t = t) (wh : s.whole = U) (lg : s.log = none)
    (W : Waits X s (boardOf D.l D.kept) fun got => (RunState.landing (boardOf D.l D.kept) sn.spread got >>= onRound sn p').run D >>= fin) :
    Trk X log (rounds ofModel T i (Session.calls k.K out) (n + 1) s v x opens c past >>= f)
      (ByteBlame.coordAfterCommit U.partyList (.send sn p) l v x opens opens c D.due >>= g) Q := by
  have S := Fr.indexed
  have eT := A.t
  subst eT
  have eU := Fr.signers
  obtain ⟨on, aw, wf⟩ := A.on S.batch S.plain (by omega)
  rw [Road.late_fly, LawfulMonad.bind_assoc, ← Road.gather_congr (l' := D.l) (by rw [hl]; rfl), ← hl]
  refine step G k X O α β out s _ _ D.l T U i n v x opens c past log f _ Q S.sited Fr.whole (eU ▸ after_sub U) ht wh
    (Fr.stage _ hpast.length_le) W on aw (fun w at' log' y h1 h2 h3 => ?_)
    fun w at' log' F lg' h1 h2 Fb Fm rel => ?_
  · rw [Road.flown, if_pos h2, pure_bind]; exact ex.found _ _ _ _ _ (hlog.trans h1) hpast (by rw [partiesFor_none rfl, ← U.after_f, ← eU]; exact h3)
  rw [lg] at rel
  cases rel
  have fit' := Road.fitted_words h2
  have last : (boardOf D.l D.kept).last = true := by rw [A.last]; rfl
  obtain ⟨-, -, -, brings, -⟩ := forms G k X (boardOf D.l D.kept) D.l i _ [] S.sited on fit' wf (speaks_plain S.plain on)
  have calm := calm_of W ht S.plain wh
  have hlog' := hlog.trans h1
  obtain ⟨nn, cnt⟩ := A.counts
  obtain ⟨y, Fs⟩ : ∃ y, D.l.fields = [.toCoordinator D.l.task.partyList [y]] := by
    rcases kinds S.batch S.plain cnt (by omega) with ⟨a, -⟩ | ⟨-, a, -⟩ | ⟨-, a⟩
    exacts [by omega, (a rfl).elim, a]
  have due : D.due = none := by by_contra z; have := A.due z; omega
  have held := held_told (b := boardOf D.l D.kept) Fs rfl rfl fit'
  have R : Rest X s.job.run (tapeOf { s with log := none, round := none } F)
      ((fit G.point D.l.task.parties D.l.task.f fun j => (wordsOf D.l w j).toCoordinator).elim
        (found (columns D.l.task (firstForm D.l.fields) fun j => (wordsOf D.l w j).toCoordinator))
        fun z => fin (.last (MoulinMajority.pack [firstForm D.l.fields] (z 0)), D)) := by
    refine (rest_cargo W ht Fb Fm).of_eq ?_
    simp only [RunState.landing, Cargo.got, LawfulMonad.bind_assoc, StateT.run_bind, StateT.run_get, pure_bind, unstow_stow, brings, not_true,
      if_false, last, if_true, held]
    cases fit G.point D.l.task.parties D.l.task.f fun j => (wordsOf D.l w j).toCoordinator <;> rfl
  rw [Road.flown, if_neg h2]
  change Trk X log' (landed k.K out T i n _ F _ past f) _ Q
  have pts : pointsAt sn D.l (wordsOf D.l w) = fun j => (wordsOf D.l w j).toCoordinator := funext fun j => if_pos (.inr echo)
  simp only [echo, or_true, if_true, due, pts, Option.mem_def, reduceCtorEq, false_and, exists_false, decide_false, List.filter_false,
    ne_eq, not_true, if_false]
  generalize fit G.point D.l.task.parties D.l.task.f (fun j => (wordsOf D.l w j).toCoordinator) = o at R ⊢
  rcases o with _ | z <;> rw [Option.elim, pure_bind]
  · refine landed_found calm R rfl rfl (Nat.zero_le _) fun l h => ex.found _ _ _ _ _ (hlog'.trans h) hpast (as_up (eU ▸ is_columns (first_short S.batch S.plain cnt (by omega) A.small.1 (by omega) A.small.2.2) fun j => ?_))
    rw [Fs]; exact told_vector Fs (.inr rfl) fit' j
  · exact ex.last _ _ _ _ _ _ _ _ _ hw hlog' hpast calm (W.last.trans last) (by rw [show _ = _ from W.opened]; omega) R
theorem waits_of {sn : Outgoing G OutputShares} {p' : Broadcast G → (Party G → Vals) → PostCommit G δ} {c₀ : Option Cargo} (A : At t i e D) (calm : Calm t U s)
    (op : s.opened = stagedBy D.l D.kept) (hb : Batch t) (k0 : t.slots = 0) (he : e ≤ 5 ∨ e = 17 ∨ e = 18) (gv : e = 3 → ∃ y, sn.step = .testValue y)
    (R : Rest X s.job.run ((s.tape ++ c₀.toList).map Cargo.got) ((lateP role 0 serve (.send sn p')).run D >>= fin)) :
    let b := boardOf (D.lively sn.step).l D.kept; let s' := Session.board { s with tape := s.tape ++ c₀.toList } b
    Runs X (s.runOn c₀).run (stepped X s c₀) (some (true, s')) ∧ s'.log = none ∧ s'.t = t ∧ s'.whole = U ∧
      Waits X s' b fun got => (RunState.landing b sn.spread got >>= onRound sn p').run (D.lively sn.step) >>= fin := by
  rw [lateP_send] at R
  have R' := R.send (A.lively _).boarding
  have live (z : e = 3) : (D.lively sn.step).l.live ≤ 32 := by obtain ⟨y, z⟩ := gv z; rw [z]; exact lively_gv ..
  have same : (if D.kept = true then s.t.afterCommit else s.t) = t := by rw [after_plain calm.plain, ite_self, calm.t]
  exact ⟨runOn_trade calm.live (same ▸ (A.lively _).sound hb k0 he live) op R', rfl, same, calm.whole, calm.live, rfl, calm.done, calm.ready, rfl, congrArg (· + 1) op, calm.inquiry, calm.found,
    calm.noted, calm.failed, R'⟩
theorem lands (step : Step) (forms : Forms) (Fr : Frame k T U t i past₀) (ex : Exits X k.K out T U t i wv E fin f g Q log₀ past₀)
    {p : PostCommit G γ} {p' : PostCommit G δ} (h : Pair t wv E e p p') : Lands X k.K out T U t i fin f g Q log₀ past₀ e p p' := by
  have S := Fr.indexed
  induction h with
  | @ask e x p p' _ ih =>
    intro log D s F v c past n h1 h2 A fuel calm w op R
    obtain ⟨D', cp, el, ed, ek⟩ := computes_serve (X := X) D x
    obtain ⟨_, ev⟩ := evals_serve (X := X) GameState.init.2 ⟨D.l.party, ⟨D.l.task, []⟩, 0, [], none, none⟩ x
    rw [ByteBlame.coordAfterCommit, LawfulMonad.bind_assoc]
    refine Trk.skip ev ?_
    dsimp only
    rw [← el, ← ed]
    exact ih _ log D' s F v c past n h1 h2 ⟨el ▸ A.t, el ▸ A.party, el ▸ A.counts, el ▸ A.n, ed ▸ A.due, el ▸ A.start, el ▸ A.plain, el ▸ A.small⟩ fuel calm w
      (el ▸ ek ▸ op) (Rest.step (f := fun y => lateP role 0 serve (p' y)) R cp)
  | @send e sn p p' he echo spread lists gv _ ih =>
    intro log D s F v c past n h1 h2 A fuel calm w op R
    obtain ⟨r, lg, st, wh, W⟩ := waits_of A calm op S.batch S.plain (by omega) gv R
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := fuel.1; have := fuel.2; omega⟩
    refine landed_sends calm w (indexed_inj S) S.batch.1.2.1 (Fr.stage _ (h2.length_le.trans (Nat.le_succ _))) r (advance_open (Nat.succ_ne_zero _) rfl calm.live) ?_
    refine round_mid (D := D.lively sn.step) (l := D.l) step forms Fr ex he echo spread lists ih (A.lively _) rfl (h1.trans (List.suffix_append _ _))
      (h2.trans (List.prefix_append _ _)) (fun z => by obtain ⟨y, z⟩ := gv z; rw [z]; exact lively_gv ..) ⟨fun _ => by have := fuel.1; omega, fun _ => by have := fuel.2; omega⟩ st wh lg ?_ W
    rw [List.length_append, show stagedBy (D.lively sn.step).l (D.lively sn.step).kept = stagedBy D.l D.kept from rfl, ← op, w.opened]; rfl
  | @last sn p p' hw echo =>
    intro log D s F v c past n h1 h2 A fuel calm w op R
    obtain ⟨r, lg, st, wh, W⟩ := waits_of A calm op S.batch S.plain (by omega) nofun R
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := fuel.1; omega⟩
    refine landed_sends calm w (indexed_inj S) S.batch.1.2.1 (Fr.stage _ (h2.length_le.trans (Nat.le_succ _))) r (advance_open (Nat.succ_ne_zero _) rfl calm.live) ?_
    exact round_last (D := D.lively sn.step) (l := D.l) step forms Fr ex hw echo (A.lively _) rfl (h1.trans (List.suffix_append _ _)) (h2.trans (List.prefix_append _ _))
      st wh lg W
  | done a b hE =>
    intro log D s F v c past n h1 h2 A fuel calm w op R
    rw [Road.late_done]
    exact ex.done _ _ _ _ D _ _ _ _ _ _ h1 h2 hE A (by by_contra z; have := A.due z; omega) calm w R
  | fail a b hE =>
    intro log D s F v c past n h1 h2 A fuel calm w op R
    rw [Road.late_fail]
    exact ex.done _ _ _ _ D _ _ _ _ _ _ h1 h2 hE A (by by_contra z; have := A.due z; omega) calm w R
theorem enters (step : Step) (forms : Forms) (Fr : Frame k T U t i past₀) (ex : Exits X k.K out T U t i wv E fin f g Q log₀ past₀)
    {sn : Outgoing G OutputShares} {p : Broadcast G → (Party G → Vals) → PostCommit G γ} {p' : Broadcast G → (Party G → Vals) → PostCommit G δ}
    (he : e ≤ 4 ∨ e = 17 ∨ e = 18) (echo : sn.echo ≠ ∅) (spread : sn.spread ↔ e = 1 ∨ e = 17) (lists : e = 0 → ¬ sn.lists)
    (next : ∀ r l, (sn.lists → (fit G.point t.parties t.f l).isSome) → Pair t wv E (e + 1) (p r l) (p' r l))
    {l : Link G} {log n v x opens c past} (A : At t i e D) (hl : D.l = lively l sn) (hlog : log₀ <:+ log) (hpast : past₀ <+: past)
    (live : e = 3 → D.l.live ≤ 32)
    (fuel : Fuel (e + 1) n) (ht : s.t = t) (wh : s.whole = U) (lg : s.log = none) (len : past.length = stagedBy D.l D.kept)
    (W : Waits X s (boardOf D.l D.kept) fun got => (RunState.landing (boardOf D.l D.kept) sn.spread got >>= onRound sn p').run D >>= fin) :
    Trk X log (rounds ofModel T i (Session.calls k.K out) (n + 1) s v x opens c past >>= f)
      (ByteBlame.coordAfterCommit U.partyList (.send sn p) l v x opens opens c D.due >>= g) Q :=
  round_mid step forms Fr ex he echo spread lists (fun r l u => lands step forms Fr ex (next r l u)) A hl hlog hpast live fuel ht wh lg len W
end Refine.MoulinMajorityFull.Coordinator.Committed
