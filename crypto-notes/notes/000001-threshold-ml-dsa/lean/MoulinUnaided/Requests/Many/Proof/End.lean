import MoulinUnaided.Requests.Many.Proof.Up
/-! # The joined game with lists and many keys, played through the scheme -/
noncomputable section
namespace MoulinUnaided.Requests.Many
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open MoulinUnaided.Lists (τ' rounds' State lists model' wide)
open IdealSigner (Oracle)
open Moulin.Engine (Tossed distM)
attribute [local irreducible] Prog.Same layout names handed
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ}
theorem redrawn_eq (v : Entry) (a : Engine.Account (Z.setup C R)) (u out) : redrawn v a u out =
    (match taskOf v.key a.t with | .keygen _ => Stock.key | _ => .pure 0 : PMF Pair).bind fun s =>
      (drawOf (· ∈ C) s (taskOf v.key a.t) (names v a u out)).map (kept C (taskOf v.key a.t) (Live a.t (Layout.unlisted out.told))) := by
  simp only [redrawn, drawOf, PMF.map_bind, PMF.map_comp]
  generalize taskOf v.key a.t = t
  cases t <;> rfl
variable (G Q Z C R) in
def both (x : (rest Q Z C R).Call) (u : Tr Z C R × St Q) : Prog Oracle Oracle.Answer ((rest Q Z C R).Reply x × Tr Z C R × St Q) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (translator G Q Z C R x u.1).serve (eager G Q C) u.2
abbrev Joint (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) := (Cfg Q × Lives) × Tossed (Z.setup C R)
variable (G Q Z C R) in
def answer (x : (rest Q Z C R).Call) (w : Joint Q Z C R) : Prog Oracle Oracle.Answer ((rest Q Z C R).Reply x × Joint Q Z C R) :=
  (later G Q Z C R).answer x w
theorem answer_toss (j y) (w : Joint Q Z C R) : answer G Q Z C R (.inr (none, .toss j y)) w = if w.2.length < R then
    (fun g => (some g, w.1, (j, y, g) :: w.2)) <$> sample (unif Engine.Coin) else pure (none, w) := rfl
theorem answer_final (v a u out) (w : Joint Q Z C R) : answer G Q Z C R (.inr (some v, .final a u out)) w = if Engine.Consistent layout w.2 a u out then
    admit G Q Z C R v.sid (taskOf v.key a.t) (Live a.t (Layout.unlisted out.told)) (redrawn v a u out) w else pure (none, w) := rfl
/-- The state holds the keys `κ`, and nothing is drawn for a session without a name. -/
def Holds (κ : Fin G → Pair) (u : St Q) : Prop :=
  u.2.2.1.2.1.key = .ofFn κ ∧ ∀ sid, u.2.2.1.1.named sid = none → u.2.2.1.1.drawn sid = none
theorem simulate (p : Prog (rest Q Z C R).Call (rest Q Z C R).Reply (Forgery τ')) (live coins b) (g' : Cfg Q)
    (g : (Fin G → Pair) → St Q) (μ : Fin G → PMF Pair) (hr : ∀ κ, Tied C live (g κ) g' ∧ Holds κ (g κ))
    (hb : b.named = g'.prep.named ∧ b.count = g'.prep.count) (hμ : ∀ j : Fin G, g'.prep.count.1 ≤ j → μ j = Stock.key) :
    (p.serve (answer G Q Z C R) ((g', live), coins) >>= fun r => (decide ·) <$> verdict r.1 r.2.1.1.log).Same
      (sample (each G μ) >>= fun κ => p.serve (both G Q Z C R) ((live, coins, b), g κ) >>= fun r => (decide ·) <$> verdict r.1 r.2.2.1) := by
  induction p generalizing live coins b g' g μ with
  | ret a => exact (Prog.Same.sample_const _ _).symm.trans (Prog.Same.right _ fun κ => .of_eq (congrArg (fun l => (decide ·) <$> verdict a l) ((hr κ).1 0).log))
  | draw d f ih =>
    refine .trans (Prog.Same.right (sample d) fun x => ih x live coins b g' g μ hr hb hμ) ?_
    exact Prog.Same.sample_comm d _ fun x κ => (f x).serve (both G Q Z C R) ((live, coins, b), g κ) >>= fun r => (decide ·) <$> verdict r.1 r.2.2.1
  | ask x f ih =>
    have e {σ : Type} (h) (w : σ) (k : Forgery τ' × σ → Prog Oracle Oracle.Answer Bool) : ((Prog.ask x f).serve h w >>= k) =
        h x w >>= fun r => (f r.1).serve h r.2 >>= k := LawfulMonad.bind_assoc (h x w) _ _
    simp only [e]
    rcases x with x | ⟨_ | v, ⟨j, y⟩ | ⟨a, u, out⟩⟩
    · have left : answer G Q Z C R (.inl x) ((g', live), coins) =
          (fun r => (r.1, (r.2, live), coins)) <$> gate Q live (model' Q).answer x g' := Functor.map_map ..
      by_cases ho : Open Q live x
      · have right (κ) : both G Q Z C R (.inl x) ((live, coins, b), g κ) =
            (fun r => (patch Q live x r.1, (live, coins, b), r.2)) <$> host Q C x (g κ) := by
          simp only [both, translator, Requests.translator, gate_open ho, serve_map, serve_call, Functor.map_map, (lazily_of (open_names ho)).2]
        simp only [left, right, gate_open ho, bind_map_left]
        refine Lock.family _ (fun κ => ((hr κ).1.step x ho).leaves (host_stays x (g κ))) fun r A h => ?_
        refine (ih r.1 live coins b r.2 (fun κ => (A κ).2) μ (fun κ => ⟨(h κ).1.2.1, (h κ).2.1.2.2.1.trans (hr κ).2.1, fun sid c => ?_⟩)
          ⟨hb.1.trans (h 0).1.2.2.1.symm, hb.2.trans (h 0).1.2.2.2.symm⟩ fun j c => hμ j ((h 0).1.2.2.2 ▸ c)).trans
          (Prog.Same.right _ fun κ => .of_eq ?_)
        · have c' := (h κ).2.1.1 ▸ c
          exact ((h κ).2.1.2.2.2.1 sid c').trans ((hr κ).2.2 sid c')
        · rw [← (h κ).1.1]
      · obtain ⟨r, hq⟩ := gate_shut ho
        simp only [left, both, translator, Requests.translator, hq, map_pure, serve_pure, pure_bind]
        exact ih r live coins b g' g μ hr hb hμ
    · by_cases h : coins.length < R
      · erw [answer_toss, if_pos h, bind_map_left]
        simp only [both, translator, Requests.translator, if_pos h, bind_map_left, serve_map, serve_sample, Functor.map_map]
        exact .trans (Prog.Same.right _ fun c => ih (some c) live (_ :: coins) b g' g μ hr hb hμ) (Prog.Same.sample_comm ..)
      · erw [answer_toss, if_neg h]
        simp only [both, translator, Requests.translator, if_neg h]
        exact ih none live coins b g' g μ hr hb hμ
    · exact ih none live coins b g' g μ hr hb hμ
    · exact ih none live coins b g' g μ hr hb hμ
    by_cases hc : Engine.Consistent layout coins a u out
    swap
    · erw [answer_final, if_neg hc]
      simp only [both, translator, if_neg hc]
      exact ih none live coins b g' g μ hr hb hμ
    let t := taskOf v.key a.t; let L := Live a.t (Layout.unlisted out.told); let N := names v a u out
    have tb : Takes G Q C b v.sid t ↔ Takes G Q C g'.prep v.sid t := takes_congr (by rw [hb.1]) hb.2
    by_cases h : Takes G Q C g'.prep v.sid t
    swap
    · erw [answer_final, if_pos hc, admit, if_neg h]
      simp only [both, translator, if_pos hc]
      rw [if_neg (mt tb.1 h)]
      exact ih (some ()) live coins b g' g μ hr hb hμ
    have cnt (κ) : (g κ).2.2.1.1.count = g'.prep.count := ((hr κ).1 0).shared.count
    have free (κ) : (g κ).2.2.1.1.named v.sid = none :=
      Option.map_eq_none_iff.1 ((((hr κ).1 0).shared.named v.sid).trans (congrArg (Option.map _) h.1))
    have right (κ) : both G Q Z C R (.inr (some v, .final a u out)) ((live, coins, b), g κ) = (fun F => (some (),
        (update live v.sid L, coins, name G Q C b v.sid t), (g κ).on (setAhead (named G Q C v.sid t N (g κ).2.2.1) v.sid F))) <$>
          sample (ahead C (named G Q C v.sid t N (g κ).2.2.1).2.1 v.sid t N) := by
      simp only [both, translator, if_pos hc]
      rw [if_pos (tb.2 h), serve_seq, serve_call, eager, if_pos nofun, if_pos ((takes_congr (by simp only [free κ, h.1]) (cnt κ)).2 h)]
      rfl
    let after' (f) : Cfg Q := { g' with shared := (({ name G Q C g'.prep v.sid t with drawn := update g'.prep.drawn v.sid (some f) }, 0), g'.shared.2) }
    have next (f' F μ') (hF : ∀ s, kept C t L (F s) = f') (h2 : ∀ j : Fin G, (after' f').prep.count.1 ≤ j → μ' j = Stock.key) :=
      ih (some ()) (update live v.sid L) coins (name G Q C b v.sid t) (after' f')
        (fun κ => (g κ).on (setAhead (named G Q C v.sid t N (g κ).2.2.1) v.sid F)) μ' (fun κ => ⟨(hr κ).1.enter N L F h ((hr κ).2.2 _ (free κ)) hF,
          by simp only [St.on, setAhead, named, free κ, if_true]; exact (hr κ).2.1, fun j c => by
            have k := upTo_keeps (G := G) (Q := Q) (C := C) (g κ).2.2.1.1 v.sid t N
            exact (congrFun k.1 j).trans ((hr κ).2.2 j (by_contra fun d => d ((k.2.2 j (.inl d)).symm.trans c)))⟩) (name_congr hb.1 hb.2 ..) h2
    have count := takes_count h
    erw [answer_final, if_pos hc, admit, if_pos h, bind_map_left, redrawn_eq]
    simp only [right, bind_map_left]
    by_cases ht : ∀ c, t ≠ .keygen c
    · obtain ⟨ν, h1, h2, h3⟩ := ahead_apart (C := C) ht v.sid N L
      have : (match taskOf v.key a.t with | .keygen _ => Stock.key | _ => .pure 0 : PMF Pair) = .pure 0 := by
        split; exacts [absurd ‹_› (ht _), rfl]
      rw [this, PMF.pure_bind, h2, PMF.map_comp]
      simp only [h1]
      refine .trans (Prog.Same.sample_map ..) (.trans (Prog.Same.sample_right _ fun F hF => next _ F μ (h3 F hF) fun j c => hμ j ?_)
        (Prog.Same.sample_comm ..))
      exact le_trans (count.1 ▸ Nat.le_add_right ..) c
    · obtain ⟨c, ht⟩ : ∃ c, t = .keygen c := by simpa using ht
      have one : gens t = 1 := by rw [ht]; rfl
      let j : Fin G := ⟨g'.prep.count.1, by omega⟩
      have key (κ) : ahead C (named G Q C v.sid t N (g κ).2.2.1).2.1 v.sid t N = (drawOf (· ∈ C) (κ j) t N).map fun f _ => f := by
        simp only [ht, ahead, keyAt, named, free κ, if_true, Task.old, Option.getD_none, update_self, (hr κ).2.1, cnt κ]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.2), List.getElem_ofFn]
      simp only [key, show taskOf v.key a.t = _ from ht]
      rw [each_split μ j, hμ j le_rfl, ← ht]
      refine .trans (Prog.Same.sample_bind ..) (.trans (Prog.Same.right _ fun s => ?_) (Prog.Same.sample_bind ..).symm)
      refine .trans (Prog.Same.sample_map ..) (.trans (Prog.Same.right _ fun f => next _ (fun _ => f) (update μ j (.pure s)) (fun _ => rfl)
        fun i c => ?_) (.trans (Prog.Same.sample_comm ..) (Prog.Same.sample_right _ fun κ hκ => ?_)))
      · have : (after' (kept C t L f)).prep.count.1 = g'.prep.count.1 + 1 := one ▸ count.1
        rw [update_of_ne fun e => by rw [e] at c; exact absurd c (by rw [this]; exact Nat.not_succ_le_self _), hμ i (le_trans (Nat.le_succ _) (this.symm.le.trans c))]
      · rw [each_at μ j s hκ]; exact .symm (Prog.Same.sample_map ..)
attribute [local irreducible] redrawn Engine.crs Engine.trapdoor
def first (Q : Caps) (C : Finset ℕ) (κ : Fin G → Pair) : St Q :=
  (⟨(), C.toList.map .corrupt⟩, fun _ => (.init, fun _ => none), (.empty, ⟨.ofFn κ, 0⟩, fun _ => none), .init _)
theorem game_many (A : Adversary (Lists.Keys.lists G Q) (Forgery τ')) : (Lists.Keys.model' G Q).game C ((Lists.Keys.model' G Q).bearing.unanswered 4) A =
    sample (each G fun _ => Stock.key) >>= fun κ => (A ((), fun i => if i ∈ C then some (.init, fun _ => none) else none)).serve (Lists.Keys.model' G Q).answer
      ((first Q C κ).up G) >>= fun r => (Lists.Keys.model' G Q).bearing.unanswered 4 r.1 r.2 := by
  generalize (Lists.Keys.model' G Q).bearing.unanswered 4 = win
  rw [Model.game, Model.play]
  simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, St.up, first, up, List.map_map]
  congr! 5
theorem translates : Translates := fun G Q Z C R B => by
  let i : (rest Q Z C R).I := ((), fun i => if i ∈ C then some (.init, fun _ => none) else none)
  have h1 := simulate (G := G) (B i) (fun _ _ => False) [] .empty (.start C Q 0) (first Q C) (fun _ => Stock.key)
    (fun κ => ⟨fun σ => ⟨rfl, fun i => by simp [St.cfg, first, Log.Corrupt], ⟨rfl, rfl, fun _ => rfl, rfl, rfl, nofun, rfl, nofun⟩,
      fun _ _ => ⟨⟨rfl, fun _ _ _ => rfl, nofun, nofun⟩, rfl⟩, fun _ _ _ => id⟩, rfl, fun _ _ => rfl⟩) ⟨rfl, rfl⟩ fun _ _ => rfl
  have h2 : ((Lists.Keys.model' G Q).game C ((Lists.Keys.model' G Q).bearing.unanswered 4) (translate G B)).Same (sample (each G fun _ => Stock.key) >>= fun κ =>
      (B i).serve (both G Q Z C R) ((fun _ _ => False, [], .empty), first Q C κ) >>= fun r => verdict r.1 r.2.2.1) := by
    rw [game_many]
    refine Prog.Same.right _ fun κ => (play_up (C := C) _ _ ⟨fun _ => rfl, fun i => by simp [first, Log.Corrupt]⟩).trans
      ((lazy_eager verdict _ _ [] nofun fun _ _ => ⟨rfl, rfl⟩).trans ?_)
    rw [show fillSt C [] (first Q C κ) = .pure (first Q C κ) from (congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)]
    refine .trans (Prog.Same.sample_pure ..) (.of_eq ?_)
    simp only [serve_map, serve_serve_pair, bind_map_left]; rfl
  have h3 := (h1.trans (.of_eq (by simp only [_root_.map_bind]))).trans (h2.map (decide ·)).symm
  rw [Engine.After.ideal, (Hop.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1, Lists.Keys.forgery, Model.adv, pr_decide]
  exact le_of_eq (congrArg (fun μ : PMF Bool => (μ true).toReal) (h3.lazy_eq Oracle.law fun _ => none))
theorem admit_coins (sid t L p) (w : (after Q Z C R).σ) (c) :
    admit G Q Z C R sid t L p (w.1, c) = (fun o => (o.1, o.2.1, c)) <$> admit G Q Z C R sid t L p w := by
  simp only [admit]; split_ifs
  exacts [rfl, rfl]
theorem ruled (hG : Gives) (ok : Z.Ok C) : (later G Q Z C R).IdealRules layout := by
  let K := rest Q Z C R
  have st {β : Type} (p : Prog Oracle Oracle.Answer (β × K.St)) (T) : distM 0 ((later G Q Z C R).step p T) = K.law p T := K.law_step layout p T
  have one (x z T) : distM 0 ((Coin.Prog.ask x .ret).serve (later G Q Z C R).upper.answer (z, T)) = K.law ((later G Q Z C R).answer x z) T :=
    (congrArg _ (bind_pure ((later G Q Z C R).upper.answer x (z, T)))).trans (st _ _)
  refine ⟨(·.2), fun w c => (w.1, c), fun _ _ => True, ⟨fun w c => ⟨rfl, fun _ => rfl, rfl, fun _ => .rfl⟩,
    fun r hr => K.law_init _ r (st _ _ ▸ hr), ?_,
    fun v e w c => (st _ _).trans ((K.law_coins (admit_coins _ _ _ _ w.1 c) _).trans (congrArg _ (st _ _)).symm),
    fun v e w => ⟨fun h => absurd trivial h, fun _ r hr => ?_⟩,
    fun ρ v w => (one (.inr (none, .toss ρ v)) w.1 w.2).trans (K.law_coin layout w.1 w.2 ρ v),
    fun v a u out w h1 h2 h3 h4 h5 h6 => (one (.inr (some v, .final a u out)) w.1 w.2).trans ?_,
    fun v a u out w h => absurd trivial h, fun v w e e' h1 h2 h3 h4 => ?_⟩, fun _ _ _ => rfl⟩
  · rintro (x | x) w c h
    · exact (st _ _).trans ((K.law_coins (K.outer_coins layout w.1 x c) _).trans (congrArg _ (st _ _)).symm)
    · exact absurd h (by simp)
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 (st _ _ ▸ hr)
    simp only [later, admit] at hy
    split_ifs at hy
    · obtain ⟨f, -, hf⟩ := (PMF.mem_support_bind_iff ..).1 hy
      cases (PMF.mem_support_pure_iff ..).1 hf; rfl
    · cases (PMF.mem_support_pure_iff ..).1 hy; rfl
  · have hc : Engine.Consistent layout w.1.2 a u out := ⟨h1, h2, h3, h4, h5, h6⟩
    have law : redrawn v a u out = (given Engine.prior (a.Agrees u)).bind fun u' => handed v (Engine.honestPart (a.entry u' out)) := by
      unfold redrawn; exact (hG Z C R v _ a u out 0 ok hc).symm
    have e (u') : distM 0 ((later G Q Z C R).upper.enter v (a.entry u' out) w) = K.law (admit G Q Z C R v.sid (taskOf v.key a.t)
        (Live a.t (Layout.unlisted out.told)) (handed v (Engine.honestPart (a.entry u' out))) w.1) w.2 := st _ _
    rw [show (later G Q Z C R).answer (.inr (some v, .final a u out)) w.1 = admit G Q Z C R v.sid (taskOf v.key a.t)
      (Live a.t (Layout.unlisted out.told)) (redrawn v a u out) w.1 from if_pos hc, law]
    simp only [e, admit]
    split_ifs
    · show (PMF.bind (PMF.bind _ _) _).map _ = _
      rw [PMF.bind_bind, PMF.map_bind]; rfl
    · exact (PMF.bind_const ..).symm
  · show (later G Q Z C R).step (admit G Q Z C R _ _ _ _ w.1) w.2 = (later G Q Z C R).step (admit G Q Z C R _ _ _ _ w.1) w.2
    rw [Engine.honestPart_congr h1 h2 h3 h4, h1, h2]
theorem later_one : later 1 Q Z C R = drawn Q Z C R := by
  have nm (b : Prep) (sid t) : name 1 Q C b sid t = b.name Q (· ∈ C) sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ := by cases t <;> rfl
  have tk (b : Prep) (sid t) : Takes 1 Q C b sid t = Joined.Takes Q C b sid t := by rw [Takes, nm]; rfl
  refine congrArg₂ (fun h e => ({ after Q Z C R with answer := h, enter := e } : Engine.After (rest Q Z C R).face (Forgery τ'))) ?_ ?_
  · funext x w
    rcases x with x | ⟨_ | v, _ | ⟨a, u, out⟩⟩ <;> first | rfl | skip
    simp only [Engine.Draw.functionality, draw, admit, nm, tk, true_and]
    by_cases hc : Engine.Consistent layout w.2 a u out
    swap
    · erw [if_neg hc, if_neg hc]; rfl
    erw [if_pos hc, if_pos hc]
    by_cases h : Joined.Takes Q C w.1.1.shared.1.1 v.sid (taskOf v.key a.t)
    · erw [if_pos h, if_pos h]; rfl
    · erw [if_neg h, if_neg h]; rfl
  · funext v e w
    refine Eq.trans ?_ (if_pos trivial).symm
    simp only [admit, nm, tk]
    show _ = _ <$> ite (Joined.Takes Q C w.1.1.shared.1.1 v.sid (taskOf v.key e.t)) _ _
    split_ifs <;> rfl
theorem translator_calls {c : Move (lists Q) → Bool} {d : (rest Q Z C R).Call → Bool} (h1 : ∀ x, d (.inl x) = c x)
    (h2 : ∀ y sid t N, (c (.ideal none (.inl (.name sid t N)))).toNat ≤ (d (.inr y)).toNat) (x w) :
    Law.Calls c (translator G Q Z C R x w) (d x).toNat := by
  rcases x with x | ⟨_ | v, _ | _⟩
  · rw [h1]
    have : Law.Calls c ((patch Q w.1 x ·, w) <$> (call x : Prog (Move (lists Q)) Move.Reply _)) (c x).toNat := ⟨le_rfl, fun _ => trivial⟩
    cases x <;> simp only [translator, Requests.translator, gate] <;> (try split_ifs) <;> first | exact this | exact True.intro
  · simp only [translator, Requests.translator]; split_ifs; exacts [fun _ _ => trivial, trivial]
  · trivial
  · trivial
  · simp only [translator]; split_ifs; exacts [⟨h2 .., fun _ => trivial⟩, trivial, trivial]
end MoulinUnaided.Requests.Many
