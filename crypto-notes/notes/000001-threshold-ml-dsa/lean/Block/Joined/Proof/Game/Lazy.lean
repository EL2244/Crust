import Block.Joined.Proof.Game.Fill
/-! # The scheme with the draw at the naming of a session -/
noncomputable section
namespace Block.Joined
open Common Common.Threshold Common.Channels Moulin Classical Function
open IdealSigner (Oracle)
variable [p : Params] {Q : Caps} {C : Finset ℕ}
attribute [local irreducible] Prog.Same

abbrev Sh := (Prep × Pair) × Board rounds
abbrev Call := (Oracle ⊕ Ask) ⊕ Act rounds rounds.V rounds.D
def isName : Call → Bool | .inl (.inr (.name ..)) | .inl (.inr (.coin _)) => true | _ => false
/-- How the calls of an honest step are answered. -/
def link (Q : Caps) (bad : ℕ → Prop) (i : ℕ) (y : Call) (z : Sh) :
    Prog Oracle Oracle.Answer (Two (Two Oracle.Answer Ask.Ans) (Act.Ans rounds) y × Sh) :=
  ((protocol Q).route y).serve ((scheme Q).link bad i) z
def fillSh (bad : ℕ → Prop) (L : List ℕ) (z : Sh) : PMF Sh := (fill bad z.1.2 L z.1.1).map fun b => ((b, z.1.2), z.2)
variable {bad : ℕ → Prop} {i : ℕ}
theorem link_oracle (x z) : link Q bad i (.inl (.inl x)) z = (·, z) <$> call x := by
  simp only [link, Protocol.route, Prog.serve, Scheme.link]; exact bind_pure (m := Prog _ _) _
theorem link_act (y : Act rounds rounds.V rounds.D) (z : Sh) : link Q bad i (.inr y) z =
    (pure (if bad i then (Act.idle (τ := τ) y, z) else ((Board.act bad i y z.2).1, z.1, (Board.act bad i y z.2).2)) : Prog _ _ (y.Ans × Sh)) := by
  simp only [link, Protocol.route, Prog.serve, Scheme.link]; rfl
theorem fetch_same (c sid t new) (b : Prep) (s : Pair) : ((protocol Q).ideal bad (some c) (.fetch sid t new) (b, s)).Same
    ((fun r => (r.1, r.2, s)) <$> sample (fetchP bad s c sid t new b)) := by
  simp only [Prep.answer, fetchP]
  cases b.may bad c sid t new with
  | none => exact (Prog.Same.sample_pure (none, b) fun r => pure (r.1, r.2, s)).symm
  | some N =>
    simp only [Option.elim_some, ← bind_pure_comp]
    refine .trans ?_ (Prog.Same.sample_map ..).symm
    cases b.drawn sid with
    | none =>
      simp only [Option.elim_none, LawfulMonad.bind_assoc, pure_bind, drawOf]
      exact .symm (.trans (Prog.Same.sample_bind ..) (Prog.Same.right _ fun x => Prog.Same.sample_map ..))
    | some f => exact (Prog.Same.sample_pure f fun a => pure (some (a c), b.give c sid new a, s)).symm
theorem link_fetch (sid t new) (z : Sh) : (link Q bad i (.inl (.inr (.fetch sid t new))) z).Same
    ((fun r => (r.1, (r.2, z.1.2), z.2)) <$> sample (fetchP bad z.1.2 i sid t new z.1.1)) := by
  have := (fetch_same (Q := Q) (bad := bad) i sid t new z.1.1 z.1.2).map fun r => (r.1, r.2, z.2)
  rw [Functor.map_map] at this
  refine .trans (.of_eq ?_) this
  simp only [link, Protocol.route, Prog.serve, Scheme.link]; exact bind_pure (m := Prog _ _) _
theorem link_join (sid) (z : Sh) : link Q bad i (.inl (.inr (.join sid))) z =
    pure ((), (if bad i then z.1.1 else z.1.1.join sid, z.1.2), z.2) := by
  have e : link Q bad i (.inl (.inr (.join sid))) z =
      (fun r => (r.1, r.2, z.2)) <$> (protocol Q).ideal bad (some i) (.join sid) z.1 := by
    simp only [link, Protocol.route, Prog.serve, Scheme.link]; exact bind_pure (m := Prog _ _) _
  rw [e]
  split_ifs with c
  · rw [join_corrupt Q sid z.1 (by rintro _ ⟨⟩; exact c)]; rfl
  · rw [join_honest Q sid z.1 c]; rfl
theorem comm_still {α : Type} (L) (p : Board rounds → Prog Oracle Oracle.Answer (α × Board rounds)) (z : Sh) :
    Comm (fillSh bad L) (fun z => (fun r => (r.1, z.1, r.2)) <$> p z.2) z := by
  simp only [Comm, bind_map_left, fillSh]
  refine .trans (Prog.Same.right _ fun r => ((map_sample ..).symm.map _)) (.trans ?_ (Prog.Same.sample_map ..).symm)
  simp only [Functor.map_map, ← bind_pure_comp]
  simp only [LawfulMonad.bind_assoc, pure_bind]
  exact (Prog.Same.sample_comm _ (p z.2) fun b r => pure (r.1, (b, z.1.2), r.2)).symm
theorem comm_link (L) (y z) (hy : isName y = false) : Comm (fillSh bad L) (link Q bad i y) z := by
  rcases y with (x | (_ | ⟨sid, t, new⟩ | sid | _)) | y
  · rw [funext (link_oracle x)]
    simpa only [Functor.map_map] using comm_still L (fun b => (·, b) <$> call x) z
  · cases hy
  · refine .trans (Prog.Same.left (link_fetch ..) _) (.trans ?_ (Prog.Same.right _ fun z => (link_fetch ..).symm))
    simp only [bind_map_left, fillSh]
    refine .trans (Prog.Same.right _ fun r => map_sample ..) (.trans (sample_seq ..)
      (.trans (.of_eq (congrArg _ ?_)) (.trans (sample_seq ..).symm (Prog.Same.right _ fun z => (map_sample ..).symm))))
    have := congrArg (PMF.map fun r : Option Fetched × Prep => (r.1, (r.2, z.1.2), z.2)) (fetch_fill (bad := bad) (s := z.1.2) i sid t new L z.1.1)
    simpa only [PMF.map_bind, PMF.map_comp, PMF.bind_map, comp_def] using this
  · rw [funext (link_join sid)]
    by_cases h : bad i
    · simpa only [h, if_true, map_pure] using comm_still L (fun b => pure ((), b)) z
    · simp only [h, if_false, Comm, pure_bind, fillSh, join_fill, PMF.map_comp]
      refine .trans ?_ (Prog.Same.sample_map ..).symm
      rw [← bind_pure_comp]
      exact Prog.Same.sample_map ..
  · cases hy
  · rw [funext (link_act y)]
    by_cases h : bad i
    · simpa only [h, if_true, map_pure] using comm_still L (fun b => pure (Act.idle (τ := τ) y, b)) z
    · simpa only [h, if_false, map_pure] using comm_still L (fun b => pure (Board.act bad i y b)) z
/-- What an honest step keeps of the resource. -/
def Kept' (z z' : Sh) : Prop := z'.1.1.named = z.1.1.named ∧ z'.1.1.count = z.1.1.count ∧ z'.1.2 = z.1.2 ∧
  ∀ sid, (z.1.1.named sid = none → z'.1.1.drawn sid = z.1.1.drawn sid) ∧ (z.1.1.drawn sid ≠ none → z'.1.1.drawn sid ≠ none)
theorem link_kept (z₀ : Sh) (y z) (hy : isName y = false) (h : Kept' z₀ z) : Leaves (fun r => Kept' z₀ r.2) (link Q bad i y z) := by
  rcases y with (x | (_ | ⟨sid, t, new⟩ | sid | _)) | y
  · rw [link_oracle]; exact fun _ => h
  · cases hy
  · have give {N f} (hm : z.1.1.may bad i sid t new = some N) : Kept' z₀ ((z.1.1.give i sid new f, z.1.2), z.2) := by
      refine ⟨h.1, h.2.1, h.2.2.1, fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
      · refine (update_of_ne (fun e => ?_) ..).trans ((h.2.2.2 j).1 hj)
        rw [← h.1, e, may_named hm] at hj; cases hj
      · show update z.1.1.drawn sid (some f) j ≠ none
        by_cases e : j = sid
        · subst e; simp
        · rw [update_of_ne e]; exact (h.2.2.2 j).2 hj
    obtain ⟨⟨b, s⟩, o⟩ := z
    simp only [link, Protocol.route, Prog.serve, Scheme.link, Prep.answer]
    cases hm : b.may bad i sid t new with
    | none => exact h
    | some N =>
      cases b.drawn sid with
      | none => exact fun _ _ => give hm
      | some f => exact give hm
  · rw [link_join]; split_ifs <;> exact h
  · cases hy
  · rw [link_act]; split_ifs <;> exact h
def Cfg.setSh (g : Cfg Q) (z : Sh) : Cfg Q := { g with shared := z }
/-- The game's answers, where the resource draws when a session is named. -/
def eager (Q : Caps) (C : Finset ℕ) : (x : Move (scheme Q)) → Cfg Q → Prog Oracle Oracle.Answer (x.Reply × Cfg Q)
  | .ideal c (.inl (.name sid t N)), g => if ∀ i ∈ c, g.log.Corrupt i then
      if Enters Q C g.prep sid t then (fun f => (some (), g.enter C sid t N f)) <$> sample (drawOf (· ∈ C) g.key t N)
      else pure (some (), g)
    else pure (none, g)
  | x, g => (model Q).answer x g
def Move.names : Move (scheme Q) → Prop | .ideal _ (.inl (.name ..)) => True | _ => False
theorem eager_of {x : Move (scheme Q)} (h : ¬ Move.names x) : eager Q C x = (model Q).answer x := by
  funext g
  rcases x with _ | _ | _ | ⟨c, (_ | _ | _ | _) | _⟩ <;> first | rfl | exact absurd trivial h
theorem step_eq (i n x) (g : Cfg Q) : (model Q).answer (.step i n x) g =
    if ¬ g.log.Corrupt i ∧ (model Q).allows g.log i n x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i n t) then sample (PMF.pure ()) >>= fun _ =>
      (fun r => (some r.1.1, ⟨g.log.add (.step i n x r.1.1.1 r.1.1.2), @update _ _ (fun _ _ => propDecidable _) g.state i r.1.2, r.2⟩)) <$>
        ((g.state i).step i n x).serve (link Q g.log.Corrupt i) g.shared
    else pure (none, g) := by
  simp only [Model.answer, serve_via, ← bind_pure_comp]; rfl
def Move.steps : Move (scheme Q) → Prop | .step .. => True | _ => False
def Move.tosses : Move (scheme Q) → Prop | .ideal _ (.inl (.coin _)) => True | _ => False
theorem answer_coin (c sid) (g : Cfg Q) : (model Q).answer (.ideal c (.inl (.coin sid))) g = if ∀ i ∈ c, g.log.Corrupt i then
    if g.prep.Tosses Q sid then (fun k => (some (some k), g.setSh ((g.prep.toss sid k, g.key), g.shared.2))) <$> sample (unif kit.Pub)
    else pure (some (g.prep.coins.lookup sid), g) else pure (none, g) := by
  simp only [Model.answer]
  by_cases c1 : ∀ i ∈ c, g.log.Corrupt i
  · rw [if_pos c1, if_pos c1]
    show _ <$> (fun r => (r.1, r.2, g.shared.2)) <$> (protocol Q).ideal g.log.Corrupt c (.coin sid) g.shared.1 = _
    rw [ideal_coin]
    by_cases c2 : g.prep.Tosses Q sid
    · rw [if_pos c2, if_pos (by exact c2)]; rfl
    · rw [if_neg c2, if_neg (by exact c2)]; rfl
  · rw [if_neg c1, if_neg c1]
/-- A move that is no step, no naming and no call of the coin touches the board alone. -/
theorem answer_still {x : Move (scheme Q)} (hs : ¬ Move.steps x) (hn : ¬ Move.names x) (ht : ¬ Move.tosses x) (w : Log (scheme Q)) :
    ∃ p : Board rounds → Prog Oracle Oracle.Answer (x.Reply × Board rounds), ∀ g : Cfg Q, g.log = w →
      (model Q).answer x g = (fun r => (r.1, g.setSh (g.shared.1, r.2))) <$> p g.shared.2 := by
  rcases x with z | ⟨i, n, x⟩ | i | ⟨c, (_ | ⟨sid, t, new⟩ | sid | _) | y | y⟩
  · exact ⟨fun b => (·, b) <$> call z, fun g _ => rfl⟩
  · exact absurd trivial hs
  · exact ⟨fun b => pure (none, b), fun g _ => by simp only [Model.answer, model, capped, Model.static, false_and, if_false]; rfl⟩
  · exact absurd trivial hn
  · refine ⟨fun b => pure (if ∀ i ∈ c, w.Corrupt i then some none else none, b), fun g e => ?_⟩
    subst e
    simp only [Model.answer]
    split_ifs with hc
    · rcases c with _ | c
      · rfl
      · have : g.shared.1.1.may g.log.Corrupt c sid t new = none := by
          simp only [Prep.may, Option.bind_eq_none_iff]; exact fun _ _ => if_neg fun h => h.2.1 (hc c rfl)
        simp only [Prep.answer, this]; rfl
    · rfl
  · refine ⟨fun b => pure (if ∀ i ∈ c, w.Corrupt i then some () else none, b), fun g e => ?_⟩
    subst e
    simp only [Model.answer]
    split_ifs with hc
    · show _ <$> (fun r => (r.1, r.2, g.shared.2)) <$> (protocol Q).ideal g.log.Corrupt c (.join sid) g.shared.1 = _
      rw [join_corrupt Q sid _ hc]; rfl
    · rfl
  · exact absurd trivial ht
  · refine ⟨fun b => pure (if ∀ i ∈ c, w.Corrupt i then some (Act.idle (τ := τ) y) else none, b), fun g e => ?_⟩
    subst e
    simp only [Model.answer]
    split_ifs with hc
    · rcases c with _ | c
      · rfl
      · simp only [if_pos (hc c rfl)]; rfl
    · rfl
  · refine ⟨fun b => pure (if ∀ i ∈ c, w.Corrupt i then (some (b.look w.Corrupt y).1, (b.look w.Corrupt y).2) else (none, b)), fun g e => ?_⟩
    subst e
    simp only [Model.answer]
    split_ifs <;> rfl
/-- Each move but a naming keeps the names, the key and the corrupt set. -/
theorem answer_kept (hN : NoName) {x : Move (scheme Q)} (h : ¬ Move.names x) (g : Cfg Q) :
    Leaves (fun r => Kept' g.shared r.2.shared ∧ ∀ i, r.2.log.Corrupt i ↔ g.log.Corrupt i) ((model Q).answer x g) := by
  have refl : Kept' g.shared g.shared := ⟨rfl, rfl, rfl, fun _ => ⟨fun _ => rfl, id⟩⟩
  by_cases hs : Move.steps x
  · rcases x with _ | ⟨i, n, x⟩ | _ | _ <;> first | exact hs.elim | skip
    rw [step_eq]
    split_ifs
    · exact fun _ => Leaves.map _ ((leaves_serve (link_kept g.shared) _ (hN ..) _ refl).mono fun r hr =>
        ⟨hr, fun j => by simp [Log.Corrupt, Log.add]⟩)
    · exact ⟨refl, fun _ => .rfl⟩
  by_cases ht : Move.tosses x
  · rcases x with _ | _ | _ | ⟨c, (_ | _ | _ | sid) | _⟩ <;> first | exact ht.elim | skip
    rw [answer_coin]
    split_ifs
    exacts [fun _ => ⟨refl, fun _ => .rfl⟩, ⟨refl, fun _ => .rfl⟩, ⟨refl, fun _ => .rfl⟩]
  · obtain ⟨p, hp⟩ := answer_still hs h ht g.log
    rw [hp g rfl]
    exact Leaves.map _ (Leaves.of_forall (fun _ => ⟨refl, fun _ => .rfl⟩) _)
def fillCfg (C : Finset ℕ) (L : List ℕ) (g : Cfg Q) : PMF (Cfg Q) := (fillSh (· ∈ C) L g.shared).map g.setSh
theorem comm_answer (hN : NoName) {x : Move (scheme Q)} (h : ¬ Move.names x) (L) (g : Cfg Q) (hc : ∀ i, g.log.Corrupt i ↔ i ∈ C) :
    Comm (fillCfg C L) ((model Q).answer x) g := by
  have hb : g.log.Corrupt = (· ∈ C) := funext fun i => propext (hc i)
  refine .trans ?_ (Prog.Same.sample_map ..).symm
  refine .trans (Prog.Same.right _ fun r => ((map_sample ..).symm.map _)) ?_
  simp only [Functor.map_map]
  by_cases hs : Move.steps x
  · rcases x with _ | ⟨i, n, x⟩ | _ | _ <;> first | exact hs.elim | skip
    simp only [step_eq, Cfg.setSh, hb]
    split_ifs
    · simp only [LawfulMonad.bind_assoc, bind_map_left]
      refine .trans (Prog.Same.sample_pure ..) (.trans ?_ (Prog.Same.right _ fun z => (Prog.Same.sample_pure ..).symm))
      simpa only [bind_pure_comp] using (comm_serve (comm_link L) _ (hN ..) g.shared).then fun r =>
        pure (some r.1.1, (⟨g.log.add (.step i n x r.1.1.1 r.1.1.2), @update _ _ (fun _ _ => propDecidable _) g.state i r.1.2, r.2⟩ : Cfg Q))
    · simp only [pure_bind, bind_pure_comp]; exact .refl _
  by_cases ht : Move.tosses x
  · rcases x with _ | _ | _ | ⟨c, (_ | _ | _ | sid) | _⟩ <;> first | exact ht.elim | skip
    have keep (b) (h : b ∈ (fill (· ∈ C) g.key L g.prep).support) : b.joined = g.prep.joined ∧ b.coins = g.prep.coins :=
      (fill_keeps L _ b h).2.2.1
    have same (b) (h : b ∈ (fill (· ∈ C) g.key L g.prep).support) : b.Tosses Q sid ↔ g.prep.Tosses Q sid := by
      simp only [Prep.Tosses, keep b h]
    refine .trans ?_ (Prog.Same.sample_map ..).symm
    rw [answer_coin]
    by_cases h1 : ∀ i ∈ c, g.log.Corrupt i
    swap
    · rw [if_neg h1, pure_bind, ← bind_pure_comp]
      refine (Prog.Same.sample_map ..).trans (Prog.Same.right _ fun b => .of_eq ?_)
      rw [answer_coin, if_neg (by exact h1)]
    rw [if_pos h1]
    by_cases h2 : g.prep.Tosses Q sid
    · rw [if_pos h2, bind_map_left]
      refine .trans (Prog.Same.right _ fun k => ?_) (.trans (Prog.Same.sample_comm _ (sample (fill (· ∈ C) g.key L g.prep)) fun k b =>
        pure (some (some k), g.setSh ((b.toss sid k, g.key), g.shared.2))) (Prog.Same.sample_right _ fun b hb => .of_eq ?_))
      · rw [← bind_pure_comp]
        refine (Prog.Same.sample_map ..).trans ?_
        show (sample (fill (· ∈ C) g.key L (g.prep.toss sid k)) >>= _).Same _
        rw [toss_fill]
        exact Prog.Same.sample_map ..
      · rw [answer_coin, if_pos (by exact h1), if_pos (by exact (same b hb).2 h2)]; rfl
    · rw [if_neg h2, pure_bind, ← bind_pure_comp]
      refine (Prog.Same.sample_map ..).trans (Prog.Same.sample_right _ fun b hb => .of_eq ?_)
      rw [answer_coin, if_pos (by exact h1), if_neg (by exact mt (same b hb).1 h2), ← (keep b hb).2]; rfl
  · obtain ⟨p, hp⟩ := answer_still hs h ht g.log
    simp only [hp g rfl, fun z => hp (g.setSh z) rfl, bind_map_left]
    have := (comm_still (bad := (· ∈ C)) L p g.shared).then fun r => pure (r.1, g.setSh r.2)
    simp only [bind_map_left, bind_pure_comp, Functor.map_map] at this
    exact this
theorem takes_iff {b : Prep} {sid t} (N) : Enters Q C b sid t ↔ b.named sid = none ∧ (b.name Q (· ∈ C) sid t N).named sid = some (t, N) := by
  refine and_congr_right fun h => ?_
  unfold Prep.name; dsimp only; split_ifs <;> simp [h]
theorem name_of_not {b : Prep} {sid t} (N) (h : ¬ Enters Q C b sid t) : b.name Q (· ∈ C) sid t N = b := by
  rw [takes_iff N] at h
  unfold Prep.name at h ⊢; dsimp only at h ⊢; split_ifs at h ⊢ with c
  exacts [absurd ⟨c.1, update_self ..⟩ h, rfl]
theorem takes_congr {b b' : Prep} (h : ∀ sid, b'.named sid = none ↔ b.named sid = none) (h' : b'.count = b.count)
    (h'' : b'.coins = b.coins) {sid t} :
    Enters Q C b' sid t ↔ Enters Q C b sid t := by
  refine and_congr (h sid) Iff.rfl |>.trans (and_congr_right fun e => ?_)
  have c : b'.Tossed sid t ↔ b.Tossed sid t := by cases t <;> simp only [Prep.Tossed, h'']
  unfold Prep.name; dsimp only
  simp only [e, (h sid).2 e, h', c, true_and]
  split_ifs <;> simp [e, (h sid).2 e]
theorem name_keeps (b : Prep) (sid t N) : (b.name Q bad sid t N).drawn = b.drawn ∧
    ∀ j, (b.named j ≠ none → (b.name Q bad sid t N).named j ≠ none) ∧ ((b.name Q bad sid t N).named j = none → b.named j = none) := by
  have this (j) : (b.name Q bad sid t N).named j = none → b.named j = none := by
    unfold Prep.name; dsimp only; split_ifs with c
    · by_cases e : j = sid
      · exact fun _ => e ▸ c.1
      · exact fun h => (update_of_ne e ..).symm.trans h
    · exact id
  exact ⟨by unfold Prep.name; dsimp only; split_ifs <;> rfl, fun j => ⟨mt (this j), this j⟩⟩
theorem eager_name (c sid t N) (g : Cfg Q) : eager Q C (.ideal c (.inl (.name sid t N))) g = if ∀ i ∈ c, g.log.Corrupt i then
    if Enters Q C g.prep sid t then (fun f => (some (), g.enter C sid t N f)) <$> sample (drawOf (· ∈ C) g.key t N)
    else pure (some (), g) else pure (none, g) := rfl
theorem answer_name (c sid t N) (g : Cfg Q) : (model Q).answer (.ideal c (.inl (.name sid t N))) g = if ∀ i ∈ c, g.log.Corrupt i then
    pure (some (), g.setSh ((g.prep.name Q g.log.Corrupt sid t N, g.key), g.shared.2)) else pure (none, g) := by
  simp only [Model.answer]; split_ifs <;> rfl
/-- The two games give each adversary one result. -/
theorem lazy_eager (hN : NoName) {α β : Type} (k : α → Log (scheme Q) → Prog Oracle Oracle.Answer β)
    (p : Prog (Move (scheme Q)) Move.Reply α) (g : Cfg Q) (L) (hc : ∀ i, g.log.Corrupt i ↔ i ∈ C)
    (hL : ∀ sid ∈ L, g.prep.named sid ≠ none) (hd : ∀ sid, g.prep.named sid = none → g.prep.drawn sid = none) :
    (p.serve (model Q).answer g >>= fun r => k r.1 r.2.log).Same
      (sample (fillCfg C L g) >>= fun g' => p.serve (eager Q C) g' >>= fun r => k r.1 r.2.log) := by
  induction p generalizing g L with
  | ret a =>
    refine .trans ?_ (Prog.Same.sample_map ..).symm
    exact (Prog.Same.sample_const _ (k a g.log)).symm
  | draw d f ih =>
    refine .trans (Prog.Same.right (sample d) fun b => ih b g L hc hL hd) ?_
    exact Prog.Same.sample_comm d _ fun b g' => (f b).serve (eager Q C) g' >>= fun r => k r.1 r.2.log
  | ask x f ih =>
    have e (h) (g : Cfg Q) : ((Prog.ask x f).serve h g >>= fun r => k r.1 r.2.log) =
        h x g >>= fun r => (f r.1).serve h r.2 >>= fun r => k r.1 r.2.log := LawfulMonad.bind_assoc (h x g) _ _
    simp only [e]
    by_cases hn : Move.names x
    swap
    · rw [eager_of hn]
      refine .trans (same_leaves (answer_kept hN hn g) fun r hr => ih r.1 r.2 L (fun i => (hr.2 i).trans (hc i))
        (fun sid h => hr.1.1 ▸ hL sid h) fun sid h => ?_) ((comm_answer hN hn L g hc).then fun r => (f r.1).serve (eager Q C) r.2 >>= fun r => k r.1 r.2.log)
      have h' : g.prep.named sid = none := hr.1.1 ▸ h
      exact ((hr.1.2.2.2 sid).1 h').trans (hd sid h')
    rcases x with _ | _ | _ | ⟨c, (⟨sid, t, N⟩ | _ | _ | _) | _⟩ <;> first | exact hn.elim | skip
    have hb : g.log.Corrupt = (· ∈ C) := funext fun i => propext (hc i)
    have open' (L) (g : Cfg Q) (F : Cfg Q → Prog Oracle Oracle.Answer β) : (sample (fillCfg C L g) >>= F).Same
        (sample (fill (· ∈ C) g.key L g.prep) >>= fun b => F (g.setSh ((b, g.key), g.shared.2))) :=
      .trans (Prog.Same.sample_map ..) (Prog.Same.sample_map ..)
    refine .trans ?_ (open' ..).symm
    rw [answer_name]
    by_cases h1 : ∀ i ∈ c, g.log.Corrupt i
    swap
    · rw [if_neg h1]
      refine ((ih none g L hc hL hd).trans (open' ..)).trans (Prog.Same.right _ fun b => .of_eq ?_)
      rw [eager_name, if_neg (by exact h1)]; rfl
    rw [if_pos h1, hb, pure_bind]
    have tk (b) (hb : b ∈ (fill (· ∈ C) g.key L g.prep).support) : Enters Q C b sid t ↔ Enters Q C g.prep sid t :=
      takes_congr (fun j => by rw [(fill_keeps L _ b hb).1]) (fill_keeps L _ b hb).2.1 (fill_keeps L _ b hb).2.2.1.2
    by_cases h2 : Enters Q C g.prep sid t
    swap
    · rw [name_of_not N h2]
      refine ((ih (some ()) g L hc hL hd).trans (open' ..)).trans (Prog.Same.sample_right _ fun b hb => .of_eq ?_)
      rw [eager_name, if_pos (by exact h1), if_neg (by exact mt (tk b hb).1 h2)]; rfl
    have nk := name_keeps (Q := Q) (bad := (· ∈ C)) g.prep sid t N
    refine ((ih (some ()) (g.setSh ((g.prep.name Q (· ∈ C) sid t N, g.key), g.shared.2)) (sid :: L) hc (fun j hj => ?_) fun j hj => ?_).trans (open' ..)).trans ?_
    · rcases List.mem_cons.1 hj with rfl | hj
      · exact fun e => nomatch ((takes_iff N).1 h2).2.symm.trans e
      · exact (nk.2 j).1 (hL j hj)
    · exact (congrFun nk.1 j).trans (hd j ((nk.2 j).2 hj))
    show (sample (fill (· ∈ C) g.key (sid :: L) (g.prep.name Q (· ∈ C) sid t N)) >>= _).Same _
    rw [fill, name_fill L _ hL, PMF.bind_map]
    refine .trans (Prog.Same.sample_bind ..) (Prog.Same.sample_right _ fun b hb => ?_)
    have h3 := (takes_iff N).1 ((tk b hb).2 h2)
    have h4 : (b.name Q (· ∈ C) sid t N).drawn sid = none := (congrFun (name_keeps b sid t N).1 sid).trans
      (((fill_keeps L _ b hb).2.2.2.1 sid h2.1).trans (hd sid h2.1))
    rw [comp_apply, fillOne_draw h3.2 h4, eager_name, if_pos (by exact h1), if_pos (by exact (tk b hb).2 h2), bind_map_left]
    refine .trans (Prog.Same.sample_map ..) (Prog.Same.right _ fun f => .of_eq ?_)
    simp only [setDrawn, (name_keeps b sid t N).1]; rfl
end Block.Joined
