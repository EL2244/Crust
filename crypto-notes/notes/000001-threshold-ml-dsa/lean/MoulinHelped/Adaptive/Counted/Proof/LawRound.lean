import MoulinHelped.Adaptive.Counted.Proof.LawClose
/-! # Notes against the book: the rounds of four -/
noncomputable section
namespace MoulinHelped.Adaptive.Stored
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type} {T : List (SessionId G × Table G)} {C : List (SessionId G × (Party G → OutputShares))} {n : Notes G} {b : Book G}
  {y : Side G} {w : World G} {a : OnlineRun G} {F : Finset (Party G)}

/-- The draws v with 0 where u marks them as spent. -/
def unspent (u : Bool × Bool) (v : Spare G) : Spare G := (if u.1 then 0 else v.1, if u.2 then 0 else v.2.1, if u.1 then 0 else v.2.2)
/-- The draws in the book for the next round of run a. -/
def drawnFor (b : Book G) (w : World G) (a : OnlineRun G) : Spare G :=
  (w.committed[a.own.1]?.bind fun I => b.coins.lookup I.1).elim 0 fun ω => ω.round a.party a.place.1 a.place.2
theorem serve_spare (seat : Seated w a) : (spare w a).serve Book.answer b = pure (drawnFor b w a, b) := by
  obtain ⟨I, e, u⟩ := seat
  simp only [spare, drawnFor, Option.mem_def.1 e, Option.elim_some, serve_map, serve_call, Book.answer, map_pure, Option.bind_some, if_pos u]
theorem update_three {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] (R : A → B → C → α) (i τ r v i' τ' r') :
    update R i (update (R i) τ (update (R i τ) r v)) i' τ' r' = if (i', τ', r') = (i, τ, r) then v else R i' τ' r' := by
  by_cases x : i' = i <;> by_cases y : τ' = τ <;> by_cases z : r' = r <;> simp [x, y, z]
theorem Fits.spend (h : Fits y w.tables w.committed n b) (seat : Seated w a) (k) (u : Bool × Bool)
    (e : k (unspent (y.used (a.own.1, a.party, a.place)) (drawnFor b w a)) = unspent u (drawnFor b w a)) :
    ∃ l, Sim.spend a k n = pure (unspent (y.used (a.own.1, a.party, a.place)) (drawnFor b w a), { n with coins := l }) ∧
      Fits { y with used := update y.used (a.own.1, a.party, a.place) u } w.tables w.committed { n with coins := l } b := by
  obtain ⟨I, c, -⟩ := seat
  obtain ⟨lt, at'⟩ := List.getElem?_eq_some_iff.1 c
  obtain ⟨m, hm⟩ : ∃ m, n.moved[a.own.1]? = some m := ⟨_, List.getElem?_eq_getElem (h.passed ▸ lt)⟩
  have key := (h.moved _ I m c hm).1
  obtain ⟨ω, π, p₁, p₂, p₃⟩ := h.coins _ _ key
  have idx : (w.committed.map (·.1)).idxOf I.1 = a.own.1 := by
    have := h.once.idxOf_getElem (i := a.own.1) (by simpa using lt)
    rwa [List.getElem_map, at'] at this
  simp only [drawnFor, Option.mem_def.1 c, Option.bind_some, p₁, Option.elim_some, idx] at e p₃ ⊢
  refine ⟨_, by simp only [Sim.spend, hm, p₃, Option.bind_some, Option.map_some, Option.elim_some]; rfl,
    h.nodup, (List.length_set ..).trans h.count, fun j J hJ => ?_, h.marks, h.passed, h.moved, h.once,
    fun no l p => (update_of_ne (fun q => by cases q; omega) ..).trans (h.clean no l p), h.masks, h.sums, h.sent, h.extra⟩
  by_cases q : m.k = j
  · obtain rfl : I.1 = J := Option.some.inj (key.symm.trans (q ▸ hJ))
    refine ⟨ω, π, p₁, p₂, ?_⟩
    rw [← q, List.getElem?_set_self (List.getElem?_eq_some_iff.1 p₃).1, idx]
    congr 2
    funext i τ r
    rw [update_three]
    split_ifs with x
    · cases x
      simp only [spent, update_self]
      exact e
    · simp only [spent, update_of_ne (show (a.own.1, i, τ, r) ≠ (a.own.1, a.party, a.place) from fun q => x (congrArg Prod.snd q))]
  · obtain ⟨ω', π', r₁, r₂, r₃⟩ := h.coins j J hJ
    refine ⟨ω', π', r₁, r₂, ((List.getElem?_set_ne q).trans r₃).trans ?_⟩
    have ne : (w.committed.map (·.1)).idxOf J ≠ a.own.1 := fun x => q <| by
      have l : (w.committed.map (·.1)).idxOf J < (w.committed.map (·.1)).length := by simpa [x] using lt
      obtain rfl : J = I.1 := by rw [← List.getElem_idxOf l, List.getElem_map, ← at']; simp only [x]
      obtain ⟨_, u⟩ := List.getElem?_eq_some_iff.1 key; obtain ⟨_, v⟩ := List.getElem?_eq_some_iff.1 hJ
      exact h.nodup.getElem_inj_iff.1 (u.trans v.symm)
    simp only [update_of_ne (show ((w.committed.map (·.1)).idxOf J, _) ≠ (a.own.1, a.party, a.place) from fun q => ne (congrArg Prod.fst q))]
theorem par_say [Bad] (h : Fits y T C n b) (c u) (a : OnlineRun G) (f x s) :
    Par (fun r r' => r.1 = r'.1.1 ∧ Fits r'.1.2 T C r.2 r'.2) (Sim.say u a f x s n) ((say c u a f x s y).serve Book.answer b) := by
  have fits {y : Side G} {n b} (h : Fits y T C n b) (v e) : Fits { y with sent := update y.sent a.transcript (update (y.sent a.transcript) a.party v), spoke := e }
      T C { n with sent := update n.sent a.transcript (update (n.sent a.transcript) a.party v) } b :=
    ⟨h.nodup, h.count, h.coins, h.marks, h.passed, h.moved, h.once, h.clean, h.masks, h.sums, by rw [h.sent], h.extra⟩
  unfold Sim.say say
  dsimp only
  split_ifs
  · simp only [serve_seq, serve_map, bind_map_left, serve_pure, LawfulMonad.bind_assoc, pure_bind]
    refine (par_close h a a.log f s).bind fun r r' e => .ret ?_
    rw [← e.1, ← e.2.1.sent]
    exact ⟨rfl, e.2.1.sent ▸ fits e.2.1 _ _⟩
  · exact .ret ⟨rfl, fits h _ _⟩
/-- The program p on the notes and the program q over the book give one value and one list of streams, and they keep the tie at w. -/
def Abreast (w : World G) (p : StateT (Links G) (Sims G) α) (q : StateT (Links G × Side G) (Over G) α) : Prop :=
  ∀ l y n b, Fits y w.tables w.committed n b → Par (fun r r' => r.1.1 = r'.1.1 ∧ r.1.2 = r'.1.2.1 ∧ Fits r'.1.2.2 w.tables w.committed r.2 r'.2)
    (p l n) ((q (l, y)).serve Book.answer b)
theorem Abreast.pure (x : α) : Abreast w (pure x) (pure x) := fun _ _ _ _ h => .ret ⟨rfl, rfl, h⟩
theorem Abreast.bind {p q} {S : α → Prop} {f g} (h : Abreast w p q) (s : Sure S p) (u : ∀ x, S x → Abreast (α := β) w (f x) (g x)) : Abreast w (p >>= f) (q >>= g) := fun l y n b e => by
  show Par _ (p l n >>= _) ((q (l, y) >>= _).serve _ _)
  rw [serve_seq]
  refine ((h l y n b e).left ((s.run l).run n)).bind ?_
  rintro ⟨⟨x, l⟩, n⟩ ⟨⟨_, _, y⟩, b⟩ ⟨⟨rfl, rfl, e⟩, s⟩
  exact u x s l y n b e
theorem Abreast.map {p q} (h : Abreast w p q) (f : α → β) : Abreast w (f <$> p) (f <$> q) := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact h.bind (.any _) fun _ _ => .pure _
theorem nth_ite (c : Prop) [Decidable c] (v : Fin (2 ^ 21) → Twin) : nth (if c then 0 else v) = if c then 0 else nth v := by
  split_ifs; exacts [funext fun k => by simp [nth], rfl]
theorem run_seq (p : Sims G α) (f : α → Sims G β) (n) : (p >>= f) n = p n >>= fun r => f r.1 r.2 := rfl
theorem run_map (p : Sims G α) (f : α → β) (n) : (f <$> p) n = (fun r => (f r.1, r.2)) <$> p n := StateT.run_map ..
theorem par_pad (h : Fits y w.tables w.committed n b) (seat : Seated w a) (up : a.party ∉ F) (c π f x s) (l : Links G) :
    letI := Bad.of F; let p := (a.own.1, a.party, a.place)
    Par (fun r r' => r.1.1 = r'.1.1 ∧ r.1.2 = r'.1.2.1 ∧ Fits r'.1.2.2 w.tables w.committed r.2 r'.2)
      ((if f.holds (s.last a) then (·, l) <$> (Sim.roundsAt F F).pad π a f x s else pure ((0, s), l) : Sims G _) n)
      ((if f.holds (s.last a) then (fun r => (r.1, l, r.2)) <$> say c (if (y.used p).2 then 0 else nth (drawnFor b w a).2.1) a f x s
        { y with used := update y.used p ((y.used p).1, true) } else pure ((0, s), l, y)).serve Book.answer b) := by
  let _ := Bad.of F
  dsimp only
  by_cases q : f.holds (s.last a)
  · obtain ⟨_, e, h'⟩ := h.spend seat (fun v => (v.1, 0, v.2.2)) ((y.used _).1, true) rfl
    rw [if_pos q, if_pos q, serve_map, ← nth_ite, run_map, ← bind_pure_comp, ← bind_pure_comp, Sim.roundsAt]
    dsimp only
    rw [run_seq, e, pure_bind, Sim.roundAt, if_neg up, show padAmong π (insert a.party ((a.transcript.task.signers ∩ F) \ F)) a.party = 0 by
      simp [padAmong, padOver, sdiff_eq_empty_iff_subset.2 inter_subset_right], add_zero]
    exact (par_say h' ..).bind fun _ _ r => .ret ⟨r.1, rfl, r.2⟩
  · rw [if_neg q, if_neg q]
    exact .ret ⟨rfl, rfl, h⟩
theorem abreast_round (seat : Seated w a) (up : a.party ∉ F) (c f x s) : letI := Bad.of F
    Abreast w (((Sim.roundsAt F F).hooks (Sim.hooksAt F)).pad a f x s) (round w c a f x s) := fun l y n b h => by
  let _ := Bad.of F
  unfold round Rounds.hooks
  dsimp only
  rw [serve_seq, serve_spare seat, pure_bind]
  cases l.lookup a.transcript with
  | some π => exact par_pad h seat up c π f x s l
  | none =>
    obtain ⟨L, e, h'⟩ := h.spend seat (fun v => (0, v.2.1, 0)) (true, (y.used _).2) rfl
    let v := unspent (y.used (a.own.1, a.party, a.place)) (drawnFor b w a)
    have e' : (Sim.roundsAt F F).fresh a n = pure (v.1, { n with coins := L, masks := update n.masks a.transcript (nth v.2.2) }) :=
      (run_seq ..).trans (by rw [e]; rfl)
    rw [Option.elim_none, Option.isSome_none, if_neg Bool.false_ne_true, run_seq, run_map, e', map_pure, pure_bind, ← nth_ite]
    have := par_pad (y := { y with masks := update y.masks a.transcript (nth v.2.2), used := _ })
      (n := { n with coins := L, masks := update n.masks a.transcript (nth v.2.2) })
      ⟨h'.nodup, h'.count, h'.coins, h'.marks, h'.passed, h'.moved, h'.once, h'.clean, by rw [h.masks], h.sums, h.sent, h.extra⟩
      seat up c v.1 f x s (l ++ [(a.transcript, v.1)])
    simp only [update_self] at this ⊢
    exact this
theorem abreast_settle (c : ℕ) (x : Vals) (p : PostCommit G Unit) (s : State G) (u : ∀ a ∈ s.runs[c]?, a.party ∉ F ∧ Seated w a) : letI := Bad.of F
    Abreast w (State.fastSettle ((Sim.roundsAt F F).hooks (Sim.hooksAt F)) c x p s) (State.fastSettle (shortHooks w c) c x p s) := by
  let _ := Bad.of F
  induction p generalizing s with
  | done _ => exact .pure _
  | fail => exact .pure _
  | send f k _ =>
    simp only [State.fastSettle]
    rcases e : s.runs[c]? with _ | a
    exacts [.pure _, (abreast_round (u a e).2 (u a e).1 c f x s).map _]
  | ask z k ih =>
    simp only [State.fastSettle]
    rcases e : s.runs[c]? with _ | a
    · exact .pure _
    have same : Sure (fun r => r.2.runs = s.runs) (s.serve a z) := by
      cases z <;> first | exact .pure rfl | exact (Sure.any _).map fun _ _ => rfl
    obtain ⟨q, eq⟩ := same
    refine Abreast.bind (S := fun r => r.2.runs = s.runs) (fun l y n b h => ?_) ⟨fun l n => (fun r => ((r, l), n)) <$> viaIdeal q, ?_⟩ fun r v => ih _ _ (v ▸ u)
    · show Par _ (_ <$> viaIdeal _ >>= _) (Prog.serve _ (_ <$> up _) _)
      rw [serve_map, serve_up, bind_map_left, Functor.map_map]
      exact .then _ fun _ => .ret ⟨rfl, rfl, h⟩
    · funext l n
      show _ <$> viaIdeal q >>= _ = _ <$> viaIdeal _ >>= _
      rw [← eq, viaIdeal, viaIdeal, via_map, Functor.map_map, bind_map_left, bind_map_left]
      rfl
variable {z : Stand G}
theorem abreast_open (h : Lined z y.spoke) (c ts msg x) : letI := Bad.of z.fallen
    Abreast z.w (State.openFour ((Sim.roundsAt z.fallen z.fallen).hooks (Sim.hooksAt z.fallen)) c ts msg x z.s)
      (State.openFour (shortHooks z.w z.s.runs.length) c ts msg x z.s) := by
  simp only [State.openFour]
  split
  · next a e =>
    split
    · next pool p =>
      split_ifs with q
      · have m := List.mem_of_getElem? e
        refine (abreast_settle _ _ _ _ fun b hb => ?_).map _
        obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? ((List.getElem?_append_right (List.length_set ..).le).symm.trans hb))
        exact ⟨fun f => h.gone m f pool p, h.seated (a := a) m q.2.2.2⟩
      · exact .pure _
    · exact .pure _
  · exact .pure _
theorem abreast_reply (h : Lined z y.spoke) (c r x) : letI := Bad.of z.fallen
    Abreast z.w (State.answer ((Sim.roundsAt z.fallen z.fallen).hooks (Sim.hooksAt z.fallen)) (.fastNext c r x) z.s)
      (State.answer (shortHooks z.w c) (.fastNext c r x) z.s) := by
  simp only [State.answer]
  split
  · next a k e =>
    obtain ⟨e, q⟩ := Prod.mk.inj e
    obtain ⟨l, l', q, -⟩ := List.lookup_eq_some_iff.1 q
    obtain ⟨a', e', u⟩ := h.waits (c := c) (k := k) (by simp [q])
    cases e.symm.trans e'
    refine abreast_settle _ _ _ _ fun b hb => ?_
    obtain rfl := Option.some.inj ((List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1).symm.trans hb)
    exact u
  · exact .pure _
end MoulinHelped.Adaptive.Stored
