import MoulinTables.Proof.Two.Wire.Ends.Relay.Calls
import MoulinTables.Proof.Wire.Ends.Relay

/-! # The last board reads only what the ideal steps show -/
noncomputable section
namespace MoulinTables.Two.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
open MoulinCores.Wire.Relay (both byG)
open MoulinTables.Wire.Ends.Relay (bind_same bind_rel mem_map each_support)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {key : Key}
  (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) (K : Keeps (R := R) C C' Q g key) {s : State R} {Bd : Board R} {M : Notes R} {B : Book p}
  (t : Tied g C C' key s Bd M B) (T : Cells R)
/-- A move on both sides. -/
abbrev Moves (x : Move R) (s : State R) (Bd : Board R) (M : Notes R) (B : Book p) (T : Cells R) : Prop :=
  Coupled (fun a b => a.1.1 = b.1.1 ∧ Rel g C C' key (a.1.2, a.2) (b.1.2, b.2)) 1 0
    (lawWith (below g C C') (outerMove C C' Q key x s) (Bd, T, ())) (lawWith (above g C C' Q key) (relay C C' Q x (s.desk, M)) (T, B, s.vault))
include ok hC hf K t

theorem move_call (x named) : Moves (g := g) (C := C) (C' := C') (Q := Q) (key := key) (.call x named) s Bd M B T := by
  by_cases hx : s.desk.Admits x
  swap
  · simp only [Moves, outerMove, relay, if_neg hx, lawWith_pure]; exact .pure ⟨rfl, rfl, rfl, rfl, t⟩
  obtain ⟨ρ₀, e₀⟩ := t.book
  obtain ⟨β, ν, f, f', a₁, a₂, a₃⟩ := joint (g := g) (C := C) (F := C') (Q := Q) (ρ := ρ₀) t.keyed hx s.vault
  rw [← e₀] at a₂ a₃
  rw [Moves, outerMove, if_pos hx, relay_call C C' Q hx, lawWith_seq, lawWith_seq, below_early, a₂]
  erw [above_call]
  simp only [a₁, PMF.map_comp, PMF.bind_map]
  refine bind_same ν fun b hb => ?_
  obtain ⟨v, ⟨ρ, bk⟩, ⟨r, cp, er⟩, sp⟩ := a₃ b hb
  have go := goes (fair_true key) t.keyed x s.vault (mem_map a₁ hb)
  have kp := K.call s Bd x named t.inv hx (f' b) (stepped_eq g key C C' Q x _ _ ▸ mem_map a₂ hb)
  have nc (a u) : x ≠ .commit a u := by rintro rfl; exact hx
  simp only [comp_apply]
  generalize f b = o, f' b = o' at v bk cp er sp go kp ⊢
  obtain ⟨⟨r₁, B₁⟩, V₁⟩ := o; obtain ⟨⟨r₂, B₂⟩, V₂⟩ := o'
  dsimp only at v bk cp er sp go kp ⊢
  subst v bk
  rw [lawWith_seq, above_copy g C C' Q key C' x _ _ T _ _ fun e => by rw [e₀] at e; rw [(goes_keeps go).2.2.1 e]; exact e, cp, PMF.pure_map, PMF.pure_bind]
  simp only [er]
  have nb := note_book s.desk named (swap B₁ ρ) x r₂
  obtain ⟨f₁, f₂, f₃, -, f₄⟩ := goes_keeps go
  have na (n) : x ≠ .ask n := by rintro rfl; exact hx
  cases hn : (s.desk.note named (swap B₁ ρ) x r₂).2 with
  | none =>
    rw [hn] at kp
    have e : learn M x r₁ = M ∧ B₁.records = B.records := by
      cases go with
      | list | complete => cases r₂ with | none => cases sp.2 rfl | some _ => cases hn
      | ready => subst sp; cases ((send_lists ..).trans (if_pos ⟨rfl, rfl⟩)).symm.trans (Option.map_eq_none_iff.1 hn)
      | ask => exact hx.elim
      | refused => cases x <;> exact ⟨rfl, rfl⟩
      | _ => exact ⟨rfl, rfl⟩
    rw [e.1]
    exact .pure ⟨rfl, rfl, rfl, rfl, kp, ⟨ρ, nb⟩, goes_ideal ok hC hf t.ideal go, t.alike, t.known.quiet e.2 f₁ f₂, t.kept go nc rfl,
      f₄ na ▸ t.passed, t.quiet, t.marked.frame t.known (.same e.2) f₂⟩
  | some m =>
    obtain ⟨j, l⟩ := m
    rw [hn] at kp
    have la := learn_alike t.alike x r₁
    have ky : (s.desk.note named (swap B₁ ρ) x r₂).1.book.key = B₁.key := by rw [nb]; rfl
    have kb : ∀ k ∈ B₁.key, k = key.pub := fun k e => by
      cases go with
      | key => split_ifs at e; exacts [(Option.some.inj e).symm, by cases e]
      | _ => exact t.keyed k e
    simp only [Option.elim_some]
    rw [lawWith_seq, lawWith_seq, below_early, above_picks g C C' Q key _ (ky ▸ kb) l T B₁ _ (ky ▸ id), PMF.bind_map, PMF.bind_map]
    refine bind_same _ fun c hc => ?_
    obtain ⟨cv, al, iv⟩ := kp c (ran_eq g key _ _ ▸ hc)
    obtain ⟨cs, V₂⟩ := c
    dsimp only at cv al iv
    subst cv
    have pk (v) (e : l = .step v) : Picked g key V₂ v cs := by
      subst e
      exact (((iv { Bd.toNotes with who := update Bd.who _ (insert j (Bd.who _)) } rfl).2.jobs (.step v)).2
        (jobOf key (s.desk.note named (swap B₁ ρ) x r₂).1 V₂ s.noise cs (.step v)) (by simp only [Board.note, update_self]; rfl)).2
    obtain ⟨fr, mk, sent⟩ := t.send (Q := Q) ok hC hf go sp hn pk al T
    simp only [comp_apply, lawWith_map, below_send g C C' ⟨al fr, t.inv.2.whole⟩, PMF.map_comp]
    refine Coupled.map (sent.mono (fun a c ⟨d₁, d₂, d₃, d₄, d⟩ => ?_) le_rfl le_rfl)
    obtain ⟨ρ', P, d₅⟩ := d.book
    exact ⟨by simp only [comp_apply, d₁], rfl, d₃.symm, d₄, iv _ (by rw [Joins, d₂.who, d.who, la.1.who]), ⟨ρ, by rw [d₅]; exact nb⟩, d.ideal,
      (note_notes ..).symm ▸ d₂, d.known, by rw [d₅]; exact t.kept go nc (d.sums.trans la.2), d.passed, d.quiet, mk _ _ d.stay⟩

omit ok hC hf K t in
/-- The noises vanish off the honest members of the panels. -/
theorem noises_sum {u : Split p} {a x y} (h : y ∈ (noises C u a x).support) (μ) :
    (modq (∑ j, y j).1 - μ, modq (∑ j, y j).2 + key.1.2.app μ) = sumsOf C key μ y a := by
  have z (j) : (∀ i, j ∉ p.wide a i \ C → (y j).1 i = 0) ∧ ∀ i, j ∉ p.narrow a i \ C → (y j).2 i = 0 := by
    have e := each_support h j
    split_ifs at e with c
    · rw [(PMF.mem_support_pure_iff ..).1 e]; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · obtain ⟨v, hv, e⟩ := (PMF.mem_support_bind_iff ..).1 e
      obtain ⟨w, hw, e⟩ := (PMF.mem_support_bind_iff ..).1 e
      rw [(PMF.mem_support_pure_iff ..).1 e]
      refine ⟨fun i n => ?_, fun i n => ?_⟩
      · have := each_support hv i; rw [if_neg fun m => n (mem_sdiff.2 ⟨m, c⟩)] at this; exact (PMF.mem_support_pure_iff ..).1 this
      · have := each_support hw i; rw [if_neg fun m => n (mem_sdiff.2 ⟨m, c⟩)] at this; exact (PMF.mem_support_pure_iff ..).1 this
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [sumsOf, modq, Prod.fst_sum, Pi.sub_apply, Finset.sum_apply, Int.cast_sum]
    rw [sum_subset (subset_univ (p.wide a i \ C)) fun j _ n => by rw [(z j).1 i n, Int.cast_zero]]
  · simp only [sumsOf, modq, Prod.snd_sum, Pi.add_apply, Finset.sum_apply, Int.cast_sum]
    rw [sum_subset (subset_univ (p.narrow a i \ C)) fun j _ n => by rw [(z j).2 i n, Int.cast_zero]]

theorem move_commit (j a) : Moves (g := g) (C := C) (C' := C') (Q := Q) (key := key) (.commit j a) s Bd M B T := by
  by_cases hw : s.desk.Waits j a
  swap
  · simp only [Moves, outerMove, relay, if_neg hw, lawWith_pure]; exact .pure ⟨rfl, rfl, rfl, rfl, t⟩
  obtain ⟨ρ, e₀⟩ := t.book
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (t.inv.1.marks j _ (by rw [hw.1]; nofun)).2.2.2.2
  obtain rfl := t.inv.1.keyed k hk
  have hB : B.key = some key.pub := by rwa [e₀] at hk
  set u := (s.desk.at' (some (.attempt a))).split C' a
  have kp := K.commit s Bd j a t.inv hw
  rw [stepped_eq] at kp
  have go (B₁ : Book p) (N : Notes R) (y : Name → p.Party → Pair) (r) (m : Alike Bd.toNotes N) (h₁ : Ideal C C' B₁) (k₁ : Known g key B₁ s.vault N.toss rest)
      (ps : N.passed ⊆ B₁.passed) (q : Quiet C N) (rc : B₁.records = B.records) (sm : ∀ b ∈ B₁.committed, .attempt b ∈ B₁.made ∧ N.sums b = sumsOf C key (s.vault.attempts b).mask (y b) b)
      (ha : a ∈ B₁.committed) (hy : y = s.noise ∨ a ∉ s.desk.book.committed ∧ ∃ z, y = update s.noise a z)
      (st : lawWith (beside g (half key)) (Book.step C C' Q (.commit a u) s.desk.book) s.vault = .pure ((r, swap B₁ ρ), s.vault)) :
      Coupled (fun a b => a.1.1 = b.1.1 ∧ Rel g C C' key (a.1.2, a.2) (b.1.2, b.2)) 1 0
        (lawWith (below g C C') (post (.inr (.send j (.commit a) (commitJob key s.desk s.vault (y a) a))) >>= fun w =>
          pure (some (⟨.commit a, w⟩ : Message R), { s with desk := { s.desk with book := swap B₁ ρ, committed := insert (j, a) s.desk.committed }, noise := y }))
          (Bd, T, ()))
        (lawWith (above g C C' Q key) (fake C C' (s.desk.setting []) N j (.commit a) >>= fun w =>
          pure (some (⟨.commit a, w.1⟩ : Message R), { s.desk with book := swap B₁ ρ, committed := insert (j, a) s.desk.committed }, w.2)) (T, B₁, s.vault)) := by
    have kp := kp _ (by rw [st]; exact (PMF.mem_support_pure_iff ..).2 rfl) ha y hy
    have := send_plain (Q := Q) (j := j) (l := .commit a) (J := commitJob key s.desk s.vault (y a) a) (σ := s.desk.setting []) (fun _ e => by cases e)
      (fun _ e => by cases e; exact if_pos rfl) m
      (msg_commit C C' (if_pos rfl) rfl ⟨m.who, m.sent, m.points, m.passed, m.set, m.answers⟩ ((update_self ..).trans (by
        rw [(sm a ha).2]; simp only [Job.sums, commitJob, only, values, sumsOf, if_true, Desk.setting, hk]; rfl))) h₁ k₁ ps q T
    rw [bind_pure_comp, bind_pure_comp, lawWith_map, lawWith_map, below_send g C C' ⟨kp.1, t.inv.2.whole⟩, PMF.map_comp]
    rw [show relaySend C C' (s.desk.setting []) N j (.commit a) = fake C C' (s.desk.setting []) N j (.commit a) from
      show fake C C' (s.desk.setting []) N j (.commit a) >>= (fun r => pure (r.1, r.2)) = _ from bind_pure _] at this
    refine Coupled.map (this.mono (fun a c ⟨d₁, d₂, d₃, d₄, d⟩ => ?_) le_rfl le_rfl)
    obtain ⟨ρ', P, d₅⟩ := d.book
    have mk := t.marked.frame t.known ((Stay.same rc).trans d.stay) (.grown (.refl _))
    exact ⟨by simp only [comp_apply, d₁], rfl, d₃.symm, d₄, kp.2 _ (by rw [Joins, d₂.who, d.who, m.who]), ⟨ρ, by rw [d₅]; rfl⟩, d.ideal,
      d₂, d.known, by rw [d₅, d.sums]; exact sm, d.passed, d.quiet, mk.opened, mk.claimed⟩
  rw [Moves, outerMove, relay, if_pos hw, if_pos hw, lawWith_seq, lawWith_seq, below_early]
  erw [above_call]
  by_cases G : .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q ∧ u.Sums C a
  · let B₁ : Book p := { B with committed := insert a B.committed, tries := B.tries + 1 }
    have st (ans : Answers p) (D : Book p) (hD : D.key = some key.pub) (G : .attempt a ∈ D.made ∧ a ∉ D.committed ∧ D.tries < Q ∧ u.Sums C a) :
        lawWith (beside g ans) (Book.step C C' Q (.commit a u) D) s.vault = (ans (.commit a C u) s.vault).map
          fun o => ((some o.1, { D with committed := insert a D.committed, tries := D.tries + 1 }), o.2) := by
      simp only [Book.step, hD, act, if_pos G, lawWith_map]; erw [law_vault]
    have sh (ans : Answers p) (e : ans (.commit a C u) s.vault = .pure (0, s.vault)) :
        lawWith (beside g ans) (Book.step C C' Q (.commit a u) s.desk.book) s.vault = .pure ((some 0, swap B₁ ρ), s.vault) := by
      rw [e₀, st ans (swap B ρ) hB G, e, PMF.pure_map]; rfl
    have na : a ∉ s.desk.book.committed := by rw [e₀]; exact G.2.1
    rw [sh (half key) rfl, st _ B hB G]
    simp only [PMF.pure_map, PMF.pure_bind, show a ∈ (swap B₁ ρ).committed from Set.mem_insert .., if_true, if_neg na, Vault.answer, bind, pure,
      PMF.map_bind, PMF.bind_bind]
    erw [lawWith_seq, lawWith_map, lawWith_sample, PMF.map_comp, PMF.bind_map]
    refine bind_same (noises C u a (s.vault.attempts a).x) fun y hy => ?_
    erw [lawWith_seq, above_copy g C C' Q key C' _ _ _ T _ _ fun _ => by simp [hB], sh (echoed key _) rfl, PMF.pure_map, PMF.pure_bind,
      if_pos (Set.mem_insert ..)]
    have gs : Goes g key (fun x V => .pure (blank x, V)) C C' Q B s.vault (.commit a u) (some 0) B₁ s.vault :=
      .commit (by simp [hB]) G.1 G.2.1 G.2.2.1 G.2.2.2 ((PMF.mem_support_pure_iff ..).2 rfl)
    refine go B₁ _ (update s.noise a y) _ ⟨t.alike.who, t.alike.sent, t.alike.points, t.alike.passed, t.alike.set, t.alike.answers⟩
      (goes_ideal ok hC hf t.ideal gs) (t.known.quiet rfl (fun _ e => e) (.grown (.refl _))) t.passed t.quiet rfl (fun b hb => ?_) (Set.mem_insert ..)
      (.inr ⟨na, y, rfl⟩) (sh (half key) rfl)
    by_cases e : b = a
    · subst e; exact ⟨G.1, by simp only [update_self, Option.getD_some]; exact noises_sum hy _⟩
    · simp only [update_of_ne e]; exact t.sums b (hb.resolve_left e)
  · have st (D : Book p) (hD : D.key = some key.pub) (G : ¬ (.attempt a ∈ D.made ∧ a ∉ D.committed ∧ D.tries < Q ∧ u.Sums C a)) :
        Book.step C C' Q (.commit a u) D = pure (none, D) := by simp only [Book.step, hD, act, if_neg G]
    have sd := st s.desk.book hk (by rw [e₀]; exact G)
    rw [st B hB G, sd]
    simp only [lawWith_pure, PMF.pure_map, PMF.pure_bind]
    simp only [copy, via_pure, pure_bind]
    by_cases ha : a ∈ s.desk.book.committed
    · simp only [if_pos ha, Option.getD_none, update_eq_self]
      have := go B M s.noise none t.alike t.ideal t.known t.passed t.quiet rfl t.sums (by rwa [e₀] at ha) (.inl rfl) (by rw [sd, ← e₀]; rfl)
      rwa [← e₀] at this
    · simp only [if_neg ha]; exact .pure ⟨rfl, rfl, rfl, rfl, t⟩

theorem move_show (j n i k) : Moves (g := g) (C := C) (C' := C') (Q := Q) (key := key) (.show j n i k) s Bd M B T := by
  rw [Moves, outerMove, relay]
  cases hκ : s.desk.sentAt j n i with
  | none => exact .pure ⟨rfl, rfl, rfl, rfl, t⟩
  | some a =>
    obtain ⟨al, fx, kp⟩ := K.shows s Bd j n i a t.inv hκ
    obtain ⟨ρ, e₀⟩ := t.book
    obtain ⟨o, ho, hi⟩ := Option.bind_eq_some_iff.1 hκ
    obtain ⟨hi, ea⟩ : i < o.sent ∧ attemptAt o.view i = a := by
      split_ifs at hi with u; exact ⟨u, Option.some.inj hi⟩
    obtain ⟨oi, oc, -, os⟩ := t.inv.1.lists j n o ho
    obtain ⟨k₀, hk⟩ := Option.ne_none_iff_exists'.1 (t.inv.1.marks j _ ((t.inv.1.called j _ oc).2.2.1 _ (.inl rfl))).2.2.2.2
    have st (F) (D : Book p) (hD : D.key = some k₀) (a : D.lists j n = some o) (b : j ∈ F ∨ ∃ x ∈ o.view.list.positions[i]?, x.attempt ∈ D.passed) :
        Book.step C F Q (.reclaim j n i) D = pure ((), D.leave j n fun y => ∃ x ∈ o.view.list.positions.drop (i + 1), y = .attempt x.attempt) := by
      simp only [Book.step, hD, act, a, if_pos (And.intro hi b)]
    have sd := st univ s.desk.book hk ho (.inl (mem_univ j))
    simp only [Option.elim_some, lawWith_seq]
    erw [below_call]
    simp only [lockBoard, board, if_pos (And.intro (al k) t.inv.2.whole), fx, lawWith_map, PMF.map_comp, PMF.bind_map]
    have lk := (twin_hidden (R := R) a).coupled (byG g) (ideal' g C C' Q key) T () (B, s.vault)
    refine bind_rel lk ?_
    rintro ⟨w, T₁, ⟨⟩⟩ ⟨_, _, _⟩ ⟨rfl, rfl, -, rfl⟩
    simp only [comp_apply, show Bd.passed = M.passed from t.alike.passed]
    split_ifs with e
    swap
    · exact .pure ⟨rfl, rfl, rfl, rfl, t⟩
    have gd : j ∈ C' ∨ ∃ x ∈ o.view.list.positions[i]?, x.attempt ∈ B.passed := e.2.imp id fun b => by
      have hx := List.getElem?_eq_getElem (show i < o.view.list.positions.length from
        (os ▸ hi).trans_le (t.inv.1.called j _ oc).2.2.2.2.2.2.1)
      exact ⟨_, hx, by rw [← attemptAt_at hx, ea]; exact t.passed b⟩
    have ho' : B.lists j n = some o := by rwa [e₀] at ho
    have gs : Goes g key (Vault.answer key) C C' Q B s.vault (.reclaim j n i) () _ s.vault := .reclaim ho' hi gd
    replace kp := kp _ (by rw [stepped_eq, sd]; exact (PMF.mem_support_pure_iff ..).2 rfl)
    rw [lawWith_map, below_early, lawWith_seq]
    erw [above_call, st C' B (by rwa [e₀] at hk) ho' gd, copy, sd]
    simp only [lawWith_pure, PMF.pure_map, PMF.pure_bind, via_pure, lawWith_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, kp, ⟨ρ, by rw [e₀]; rfl⟩, goes_ideal ok hC hf t.ideal gs, t.alike, t.known.quiet rfl (fun _ e => e) (.grown (.refl _)),
      t.kept gs (fun _ _ e => by cases e) rfl, t.passed, t.quiet, t.marked.opened, t.marked.claimed⟩
omit ok hC hf K in
theorem move_hash (z) : Moves (g := g) (C := C) (C' := C') (Q := Q) (key := key) (.hash z) s Bd M B T := by
  rw [Moves, outerMove, relay, lawWith_map, lawWith_map]
  erw [below_call]
  simp only [lockBoard, board, Board.Allows, t.inv.2.whole, not_false_eq_true, and_self, if_true, lawWith_map, PMF.map_comp, show Bd.set = M.set from t.alike.set]
  refine Coupled.map ((Twin.coupled (Rel := Eq) ?_ _ _ T _ _).mono (fun a b ⟨c, d, _, e⟩ => ⟨c, rfl, d.symm, by rw [e]; rfl, by rw [e]; exact t⟩) le_rfl le_rfl)
  cases M.set z with
  | none => exact Twin.look (.hash z)
  | some y => exact .pure rfl
omit t in
/-- Each move keeps the relation. -/
theorem step (z : Bytes ⊕ Move R) (a : Left R) (b : Right R) (h : Rel g C C' key a b) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel g C C' key r.2 r'.2) 1 0 (hostL g C C' Q key z a) (hostR g C C' Q key z b) := by
  obtain ⟨s, Bd, T, ⟨⟩⟩ := a
  obtain ⟨⟨W, M⟩, T', B, V⟩ := b
  obtain ⟨rfl, rfl, rfl, t⟩ : W = s.desk ∧ T' = T ∧ V = s.vault ∧ Tied g C C' key s Bd M B := h
  rcases z with z | x
  · simp only [hostL, hostR, under, outerHost, relayHost, lawWith_map]
    erw [below_post, above_hash]
    simp only [PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, t⟩
  · refine Coupled.map ?_
    cases x with
    | hash z => exact move_hash t T' z
    | commit j a => exact move_commit ok hC hf K t T' j a
    | «show» j n i k => exact move_show ok hC hf K t T' j n i k
    | call x named => exact move_call ok hC hf K t T' x named

end Relay

theorem partRelay (K : PartKeeps) : PartRelay := fun p R C C' Q _ A ok _ hC hf =>
  Relay.of_coupled C C' Q A (fun g key => Relay.Rel g C C' key)
    (fun g key => ⟨rfl, rfl, rfl, (K p R C C' Q g key).first, ⟨_, rfl⟩, ⟨.first, .first ok hC hf.le⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      nofun, nofun, nofun, fun _ _ e => (e rfl).elim, nofun, nofun⟩)
    (fun g key z s u h => Relay.step ok hC hf.le (K p R C C' Q g key) z s u h) fun _ _ _ _ h => by
      obtain ⟨ρ, e⟩ := h.2.2.2.book; rw [e]; exact ⟨rfl, rfl, h.2.2.2.inv.2.whole⟩

end MoulinTables.Two.Wire.Ends
