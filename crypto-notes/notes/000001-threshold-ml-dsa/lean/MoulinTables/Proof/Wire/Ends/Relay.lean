import MoulinTables.Proof.Wire.Ends.Relay.Calls

/-! # The last board reads only what the ideal steps show -/
noncomputable section
namespace MoulinTables.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
open MoulinCores.Wire.Relay (both byG)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {key : Key}
  (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) (K : Keeps (R := R) C C' Q g key) {s : State R} {Bd : Board R} {M : Notes R} {B : Book p}
  (t : Tied g C C' key s Bd M B) (T : Cells R)
/-- A move on both sides. -/
abbrev Moves (x : Move R) (s : State R) (Bd : Board R) (M : Notes R) (B : Book p) (T : Cells R) : Prop :=
  Coupled (fun a b => a.1.1 = b.1.1 ∧ Rel g C C' key (a.1.2, a.2) (b.1.2, b.2)) 1 0
    (lawWith (below g C C') (outerMove C C' Q key x s) (Bd, T, ())) (lawWith (above g C C' Q key) (relay C C' Q x (s.desk, M)) (T, B, s.vault))
theorem mem_map {α β : Type} {ν : PMF α} {f : α → β} {μ : PMF β} (e : μ = ν.map f) {a} (h : a ∈ ν.support) : f a ∈ μ.support :=
  e ▸ (PMF.mem_support_map_iff ..).2 ⟨a, h, rfl⟩
include ok hC hf K t

theorem move_call (x named) : Moves (g := g) (C := C) (C' := C') (Q := Q) (key := key) (.call x named) s Bd M B T := by
  by_cases hx : s.desk.Admits x
  swap
  · simp only [Moves, outerMove, relay, if_neg hx, lawWith_pure]; exact .pure ⟨rfl, rfl, rfl, rfl, t⟩
  obtain ⟨ρ₀, e₀, s₀⟩ := t.book
  obtain ⟨β, ν, f, f', a₁, a₂, a₃⟩ := joint (g := g) (C := C) (F := C') (Q := Q) t.keyed s₀ hx s.vault
  rw [← e₀] at a₂ a₃
  rw [Moves, outerMove, if_pos hx, relay_call C C' Q hx, lawWith_seq, lawWith_seq, below_early, a₂]
  erw [above_call]
  simp only [a₁, PMF.map_comp, PMF.bind_map]
  refine bind_same ν fun b hb => ?_
  obtain ⟨v, ⟨ρ, bk, sm⟩, ⟨r, cp, er⟩, sp⟩ := a₃ b hb
  have go := goes (fair_true key) t.keyed x s.vault (mem_map a₁ hb)
  have kp := K.call s Bd x named t.inv hx (f' b) (stepped_eq g key C C' Q x _ _ ▸ mem_map a₂ hb)
  have nc (a u) : x ≠ .commit a u := by rintro rfl; exact hx
  simp only [comp_apply]
  generalize f b = o, f' b = o' at v bk sm cp er sp go kp ⊢
  obtain ⟨⟨r₁, B₁⟩, V₁⟩ := o; obtain ⟨⟨r₂, B₂⟩, V₂⟩ := o'
  dsimp only at v bk sm cp er sp go kp ⊢
  subst v bk
  rw [lawWith_seq, above_copy g C C' Q key C' x _ _ T _ _ fun e => by rw [e₀] at e; rw [(goes_keeps go).2.2.1 e]; exact e, cp, PMF.pure_map, PMF.pure_bind]
  simp only [er]
  have nb := note_book s.desk named (swap B₁ ρ) x r₂
  cases hn : (s.desk.note named (swap B₁ ρ) x r₂).2 with
  | none =>
    rw [hn] at kp
    refine .pure ⟨rfl, rfl, rfl, rfl, kp, ⟨ρ, nb, sm⟩, goes_sound ok hC hf t.sound go, t.alike, goes_quiet t.sound go (fun e => ?_) t.known, t.kept go nc rfl⟩
    cases go with
    | complete => cases r₂ with | none => cases sp.2 rfl | some _ => cases hn
    | masks =>
      cases r₂ with
      | none => cases sp.2 rfl
      | some _ => cases ((send_lists ..).trans (if_pos ⟨rfl, rfl⟩)).symm.trans (Option.map_eq_none_iff.1 hn)
    | ask => exact hx
    | refused => cases x <;> exact e
    | _ => exact e
  | some m =>
    obtain ⟨j, l, cs⟩ := m
    rw [hn] at kp
    have la := learn_alike t.alike x r₁ l
    simp only [Option.elim, lawWith_map, below_send g C C' kp.1, PMF.map_comp]
    have sent := t.send (Q := Q) ok hC hf go sp hn nb (kp.2 { Bd.toNotes with who := update Bd.who l (insert j (Bd.who l)) } rfl).1 T
    refine Coupled.map (sent.mono
      (fun a c ⟨d₁, d₂, d₃, d₄, ⟨ρ', d₅, d₆⟩, d₇, d₈, d₉, d₀⟩ => ?_) le_rfl le_rfl)
    refine ⟨by simp only [comp_apply, d₁], rfl, d₃.symm, d₄, kp.2 _ (by rw [Joins, d₂.who, d₀, la.1.who]), ⟨ρ, by rw [d₅]; exact nb, fun n => ?_⟩, d₇,
      d₂.note .., d₈, by rw [d₅]; exact t.kept go nc (d₉.trans la.2)⟩
    rw [d₅]; exact (sm n).trans (d₆ n).symm

omit ok hC hf K t in
theorem each_support {α : Type} {n : ℕ} {f : Fin n → PMF α} {y} (h : y ∈ (each n f).support) (i) : y i ∈ (f i).support := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨v, hv, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact Fin.cases ha (ih hv) i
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
  obtain ⟨ρ, e₀, s₀⟩ := t.book
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (t.inv.1.marks j _ (by rw [hw.1]; nofun)).2.2.2.2
  obtain rfl := t.inv.1.keyed k hk
  have hB : B.key = some key.pub := by rwa [e₀] at hk
  set u := (s.desk.at' (some (.attempt a))).split C' a
  have kp := K.commit s Bd j a t.inv hw
  rw [stepped_eq] at kp
  have go (B₁ : Book p) (N : Notes R) (y : Name → p.Party → Pair) (r) (m : Alike Bd.toNotes N) (h₁ : B₁.Sound C C') (k₁ : Known g C key B₁ s.vault N rest)
      (rc : B₁.records = B.records) (sm : ∀ b ∈ B₁.committed, .attempt b ∈ B₁.made ∧ N.sums b = sumsOf C key (s.vault.nonces b).mask (y b) b)
      (ha : a ∈ B₁.committed) (hy : y = s.noise ∨ a ∉ s.desk.book.committed ∧ ∃ z, y = update s.noise a z)
      (st : lawWith (beside g (half key)) (Book.step C C' Q (.commit a u) s.desk.book) s.vault = .pure ((r, swap B₁ ρ), s.vault)) :
      Coupled (fun a b => a.1.1 = b.1.1 ∧ Rel g C C' key (a.1.2, a.2) (b.1.2, b.2)) 1 0
        (lawWith (below g C C') (post (.inr (.send j (.commit a) (commitJob s.desk s.vault (y a) a))) >>= fun w =>
          pure (some (⟨.commit a, w⟩ : Message R), { s with desk := { s.desk with book := swap B₁ ρ, committed := insert (j, a) s.desk.committed }, noise := y }))
          (Bd, T, ()))
        (lawWith (above g C C' Q key) (fake C C' (s.desk.setting []) N j (.commit a) >>= fun w =>
          pure (some (⟨.commit a, w.1⟩ : Message R), { s.desk with book := swap B₁ ρ, committed := insert (j, a) s.desk.committed }, w.2)) (T, B₁, s.vault)) := by
    have kp := kp _ (by rw [st]; exact (PMF.mem_support_pure_iff ..).2 rfl) ha y hy
    have := send_idle (Q := Q) (j := j) (l := .commit a) (J := commitJob s.desk s.vault (y a) a) (σ := s.desk.setting []) (fun _ e => by cases e) m
      (msg_commit C C' (if_pos rfl) rfl (notes_alike C _ m _) ((update_self ..).trans (by
        rw [(sm a ha).2]; simp only [Job.sums, commitJob, sumsOf, if_true, Desk.setting, hk]; rfl))) h₁ k₁ (fun _ e => by cases e) T
    rw [bind_pure_comp, bind_pure_comp, lawWith_map, lawWith_map, below_send g C C' kp.1, PMF.map_comp]
    rw [show relaySend C C' (s.desk.setting []) N j (.commit a) = fake C C' (s.desk.setting []) N j (.commit a) from bind_pure _] at this
    refine Coupled.map (this.mono (fun a c ⟨d₁, d₂, d₃, d₄, ⟨ρ', d₅, d₆⟩, d₇, d₈, d₉, d₀⟩ => ?_) le_rfl le_rfl)
    refine ⟨by simp only [comp_apply, d₁], rfl, d₃.symm, d₄, kp.2 _ (by rw [Joins, d₂.who, d₀, m.who]), ⟨ρ, by rw [d₅]; rfl, fun n => ?_⟩, d₇,
      d₂.note .., d₈, by rw [d₅, d₉]; exact sm⟩
    rw [d₅]; exact (s₀ n).trans (rc ▸ (d₆ n).symm)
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
    refine bind_same (noises C u a (s.vault.nonces a).x) fun y hy => ?_
    erw [lawWith_seq, above_copy g C C' Q key C' _ _ _ T _ _ fun _ => by simp [hB], sh (echoed key _ _) rfl, PMF.pure_map, PMF.pure_bind,
      if_pos (Set.mem_insert ..)]
    have gs : Goes g key (fun x V => .pure (blank x, V)) C C' Q B s.vault (.commit a u) (some 0) B₁ s.vault :=
      .commit (by simp [hB]) G.1 G.2.1 G.2.2.1 G.2.2.2 ((PMF.mem_support_pure_iff ..).2 rfl)
    refine go B₁ _ (update s.noise a y) _ ⟨t.alike.who, t.alike.sent, t.alike.points, t.alike.passed, t.alike.set⟩ (goes_sound ok hC hf t.sound gs)
      ⟨fun n r e => ((goes_quiet t.sound gs id t.known).recs n r e).imp fun _ b => b.frame (fun _ e => e) (fun _ _ => Iff.rfl) (.grown (.refl _)) rfl
        (fun _ _ _ _ => rfl) fun _ => Iff.rfl, t.known.passed⟩ rfl (fun b hb => ?_) (Set.mem_insert ..) (.inr ⟨na, y, rfl⟩) (sh (half key) rfl)
    by_cases e : b = a
    · subst e; exact ⟨G.1, by simp only [update_self, Option.getD_some]; exact noises_sum hy _⟩
    · simp only [update_of_ne e]; exact t.sums b (hb.resolve_left e)
  · have st (D : Book p) (hD : D.key = some key.pub) (G : ¬ (.attempt a ∈ D.made ∧ a ∉ D.committed ∧ D.tries < Q ∧ u.Sums C a)) :
        Book.step C C' Q (.commit a u) D = pure (none, D) := by simp only [Book.step, hD, act, if_neg G]
    have sd := st s.desk.book hk (by rw [e₀]; exact G)
    rw [st B hB G, sd]
    simp only [lawWith_pure, PMF.pure_map, PMF.pure_bind]
    erw [copy, sd]
    simp only [via_pure, pure_bind]
    by_cases ha : a ∈ s.desk.book.committed
    · simp only [if_pos ha, Option.getD_none, update_eq_self]
      have := go B M s.noise none t.alike t.sound t.known rfl t.sums (by rwa [e₀] at ha) (.inl rfl) (by rw [sd, ← e₀]; rfl)
      rwa [← e₀] at this
    · simp only [if_neg ha]; exact .pure ⟨rfl, rfl, rfl, rfl, t⟩

theorem move_show (j n i k) : Moves (g := g) (C := C) (C' := C') (Q := Q) (key := key) (.show j n i k) s Bd M B T := by
  rw [Moves, outerMove, relay]
  cases hκ : s.desk.kitAt j n i with
  | none => exact .pure ⟨rfl, rfl, rfl, rfl, t⟩
  | some κ =>
    obtain ⟨v, hv, lt, kv, al, ⟨J, hJ, jk⟩, vl, kp⟩ := K.shows s Bd j n i κ t.inv hκ
    obtain ⟨ρ, e₀, s₀⟩ := t.book
    obtain ⟨o, ho, hi⟩ := Option.bind_eq_some_iff.1 hκ
    replace hi : i < o.sent := by by_contra u; rw [if_neg u] at hi; cases hi
    obtain ⟨oi, oc, -⟩ := t.inv.1.lists j n o ho
    obtain ⟨k₀, hk⟩ := Option.ne_none_iff_exists'.1 (t.inv.1.marks j _ ((t.inv.1.called j _ oc).2.2.2.2.2.1 _ (.inl rfl))).2.2.2.2
    have iv : (Fin.ofNat 16 i).val = i := Nat.mod_eq_of_lt lt
    have st (F) (D : Book p) (hD : D.key = some k₀) (a : D.lists j n = some o) (b : j ∈ F ∨ ∃ r ∈ D.records n, r.list = o.view.list ∧ r.passed = some i) :
        Book.step C F Q (.reclaim j n i) D = pure ((), D.leave j n fun y => D.mark j y = some (.listed n) ∧
          ∃ x ∈ o.view.list.positions.drop (i + 1), y = .attempt x.attempt ∨ y = .kit x.kit) := by simp only [Book.step, hD, act, a, if_pos (And.intro hi b)]
    have sd := st univ s.desk.book hk ho (.inl (mem_univ j))
    simp only [show s.body j n i = some v from hv, Option.elim, lawWith_seq]
    erw [below_call]
    simp only [lockBoard, board, if_pos (al k), show Bd.jobs (.step v) = some J from hJ, Option.elim, iv, jk, kv, lawWith_map, PMF.map_comp, PMF.bind_map]
    obtain rfl : (position v (Fin.ofNat 16 i)).kit = κ := by rw [iv, kv]
    have lk := (Twin.look (R := R) (.kitKeys (position v (Fin.ofNat 16 i)).kit)).coupled (byG g) (ideal' g C C' Q key) T () (B, s.vault)
    refine bind_rel lk ?_
    rintro ⟨w, T₁, ⟨⟩⟩ ⟨_, _, _⟩ ⟨rfl, rfl, -, rfl⟩
    have same : (j ∈ C' ∨ (v.list, i) ∈ Bd.passed) ↔ j ∈ C' ∨ ∃ o ∈ s.desk.book.lists j n, (o.view.list, i) ∈ M.passed := by
      rw [t.alike.passed, vl o ho, ho]; simp
    simp only [comp_apply, same]
    split_ifs with e
    swap
    · exact .pure ⟨rfl, rfl, rfl, rfl, t⟩
    have gd : j ∈ C' ∨ ∃ r ∈ B.records n, r.list = o.view.list ∧ r.passed = some i := e.2.imp id fun ⟨o', a, b⟩ => by
      obtain rfl : o = o' := Option.some.inj (ho.symm.trans a)
      obtain ⟨r, c, d⟩ := t.known.passed _ _ b
      obtain ⟨w, f⟩ := t.known.recs _ r c
      exact ⟨r, oi ▸ c, d, (f.passed i).1 (d ▸ b)⟩
    have ho' : B.lists j n = some o := by rwa [e₀] at ho
    have gs : Goes g key (Vault.answer key) C C' Q B s.vault (.reclaim j n i) () _ s.vault := .reclaim ho' hi gd
    replace kp := kp _ (by rw [stepped_eq, sd]; exact (PMF.mem_support_pure_iff ..).2 rfl)
    rw [lawWith_map, below_early, lawWith_seq]
    erw [above_call, st C' B (by rwa [e₀] at hk) ho' gd, copy, sd]
    simp only [lawWith_pure, PMF.pure_map, PMF.pure_bind, via_pure, lawWith_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, kp, ⟨ρ, by rw [e₀]; rfl, s₀⟩, goes_sound ok hC hf t.sound gs, t.alike, goes_quiet t.sound gs id t.known,
      t.kept gs (fun _ _ e => by cases e) rfl⟩
omit ok hC hf K in
theorem move_hash (z) : Moves (g := g) (C := C) (C' := C') (Q := Q) (key := key) (.hash z) s Bd M B T := by
  rw [Moves, outerMove, relay, lawWith_map, lawWith_map]
  erw [below_call]
  simp only [lockBoard, board, Board.Allows, if_true, lawWith_map, PMF.map_comp, show Bd.set = M.set from t.alike.set]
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
    (fun g key => ⟨rfl, rfl, rfl, (K p R C C' Q g key).first, ⟨_, rfl, fun _ => Iff.rfl⟩, .first ok hC hf.le, ⟨rfl, rfl, rfl, rfl, rfl⟩,
      ⟨nofun, nofun⟩, nofun⟩)
    (fun g key z s u h => Relay.step ok hC hf.le (K p R C C' Q g key) z s u h) fun _ _ _ _ h => by
      obtain ⟨ρ, e, -⟩ := h.2.2.2.book; rw [e]; exact ⟨rfl, rfl⟩

end MoulinTables.Wire.Ends
