import RobustTables.Proof.Rate.Down.Quiet
import RobustTables.Proof.Ends.Relay

/-! # The move Commit, for any law of the noise -/
noncomputable section
namespace RobustTables.Rate.Down
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Book Firm Ends Boards
open MoulinTables.Wire.Ends (State post Keeps beside Answers Goes half commitJob stepped_eq costs_fake)
open MoulinTables.Wire.Ends.Relay hiding step Moves
open MoulinCores (Costs)
open MoulinCores.Wire.Relay (both byG)
variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ)

/-- The code of the translator after the ideal Commit has answered `e`. -/
def later (W : Desk X.R) (M : Notes X.R) (j : p.Party) (a : Name) (e : Option (Vec 5 Fq × Vec 6 Fq)) : Relay X.R (Option (Message X.R) × Desk X.R × Notes X.R) := do
  let (_, B) ← copy C Q C' (.commit a ((W.at' (some (.attempt a))).split C' a)) e W.book
  if a ∈ B.committed then do
    let (u, M) ← fake C C' (W.setting []) { M with sums := update M.sums a (e.getD (M.sums a)) } j (.commit a)
    pure (some ⟨.commit a, u⟩, { W with book := B, committed := insert (j, a) W.committed }, M)
  else pure (none, W, M)
theorem relay_commit {W : Desk X.R} {j a} (hw : W.Waits j a) (M : Notes X.R) : relay C C' Q (.commit j a) (W, M) =
    Wire.pass (.inr (.commit a ((W.at' (some (.attempt a))).split C' a))) >>= later C C' Q W M j a := by
  rw [Wire.relay, if_pos hw]; rfl
theorem later_free (U : Spare) (W : Desk X.R) (M j a e) : Costs (Sum.elim (Base.price U) fun _ => 0) (later C C' Q W M j a e) 0 := by
  refine Costs.bind (a := 0) (b := 0) (Base.free_copy ..) (fun o => ?_) le_rfl
  refine Costs.ite (Costs.bind (a := 0) (b := 0) (costs_fake C C' ..) (fun _ => ?_) le_rfl) ?_ <;> trivial
variable (g : Bytes → Out) (key : Key) (D : Draws p) (N : Drawing X.R)
/-- The ideal Commit draws the noises by `N` and shows their sums. -/
def Sums : Prop := ∀ (m : Named X.R) a (n : Nonce p.seeds), D a C (m.split C' a) n =
  (each p.N fun l => if l ∈ C then pure 0 else N m a n.x l).map fun y => sumsOf C key n.mask y a
/-- The ideal Commit on the new vault, and the rest beside the ideal steps. -/
def middle (W : Desk X.R) (M : Notes X.R) (j : p.Party) (a : Name) (T : Cells X.R) (B : Book p) (V : Vault p) :=
  (lawWith (beside g (ansBy key D)) (Book.step C C' Q (.commit a ((W.at' (some (.attempt a))).split C' a)) B) V).bind fun o =>
    lawWith (above g C C' Q key) (later C C' Q W M j a o.1.1) (T, o.1.2, o.2)

variable {C C' Q g key D N} (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) (K : Keeps (R := X.R) C C' Q g key) {s : State X.R} {Bd : Board X.R} {M : Notes X.R}
  {B : Book p} (t : Tied g C C' key s Bd M B) (T : Cells X.R)
include ok hC hf K t in
theorem to_middle (hD : Sums C C' key D N) {j a} (hw : s.desk.Waits j a) :
    Coupled (fun a b => a.1.1 = b.1.1 ∧ Rel g C C' key (a.1.2, a.2) (b.1.2, b.2)) 1 0
      (lawWith (below g C C') (outerBy N C C' Q key (.commit j a) s) (Bd, T, ())) (middle C C' Q g key D s.desk M j a T B s.vault) := by
  obtain ⟨ρ, e₀, s₀⟩ := t.book
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (t.inv.1.marks j _ (by rw [hw.1]; nofun)).2.2.2.2
  obtain rfl := t.inv.1.keyed k hk
  have hB : B.key = some key.pub := by rwa [e₀] at hk
  set u := (s.desk.at' (some (.attempt a))).split C' a with hu
  have kp := K.commit s Bd j a t.inv hw
  rw [stepped_eq] at kp
  have go (B₁ : Book p) (N : Notes X.R) (y : Name → p.Party → Pair) (r) (m : Alike Bd.toNotes N) (h₁ : B₁.Sound C C') (k₁ : Known g C key B₁ s.vault N rest)
      (rc : B₁.records = B.records) (sm : ∀ b ∈ B₁.committed, .attempt b ∈ B₁.made ∧ N.sums b = sumsOf C key (s.vault.nonces b).mask (y b) b)
      (ha : a ∈ B₁.committed) (hy : y = s.noise ∨ a ∉ s.desk.book.committed ∧ ∃ z, y = update s.noise a z)
      (st : lawWith (beside g (half key)) (Book.step C C' Q (.commit a u) s.desk.book) s.vault = .pure ((r, swap B₁ ρ), s.vault)) :
      Coupled (fun a b => a.1.1 = b.1.1 ∧ Rel g C C' key (a.1.2, a.2) (b.1.2, b.2)) 1 0
        (lawWith (below g C C') (post (.inr (.send j (.commit a) (commitJob s.desk s.vault (y a) a))) >>= fun w =>
          pure (some (⟨.commit a, w⟩ : Message X.R), { s with desk := { s.desk with book := swap B₁ ρ, committed := insert (j, a) s.desk.committed }, noise := y }))
          (Bd, T, ()))
        (lawWith (above g C C' Q key) (fake C C' (s.desk.setting []) N j (.commit a) >>= fun w =>
          pure (some (⟨.commit a, w.1⟩ : Message X.R), { s.desk with book := swap B₁ ρ, committed := insert (j, a) s.desk.committed }, w.2)) (T, B₁, s.vault)) := by
    have kp := kp _ (by rw [st]; exact (PMF.mem_support_pure_iff ..).2 rfl) ha y hy
    have := send_idle (Q := Q) (j := j) (l := .commit a) (J := commitJob s.desk s.vault (y a) a) (σ := s.desk.setting []) (fun _ e => by cases e) m
      (msg_commit C C' (if_pos rfl) rfl (notes_alike C _ m _) ((update_self ..).trans (by
        rw [(sm a ha).2]; simp only [Job.sums, commitJob, sumsOf, if_true, Desk.setting, hk]; rfl))) h₁ k₁ (fun _ e => by cases e) T
    rw [bind_pure_comp, bind_pure_comp, lawWith_map, lawWith_map, below_send g C C' kp.1, PMF.map_comp]
    rw [show relaySend C C' (s.desk.setting []) N j (.commit a) = fake C C' (s.desk.setting []) N j (.commit a) from bind_pure _] at this
    refine Coupled.map (this.mono (fun a c ⟨d₁, d₂, d₃, d₄, ⟨ρ', d₅, d₆⟩, d₇, d₈, d₉, d₀⟩ => ?_) le_rfl le_rfl)
    refine ⟨by simp only [comp_apply, d₁], rfl, d₃.symm, d₄, kp.2 _ (by rw [Wire.Ends.Joins, d₂.who, d₀, m.who]), ⟨ρ, by rw [d₅]; rfl, fun n => ?_⟩, d₇,
      d₂.note .., d₈, by rw [d₅, d₉]; exact sm⟩
    rw [d₅]; exact (s₀ n).trans (rc ▸ (d₆ n).symm)
  rw [outerBy, middle, if_pos hw, lawWith_seq, below_early, ← hu]
  by_cases G : .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q ∧ u.Sums C a
  · let B₁ : Book p := { B with committed := insert a B.committed, tries := B.tries + 1 }
    have st (ans : Answers p) (D : Book p) (hD : D.key = some key.pub) (G : .attempt a ∈ D.made ∧ a ∉ D.committed ∧ D.tries < Q ∧ u.Sums C a) :
        lawWith (beside g ans) (Book.step C C' Q (.commit a u) D) s.vault = (ans (.commit a C u) s.vault).map
          fun o => ((some o.1, { D with committed := insert a D.committed, tries := D.tries + 1 }), o.2) := by
      simp only [Book.step, hD, Book.act, if_pos G, lawWith_map]; erw [law_vault]
    have sh (ans : Answers p) (e : ans (.commit a C u) s.vault = .pure (0, s.vault)) :
        lawWith (beside g ans) (Book.step C C' Q (.commit a u) s.desk.book) s.vault = .pure ((some 0, swap B₁ ρ), s.vault) := by
      rw [e₀, st ans (swap B ρ) hB G, e, PMF.pure_map]; rfl
    have na : a ∉ s.desk.book.committed := by rw [e₀]; exact G.2.1
    rw [sh (half key) rfl, st _ B hB G, ansBy, hu, hD, ← hu]
    simp only [PMF.pure_map, PMF.pure_bind, show a ∈ (swap B₁ ρ).committed from Set.mem_insert .., if_true, if_neg na, PMF.map_comp, PMF.bind_map]
    erw [lawWith_seq, lawWith_map, lawWith_sample, PMF.map_comp, PMF.bind_map]
    refine bind_same _ fun y hy => ?_
    simp only [comp_apply, later]
    erw [lawWith_seq (h := above g C C' Q key), above_copy g C C' Q key C' _ _ _ T _ _ fun _ => by simp [hB], sh (echoed key _ _) rfl, PMF.pure_map, PMF.pure_bind,
      if_pos (Set.mem_insert ..)]
    have gs : Goes g key (fun x V => .pure (blank x, V)) C C' Q B s.vault (.commit a u) (some 0) B₁ s.vault :=
      .commit (by simp [hB]) G.1 G.2.1 G.2.2.1 G.2.2.2 ((PMF.mem_support_pure_iff ..).2 rfl)
    refine go B₁ _ (update s.noise a y) _ ⟨t.alike.who, t.alike.sent, t.alike.points, t.alike.passed, t.alike.set⟩ (goes_sound ok hC hf t.sound gs)
      ⟨fun n r e => ((goes_quiet t.sound gs id t.known).recs n r e).imp fun _ b => b.frame (fun _ e => e) (fun _ _ => Iff.rfl) (.grown (.refl _)) rfl
        (fun _ _ _ _ => rfl) fun _ => Iff.rfl, t.known.passed⟩ rfl (fun b hb => ?_) (Set.mem_insert ..) (.inr ⟨na, y, rfl⟩) (sh (half key) rfl)
    by_cases e : b = a
    · subst e; exact ⟨G.1, by simp only [update_self, Option.getD_some]⟩
    · simp only [update_of_ne e]; exact t.sums b (hb.resolve_left e)
  · have st (D : Book p) (hD : D.key = some key.pub) (G : ¬ (.attempt a ∈ D.made ∧ a ∉ D.committed ∧ D.tries < Q ∧ u.Sums C a)) :
        Book.step C C' Q (.commit a u) D = pure (none, D) := by simp only [Book.step, hD, Book.act, if_neg G]
    have sd := st s.desk.book hk (by rw [e₀]; exact G)
    rw [st B hB G, sd]
    simp only [lawWith_pure, PMF.pure_map, PMF.pure_bind, later]
    erw [copy, sd]
    simp only [via_pure, pure_bind]
    by_cases ha : a ∈ s.desk.book.committed
    · simp only [if_pos ha, Option.getD_none, update_eq_self]
      have := go B M s.noise none t.alike t.sound t.known rfl t.sums (by rwa [e₀] at ha) (.inl rfl) (by rw [sd, ← e₀]; rfl)
      rwa [← e₀] at this
    · simp only [if_neg ha]; exact .pure ⟨rfl, rfl, rfl, rfl, t⟩

omit K t in
include ok hC hf in
theorem from_middle {U : Spare} {said : Told} {V : Vault p} (h : Base.Good C C' key said B V) {W : Desk X.R} {j a} (hw : W.Waits j a)
    (l : .attempt a ∉ U.shown) (u : .attempt a ∈ U.used) : Coupled (Base.Tie C C' key U) 1 0 (middle C C' Q g key D W M j a T B V)
      (lawWith (both Table.law (hostBy g C C' Q key D)) (relayed (relay C C' Q (.commit j a) (W, M))) (T, (U, said), B, V)) := by
  set x : Call p := .commit a ((W.at' (some (.attempt a))).split C' a) with hx
  have af : U.after x = U := by simp only [hx, Spare.after, Set.insert_eq_of_mem u]
  have e : lawWith (both Table.law (hostBy g C C' Q key D)) (relayed (X := X) (Wire.pass (.inr x))) (T, (U, said), B, V) =
      (lawWith (beside g (ansBy key D)) (Book.step C C' Q x B) V).map fun o => (o.1.1, T, (U, said), o.1.2, o.2) := by
    simp only [Firm.relayed, Wire.pass, via_call, Firm.base, RobustTables.lift, lawWith_call, both, hostBy_call, if_pos (show U.Lets x from l), PMF.map_comp, af]
    rfl
  rw [relay_commit C C' Q hw, Firm.relayed, via_bind, lawWith_seq]
  erw [e]
  rw [PMF.bind_map, middle]
  refine bind_same _ fun o ho => ?_
  have good : Base.Good C C' key said o.1.2 o.2 := by
    simp only [Book.step] at ho
    cases hB : B.key with
    | none => rw [hB] at ho; rw [mem_lawWith_pure.1 ho]; exact h
    | some k =>
      simp only [hB, Book.act] at ho
      split_ifs at ho with G
      · obtain ⟨r, hr, rfl⟩ := mem_lawWith_map.1 ho
        erw [law_vault] at hr
        obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        exact ⟨fun c e => h.keyed c (hB.trans e), (show Book.Sound C C' { B with committed := insert a B.committed, tries := B.tries + 1, key := some k } from h.sound.fades (.grow h.sound.toLocal rfl rfl rfl rfl (fun _ e => e) (Set.subset_insert ..))), h.said⟩
      · rw [mem_lawWith_pure.1 ho]; exact h
  have := Base.calm (g := g) (Q := Q) ok hC hf (later_free C C' Q U W M j a o.1.1) good T
  rw [Base.Runs, ← lower_quiet g C C' Q key D (relayed_quiet (of_price (later_free C C' Q _ W M j a o.1.1)))] at this
  exact this

end RobustTables.Rate.Down
