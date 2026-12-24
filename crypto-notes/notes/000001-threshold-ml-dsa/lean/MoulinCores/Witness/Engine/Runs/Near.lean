import MoulinCores.Witness.Engine.Honest.Near

/-! # Two books that agree on what the steps after the message read of the attempt of any batch -/
noncomputable section
namespace MoulinCores.Run.Honest.At
open Common Common.KeyOnly Finset Function Classical Wire
open Late (Five Refuses)
variable {p : Profile} (c : p.Crew) (m : ℕ) (cd : Option Name)

/-- The items of the attempt, and the kit. -/
def Own (y : Item p) : Prop := y = .kit (0, 0) ∨ y = .nonce (1, 0) ∨ ∃ b, y = .block (cd.getD (m, 0), b)
/-- The requests that the steps read. -/
def Shaped (B : Book p) : Prop := (∃ r, B.requests[m]? = some r ∧ r.crew = c ∧ r.nonce 0 = (1, 0) ∧ ∀ b, r.carried 0 b = cd) ∧
  ∃ r, B.requests[0]? = some r ∧ r.crew = c
structure Near (k : Public) (l₀ : List Bytes) (B B' : Book p) : Prop where
  key : B.key = some k ∧ B'.key = some k
  shaped : Shaped c m cd B ∧ Shaped c m cd B'
  phase : ∀ j ∈ p.signers c, B.phase j (m, 0) = B'.phase j (m, 0) ∧ ∀ ph v, B.phase j (m, 0) = some (ph, v) → v.kit = (0, 0)
  held : ∀ j ∈ p.signers c, ∀ y, Own m cd y → B.held j y = B'.held j y
  tops : B.tops (m, 0) = B'.tops (m, 0)
  opens : B.opens (m, 0) = B'.opens (m, 0)
  releases : B.releases (m, 0) = B'.releases (m, 0) ∧ ∀ j v, B.releases (m, 0) j = some v → v.kit = (0, 0)
  signed : B'.signed ⊆ B.signed
  old : l₀ ⊆ B.signed

variable (H : Bytes → Out) (N : Counts)
/-- Beside each such host the step gives `r` and the book `B₁`. -/
def Gives (x : Act p) (B : Book p) (r : Option x.Shows) (B₁ : Book p) : Prop :=
  ∀ (τ : Type) h (t : τ), Refuses H h t → lawWith h (Book.step ∅ N (.act m x) B) t = .pure ((r, B₁), t)

variable {c m cd H N} {k : Public} {l₀ : List Bytes} {B B' : Book p} {j : p.Party}
theorem Near.setPhase (h : Near c m cd k l₀ B B') (s : Option (Phase × View)) (hs : ∀ ph v, s = some (ph, v) → v.kit = (0, 0)) :
    Near c m cd k l₀ (B.setPhase j (m, 0) s) (B'.setPhase j (m, 0) s) :=
  { h with
    phase := fun l hl => by
      simp only [Book.setPhase_phase, and_true]
      split_ifs
      exacts [⟨rfl, hs⟩, h.phase l hl] }
theorem Near.mark (h : Near c m cd k l₀ B B') {P P' : Item p → Prop} (e : ∀ y, Own m cd y → (P y ↔ P' y)) (s : Hold) :
    Near c m cd k l₀ (B.mark j P s) (B'.mark j P' s) :=
  { h with held := fun l hl y hy => by rw [Book.mark_held, Book.mark_held, h.held l hl y hy]; exact if_congr (and_congr_right fun _ => e y hy) rfl rfl }
theorem Near.close (h : Near c m cd k l₀ B B') (hj : j ∈ p.signers c) : Near c m cd k l₀ (B.close j (m, 0)) (B'.close j (m, 0)) :=
  (h.mark (fun y hy => by rw [h.held j hj y hy]) _).setPhase none nofun

theorem Gives.of_pure {x : Act p} {r B₁} (e : Book.step ∅ N (.act m x) B = pure (r, B₁)) : Gives m H N x B r B₁ := fun _ _ _ _ => by rw [e]; rfl
theorem Shaped.step (s : Shaped c m cd B) (hk : B.key = some k) : ∃ r : Request p, r.crew = c ∧ r.nonce 0 = (1, 0) ∧ (∀ b, r.blockAt m 0 b = (cd.getD (m, 0), b)) ∧
    (∀ j, B.Free j r.crew (.kit (0, 0)) ↔ B.held j (.kit (0, 0)) = some .free) ∧ ∀ x, Book.step ∅ N (.act m x) B = B.act ∅ N k.pk m r x := by
  obtain ⟨⟨r, a₁, a₂, a₃, a₄⟩, r₀, b₁, b₂⟩ := s
  exact ⟨r, a₂, a₃, fun b => by simp [Request.blockAt, a₄], fun j => ⟨And.left, fun e => ⟨e, r₀, b₁, by rw [a₂, b₂], nofun⟩⟩,
    fun x => by simp only [Book.step, hk, a₁]⟩

/-- What one book gives at Top. -/
theorem gives_top (s : Shaped c m cd B) (hk : B.key = some k) (msg) (hp : (B.phase j (m, 0)).map (·.1) = some .ready) :
    Gives m H N (.top 0 j msg) B (some 0) { B.setPhase j (m, 0) (some (.topped, { msg })) with
      tops := update B.tops (m, 0) (update (B.tops (m, 0)) j (some msg))
      signed := if ∀ l ∈ p.signers c \ ∅, update (B.tops (m, 0)) j (some msg) l = some msg then msg :: B.signed else B.signed } := by
  obtain ⟨r, rfl, -, -, -, e⟩ := s.step (N := N) hk
  intro τ h t hr
  rw [e]; simp only [Book.act]
  rw [if_pos hp]
  split_ifs <;> rw [Functor.map_map, map_eq_pure_bind, hr.vault rfl] <;> rfl
theorem gives_hear (s : Shaped c m cd B) (hk : B.key = some k) (w) {v} (hp : B.phase j (m, 0) = some (.topped, v)) :
    let ch := sampleInBall (H (commitment H k.pk v.msg w))
    Gives m H N (.hear 0 j w) B (some ()) (if Admitted ch then B.setPhase j (m, 0) (some (.before 0, { v with top := w, chal := ch }))
      else B.close j (m, 0)) := by
  obtain ⟨r, -, -, -, -, e⟩ := s.step (N := N) hk
  intro ch τ h t hr
  rw [e]; simp only [Book.act, hp, digest, challengeOf, LawfulMonad.bind_assoc, pure_bind]
  rw [hr.hash, hr.hash, hr.hash, hr.hash]; rfl
theorem gives_open (s : Shaped c m cd B) (hk : B.key = some k) {n v} (hp : B.phase j (m, 0) = some (.before n, v))
    (hb : (∀ b, p.stage b = n → B.held j (.block (cd.getD (m, 0), b)) = some (.bound (m, 0))) ∧ (n = p.last → B.held j (.kit (0, 0)) = some .free)) :
    let v' : View := if n = p.last then { v with kit := (0, 0) } else v
    Gives m H N (.open 0 j (0, 0)) B (some (0, if n = p.last ∧ ∀ l ∈ p.signers c \ ∅, update (B.opens (m, 0) n) j (some v') l = some v' then
      some (0, False, none) else none))
      { (B.mark j (fun y => (∃ b, p.stage b = n ∧ y = .block (cd.getD (m, 0), b)) ∨ n = p.last ∧ y = .kit (0, 0)) .spent).setPhase j (m, 0) (some (.after n, v')) with
        opens := update B.opens (m, 0) (update (B.opens (m, 0)) n (update (B.opens (m, 0) n) j (some v'))) } := by
  obtain ⟨r, rfl, -, bl, fr, e⟩ := s.step (N := N) hk
  intro v' τ h t hr
  rw [e]; simp only [Book.act, hp, bl, fr]
  erw [if_pos hb]
  rw [lawWith_map, hr.vault rfl]
  change (lawWith h (if n = p.last ∧ ∀ l ∈ p.signers r.crew \ ∅, update (B.opens (m, 0) n) j (some v') l = some v' then _ else _) t).map _ = _
  by_cases a : n = p.last ∧ ∀ l ∈ p.signers r.crew \ ∅, update (B.opens (m, 0) n) j (some v') l = some v'
  · rw [if_pos a, if_pos a, hr.vault rfl, hr.vault rfl]; exact PMF.pure_map ..
  · rw [if_neg a, if_neg a]; exact PMF.pure_map ..
theorem gives_release (s : Shaped c m cd B) (hk : B.key = some k) {v} (hp : B.phase j (m, 0) = some (.releasing, v))
    (hb : B.held j (.nonce (1, 0)) = some (.bound (m, 0))) :
    Gives m H N (.release 0 j) B (some (if ∀ l ∈ p.signers c \ ∅, update (B.releases (m, 0)) j (some v) l = some v then some False else none))
      { (B.mark j (· = .nonce (1, 0)) .spent).close j (m, 0) with
        releases := update B.releases (m, 0) (update (B.releases (m, 0)) j (some v)) } := by
  obtain ⟨r, rfl, no, -, -, e⟩ := s.step (N := N) hk
  intro τ h t hr
  rw [e]; simp only [Book.act, hp, no]
  rw [if_pos hb]
  split_ifs
  · rw [lawWith_map, hr.vault rfl]
    refine (PMF.pure_map ..).trans ?_
    rw [if_neg (show ¬ Ask.refuse (p := p) (.truth (m, 0) v) from id)]; rfl
  · rfl

/-- A call of a signer gives one reply on both books, and keeps them near. -/
theorem Near.step (h : Near c m cd k l₀ B B') (hj : j ∈ p.signers c) (x : Five p) :
    ∃ r B₁ B₁', Gives m H N (x.act j) B r B₁ ∧ Gives m H N (x.act j) B' r B₁' ∧ Near c m cd k l₀ B₁ B₁' := by
  obtain ⟨r, -, no, bl, fr, e⟩ := h.shaped.1.step (N := N) h.key.1
  obtain ⟨r', -, no', bl', fr', e'⟩ := h.shaped.2.step (N := N) h.key.2
  obtain ⟨ph, kit⟩ := h.phase j hj
  have refuse (a : Book.step ∅ N (.act m (x.act j)) B = pure (none, B)) (a' : Book.step ∅ N (.act m (x.act j)) B' = pure (none, B')) :
      ∃ r B₁ B₁', Gives m H N (x.act j) B r B₁ ∧ Gives m H N (x.act j) B' r B₁' ∧ Near c m cd k l₀ B₁ B₁' := ⟨none, B, B', .of_pure a, .of_pure a', h⟩
  cases x with
  | top msg =>
    by_cases hp : (B.phase j (m, 0)).map (·.1) = some .ready
    · refine ⟨_, _, _, gives_top h.shaped.1 h.key.1 msg hp, gives_top h.shaped.2 h.key.2 msg (ph ▸ hp),
        { h.setPhase (j := j) (some (.topped, { msg })) (by rintro _ _ ⟨⟩; rfl) with tops := by simp [h.tops], signed := ?_, old := ?_ }⟩
      · simp only [h.tops]
        split_ifs
        exacts [List.cons_subset_cons _ h.signed, h.signed]
      · dsimp only
        split_ifs
        exacts [List.subset_cons_of_subset _ h.old, h.old]
    · exact refuse (by rw [e]; simp only [Five.act, Book.act]; rw [if_neg hp]) (by rw [e']; simp only [Five.act, Book.act]; rw [if_neg (ph ▸ hp)])
  | hear w =>
    by_cases hp : ∃ v, B.phase j (m, 0) = some (.topped, v)
    · obtain ⟨v, hp⟩ := hp
      refine ⟨_, _, _, gives_hear h.shaped.1 h.key.1 w hp, gives_hear h.shaped.2 h.key.2 w (ph ▸ hp), ?_⟩
      split_ifs
      exacts [h.setPhase _ (by rintro _ _ ⟨⟩; exact kit _ v hp), h.close hj]
    · refine refuse ?_ ?_ <;> simp only [e, e', Five.act, Book.act, ← ph] <;> split <;> first | rfl | exact (hp ⟨_, ‹_›⟩).elim
  | opens =>
    by_cases hp : ∃ n v, B.phase j (m, 0) = some (.before n, v)
    · obtain ⟨n, v, hp⟩ := hp
      have same : ((∀ b, p.stage b = n → B'.held j (.block (cd.getD (m, 0), b)) = some (.bound (m, 0))) ∧ (n = p.last → B'.held j (.kit (0, 0)) = some .free)) ↔
          (∀ b, p.stage b = n → B.held j (.block (cd.getD (m, 0), b)) = some (.bound (m, 0))) ∧ (n = p.last → B.held j (.kit (0, 0)) = some .free) := by
        simp only [← h.held j hj _ (.inl rfl), ← fun b => h.held j hj _ (.inr (.inr ⟨b, rfl⟩))]
      by_cases hb : (∀ b, p.stage b = n → B.held j (.block (cd.getD (m, 0), b)) = some (.bound (m, 0))) ∧ (n = p.last → B.held j (.kit (0, 0)) = some .free)
      · have g' := gives_open (H := H) (N := N) h.shaped.2 h.key.2 (ph ▸ hp) (same.2 hb)
        simp only [← h.opens] at g'
        refine ⟨_, _, _, gives_open h.shaped.1 h.key.1 hp hb, g',
          { (h.mark (j := j) (fun _ _ => Iff.rfl) .spent).setPhase (j := j) (some (.after n, _)) ?_ with opens := by simp }⟩
        rintro _ _ ⟨⟩
        split_ifs
        exacts [rfl, kit _ v hp]
      · refine refuse ?_ ?_
        · rw [e]; simp only [Five.act, Book.act, hp, bl, fr]; erw [if_neg hb]
        · rw [e']; simp only [Five.act, Book.act, ← ph, hp, bl', fr']; erw [if_neg (mt same.1 hb)]
    · refine refuse ?_ ?_ <;> simp only [e, e', Five.act, Book.act, ← ph] <;> split <;> first | rfl | exact (hp ⟨_, _, ‹_›⟩).elim
  | tell ψ D =>
    by_cases hp : ∃ n v, B.phase j (m, 0) = some (.after n, v)
    · obtain ⟨n, v, hp⟩ := hp
      refine ⟨_, _, _, .of_pure (by rw [e]; simp only [Five.act, Book.act, hp]; rfl),
        .of_pure (by rw [e']; simp only [Five.act, Book.act, ← ph, hp]; rfl), ?_⟩
      split_ifs
      exacts [h.setPhase _ (by rintro _ _ ⟨⟩; exact kit _ v hp), h.setPhase _ (by rintro _ _ ⟨⟩; exact kit _ v hp), h.close hj]
    · refine refuse ?_ ?_ <;> simp only [e, e', Five.act, Book.act, ← ph] <;> split <;> first | rfl | exact (hp ⟨_, _, ‹_›⟩).elim
  | release =>
    by_cases hp : ∃ v, B.phase j (m, 0) = some (.releasing, v)
    · obtain ⟨v, hp⟩ := hp
      have same := h.held j hj _ (.inr (.inl rfl))
      by_cases hb : B.held j (.nonce (1, 0)) = some (.bound (m, 0))
      · have g' := gives_release (H := H) (N := N) h.shaped.2 h.key.2 (ph ▸ hp) (same ▸ hb)
        simp only [← h.releases.1] at g'
        refine ⟨_, _, _, gives_release h.shaped.1 h.key.1 hp hb, g',
          { (h.mark (j := j) (fun _ _ => Iff.rfl) .spent).close hj with releases := ⟨by simp, fun l u => ?_⟩ }⟩
        simp only [update_self, update_apply]
        split_ifs
        exacts [by rintro ⟨⟩; exact kit _ v hp, h.releases.2 l u]
      · refine refuse ?_ ?_
        · rw [e]; simp only [Five.act, Book.act, hp, no]; rw [if_neg hb]
        · rw [e']; simp only [Five.act, Book.act, ← ph, hp, no']; rw [if_neg (same ▸ hb)]
    · refine refuse ?_ ?_ <;> simp only [e, e', Five.act, Book.act, ← ph] <;> split <;> first | rfl | exact (hp ⟨_, ‹_›⟩).elim

end MoulinCores.Run.Honest.At
