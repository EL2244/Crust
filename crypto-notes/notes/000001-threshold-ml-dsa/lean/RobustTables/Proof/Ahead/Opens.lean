import RobustTables.Proof.Ahead.Modes

/-! # A leaf that was set is the value at its true point -/
noncomputable section
namespace RobustTables.Ahead
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Modes
open scoped ENNReal
namespace Open
variable {p : Profile} {X : Firm p} {ν : Shares → PMF Pair} {C C' : Finset p.Party} {Q : ℕ} {g : Values X} {τ : Type}
  {h : (x : Bytes) → τ → PMF (Out × τ)} {key : Key}

/-- The record with no leaves set. -/
abbrev bare : X.Grove → X.Grove := dress id fun _ _ => none
variable (g) in
/-- Each value that was set stands at a true point whose salt was sent, and is the value of its cell. -/
def Sound (T : (z : X.Early) → Option z.Val) (U : Set (p.Party × Name)) : Prop :=
  ∀ z v, T z = some v → v = homeAt g z ∧ ∃ j a, place z = some ⟨.salt j a, secretAt g (.salt j a)⟩ ∧ (j, a) ∈ U
variable (C g) in
def Inv (G : X.Grove) (W : X.Held) (S : Side X) : Prop := Base C G.front W ∧ Sound g G.set S.sent ∧
  ∀ j a, Busy (G.front.stage j (X.batch (.attempt a))) → j ∈ members a → G.leaf j a = g (.dig, .leaf j a (G.front.formed j a).2)

theorem law_rows (F : X.Front) (V : Vault p) (j : p.Party) (l : List Name) (S : Side X) :
    lawWith (cellsOn ν C g false false) (l.mapM fun a => row C' key F V j a .real) S =
      .pure (l.map fun a => (a, formAt C' g key F V a j, g (.dig, .leaf j a (formAt C' g key F V a j))), S) ∧
    lawWith (cellsOn ν C g true true) (l.mapM fun a => row C' key F V j a .early) S =
      .pure (l.map fun a => (a, formAt C' g key F V a j, g (.dig, .leaf j a (formAt C' g key F V a j))), S) := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l ih =>
    have e (m : Sent) : cellsOn ν C g true true (.fresh j a m) S = .pure (g (.dig, .leaf j a m), S) := rfl
    have e' (m : Sent) : cellsOn ν C g false false (.leaf j a m) S = .pure (g (.dig, .leaf j a m), S) := rfl
    constructor <;> rw [List.mapM_cons, lawWith_seq, row, lawWith_seq, law_form, PMF.pure_bind, lawWith_map, law_op]
    · rw [e', PMF.pure_map, PMF.pure_bind, lawWith_seq, ih.1, PMF.pure_bind]; rfl
    · rw [e, PMF.pure_map, PMF.pure_bind, lawWith_seq, ih.2, PMF.pure_bind]; rfl

theorem law (x : X.Move) (s : St X τ) (S : Side X) (i : Inv C g s.1 s.2.1 S) :
    lawWith (cellsOn ν C g false false) (host C C' Q h .real key x (bare s.1, s.2)) S =
      (lawWith (cellsOn ν C g true true) (host C C' Q h .early key x s) S).map (dressed bare) := by
  by_cases hx : Plain x
  · exact law_plain hx s S
  obtain ⟨G, W, V, t⟩ := s
  cases x with
  | ask z =>
    simp only [host, lawWith_map, PMF.map_comp]
    show (lawWith _ (op (.ask z)) S).map _ = _
    rcases e : G.set z with _ | v
    · simp only [Option.elim]; rw [law_ask, law_ask]; rfl
    · obtain ⟨rfl, j, a, c, m⟩ := i.2.1 z v e
      have : askAt C g z S = (homeAt g z, S) := by
        unfold askAt; rw [c]; simp only [Option.elim]
        rw [if_neg (show ¬ S.Shut C (.salt j a) from not_not.2 m), if_pos trivial]
      simp only [Option.elim]; rw [law_ask, this, lawWith_pure]; rfl
  | lock j b =>
    have e : (bare G).front.MayLock C j b = G.front.MayLock C j b := rfl
    simp only [host, e]; split_ifs
    swap
    · exact pure_dressed rfl
    rw [lawWith_seq, lawWith_seq, (law_rows _ _ _ _ _).1, (law_rows _ _ _ _ _).2, PMF.pure_bind, PMF.pure_bind, lawWith_seq, lawWith_seq, law_ask,
      law_ask, PMF.pure_bind, PMF.pure_bind]
    exact pure_dressed rfl
  | commit j a =>
    have e : (bare G).front.MayHold j (.attempt a) = G.front.MayHold j (.attempt a) := rfl
    simp only [host, e]; split_ifs with c m
    · rw [lawWith_seq, lawWith_seq, PMF.map_bind, law_quiet (one' := true) (two' := true) (quiet_rear _ _)]
      refine congrArg _ (funext fun r => ?_)
      split_ifs
      swap
      · exact pure_dressed rfl
      rw [pure_bind, pure_bind, lawWith_map, lawWith_map, law_leave, law_leave, PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl
    · rw [lawWith_seq, lawWith_seq, PMF.map_bind, law_quiet (one' := true) (two' := true) (quiet_rear _ _)]
      refine congrArg _ (funext fun r => ?_)
      split_ifs <;> exact pure_dressed rfl
    · exact pure_dressed rfl
  | audit j a =>
    have e : (bare G).front.Audits j a = G.front.Audits j a := rfl
    simp only [host, e]; split_ifs with c
    swap
    · exact pure_dressed rfl
    rw [lawWith_seq, lawWith_seq, PMF.map_bind, law_op, law_op]
    refine congrArg _ (funext fun r => ?_)
    rw [pure_bind, pure_bind, lawWith_map, lawWith_map, law_leave, law_leave, PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl
  | _ => exact absurd trivial hx

theorem Sound.mono {T} {U U' : Set (p.Party × Name)} (a : Sound g T U) (m : U ⊆ U') : Sound g T U' :=
  fun z v e => ⟨(a z v e).1, (a z v e).2.imp fun _ => Exists.imp fun _ c => ⟨c.1, m c.2⟩⟩
theorem Sound.set {T} {U : Set (p.Party × Name)} (o : Sound g T U) (j a m) :
    Sound g (update T (.leaf a j (secretAt g (.salt j a)) m) (some (g (.dig, .leaf j a m)))) (insert (j, a) U) := fun z v e => by
  by_cases c : z = .leaf a j (secretAt g (.salt j a)) m
  · subst c
    rw [update_self] at e
    exact ⟨(Option.some.inj e).symm, j, a, rfl, Set.mem_insert _ _⟩
  · rw [update_of_ne c] at e
    exact o.mono (Set.subset_insert _ _) z v e
theorem keep (k : Keeps) {ε : ℝ} (F : X.Fine C C' ε) (x : X.Move) (s : St X τ) (S : Side X) (i : Inv C g s.1 s.2.1 S) :
    ∀ r ∈ (lawWith (cellsOn ν C g true true) (host C C' Q h .early key x s) S).support, Inv C g r.1.2.1 r.1.2.2.1 r.2 := by
  intro r hr
  obtain ⟨b, w⟩ := (k p X C C' Q ε τ h .early key x s F i.1).law _ S r hr
  have up := sent_grows _ S r hr
  obtain ⟨G, W, V, t⟩ := s
  refine ⟨b, ?_, fun j a y m => ?_⟩
  · have still (e : r.1.2.1.set = G.set) : Sound g r.1.2.1.set r.2.sent := e ▸ i.2.1.mono up
    cases x with
    | commit j a =>
      simp only [host] at hr
      split_ifs at hr with c m
      · obtain ⟨u, hu, hr⟩ := mem_lawWith_seq.1 hr
        split_ifs at hr
        · rw [pure_bind, lawWith_map, law_leave, PMF.pure_map, PMF.mem_support_pure_iff] at hr
          subst hr
          dsimp only; rw [i.2.2 j a (busy_of_passed c.1.1) m]
          exact (i.2.1.mono (sent_grows _ S u hu)).set j a _
        · cases mem_lawWith_pure.1 hr; exact still rfl
      · obtain ⟨u, hu, hr⟩ := mem_lawWith_seq.1 hr
        split_ifs at hr <;> cases mem_lawWith_pure.1 hr <;> exact still rfl
      · cases mem_lawWith_pure.1 hr; exact still rfl
    | audit j a =>
      simp only [host] at hr
      split_ifs at hr with c
      · obtain ⟨u, hu, hr⟩ := mem_lawWith_seq.1 hr
        rw [pure_bind, lawWith_map, law_leave, PMF.pure_map, PMF.mem_support_pure_iff] at hr
        subst hr
        dsimp only; rw [i.2.2 j a (busy_of_passed c.1.1) c.2]
        exact (i.2.1.mono (sent_grows _ S u hu)).set j a _
      · cases mem_lawWith_pure.1 hr; exact still rfl
    | _ => exact still (w.set fun _ _ => ⟨nofun, nofun⟩)
  rcases w.busy j _ y with z | ⟨rfl, z⟩
  · obtain ⟨e, e'⟩ := w.formed j a (.inr fun c => by rw [c] at z; rcases z with z | z | z <;> cases z)
    rw [e, e']; exact i.2.2 j a z m
  · simp only [host, if_pos z] at hr
    rw [lawWith_seq, (law_rows _ _ _ _ _).2, PMF.pure_bind] at hr
    obtain ⟨v, -, hr⟩ := mem_lawWith_seq.1 hr
    cases mem_lawWith_pure.1 hr
    have row_at {β : Type} (φ : Name → β) (f : Name → β) :
        (X.leaves (X.batch (.attempt a)) j).foldl (fun f y => update f y (φ y)) f a = φ a :=
      (foldl_at id φ φ _ (fun _ _ => rfl) f a).trans (if_pos (by rw [List.map_id]; exact mem_leaves F.ok m))
    dsimp only
    rw [update_self, update_self, List.foldl_map, List.foldl_map, row_at, row_at]
end Open

theorem opens_of (k : Keeps) : Opens := fun p X C C' Q ε ν key α A test τ h t F =>
  (good_dress A test t Open.bare rfl (fun g G W _ S => Open.Inv C g G W S)
    (fun _ => ⟨base_start, nofun, fun _ _ b => by rcases b with b | b | b <;> cases b⟩) (fun _ x s S i => Open.law x s S i)
    fun _ x s S i => Open.keep k F x s S i).le

end RobustTables.Ahead
