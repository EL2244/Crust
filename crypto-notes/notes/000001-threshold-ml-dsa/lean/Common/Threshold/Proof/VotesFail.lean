import Common.Threshold.Proof.VotesNetwork
import Common.Threshold.Proof.Budget
import Common.Threshold.Proof.Average
/-! # The list of votes with a signer that may give up

A signer such as ML-DSA's under a loop bound gives up after that many passes, so it gives no valid vote with a small chance. The
networks of the claim of liveness then reach a signature except with that chance for each signer. -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common
open scoped ENNReal

variable {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} {g : (x : Q) → R x} {code : Ballot N → Bytes}
  {π : Policy N Γ} {pub : Fin N → Γ.PK} {sk : Fin N → Γ.SK} {C : Finset (Fin N)} {r : Request (VoteTypes N Γ)}

variable (g Γ) in
/-- The chance that the signer gives no valid signature on `m` under the key `k`. -/
def failKey (m : Bytes) (k : Γ.PK × Γ.SK) : ℝ≥0∞ := (fixed g (Γ.sign k.2 m >>= verifyOpt Γ k m)).toOuterMeasure {b | ¬ b}

theorem sign_bnd (hD : DetVerifier Γ) (m : Bytes) (k : Γ.PK × Γ.SK) :
    Bnd (fixed g (Γ.sign k.2 m)) (fun s => ∃ s', s = some s' ∧ Sure g (Γ.verify k.1 m s')) (failKey Γ g m k) := by
  have e : fixed g (Γ.sign k.2 m >>= verifyOpt Γ k m) =
      (fixed g (Γ.sign k.2 m)).map (fun s => ∃ s', s = some s' ∧ Sure g (Γ.verify k.1 m s')) := by
    rw [fixed_bind, PMF.map]
    congr 1; funext s
    cases s with
    | none =>
      show fixed g (pure False) = PMF.pure _
      rw [show (pure False : Prog Q R Prop) = Prog.ret False from rfl, fixed_ret]
      congr 1
      exact propext ⟨False.elim, fun ⟨_, h, _⟩ => by cases h⟩
    | some s =>
      obtain ⟨b, hb⟩ := fixed_noDraw g _ (hD k.1 m s)
      have hs : b ↔ Sure g (Γ.verify k.1 m s) := sure_iff g (hD _ _ _) (by rw [hb]; simp)
      show fixed g (Γ.verify k.1 m s) = PMF.pure _
      rw [hb]
      congr 1
      exact propext ⟨fun h => ⟨s, rfl, hs.1 h⟩, fun ⟨_, e, h⟩ => by cases e; exact hs.2 h⟩
  unfold Bnd failKey
  rw [e, PMF.toOuterMeasure_map_apply]
  exact le_rfl

/-- A signing step of an honest signer gives a valid vote, except with the signer's chance to fail. -/
theorem sign_answer_bnd (hD : DetVerifier Γ) {c : Config (votes code π)} (I : VoteInv g code π pub sk C c) {j : Fin N} {run : ℕ}
    (hm : May code π pub c.log.events j run (.inl (.sign r))) (hj : j ∈ r.signers) (hr : Sound r) :
    Bnd (fixed g ((voteModel code π).answer (.step j run (.inl (.sign r))) c))
      (fun y => ∃ s, Valid g code pub (j, ballotOf r, s) ∧
        Event.step j run (.inl (.sign r)) (some (r.aux, j, ballotOf r, s)) [.release ()] ∈ y.2.log.events)
      (failKey Γ g (code (ballotOf r)) (pub j, sk j)) := by
  obtain ⟨⟨p, l⟩, st, sh⟩ := c
  have hp : pub = p := I.pub_eq.symm
  subst hp
  have hs : st j = deskOf g code π pub sk j l := I.state j
  have hm2 := hm
  unfold May at hm2
  simp only [Model.answer]
  rw [if_pos hm2, sample_bind, fixed_draw, PMF.pure_bind, fixed_bind]
  refine Bnd.then (A := fun z => ∃ s, Valid g code pub (j, ballotOf r, s) ∧
    z.1.1 = (some (r.aux, j, ballotOf r, s), [.release ()])) ?_ ?_
  · rw [if_pos (And.intro hj hr), serve_onOracles, fixed_map, bnd_map]
    have e : (st j).sk = sk j := by rw [hs]; exact (desk_pub j l).2
    rw [e]
    refine (sign_bnd hD (code (ballotOf r)) (pub j, sk j)).mono ?_ le_rfl
    rintro s - ⟨s', rfl, hv⟩
    exact ⟨s', hv, rfl⟩
  · rintro ⟨⟨⟨o, n⟩, d⟩, z⟩ - ⟨s, hv, e⟩ y hy
    simp only at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨s, hv, List.mem_cons_self⟩

/-- A move of the game only adds events. -/
theorem answer_grows (hD : DetVerifier Γ) {c : Config (votes code π)} (I : VoteInv g code π pub sk C c) (x : Move (votes code π))
    (y : x.Reply × Config (votes code π)) (hy : y ∈ (fixed g ((voteModel code π).answer x c)).support) :
    c.log.events <:+ y.2.log.events := by
  cases x with
  | step i run x =>
    rcases (answer_step hD I i run x y hy).2 with ⟨-, rfl⟩ | ⟨o, n, -, e⟩
    · exact List.suffix_rfl
    · rw [e]; exact List.suffix_cons _ _
  | oracle o =>
    simp only [Model.answer, Pg.map_eq, call_bind, fixed_ask, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; exact List.suffix_rfl
  | corrupt i =>
    have : ¬ ((voteModel code π).corruptible c.log i ∧ ¬ c.log.Corrupt i) := fun h => h.1
    simp only [Model.answer, if_neg this, Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; exact List.suffix_rfl
  | ideal _ x => exact x.elim
/-- An event stays in the log while the network runs. -/
theorem serve_grows (hD : DetVerifier Γ) {α : Type} (p : Prog (Move (votes code π)) Move.Reply α) {c : Config (votes code π)}
    (I : VoteInv g code π pub sk C c) {e : Event (votes code π)} (he : e ∈ c.log.events) :
    ∀ y ∈ (fixed g (p.serve (voteModel code π).answer c)).support, e ∈ y.2.log.events := by
  have := serve_keeps g _ (fun c' => VoteInv g code π pub sk C c' ∧ e ∈ c'.log.events)
    (fun x s hs y hy => ⟨answer_inv hD x s hs.1 y hy, (answer_grows hD hs.1 x y hy).subset hs.2⟩) p c ⟨I, he⟩
  exact fun y hy => (this y hy).2

/-- The network carries an honest signer's vote, which is valid except with the signer's chance to fail. -/
theorem carry_bnd (hD : DetVerifier Γ) (hd : Drivable C r) {c : Config (votes code π)} (I : VoteInv g code π pub sk C c)
    {D E : Finset (Fin N)} (G : Going g pub r D E c.log.events) {j : Fin N} (hj : j ∈ r.signers \ C) (hjD : j ∉ D) :
    Bnd (fixed g ((carry code π r j).serve (voteModel code π).answer c))
      (fun y => VoteInv g code π pub sk C y.2 ∧ Going g pub r (insert j D) (insert j E) y.2.log.events)
      (failKey Γ g (code (ballotOf r)) (pub j, sk j)) := by
  have hj' := mem_sdiff.1 hj
  have m₁ : May code π pub c.log.events j (r.aux.2 + 1) (.inl (.sign r)) := by
    refine ⟨fun h => hj'.2 ((I.bad j).1 h), ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩, fun _ t ht => ?_⟩
    rcases G.only _ _ _ ht with ⟨-, e⟩ | ⟨-, e⟩
    · omega
    · exact hjD e
  have ev : Bnd (fixed g ((carry code π r j).serve (voteModel code π).answer c))
      (fun y => ∃ s, Valid g code pub (j, ballotOf r, s) ∧
        Event.step j (r.aux.2 + 1) (.inl (.sign r)) (some (r.aux, j, ballotOf r, s)) [.release ()] ∈ y.2.log.events)
      (failKey Γ g (code (ballotOf r)) (pub j, sk j)) := by
    rw [carry, Pg.serve_bind, Pg.serve_call, fixed_bind]
    refine Bnd.then (sign_answer_bnd hD I m₁ hj'.1 hd.1) fun y₁ h₁ ⟨s, hv, he⟩ y hy => ⟨s, hv, ?_⟩
    exact serve_grows hD _ (answer_inv hD _ c I y₁ h₁) he y hy
  refine ev.mono (fun y hy ⟨s, hv, he⟩ => ?_) le_rfl
  obtain ⟨I', -, G'⟩ := carry_go hD hd I G hj hjD hy
  exact ⟨I', G' s hv he⟩

/-- The network carries the votes of the honest signers in `L`. -/
theorem carryAll_bnd (hD : DetVerifier Γ) (hd : Drivable C r) (L : List (Fin N)) (hL : L.Nodup) (hs : ∀ j ∈ L, j ∈ r.signers \ C)
    {c : Config (votes code π)} (I : VoteInv g code π pub sk C c) {D E : Finset (Fin N)} (G : Going g pub r D E c.log.events)
    (hD' : ∀ j ∈ L, j ∉ D) :
    Bnd (fixed g ((carryAll code π r L).serve (voteModel code π).answer c))
      (fun y => VoteInv g code π pub sk C y.2 ∧ Going g pub r (D ∪ L.toFinset) (E ∪ L.toFinset) y.2.log.events)
      (L.map fun j => failKey Γ g (code (ballotOf r)) (pub j, sk j)).sum := by
  induction L generalizing c D E with
  | nil =>
    simp only [carryAll, Pg.serve_pure, fixed_ret, List.map_nil, List.sum_nil]
    exact bnd_of_support fun y hy => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨I, by simpa using G⟩
  | cons j L ih =>
    rw [carryAll, Pg.serve_bind, fixed_bind, List.map_cons, List.sum_cons]
    rw [List.nodup_cons] at hL
    refine (carry_bnd hD hd I G (hs j List.mem_cons_self) (hD' j List.mem_cons_self)).bind fun y₁ _ ⟨I₁, G₁⟩ => ?_
    refine (ih hL.2 (fun i hi => hs i (List.mem_cons_of_mem _ hi)) I₁ G₁ (fun i hi h => by
      rcases mem_insert.1 h with rfl | h
      · exact hL.1 hi
      · exact hD' i (List.mem_cons_of_mem _ hi) h)).mono (fun y _ ⟨a, b⟩ => ⟨a, ?_⟩) le_rfl
    have e1 : D ∪ (j :: L).toFinset = insert j D ∪ L.toFinset := by ext; simp
    have e2 : E ∪ (j :: L).toFinset = insert j E ∪ L.toFinset := by ext; simp
    rw [e1, e2]; exact b

/-- The network casts and delivers the vote of the corrupt signer `j`, which is valid except with the signer's chance to
fail. -/
theorem cast_bnd (hD : DetVerifier Γ) (hd : Drivable C r) {st : Fin N → Option (Desk N Γ)}
    (hst : ∀ i ∈ C, ∃ d : Desk N Γ, st i = some d ∧ d.sk = sk i) {c : Config (votes code π)}
    (I : VoteInv g code π pub sk C c) {D E : Finset (Fin N)} (G : Going g pub r D E c.log.events) {j : Fin N} (hj : j ∈ C) :
    Bnd (fixed g ((cast code π r st j).serve (voteModel code π).answer c))
      (fun y => VoteInv g code π pub sk C y.2 ∧ Going g pub r D (insert j E) y.2.log.events)
      (failKey Γ g (code (ballotOf r)) (pub j, sk j)) := by
  obtain ⟨d, e, hsk⟩ := hst j hj
  simp only [cast, e]
  rw [Pg.serve_bind, serve_oracles, Pg.bind_map, fixed_bind, hsk]
  refine Bnd.then (sign_bnd hD (code (ballotOf r)) (pub j, sk j)) fun s _ ⟨s', hs, hv⟩ y hy => ?_
  subst hs
  exact cast_rest hD hd I G hj hv hy

/-- The network casts and delivers the votes of the corrupt signers in `L`. -/
theorem castAll_bnd (hD : DetVerifier Γ) (hd : Drivable C r) {st : Fin N → Option (Desk N Γ)}
    (hst : ∀ i ∈ C, ∃ d : Desk N Γ, st i = some d ∧ d.sk = sk i) (L : List (Fin N)) (hs : ∀ j ∈ L, j ∈ C)
    {c : Config (votes code π)} (I : VoteInv g code π pub sk C c) {D E : Finset (Fin N)} (G : Going g pub r D E c.log.events) :
    Bnd (fixed g ((castAll code π r st L).serve (voteModel code π).answer c))
      (fun y => VoteInv g code π pub sk C y.2 ∧ Going g pub r D (E ∪ L.toFinset) y.2.log.events)
      (L.map fun j => failKey Γ g (code (ballotOf r)) (pub j, sk j)).sum := by
  induction L generalizing c E with
  | nil =>
    simp only [castAll, Pg.serve_pure, fixed_ret, List.map_nil, List.sum_nil]
    exact bnd_of_support fun y hy => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨I, by simpa using G⟩
  | cons j L ih =>
    rw [castAll, Pg.serve_bind, fixed_bind, List.map_cons, List.sum_cons]
    refine (cast_bnd hD hd hst I G (hs j List.mem_cons_self)).bind fun y₁ _ ⟨I₁, G₁⟩ => ?_
    refine (ih (fun i hi => hs i (List.mem_cons_of_mem _ hi)) I₁ G₁).mono (fun y _ ⟨a, b⟩ => ⟨a, ?_⟩) le_rfl
    have e : E ∪ (j :: L).toFinset = insert j E ∪ L.toFinset := by ext; simp
    rw [e]; exact b

/-- The log at the start, from the keys of the set-up. -/
theorem start_inv (ks : Fin N → Γ.PK × Γ.SK) (hks : ks ∈ (fixed g (each N fun _ => Γ.keygen)).support) :
    VoteInv g code π (fun i => (ks i).1) (fun i => (ks i).2) C
      ⟨⟨fun i => (ks i).1, C.toList.map .corrupt⟩,
        fun i => (⟨fun j => (ks j).1, (ks i).2, fun _ => none, fun _ _ _ => none⟩ : Desk N Γ), ()⟩ := by
  have key : ∀ l : List (Fin N), Tr g code π (fun i => (ks i).1) (fun i => (ks i).2) (l.map (Event.corrupt (S := votes code π))) ∧
      ∀ i, deskOf g code π (fun i => (ks i).1) (fun i => (ks i).2) i (l.map (Event.corrupt (S := votes code π))) =
        ⟨fun j => (ks j).1, (ks i).2, fun _ => none, fun _ _ _ => none⟩ := by
    intro l; induction l with
    | nil => exact ⟨.nil, fun _ => rfl⟩
    | cons a l ih => exact ⟨.corrupt a ih.1, ih.2⟩
  exact ⟨mem_support_each g _ ks hks, rfl, fun i => ((key _).2 i).symm, (key _).1, fun i => by simp [Log.Corrupt]⟩

/-- The play of a network: the keys from the set-up, then the network. -/
theorem play_fixed {α : Type} (A : Adversary (votes code π) α) :
    fixed g ((voteModel code π).play C A) = (fixed g (each N fun _ => Γ.keygen)).bind fun ks =>
      fixed g ((A ((fun i => (ks i).1), fun i => if i ∈ C then
          some (⟨fun j => (ks j).1, (ks i).2, fun _ => none, fun _ _ _ => none⟩ : Desk N Γ) else none)).serve
        (voteModel code π).answer ⟨⟨fun i => (ks i).1, C.toList.map .corrupt⟩,
          fun i => (⟨fun j => (ks j).1, (ks i).2, fun _ => none, fun _ _ _ => none⟩ : Desk N Γ), ()⟩) := by
  simp only [Model.play]
  rw [fixed_bind, Pg.map_eq, fixed_bind, PMF.bind_bind]
  simp only [fixed_ret, PMF.pure_bind]

/-- Both networks end at the first tick with the votes of the honest signers and of `L` delivered, except with the
chance that one of their signers fails, averaged over the keys. -/
theorem drive_bnd (hD : DetVerifier Γ) (hd : Drivable C r) {L : List (Fin N)} (hLC : ∀ j ∈ L, j ∈ C) :
    Bnd (fixed g ((voteModel code π).play C (drive code π C r L)))
      (fun y => y.1 = (⟨r.share, r.aux.1, r.aux.2⟩, r) ∧ ∃ pub sk o n u, VoteInv g code π pub sk C y.2 ∧
        y.2.log = ⟨pub, .step r.aux.1 r.aux.2 (.inr none) o n :: u⟩ ∧
        Going g pub r (r.signers \ C) ((r.signers \ C) ∪ L.toFinset) u)
      (∑' ks, fixed g (each N fun _ => Γ.keygen) ks *
        (((r.signers \ C).toList ++ L).map fun j => failKey Γ g (code (ballotOf r)) (ks j)).sum) := by
  rw [play_fixed]
  refine Bnd.bind_mean fun ks hks => ?_
  have I := start_inv (code := code) (π := π) (C := C) ks hks
  have hst : ∀ i ∈ C, ∃ d : Desk N Γ, (if i ∈ C then
      some (⟨fun j => (ks j).1, (ks i).2, fun _ => none, fun _ _ _ => none⟩ : Desk N Γ) else none) = some d ∧
      d.sk = (ks i).2 := fun i hi => ⟨_, if_pos hi, rfl⟩
  rw [drive, Pg.serve_bind, Pg.serve_call, fixed_bind]
  rw [show (((r.signers \ C).toList ++ L).map fun j => failKey Γ g (code (ballotOf r)) (ks j)).sum =
    0 + (((r.signers \ C).toList.map fun j => failKey Γ g (code (ballotOf r)) (ks j)).sum +
      ((L.map fun j => failKey Γ g (code (ballotOf r)) (ks j)).sum + 0)) by simp [List.map_append, List.sum_append]]
  refine (bnd_of_support (P := fun y₁ => VoteInv g code π (fun i => (ks i).1) (fun i => (ks i).2) C y₁.2 ∧
    Going g (fun i => (ks i).1) r ∅ ∅ y₁.2.log.events) fun y₁ h₁ => coord_go hD hd I rfl h₁).bind fun y₁ _ ⟨I₁, G₁⟩ => ?_
  rw [Pg.serve_bind, fixed_bind]
  refine (carryAll_bnd hD hd _ (nodup_toList _) (fun j hj => mem_toList.1 hj) I₁ G₁ (by simp)).bind
    fun y₀ _ ⟨I₀, G₀⟩ => ?_
  simp only [empty_union, toList_toFinset] at G₀
  rw [Pg.serve_bind, fixed_bind]
  refine (castAll_bnd hD hd hst L hLC I₀ G₀).bind fun y₂ _ ⟨I₂, G₂⟩ => ?_
  rw [Pg.serve_bind, Pg.serve_call, fixed_bind]
  refine bnd_of_support fun y hy => ?_
  rw [PMF.mem_support_bind_iff] at hy
  obtain ⟨y₃, h₃, hy⟩ := hy
  obtain ⟨o', n', I₃, l₃⟩ := tick_go hD hd I₂ G₂ h₃
  simp only [Pg.serve_pure, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
  subst hy
  exact ⟨rfl, _, _, o', n', _, I₃, l₃, G₂⟩

/-- The chance of a proposition and the chance of its negation add up to 1. -/
theorem prop_split (μ : PMF Prop) : μ True + μ.toOuterMeasure {b | ¬ b} = 1 := by
  have e : {b : Prop | ¬ b} = {False} := by
    ext b; show ¬ b ↔ b = False
    exact ⟨fun h => propext ⟨fun x => (h x).elim, False.elim⟩, fun h => h ▸ id⟩
  rw [e, PMF.toOuterMeasure_apply_singleton]
  have cover : μ.support ⊆ ({True, False} : Finset Prop) := fun b _ => by
    by_cases hb : b
    · simp [eq_true hb]
    · simp [eq_false hb]
  have t := (PMF.toOuterMeasure_apply_eq_one_iff μ _).2 cover
  rw [PMF.toOuterMeasure_apply_finset] at t
  rwa [Finset.sum_pair (by simp)] at t

/-- On average over the keys, a signer fails with chance at most `δ`. -/
theorem mean_fail {m : Bytes} {δ : ℝ} (h : SignsExcept Γ g m δ) :
    ∑' k, fixed g Γ.keygen k * failKey Γ g m k ≤ ENNReal.ofReal δ := by
  unfold SignsExcept at h
  have e : ∑' k, fixed g Γ.keygen k * failKey Γ g m k =
      (fixed g (Γ.keygen >>= fun k => Γ.sign k.2 m >>= verifyOpt Γ k m)).toOuterMeasure {b | ¬ b} := by
    rw [fixed_bind, PMF.toOuterMeasure_bind_apply]; rfl
  rw [e]
  set μ := fixed g (Γ.keygen >>= fun k => Γ.sign k.2 m >>= verifyOpt Γ k m)
  have sp := prop_split μ
  have hne : μ.toOuterMeasure {b | ¬ b} ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (sp ▸ le_add_self)
  rw [← ENNReal.ofReal_toReal hne]
  refine ENNReal.ofReal_le_ofReal ?_
  have := congrArg ENNReal.toReal sp
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) hne, ENNReal.toReal_one] at this
  linarith

theorem tsum_list_sum_mul {α : Type} (p : α → ℝ≥0∞) (L : List (Fin N)) (φ : Fin N → α → ℝ≥0∞) :
    ∑' a, p a * (L.map fun j => φ j a).sum = (L.map fun j => ∑' a, p a * φ j a).sum := by
  induction L with
  | nil => simp
  | cons j L ih => simp only [List.map_cons, List.sum_cons, mul_add]; rw [ENNReal.tsum_add, ih]

/-- At fixed oracles a network fails to reach a signature at most with the signer's chance to fail, averaged over keys,
once for each honest signer and each signer in `L`. -/
theorem drive_game_bnd (hD : DetVerifier Γ) (hd : Drivable C r) {L : List (Fin N)} (hLC : ∀ j ∈ L, j ∈ C)
    (hT : r.share.key.1 ≤ #{c ∈ r.signers | c ∉ C ∨ c ∈ L}) :
    Bnd (fixed g ((voteModel (Γ := Γ) code fair).game C (voteModel code fair).delivered (drive code fair C r L)))
      (fun b => b) (((r.signers \ C).toList ++ L).length * ∑' k, fixed g Γ.keygen k * failKey Γ g (code (ballotOf r)) k) := by
  set K := ((r.signers \ C).toList ++ L)
  rw [Model.game, fixed_bind]
  refine (Bnd.then (drive_bnd hD hd hLC) fun y _ ⟨e, pub, sk, o, n, u, I, el, G⟩ b hb => ?_).mono
    (fun _ _ h => h) ?_
  swap
  · obtain ⟨a, ⟨lg, st, sh⟩⟩ := y
    obtain rfl : a = _ := e
    obtain rfl : lg = _ := el
    simp only [Model.delivered] at hb
    rw [mem_support_fixed_bind] at hb
    obtain ⟨s, hs, hb⟩ := hb
    simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
    rw [hb]
    refine ⟨network_live calm_fair hd I.tr G I.bad (.inl rfl),
      fair_signed I.tr _ G.started hd.1 (hT.trans (card_le_card fun c hc => ?_)) s hs⟩
    rw [mem_filter] at hc ⊢
    refine ⟨hc.1, ?_⟩
    have hcE : c ∈ (r.signers \ C) ∪ L.toFinset := by
      rcases hc.2 with h | h
      · exact mem_union_left _ (mem_sdiff.2 ⟨hc.1, h⟩)
      · exact mem_union_right _ (List.mem_toFinset.2 h)
    obtain ⟨s', a, b⟩ := G.cast c hcE
    exact votes_kept _ _ _ c s' a b
  · rw [tsum_list_sum_mul (fixed g (each N fun _ => Γ.keygen)) K fun j ks => failKey Γ g (code (ballotOf r)) (ks j)]
    refine le_of_eq ?_
    have e : ∀ j, ∑' ks, fixed g (each N fun _ => Γ.keygen) ks * failKey Γ g (code (ballotOf r)) (ks j) =
        ∑' k, fixed g Γ.keygen k * failKey Γ g (code (ballotOf r)) k :=
      fun j => mean_each g _ j fun k => failKey Γ g (code (ballotOf r)) k
    simp only [e, List.map_const', List.sum_replicate, nsmul_eq_mul]

theorem signsExcept_nonneg {m : Bytes} {δ : ℝ} (h : SignsExcept Γ g m δ) : 0 ≤ δ := by
  unfold SignsExcept at h
  have := ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (fixed g (Γ.keygen >>= fun k =>
    Γ.sign k.2 m >>= verifyOpt Γ k m)) True)
  rw [ENNReal.toReal_one] at this
  linarith

/-- Both networks reach a signature, except with chance `δ` for each signer that casts a vote. -/
theorem drive_reaches (hD : DetVerifier Γ) {δ : ℝ} (hδ : SignsExcept Γ g (code (ballotOf r)) δ) (hd : Drivable C r)
    {L : List (Fin N)} (hLC : ∀ j ∈ L, j ∈ C)
    (hT : r.share.key.1 ≤ #{c ∈ r.signers | c ∉ C ∨ c ∈ L}) :
    (voteModel (Γ := Γ) code fair).Reaches (.fixed g) C (drive code fair C r L) (((r.signers \ C).toList ++ L).length * δ) := by
  have δ0 := signsExcept_nonneg hδ
  set K := ((r.signers \ C).toList ++ L)
  have hb : Bnd (fixed g ((voteModel (Γ := Γ) code fair).game C (voteModel code fair).delivered (drive code fair C r L)))
      (fun b => b) (K.length * ENNReal.ofReal δ) :=
    (drive_game_bnd hD hd hLC hT).mono (fun _ _ h => h) (by gcongr; exact mean_fail hδ)
  have := hb.true_ge
  unfold Model.Reaches Model.adv
  rw [Env.Pr_fixed]
  have fin : (K.length : ℝ≥0∞) * ENNReal.ofReal δ ≠ ⊤ := ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have t1 := ENNReal.le_toReal_sub (a := 1) fin
  have t2 : (1 - (K.length : ℝ≥0∞) * ENNReal.ofReal δ).toReal ≤ ((fixed g _) True).toReal :=
    ENNReal.toReal_mono (PMF.apply_ne_top _ _) this
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal δ0, ENNReal.toReal_natCast, ENNReal.toReal_one] at t1
  linarith

theorem votes_reach : VotesReach := by
  intro Q R N Γ code g C r δ hD hδ hd
  have δ0 := signsExcept_nonneg hδ
  have mono : ∀ {A : Adversary (votes code fair) _} {a b : ℝ}, a ≤ b →
      (voteModel (Γ := Γ) code fair).Reaches (.fixed g) C A a → (voteModel (Γ := Γ) code fair).Reaches (.fixed g) C A b :=
    fun hab h => le_trans (by linarith) h
  refine ⟨?_, fun hT => ?_⟩
  · rw [helping_eq]
    refine mono ?_ (drive_reaches hD hδ hd (fun j hj => (mem_inter.1 (mem_toList.1 hj)).2)
      (hd.2.1.trans (card_le_card fun c hc => ?_)))
    · rw [List.length_append, length_toList, length_toList, card_sdiff_add_card_inter]
    · refine mem_filter.2 ⟨hc, ?_⟩
      by_cases h : c ∈ C
      · exact .inr (mem_toList.2 (mem_inter.2 ⟨hc, h⟩))
      · exact .inl h
  · rw [network_eq]
    refine mono ?_ (drive_reaches hD hδ hd (by simp) (hT.trans (card_le_card fun c hc =>
      mem_filter.2 ⟨(mem_sdiff.1 hc).1, .inl (mem_sdiff.1 hc).2⟩)))
    rw [List.append_nil, length_toList]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sdiff_subset) δ0

/-- A proposition that holds with chance at most `ε`. -/
theorem Bnd.true_le {μ : PMF Prop} {ε : ℝ≥0∞} (h : Bnd μ (fun b => ¬ b) ε) : μ True ≤ ε := by
  unfold Bnd at h
  have e : {b : Prop | ¬ ¬ b} = {True} := by
    ext b; show ¬ ¬ b ↔ b = True
    exact ⟨fun h => propext ⟨fun _ => trivial, fun _ => Classical.not_not.1 h⟩, fun h => h ▸ fun n => n trivial⟩
  rwa [e, PMF.toOuterMeasure_apply_singleton] at h

theorem failKey_le {k : Γ.PK × Γ.SK} {m : Bytes} {δ : ℝ}
    (h : 1 - δ ≤ (fixed g (Γ.sign k.2 m >>= verifyOpt Γ k m) True).toReal) : failKey Γ g m k ≤ ENNReal.ofReal δ := by
  unfold failKey
  set μ := fixed g (Γ.sign k.2 m >>= verifyOpt Γ k m)
  have sp := prop_split μ
  have hne : μ.toOuterMeasure {b | ¬ b} ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (sp ▸ le_add_self)
  rw [← ENNReal.ofReal_toReal hne]
  refine ENNReal.ofReal_le_ofReal ?_
  have := congrArg ENNReal.toReal sp
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) hne, ENNReal.toReal_one] at this
  linarith

theorem noDraw_seq {α β : Type} {p : Prog Q R α} {f : α → Prog Q R β} (hp : NoDraw p)
    (hf : ∀ x, NoDraw (f x)) : NoDraw (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw p k ih => exact hp.elim
  | ask x k ih => exact fun v => ih v (hp v)

/-- ML-DSA-65's verifier, with the hash as a random oracle, draws nothing. So the two controls on coordinators apply to it at
each fixed hash function; the claim of liveness also needs the signer's chance to fail at that hash function. -/
theorem mldsa_plain (full : Bool) (χ : PMF Pair) (L ω : ℕ) : DetVerifier (World.rom.mldsa full χ L ω) := by
  intro pk m s
  show NoDraw (accepts World.rom.hash ω (.of pk.1 pk.2) m s)
  unfold accepts verify recompute digest
  refine noDraw_seq (noDraw_seq (noDraw_seq (noDraw_seq (fun _ => trivial) fun _ => noDraw_seq (fun _ => trivial)
    fun _ => trivial) fun _ => noDraw_seq (fun _ => trivial) fun _ => trivial) fun _ => noDraw_seq (fun _ => trivial)
    fun _ => trivial) fun _ => trivial

theorem map_not_true (μ : PMF Prop) : (μ.map fun b => ¬ b) True = μ.toOuterMeasure {b | ¬ b} := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 1
  ext b
  show (¬ b) = True ↔ ¬ b
  exact ⟨fun h => h ▸ trivial, fun h => eq_true h⟩

/-- In any environment the chance of a negation is one less the chance of the proposition. -/
theorem pr_not (E : Env Q R) (p : Prog Q R Prop) : E.Pr ((fun b => ¬ b) <$> p) = 1 - E.Pr p := by
  unfold Env.Pr
  rw [Env.law_map E, map_not_true]
  have sp := prop_split (E.law p)
  have hne : (E.law p).toOuterMeasure {b | ¬ b} ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (sp ▸ le_add_self)
  have := congrArg ENNReal.toReal sp
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) hne, ENNReal.toReal_one] at this
  linarith

/-- At each fixed function, the chance that a network fails is at most the signer's chance to fail, once for each
signer that casts a vote. -/
theorem drive_fail (hD : DetVerifier Γ) (hd : Drivable C r) {L : List (Fin N)} (hLC : ∀ j ∈ L, j ∈ C)
    (hT : r.share.key.1 ≤ #{c ∈ r.signers | c ∉ C ∨ c ∈ L}) (g : (x : Q) → R x) :
    (Env.fixed g).Pr ((fun b => ¬ b) <$>
      (voteModel (Γ := Γ) code fair).game C (voteModel code fair).delivered (drive code fair C r L)) ≤
    ∑ _j ∈ Finset.range ((r.signers \ C).toList ++ L).length, (Env.fixed g).Pr ((fun b => ¬ b) <$>
      (Γ.keygen >>= fun k => Γ.sign k.2 (code (ballotOf r)) >>= verifyOpt Γ k (code (ballotOf r)))) := by
  have hb := drive_game_bnd (g := g) (code := code) hD hd hLC hT
  unfold Bnd at hb
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Env.Pr_fixed, Env.Pr_fixed, fixed_map, fixed_map,
    map_not_true, map_not_true]
  have e : ∑' k, fixed g Γ.keygen k * failKey Γ g (code (ballotOf r)) k =
      (fixed g (Γ.keygen >>= fun k => Γ.sign k.2 (code (ballotOf r)) >>= verifyOpt Γ k (code (ballotOf r)))).toOuterMeasure
        {b | ¬ b} := by
    rw [fixed_bind, PMF.toOuterMeasure_bind_apply]; rfl
  rw [e] at hb
  have fin : ((fixed g (Γ.keygen >>= fun k => Γ.sign k.2 (code (ballotOf r)) >>=
      verifyOpt Γ k (code (ballotOf r)))).toOuterMeasure {b | ¬ b}) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (bnd_le_one _ _)
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) fin) hb
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this

/-- In the random oracle model, both networks reach a signature except with the averaged chance to fail, once for each
signer that casts a vote. -/
theorem drive_reaches_random [∀ z, Countable (R z)] (ν : (z : Q) → PMF (R z)) (hD : DetVerifier Γ) {δ : ℝ}
    (hδ : 1 - δ ≤ (Env.random ν).Pr (Γ.keygen >>= fun k => Γ.sign k.2 (code (ballotOf r)) >>= verifyOpt Γ k (code (ballotOf r))))
    (hd : Drivable C r) {L : List (Fin N)} (hLC : ∀ j ∈ L, j ∈ C)
    (hT : r.share.key.1 ≤ #{c ∈ r.signers | c ∉ C ∨ c ∈ L}) :
    (voteModel (Γ := Γ) code fair).Reaches (.random ν) C (drive code fair C r L) (((r.signers \ C).toList ++ L).length * δ) := by
  have h := random_le_sum ν (Finset.range ((r.signers \ C).toList ++ L).length) _ _ (drive_fail (code := code) hD hd hLC hT)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pr_not, pr_not] at h
  unfold Model.Reaches Model.adv
  have := Env.pr_le_one (Env.random ν) (Γ.keygen >>= fun k => Γ.sign k.2 (code (ballotOf r)) >>=
    verifyOpt Γ k (code (ballotOf r)))
  have hK : (0 : ℝ) ≤ ((r.signers \ C).toList ++ L).length := Nat.cast_nonneg _
  nlinarith

theorem votes_reach_random : VotesReachRandom := by
  intro Q R _ N Γ code ν C r δ hD hδ hd
  unfold SignsExceptIn at hδ
  have δ0 : 0 ≤ δ := by
    have := Env.pr_le_one (Env.random ν) (Γ.keygen >>= fun k => Γ.sign k.2 (code (ballotOf r)) >>=
      verifyOpt Γ k (code (ballotOf r)))
    linarith
  have mono : ∀ {A : Adversary (votes code fair) _} {a b : ℝ}, a ≤ b →
      (voteModel (Γ := Γ) code fair).Reaches (.random ν) C A a → (voteModel (Γ := Γ) code fair).Reaches (.random ν) C A b :=
    fun hab h => le_trans (by linarith) h
  refine ⟨?_, fun hT => ?_⟩
  · rw [helping_eq]
    refine mono ?_ (drive_reaches_random ν hD hδ hd (fun j hj => (mem_inter.1 (mem_toList.1 hj)).2)
      (hd.2.1.trans (card_le_card fun c hc => ?_)))
    · rw [List.length_append, length_toList, length_toList, card_sdiff_add_card_inter]
    · refine mem_filter.2 ⟨hc, ?_⟩
      by_cases h : c ∈ C
      · exact .inr (mem_toList.2 (mem_inter.2 ⟨hc, h⟩))
      · exact .inl h
  · rw [network_eq]
    refine mono ?_ (drive_reaches_random ν hD hδ hd (by simp) (hT.trans (card_le_card fun c hc =>
      mem_filter.2 ⟨(mem_sdiff.1 hc).1, .inl (mem_sdiff.1 hc).2⟩)))
    rw [List.append_nil, length_toList]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sdiff_subset) δ0

theorem votes_explain : VotesExplain := by
  intro Q R N Γ code C hD M W
  have fx : ∀ g A, M.adv (.fixed g) C (M.unexplained W 1) A = 0 := fun g A =>
    adv_zero hD C _ A fun pub sk a c I => unexplained_leaf pub sk a c I
  refine ⟨fx, fun hc ν A => le_antisymm ?_ (Env.pr_nonneg _ _)⟩
  exact Finset.sum_empty (M := ℝ) ▸ random_le_sum ν (∅ : Finset Unit) (M.game C (M.unexplained W 1) A) (fun _ => pure True) fun g => by
    rw [Finset.sum_empty]; exact (fx g A).le
end Common.Threshold.Witness
