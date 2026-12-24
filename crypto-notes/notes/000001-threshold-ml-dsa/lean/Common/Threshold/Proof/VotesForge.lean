import Common.Threshold.Proof.VotesForgeStep
import Common.Threshold.Proof.ListMain
import Common.Threshold.Proof.AverageFrom
import Common.Threshold.Proof.Simulate
/-! # Proof that the votes meet level 1: the reduction's run beside the real game -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common

variable {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} {code : Ballot N → Bytes} {π : Policy N Γ}

/-- A map of states that the hosts respect at fixed oracles carries a run under one host to a run under the other. -/
theorem fixed_serve_simulate {Q' α σ σ' : Type} {R' : Q' → Type} (g : (x : Q) → R x)
    (H₁ : (x : Q') → σ → Prog Q R (R' x × σ)) (H₂ : (x : Q') → σ' → Prog Q R (R' x × σ')) (ψ : σ' → σ)
    (hψ : ∀ x s, fixed g (H₁ x (ψ s)) = (fixed g (H₂ x s)).map fun r => (r.1, ψ r.2)) (p : Prog Q' R' α) (s : σ') :
    fixed g (p.serve H₁ (ψ s)) = (fixed g (p.serve H₂ s)).map fun r => (r.1, ψ r.2) := by
  induction p generalizing s with
  | ret a => simp [Prog.serve, PMF.pure_map]
  | draw p f ih => simp only [Prog.serve, fixed_draw, ih, PMF.map_bind]
  | ask x f ih =>
    simp only [Prog.serve, fixed_bind', hψ, PMF.map_bind, PMF.bind_map]
    exact congrArg _ (funext fun r => ih r.1 r.2)

section Sim
variable (M : Model (votes code π)) (j : Fin N) (sk : Γ.SK)

/-- The real configuration that a configuration of the reduction stands for: party `j` holds the challenge's secret key. -/
def withKey (c : Config (votes code π)) : Config (votes code π) :=
  ⟨c.log, fun i => if i = j then { c.state i with sk := sk } else c.state i, ()⟩
/-- The reduction's answer to a move, with its calls answered by the signing oracle. -/
def forgeHost (x : Move (votes code π)) (t : Config (votes code π) × List (Bytes × Option Γ.Sig)) :
    Prog Q R (Move.Reply x × (Config (votes code π) × List (Bytes × Option Γ.Sig))) :=
  (fun r => (r.1.1, (r.1.2, r.2))) <$> (answerAt M j x t.1).serve (Γ.oracle sk) t.2

theorem beside_serve {α : Type} (p : Prog Q R α) (L : List (Bytes × Option Γ.Sig)) :
    (beside p).serve (Γ.oracle sk) L = (fun a => (a, L)) <$> p := up_serve sk p L

/-- A step that does not sign does not read the secret key. -/
theorem act_key (i : Fin N) (run : ℕ) (x) (d : Desk N Γ) (hx : ∀ r, x = .inl (.sign r) → ¬ (i ∈ r.signers ∧ Sound r)) :
    act code π i run x { d with sk := sk } = (fun y => (y.1, { y.2 with sk := sk })) <$> act code π i run x d := by
  rcases x with t | v
  · cases t with
    | sign r => simp only [act, if_neg (hx r rfl)]; rfl
    | _ => rfl
  · cases v with
    | none => rfl
    | some v =>
      simp only [act]
      rw [Pg.map_map]
      congr 1
      funext ok
      by_cases e : ok
      · simp only [if_pos e, Function.comp_apply]; rfl
      · simp only [if_neg e, Function.comp_apply]; rfl

/-- Each answer of the reduction is an answer of the game with the oracle's log unchanged, or a signature of party `j`. -/
theorem forgeHost_cases (x : Move (votes code π)) (c : Config (votes code π)) (L : List (Bytes × Option Γ.Sig)) :
    (forgeHost M j sk x (c, L) = (fun r => (r.1, (r.2, L))) <$> M.answer x c ∧
      ∀ run r, x = .step j run (.inl (.sign r)) → j ∈ r.signers → Sound r → ¬ Runs M c j run (.inl (.sign r))) ∨
    ∃ run r, j ∈ r.signers ∧ Sound r ∧ Runs M c j run (.inl (.sign r)) ∧ ∃ e : x = .step j run (.inl (.sign r)),
      e ▸ forgeHost M j sk x (c, L) = (fun s => (some (s.map fun s => (r.aux, j, ballotOf r, s), [.release ()]),
          ({ c with log := c.log.add (.step j run (.inl (.sign r)) (s.map fun s => (r.aux, j, ballotOf r, s)) [.release ()]) },
            (code (ballotOf r), s) :: L))) <$> Γ.sign sk (code (ballotOf r)) := by
  rcases answerAt_cases M j x c with ⟨e, h⟩ | ⟨run, r, h1, h2, h3, rfl, e⟩
  · refine .inl ⟨?_, h⟩
    rw [forgeHost, e, beside_serve, Pg.map_map]; rfl
  · refine .inr ⟨run, r, h1, h2, h3, rfl, ?_⟩
    show forgeHost M j sk _ (c, L) = _
    rw [forgeHost, show answerAt M j _ c = _ from e, Pg.serve_map, Pg.serve_call, Pg.map_map]
    show _ <$> ((fun s => (s, (code (ballotOf r), s) :: L)) <$> Γ.sign sk (code (ballotOf r))) = _
    rw [Pg.map_map]; rfl

/-- At fixed oracles and under static corruption, a move of the real game is the reduction's answer, read with the key. -/
theorem forge_sim (hM : ∀ w i, ¬ M.corruptible w i) (g : (x : Q) → R x) (x : Move (votes code π))
    (t : Config (votes code π) × List (Bytes × Option Γ.Sig)) :
    fixed g (M.answer x (withKey j sk t.1)) = (fixed g (forgeHost M j sk x t)).map fun r => (r.1, withKey j sk r.2.1) := by
  obtain ⟨c, L⟩ := t
  rw [← fixed_map]
  rcases forgeHost_cases M j sk x c L with ⟨e, h⟩ | ⟨run, r, h1, h2, h3, rfl, e⟩
  · rw [e, Pg.map_map]
    cases x with
    | oracle o => rfl
    | corrupt i => simp only [Model.answer, hM, false_and, if_false]; rfl
    | ideal _ y => exact y.elim
    | step i run x =>
      by_cases hr : Runs M c i run x
      · rw [answer_act M (c := withKey j sk c) hr, answer_act M hr, Pg.map_bind]
        congr 2
        funext u
        rw [Pg.map_map]
        by_cases hi : i = j
        · subst hi
          rw [show (withKey i sk c).state i = { c.state i with sk := sk } from if_pos rfl,
            act_key sk i run x _ fun r e a => h run r (e ▸ rfl) a.1 a.2 (e ▸ hr), Pg.map_map]
          congr 1
          funext y
          simp only [Function.comp_apply, after, withKey]
          congr 2
          funext k
          by_cases hk : k = i <;> simp only [hk, if_true, if_false]
        · rw [show (withKey j sk c).state i = c.state i from if_neg hi]
          congr 1
          funext y
          simp only [Function.comp_apply, after, withKey]
          congr 2
          funext k
          by_cases hk : k = i
          · simp only [hk, hi, if_true, if_false]
          · simp only [hk, if_false]
      · rw [Model.answer_step_no _ (withKey j sk c) _ _ _ hr, Model.answer_step_no _ _ _ _ _ hr]; rfl
  · rw [show forgeHost M j sk _ (c, L) = _ from e, answer_act M (c := withKey j sk c) h3, sample_bind, fixed_draw,
      PMF.pure_bind, show (withKey j sk c).state j = { c.state j with sk := sk } from if_pos rfl]
    simp only [act, if_pos (And.intro h1 h2), Pg.map_map]
    congr 2
    funext s
    simp only [Function.comp_apply, after, withKey]
    congr 2
    funext k
    by_cases hk : k = j <;> simp only [hk, if_true, if_false]

/-- The public keys stay, and each entry of the signing oracle's log is a ballot for which party `j` released. -/
def AskedInv (p₀ : Fin N → Γ.PK) (t : Config (votes code π) × List (Bytes × Option Γ.Sig)) : Prop :=
  t.1.log.pub = p₀ ∧ ∀ p ∈ t.2, ∃ r run, p.1 = code (ballotOf r) ∧ Sound r ∧ t.1.log.Started j run (.sign r) ∧
    t.1.log.Noted j run (.release ())
theorem forge_inv (p₀ : Fin N → Γ.PK) (x : Move (votes code π)) (t : Config (votes code π) × List (Bytes × Option Γ.Sig))
    (I : AskedInv j p₀ t) : Leaves (fun r => AskedInv j p₀ r.2) (forgeHost M j sk x t) := by
  obtain ⟨c, L⟩ := t
  have keep : ∀ c' : Config (votes code π), c.log.events ⊆ c'.log.events → ∀ p ∈ L, ∃ r run, p.1 = code (ballotOf r) ∧
      Sound r ∧ c'.log.Started j run (.sign r) ∧ c'.log.Noted j run (.release ()) := by
    intro c' hc p hp
    obtain ⟨r, run, a, b, ⟨o, n, h1⟩, ⟨x, o', n', h2, h3⟩⟩ := I.2 p hp
    exact ⟨r, run, a, b, ⟨o, n, hc h1⟩, ⟨x, o', n', hc h2, h3⟩⟩
  rcases forgeHost_cases M j sk x c L with ⟨e, -⟩ | ⟨run, r, -, h2, -, rfl, e⟩
  · rw [e]
    exact leaves_map _ _ (leaves_mono _ (answer_adds M x c) fun y hy => ⟨hy.1.trans I.1, keep _ hy.2⟩)
  · rw [show forgeHost M j sk _ (c, L) = _ from e]
    refine leaves_map _ _ (leaves_all _ fun s => ⟨I.1, fun p hp => ?_⟩)
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨r, run, rfl, h2, ⟨_, _, List.mem_cons_self⟩, ⟨_, _, _, List.mem_cons_self, List.mem_cons_self⟩⟩
    · exact keep _ (List.subset_cons_self _ _) p hp
end Sim

variable [Nonempty Γ.Sig] (M : Model (votes code π)) (g : (x : Q) → R x) (C : Finset (Fin N))
  (A : Adversary (votes code π) (Forgery (VoteTypes N Γ))) (j : Fin N)

/-- The first state of a machine, and the first configuration, from the public keys `pub` and the drawn pairs `ks`. -/
def firstDesk (pub : Fin N → Γ.PK) (ks : Fin N → Γ.PK × Γ.SK) (i : Fin N) : Desk N Γ :=
  ⟨pub, (ks i).2, fun _ => none, fun _ _ _ => none⟩
variable (code π) in
def firstConfig (pub : Fin N → Γ.PK) (ks : Fin N → Γ.PK × Γ.SK) : Config (votes code π) :=
  ⟨⟨pub, C.toList.map .corrupt⟩, firstDesk pub ks, ()⟩
/-- The run of the reduction, from the challenge `k` and the drawn pairs `ks`. -/
def forgeRun (k : Γ.PK × Γ.SK) (ks : Fin N → Γ.PK × Γ.SK) :
    Prog Q R (Forgery (VoteTypes N Γ) × Config (votes code π) × List (Bytes × Option Γ.Sig)) :=
  let pub := update (fun i => (ks i).1) j k.1
  (A (pub, fun i => if i ∈ C then some (firstDesk pub ks i) else none)).serve (forgeHost M j k.2)
    (firstConfig code π C pub ks, [])
/-- What the reduction outputs on a forgery. -/
def voteOf (f : Forgery (VoteTypes N Γ)) : Bytes × Γ.Sig :=
  (code (f.origin.key, f.msg), (f.sig j).getD (Classical.arbitrary _))
/-- The reduction's run, with the real configuration that it stands for and the verdict of the game of EUF-CMA. -/
def forgeJoint : Prog Q R ((Forgery (VoteTypes N Γ) × Config (votes code π)) × Prop) := do
  let k ← Γ.keygen
  let ks ← each N fun _ => Γ.keygen
  let r ← forgeRun M C A j k ks
  let v ← Γ.verify k.1 (voteOf (code := code) j r.1).1 (voteOf (code := code) j r.1).2
  pure ((r.1, withKey j k.2 r.2.1), v ∧ (voteOf (code := code) j r.1).1 ∉ r.2.2.map Prod.fst)

theorem votesToEuf_serve (k : Γ.PK × Γ.SK) : (votesToEuf M C A j k.1).serve (Γ.oracle k.2) [] =
    each N (fun _ => Γ.keygen) >>= fun ks => forgeRun M C A j k ks >>= fun r =>
      Prog.ret (voteOf (code := code) j r.1, r.2.2) := by
  unfold votesToEuf
  rw [Pg.serve_bind, beside_serve, Pg.bind_map]
  refine congrArg (fun f => each N (fun _ => Γ.keygen) >>= f) (funext fun ks => ?_)
  dsimp only
  rw [Pg.serve_bind, Pg.serve_serve, Pg.bind_map]
  rfl
theorem euf_forgeJoint :
    Γ.euf (.fixed g) (votesToEuf M C A j) = ((fixed g (forgeJoint M C A j)).map Prod.snd True).toReal := by
  rw [SigScheme.euf, Env.Pr_fixed]
  congr 2
  simp only [votesToEuf_serve]
  rw [← fixed_map]
  congr 1
  unfold forgeJoint
  simp only [Pg.map_bind, Pg.bind_assoc, Pg.ret_bind]
  rfl

omit [Nonempty Γ.Sig] in
/-- At fixed oracles one of several independent draws may be drawn anew. -/
theorem fixed_each_update {α : Type} (p : Prog Q R α) :
    fixed g (each N fun _ => p) = (fixed g p).bind fun a => (fixed g (each N fun _ => p)).map (update · j a) := by
  have e : ∀ n, fixed g (each n fun _ => p) = each n fun _ => fixed g p := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [each, fixed_bind, ih]; rfl
  refine ext_mean fun f => ?_
  rw [e, mean_each_update _ j, mean_bind]
  simp only [mean_map]

/-- With party `j` honest, the real game is the first part of the joint run. -/
theorem play_forgeJoint (hM : ∀ w i, ¬ M.corruptible w i) (hj : j ∉ C) :
    fixed g (M.play C A) = (fixed g (forgeJoint M C A j)).map Prod.fst := by
  have e₁ : fixed g (M.play C A) = (fixed g (each N fun _ => Γ.keygen)).bind fun ks =>
      fixed g ((A ((fun i => (ks i).1), fun i => if i ∈ C then some (firstDesk (fun i => (ks i).1) ks i) else none)).serve
        M.answer (firstConfig code π C (fun i => (ks i).1) ks)) := by
    simp only [Model.play]
    rw [fixed_bind, Pg.map_eq, fixed_bind, PMF.bind_bind]
    simp only [fixed_ret, PMF.pure_bind]
    rfl
  have e₂ : (fixed g (forgeJoint M C A j)).map Prod.fst = (fixed g Γ.keygen).bind fun k =>
      (fixed g (each N fun _ => Γ.keygen)).bind fun ks =>
        (fixed g (forgeRun M C A j k ks)).map fun r => (r.1, withKey j k.2 r.2.1) := by
    unfold forgeJoint
    simp only [fixed_bind, PMF.map_bind, Pg.pure_eq, fixed_ret, PMF.pure_map, PMF.bind_const]
    rfl
  rw [e₁, e₂]
  conv_lhs => rw [fixed_each_update g j, PMF.bind_bind]
  refine congrArg _ (funext fun k => ?_)
  rw [PMF.bind_map]
  refine congrArg _ (funext fun ks => ?_)
  have ep : (fun i => (update ks j k i).1) = update (fun i => (ks i).1) j k.1 := by
    funext i; by_cases h : i = j
    · subst h; simp
    · simp [update_of_ne h]
  simp only [Function.comp_apply, ep]
  have ei : ∀ pub, (fun i => if i ∈ C then some (firstDesk pub (update ks j k) i) else none) =
      fun i => if i ∈ C then some (firstDesk pub ks i) else none := by
    intro pub; funext i
    split_ifs with h
    · rw [firstDesk, update_of_ne fun e : i = j => hj (e ▸ h)]; rfl
    · rfl
  have ec : ∀ pub, firstConfig code π C pub (update ks j k) = withKey j k.2 (firstConfig code π C pub ks) := by
    intro pub
    simp only [firstConfig, withKey]
    congr 1
    funext i
    by_cases h : i = j
    · subst h; simp [firstDesk]
    · simp [firstDesk, h]
  rw [ei, ec]
  exact fixed_serve_simulate g M.answer (forgeHost M j k.2) (fun t => withKey j k.2 t.1) (forge_sim M j k.2 hM g) _
    (firstConfig code π C _ ks, [])

variable (code π) in
/-- The forgery names the committee of its key, and carries a valid vote of party `j`, which never released for it. -/
def ForgesVote (x : Forgery (VoteTypes N Γ) × Config (votes code π)) : Prop :=
  x.1.origin.com = ⟨x.1.origin.key.1, x.1.origin.key.2, ()⟩ ∧ (∃ s, x.1.sig j = some s ∧
    True ∈ (fixed g (Γ.verify (x.2.log.pub j) (code (x.1.origin.key, x.1.msg)) s)).support) ∧
  ∀ r, r.share = x.1.origin → r.msg = x.1.msg → ¬ x.2.log.Answered j r

theorem forgeJoint_support (hv : DetVerifier Γ) (hinj : Injective code)
    (x : (Forgery (VoteTypes N Γ) × Config (votes code π)) × Prop) (hx : x ∈ (fixed g (forgeJoint M C A j)).support)
    (he : ForgesVote code π g j x.1) : x.2 := by
  unfold forgeJoint at hx
  rw [mem_support_fixed_bind] at hx; obtain ⟨k, -, hx⟩ := hx
  rw [mem_support_fixed_bind] at hx; obtain ⟨ks, -, hx⟩ := hx
  rw [mem_support_fixed_bind] at hx; obtain ⟨r, hr, hx⟩ := hx
  rw [mem_support_fixed_bind] at hx; obtain ⟨v, hvs, hx⟩ := hx
  rw [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hx
  subst hx
  have I : AskedInv j (update (fun i => (ks i).1) j k.1) r.2 := leaves_support g _
    (leaves_serve (forgeHost M j k.2) (AskedInv j _) (forge_inv M j k.2 _) _ _ ⟨rfl, fun _ h => (List.not_mem_nil h).elim⟩) r hr
  obtain ⟨hcom, ⟨s, hs, htrue⟩, hnot⟩ := he
  dsimp only at hcom hs hnot
  have hpub : (withKey j k.2 r.2.1).log.pub j = k.1 := by
    rw [show (withKey j k.2 r.2.1).log.pub = _ from I.1, update_self]
  simp only [hpub] at htrue
  refine ⟨?_, fun hm => ?_⟩
  · obtain ⟨v0, hv0⟩ := fixed_noDraw g _ (hv k.1 (code (r.1.origin.key, r.1.msg)) s)
    unfold voteOf at hvs
    rw [hs, Option.getD_some] at hvs
    rw [hv0, PMF.support_pure, Set.mem_singleton_iff] at hvs htrue
    rw [hvs, ← htrue]; trivial
  · simp only [voteOf, List.mem_map] at hm
    obtain ⟨p, hp, hpm⟩ := hm
    obtain ⟨r', run, h1, h2, h3, h4⟩ := I.2 p hp
    rw [hpm] at h1
    obtain ⟨ek, em⟩ := Prod.mk.inj (hinj h1)
    refine hnot r' ?_ em.symm ⟨(), j, rfl, run, h3, h4⟩
    have : r'.share.com = r.1.origin.com := by rw [h2.1, hcom, ek]
    cases hr' : r'.share
    cases ho : r.1.origin
    simp_all

omit [Nonempty Γ.Sig] in
/-- At each end of the real game the machines of `C` are corrupt, and no run of key generation has noted a key. -/
theorem play_facts {α : Type} (A : Adversary (votes code π) α) (y : α × Config (votes code π))
    (hy : y ∈ (fixed g (M.play C A)).support) : (∀ i ∈ C, y.2.log.Corrupt i) ∧ KeyInv y.2 := by
  simp only [Model.play] at hy
  rw [mem_support_fixed_bind] at hy
  obtain ⟨⟨p, st, sh⟩, h1, h2⟩ := hy
  rw [Pg.map_eq, mem_support_fixed_bind] at h1
  obtain ⟨ks, -, h1⟩ := h1
  simp only [fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at h1
  cases h1
  refine leaves_support g _ (leaves_serve M.answer (fun c => (∀ i ∈ C, c.log.Corrupt i) ∧ KeyInv c) (fun x c I => ?_) _ _
    ⟨fun i hi => ?_, ?_⟩) y h2
  · exact leaves_mono _ (Leaves.and (answer_adds M x c) (answer_keyInv M x c I.2)) fun r hr =>
      ⟨fun i hi => hr.1.2 (I.1 i hi), hr.2⟩
  · simpa [Log.Corrupt] using hi
  · simp [KeyInv, Log.Started, Log.Noted]

omit [Nonempty Γ.Sig] in
/-- A winning forgery at level 1 carries a valid vote of an honest party that never released for it. -/
theorem win_forgesVote (hm : ¬ M.mobile) (f : Forgery (VoteTypes N Γ)) (c : Config (votes code π))
    (hp : (f, c) ∈ (fixed g (M.play C A)).support) (hw : True ∈ (fixed g (M.unanswered 1 f c)).support) :
    ∃ j ∈ univ \ C, ForgesVote code π g j (f, c) := by
  obtain ⟨hC, I⟩ := play_facts M g C A _ hp
  unfold Model.unanswered Model.forged Model.valid at hw
  rw [Pg.bind_assoc, mem_support_fixed_bind] at hw
  obtain ⟨v, hv, hw⟩ := hw
  rw [Pg.pure_eq, Pg.ret_bind, Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hw
  obtain ⟨⟨hvT, hborn, -⟩, hnew⟩ := of_eq_true hw.symm
  change v ∈ (fixed g (each N (fun i => (f.sig i).elim (pure False) (Γ.verify (c.log.pub i) (code (f.origin.key, f.msg)))) >>=
    fun ok => pure (f.origin.key.1 ≤ #{i ∈ f.origin.key.2 | ok i}))).support at hv
  rw [mem_support_fixed_bind] at hv
  obtain ⟨ok, hok, hv⟩ := hv
  rw [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hv
  subst hv
  have hcom : f.origin.com = ⟨f.origin.key.1, f.origin.key.2, ()⟩ := by
    rcases hborn with h | ⟨c', -, i, -, run, aux, hs, hk⟩
    · exact h
    · obtain ⟨r, hr⟩ := I.2.2 i run _ hk
      cases I.2.1 i run _ _ hs hr
  by_contra hno
  push Not at hno
  apply hnew f.origin Model.Line.first
  show f.origin.com.T ≤ #(Finset.filter _ f.origin.com.parties)
  rw [hcom]
  refine le_trans hvT (Finset.card_le_card fun i hi => ?_)
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, ?_⟩
  by_cases hh : M.Honest c.log f.origin i
  swap
  · exact .inr hh
  have hiC : i ∉ C := fun h => hh.2 ⟨i, rfl, hC i h, fun a => hm a.1⟩
  by_contra hna
  refine hno i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiC⟩) ⟨hcom, ?_, fun r e₁ e₂ ha => hna (.inl ⟨r, ⟨e₁, e₂⟩, ha⟩)⟩
  have hoki := mem_support_each g _ ok hok i
  cases hs : f.sig i with
  | none =>
    rw [hs, Option.elim, Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hoki
    exact absurd hi.2 (by rw [hoki]; exact id)
  | some s =>
    rw [hs, Option.elim] at hoki
    exact ⟨s, rfl, eq_true hi.2 ▸ hoki⟩

theorem votes_level_one (hM : ∀ w i, ¬ M.corruptible w i) (hm : ¬ M.mobile) (hinj : Injective code) (hv : DetVerifier Γ) :
    M.adv (.fixed g) C (M.unanswered 1) A ≤ ∑ j ∈ univ \ C, Γ.euf (.fixed g) (votesToEuf M C A j) := by
  rw [Model.adv, Env.Pr_fixed, Model.game, fixed_bind]
  have hbound : ((fixed g (M.play C A)).bind fun x => fixed g (match x with | (a, c) => M.unanswered 1 a c)) True ≤
      ∑ j ∈ univ \ C, (fixed g (forgeJoint M C A j)).map Prod.snd True := by
    refine le_trans (bind_apply_le _ _ True {x | ∃ j ∈ univ \ C, ForgesVote code π g j x} fun x hx hw => ?_) ?_
    · exact win_forgesVote M g C A hm x.1 x.2 hx hw
    · have : {x | ∃ j ∈ univ \ C, ForgesVote code π g j x} = ⋃ j ∈ univ \ C, {x | ForgesVote code π g j x} := by
        ext x; simp
      rw [this]
      refine le_trans (MeasureTheory.measure_biUnion_finset_le _ _) (Finset.sum_le_sum fun j hj => ?_)
      rw [play_forgeJoint M g C A j hM (Finset.mem_sdiff.mp hj).2, PMF.toOuterMeasure_map_apply,
        ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      refine PMF.toOuterMeasure_mono _ fun x ⟨hx, hs⟩ => ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact eq_true (forgeJoint_support M g C A j hv hinj x hs hx)
  have hfin : ∀ j ∈ univ \ C, (fixed g (forgeJoint M C A j)).map Prod.snd True ≠ ⊤ := fun j _ => PMF.apply_ne_top _ _
  calc _ ≤ (∑ j ∈ univ \ C, (fixed g (forgeJoint M C A j)).map Prod.snd True).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) hbound
    _ = ∑ j ∈ univ \ C, Γ.euf (.fixed g) (votesToEuf M C A j) := by
        rw [ENNReal.toReal_sum hfin]
        exact Finset.sum_congr rfl fun j _ => (euf_forgeJoint M g C A j).symm

theorem votes_unforgeable : VotesUnforgeable := by
  intro Q R N Γ _ code π C A hinj hv
  exact ⟨rfl, fun rule => fixedAndRandom_le_sum _ _ _ fun g =>
    votes_level_one (ruled rule) g C A (fun _ _ h => h) (fun h => h) hinj hv⟩
end Common.Threshold.Witness
