import Common.Threshold.Proof.List
import Common.Threshold.Proof.Average
/-! # Proof that the list meets the highest level: the reduction's run beside the real game -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common

variable {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} [Nonempty Γ.Sig]
variable (code : Statement N → Bytes) (g : (x : Q) → R x) (C : Finset (Fin N))
  (A : Adversary (list (Γ := Γ) code) (Forgery (ListTypes N Γ))) (j : Fin N)

/-- What the reduction outputs for party `j` on a forgery. -/
def outOf (f : Forgery (ListTypes N Γ)) : Bytes × Γ.Sig :=
  (code (f.sig.1, f.sig.2.1, f.msg), (f.sig.2.2.2 j).getD (Classical.arbitrary _))
/-- The forgery carries a valid signature of the honest party `j` on a statement that `j` never signed. -/
def Forges (x : Forgery (ListTypes N Γ) × Config (list (Γ := Γ) code)) : Prop :=
  j ∉ C ∧ ∃ s, x.1.sig.2.2.2 j = some s ∧
    True ∈ (fixed g (Γ.verify (x.2.log.pub j) (code (x.1.sig.1, x.1.sig.2.1, x.1.msg)) s)).support ∧
    ∀ r run, statementFor j r = some (x.1.sig.1, x.1.sig.2.1, x.1.msg) →
      ¬ (x.2.log.Started j run (.sign r) ∧ x.2.log.Noted j run (.release ()))

/-- The reduction's first configuration. -/
def initS (pk : Γ.PK) (σ : (Fin N → Γ.PK) × (Fin N → Option Γ.SK) × Unit) : Config (listAt (Γ := Γ) code j pk) :=
  ⟨⟨σ.1, C.toList.map .corrupt⟩, σ.2.1, σ.2.2⟩
/-- The adversary's input in the reduction. -/
def inputS (σ : (Fin N → Γ.PK) × (Fin N → Option Γ.SK) × Unit) : (Fin N → Γ.PK) × (Fin N → Option (Option Γ.SK)) :=
  (σ.1, fun i => if i ∈ C then some (σ.2.1 i) else none)

/-- The reduction's run, with the real configuration that it stands for and the verdict of the unforgeability game. -/
def joint : Prog Q R ((Forgery (ListTypes N Γ) × Config (list (Γ := Γ) code)) × Prop) := do
  let k ← Γ.keygen
  let σ ← setupSim j k.1
  let r ← (A (inputS C σ)).serve (simHost code j k.1 k.2) (initS code C j k.1 σ, [])
  let v ← Γ.verify k.1 (outOf code j r.1).1 (outOf code j r.1).2
  pure ((r.1, φ code j k.1 k.2 r.2), v ∧ (outOf code j r.1).1 ∉ r.2.2.map Prod.fst)

/-- The unforgeability game of `Γ` against the reduction is the second part of the joint run. -/
theorem euf_joint : Γ.euf (.fixed g) (toEuf code C A j) = ((fixed g (joint code C A j)).map Prod.snd True).toReal := by
  rw [SigScheme.euf, Env.Pr_fixed]
  congr 2
  simp only [toEuf_serve]
  rw [← fixed_map]
  congr 1
  unfold joint
  simp only [Pg.map_bind, Pg.bind_assoc, Pg.ret_bind]
  rfl

/-- Each set-up of the reduction puts the challenge key at party `j`. -/
theorem setupSim_pub (pk : Γ.PK) (σ) (hσ : σ ∈ (fixed g (setupSim (Γ := Γ) (N := N) j pk)).support) : σ.1 j = pk := by
  unfold setupSim at hσ
  rw [fixed_map, PMF.support_map] at hσ
  obtain ⟨w, hw, rfl⟩ := hσ
  rw [mem_support_fixed_bind] at hw
  obtain ⟨ks, hks, hw⟩ := hw
  rw [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hw
  subst hw
  have := mem_support_each g _ ks hks j
  rw [if_pos rfl, Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at this
  simp [this]

/-- In the reduction's run, the real configuration keeps its public keys and first events, and the signing oracle's log
holds only statements that party `j` signed. -/
theorem sim_inv (pk : Γ.PK) (sk : Γ.SK) (σ : (Fin N → Γ.PK) × (Fin N → Option Γ.SK) × Unit) :
    Leaves (fun r => Inv code j σ.1 (C.toList.map .corrupt) (φ code j pk sk r.2, r.2.2))
      ((A (inputS C σ)).serve (simHost code j pk sk) (initS code C j pk σ, [])) := by
  have e := Pg.serve_simulate (realHost code j) (simHost code j pk sk) (fun t => (φ code j pk sk t, t.2))
    (fun x t => answer_sim code j pk sk x t) (A (inputS C σ)) (initS code C j pk σ, [])
  have h0 : Inv code j σ.1 (C.toList.map .corrupt) (φ code j pk sk (initS code C j pk σ, []), []) := by
    refine ⟨rfl, fun e he => ?_, fun p hp => by simp at hp, fun i run k ⟨x, o, n, h, _⟩ => ?_,
      fun i run x o n y h _ => ?_, fun i run c c' ⟨o, n, h⟩ _ => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
      exact List.mem_map.mpr ⟨.corrupt a, List.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩
    all_goals simp [φ, cvL, initS, List.map_map, cvE] at h
  have hl := leaves_serve (realHost code j) (Inv code j σ.1 (C.toList.map .corrupt))
    (fun x t ht => inv_host code j σ.1 (C.toList.map .corrupt) x t ht) (A (inputS C σ)) _ h0
  rw [e] at hl
  exact leaves_of_map (P := fun r : Forgery (ListTypes N Γ) × (Config (list (Γ := Γ) code) × List (Bytes × Option Γ.Sig)) =>
    Inv code j σ.1 (C.toList.map .corrupt) r.2) _ _ hl

theorem joint_support (hv : ∀ pk m s, NoDraw (Γ.verify pk m s)) (hinj : Injective code)
    (x : (Forgery (ListTypes N Γ) × Config (list (Γ := Γ) code)) × Prop)
    (hx : x ∈ (fixed g (joint code C A j)).support) (he : Forges code g C j x.1) : x.2 := by
  unfold joint at hx
  rw [mem_support_fixed_bind] at hx; obtain ⟨k, -, hx⟩ := hx
  rw [mem_support_fixed_bind] at hx; obtain ⟨σ, hσ, hx⟩ := hx
  rw [mem_support_fixed_bind] at hx; obtain ⟨r, hr, hx⟩ := hx
  rw [mem_support_fixed_bind] at hx; obtain ⟨v, hvs, hx⟩ := hx
  rw [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hx
  subst hx
  have hinv := leaves_support g _ (sim_inv code C A j k.1 k.2 σ) r hr
  obtain ⟨-, s, hs, htrue, hnot⟩ := he
  dsimp only at hs hnot
  have hpub : (φ code j k.1 k.2 r.2).log.pub j = k.1 := by
    rw [show (φ code j k.1 k.2 r.2).log.pub = σ.1 from hinv.1]; exact setupSim_pub g j k.1 σ hσ
  simp only [hpub] at htrue
  refine ⟨?_, ?_⟩
  · obtain ⟨v0, hv0⟩ := fixed_noDraw g _ (hv k.1 (code (r.1.sig.1, r.1.sig.2.1, r.1.msg)) s)
    unfold outOf at hvs
    rw [hs, Option.getD_some] at hvs
    rw [hv0, PMF.support_pure, Set.mem_singleton_iff] at hvs htrue
    rw [hvs, ← htrue]; trivial
  · intro hm
    simp only [outOf, List.mem_map] at hm
    obtain ⟨p, hp, hpm⟩ := hm
    obtain ⟨r', st, run, h1, h2, h3, h4⟩ := hinv.2.2.1 p hp
    rw [hpm] at h2
    have := hinj h2; subst this
    exact hnot r' run h1 ⟨h3, h4⟩

/-- The reduction's set-up from the other keys: party `j` gets the challenge's public key and no secret key. -/
def σOf (pk : Γ.PK) (ks : Fin N → Γ.PK × Γ.SK) : (Fin N → Γ.PK) × (Fin N → Option Γ.SK) × Unit :=
  (fun i => if i = j then pk else (ks i).1, fun i => if i = j then none else some (ks i).2, ())

theorem setupSim_law (k : Γ.PK × Γ.SK) :
    fixed g (setupSim j k.1) = (fixed g (each N fun i => if i = j then Prog.ret k else Γ.keygen)).map (σOf j k.1) := by
  have e : (each N fun i => if i = j then (pure none : Prog Q R (Option (Γ.PK × Γ.SK))) else some <$> Γ.keygen) =
      (fun w i => (if i = j then fun _ => none else some) (w i)) <$> each N fun i => if i = j then Prog.ret k else Γ.keygen := by
    rw [← Pg.each_map]; congr 1; funext i; split_ifs <;> rfl
  unfold setupSim
  rw [e, fixed_map, Pg.bind_map, fixed_bind]
  simp only [Pg.pure_eq, fixed_ret]
  change PMF.map _ (PMF.map _ _) = _
  rw [PMF.map_comp]
  congr 1; funext ks
  simp only [σOf, Function.comp_apply]
  congr 1
  · funext i; split_ifs <;> rfl
  · congr 1; funext i; split_ifs <;> rfl

/-- The first part of the joint run: the reduction's run, read as the real configuration. -/
theorem joint_fst : (fixed g (joint code C A j)).map Prod.fst = (fixed g Γ.keygen).bind fun k =>
    (fixed g (setupSim j k.1)).bind fun σ =>
      (fixed g ((A (inputS C σ)).serve (simHost code j k.1 k.2) (initS code C j k.1 σ, []))).map
        fun r => (r.1, φ code j k.1 k.2 r.2) := by
  unfold joint
  simp only [fixed_bind, PMF.map_bind, Pg.pure_eq, fixed_ret, PMF.pure_map, PMF.bind_const]
  rfl

/-- The real game read through the host that also keeps the signing oracle's log. -/
theorem real_via_host {α : Type} (p : Prog (Move (list (Γ := Γ) code)) Move.Reply α) (cfg : Config (list (Γ := Γ) code))
    (L : List (Bytes × Option Γ.Sig)) :
    p.serve (listModel (Γ := Γ) code).answer cfg = (fun r => (r.1, r.2.1)) <$> p.serve (realHost code j) (cfg, L) := by
  refine Pg.serve_simulate _ _ Prod.fst (fun x t => ?_) p (cfg, L)
  unfold realHost
  rw [Pg.map_map]
  exact (Pg.map_id' _).symm

/-- The real game, from keys that give party `j` the key `k`, is the reduction's run read as the real configuration. -/
theorem real_from (hj : j ∉ C) (k : Γ.PK × Γ.SK) (ks : Fin N → Γ.PK × Γ.SK) (hk : ks j = k) :
    fixed g ((A (fun i => (ks i).1, fun i => if i ∈ C then some (some (ks i).2) else none)).serve (listModel (Γ := Γ) code).answer
      ⟨⟨fun i => (ks i).1, C.toList.map .corrupt⟩, fun i => some (ks i).2, ()⟩) =
    (fixed g ((A (inputS C (σOf j k.1 ks))).serve (simHost code j k.1 k.2) (initS code C j k.1 (σOf j k.1 ks), []))).map
      fun r => (r.1, φ code j k.1 k.2 r.2) := by
  have ex : ((fun i => (ks i).1, fun i => if i ∈ C then some (some (ks i).2) else none) :
      (Fin N → Γ.PK) × (Fin N → Option (Option Γ.SK))) = inputS C (σOf j k.1 ks) := by
    simp only [inputS, σOf]
    congr 1
    · funext i; split_ifs with h <;> simp_all
    · funext i; split_ifs with h1 h2 <;> simp_all
  have ec : (⟨⟨fun i => (ks i).1, C.toList.map .corrupt⟩, fun i => some (ks i).2, ()⟩ : Config (list (Γ := Γ) code)) =
      φ code j k.1 k.2 (initS code C j k.1 (σOf j k.1 ks), []) := by
    simp only [φ, cvL, initS, σOf, List.map_map]
    congr 1
    · congr 1
      funext i; split_ifs with h <;> simp_all
    · funext i; simp only [update_apply]; split_ifs with h <;> simp_all
  rw [ex, ec, real_via_host code j _ _ [],
    Pg.serve_simulate (realHost code j) (simHost code j k.1 k.2) (fun t => (φ code j k.1 k.2 t, t.2))
      (fun x t => answer_sim code j k.1 k.2 x t), Pg.map_map, fixed_map]
  rfl

/-- With party `j` honest, the real game is the first part of the joint run. -/
theorem play_joint (hj : j ∉ C) :
    fixed g ((listModel (Γ := Γ) code).play C A) = (fixed g (joint code C A j)).map Prod.fst := by
  have hs : fixed g (list (Γ := Γ) code).setup = (fixed g (each N fun _ => Γ.keygen)).map
      fun ks => ((fun i => (ks i).1, fun i => some (ks i).2, ()) : (Fin N → Γ.PK) × (Fin N → Option Γ.SK) × Unit) := by
    show fixed g ((fun k => (k.1, k.2, ())) <$> (each N (fun _ => Γ.keygen) >>= fun ks => pure (fun i => (ks i).1, fun i => some (ks i).2))) = _
    rw [fixed_map, fixed_bind]
    simp only [Pg.pure_eq, fixed_ret]
    change PMF.map _ (PMF.map _ _) = _
    rw [PMF.map_comp]; rfl
  unfold Model.play
  rw [fixed_bind, hs, PMF.bind_map, fixed_each_swap g _ j, PMF.bind_bind, joint_fst]
  refine congrArg (fun f => (fixed g Γ.keygen).bind f) (funext fun k => ?_)
  rw [setupSim_law, PMF.bind_map]
  refine bind_congr_support _ _ _ fun ks hks => ?_
  have hk : ks j = k := by
    have := mem_support_each g _ ks hks j
    rwa [if_pos rfl, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at this
  simp only [Function.comp_apply]
  convert real_from code g C A j hj k ks hk using 5
  all_goals (try (funext i; split_ifs <;> rfl))

/-- The invariant holds at each end of the real game, for each party. -/
theorem real_inv (j₀ : Fin N) (f : Forgery (ListTypes N Γ)) (c : Config (list (Γ := Γ) code))
    (hp : (f, c) ∈ (fixed g ((listModel (Γ := Γ) code).play C A)).support) :
    ∃ p₀ L, Inv code j₀ p₀ (C.toList.map .corrupt) (c, L) := by
  unfold Model.play at hp
  rw [mem_support_fixed_bind] at hp
  obtain ⟨⟨pub, st, ⟨⟩⟩, -, hp⟩ := hp
  dsimp only at hp
  rw [real_via_host code j₀ _ _ [], fixed_map, PMF.support_map] at hp
  obtain ⟨r, hr, hrc⟩ := hp
  have h0 : Inv code j₀ pub (C.toList.map .corrupt) (⟨⟨pub, C.toList.map .corrupt⟩, st, ()⟩, []) := by
    refine ⟨rfl, fun e he => he, fun p hp => by simp at hp, fun i run k ⟨x, o, n, h, _⟩ => ?_,
      fun i run x o n y h _ => ?_, fun i run c c' ⟨o, n, h⟩ _ => ?_⟩
    all_goals simp at h
  have := leaves_support g _ (leaves_serve (realHost code j₀) (Inv code j₀ pub (C.toList.map .corrupt))
    (fun x t ht => inv_host code j₀ pub _ x t ht) _ _ h0) r hr
  simp only [Prod.mk.injEq] at hrc
  obtain ⟨-, rfl⟩ := hrc
  exact ⟨pub, r.2.2, this⟩

theorem list_verify (pub : Fin N → Γ.PK) (k : ℕ × Finset (Fin N)) (m : Bytes) (sig : (ListTypes N Γ).Sig) :
    (list (Γ := Γ) code).verify pub k m sig = (do
      let ok ← each N fun c => if c ∈ sig.2.1 then (sig.2.2.2 c).elim (pure False) (Γ.verify (pub c) (code (k, sig.2.1, m)))
        else pure True
      pure (sig.1 = k ∧ sig.2.2.1 = m ∧ sig.2.1 ⊆ k.2 ∧ k.1 ≤ #sig.2.1 ∧ ∀ c, ok c)) := rfl

/-- The statement that a party signs fixes the request, and names the party as a signer. -/
theorem statementFor_eq (i : Fin N) (r : Request (ListTypes N Γ)) (st : Statement N) (h : statementFor i r = some st) :
    r = ⟨⟨st.1, committeeOf st.1⟩, st.2.1, st.2.2, ()⟩ ∧ i ∈ st.2.1 := by
  unfold statementFor statementOf at h
  split_ifs at h with h1 h2
  cases h
  obtain ⟨⟨key, com⟩, signers, msg, ⟨⟩⟩ := r
  simp only at h2
  subst h2
  exact ⟨rfl, h1⟩

/-- A winning forgery against the list carries a valid signature of an honest party on a statement that it never
signed. -/
theorem win_forges (hinj : Injective code) (f : Forgery (ListTypes N Γ)) (c : Config (list (Γ := Γ) code))
    (hp : (f, c) ∈ (fixed g ((listModel (Γ := Γ) code).play C A)).support)
    (hw : True ∈ (fixed g ((listModel (Γ := Γ) code).unanswered 4 f c)).support) :
    ∃ j ∈ univ \ C, Forges code g C j (f, c) := by
  unfold Model.unanswered Model.forged Model.valid at hw
  rw [Pg.bind_assoc, mem_support_fixed_bind] at hw
  obtain ⟨v, hv, hw⟩ := hw
  rw [Pg.pure_eq, Pg.ret_bind, Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hw
  obtain ⟨⟨hvT, hprot⟩, hnew⟩ := of_eq_true hw.symm
  rw [list_verify, mem_support_fixed_bind] at hv
  obtain ⟨ok, hok, hv⟩ := hv
  rw [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hv
  subst hv
  obtain ⟨hk, hm, hsub, hT, hall⟩ := hvT
  obtain ⟨hborn, -⟩ := hprot
  have hcom : f.origin.com = committeeOf f.origin.key := by
    rcases hborn with h | ⟨c', -, i, -, run, aux, -, hk'⟩
    · exact h
    · obtain ⟨p₀, L, hinv⟩ := real_inv code g C A i f c hp
      exact absurd hk' (hinv.2.2.2.1 i run _)
  have horig : f.origin = ⟨f.sig.1, committeeOf f.sig.1⟩ := by
    rw [hk, ← hcom]
  set D := f.sig.2.1 with hD
  let rs : Request (ListTypes N Γ) := ⟨f.origin, D, f.msg, ()⟩
  have hcorr : ∀ j, (listModel (Γ := Γ) code).Honest c.log f.origin j → j ∉ C := by
    intro j hj hjC
    obtain ⟨p₀, L, hinv⟩ := real_inv code g C A j f c hp
    exact hj.2 ⟨j, rfl, hinv.2.1 _ (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hjC, rfl⟩), fun h => h.1⟩
  have hrs : rs = ⟨⟨f.sig.1, committeeOf f.sig.1⟩, f.sig.2.1, f.msg, ()⟩ := by
    show (⟨f.origin, D, f.msg, ()⟩ : Request (ListTypes N Γ)) = _
    rw [horig]
  by_contra hno
  push Not at hno
  have hans : ∀ j ∈ D, (listModel (Γ := Γ) code).Honest c.log f.origin j → c.log.Answered j rs := by
    intro j hjD hj
    by_contra hna
    refine hno j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcorr j hj⟩) ⟨hcorr j hj, ?_⟩
    have hokj := mem_support_each g _ ok hok j
    rw [if_pos hjD] at hokj
    cases hsj : f.sig.2.2.2 j with
    | none =>
      rw [hsj, Option.elim, Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hokj
      exact absurd (hall j) (by rw [hokj]; exact id)
    | some s =>
      rw [hsj, Option.elim] at hokj
      refine ⟨s, rfl, ?_, fun r run hr ⟨hs, hn⟩ => hna ?_⟩
      · rw [← eq_true (hall j), hk]; exact hokj
      · obtain ⟨rfl, -⟩ := statementFor_eq j r _ hr
        exact ⟨(), j, rfl, run, by rw [hrs]; exact hs, hn⟩
  apply hnew f.origin Model.Line.first
  unfold Model.Trivial
  show ∃ r : Request (ListTypes N Γ), (r.share = f.origin ∧ r.msg = f.msg) ∧ _ ∧ _ ∧ _
  refine ⟨rs, ⟨rfl, rfl⟩, ?_, hans, fun _ c' hc' hans' => ⟨?_, fun h => (Bool.false_ne_true h).elim⟩⟩
  · show f.origin.com.T ≤ #(Finset.filter _ f.origin.com.parties)
    rw [hcom]
    refine le_trans hT (Finset.card_le_card fun x hx => ?_)
    rw [Finset.mem_filter]
    refine ⟨hsub hx, ?_⟩
    by_cases hx' : (listModel (Γ := Γ) code).Honest c.log f.origin x
    · exact Or.inl (hans x hx hx')
    · exact Or.inr hx'
  · obtain ⟨y, i, hi, run, hs, x, o, n, hev, hrel⟩ := hans'
    obtain ⟨p₀, L, hinv⟩ := real_inv code g C A i f c hp
    obtain ⟨r', rfl, hir⟩ := hinv.2.2.2.2.1 i run x o n y hev hrel
    have := hinv.2.2.2.2.2 i run _ _ hs ⟨o, n, hev⟩
    cases this
    rw [← hi]; exact hir

theorem bind_apply_le {α β : Type} (P : PMF α) (K : α → PMF β) (b : β) (S : Set α)
    (h : ∀ a ∈ P.support, b ∈ (K a).support → a ∈ S) : (P.bind K) b ≤ P.toOuterMeasure S := by
  rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  simp only [Set.indicator_apply]
  split_ifs with ha
  · exact mul_le_of_le_one_right zero_le (PMF.coe_le_one (K a) b)
  · by_cases hP : P a = 0
    · simp [hP]
    · have hK : K a b = 0 := by
        by_contra hK; exact ha (h a ((PMF.mem_support_iff _ _).mpr hP) ((PMF.mem_support_iff _ _).mpr hK))
      simp [hK]

/-- The chance of a forged signature of the honest party `j` is at most the chance that the reduction wins. -/
theorem forges_le (hv : ∀ pk m s, NoDraw (Γ.verify pk m s)) (hinj : Injective code) (hj : j ∉ C) :
    (fixed g ((listModel (Γ := Γ) code).play C A)).toOuterMeasure {x | Forges code g C j x} ≤
      (fixed g (joint code C A j)).map Prod.snd True := by
  rw [play_joint code g C A j hj, PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  refine PMF.toOuterMeasure_mono _ fun x ⟨hx, hs⟩ => ?_
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  exact eq_true (joint_support code g C A j hv hinj x hs hx)

theorem list_unforgeable : ListUnforgeable := by
  intro Q R N Γ _ code g C A hinj hv
  rw [Model.adv, Env.Pr_fixed, Model.game, fixed_bind]
  have hbound : ((fixed g ((listModel (Γ := Γ) code).play C A)).bind fun x =>
      fixed g (match x with | (a, c) => (listModel (Γ := Γ) code).unanswered 4 a c)) True ≤
      ∑ j ∈ univ \ C, (fixed g (joint code C A j)).map Prod.snd True := by
    refine le_trans (bind_apply_le _ _ True {x | ∃ j ∈ univ \ C, Forges code g C j x} fun x hx hw => ?_) ?_
    · exact win_forges code g C A hinj x.1 x.2 hx hw
    · have : {x | ∃ j ∈ univ \ C, Forges (Γ := Γ) code g C j x} = ⋃ j ∈ univ \ C, {x | Forges (Γ := Γ) code g C j x} := by
        ext x; simp
      rw [this]
      refine le_trans (MeasureTheory.measure_biUnion_finset_le _ _) (Finset.sum_le_sum fun j hj => ?_)
      exact forges_le code g C A j hv hinj (Finset.mem_sdiff.mp hj).2
  have hfin : ∀ j ∈ univ \ C, (fixed g (joint code C A j)).map Prod.snd True ≠ ⊤ := fun j _ => PMF.apply_ne_top _ _
  calc _ ≤ (∑ j ∈ univ \ C, (fixed g (joint code C A j)).map Prod.snd True).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) hbound
    _ = ∑ j ∈ univ \ C, Γ.euf (.fixed g) (toEuf code C A j) := by
        rw [ENNReal.toReal_sum hfin]
        exact Finset.sum_congr rfl fun j _ => (euf_joint code g C A j).symm

theorem list_unforgeable_random : ListUnforgeableRandom := fun Q R _ N Γ _ code ν C A hinj hv =>
  random_le_sum ν _ _ _ fun g => list_unforgeable Q R N Γ code g C A hinj hv
end Common.Threshold.Witness
