import ExactSeeds.Joined.Proof.CarriesRealBatch
import ExactSeeds.Joined.Proof.PointsFill
/-! # On the real engine both batches pass -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry.View
open Classical Finset Function Common Setup
open Shares (Engine)
open SeedEngine.Setting (Call Hash Live Run Program advance)
open SeedEngine.Proof.Honest
open SeedEngine.Proof.Game (Tb Grown grows_update)
open Prep.Design (program)
open OnEngine (Top put put_engine put_pure mem_engine law_hash put_party no_target sent sent_holder mem_prep)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {streams : J.State → G.H → G.Streams} {x : J.Session} {z : J.Second} {A : Mat} {k' l : ℕ} {e : ℝ≥0∞} {hid : J.E.Table} {u : Top J}

theorem met_first (f : J.Fits A C k') (F : x.Fits C 1) : Met x A C k' :=
  let ⟨_, _, _, _, _, _, sh, sep, tp⟩ := OnEngine.parsed f F.lays fun _ => Classical.arbitrary _
  ⟨f, sh, sep, tp, F.unpacked, F.honest, F.read⟩
theorem parsed_later (Z : z.Fits x l e) (rid g ν₁) : ∃ ν src, J.X.parse (z.name rid g ν₁) = some ⟨program (z.y rid), ν, src⟩ ∧
    (∀ j ∈ (program (z.y rid)).targets, ν j = ν₁ j) ∧ J.π.get (program (z.y rid)) = some (z.y rid) ∧
    ∀ c : Fin J.D.n × Fin 1280, c.1.val = 0 → ∀ t : Fin 768, t.val = c.2.val → src .large c = (g, .part false c.1 t) := by
  obtain ⟨⟨P, ν, src⟩, p, same, get, -, source⟩ := Z.parse rid g ν₁
  obtain rfl : program (z.y rid) = P := (J.π.ok _ _ get).2
  exact ⟨ν, src, p, same, get, source⟩
theorem met_later (f : J.Fits A C k') (F : x.Fits C 1) (Z : z.Fits x l e) (rid g) : Met (x.later z rid g) A C k' := by
  obtain ⟨_, _, p, -⟩ := parsed_later Z rid g fun _ => Classical.arbitrary _
  obtain ⟨-, -, sh, sep, -, t⟩ := f.programs _ _ p
  exact ⟨f, sh, sep, t, (Z.order rid).2.1, (Z.order rid).2.2.1 ▸ F.honest, Z.read rid⟩
/-- The second order reads the first 768 coefficients of its first attempt, in the first slot. -/
theorem reads_later (Z : z.Fits x l e) {rid k c a} (h : (program (z.y rid)).reads k c = some a) :
    k = .large ∧ c.1.val = 0 ∧ c.2.val < 768 ∧ a.slot = J.D.base.base ∧ a.knows = ∅ := by
  obtain ⟨u, -, att, -⟩ := Z.attempts
  simp only [program] at h
  split_ifs at h with k
  obtain ⟨rfl, lt, ne⟩ := k
  rw [(Z.order rid).1, att] at lt ne
  have z₀ : c.1.val = 0 := by simpa using lt
  unfold Prep.Design.address at h
  dsimp only at h
  split_ifs at h <;> cases h
  · exact ⟨rfl, z₀, ‹_›, rfl, rfl⟩
  · rename_i c' _; simp [z₀, c'] at ne
/-- Each output lies in the first slot, and nobody knows its value. -/
theorem out_plain (y : J.D.Order) {k o w} (e : (program y).out k o = some w) : w.wire.slot = J.D.base.base ∧ w.knows = ∅ := by
  simp only [program] at e
  obtain ⟨w', e', rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨out_slot y _ _ _ e', rfl⟩
theorem mean_meet (d : Option J.E.Dg) : mean (unif J.E.Dg) (fun y => ind (some y = d)) ≤ (Fintype.card J.E.Dg : ℝ≥0∞)⁻¹ := by
  cases d with
  | none => exact (mean_le _ fun _ _ => (ind_neg nofun).le).trans zero_le
  | some d =>
    simp only [Option.some.injEq]
    rw [mean_ind_eq, PMF.uniformOfFintype_apply]

variable (x z H C a s streams) in
/-- What follows the first batch. -/
def rest (pk : Online.Key) (rid g : J.E.Dg) : J.Caller (J.E.Dg × Option J.E.Dg × Option Sig) := do
  let (o, v) ← x.firstRun H pk g
  if v.length = 3 then x.again z rid g >>= fun g' => (fun o => (g, some g', o)) <$> x.secondRun H pk z g g' else pure (g, none, o)

theorem rest_le (f : J.Fits A C k') (F : x.Fits C 1) (Z : z.Fits x l e) (pk : Online.Key) {u₀ : Top J}
    (nil : ∀ j ∈ J.preparers x.y, (u₀.1.party j).books = []) {r} (h : After x 0 hid u₀ 0 0 (fun _ => none) (fun _ => none) r) :
    mean (lawWith (OnEngine.top H C a s streams) (rest H x z pk r.1.1 r.1.2) r.2) (fun y => ind (¬ Fine x y.1.1 y.1.2.1 y.2.1)) ≤
      e + (l + 1 : ℕ) / (Fintype.card J.E.Dg : ℝ≥0∞) := by
  obtain ⟨⟨rid, g⟩, u⟩ := r
  obtain ⟨base, ν₁, ν, src, lead, v, rfl, rfl, ⟨names, d, marks⟩, each⟩ := h
  dsimp only at *
  let c : Extra J := ⟨ν, src, lead, 0, 0, 0 + 1⟩
  have M := met_first f F
  have M' := met_later f F Z v.rid v.now
  have first {st : J.State} (k : ∀ j ∈ J.preparers x.y, (st.party j).books[0]? = (u.1.party j).books[0]?) : PassedAt x 0 v.now st :=
    fun j hj => let ⟨⟨B, e, o⟩, _⟩ := each j hj; ⟨B, by rw [k j hj, e, nil j hj]; rfl, _, o, rfl⟩
  refine (mean_lawWith_seq _ _ _ _ _).le.trans (mean_le _ fun y₁ h₁ => ?_)
  obtain ⟨s₁, e₁⟩ := calm_stays (calm_run ..) _ y₁ h₁
  dsimp only
  split_ifs
  swap
  · exact (mean_lawWith_pure ..).le.trans ((ind_neg (not_not.2 ⟨first fun j _ => by rw [(s₁ j).1], nofun⟩)).le.trans zero_le)
  rw [Session.again, bind_assoc, mean_lawWith_seq]
  refine mean_le _ fun y₂ h₂ => ?_
  obtain ⟨s₂, e₂⟩ := calm_stays (Only.toAll (ok := Calm) fun _ _ => by exact trivial) _ y₂ h₂
  have s₃ j : (y₂.2.1.party j).books = (u.1.party j).books ∧ (y₂.2.1.party j).salts = (u.1.party j).salts :=
    ⟨(s₂ j).1.trans (s₁ j).1, (s₂ j).2.trans (s₁ j).2⟩
  have e₃ : y₂.2.2.2 = u.2.2 := e₂.trans e₁
  rw [mean_lawWith_seq, mean_lawWith_map]
  let out (p : Fin J.D.n × Fin 1280) : J.E.Out .large := .part false p.1 ⟨p.2 % 768, Nat.mod_lt _ (by decide)⟩
  let wire (o : Option J.E.H) (W : J.E.Hand) : J.E.Cars := fun k p => if ((program (z.y v.rid)).reads k p).isSome then
    match k with
    | .large => (((program x.y).out .large (out p)).map fun w => (program x.y).wire w.wire o W ((program x.y).replies v.seen)).getD 0
    | _ => 0
    else 0
  have pp := (Z.order v.rid).2.2.1
  have last {st st' : J.State} (k : Stays st st') {b g} (p : PassedAt x b g st) : PassedAt x b g st' := fun j hj => (k j).1 ▸ p j hj
  have shared p : (J.E.kind .large).pts.Shares ((J.E.kind .large).slot J.D.base.base) _root_.Set.univ J.E.f
      (fun j => (((program x.y).out .large (out p)).map fun w => (program x.y).wire w.wire (some j) (world (c.plan x) hid ν v j).toHand
        ((program x.y).replies v.seen)).getD 0) ((((program x.y).out .large (out p)).map fun w =>
        (program x.y).wire w.wire none (vals (c.plan x) hid v.rid).toHand ((program x.y).replies v.seen)).getD 0) ∧
      (((program x.y).out .large (out p)).map fun w => (program x.y).wire w.wire none (vals (c.plan x) hid v.rid).toHand
        ((program x.y).replies v.seen)).getD 0 ∈ (J.E.kind .large).W := by
    cases e : (program x.y).out .large (out p) with
    | none => exact ⟨SeedEngine.Points.Shares.const _ _ _ _ _, zero_mem _⟩
    | some w =>
      rw [← (out_plain x.y e).1]
      exact out_shares (hid := hid) (ν := ν) (v := v) f.design.setting M.shape
        (M.fits (c := c) ⟨fun _ _ => zero_mem _, fun _ _ _ e => by simp [OnEngine.no_reads F.lays] at e⟩) e _
  refine (batch_le (x := x.later z v.rid v.now) (b := 1) (n := 1) (hid := hid) (ε := 0) (κ := (Fintype.card J.E.Dg : ℝ≥0∞)⁻¹)
    (car := wire none (vals (c.plan x) hid v.rid).toHand) (pts := fun j => wire (some j) (world (c.plan x) hid ν v j).toHand)
    (d := fun r => some (d r)) (N := update (fun _ => none) (x.name ν₁) (some v.rid)) M' ⟨fun k p => ?_, fun k p a h => ?_⟩ _
    (fun _ => mean_le_one _ fun _ => ind_le_one _) (fun r => by rw [mean_unif_prod]; exact (mean_mono _ fun _ _ => (mean_const ..).le).trans (mean_meet _))
    (mean_meet _) (by unfold Base at base ⊢; rwa [e₃]) ?_ (fun j hj => ?_) (fun ν₂ => ?_) (fun r h => ?_)
    (.inr fun r ⟨j, hj, len⟩ old => ?_)).trans ?_
  · simp only [wire]
    split_ifs
    · cases k
      case large => exact (shared p).2
      all_goals exact zero_mem _
    · exact zero_mem _
  · obtain ⟨rfl, -, -, slot, knows⟩ := reads_later Z h
    refine ⟨knows, ?_⟩
    simp only [wire, show (program (z.y v.rid)).reads .large p = some a from h, Option.isSome_some, if_true, slot]
    exact (shared p).1
  · rw [e₃]
    exact ⟨names, d, fun r g e c => .inl (congrArg some ((marks r g e c).resolve_left nofun).2)⟩
  · have hj : j ∈ J.preparers x.y := pp ▸ hj
    obtain ⟨⟨B, b, -⟩, sl, ct, -⟩ := each j hj
    exact ⟨by rw [(s₃ j).1, b, nil j hj]; rfl, (s₃ j).2.trans sl, by rw [e₃]; exact ct⟩
  · obtain ⟨ν', src', p, same, -, source⟩ := parsed_later Z v.rid v.now ν₂
    refine ⟨ν', src', p, same, update_of_ne (fun c => ?_) .., fun j hj k p => ?_⟩
    · obtain ⟨_, _, p₁, -, get₁, -⟩ := OnEngine.parsed f F.lays ν₁
      obtain ⟨_, _, -, -, get, -⟩ := parsed_later Z v.rid v.now ν₂
      have c : z.name v.rid v.now ν₂ = x.name ν₁ := c
      rw [c, p₁] at p
      have := (SeedEngine.Setting.Request.mk.inj (Option.some.inj p)).1
      rw [← this, get₁] at get
      obtain ⟨u, ne, att, -⟩ := Z.attempts
      have := (Z.order v.rid).1
      rw [← Option.some.inj get] at this
      rw [← this, F.attempts.1] at att
      exact ne (by simpa using att.symm)
    · have mem := (each j (pp ▸ hj)).2.2.2
      show ((((program (z.y v.rid)).reads k p).bind fun _ => y₂.2.2.2.1.memory (J.holder j) (src' k p).1 k (src' k p).2).bind _ = none) ∧
        ((((program (z.y v.rid)).reads k p).bind fun _ => y₂.2.2.2.1.memory (J.holder j) (src' k p).1 k (src' k p).2).map _).getD 0 = _
      cases h : (program (z.y v.rid)).reads k p with
      | none => simp only [wire, h]; exact ⟨rfl, rfl⟩
      | some a =>
        obtain ⟨rfl, z₀, lt, -⟩ := reads_later Z h
        rw [source p z₀ ⟨p.2 % 768, Nat.mod_lt _ (by decide)⟩ (Nat.mod_eq_of_lt lt), e₃, Option.bind_some]
        simp only [wire, h, Option.isSome_some, if_true]
        rw [mem, world, tab_honest (M.free (pp ▸ hj))]
        simp only [Live.result, show ((Extra.plan ⟨ν, src, lead, 0, 0, 0 + 1⟩ x).live ν (J.holder j) v).req.prog = program x.y from rfl]
        cases e : (program x.y).out .large (out p) with
        | none => exact ⟨rfl, rfl⟩
        | some w => exact ⟨if_neg (by rw [(out_plain x.y e).2]; exact notMem_empty _), rfl⟩
  · obtain ⟨-, _, _, _, _, v', -, now, -, each'⟩ := h
    refine (mean_lawWith_map ..).le.trans ((mean_ind_eq_zero _ _).2 (fun y hy => not_not.2 ?_)).le
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    have k := (calm_stays (calm_run ..) _ w hw).1
    refine ⟨last k (first fun j hj => ?_), fun d hd _ => last k fun j hj => ?_⟩ <;>
      obtain ⟨⟨B, b, o⟩, -⟩ := each' j (pp ▸ hj) <;> obtain ⟨⟨B₀, b₀, -⟩, -⟩ := each j hj
    · rw [b, (s₃ j).1, b₀, nil j hj]; rfl
    · cases hd
      exact ⟨B, by rw [b, (s₃ j).1, b₀, nil j hj]; rfl, _, o, now⟩
  · refine (mean_lawWith_map ..).le.trans ((mean_ind_eq_zero _ _).2 (fun y hy => not_not.2 ?_)).le
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    have k := (calm_stays (calm_run ..) _ w hw).1
    refine ⟨last k (first fun i hi => (old i (pp ▸ hi) 0 one_pos).trans (by rw [(s₃ i).1])), fun d _ all => ?_⟩
    have := all j (pp ▸ hj)
    rw [(k j).1, len] at this
    exact absurd this (lt_irrefl _)
  · rw [add_zero, div_eq_mul_inv]
    exact add_le_add (Z.order _).2.2.2.2 (mul_le_mul_left (Nat.cast_le.2 (Nat.succ_le_succ (Z.order _).2.2.2.1)) _)

theorem whole_le (f : J.Fits A C k') (F : x.Fits C 1) (Z : z.Fits x l e) (pk : Online.Key) :
    mean (lawWith (OnEngine.top H C a s streams) (whole x z H pk) (State.start J, fun _ => none, SeedEngine.Setting.Real.first hid,
      fun _ => none)) (fun y => ind (¬ Fine x y.1.1 y.1.2.1 y.2.1)) ≤
      (program x.y).nodeChance + e + (l + 1 : ℕ) / (Fintype.card J.E.Dg : ℝ≥0∞) := by
  rw [show whole x z H pk = x.opening >>= fun r => rest H x z pk r.1 r.2 from rfl, mean_lawWith_seq]
  refine (mean_lawWith_seq _ _ _ _ _).le.trans (mean_le _ fun r0 h0 => ?_)
  obtain ⟨y, hy, w, hw, rfl⟩ := put_engine (c := .fix fun _ => x.table)
    (K := fun _ => pure (.done, { State.start J with known := some (x.streams, x.key) })) rfl h0
  obtain rfl := mem_lawWith_pure.1 hy
  obtain rfl := mem_lawWith_pure.1 hw
  refine (mean_lawWith_seq _ _ _ _ _).le.trans (mean_le _ fun r1 h1 => ?_)
  obtain ⟨s₁, e₁⟩ := calm_stays (Only.toAll (ok := Calm) fun _ _ => by exact trivial) _ r1 h1
  have joined := OnEngine.toAll_inv _ _ (fun u : Top J => ∀ j, (u.1.party j).mind.joined 0 = none) (fun j _ u b r hr l => by
    obtain ⟨q, e, -, -, e₃⟩ := OnEngine.host_approve (H := H) (C := C) (a := a) (s := s) (streams := streams) (st := u.1) (j := j) x.msg
    obtain rfl := put_pure e hr
    by_cases c : l = j
    · subst c; simpa only [put_party, e₃] using b l
    · simpa only [State.put, update_of_ne c] using b l) (fun _ => rfl) r1 h1
  refine (batch_le (b := 0) (n := 0) (hid := hid) (κ := 0) (car := 0) (pts := 0) (d := fun _ => none) (N := fun _ => none)
    (met_first f F) ⟨fun _ _ => zero_mem _, fun _ _ _ e => by simp [OnEngine.no_reads F.lays] at e⟩ _
    (fun _ => mean_le_one _ fun _ => ind_le_one _) (fun _ => mean_le _ fun _ _ => (ind_neg nofun).le)
    (mean_le _ fun _ _ => (ind_neg nofun).le) (by unfold Base; rw [e₁]; exact ⟨rfl, rfl, rfl⟩)
    (by rw [e₁]; exact ⟨fun _ => rfl, fun _ => Classical.arbitrary _, fun _ _ _ c => absurd rfl c⟩)
    (fun j _ => ⟨by rw [(s₁ j).1]; rfl, (s₁ j).2, by rw [e₁]; rfl⟩) (fun ν₁ => ?_)
    (fun r h => rest_le f F Z pk (fun j _ => (s₁ j).1) h) (.inl ⟨OnEngine.no_reads F.lays, fun j hj ν₁ st e c => ?_⟩)).trans_eq
    (by rw [mul_zero, add_zero, add_assoc])
  · obtain ⟨ν, src, p, same, -⟩ := OnEngine.parsed f F.lays ν₁
    exact ⟨ν, src, p, same, rfl, fun j _ k c => by simp [OnEngine.no_reads F.lays]⟩
  · obtain ⟨ν, src, p, -, get, online, -⟩ := OnEngine.parsed f F.lays ν₁
    obtain ⟨K, k, -⟩ := OnEngine.host_start (H := H) (a := a) (s := s) (streams := streams) (st := st) F.lays hj (J.π.ok _ _ get).1
      (by rw [Setup.order, p]; exact get) online (by rw [e]; exact (s₁ j).1) (by rw [e]) (by rw [e]; exact joined j)
    cases k.symm.trans c
end View

open Common Setup View in
theorem realCarried : RealCarried := fun H Γ G J C a s x z k' l e f _ F Z => by
  rw [play, Env.law_sample_seq, mean_bind]
  refine mean_le _ fun t _ => ?_
  rw [Env.mean_law]
  refine (mean_bind _ _ _).le.trans (mean_le _ fun hid _ => (mean_map _ _ _).le.trans ((mean_pure _ _).le.trans ?_))
  exact (mean_lawWith_map _ _ _ _ _).le.trans ((mean_lawWith_serve _ _ _ _ _ _).le.trans ((mean_lawWith_serve _ _ _ _ _ _).le.trans
    (whole_le (streams := reads C t) f F Z _)))
end ExactSeeds.Joined.Proof.Carry
