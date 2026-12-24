import Sylvanite.Proof.Math.Leak.ClientNear
import Sylvanite.Proof.Math.Leak.ClientClaim
import Sylvanite.Proof.Math.Quantum.ClientTrack
import Sylvanite.Proof.Math.Final.SimSpeak
import Sylvanite.Proof.Math.Final.LawsCost
import Sylvanite.Spec.Leak.Simulator
/-! Blind with real attempts against Blind with dummy attempts under keys that are fit. -/
open ENNReal
namespace Sylvanite.Leak
open Suite Seeding Seeds Final Privacy Model Weigh Function Classical
open Sylvanite.Comp hiding pure bind
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (L : N.Shows)
  (W : (C.suite N).Codec) (Good : P.PkWit → Prop) {α : Type}

/-- A typed program among all queries. -/
noncomputable abbrev onT (c : (C.suite N).M α) : Comp (TQ C N) (TR C N) α :=
  liftR ((C.seeding N).lift c)

abbrev Tries (N : Proofs P C.hashes) :=
  Comp N.cl.Q N.cl.R (Shown × Option ((C.suite N).Request × (C.suite N).ClientState))

noncomputable abbrev pointsOf (kid : Digest) (t : C.hashes.Tag) (xs : (C.suite N).Inputs) :
    (C.suite N).M (Fin P.nMain → P.F) :=
  forFin fun i => C.hashes.toX <$> hash (S := C.suite N) (.h1 kid t (xs i))

/-- Blind with the attempts `k`. -/
noncomputable def blindWith
    (k : (C.suite N).ClientKey → C.hashes.Tag → (C.suite N).Inputs → (Fin P.e → P.F) →
      (Fin P.nMain → P.F) → Tries N)
    (ck : (C.suite N).ClientKey) (info : Bytes) (inputs : List Bytes) :
    Comp (TQ C N) (TR C N) (Shown × Option (Bytes × Option (C.suite N).ClientState)) :=
  match partialInv W.tag info, partialInv W.inputs inputs with
  | some t, some xs => onT (hash (S := C.suite N) (.ht ck.kid t)) >>= fun raw =>
    (C.hashes.toH raw).elim (pure ((0, tagShown raw), none)) fun h =>
      onT (pointsOf ck.kid t xs) >>= fun x =>
        if ∃ i, x i = 0 then pure ((0, tagShown raw ++ points x), none) else
        (fun r => ((r.1.1, tagShown raw ++ points x ++ r.1.2),
          r.2.map fun o => (W.req o.1, some o.2))) <$> inT (k ck t xs h x)
  | _, _ => pure ((0, []), none)

/-- The key has a witness, and no point is the opposite of the tag's key. -/
def Fit (ck : (C.suite N).ClientKey) (h : Fin P.e → P.F) (x : Fin P.nMain → P.F) : Prop :=
  (∃ w : P.PkWit, w.Encrypts ck.K ∧ Good w) ∧
    ∀ i, P.tagKey ((C.suite N).keyOf Good ck.K) h + x i ≠ 0

noncomputable def rebuilt (ck : (C.suite N).ClientKey) (t : C.hashes.Tag)
    (xs : (C.suite N).Inputs) (h : Fin P.e → P.F) (x : Fin P.nMain → P.F) : Tries N :=
  dummyTries L ck t h >>= fun o => coin (C.suite N).Dsel >>= fun sel => pure (o.1,
    o.2.map fun r => (r.1, (C.suite N).rebuild ck t xs
      (P.tagKey ((C.suite N).keyOf Good ck.K) h) x r.1.ct r.2 sel))

noncomputable def midTries (ck : (C.suite N).ClientKey) (t : C.hashes.Tag)
    (xs : (C.suite N).Inputs) (h : Fin P.e → P.F) (x : Fin P.nMain → P.F) : Tries N :=
  if Fit Good ck h x then rebuilt L Good ck t xs h x else realTries L ck t xs h x

/-- The clients on fresh tapes. -/
noncomputable abbrev fresh := typed W (partiesTaped W L).freshBlind Good

/-- The same clients with the attempts `k`. -/
noncomputable abbrev withTries (k) := (fresh L W Good).sessions
  (St := Option (C.suite N).ClientState) (blindWith W k) (fresh L W Good).finalize

/-! ### Costs -/

variable {L} (hL : L.Ok) {cp cpk cvk : ℕ}
  (hp : ∀ st K wit y r, (N.proveCl st K wit y r).QBound cp) (hK : N.pk.Costs cpk cvk)

theorem onT_qb {c : (C.suite N).M α} {n} (h : c.Cost (ws _ 1 1) n) : (onT c).QBound n :=
  under_one.up (lift_cost h)

theorem inT_qb {c : Comp N.cl.Q N.cl.R α} {n} (h : c.QBound n) : (inT (C := C) c).QBound n :=
  onT_qb ((cl_cost (S := C.suite N) h).mono (by simp))

theorem points_qb (kid t xs) : (onT (pointsOf (N := N) kid t xs)).QBound P.nMain :=
  onT_qb ((cost_forFin (m := 1) fun i =>
    (Weigh.hc (S := C.suite N) (a := 1) (b := 1) (.h1 kid t (xs i))).map _).mono (mul_one _).le)

include hL hp in
theorem real_qb (ck t xs h x) : (realTries L ck t xs h x).QBound (P.blindTries * cp) :=
  .sample _ _ _ fun _ => (cost_firstL _ (fun _ => (cost_attempt hL hp).map _) _).mono (by simp)

include hL hp in
theorem dummy_qb (ck t h) : (dummyTries L ck t h).QBound (P.blindTries * cp) :=
  .sample _ _ _ fun _ => (cost_firstL _ (fun _ => (cost_attempt hL hp).map _) _).mono (by simp)

include hL hp in
theorem mid_qb (ck t xs h x) : (midTries L Good ck t xs h x).QBound (P.blindTries * cp) := by
  unfold midTries; split_ifs
  · exact (dummy_qb hL hp ..).bind (m := 0) fun _ => .sample _ _ _ fun _ => .pure _ _
  · exact real_qb hL hp ..

theorem blindWith_qb {k} {n} (hk : ∀ ck t xs h x, (k ck t xs h x).QBound n) (ck info inputs) :
    (blindWith W k ck info inputs).QBound (1 + (P.nMain + n)) := by
  unfold blindWith; split
  swap; · exact .pure _ _
  refine (onT_qb (Weigh.hc _)).bind fun raw => ?_
  cases C.hashes.toH raw
  · exact .pure _ _
  refine (points_qb ..).bind fun x => ?_
  split_ifs
  exacts [.pure _ _, (inT_qb (hk ..)).map _]

/-- The hash queries of each call. -/
def wCall (P : Params) (cp cvk : ℕ) : Cli (List Bytes) → ℕ
  | .load _ => cvk + 4
  | .start .. => 1 + (P.nMain + P.blindTries * cp)
  | .finish .. => 1 + P.nMain

include hK in
theorem withTries_qb {k} (hk : ∀ ck t xs h x, (k ck t xs h x).QBound (P.blindTries * cp)) (q s) :
    ((withTries L W Good k).fullOnly q s).QBound (wCall P cp cvk q) := by
  rcases q with (⟨pk, ref⟩ | _) | ⟨j, t, xs⟩ | ⟨j, r⟩ <;> simp only [Scheme.fullOnly, Scheme.clients]
  · refine Cost.bind (m := 0) (Cost.map (under_one.up (Cost.map ?_ _)) _) fun _ => .pure _ _
    simpa using validate_cost (S := C.suite N) (a := 1) (b := 1) W hK _
  · exact .pure _ _
  · split
    exacts [(blindWith_qb W hk ..).bind (m := 0) fun _ => .pure _ _, .pure _ _]
  · split
    swap; · exact .pure _ _
    rename_i st _
    split_ifs
    · exact .pure _ _
    refine Cost.bind (m := 0) ?_ fun _ => .pure _ _
    cases st
    · exact .pure _ _
    · refine Cost.map (under_one.up (Cost.map ?_ _)) _
      exact (finalize_cost (S := C.suite N) (a := 1) (b := 1) W _ _).mono (by rw [mul_one]; rfl)

/-! ### The hop -/

variable {M : Model (TQ C N) (TR C N)} {𝒩 : Near N.cl.Q N.cl.R} (F : Focus M 𝒩) {δ : ℕ → ℝ≥0∞}

theorem Focus.sim_qb {c : Comp (TQ C N) (TR C N) α} {n} (h : c.QBound n) (t) :
    (c.sim F.down t).QBound n := Cost.sim (fun q t => F.cost q t) h t

theorem blind_near (hS : SessionNear L Good 𝒩 δ) (B ck info inputs t) :
    𝒩.rel (δ (B + 1 + P.nMain)) B B ((blindWith W (realTries L) ck info inputs).sim F.down t)
      ((blindWith W (midTries L Good) ck info inputs).sim F.down t) := by
  unfold blindWith; split
  swap; · exact Near.of_eq rfl
  rename_i tag xs _ _
  simp only [sim_bind]
  refine 𝒩.right (F.sim_qb (onT_qb (Weigh.hc _)) _) fun ⟨raw, t⟩ => ?_
  rcases e : C.hashes.toH raw with _ | h
  · exact Near.of_eq rfl
  simp only [Option.elim_some, sim_bind]
  refine 𝒩.right (F.sim_qb (points_qb ..) _) fun ⟨x, t⟩ => ?_
  dsimp only
  split_ifs with hx
  · exact Near.of_eq rfl
  simp only [sim_map, F.own]
  refine Near.map (Near.map ?_ _) _
  unfold midTries
  split_ifs with hf
  swap; · exact Near.of_eq rfl
  have hw := hf.1.choose_spec
  have ek : (C.suite N).keyOf Good ck.K = hf.1.choose.key := dif_pos hf.1
  simp only [rebuilt, ek]
  exact 𝒩.mono (hS _ ck tag xs h x _ hw.1 hw.2 (C.hashes.toH_short _ _ e) fun i =>
    ⟨fun z => hx ⟨i, z⟩, ek ▸ hf.2 i⟩) le_rfl le_rfl (by omega)

include hL hp hK F in
theorem real_mid (hS : SessionNear L Good 𝒩 δ) {A : Scheme.Env M Shown α} {qH n qS B}
    (hH : Model.Hashes A qH) (hn : Calls A (wCall P cp cvk) n) (hs : Calls A Cli.wStart qS)
    (hB : qH + n ≤ B) :
    Close (qS * δ (B + 1 + P.nMain))
      (M.run (serve (withTries L W Good (realTries L)).fullOnly A {}))
      (M.run (serve (withTries L W Good (midTries L Good)).fullOnly A {})) := by
  refine F.close (h := (withTries L W Good (realTries L)).fullOnly)
    (h' := (withTries L W Good (midTries L Good)).fullOnly)
    (withTries_qb (k := realTries L) W Good hK (real_qb hL hp))
    (withTries_qb (k := midTries L Good) W Good hK (mid_qb Good hL hp)) ?_ hH hn hs hB {}
  rintro ((_ | _) | ⟨k, t, xs⟩ | ⟨j, r⟩) s τ
  · exact Near.of_eq rfl
  · exact Near.of_eq rfl
  · simp only [Scheme.fullOnly, Scheme.clients, Cli.wStart, Nat.cast_one, one_mul]
    rcases s.keys[k]? with _ | _ | ck
    iterate 2 exact Near.of_eq rfl
    simp only [sim_bind]
    exact 𝒩.left (m := 0) (by simpa using blind_near W Good F hS B ck t xs τ) fun _ => .pure _ _
  · exact Near.of_eq (by
      simp only [Scheme.fullOnly, Scheme.clients]
      rcases s.sessions[j]? with _ | _ | ⟨a, st⟩ <;> rfl)

end Sylvanite.Leak
