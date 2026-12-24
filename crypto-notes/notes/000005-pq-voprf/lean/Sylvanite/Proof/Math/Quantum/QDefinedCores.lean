import Sylvanite.Proof.Math.Final.DefinedOne
import Sylvanite.Proof.Math.Final.DefinedRom
import Sylvanite.Proof.Math.Live.QNum
import Sylvanite.Proof.Math.Quantum.Kdf
/-! The liveness cores for Sylvanite in the quantum random-oracle model. -/
open ENNReal Function
set_option linter.unusedSectionVars false
namespace Sylvanite
open Sylvanite.Comp hiding pure
open Privacy Quantum Final

namespace Suite
variable {S : Suite}

open Classical in
/-- As `liveBy`, but `true` if Blind stops before its attempts. -/
noncomputable def wornBy (F : ℕ × Option (S.Request × S.ClientState) → Bool) (ck : S.ClientKey)
    (tag : S.H.Tag) (xs : S.Inputs) : S.M Bool :=
  hash (.ht ck.kid tag) >>= fun r => (S.H.toH r).elim (.pure true) fun h =>
    (forFin fun i => S.H.toX <$> hash (.h1 ck.kid tag (xs i))) >>= fun x =>
      liftCl (if ∃ i, x i = 0 then .pure true else
        F <$> retryN (S.blindAttempt ck tag xs h x) S.P.blindTries)

theorem retryN_worn {Q R α} (c : Comp Q R (Option α)) {n} (hn : n ≠ 0) :
    (fun r => !(r.1 != 0 && r.2.isNone)) <$> retryN c n = (·.2.isSome) <$> retryN c n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp only [retryN, _root_.map_bind]
  congr 1; funext o
  cases o
  · simp only [Functor.map_map]; congr 1; funext r; cases r.2 <;> simp
  · rfl

theorem blindN_worn (hb : S.P.blindTries ≠ 0) (ck tag xs) :
    (fun r => !(r.1 != 0 && r.2.isNone)) <$> S.blindN ck tag xs = wornBy (·.2.isSome) ck tag xs := by
  simp only [blindN, wornBy, _root_.map_bind]
  congr 1; funext r
  cases S.H.toH r with
  | none => rfl
  | some h =>
    simp only [Option.elim, _root_.map_bind]; congr 1; funext x
    split_ifs
    · rfl
    · rw [← retryN_worn _ hb]; exact (subst_map ..).symm

theorem qb_wornBy {cp cv} (hC : S.cl.Costs cp cv) (F ck tag xs) :
    (wornBy (S := S) F ck tag xs).QBound (1 + S.P.nMain + S.P.blindTries * cp) := by
  refine .bind' (m := S.P.nMain + S.P.blindTries * cp) (Cost.ask _) (fun r => ?_) (by omega)
  cases S.H.toH r
  · exact .pure _ _
  refine (qb_points ..).bind fun _ => Cost.subst (fun _ => Cost.ask _) ?_
  split_ifs
  exacts [.pure _ _, (retryN_qbound (blindAttempt_qbound hC ..) _).map _]

theorem wornBy_true (ck tag xs H) : Pr ((wornBy (S := S) (fun _ => true) ck tag xs).eval H)
    (· = false) = 0 := pr_eq_zero fun b m => by
  obtain ⟨r, -, m⟩ := may_bind m
  cases e : S.H.toH r <;> simp only [e, Option.elim] at m
  · cases may_pure m; simp
  obtain ⟨x, -, m⟩ := may_bind m
  split_ifs at m
  · cases may_pure m; simp
  · rw [liftCl, subst_map] at m
    obtain ⟨_, -, rfl⟩ := may_map m; simp

def wHt : S.Q → ℕ
  | .inl (.ht ..) => 1
  | _ => 0

end Suite

namespace Final
open Suite Seeding Seeds Model Scheme Bridge
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
  (Good : P.PkWit → Prop) {φ : ℕ → ℝ≥0∞} {cp cv : ℕ}

theorem wornBy_qcc (hf : (C.suite N).QFails φ) (hC : (C.suite N).cl.Costs cp cv)
    (M : Reg (C.suite N).cl.Q) (B ck t xs L) :
    QCC (M := M) (fun _ => True)
      (min (φ (B + 3 + 3 * P.nMain + P.blindTries * cp)) 1 ^ P.blindTries) B B
      (Quantum.hon ((up (wornBy (·.2.isSome) ck t xs)).sim (clEmb C N).keep.cl L))
      (Quantum.hon ((up (wornBy (fun _ => true) ck t xs)).sim (clEmb C N).keep.cl L)) := by
  have cost : ∀ {β n} {p : (C.suite N).M β}, p.QBound n → ∀ L,
      (Quantum.hon (M := M) ((up p).sim (clEmb C N).keep.cl L)).Cost (wq fun _ => True) (3 * n) :=
    fun h L => cost_hon_le _ (Cost.sim (Local.cl_cost _) (qb_upLift h) L)
  have ub : ∀ {β γ} (p : (C.suite N).M β) (k : β → (C.suite N).M γ),
      up (p >>= k) = up p >>= fun a => up (k a) :=
    fun p k => by simp only [up, lift, liftR, subst_bind]
  simp only [wornBy, ub, sim_bind, Quantum.hon_bind]
  refine QCC.right (cost (Cost.ask _) L) fun o => ?_
  cases e : (C.suite N).H.toH o.1 with
  | none => exact (WE.refl _).qcc
  | some h =>
    simp only [Option.elim, ub, sim_bind, Quantum.hon_bind]
    refine QCC.right (cost (qb_points ..) _) fun o => ?_
    simp only [keep_liftCl, Quantum.hon_map]
    refine QCC.map ?_ _
    split_ifs with z
    · exact (WE.refl _).qcc
    exact retry_live (blindAttempt_qbound hC ..)
      (hf M _ ck t xs h o.1 ((C.suite N).H.toH_short _ _ e) (by simpa using z)) _ le_rfl

/-- Blind of `Y` does not give up. -/
noncomputable def endures (Y : Parties C N ℕ) : Choice C N → Comp (TQ C N) (TR C N) Bool := fun c =>
  onCodes W (fun _ _ _ => (fun r => !(r.1 != 0 && r.2.isNone)) <$>
    (typed W Y Good).blind c.1 c.2.1 c.2.2) c

/-- The error of `endures_le`. -/
noncomputable def qwornErr (C : Consts P) (N : Proofs P C.hashes) (φ : ℕ → ℝ≥0∞) (cp : ℕ)
    (ε : ℝ≥0∞) (T : ℕ) : ℝ≥0∞ :=
  2 * (C.seeding N).qBlindErr T T + P.blindTries * ε + min (φ (T + 3 * (1 + P.nMain +
    P.blindTries * cp) + 3 + 3 * P.nMain + P.blindTries * cp)) 1 ^ P.blindTries

theorem endures_le {Dcl Dpk ε} (hZ : (C.seeding N).Faithful Dcl Dpk ε) (hb : P.blindTries ≠ 0)
    (hf : (C.suite N).QFails φ) (hC : (C.suite N).cl.Costs cp cv) {M : Reg (TQ C N)}
    {B : (qrom (TR C N) M).Prog (Choice C N)} {T : ℕ}
    (hB : B.Cost (Sum.elim (qrom (TR C N) M).cost fun _ => 1) T) :
    Pr ((qrom _ M).run (B >>= fun c => Model.hon (endures W Good (attempts W) c))) (· = false) ≤
      qwornErr C N φ cp ε T := by
  have h1 := then_QCC hB (j := endures W Good (attempts W)) (j' := endures W Good (tapedAttempts W))
    (rel := (C.seeding N).seeded) fun c => onCodes_rel W
      (fun a b => QCC (M := M) _ _ T T (Quantum.hon a) (Quantum.hon b)) (WE.refl _).qcc c
      fun _ _ _ _ => by
        rw [Quantum.hon_map, Quantum.hon_map]; exact ((taped_attempts W).qcc W Good T ..).map _
  have h2 : RC (P.blindTries * ε) (B >>= fun c => Model.hon (endures W Good (tapedAttempts W) c))
      (B >>= fun c => Model.hon (onCodes W (fun ck t xs => up (wornBy (·.2.isSome) ck t xs)) c)) := by
    refine RC.right _ fun c => RC.subst ?_ _
    refine onCodes_rel W (RC _) (RC.refl _) c fun t xs et ex => ?_
    simp only [typed, tapedAttempts, et, ex, _root_.map_bind, ← blindN_worn (S := C.suite N) hb]
    refine ((RC.coin_drop _ _).trans ?_).mono (zero_add _).le
    have := (((blindOn_RC hZ c.1 t xs).bind (δ := 0)
      (f := fun r => Comp.pure (!(r.1 != 0 && r.2.isNone)))
      fun _ => RC.refl _).subst (C.seeding N).base).subst fun q =>
        ask (Q := TQ C N) (R := TR C N) (.inr q)
    rw [add_zero] at this
    simp only [up, liftR, Seeding.lift, subst_bind, subst_coin, map_def,
      bind_assoc', subst_pure, pure_bind', Prod.map, Option.isNone_map, id_eq] at this ⊢
    exact this
  have h3 := then_local hB (clEmb C N).keep (Emb.keep_law _)
    (j := onCodes W fun ck t xs => up (wornBy (·.2.isSome) ck t xs))
    (j' := onCodes W fun ck t xs => up (wornBy (fun _ => true) ck t xs))
    (n := 3 * (1 + P.nMain + P.blindTries * cp))
    (fun c => by unfold onCodes; split; exacts [qb_upLift (qb_wornBy hC ..), .pure _ _])
    (fun c => by unfold onCodes; split; exacts [qb_upLift (qb_wornBy hC ..), .pure _ _])
    fun c L => onCodes_rel W (fun a b => QCC _ _ _ _ (Quantum.hon (a.sim _ L))
      (Quantum.hon (b.sim _ L))) (WE.refl _).qcc c fun _ _ _ _ => wornBy_qcc hf hC ..
  refine (((h1.trans (RC.model h2)).trans h3) _).1.trans (le_of_eq ?_)
  rw [le_zero_iff.1 (((Model.Pointwise.qrom _ M).judge_le B (j₁ := fun _ => .pure ())
    (j₂ := fun _ => .pure ()) (E₁ := fun _ => False) (E₂ := fun _ => False)
    fun H _ _ _ _ c _ => le_add_right (le_of_eq ?_)).trans (by simp)), zero_add]
  · rfl
  rw [Pr_false]
  unfold onCodes; split
  · rw [eval_upDown, wornBy_true]
  · simp

/-- One for a string of the kinds that stand for the hash of a tag. -/
def tagKind (b : Bytes) : ℕ := if kindOf b = 3 ∨ kindOf b = 0x3d then 1 else 0

theorem tagKind_le (b) : tagKind b ≤ 1 := by unfold tagKind; split <;> simp

variable (C N) in
/-- Counts the queries for tags, typed or as strings. -/
noncomputable def wTag : TQ C N → ℕ := Sum.elim tagKind (Sum.elim wHt fun _ => 0)

theorem wTag_le (q : TQ C N) : wTag C N q ≤ 1 := by
  rcases q with _ | ((_ | _ | _ | _ | _ | _) | _) | _ <;> simp [wTag, wHt, tagKind_le]

theorem tag_lift {α} {c : (C.suite N).M α} {n} (h : c.Cost wHt n) :
    ((C.seeding N).lift c).Cost (Sum.elim wHt fun _ => 0) n := by
  refine Cost.subst (fun q => ?_) h
  rcases q with (_ | _ | _ | _ | _ | _) | q
  case inl.kid => exact .bind0 (Cost.ask _) fun _ => .bind0 (Cost.ask _) fun _ => Cost.ask _
  all_goals exact Cost.ask _

theorem once_attempts : (typed W (attempts W) Good).Once (wTag C N) := by
  have cl : ∀ {α} (c : Comp (C.suite N).cl.Q _ α), (liftCl c).Cost wHt 0 := fun c =>
    Cost.subst (fun q => Cost.ask (w := wHt) (.inr (.inl q))) (Cost.zero _)
  have pk : ∀ {α} (c : Comp (C.suite N).pk.Q _ α), (liftPk c).Cost wHt 0 := fun c =>
    Cost.subst (fun q => Cost.ask (w := wHt) (.inr (.inr q))) (Cost.zero _)
  have hs : ∀ (q : (C.suite N).HQ) {n}, wHt (S := C.suite N) (.inl q) ≤ n → (hash q).Cost wHt n :=
    fun q _ h => (Cost.ask (w := wHt) (.inl q)).mono h
  have ex : ∀ q, (extra (Z := C.seeding N) q).Cost (Sum.elim wHt fun _ => 0) 0 :=
    fun q => Cost.ask (w := Sum.elim wHt fun _ => 0) (.inr q)
  have lr : ∀ {α n} {c : (C.seeding N).M α}, c.Cost (Sum.elim wHt fun _ => 0) n →
      Cost (R := TR C N) (wTag C N) (liftR c) n := fun h => Cost.liftR h
  have prf : ∀ kid k t x, ((C.seeding N).wPrf W kid k t x).Cost (Sum.elim wHt fun _ => 0) 1 := by
    intro kid k t x
    unfold wPrf; split
    swap; · exact .pure ..
    refine tag_lift (.bind (m := 0) (hs _ le_rfl) fun r => ?_)
    dsimp only; split
    · refine .bind0 (hs _ le_rfl) fun _ => ?_
      split_ifs
      exacts [.pure .., (hs _ le_rfl).map _]
    · exact .pure ..
  refine ⟨wTag_le, fun s => ?_, fun k => .map (lr (.pure ..)) _, fun b r => ?_, ?_,
    fun k t xs => ?_, fun k t r => ?_, fun k t x => .map (lr ((prf ..).map _)) _,
    fun k t x y => lr ((prf ..).map _)⟩
  · simp only [typed]
    split
    · exact .pure _ _
    refine lr (.bind0 (((cost_keyGen_pt _).mono_weight ?_).map _) ?_)
    · rintro (((_ | _ | _ | _ | _ | _) | _) | _) <;> simp [wHt, wPt]
    rintro ⟨_, _ | ⟨_, _⟩⟩
    exacts [.pure _ _, .bind0 (ex _) fun _ => .pure _ _]
  · refine .map (lr (.map ?_ _)) _
    unfold wValidate; split
    swap; · exact .pure ..
    refine tag_lift (.bind0 (hs _ le_rfl) fun r => ?_)
    split
    swap; · exact .pure ..
    refine .bind0 (pk _) fun b => ?_
    split_ifs
    exacts [.bind0 (hs _ le_rfl) fun _ => .pure .., .pure ..]
  · rintro (_ | st) r
    · exact .pure ..
    refine .map (lr (.map ?_ _)) _
    unfold wFinalize; split
    swap; · exact .pure ..
    refine tag_lift (.bind0 ?_ fun b => ?_)
    · unfold accept; split_ifs
      exacts [.pure .., .pure .., .bind0 (hs _ le_rfl) fun _ => .pure ..]
    · split_ifs
      · refine .map ((cost_forFin (m := 0) fun _ => ?_).mono (by simp)) _
        exact hs _ le_rfl
      · exact .pure ..
  · refine .bind0 (Cost.coin _ 0) fun rnd => .map (lr ?_) _
    simp only [attempts, wBlind]; split
    swap; · exact .pure ..
    refine .map (.bind0 ?_ fun ts => tag_lift ?_) _
    · refine .bind0 (ex _) fun _ => .bind0 ?_ fun _ => ?_ <;>
        exact cost_forFin (m := 0) fun _ => ex _
    refine .bind (m := 0) (hs _ le_rfl) fun r => ?_
    split
    swap; · exact .pure ..
    refine .bind0 (cost_forFin (m := 0) fun _ => (hs _ le_rfl).map _) fun x => ?_
    split_ifs
    exacts [.pure .., cl _]
  · refine lr (.map ?_ _)
    unfold wEvaluate; split
    swap; · exact .pure ..
    refine .map (tag_lift (.bind (m := 0) (hs _ le_rfl) fun r => ?_)) _
    split
    swap; · exact .pure ..
    refine .bind0 (cl _) fun b => ?_
    split_ifs
    swap; · exact .pure ..
    refine .map ?_ _
    unfold respond; dsimp only; split_ifs
    exacts [.pure .., .bind0 (hs _ le_rfl) fun _ => .pure ..]

theorem claim_apart_w (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) {M : Reg Bytes} {κ α}
    (B : (qromT β M).Prog κ) {j : κ → Comp (TQ C N) (TR C N) α} (hj : ∀ k, (j k).Cost wStr 0)
    {w : TQ C N → ℕ} (h1 : ∀ q, w q ≤ 1) (h2 : ∀ x, w (.inr x.1) ≤ w (.inl (β.enc x))) {m}
    (hB : B.Cost (Sum.elim (qromT β M).cost w) m) :
    ∃ B' : (qromI β M).Prog κ, B'.Cost (Sum.elim (qromI β M).cost w) m ∧
      (qromT β M).run (B >>= fun k => Model.hon (j k)) =
        (qromI β M).run (B' >>= fun k => Model.hon (j k)) := by
  refine ⟨Prod.fst <$> Comp.sim (viaProg (apart β)) B [], (Cost.sim ?_ hB _).map _, ?_⟩
  · rintro (o | q | q) L
    · refine (((apart β).step_cost (.inl o) L).mono_weight ?_).mono ?_
      · rintro ((_ | _) | _); exacts [le_rfl, le_rfl, h1 _]
      · cases o <;> exact le_rfl
    · refine Cost.liftR (cost_keepL (w := Sum.elim w fun _ => 0) _ ?_ L)
      refine Cost.subst (w := Sum.elim (fun x => w (.inr x)) fun _ => 0) (by rintro (_ | _) <;> exact Cost.ask _) ?_
      simp only [toLocal]
      cases e : β.dec q with
      | none => exact (Cost.ask _).mono (Nat.zero_le _)
      | some x =>
        obtain rfl : β.enc x = q := (β.enc_inj.isPartialInv x q).1 e
        refine Cost.mono (Cost.bind (n := w (.inr x.1)) (m := 0) ?_ fun _ => Cost.map ?_ _) (h2 x) <;>
          exact Cost.ask _
    · exact (Cost.ask _).map _
  rw [via_prog (raises_bridge β)]
  congr 1
  erw [sim_bind, _root_.map_bind, bind_map_left]
  congr 1; funext o
  erw [viaProg_hon _ _ (hj _), Functor.map_map]
  exact id_map _

/-- A tag without a short lift. -/
def badTag : ∀ q, TR C N q → Prop
  | .inr (.inl (.inl (.ht ..))), r => (C.suite N).H.toH r = none
  | _, _ => False

variable (T : Setting C N) {M : Reg Bytes}

theorem Setting.q_tiredCore (hb : P.blindTries ≠ 0) (hf : (C.suite N).QFails φ) {cB}
    (hB : ∀ k t xs, (T.sch.blind k t xs).QBound cB) :
    T.sch.fresh.TiredCore (· != 0) (T.qmodel M) fun qH n =>
      n * qwornErr C N φ T.cp T.ε (qH + cB * n) := by
  refine tiredCore_of_one (S := T.sch.fresh) hB fun B q h => ?_
  obtain ⟨B', h', eq⟩ := claim_apart T.β ((·.getD noChoice) <$> B)
    (j := endures T.W T.Good (attempts T.W)) (fun c => by
      unfold endures onCodes; split
      exacts [((free_typed T.W T.Good _).blind ..).map _, .pure _ _]) (h.map _)
  refine le_trans ?_ ((congrArg (Pr · _) eq).trans_le
    (endures_le T.W T.Good T.faithful hb hf T.costCl h'))
  erw [bind_map_left]
  refine ((T.qpointwise M).judge_le B (E₁ := (· = false))
    (j₁ := fun c => endures T.W T.Good (attempts T.W) (c.getD noChoice))
    (j₂ := fun _ => .pure ()) (E₂ := fun _ => False) fun H _ _ _ _ c _ => le_add_right ?_).trans (by rw [Pr_false, add_zero])
  rcases c with _ | ⟨ck, t, xs⟩
  · simp [rested]
  simp only [endures, onCodes]
  split
  · exact le_rfl
  rename_i h
  refine (pr_eq_zero fun b m => ?_).le.trans zero_le
  obtain ⟨r, m0, rfl⟩ := may_map m
  obtain ⟨rnd, -, m1⟩ := may_bind m0
  obtain ⟨r, m2, rfl⟩ := may_map m1
  have m3 := may_liftR m2
  simp only [attempts, wBlind] at m3
  split at m3
  · exact (h _ _ (by assumption) (by assumption)).elim
  · cases may_pure m3; simp

theorem Setting.tag_enc (x) : wTag C N (.inr x.1) ≤ wTag C N (.inl (T.β.enc x)) := by
  rcases x with ⟨(q | q | q) | q, i⟩
  rotate_left
  iterate 3 simp [wTag, wHt]
  have hx := C.hTag_mem N ⟨q, i⟩
  have k : kindOf (T.β.enc ⟨.inl (.inl q), i⟩) = (C.hTag N ⟨q, i⟩).1 :=
    kindOf_eq T.fits.id (by have := hx.1; simp at this; omega) hx.2 (C.wordAt_hEnc N T.E.w ⟨q, i⟩)
  rw [wTag, Sum.elim_inl, tagKind, k]
  rcases q with _ | _ | _ | _ | _ | _
  case ht => cases i <;> simp [Consts.hTag, wHt]
  all_goals simp [wHt]

theorem Setting.q_tag {e} (ht : (C.suite N).TagFails e)
    {B : (T.qmodel M).Prog (Option T.sch.fresh.Claim)} {h}
    (hB : B.Cost (Sum.elim (T.qmodel M).cost (wTag C N)) h) :
    Pr ((T.qmodel M).run (B >>= fun c => Model.hon (T.sch.fresh.tagJudge T.ok T.lstF c)))
      (· = false) ≤ 8 * (h + 1 : ℕ) ^ 2 * e := by
  classical
  let nm : Option T.sch.fresh.Claim → TQ C N := fun c => (c.bind fun c =>
    (partialInv T.W.tag c.2.1).map fun t => .inr (.inl (.inl (.ht c.1.1.1.kid t)))).getD
      (.inr (.inr (.ktape (default : Digest))))
  let j : TQ C N → Comp (TQ C N) (TR C N) (Σ q, TR C N q) := fun q => (⟨q, ·⟩) <$> ask q
  obtain ⟨B', h', eq⟩ := claim_apart_w T.β B (j := fun c => j (nm c)) (fun c => by
    refine Cost.map ((Cost.ask _).mono ?_) _
    simp only [nm]
    rcases c with _ | c
    · rfl
    · simp only [Option.bind_some]; cases partialInv T.W.tag c.2.1 <;> rfl) wTag_le T.tag_enc hB
  refine le_trans ?_ ((congrArg (Pr · fun e => badTag e.1 e.2) eq).trans_le ?_)
  · refine ((T.qpointwise M).judge_le B (j₁ := fun c => j (nm c)) (E₁ := fun e => badTag e.1 e.2)
      (j₂ := fun _ => .pure ()) (E₂ := fun _ => False)
      fun H _ _ _ _ c _ => le_add_right ?_).trans (by rw [Pr_false, add_zero])
    rcases c with _ | c <;> simp only [tagJudge]
    · simp
    split_ifs with k
    swap; · simp
    obtain ⟨⟨t, ht'⟩, -⟩ := T.ok_iff.1 k
    have l : ¬ 65535 ≤ c.2.2.length := not_le.2 (k.2.2.2 _
      (List.mem_replicate.2 ⟨T.W_ok.main.ne', rfl⟩))
    have kr : Injective (kref C) := fun _ _ h => encD_injective (List.cons.inj h).2
    have kp : partialInv (kref C) (T.sch.fresh.ref c.1.1) = some c.1.1.1.kid := partialInv_left kr _
    simp only [Setting.lstF, Setting.lst, lastT, ← ht', kp, partialInv_left T.inj.tag _, l, if_false,
      nm, j, Option.bind_some, Option.map_some, Option.getD_some, eval_map, Pr_map]
    erw [eval_upDown, eval_hash]
    simp [badTag, down]
  have := hit_output_rel (bad := badTag) (rel := fun q => wTag C N q = 1) (m := e) ?_ ?_
    (c := nm <$> B') (T := h) (((Claim.cost_weight' h').mono_weight ?_).map _)
  · erw [bind_map_left] at this; exact this
  · rintro (_ | ((_ | _ | _ | _ | _ | _) | _) | _) _ h <;> first | rfl | exact h.elim
  · rintro (_ | ((_ | _ | _ | _ | _ | _) | _) | _)
    case inr.inl.inl.ht => exact ht
    all_goals exact (pr_eq_zero fun _ _ h => by simp [badTag] at h).le.trans zero_le
  · rintro ((_ | _) | q)
    exacts [le_rfl, le_rfl, by simp only [weight]; split <;> omega]

end Final
end Sylvanite
