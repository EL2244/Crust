import Nunatak.Engine.Proof.Slips.SignerStep
/-! # A step under other coins

Change the coins of the hidden seeds and the weights, move the pads and the parts to match, and take a step: the result is
the step's own result, moved in the same way, if the change keeps what the step reads. -/
noncomputable section
namespace Nunatak.Engine.Slips.Signer
open Classical Function Common Nunatak.Protocol Nunatak.Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {α : Type}

/-! ## Roles -/
theorem request_plan {r : Run F M} {rq : Request} (h : r.request F M = some rq) : rq.plan = r.plan := by
  unfold Run.request at h
  rcases ho : r.other with _ | o
  · simp [ho] at h
  · simp only [ho, Option.map_some, Option.some.injEq] at h
    subst h; split_ifs <;> rfl
theorem at_iff {c : Corruption} (hc : c.active = true) (roles : Roles) (ρ : Role) : c.At roles ρ ↔ hiddenKey c (roles ρ) := by
  rw [hidden_iff c hc, Corruption.At, Corruption.role, Equiv.symm_apply_eq]
  exact ⟨fun h => h.2.symm, fun h => ⟨hc, h.symm⟩⟩
theorem lacking_pieceOf (i : Signer) : lacking (pieceOf i) = roleOf (1 - i) := by fin_cases i <;> rfl
theorem lacking_pieceOf' (i : Signer) : lacking (pieceOf (1 - i)) = roleOf i := by fin_cases i <;> rfl

/-! ## The seeds under the change -/
/-- A table of coins, by name and signer. -/
abbrev CoinTab (F : Field₂) := Sid → Signer → Coins F
/-- The hidden seeds with new coins and moved pads. -/
def tweakAll (Cn : CoinTab F) (Δ : Sid → Pd F) (Θ : Seeds F M) : Seeds F M := fun k => tweak (Cn k) (Δ k) (Θ k)
variable (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) (Θ : Seeds F M) (Cn : CoinTab F)
  (Δ : Sid → Pd F)
theorem view_strip (p : Party) (k : Sid) : strip (viewOf c Fpr key (tweakAll Cn Δ Θ) p k) = strip (viewOf c Fpr key Θ p k) := by
  unfold viewOf; split_ifs <;> rfl
theorem fam_strip (rq : Request) (sd : Sid) :
    stripAll (fam (viewOf c Fpr key (tweakAll Cn Δ Θ)) rq sd) = stripAll (fam (viewOf c Fpr key Θ) rq sd) :=
  funext fun _ => funext fun _ => view_strip ..
theorem fam_known {Θ' : Seeds F M} {rq : Request} {K : Piece} (h : ¬ hiddenKey c (rq.plan.roles (lacking K))) (sd s' : Sid) :
    fam (viewOf c Fpr key Θ') rq sd K s' = fam (viewOf c Fpr key Θ) rq sd K s' := by simp only [fam, viewOf, if_neg h]
theorem fam_hidden {rq : Request} {K : Piece} (h : hiddenKey c (rq.plan.roles (lacking K))) (sd : Sid) :
    fam (viewOf c Fpr key Θ) rq sd K sd = Θ sd := by simp only [fam_self, viewOf, if_pos h]
theorem keysOf_strip (K : Piece) (u : Seed F M) : keysOf K (strip u) = keysOf K u := rfl
theorem notes_same (rq : Request) (sd : Sid) (st : RandState F M) :
    notes c (viewOf c Fpr key (tweakAll Cn Δ Θ)) rq sd st = notes c (viewOf c Fpr key Θ) rq sd st := by
  have k : ∀ p st, note c p (some rq) sd (viewOf c Fpr key (tweakAll Cn Δ Θ) p sd) st =
      note c p (some rq) sd (viewOf c Fpr key Θ p sd) st := fun p st => by
    unfold note
    dsimp only
    rw [← keysOf_strip, view_strip, keysOf_strip]
  simp only [notes, k]
theorem readZ_shift (rq : Request) (sd : Sid) (z : RState F M) (st : RandState F M) :
    readZ c (viewOf c Fpr key (tweakAll Cn Δ Θ)) rq sd (shiftZ c Δ z) st = shiftZ c Δ (readZ c (viewOf c Fpr key Θ) rq sd z st) := by
  rw [readZ, readZ, shiftZ_keyCheck, known_same c Δ (fam_strip c Fpr key Θ Cn Δ rq sd), notes_same]
/-- An answer with the engine's state moved. -/
def moved (r : α × RState F M × RandState F M) : α × RState F M × RandState F M := (r.1, shiftZ c Δ r.2.1, r.2.2)

/-! ## After a body -/
section After
variable {seed seed' : Family F M} (e : stripAll seed' = stripAll seed) (rq : Request) (sd : Sid) (z : RState F M) (r : Run F M)
  (P : Part F M) (d : Pd F) (b : Body F) (o : Option (Option (Body F) × Bool)) (st : RunState F M) (hx : st.part = r.st.part)
  (hk : (seed' (pieceOf (1 - r.me)) sd).coins r.me = (seed (pieceOf (1 - r.me)) sd).coins r.me)
include e hx hk
theorem noted_same (A : Mat) :
    noted c A seed' rq sd (shiftZ c Δ z) (shiftRun c Δ r) (fixPart d P) b (o, { st with part := (shiftRun c Δ r).st.part }) =
      shiftZ c Δ (noted c A seed rq sd z r P b (o, st)) := by
  have e₁ : ({ shiftRun c Δ r with st := { st with part := (shiftRun c Δ r).st.part } } : Run F M) =
      shiftRun c Δ { r with st := st } := by
    unfold shiftRun; dsimp only; rw [hx]; rfl
  unfold noted
  dsimp only
  rw [shiftZ_slip, shiftZ_slip, shiftZ_slip, e₁, falseSignerAt_same c Δ e, propext (falseDealerAt_same c Δ e A z rq sd _ P d)]
  exact congrArg (fun x => (((shiftZ c Δ z).slip .coin (o.isSome ∧ ¬ ∀ y ∈ b.coin, y.1 = shown x _)).slip _ _).slip _ _) hk
theorem afterTake_same (a : Rho × Mat) (piece : Party → ModPair) (es : RandState F M) (i : ℕ) :
    afterTake c a piece seed' rq sd (shiftZ c Δ z) es i (shiftRun c Δ r) (fixPart d P) b
      (o, { st with part := (shiftRun c Δ r).st.part }) = moved c Δ (afterTake c a piece seed rq sd z es i r P b (o, st)) := by
  have e₁ : ran (shiftRun c Δ r) { st with part := (shiftRun c Δ r).st.part } = shiftRun c Δ (ran r st) := by
    unfold shiftRun ran; dsimp only; rw [hx]; rfl
  have e₂ : ∀ y : RState F M, (shiftZ c Δ y).keep (shiftRun c Δ (ran r st)) (Run.inputs F M a.2 (shiftRun c Δ r) rq sd seed') =
      shiftZ c Δ (y.keep (ran r st) (Run.inputs F M a.2 r rq sd seed)) := fun y => by
    obtain ⟨N, x, x', rfl, rfl⟩ := exists_dressAll e; rfl
  unfold afterTake
  dsimp only
  rw [noted_same c Δ e rq sd z r P d b o st hx hk, e₁, ← shiftZ_setRun, e₂]
  rcases o with _ | o
  · dsimp only
    by_cases k : r.st.mine = []
    · rw [if_pos k, if_pos (by exact k)]; rfl
    · rw [if_neg k, if_neg (by exact k)]; rfl
  · dsimp only
    by_cases k : st.delivered
    · rw [if_pos k, if_pos (by exact k)]
      generalize RState.keep _ _ _ = y
      by_cases k' : y.ready c rq sd
      · rw [if_pos k', if_pos ((shiftZ_ready c Δ y rq sd).2 k'), records_same c Δ e]; rfl
      · rw [if_neg k', if_neg fun h => k' ((shiftZ_ready c Δ y rq sd).1 h)]; rfl
    · rw [if_neg k, if_neg (by exact k)]; rfl
end After

theorem lift_map (W : World) {β : Type} (f : α → β) (p : Ask F M α) : lift W (f <$> p) = f <$> lift W p := via_map ..
theorem map_congr_of {Q β : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} {f g : α → β} (h : Leaves P p)
    (e : ∀ a, P a → f a = g a) : f <$> p = g <$> p := seq_congr_of h fun a ha => congrArg Prog.ret (e a ha)
theorem sub_five {a b c d : Type} [Sub a] [AddCommGroup b] [AddCommGroup c] [Sub d] (x : b × c) (p q : a × b × c × d) :
    p - (q.1, q.2.1 - x.1, q.2.2.1 - x.2, q.2.2.2) = ((p - q).1, (p - q).2.1 + x.1, (p - q).2.2.1 + x.2, (p - q).2.2.2) := by
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> simp [sub_add]
theorem sub_six {e a b c d : Type} [Sub e] [Sub a] [AddCommGroup b] [AddCommGroup c] [Sub d] (x : b × c)
    (p q : e × a × b × c × d) : p - (q.1, q.2.1, q.2.2.1 - x.1, q.2.2.2.1 - x.2, q.2.2.2.2) =
      ((p - q).1, (p - q).2.1, (p - q).2.2.1 + x.1, (p - q).2.2.2.1 + x.2, (p - q).2.2.2.2) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))) <;> simp [sub_add]
theorem unpad_tweak (rq : Request) (cn : Signer → Coins F) (d : Pd F) (u : Seed F M) (x : Part F M) :
    unpad rq (tweak cn d u) x = shiftPart d (unpad rq u x) := by
  rcases x with p | p
  · exact congrArg (fun y : PartOne F M => (Sum.inl (y.restrict rq) : Part F M)) (sub_five d p u.padOne)
  · exact congrArg (fun y : PartTwo F M => (Sum.inr (y.restrict rq) : Part F M)) (sub_six d p _)

variable [EarlyRule] (W : World) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (Wt Wn : Wts F)
/-- The coins of the other signer's proof, for a run under its name. -/
def runCoins (r : Run F M) (sd : Sid) : Coins F := (viewOf c Fpr key Θ (r.plan.roles (roleOf (1 - r.me))) sd).coins (1 - r.me)
omit [EarlyRule] in
theorem coinsOf_inputs {r : Run F M} {rq : Request} (hq : r.request F M = some rq) (A : Mat) (sd : Sid) :
    coinsOf (Run.inputs F M A r rq sd (fam (viewOf c Fpr key Θ) rq sd)) = runCoins c Fpr key Θ r sd := by
  show (fam _ rq sd (pieceOf r.me) sd).coins (1 - r.me) = _
  rw [fam_self, lacking_pieceOf, request_plan hq]; rfl
/-- The count of openings of a plan. -/
def totalOf (p : Plan) : ℕ := (if 0 < p.fresh then 16 else 0) + 15
omit [EarlyRule] in
theorem total_inputs {r : Run F M} {rq : Request} (hq : r.request F M = some rq) (A : Mat) (sd : Sid) (seed : Family F M) :
    (Run.inputs F M A r rq sd seed).total = totalOf r.plan := by rw [← request_plan hq]; rfl
/-- The change keeps what run `r` reads when it takes the body `b` under the name `sd`. -/
structure Keeps (r : Run F M) (sd : Sid) (b : Body F) : Prop where
  last : b.level.isSome → (Inputs.levelsIn r.st).length = 4 →
    runCoins c Fpr key (tweakAll Cn Δ Θ) r sd = runCoins c Fpr key Θ r sd ∧ (shiftOf c Δ r).1 = 0 ∧
      Wn (runCoins c Fpr key Θ r sd).1 = Wt (runCoins c Fpr key Θ r sd).1
  next : Shows (totalOf r.plan) (addBody r.st b) →
    shown (runCoins c Fpr key (tweakAll Cn Δ Θ) r sd) (nextCoin r.st) = shown (runCoins c Fpr key Θ r sd) (nextCoin r.st) ∧
      (shiftOf c Δ r).2 (nextCoin r.st) = 0
  own : Wn (firstIn (addBody r.st b)) = Wt (firstIn (addBody r.st b))
theorem takeBody_comm (hc : c.active = true) {r : Run F M} (hh : ¬ c.At r.plan.roles (roleOf r.me)) (b : Body F)
    (hk : ∀ rq sd P, r.request F M = some rq → r.sid = some sd → r.st.part = some P → ¬ r.st.failed ∧ ¬ r.done →
      Keeps c Fpr key Θ Cn Δ Wt Wn r sd b) (z : RState F M) (i : ℕ) (st : RandState F M) :
    (shiftZ c Δ z).takeBody (eagerHook c W a s piece (viewOf c Fpr key (tweakAll Cn Δ Θ)) Wn) a.2 c piece i (shiftRun c Δ r) b st =
      moved c Δ <$> z.takeBody (eagerHook c W a s piece (viewOf c Fpr key Θ) Wt) a.2 c piece i r b st := by
  by_cases h : ∃ rq sd P, r.request F M = some rq ∧ r.sid = some sd ∧ r.st.part = some P ∧ ¬ r.st.failed ∧ ¬ r.done
  · obtain ⟨rq, sd, P, hq, hs, hp, hl⟩ := h
    have k := hk rq sd P hq hs hp hl
    have e := fam_strip c Fpr key Θ Cn Δ rq sd
    have hp' : (shiftRun c Δ r).st.part = some (shiftPart (shiftOf c Δ r) P) := congrArg (Option.map _) hp
    rw [takeBody_eager c W a s piece _ _ (r := shiftRun c Δ r) hq hs hp' hl, takeBody_eager c W a s piece _ _ hq hs hp hl,
      readZ_shift, notes_same]
    have t := take_same (inputs_same e a.2 r rq sd) P (Inputs.otherFromPart P + shiftOf c Δ r) r.st (shiftRun c Δ r).st.part Wt Wn b
      (fun h₁ h₂ => by
        rw [coinsOf_inputs c Fpr key _ hq, coinsOf_inputs c Fpr key _ hq, Prod.fst_add, (k.last h₁ h₂).2.1, add_zero]
        exact ⟨(k.last h₁ h₂).1, rfl, (k.last h₁ h₂).2.2⟩)
      (fun h₁ => by
        rw [total_inputs hq] at h₁
        rw [coinsOf_inputs c Fpr key _ hq, coinsOf_inputs c Fpr key _ hq, Prod.snd_add, Pi.add_apply, (k.next h₁).2, add_zero]
        exact ⟨(k.next h₁).1, rfl⟩) k.own
    refine (congrArg (fun p => _ <$> lift W p) t).trans ?_
    rw [lift_map, Functor.map_map, Functor.map_map]
    refine map_congr_of (lv_via (take_leaves Wt _ P r.st b) _) fun x hx => ?_
    refine afterTake_same c Δ e rq sd _ r P _ b x.1 x.2 ?_ ?_ a piece _ i
    · rcases hx with hx | hx
      · rw [hx]
      · exact hx.part
    · rw [fam_known c Fpr key Θ]
      rw [lacking_pieceOf', request_plan hq, ← at_iff hc]; exact hh
  · rw [takeBody_idle c W a s piece _ _ h, takeBody_idle c W a s piece _ _ (r := shiftRun c Δ r)]
    · rfl
    · rintro ⟨rq, sd, P, hq, hs, hp, hl⟩
      obtain ⟨P', hp', -⟩ := Option.map_eq_some_iff.1 hp
      exact h ⟨rq, sd, P', hq, hs, hp', hl⟩

omit [EarlyRule] in
theorem partRest_comm (hc : c.active = true) {r : Run F M} {rq : Request} {sd : Sid} (hq : r.request F M = some rq)
    (hs : r.sid = some sd) (h₁ : r.st.mine = []) (h₂ : r.st.theirs = []) (i : ℕ) (x : Part F M) (mac : B32)
    (z : RState F M) (st : RandState F M) :
    partRest c W a Wn (fam (viewOf c Fpr key (tweakAll Cn Δ Θ)) rq sd) i (shiftRun c Δ r) rq sd x mac (shiftZ c Δ z) st =
      moved c Δ <$> partRest c W a Wt (fam (viewOf c Fpr key Θ) rq sd) i r rq sd x mac z st := by
  have e := fam_strip c Fpr key Θ Cn Δ rq sd
  have e₁ : unpad rq (fam (viewOf c Fpr key (tweakAll Cn Δ Θ)) rq sd (pieceOf r.me) sd) x =
      shiftPart (shiftOf c Δ r) (unpad rq (fam (viewOf c Fpr key Θ) rq sd (pieceOf r.me) sd) x) := by
    have k : hiddenKey c (rq.plan.roles (lacking (pieceOf r.me))) ↔ Watched c r := by
      rw [lacking_pieceOf, request_plan hq, ← at_iff hc]; rfl
    by_cases w : Watched c r
    · rw [fam_hidden c Fpr key _ (k.2 w), fam_hidden c Fpr key _ (k.2 w), shiftOf, if_pos w, hs]
      exact unpad_tweak ..
    · rw [fam_known c Fpr key Θ fun h => w (k.1 h), shiftOf, if_neg w, shiftPart_zero]
  have e₂ : (fam (viewOf c Fpr key (tweakAll Cn Δ Θ)) rq sd (pieceOf r.me) sd).linkMac =
      (fam (viewOf c Fpr key Θ) rq sd (pieceOf r.me) sd).linkMac := by
    have := congrArg Seed.linkMac (congrFun (congrFun e (pieceOf r.me)) sd)
    exact this
  have eI := inputs_same e a.2 r rq sd
  generalize fam (viewOf c Fpr key (tweakAll Cn Δ Θ)) rq sd = seed' at *
  generalize fam (viewOf c Fpr key Θ) rq sd = seed at *
  unfold partRest
  refine seq_map (congrArg (fun k => lift W (ask' (.mac k (macIn x)))) e₂) fun mac' => ?_
  show (if mac = mac' ∧ (Part.tags F M (unpad rq (seed' (pieceOf r.me) sd) x)).isSome then
    lift W (Inputs.digests _ (unpad rq (seed' (pieceOf r.me) sd) x)) >>= fun gs => if r.me = 0 then
      _ <$> lift W ((Inputs.send _ (unpad rq (seed' (pieceOf r.me) sd) x)
        { r.st with part := some (unpad rq (seed' (pieceOf r.me) sd) x) }).via _)
      else pure (_, RState.setRun _ i { shiftRun c Δ r with
        st := { r.st with part := some (unpad rq (seed' (pieceOf r.me) sd) x) }, gs := some gs }, st) else _) =
    moved c Δ <$> (if mac = mac' ∧ (Part.tags F M (unpad rq (seed (pieceOf r.me) sd) x)).isSome then
    lift W (Inputs.digests _ (unpad rq (seed (pieceOf r.me) sd) x)) >>= fun gs => if r.me = 0 then
      _ <$> lift W ((Inputs.send _ (unpad rq (seed (pieceOf r.me) sd) x)
        { r.st with part := some (unpad rq (seed (pieceOf r.me) sd) x) }).via _)
      else pure (_, RState.setRun _ i { r with
        st := { r.st with part := some (unpad rq (seed (pieceOf r.me) sd) x) }, gs := some gs }, st) else _)
  rw [e₁]
  generalize unpad rq (seed (pieceOf r.me) sd) x = P
  have ez : (shiftZ c Δ z).slip .part (mac = mac' ∧ ¬ Given c (shiftZ c Δ z) rq sd x mac) =
      shiftZ c Δ (z.slip .part (mac = mac' ∧ ¬ Given c z rq sd x mac)) := (shiftZ_slip ..).symm
  rw [ez]
  generalize z.slip .part _ = y
  refine ite_map (by rw [shiftPart, tags_fix]) (fun _ => ?_) fun _ => ?_
  · refine seq_map (congrArg (lift W) (digests_same eI P _)) fun gs => ite_map Iff.rfl (fun _ => ?_) fun _ => ?_
    · have t := send_same eI P (Inputs.otherFromPart P + shiftOf c Δ r) { r.st with part := some P }
        (some (shiftPart (shiftOf c Δ r) P)) Wt Wn h₂
      refine (congrArg (fun p => _ <$> lift W p) t).trans ?_
      rw [lift_map, Functor.map_map, Functor.map_map]
      refine map_congr_of (lv_via (lv_via (send_leaves _ P { r.st with part := some P } h₂ h₁) _) _) fun w hw => ?_
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      refine Eq.trans ?_ (shiftZ_setRun ..).symm
      refine congrArg ((shiftZ c Δ y).setRun i) ?_
      unfold shiftRun; dsimp only; rw [hw.2.1]; rfl
    · exact congrArg pure (Prod.ext rfl (Prod.ext
        (shiftZ_setRun c Δ y i { r with st := { r.st with part := some P }, gs := some gs }).symm rfl))
  · exact congrArg pure (Prod.ext rfl (Prod.ext (shiftZ_setRun c Δ y i { r with st := { r.st with failed := true } }).symm rfl))

/-! ## The dealer's answer -/
/-- The signer that the corrupt party is, when it is no dealer. -/
def proverOf (roles : Roles) : Signer := if c.role roles = 1 then 0 else 1
omit [EarlyRule] in
theorem at_proverOf (hc : c.active = true) {roles : Roles} (h : ¬ c.At roles 0) (j : Signer) :
    c.At roles (roleOf j) ↔ j = proverOf c roles := by
  have h' : c.role roles ≠ 0 := fun e => h ⟨hc, e⟩
  unfold proverOf Corruption.At
  generalize c.role roles = ρ at *
  fin_cases ρ <;> fin_cases j <;> simp_all
/-- The seed of the weights of the honest signer's proof, which the corrupt signer holds. -/
def knownAt (rq : Request) (sd : Sid) : F.E :=
  ((Fpr (key (rq.plan.roles (roleOf (1 - proverOf c rq.plan.roles)))) sd).coins (1 - proverOf c rq.plan.roles)).1
/-- The dealer's pair and tags on the corrupt signer's proof. -/
def truePair (A : Mat) (Wt : Wts F) (rq : Request) (sd : Sid) : Pd F :=
  plain A rq sd (fam (viewOf c Fpr key Θ) rq sd) Wt (proverOf c rq.plan.roles)
omit [EarlyRule] in
theorem plain_same {seed seed' : Family F M} (e : stripAll seed' = stripAll seed) (A : Mat) (rq : Request) (sd : Sid) (j : Signer)
    (h : coinsFor sd seed' j = coinsFor sd seed j) (w : Wn (coinsFor sd seed j).1 = Wt (coinsFor sd seed j).1) :
    plain A rq sd seed' Wn j = plain A rq sd seed Wt j := by
  unfold plain
  dsimp only
  rw [ownTables_same e, h, w]
  obtain ⟨N, x, x', rfl, rfl⟩ := exists_dressAll e
  rfl
omit [EarlyRule] in
theorem padPart_tweak {seed seed' : Family F M} (rq : Request) (sd : Sid) (j : Signer) {cn : Signer → Coins F} {d : Pd F}
    (h : seed' (pieceOf (1 - j)) sd = tweak cn d (seed (pieceOf (1 - j)) sd)) :
    padPart rq sd seed' j = fixPart (Inputs.otherFromPart (padPart rq sd seed j) - d) (padPart rq sd seed j) := by
  fin_cases j
  · exact congrArg (fun u : Seed F M => (Sum.inr (u.padTwo _ _) : Part F M)) h
  · exact congrArg (fun u : Seed F M => (Sum.inl u.padOne : Part F M)) h
omit [EarlyRule] in
theorem padPart_same {seed seed' : Family F M} (rq : Request) (sd : Sid) (j : Signer)
    (h : seed' (pieceOf (1 - j)) sd = seed (pieceOf (1 - j)) sd) : padPart rq sd seed' j = padPart rq sd seed j := by
  fin_cases j
  · exact congrArg (fun u : Seed F M => (Sum.inr (u.padTwo _ _) : Part F M)) h
  · exact congrArg (fun u : Seed F M => (Sum.inl u.padOne : Part F M)) h
omit [EarlyRule] in
theorem tags_same (rq : Request) (sd : Sid) (K : Piece) : (fam (viewOf c Fpr key (tweakAll Cn Δ Θ)) rq sd K sd).requestTag =
    (fam (viewOf c Fpr key Θ) rq sd K sd).requestTag := by
  have := congrArg Seed.requestTag (congrFun (congrFun (fam_strip c Fpr key Θ Cn Δ rq sd) K) sd)
  exact this
omit [EarlyRule] in
theorem dealRest_comm (hc : c.active = true) {rq : Request} (hd : ¬ c.At rq.plan.roles 0) (t₁ t₂ : B32) (sd : Sid)
    (h : t₁ = (fam (viewOf c Fpr key Θ) rq sd 0 sd).requestTag 0 ∧ t₂ = (fam (viewOf c Fpr key Θ) rq sd 1 sd).requestTag 1 →
      Δ sd = truePair c Fpr key (tweakAll Cn Δ Θ) a.2 Wn rq sd - truePair c Fpr key Θ a.2 Wt rq sd)
    (w : Wn (knownAt c Fpr key rq sd) = Wt (knownAt c Fpr key rq sd)) (z : RState F M) (st : RandState F M) :
    dealRest c W a piece (viewOf c Fpr key (tweakAll Cn Δ Θ)) Wn rq t₁ t₂ sd (shiftZ c Δ z) st =
      moved c Δ <$> dealRest c W a piece (viewOf c Fpr key Θ) Wt rq t₁ t₂ sd z st := by
  have e := fam_strip c Fpr key Θ Cn Δ rq sd
  unfold dealRest
  dsimp only
  rw [← shiftZ_named, readZ_shift, notes_same, tags_same, tags_same]
  refine ite_map Iff.rfl (fun k => ?_) fun _ => rfl
  rw [dealer_same a.2 rq sd e Wt Wn, Functor.map_map]
  · rfl
  intro j
  have hid : hiddenKey c (rq.plan.roles (lacking (pieceOf (1 - j)))) ↔ j = proverOf c rq.plan.roles := by
    rw [lacking_pieceOf', ← at_iff hc, at_proverOf c hc hd]
  by_cases hj : j = proverOf c rq.plan.roles
  · rw [padPart_tweak rq sd j (cn := Cn sd) (d := Δ sd) (seed := fam (viewOf c Fpr key Θ) rq sd)
      (by rw [fam_hidden c Fpr key _ (hid.2 hj), fam_hidden c Fpr key _ (hid.2 hj)]; rfl), h k, truePair, truePair, ← hj]
    congr 1; abel
  · have k₁ := fam_known c Fpr key Θ (Θ' := tweakAll Cn Δ Θ) (fun h => hj (hid.1 h)) sd sd
    have ej : j = 1 - proverOf c rq.plan.roles := by
      revert hj; generalize proverOf c rq.plan.roles = i; fin_cases i <;> fin_cases j <;> simp
    have k₂ : (coinsFor sd (fam (viewOf c Fpr key Θ) rq sd) j).1 = knownAt c Fpr key rq sd := by
      rw [coinsFor, fam_self, viewOf, if_neg fun h => hj (hid.1 h), lacking_pieceOf', knownAt, ← ej]
    rw [padPart_same rq sd j k₁, plain_same Wt Wn e a.2 rq sd j (congrArg (·.coins j) k₁) (by rw [k₂]; exact w),
      add_sub_cancel_left, fixPart_self]

/-! ## Every other step -/
/-- The body that a run takes from the other signer's run, if that run has sent it. -/
def relayed (z : RState F M) (r : Run F M) (sd : Sid) : Option (Body F) :=
  (z.runs.find? fun r' => r'.me = 1 - r.me ∧ r'.sid = some sd).bind fun r' => r'.st.mine[r.st.theirs.length]?
/-- The change keeps what the step `x` reads. For the dealer's answer it is stated apart. -/
def Reads (z : RState F M) : FAsk F M W → Prop
  | .inl (.inr (.weights y)) => Wn y = Wt y
  | .inr (.deal ..) => False
  | .inr (.body i b) => ∀ r rq sd P, z.runs[i]? = some r → Watched c r → r.request F M = some rq → r.sid = some sd →
      r.st.part = some P → ¬ r.st.failed ∧ ¬ r.done → Keeps c Fpr key Θ Cn Δ Wt Wn r sd b
  | .inr (.relay i) => ∀ r sd b, z.runs[i]? = some r → ¬ Watched c r → r.sid = some sd → relayed z r sd = some b →
      Keeps c Fpr key Θ Cn Δ Wt Wn r sd b
  | _ => True
/-- What the steps need of each run: it is honest, and it has no part before its request and no body before its part. -/
def Sound (r : Run F M) : Prop := ¬ c.At r.plan.roles (roleOf r.me) ∧ (r.other = none → r.sid = none ∧ r.st.part = none) ∧
  (r.st.part = none → r.st.mine = [] ∧ r.st.theirs = [])
/-- **A step under other coins.** -/
theorem engine_comm (hc : c.active = true) (z : RState F M) (hz : ∀ r ∈ z.runs, Sound c r) (x : FAsk F M W)
    (hx : Reads c Fpr key Θ Cn Δ W Wt Wn z x) (st : RandState F M) :
    engine (eagerHook c W a s piece (viewOf c Fpr key (tweakAll Cn Δ Θ)) Wn) a.2 c piece x (shiftZ c Δ z, st) =
      moved c Δ <$> engine (eagerHook c W a s piece (viewOf c Fpr key Θ) Wt) a.2 c piece x (z, st) := by
  rcases x with y | x
  · have e : oraW W Wn y = oraW W Wt y := by
      rcases y with y | y
      · rfl
      · cases y <;> first | rfl | exact congrArg pure hx
    refine seq_map (congrArg (fun p => (·, st) <$> p) e) fun ⟨r, st'⟩ => ?_
    refine congrArg pure (Prod.ext rfl (Prod.ext ?_ rfl))
    refine Eq.trans ?_ (shiftZ_keyCheck ..).symm
    rcases y with y | y
    · rfl
    · cases y <;> first | rfl | exact congrArg (RState.keyCheck · _) (shiftZ_named ..).symm
  have app : ∀ (y : RState F M) (r : Run F M), r.st.part = none →
      ({ shiftZ c Δ y with runs := (shiftZ c Δ y).runs ++ [r] } : RState F M) = shiftZ c Δ { y with runs := y.runs ++ [r] } :=
    fun y r h => by
      have : shiftRun c Δ r = r := by unfold shiftRun; rw [h, Option.map_none, ← h]
      simp only [shiftZ, List.map_append, List.map_cons, List.map_nil, this]
  cases x with
  | start plan =>
    refine ite_map Iff.rfl (fun _ => seq_map rfl fun n => ?_) fun _ => rfl
    refine congrArg pure (Prod.ext rfl (Prod.ext ?_ rfl))
    refine Eq.trans ?_ (app _ _ rfl)
    dsimp only
    rw [propext (shiftZ_own c Δ z n), ← shiftZ_slip]; rfl
  | join plan n₁ =>
    refine ite_map Iff.rfl (fun _ => seq_map rfl fun n => seq_map rfl fun ⟨sd, st'⟩ => ?_) fun _ => rfl
    dsimp only
    rw [seedsZ_eager, seedsZ_eager, pure_bind, pure_bind, propext (shiftZ_own c Δ z n), ← shiftZ_slip, ← shiftZ_named,
      readZ_shift, notes_same]
    dsimp only
    rw [tags_same]
    exact congrArg pure (Prod.ext rfl (Prod.ext (app _ _ rfl) rfl))
  | adopt i n₂ =>
    simp only [engine, shiftZ_get]
    rcases hr : z.runs[i]? with _ | r
    · rfl
    refine ite_map Iff.rfl (fun k => seq_map rfl fun ⟨sd, st'⟩ => ?_) fun _ => rfl
    dsimp only
    rw [seedsZ_eager, seedsZ_eager, pure_bind, pure_bind]
    dsimp only
    refine congrArg pure (Prod.ext (congrArg (fun t : Signer → B32 => some (t 0)) (tags_same ..)) (Prod.ext ?_ (notes_same ..)))
    refine Eq.trans ?_ (shiftZ_setRun ..).symm
    have hp := ((hz r (List.mem_of_getElem? hr)).2.1 k.2).2
    refine congrArg₂ (RState.setRun · i ·) ?_ ?_
    · exact (congrArg (readZ c _ _ sd · st') (shiftZ_named ..).symm).trans (readZ_shift ..)
    · unfold shiftRun; dsimp only; rw [hp]; rfl
  | deal rq t₁ t₂ => exact hx.elim
  | part i x mac =>
    by_cases h : ∃ r rq sd, z.runs[i]? = some r ∧ r.request F M = some rq ∧ r.sid = some sd
    · obtain ⟨r, rq, sd, hr, hq, hs⟩ := h
      have hr' : (shiftZ c Δ z).runs[i]? = some (shiftRun c Δ r) := by rw [shiftZ_get, hr]; rfl
      rw [part_eager c W a s piece _ _ hr hq hs, part_eager c W a s piece _ _ hr' hq hs, readZ_shift, notes_same]
      refine ite_map (and_congr_left' Option.map_eq_none_iff) (fun k => ?_) fun _ => rfl
      have hb := (hz r (List.mem_of_getElem? hr)).2.2 k.1
      exact partRest_comm c Fpr key Θ Cn Δ W a Wt Wn hc hq hs hb.1 hb.2 i _ mac _ _
    · rw [part_idle c W a s piece _ _ h, part_idle]
      · rfl
      · rintro ⟨r, rq, sd, hr, hq, hs⟩
        rw [shiftZ_get] at hr
        obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hr
        exact h ⟨r', rq, sd, hr', hq, hs⟩
  | body i b =>
    simp only [engine, shiftZ_get]
    rcases hr : z.runs[i]? with _ | r
    · rfl
    show (match r.request F M with | some rq => _ | none => _) = _ <$> (match r.request F M with | some rq => _ | none => _)
    rcases hq : r.request F M with _ | rq
    · rfl
    refine ite_map Iff.rfl (fun k => ?_) fun _ => rfl
    refine takeBody_comm c Fpr key Θ Cn Δ W a s piece Wt Wn hc (hz r (List.mem_of_getElem? hr)).1 b ?_ z i st
    exact fun rq' sd P hq' => hx r rq' sd P hr (by rw [request_plan hq] at k; exact k) hq'
  | relay i =>
    simp only [engine, shiftZ_get]
    rcases hr : z.runs[i]? with _ | r
    · rfl
    show (match r.request F M, r.sid with | some rq, some sd => _ | _, _ => _) =
      _ <$> (match r.request F M, r.sid with | some rq, some sd => _ | _, _ => _)
    rcases hq : r.request F M with _ | rq
    · rfl
    rcases hs : r.sid with _ | sd
    · rfl
    refine ite_map Iff.rfl (fun _ => rfl) fun k => ?_
    have e : ((shiftZ c Δ z).runs.find? fun r' => r'.me = 1 - (shiftRun c Δ r).me ∧ r'.sid = some sd) =
        (z.runs.find? fun r' => r'.me = 1 - r.me ∧ r'.sid = some sd).map (shiftRun c Δ) := by
      rw [shiftZ, List.find?_map]; rfl
    rw [e]
    generalize hf : List.find? _ z.runs = o
    rcases o with _ | r'
    · rfl
    show (match r'.st.mine[r.st.theirs.length]? with | some b => _ | none => _) =
      _ <$> (match r'.st.mine[r.st.theirs.length]? with | some b => _ | none => _)
    rcases hb : r'.st.mine[r.st.theirs.length]? with _ | b
    · rfl
    refine ite_map Iff.rfl (fun _ => ?_) fun _ => congrArg pure (Prod.ext rfl (Prod.ext (shiftZ_failRun c Δ z i r).symm rfl))
    refine takeBody_comm c Fpr key Θ Cn Δ W a s piece Wt Wn hc (hz r (List.mem_of_getElem? hr)).1 b ?_ z i st
    intro rq' sd' P _ hs' _ _
    obtain rfl := Option.some.inj (hs.symm.trans hs')
    exact hx r sd b hr (by rw [request_plan hq] at k; exact k) hs ((congrArg (Option.bind · _) hf).trans hb)
  | sign x =>
    cases x
    all_goals first
      | rfl
      | (show (_ <$> Hook.sign _ _ _) = _ <$> (_ <$> Hook.sign _ _ _); rw [Functor.map_map]; rfl)
  | spoil i =>
    simp only [engine, shiftZ_get]
    rcases hr : z.runs[i]? with _ | r
    · rfl
    exact ite_map (and_congr_left' (by simp [shiftRun])) (fun _ => congrArg pure
      (Prod.ext rfl (Prod.ext (shiftZ_failRun c Δ z i r).symm rfl))) fun _ => rfl
  | view i =>
    simp only [engine, shiftZ_get]
    cases z.runs[i]? <;> rfl
  | onlineKey i =>
    simp only [engine, shiftZ_get]
    rcases hr : z.runs[i]? with _ | r
    · rfl
    show (match r.request F M, r.sid with | some rq, some sd => _ | _, _ => _) =
      _ <$> (match r.request F M, r.sid with | some rq, some sd => _ | _, _ => _)
    rcases hq : r.request F M with _ | rq
    · rfl
    rcases hs : r.sid with _ | sd
    · rfl
    dsimp only
    rw [seedsZ_eager, seedsZ_eager, pure_bind, pure_bind, readZ_shift, notes_same]
    have := congrArg Seed.onlineMac (congrFun (congrFun (fam_strip c Fpr key Θ Cn Δ rq sd) 2) sd)
    exact congrArg pure (Prod.ext (congrArg some this) rfl)
end Nunatak.Engine.Slips.Signer
