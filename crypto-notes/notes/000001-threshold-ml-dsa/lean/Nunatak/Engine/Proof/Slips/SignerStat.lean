import Nunatak.Engine.Proof.Slips.SignerInv
/-! # A step keeps the law of the redraw

From a live state, a redraw and a step have, on live results, the law of a redraw, the step and a second redraw. -/
noncomputable section
namespace Nunatak.Engine.Slips.Signer
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Bound
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {β : Type}

/-! ## The notes under a change -/
section Notes
variable (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) (Δ : Shifts F) {W : World}
theorem watchedTake_shift (z : RState F M) (x : FAsk F M W) :
    watchedTake c (shiftZ c Δ z) x = (watchedTake c z x).map fun y => (shiftRun c Δ y.1, y.2) := by
  rcases x with y | x
  · rfl
  cases x with
  | body i b =>
    simp only [watchedTake, shiftZ_get]
    rcases z.runs[i]? with _ | r
    · rfl
    show (r.sid.bind _) = Option.map _ (r.sid.bind _)
    rcases r.sid with _ | sd
    · rfl
    show (if Watched c r ∧ r.other.isSome ∧ (r.st.part.map _).isSome ∧ ¬ r.st.failed ∧ ¬ r.done then _ else _) =
      Option.map _ (if Watched c r ∧ r.other.isSome ∧ r.st.part.isSome ∧ ¬ r.st.failed ∧ ¬ r.done then _ else _)
    rw [Option.isSome_map]
    split_ifs <;> rfl
  | _ => rfl
theorem gNext_shift (z : RState F M) (x : FAsk F M W) (g : Sid → ℕ) : gNext c x (shiftZ c Δ z) g = gNext c x z g := by
  unfold gNext; rw [watchedTake_shift]; cases watchedTake c z x <;> rfl
theorem takeMarks_shift (cn : CoinTab F) (z : RState F M) (x : FAsk F M W) :
    takeMarks c cn (shiftZ c Δ z) x = takeMarks c cn z x := by
  unfold takeMarks; rw [watchedTake_shift]; cases watchedTake c z x <;> rfl
theorem relayed_shift (z : RState F M) (r : Run F M) (sd : Sid) : relayed (shiftZ c Δ z) (shiftRun c Δ r) sd = relayed z r sd := by
  have e : ((shiftZ c Δ z).runs.find? fun r' => r'.me = 1 - (shiftRun c Δ r).me ∧ r'.sid = some sd) =
      (z.runs.find? fun r' => r'.me = 1 - r.me ∧ r'.sid = some sd).map (shiftRun c Δ) := by
    rw [shiftZ, List.find?_map]; rfl
  unfold relayed
  rw [e]
  generalize List.find? _ z.runs = o
  cases o <;> rfl
theorem openMarks_shift (z z' z'' : RState F M) (x : FAsk F M W) (h : (∃ rq t₁ t₂, x = .inr (.deal rq t₁ t₂)) → lastName z'' = lastName z') :
    openMarks c Fpr key (shiftZ c Δ z) z'' x = openMarks c Fpr key z z' x := by
  rcases x with (y | y) | x
  · rfl
  · cases y <;> rfl
  cases x with
  | deal rq t₁ t₂ => exact congrArg (fun n => [knownAt c Fpr key rq n]) (h ⟨_, _, _, rfl⟩)
  | relay i =>
    simp only [openMarks, shiftZ_get]
    rcases z.runs[i]? with _ | r
    · rfl
    simp only [Option.map_some, Option.bind_some, relayed_shift]
    rfl
  | _ => rfl
theorem takeMarks_new (Θ : Seeds F M) (C : CoinTab F) (z : RState F M) (x : FAsk F M W) (g : Sid → ℕ) :
    takeMarks c (newCoins (gNext c x z g) Θ C) z x = takeMarks c (fun k => (Θ k).coins) z x := by
  unfold takeMarks newCoins gNext
  rcases watchedTake c z x with _ | y
  · rfl
  · dsimp only
    split_ifs with h
    · rw [update_self, keepCoins, if_pos (le_max_of_le_right h)]
    · rfl
end Notes

/-! ## A change that keeps what the notes mark keeps what the step reads -/
theorem keepCoins_all {j : ℕ} (h : 6 ≤ j) (x y : Coins F) : keepCoins j x y = x :=
  Prod.ext (if_pos (by omega)) (funext fun m => if_pos (by omega))
theorem shown_keepCoins {j : ℕ} {k : Fin 5} (h : k.val + 1 ≤ j) (x y : Coins F) : shown (keepCoins j x y) k = shown x k := by
  unfold shown keepCoins
  by_cases e : k = 0
  · rw [if_pos e, if_pos e]; exact if_pos (by omega)
  · have : k.val ≠ 0 := fun e' => e (Fin.ext e')
    rw [if_neg e, if_neg e]
    dsimp only
    rw [if_pos (by omega)]
theorem plain_snd {seed seed' : Family F M} (e : stripAll seed' = stripAll seed) (A : Mat) (rq : Request) (sd : Sid) (Wt Wn : Wts F)
    (j : Signer) (k : Fin 5) (h : shown (coinsFor sd seed' j) k = shown (coinsFor sd seed j) k) :
    (plain A rq sd seed' Wn j).2 k = (plain A rq sd seed Wt j).2 k := by
  unfold plain coinTags
  dsimp only
  rw [h]
  obtain ⟨N, x, x', rfl, rfl⟩ := exists_dressAll e
  rfl
section Reads
variable {c : Corruption} {Fpr : PairKey → Sid → Seed F M} {key : Party → PairKey} {A : Mat}
theorem runCoins_watched (hc : c.active = true) {r : Run F M} (w : Watched c r) (Θ : Seeds F M) (sd : Sid) :
    runCoins c Fpr key Θ r sd = (Θ sd).coins (1 - r.me) := by
  rw [runCoins, viewOf, if_pos ((at_iff hc _ _).1 w)]
theorem runCoins_open (hc : c.active = true) {r : Run F M} (w : ¬ Watched c r) (Θ : Seeds F M) (sd : Sid) :
    runCoins c Fpr key Θ r sd = (Fpr (key (r.plan.roles (roleOf (1 - r.me)))) sd).coins (1 - r.me) := by
  rw [runCoins, viewOf, if_neg fun h => w ((at_iff hc _ _).2 h)]
theorem coinsFor_watched (hc : c.active = true) {r : Run F M} (w : Watched c r) {rq : Request} (hq : r.request F M = some rq)
    (Θ : Seeds F M) (sd : Sid) :
    coinsFor sd (fam (viewOf c Fpr key Θ) rq sd) (proverOf c rq.plan.roles) = (Θ sd).coins (1 - r.me) := by
  rw [request_plan hq, ← w.prover hc, coinsFor, fam_hidden]
  rw [lacking_pieceOf', request_plan hq, ← at_iff hc]; exact w
theorem watchedTake_body {W : World} {z : RState F M} {i : ℕ} {r : Run F M} {rq : Request} {sd : Sid} {P : Part F M} (b : Body F)
    (hr : z.runs[i]? = some r) (w : Watched c r) (hq : r.request F M = some rq) (hs : r.sid = some sd) (hp : r.st.part = some P)
    (hl : ¬ r.st.failed ∧ ¬ r.done) : watchedTake c z (.inr (.body i b) : FAsk F M W) = some (r, sd, b) := by
  simp only [watchedTake, hr, hs, Option.bind_some]
  refine if_pos ⟨w, ?_, by rw [hp]; rfl, hl⟩
  rcases ho : r.other with _ | o
  · simp [Run.request, ho] at hq
  · rfl
theorem reads_ok (hc : c.active = true) {s : St F M} (h : Inv c Fpr key A s) {W : World} (x : FAsk F M W)
    (hx : ¬ ∃ rq t₁ t₂, x = .inr (.deal rq t₁ t₂)) (C : CoinTab F) (W' : Wts F) (Y : Shifts F) {l : List F.E}
    (hl : l = s.seen ++ (openMarks c Fpr key s.z s.z x ++ takeMarks c (fun k => (s.Θ k).coins) s.z x)) :
    let Cn := newCoins (gNext c x s.z s.g) s.Θ C
    let Wn := newWts l s.Wt W'
    Reads c Fpr key s.Θ Cn (shiftFor c Fpr key A (firstDealt s.z) s.Θ s.Wt Cn Wn Y) W s.Wt Wn s.z x := by
  intro Cn Wn
  have seen : ∀ y, y ∈ openMarks c Fpr key s.z s.z x ∨ y ∈ takeMarks c (fun k => (s.Θ k).coins) s.z x → Wn y = s.Wt y :=
    fun y e => if_pos (by rw [hl]; exact List.mem_append_right _ (List.mem_append.2 e))
  rcases x with (y | y) | x
  · trivial
  · cases y <;> first | trivial | exact seen _ (.inl (List.mem_singleton_self _))
  cases x with
  | deal rq t₁ t₂ => exact hx ⟨_, _, _, rfl⟩
  | relay i =>
    intro r sd b hr w hs hb
    have m : openMarks c Fpr key s.z s.z (.inr (.relay i) : FAsk F M W) =
        [firstIn (addBody r.st b), (runCoins c Fpr key s.Θ r sd).1] := by
      simp only [openMarks, hr, hs, hb, Option.bind_some, Option.map_some, Option.getD_some, runCoins_open hc w]
    have e := (runCoins_open (Fpr := Fpr) (key := key) hc w (tweakAll Cn
      (shiftFor c Fpr key A (firstDealt s.z) s.Θ s.Wt Cn Wn Y) s.Θ) sd).trans (runCoins_open hc w s.Θ sd).symm
    exact ⟨fun _ _ => ⟨e, by rw [shiftOf, if_neg w]; rfl, seen _ (.inl (by simp [m]))⟩,
      fun _ => ⟨by rw [e], by rw [shiftOf, if_neg w]; rfl⟩, seen _ (.inl (by simp [m]))⟩
  | body i b =>
    intro r rq sd P hr w hq hs hp live
    have wt := watchedTake_body (W := W) b hr w hq hs hp live
    have r₀ := h.run r (List.mem_of_getElem? hr)
    have g' : stageAfter (totalOf r.plan) r.st b ≤ gNext c (.inr (.body i b) : FAsk F M W) s.z s.g sd := by
      rw [gNext, wt]; dsimp only; rw [update_self]; exact le_max_right ..
    have m : takeMarks c (fun k => (s.Θ k).coins) s.z (.inr (.body i b) : FAsk F M W) = firstIn (addBody r.st b) ::
        if 1 ≤ stageAfter (totalOf r.plan) r.st b then [((s.Θ sd).coins (1 - r.me)).1] else [] := by rw [takeMarks, wt]
    have sh : shiftOf c (shiftFor c Fpr key A (firstDealt s.z) s.Θ s.Wt Cn Wn Y) r =
        truePair c Fpr key (tweakAll Cn 0 s.Θ) A Wn rq sd - truePair c Fpr key s.Θ A s.Wt rq sd := by
      rw [shiftOf, if_pos w, hs, Option.getD_some, shiftFor, (r₀.pair w rq sd P hq hs hp).1]
    have cn : ∀ Δ, (tweakAll Cn Δ s.Θ sd).coins (1 - r.me) = keepCoins (gNext c (.inr (.body i b) : FAsk F M W) s.z s.g sd)
        ((s.Θ sd).coins (1 - r.me)) (C sd (1 - r.me)) := fun _ => rfl
    refine ⟨fun h₁ h₂ => ?_, fun h₁ => ?_, seen _ (.inr (by simp [m]))⟩
    · have six : stageAfter (totalOf r.plan) r.st b = 6 := by
        obtain ⟨lv, e⟩ := Option.isSome_iff_exists.1 h₁
        rw [stageAfter, if_pos (by rw [levelsIn_add, e]; simp [h₂])]
      have w₁ : Wn ((s.Θ sd).coins (1 - r.me)).1 = s.Wt ((s.Θ sd).coins (1 - r.me)).1 := seen _ (.inr (by simp [m, six]))
      rw [runCoins_watched hc w, runCoins_watched hc w, cn, keepCoins_all (six ▸ g'), sh, truePair, truePair,
        plain_same s.Wt Wn (fam_strip c Fpr key s.Θ Cn 0 rq sd), sub_self]
      · exact ⟨rfl, rfl, w₁⟩
      · rw [coinsFor_watched hc w hq, coinsFor_watched hc w hq, cn, keepCoins_all (six ▸ g')]
      · rw [coinsFor_watched hc w hq]; exact w₁
    · have lt : Inputs.coinsOut r.st < 5 := h₁.2.2.1
      have ne : ¬ Ended r.st := fun e => by have := r₀.hist.fin e; have := r₀.hist.lev; omega
      have le : (nextCoin r.st).val + 1 ≤ gNext c (.inr (.body i b) : FAsk F M W) s.z s.g sd := by
        refine le_trans ?_ g'
        rw [stageAfter, if_pos (And.intro ne h₁)]
        show Inputs.coinsOut r.st % 5 + 1 ≤ _
        split_ifs <;> omega
      rw [runCoins_watched hc w, runCoins_watched hc w, cn, shown_keepCoins le, sh, Prod.snd_sub, Pi.sub_apply, truePair, truePair,
        plain_snd (fam_strip c Fpr key s.Θ Cn 0 rq sd) A rq sd s.Wt Wn, sub_self]
      · exact ⟨rfl, rfl⟩
      · rw [coinsFor_watched hc w hq, coinsFor_watched hc w hq, cn, shown_keepCoins le]
  | _ => trivial
end Reads

/-! ## The host -/
section Host
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (a : Rho × Mat)
  (s₀ : Pair) (piece : Party → ModPair) (keys : Party → PairKey)
/-- A part of a step on the table `T`, with the notes after it. -/
def kern (T : Tab (Call.Reply F M)) (p : HostProg (F := F) (M := M) (Wp H E) (β × RState F M × RandState F M)) (s : St F M)
    (g' : Sid → ℕ) (mk : RState F M → List F.E) : PMF (β × St F M) :=
  (lawWith (rhW H E) p T).map fun r => (r.1.1, ⟨s.Θ, s.Wt, (r.1.2, r.2), g', s.seen ++ mk r.1.2.1⟩)
omit [EarlyRule] in
theorem mem_kern {T : Tab (Call.Reply F M)} {p : HostProg (F := F) (M := M) (Wp H E) (β × RState F M × RandState F M)} {s : St F M}
    {g' : Sid → ℕ} {mk : RState F M → List F.E} {P : β × RState F M × RandState F M → Prop} (hp : Leaves P p) {r : β × St F M}
    (hr : r ∈ (kern H E T p s g' mk).support) :
    r.2.Θ = s.Θ ∧ r.2.Wt = s.Wt ∧ r.2.g = g' ∧ r.2.seen = s.seen ++ mk r.2.z ∧ P (r.1, r.2.z, r.2.u.1.2) := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact ⟨rfl, rfl, rfl, rfl, lawWith_leaves hp T y hy⟩
omit [EarlyRule] in
theorem kern_act (T : Tab (Call.Reply F M)) {p p' : HostProg (F := F) (M := M) (Wp H E) (β × RState F M × RandState F M)}
    (s : St F M) {g g' : Sid → ℕ} {mk mk' : RState F M → List F.E} (Cn : CoinTab F) (Wn : Wts F) (Δ : Shifts F)
    (hp : p' = moved c Δ <$> p) (hg : g' = g) (hm : ∀ z, mk' (shiftZ c Δ z) = mk z) :
    kern H E T p' (act c Cn Wn Δ s) g' mk' = (kern H E T p s g mk).map fun r => (r.1, act c Cn Wn Δ r.2) := by
  rw [kern, kern, hp, hg, lawWith_map, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun r => ?_)
  simp only [comp, moved, hm]
  rfl
/-- **One step of the engine over fixed tables, with the notes.** -/
def host (x : FAsk F M (Wp H E)) (s : St F M) : PMF (Two (Two (Wp H E).R (Call.Reply F M)) (RAsk.Reply F M) x × St F M) :=
  kern H E s.u.2 (engine (eagerHook c (Wp H E) a s₀ piece (viewOf c Fpr keys s.Θ) s.Wt) a.2 c piece x (s.z, s.u.1.2)) s
    (gNext c x s.z s.g) fun z' => openMarks c Fpr keys s.z z' x ++ takeMarks c (fun k => (s.Θ k).coins) s.z x
/-- The notes change no answer. -/
theorem mean_host {α : Type} (p : Prog (FAsk F M (Wp H E)) (Two (Two (Wp H E).R (Call.Reply F M)) (RAsk.Reply F M)) α)
    (s : St F M) (φ : RState F M → ℝ≥0∞) :
    mean (lawWith (host H E c Fpr a s₀ piece keys) p s) (fun r => φ r.2.z) =
      mean (lawWith (eagerHost H E c Fpr a s₀ piece keys s.Θ s.Wt) p s.u) fun r => φ r.2.1.1 := by
  induction p generalizing s with
  | ret x => simp only [lawWith, mean_pure]
  | draw l k ih => simp only [lawWith, mean_bind, ih]
  | ask x k ih =>
    simp only [lawWith, mean_bind, ih]
    rw [host, kern, mean_map, eagerHost, mean_under]
    rfl

variable {c Fpr keys}
theorem stat_other (hc : c.active = true) {s : St F M} (h : Inv c Fpr keys a.2 s) (x : FAsk F M (Wp H E))
    (hx : ¬ ∃ rq t₁ t₂, x = .inr (.deal rq t₁ t₂)) (Φ : _ × St F M → ℝ≥0∞) :
    mean (redraw c Fpr keys a.2 s) (fun s' => mean (host H E c Fpr a s₀ piece keys x s') Φ) =
      mean (redraw c Fpr keys a.2 s) fun s' => mean (host H E c Fpr a s₀ piece keys x s') fun r =>
        mean (redraw c Fpr keys a.2 r.2) fun t => Φ (r.1, t) := by
  refine redraw_part c Fpr keys a.2 s _ (le_gNext c x s.z s.g)
    (fun C => openMarks c Fpr keys s.z s.z x ++ takeMarks c (newCoins s.g s.Θ C) s.z x) (fun _ _ => id)
    (fun C W Y r hr => ?_) (fun C W Y C' W' Y' => ?_) Φ
  · have i := h.reset hc C W Y
    obtain ⟨a₁, a₂, a₃, a₄, sh⟩ := mem_kern H E (engine_shape c _ _ _ a s₀ piece _ (fun r m => (i.run r m).sound) x _) hr
    refine ⟨a₁, a₂, a₃.trans (gNext_shift ..), a₄.trans ?_, ?_⟩
    · exact congrArg (s.seen ++ ·) (congrArg₂ (· ++ ·) (openMarks_shift _ _ _ _ _ _ _ _ fun e => absurd e hx) (takeMarks_shift ..))
    · have : r.2.z.dealt = s.z.dealt := by
        cases sh with
        | idle k => exact k.dealt
        | deal _ _ _ _ _ _ _ _ _ m => obtain ⟨_, _, m⟩ := m; exact absurd ⟨_, _, _, m⟩ hx
        | _ => assumption
      funext k; rw [firstDealt, this]; rfl
  · intro s₁ Cn Wn Δ
    have i : Inv c Fpr keys a.2 s₁ := h.reset hc C W Y
    have eg : gNext c x s₁.z s₁.g = gNext c x s.z s.g := gNext_shift ..
    have k := reads_ok hc i x hx C' W' Y' (l := s.seen ++ (openMarks c Fpr keys s.z s.z x ++ takeMarks c (newCoins s.g s.Θ C) s.z x))
      (congrArg (s.seen ++ ·) (congrArg₂ (· ++ ·) (openMarks_shift _ _ _ _ _ _ _ _ fun e => absurd e hx).symm (takeMarks_shift ..).symm))
    rw [eg] at k
    refine kern_act H E c _ s₁ Cn Wn Δ (engine_comm c Fpr keys s₁.Θ Cn Δ _ a s₀ piece s₁.Wt Wn hc _ (fun r m => (i.run r m).sound)
      x k _) (gNext_shift ..) fun z => congrArg₂ (· ++ ·) (openMarks_shift _ _ _ _ _ _ _ _ fun e => absurd e hx) ?_
    refine (takeMarks_shift ..).trans ?_
    have := takeMarks_new c s₁.Θ C' s₁.z x s₁.g
    rw [eg] at this
    exact this
omit [EarlyRule] in
theorem lastName_of {z z' : RState F M} {rq : Request} {sd : Sid} (h : z'.names = z.names ++ [(rq, sd)]) : lastName z' = sd := by
  simp [lastName, h]
omit [EarlyRule] in
/-- The dealer's answer, once the request has a name that it keeps. -/
theorem stat_rest (hc : c.active = true) {s : St F M} {rq : Request} (hd : ¬ c.At rq.plan.roles 0) (t₁ t₂ : B32) (sd : Sid)
    (T : Tab (Call.Reply F M)) (hf : ∀ rq', firstDealt s.z sd = some rq' → rq' = rq) (Φ : _ × St F M → ℝ≥0∞) :
    let K := fun s' : St F M => kern H E T (dealRest c (Wp H E) a piece (viewOf c Fpr keys s'.Θ) s'.Wt rq t₁ t₂ sd s'.z s'.u.1.2) s'
      s'.g fun z' => [knownAt c Fpr keys rq (lastName z')] ++ []
    mean (redraw c Fpr keys a.2 s) (fun s' => mean (K s') Φ) =
      mean (redraw c Fpr keys a.2 s) fun s' => mean (K s') fun r => mean (redraw c Fpr keys a.2 r.2) fun t => Φ (r.1, t) := by
  intro K
  let ok : Prop := t₁ = (fam (viewOf c Fpr keys s.Θ) rq sd 0 sd).requestTag 0 ∧ t₂ = (fam (viewOf c Fpr keys s.Θ) rq sd 1 sd).requestTag 1
  have ok' : ∀ C W Y, (t₁ = (fam (viewOf c Fpr keys (reset c Fpr keys a.2 s C W Y).Θ) rq sd 0 sd).requestTag 0 ∧
      t₂ = (fam (viewOf c Fpr keys (reset c Fpr keys a.2 s C W Y).Θ) rq sd 1 sd).requestTag 1) ↔ ok := fun C W Y => by
    have e := tags_same c Fpr keys s.Θ (newCoins s.g s.Θ C) (shiftFor c Fpr keys a.2 (firstDealt s.z) s.Θ s.Wt (newCoins s.g s.Θ C)
      (newWts s.seen s.Wt W) Y) rq sd
    exact and_congr (Eq.congr_right (congrFun (e 0) 0)) (Eq.congr_right (congrFun (e 1) 1))
  refine redraw_part c Fpr keys a.2 s K (g' := s.g) (fun _ => le_rfl) (fun _ => [knownAt c Fpr keys rq sd] ++ [])
    (fd' := fun k => if ok ∧ k = sd then some rq else firstDealt s.z k) (fun k rq' e => ?_) (fun C W Y r hr => ?_)
    (fun C W Y C' W' Y' => ?_) Φ
  · split_ifs with h
    · rw [hf rq' (h.2 ▸ e)]
    · exact e
  · obtain ⟨a₁, a₂, a₃, a₄, -, -, n, d⟩ := mem_kern H E (dealRest_leaves c _ _ _ a piece rq t₁ t₂ sd _ _) hr
    dsimp only at n d
    refine ⟨a₁, a₂, a₃, by rw [a₄, lastName_of n]; rfl, funext fun k => ?_⟩
    by_cases o : ok
    · rw [if_pos ((ok' C W Y).2 o)] at d
      obtain ⟨out, d, -⟩ := d
      have d' : r.2.z.dealt = s.z.dealt ++ [(rq, sd, out)] := d
      rcases e : firstDealt s.z k with _ | rq'
      · have e' : s.z.dealt.find? (·.2.1 = k) = none := Option.map_eq_none_iff.1 e
        rw [firstDealt, d', List.find?_append, e']
        by_cases hk : k = sd
        · simp [hk, o]
        · simp [hk, Ne.symm hk]
      · rw [firstDealt_append d' e]
        split_ifs with h
        · rw [hf rq' (h.2 ▸ e)]
        · rfl
    · rw [if_neg fun h => o ((ok' C W Y).1 h)] at d
      have d' : r.2.z.dealt = s.z.dealt := d
      rw [if_neg fun h => o h.1, firstDealt, d']; rfl
  · intro s₁ Cn Wn Δ
    refine kern_act H E c _ s₁ Cn Wn Δ (dealRest_comm c Fpr keys s₁.Θ Cn Δ _ a piece s₁.Wt Wn hc hd t₁ t₂ sd (fun k => ?_)
      (if_pos (by simp)) _ _) rfl fun z => rfl
    have : Δ sd = truePair c Fpr keys (tweakAll Cn 0 s₁.Θ) a.2 Wn rq sd - truePair c Fpr keys s₁.Θ a.2 s₁.Wt rq sd := by
      simp only [Δ, shiftFor, (ok' C W Y).1 k, and_self, if_true]
    rw [this, truePair_pads c Fpr keys a.2 s₁.Θ Cn 0 Δ]
theorem stat_deal (hc : c.active = true) {s : St F M} (h : Inv c Fpr keys a.2 s) (rq : Request) (t₁ t₂ : B32)
    (Φ : _ × St F M → ℝ≥0∞) (hΦ : ∀ r, r.2.z.slips ≠ [] → Φ r = 0) :
    mean (redraw c Fpr keys a.2 s) (fun s' => mean (host H E c Fpr a s₀ piece keys (.inr (.deal rq t₁ t₂)) s') Φ) ≤
      mean (redraw c Fpr keys a.2 s) fun s' => mean (host H E c Fpr a s₀ piece keys (.inr (.deal rq t₁ t₂)) s') fun r =>
        mean (redraw c Fpr keys a.2 r.2) fun t => Φ (r.1, t) := by
  by_cases k : ¬ c.At rq.plan.roles 0 ∧ rq.plan.Ok
  · have e : ∀ (Ψ : _ × St F M → ℝ≥0∞), mean (redraw c Fpr keys a.2 s)
        (fun s' => mean (host H E c Fpr a s₀ piece keys (.inr (.deal rq t₁ t₂)) s') Ψ) =
        mean (lawWith (rhW H E) (nameOf (Wp H E) rq) s.u.2) fun y => mean (redraw c Fpr keys a.2 s) fun s' =>
          mean (kern H E y.2 (dealRest c (Wp H E) a piece (viewOf c Fpr keys s'.Θ) s'.Wt rq t₁ t₂ y.1 s'.z s'.u.1.2) s'
            s'.g fun z' => [knownAt c Fpr keys rq (lastName z')] ++ []) Ψ := fun Ψ => by
      rw [mean_comm]
      refine mean_congr _ fun s' hs' => ?_
      obtain ⟨C, W, Y, rfl⟩ := mem_redraw c Fpr keys a.2 hs'
      rw [host, deal_eager, if_pos k, kern, mean_map, mean_lawWith_seq]
      simp only [kern, mean_map]
      rfl
    rw [e, e]
    refine mean_mono _ fun y _ => ?_
    by_cases f : ∀ rq', firstDealt s.z y.1 = some rq' → rq' = rq
    · exact (stat_rest H E a piece hc k.1 t₁ t₂ y.1 y.2 f Φ).le
    · refine le_trans (mean_le _ fun s' hs' => mean_le _ fun r hr => (hΦ r fun live => f fun rq' e' => ?_).le) zero_le
      obtain ⟨C, W, Y, rfl⟩ := mem_redraw c Fpr keys a.2 hs'
      obtain ⟨-, -, -, -, b, -, n, -⟩ := mem_kern H E (dealRest_leaves c _ _ _ a piece rq t₁ t₂ y.1 _ _) hr
      dsimp only at b n
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 e'
      have e₁ : d.2.1 = y.1 := by simpa using List.find?_some hd
      exact b.one live h.one (d.1, d.2.1) (b.names _ (h.dealt d (List.mem_of_find?_eq_some hd)).1) (rq, y.1) (by rw [n]; simp) e₁
  · have e : ∀ s' : St F M, host H E c Fpr a s₀ piece keys (.inr (.deal rq t₁ t₂)) s' =
        kern H E s'.u.2 (pure (none, s'.z, s'.u.1.2)) s' s'.g fun z' => [knownAt c Fpr keys rq (lastName z')] ++ [] := fun s' => by
      rw [host, deal_eager, if_neg k]; rfl
    simp only [e]
    refine (redraw_part c Fpr keys a.2 s _ (g' := s.g) (fun _ => le_rfl) (fun _ => [knownAt c Fpr keys rq (lastName s.z)] ++ [])
      (fun _ _ => id) (fun C W Y r hr => ?_) (fun C W Y C' W' Y' => ?_) Φ).le
    · obtain ⟨a₁, a₂, a₃, a₄, e'⟩ := mem_kern H E (P := fun y => y.2.1 = (reset c Fpr keys a.2 s C W Y).z) (lv_pure rfl) hr
      dsimp only at e'
      exact ⟨a₁, a₂, a₃, by rw [a₄, e']; rfl, by rw [e']; rfl⟩
    · intro s₁ Cn Wn Δ
      exact kern_act H E c _ s₁ Cn Wn Δ rfl rfl fun z => rfl
/-- **A step keeps the law of the redraw** on live results. -/
theorem stat (hc : c.active = true) {s : St F M} (h : Inv c Fpr keys a.2 s) (x : FAsk F M (Wp H E)) (Φ : _ × St F M → ℝ≥0∞)
    (hΦ : ∀ r, ¬ r.2.z.slips = [] → Φ r = 0) :
    mean (redraw c Fpr keys a.2 s) (fun s' => mean (host H E c Fpr a s₀ piece keys x s') Φ) ≤
      mean (redraw c Fpr keys a.2 s) fun s' => mean (host H E c Fpr a s₀ piece keys x s') fun r =>
        if r.2.z.slips = [] then mean (redraw c Fpr keys a.2 r.2) (fun t => Φ (r.1, t)) else 0 := by
  have e : ∀ r : Two (Two (Wp H E).R (Call.Reply F M)) (RAsk.Reply F M) x × St F M,
      (if r.2.z.slips = [] then mean (redraw c Fpr keys a.2 r.2) (fun t => Φ (r.1, t)) else 0) =
        mean (redraw c Fpr keys a.2 r.2) fun t => Φ (r.1, t) := fun r => by
    split_ifs with k
    · rfl
    · refine (le_antisymm (mean_le _ fun t ht => ?_) zero_le).symm
      obtain ⟨C, W, Y, rfl⟩ := mem_redraw c Fpr keys a.2 ht
      exact (hΦ (r.1, reset c Fpr keys a.2 r.2 C W Y) k).le
  simp only [e]
  by_cases hx : ∃ rq t₁ t₂, x = .inr (.deal rq t₁ t₂)
  · obtain ⟨rq, t₁, t₂, rfl⟩ := hx
    exact stat_deal H E a s₀ piece hc h rq t₁ t₂ Φ hΦ
  · exact (stat_other H E a s₀ piece hc h x hx Φ).le
end Host
end Nunatak.Engine.Slips.Signer
