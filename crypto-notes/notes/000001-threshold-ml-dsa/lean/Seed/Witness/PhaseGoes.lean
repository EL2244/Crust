import Seed.Witness.PhaseSteps
/-! # Each honest round of a batch in step -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Seed.Witness Core
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {α : Type}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {N B : ℕ} {η : ℝ} {z : w.Draws} {σ σ' : w.State} {xs ys : List w.Call}
variable {n : w.τ.Name} {y : Slot w.τ → F} {j : F} {m : Member F w.τ} {s : Step}

/-- One round on the posts P of the step s, with the next post. -/
def Turns (z : w.Draws) (j : F) (m : Member F w.τ) (s : Step) (P : w.Board) (o : Post F w.τ) (Q : Member F w.τ →
    Prop) :=
  ∃ M, round w.plan (raw z) (env0 z j) m (give s P j) = some (M, some o) ∧ Q M
theorem Turns.intro {P o Q n' s' b ps sl} (h : round w.plan (raw z) (env0 z j) m (give s P j) = post w.plan n' s' b ps
    sl)
    (e : (context w.plan n' s', b, ps, sl) = o) (hQ : Q { n' with last := some s' }) : Turns z j m s P o Q :=
  ⟨_, h.trans (by rw [← e]; rfl), hQ⟩
theorem give_on (p : F → Post F w.τ) (s : Step) (j : F) {i : F} (hi : i ∈ w.act n) :
    plain s (on n p) j s i = some ((p i).2.1, (p i).2.2.1 j, (p i).2.2.2 j) := by
  simp only [plain, if_true, on_pos _ hi, Option.map_some]
theorem view_on {p : F → Post F w.τ} (h : ∀ i, context w.plan m s = (p i).1) :
    (view w.plan m (give s (on n p) j)).1 = plain s (on n p) j := view_give (fun i u e => by
  obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
  cases e
  exact (h i).symm) j
theorem Has.go (h : Has z n y s j m) (hs : 6 ≤ s.rank) : context w.plan m .digits = .go (countedN z n, y) := by
  rw [context, h.counted (by omega), h.squares hs]; rfl
theorem in_eq {β : Type} {g : F → β} {u : F → Option β} (h : active w.plan m = w.act n)
    (hu : ∀ i ∈ w.act n, u i = some (g i))
    (i : F) : (if i ∈ active w.plan m then u i else none) = if i ∈ w.act n then some (g i) else none := by
  rw [h]
  split_ifs with c
  · exact hu i c
  · rfl
theorem slices_on (u : Slot w.τ → F) (hj : j ∈ w.act n) : slices (w.act n) u j = some (colAt u j) := if_pos hj
theorem votes_on (h : active w.plan m = w.act n) (g g' : Option (Slot w.τ → F)) :
    votes w.plan m (plain .decide (on n (pDecide z n g)) j) (g'.map (countedN z n, ·)) = if g = g' then #(w.act n)
        else 0 := by
  unfold votes
  rw [h]
  split_ifs with c
  · exact congrArg card (filter_true_of_mem fun i hi => ⟨_, by rw [give_on _ _ _ hi, c]; rfl⟩)
  · refine card_eq_zero.2 (filter_false_of_mem fun i hi ⟨a, e⟩ => c ?_)
    rw [give_on _ _ _ hi] at e
    have e : g.map (countedN z n, ·) = g'.map (countedN z n, ·) := Body.decide.inj
        (congrArg Prod.fst (Option.some.inj e))
    exact Option.map_injective (Prod.mk_right_injective _) e

variable (hl : w.Live) (hn : #n.2 ≤ f) (hj : j ∈ w.act n)
include hl hj
theorem goes_deal (h : Has z n y .join j m) : Turns z j m .join (on n (pJoin n)) (pDeal z n j) (Has z n y .deal j) := by
  have e : joinsIn w.plan m (plain .join (on n (pJoin n)) j) = on n (w.keyOf n) :=
    funext (in_eq h.act fun i hi => by rw [give_on _ _ _ hi]; rfl)
  have h' : Has z n y .deal j { noteAt w.plan m (give .join (on n (pJoin n)) j) .join with
      joins := some (on n (w.keyOf n)), last := some .deal } :=
    ⟨h.batch, h.out, rfl, fun _ => rfl, nofun, nofun, nofun, nofun, nofun, h.went.trans (by decide),
      fun _ => h.idle (by decide)⟩
  refine .intro (round_deal (view_on fun _ => by exact congrArg Ctx.name h.name) h.last
    (.inr fun ⟨i, hi, a⟩ => by rw [give_on _ _ _ (h.act ▸ hi)] at a; exact a)
    (by rw [e, h.act]; exact fun ⟨i, hi, a⟩ => by simp [on_pos _ hi] at a)
    (by rw [e]; exact (on_pos _ hj).trans (congrArg (fun n => some (w.keyOf n j)) h.name.symm)) (by rw [e])) ?_ h'
  rw [show seedOf w.plan (env0 z j) m = w.seed n j from congrArg (w.seed · j) h.name]
  exact congrArg (fun r => ((Ctx.run r, Body.deal (tdeal z r j (w.seed n j)),
    parts w.plan (raw z) (w.frameR r) j (w.seed n j), fun _ => none) : Post F w.τ)) (h'.run le_rfl)
theorem goes_state (h : Has z n y .deal j m) : Turns z j m .deal (on n (pDeal z n)) (pState z n j)
    (Has z n y .state j) := by
  have e : receive w.plan (raw z) (env0 z j) m (plain .deal (on n (pDeal z n)) j) =
      on n fun i => (tdeal z (runN n) i (w.seed n i), some fun κ => tshare z (runN n) i (w.seed n i) κ j, true) :=
          funext fun i => by
    unfold receive
    rw [h.act, show frameOf w.plan m = w.frameR (runN n) from congrArg w.frameR (h.run le_rfl),
      show seedOf w.plan (env0 z j) m = w.seed n j from congrArg (w.seed · j) h.name]
    by_cases hi : i ∈ w.act n
    · rw [if_neg (not_not.2 hi), on_pos _ hi, give_on _ _ _ hi]
      simp only [pDeal]
      by_cases c : i = j
      · rw [if_pos (by exact c), c]; rfl
      · rw [if_neg (by exact c), if_pos (by rfl)]
        exact congrArg (fun u => some (_, u, true)) (acc_true hl c hj)
    · rw [if_pos hi, on_neg _ hi]
  refine .intro (round_state (view_on fun _ => by exact congrArg Ctx.run (h.run le_rfl)) h.last
    (.inr fun ⟨i, hi, a⟩ => by rw [give_on _ _ _ (h.act ▸ hi)] at a; exact a rfl)) (Prod.ext
    (congrArg Ctx.run (h.run le_rfl)) (Prod.ext (congrArg Body.state (funext fun i => ?_)) rfl))
    ⟨h.batch, h.out, rfl, fun _ => h.joins le_rfl, fun _ => funext fun i => ?_, fun _ => funext fun i => ?_, nofun,
        nofun,
    nofun, h.went.trans (by decide),
      fun _ => h.idle (by decide)⟩
  · rw [statement, e, h.run le_rfl]
    unfold on
    split_ifs <;> rfl
  · refine (congrArg (Option.map _) (congrFun e i)).trans ?_
    unfold on
    split_ifs <;> rfl
  · refine (congrArg (Option.bind · _) (congrFun e i)).trans ?_
    unfold sharesN on
    split_ifs <;> rfl
theorem goes_spread (h : Has z n y .state j m) :
    Turns z j m .state (on n (pState z n)) (pSpread z n (maskedN z n) j) (Has z n y .spread j) := by
  refine .intro (round_spread (view_on fun _ => by exact congrArg Ctx.run (h.run (by decide))) h.last fun i hi => ?_)
      ?_ ⟨h.batch, h.out, rfl, fun _ => h.joins (by decide),
    fun _ => h.held le_rfl, nofun, fun _ => ?_, nofun, nofun, h.went.trans (by decide),
      fun _ => h.idle (by decide)⟩
  · rw [h.act] at hi ⊢
    rw [h.shares rfl, h.held le_rfl, h.run (by decide), sharesN, on_pos _ hi, on_pos _ hi]
    exact ⟨rfl, _, rfl, fun i' hi' => ⟨_, _, give_on _ _ _ hi', on_pos _ hi⟩⟩
  · rw [h.act, h.shares rfl]
    exact Prod.ext (congrArg Ctx.counted (h.counted le_rfl)) rfl
  · exact congrArg some (by rw [h.act, h.shares rfl]; rfl)
include hn
theorem goes_gather {Y W : F → Slot w.τ → F} (hW : Low (2 * f) W) (hY : ∀ i ∈ w.act n, Y i = W i)
    (h : Has z n y .spread j m) :
    Turns z j m .spread (on n (pSpread z n Y)) (pGather z n Y (W 0) j) (Has z n y .gather j) := by
  refine .intro (round_gather (view_on fun _ => by exact congrArg Ctx.counted (h.counted (by decide))) h.last
    fun i hi => ⟨_, _, _, give_on _ _ _ (h.act ▸ hi), .inl rfl⟩) ?_
      ⟨h.batch, h.out,
    rfl, fun _ => h.joins (by decide), fun _ => h.held (by decide), nofun, fun _ => h.values le_rfl, nofun, nofun,
    h.went.trans (by decide), nofun⟩
  refine Prod.ext (congrArg Ctx.counted (h.counted (by decide))) (Prod.ext
    (congrArg (fun u => Body.gather (some u)) (Prod.ext (Prod.ext (h.counted (by decide)) ?_) ?_)) rfl)
  · exact funext (in_eq h.act fun i hi => by rw [give_on _ _ _ hi]; rfl)
  · change result (active w.plan m) _ = _
    rw [h.act]
    exact result_eq (hl.card hn) (hW.colAt j) fun i hi => by rw [give_on _ _ _ hi, ← hY i hi]; exact slices_on _ hj
theorem goes_go {Y} {Y0 : Slot w.τ → F} (h : Has z n y .gather j m) : Turns z j m .gather (on n (pGather z n Y Y0))
    (pDecide z n (some (trim w.plan (colAt Y0))) j) (Has z n (trim w.plan (colAt Y0)) .decide j) := by
  refine .intro (round_go (view_on fun _ => by exact congrArg Ctx.counted (h.counted (by decide))) h.last
    (decode_eq (hl.sound.2 none) (hl.cols none) (low_colAt Y0) (hl.card hn)
    (in_eq h.act fun i hi => by rw [give_on _ _ _ hi]; rfl))) ?_ ⟨h.batch, h.out, rfl, fun _ => h.joins (by decide),
    fun _ => h.held (by decide), nofun, fun _ => h.values (by decide), fun _ => rfl, nofun,
    h.went.trans (by decide), nofun⟩
  rw [h.counted (by decide)]
  exact Prod.ext (congrArg Ctx.name h.name) rfl
omit hn hj in
theorem goes_digits (hT : w.base.T ≤ #(w.act n)) (h : Has z n y .decide j m) :
    Turns z j m .decide (on n (pDecide z n (some y))) (pDigits z n y j) (Has z n y .digits j) := by
  have h0 := hl.sizes.2.1
  refine .intro (round_digits (view_on fun _ => by exact congrArg Ctx.name h.name) h.last ?_ (h.values (by decide))
      (h.squares le_rfl) ?_) ?_ ⟨h.batch, h.out, rfl,
    fun _ => h.joins (by decide), fun _ => h.held (by decide), nofun, fun _ => h.values (by decide), fun _ => rfl,
        nofun,
    by simp [Step.rank], nofun⟩
  · rw [show votes w.plan m _ none = _ from votes_on h.act (some y) none, if_neg nofun]
    exact not_le.2 h0
  · rw [h.counted (by decide), show votes w.plan m _ (some (w.plan.go _ y)) = _ from votes_on h.act (some y) (some y),
      if_pos rfl]
    exact hT
  · exact Prod.ext (congrArg (fun c => Ctx.go (τ := w.τ) (c, y)) (h.counted (by decide))) rfl
theorem goes_keys (hh : j ∈ w.holds) (h : Has z n y .digits j m) :
    Turns z j m .digits (on n (pDigits z n y)) (pKeys z n y j) (Has z n y .spreadKeys j) := by
  have lo : Low f fun x l => valuesN z n x (w.base.digit l) := low_pi fun l => (low_values hl hn).apply _
  refine .intro (round_keys (view_on fun _ => by exact h.go (by decide)) h.last (decode_eq hl.sound.1 hl.digits lo
      (hl.card hn)
    (in_eq h.act fun i hi => by rw [give_on _ _ _ hi]; rfl)) (h.values (by decide)) (h.squares (by decide))) ?_
    ⟨h.batch, h.out, rfl, fun _ => h.joins (by decide), fun _ => h.held (by decide), nofun, fun _ => h.values
        (by decide),
    fun _ => h.squares (by decide), fun _ => rfl, h.went.trans (by decide), nofun⟩
  refine Prod.ext ((h.go (by decide) :)) ?_
  simp only [keyList, env0, if_pos hh, h.act]
  rfl
theorem goes_result (h : Has z n y .spreadKeys j m) :
    Turns z j m .spreadKeys (on n (pKeys z n y)) (pResult z n y j) (Has z n y .gatherKeys j) := by
  exact .intro (round_result (view_on fun _ => by exact h.go (by decide)) h.last
    (decode_eq (hl.sound.2 _) (hl.cols _) ((low_keys (y := y) hl hn).colAt j) (hl.card hn) (in_eq h.act fun i hi => by
      rw [give_on _ _ _ hi]
      simp only [pKeys, sliced, slices_on _ hj]
      exact Option.filter_eq_some_iff.2 ⟨rfl, @decide_eq_true _ (propDecidable _) (slices_on _ hj).symm⟩)))
    (Prod.ext (h.go (by decide)) rfl) ⟨h.batch, h.out, rfl, fun _ => h.joins (by decide),
    fun _ => h.held (by decide), nofun, fun _ => h.values (by decide), fun _ => h.squares (by decide),
    fun _ => h.digits le_rfl, h.went.trans (by decide), nofun⟩
theorem goes_show (h : Has z n y .gatherKeys j m) :
    Turns z j m .gatherKeys (on n (pResult z n y)) (pShow z n y j) (Has z n y .show j) :=
  .intro (round_show (view_on fun _ => by exact h.go (by decide)) h.last (decode_eq (hl.sound.2 _) (hl.cols _)
      (low_colAt (keysN z n y 0)) (hl.card hn)
    (in_eq h.act fun i hi => by rw [give_on _ _ _ hi]; rfl)) (h.squares (by decide)) (h.digits (by decide))) rfl
    ⟨h.batch, h.out, rfl, fun _ => h.joins (by decide), fun _ => h.held (by decide), nofun, fun _ => h.values
        (by decide),
    fun _ => h.squares (by decide), fun _ => h.digits (by decide), h.went.trans (by decide), nofun⟩
end Seed.Phase.Game
