import ExactSeeds.Proof.DetachStep
import ExactSeeds.Proof.ValuesTools
/-! # One hop: the kept part of one attempt is drawn afresh when it is carried

The games differ in what the attempt `k` hands to a later attempt. A run that takes the nonce step or spoils the attempt never
carries its kept part. A run that carries it has seen of the nonce `y` only the high bits and the near values of `A y`. -/
noncomputable section
namespace ExactSeeds.Proof.Detach
open Classical Common Online Function
open LowerBounds.Exact (law fixedHash Plain law_bind law_pure law_map law_sample)
open scoped ENNReal
variable {α : Type}

/-- What an attempt hands on: a distribution of kept parts, from its nonce. -/
abbrev Hand := Vec 5 ℤ → PMF (Vec 3 ℤ)
/-- The true kept part. -/
abbrev trueHand : Hand := fun y => .pure (keptOf y)
/-- A fresh kept part. -/
abbrev freshHand : Hand := fun _ => nonce 3
/-- The view of the low part. -/
abbrev View := Vec 6 (ZMod 16 × Option Fq)
/-- The leak of the low part, read off the view. -/
def leakOf (v : View) (e : Vec 6 ℤ) : Leak 6 :=
  fun k => (v k).2.elim (.far, 0) fun w => leakAt (kindW w) (distW w) (e k)
theorem leakOf_lowView (w : Vec 6 Fq) (e : Vec 6 ℤ) : leakOf (lowView w) e = leakW w e := funext fun k => by
  by_cases h : kindW (w k) = .far <;> simp [leakOf, lowView, leakW, leakAt, h]

variable (H : Bytes → Out) (S : Setting) (a : Rho × Mat) (s : Pair)
/-- The true answers, where a carried part is drawn from `ρ`. -/
def handing (ρ : Hand) : Core Empty (fun _ => Unit) Online.Truth :=
  { real (fixedHash H) S a s with
    make := fun _ old => do
      let k ← sample (old.elim (nonce 3) fun h => ρ h.y)
      pure ⟨join k (← sample (nonce 2)), [], 0⟩ }
/-- The rule for the attempt out of which the call carries a part. -/
def handOf (ρ : ℕ → Hand) : Empty ⊕ Ask → Hand
  | .inr (.attempt (some j)) => ρ j
  | _ => freshHand
/-- The game in which the attempt `j` hands on a part drawn from `ρ j`. -/
def play (ρ : ℕ → Hand) (x : Empty ⊕ Ask) : State Online.Truth → PMF (Answer x × State Online.Truth) :=
  step S (handing H S a s (handOf ρ x)) x
/-- A new attempt on a kept part drawn from `l`. -/
def made (l : PMF (Vec 3 ℤ)) : PMF Online.Truth := l.bind fun k => (nonce 2).map fun f => ⟨join k f, [], 0⟩

theorem law_make (ρ : Hand) (j : ℕ) (old : Option Online.Truth) :
    law ((handing H S a s ρ).make j old) = made (old.elim (nonce 3) fun h => ρ h.y) := by
  simp only [handing, law_bind, law_sample, law_pure]; rfl
theorem made_nonce : made (nonce 3) = (nonce 5).map fun y => ⟨y, [], 0⟩ := by
  rw [nonce_join, PMF.map_bind]; simp only [PMF.map_comp]; rfl
theorem game_update (ρ : ℕ → Hand) {k : ℕ} (τ : Hand) {x : Ask} (hx : x ≠ .attempt (some k)) :
    play H S a s (update ρ k τ) (.inr x) = play H S a s ρ (.inr x) := by
  rcases x with (_ | j) | _ | _ | _ | _ | _ | _ <;> try rfl
  simp only [play, handOf, update_of_ne fun e : j = k => hx (e ▸ rfl)]

variable (g : α → Log → ℝ≥0∞) (ρ : ℕ → Hand) {k : ℕ}
/-- Once the kept part of `k` is spent, its rule is never read. -/
theorem val_spent (τ : Hand) (p : Driver α) {st : State Online.Truth} (h : Spent k st) :
    val (play H S a s (update ρ k τ)) (onLog g) p st = val (play H S a s ρ) (onLog g) p st := by
  refine congrArg (mean · _) (lawWith_congr (Inv := Spent k) (fun x st h => ?_) (fun x st h => ?_) p h)
  · rcases x with y | x; · exact y.elim
    by_cases hx : x = .attempt (some k)
    · subst hx; exact (h.refuses S _).trans (h.refuses S _).symm
    · rw [game_update H S a s ρ τ hx]
  · rcases x with y | x; · exact y.elim
    exact h.keeps S _
/-- The data of a closed attempt are never read. -/
theorem val_closed (h h' : Online.Truth) (m : Bytes) (p : Driver α) {st : State Online.Truth} (hk : k < st.attempts.length) :
    val (play H S a s ρ) (onLog g) p (st.put k ⟨h, .closed, m⟩) =
      val (play H S a s ρ) (onLog g) p (st.put k ⟨h', .closed, m⟩) := by
  induction p generalizing st with
  | ret x => rw [val_ret, val_ret]; rfl
  | draw l f ih => simp only [val_draw, ih _ hk]
  | ask x f ih =>
    rcases x with y | x; · exact y.elim
    rw [val_ask, val_ask]
    by_cases hx : named x = some k
    · simp only [play, step_closed S _ hx hk, mean_pure]; exact ih _ hk
    · simp only [play, step_frame S _ hx hk, mean_map]
      exact mean_congr _ fun o ho => ih _ (hk.trans_le (step_length S _ o ho).1)

/-- The record with the nonce `y`. -/
def onNonce (r : Rec Online.Truth) (y : Vec 5 ℤ) : Rec Online.Truth := ⟨⟨y, r.hidden.ct, r.hidden.c⟩, r.stage, r.msg⟩
/-- The state with the record `t.2` at `k`, on the nonce `y`. -/
def plug (k : ℕ) (y : Vec 5 ℤ) (t : State Online.Truth × Rec Online.Truth) : State Online.Truth :=
  t.1.put k (onNonce t.2 y)
/-- The attempt `k` exists, and its kept part may still be carried. -/
def Open (k : ℕ) (t : State Online.Truth × Rec Online.Truth) : Prop := k < t.1.attempts.length ∧ t.2.stage.Free
/-- The view that an attempt on the nonce `y` has of its low part. -/
abbrev viewOf (A : Mat) (y : Vec 5 ℤ) : View := lowView (A.app (modq y))
/-- `c~` and `c` for a message and high bits. -/
def challenge (msg : Bytes) (w1 : Tops) : Bytes × Chal :=
  let ct := take 48 (H (take 64 (H (take 64 (H (PK.of a (image a.2 s)).encode) ++ msg)) ++ w1Encode w1))
  (ct, sampleInBall (H ct))

theorem top_eq (τ : Hand) (h : Online.Truth) (msg : Bytes) : (handing H S a s τ).top h msg =
    pure (tops (a.2.app (modq h.y)), ⟨h.y, (challenge H a s msg (tops (a.2.app (modq h.y)))).1,
      (challenge H a s msg (tops (a.2.app (modq h.y)))).2⟩) := by
  simp only [handing, real, digest, challengeOf, fixedHash, challenge, LowerBounds.Exact.prog_pure_bind]

/-- A step on an attempt whose kept part is free: it reads the view alone and leaves the part free, or it spends the part. -/
theorem act_open (τ : Hand) (x : Ask) {r : Rec Online.Truth} (hr : r.stage.Free) :
    (∃ u : View → x.Reply × Rec Online.Truth × Log, (∀ v, (u v).2.1.stage.Free) ∧ ∀ y,
      act S (handing H S a s τ) x (onNonce r y) = .pure ((u (viewOf a.2 y)).1,
        onNonce (u (viewOf a.2 y)).2.1 y, (u (viewOf a.2 y)).2.2)) ∨
    ∀ y, ∀ o ∈ (act S (handing H S a s τ) x (onNonce r y)).support, ¬ o.2.1.stage.Free := by
  obtain ⟨h, sg, m⟩ := r
  cases x <;> rcases sg with _ | _ | clear | _ | _ | _ <;> (try exact hr.elim) <;>
    (try exact .inl ⟨fun _ => (none, ⟨h, _, m⟩, []), fun _ => hr, fun _ => rfl⟩)
  · refine .inr fun y o ho => ?_
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; exact id
  · rename_i j msg
    refine .inl ⟨fun v => (some fun i => (v i).1, ⟨⟨h.y, (challenge H a s msg fun i => (v i).1).1,
      (challenge H a s msg fun i => (v i).1).2⟩, .topped, msg⟩, [(msg, none)]), fun _ => trivial, fun y => ?_⟩
    simp only [act, onNonce, top_eq, law_pure, PMF.pure_map]
    rfl
  · rename_i j lie
    let o : View → Option (Leak 6) := fun v => if lie = none ∧ S.σ.low.Clear (leakOf v (scale (lie.getD h.c) s.2)) then none
      else some (leakOf v (scale (lie.getD h.c) s.2))
    refine .inl ⟨fun v => (some (o v), ⟨h, .low (o v).isNone, m⟩, []), fun _ => trivial, fun y => ?_⟩
    simp only [o, leakOf_lowView]
    exact (congrArg (PMF.map _) (law_pure _)).trans (PMF.pure_map _ _)
  · refine .inr fun y o ho => ?_
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; exact id

/-- From a state in which the kept part of `k` is free, the value of a run splits. -/
theorem splits_game (hg : ∀ x l, g x l ≤ 1) (p : Driver α) {t : State Online.Truth × Rec Online.Truth} (ht : Open k t) :
    Splits (viewOf a.2) fun τ y => val (play H S a s (update ρ k τ)) (onLog g) p (plug k y t) := by
  refine splits_run (h := fun τ => play H S a s (update ρ k τ)) (Open := Open k) (fun x t ht => ?_) p ht
  obtain ⟨st, r⟩ := t
  obtain ⟨hk, hf⟩ := ht
  rcases x with y | x; · exact y.elim
  by_cases hx : named x = some k
  · rcases ask_cases x with rfl | ⟨j, rfl⟩ | ⟨e, -⟩
    · cases hx
    · cases hx
      by_cases hc : S.carry
      · refine .inr fun f => .right (fun κ => mean (nonce 2) fun z => val (play H S a s ρ) (onLog g) (f (some ()))
          ((add st ⟨join κ z, [], 0⟩).put k { r with stage := .closed }))
          (fun κ => mean_le_one _ fun _ => val_le_one _ _ (fun _ => hg _ _) _ _) fun τ y => ?_
        rw [val_ask, play, plug, step_carry S _ (put_get st (onNonce r y) hk _) ⟨hc, hf⟩, law_make, mean_map, made, mean_bind]
        simp only [mean_map, Option.elim_some, handOf, update_self]
        refine congrArg _ (funext fun κ => congrArg _ (funext fun z => ?_))
        have hk' : k < (add st (⟨join κ z, [], 0⟩ : Online.Truth)).attempts.length := by rw [add_length]; exact hk.trans (Nat.lt_succ_self _)
        rw [put_put', show (⟨st.attempts, [] ++ st.log⟩ : State Online.Truth) = st from rfl, add_put _ _ hk,
          val_spent H S a s g ρ τ _ (.put hk' id _)]
        exact val_closed H S a s g ρ _ _ _ _ hk'
      · refine .inl ⟨fun _ => .pure (none, st, r), fun _ o ho => ?_, fun τ y => ?_⟩
        · rw [PMF.mem_support_pure_iff] at ho; exact ho ▸ ⟨hk, hf⟩
        · rw [PMF.pure_map]; exact step_carry_none S _ fun _ _ h => hc h.1
    · have hx' : x ≠ .attempt (some k) := fun h => by rw [h] at e; cases e
      rcases act_open H S a s (handOf ρ (.inr x)) x hf with ⟨u, u1, u2⟩ | sp
      · refine .inl ⟨fun v => .pure ((u v).1, ⟨st.attempts, (u v).2.2 ++ st.log⟩, (u v).2.1), fun v o ho => ?_, fun τ y => ?_⟩
        · rw [PMF.mem_support_pure_iff] at ho; exact ho ▸ ⟨hk, u1 v⟩
        · rw [game_update H S a s ρ τ hx', play, plug, step_act S _ e hx (put_get st _ hk _), u2, PMF.pure_map, PMF.pure_map,
            put_put']
          rfl
      · refine .inr fun f => .left (fun y => val (play H S a s ρ) (onLog g) (.ask (.inr x) f) (plug k y (st, r))) fun τ y => ?_
        rw [val_ask, val_ask, game_update H S a s ρ τ hx']
        refine mean_congr _ fun o ho => val_spent H S a s g ρ τ _ ?_
        rw [play, plug, step_act S _ e hx (put_get st _ hk _)] at ho
        obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
        exact .put ((put_length st _ _).symm ▸ hk) (sp y o' ho') _
  · have hx' : x ≠ .attempt (some k) := fun h => hx (h ▸ rfl)
    refine .inl ⟨fun _ => (play H S a s ρ (.inr x) st).map fun o => (o.1, o.2, r), fun _ o ho => ?_, fun τ y => ?_⟩
    · obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      exact ⟨hk.trans_le (step_length S _ o' ho').1, hf⟩
    · rw [game_update H S a s ρ τ hx', play, plug, step_frame S _ hx hk, PMF.map_comp]; rfl

/-- The middle pair of a kept part and a view is a product. -/
theorem middle_pair : (fun x => (keptOf x.1, lowView x.2)) <$> middleDraw =
    (nonce 3).bind fun κ => ((unif (Vec 6 Fq)).map lowView).map (κ, ·) := ext_mean fun φ => by
  simp only [middleDraw, mean_map', mean_bind', mean_pure', mean_bind, mean_map, mean_nonce_join, keptOf_join, mean_const]
theorem excess_kept (A : Mat) : excess ((nonce 5).map fun y => (keptOf y, viewOf A y))
    ((nonce 3).bind fun κ => ((unif (Vec 6 Fq)).map lowView).map (κ, ·)) = .ofReal (kept A) := by
  rw [kept, ofReal_statDist, middle_pair, realDraw]
  exact congrArg (excess · _) (ext_mean fun φ => by simp only [mean_map, mean_map'])

/-- From the moment at which the attempt `k` is made on a nonce that nothing has read. -/
theorem hop_made (hg : ∀ x l, g x l ≤ 1) (p : Driver α) {st : State Online.Truth} (hk : st.attempts.length = k) :
    (mean (made (nonce 3)) fun h => val (play H S a s (update ρ k trueHand)) (onLog g) p (add st h)) ≤
      (mean (made (nonce 3)) fun h => val (play H S a s (update ρ k freshHand)) (onLog g) p (add st h)) +
        2 * .ofReal (kept a.2) := by
  have := (splits_game H S a s g ρ hg p (k := k) (t := (add st ⟨0, [], 0⟩, ⟨⟨0, [], 0⟩, .ready, []⟩))
    ⟨by simp [← hk], trivial⟩).le (nonce 5) keptOf (nonce 3) ((unif (Vec 6 Fq)).map lowView)
  rw [excess_kept] at this
  have e (y : Vec 5 ℤ) : plug k y (add st ⟨0, [], 0⟩, ⟨⟨0, [], 0⟩, .ready, []⟩) = add st ⟨y, [], 0⟩ :=
    hk ▸ (add_eq_put st _ _).symm
  simpa only [made_nonce, mean_map, e] using this

/-- **One hop.** If all earlier attempts hand on fresh parts, then a fresh part in place of the kept part of `k` moves the value
by at most `2 ε_k`. -/
theorem hop (hg : ∀ x l, g x l ≤ 1) (hρ : ∀ j < k, ρ j = freshHand) (p : Driver α) :
    val (play H S a s (update ρ k trueHand)) (onLog g) p ⟨[], []⟩ ≤
      val (play H S a s (update ρ k freshHand)) (onLog g) p ⟨[], []⟩ + 2 * .ofReal (kept a.2) := by
  refine val_le_until (Inv := fun st => st.attempts.length ≤ k) (fun x st hs => ?_) p (Nat.zero_le _)
  rcases x with y | x; · exact y.elim
  have e (τ : Hand) : play H S a s (update ρ k τ) (.inr x) st = play H S a s ρ (.inr x) st := by
    by_cases hx : x = .attempt (some k)
    · subst hx
      have := List.getElem?_eq_none hs
      exact (step_absent S _ rfl this).trans (step_absent S _ rfl this).symm
    · rw [game_update H S a s ρ τ hx]
  by_cases hn : ∀ o ∈ (play H S a s ρ (.inr x) st).support, o.2.attempts.length ≤ k
  · exact .inl ⟨(e _).trans (e _).symm, (e _).symm ▸ hn⟩
  refine .inr fun f => ?_
  rw [val_ask, val_ask, e, e]
  push Not at hn
  obtain ⟨o, ho, hl⟩ := hn
  have hl' := (step_length S _ o ho).2
  rcases ask_cases x with rfl | ⟨j, rfl⟩ | ⟨e', -⟩
  · simp only [play, step_new, law_make, mean_map]
    exact hop_made H S a s g ρ hg _ (by simp only [Ask.isAttempt, Bool.toNat_true] at hl'; omega)
  · by_cases hf : ∃ r, st.attempts[j]? = some r ∧ S.carry ∧ r.stage.Free
    · obtain ⟨r, h1, h2⟩ := hf
      have hj := hρ j ((List.getElem?_eq_some_iff.1 h1).1.trans_le hs)
      simp only [play, step_carry S _ h1 h2, law_make, mean_map, handOf, hj]
      exact hop_made H S a s g ρ hg _ (by simp only [Ask.isAttempt, Bool.toNat_true] at hl'; rw [put_length]; omega)
    · rw [play, step_carry_none S _ fun r h1 h2 => hf ⟨r, h1, h2⟩, PMF.mem_support_pure_iff] at ho
      subst ho; exact absurd hs (not_le.2 hl)
  · simp only [e', Bool.toNat_false] at hl'; omega
end ExactSeeds.Proof.Detach
