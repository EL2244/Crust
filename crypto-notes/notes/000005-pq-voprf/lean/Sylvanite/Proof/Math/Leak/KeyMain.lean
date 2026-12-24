import Sylvanite.Proof.Math.Leak.KeyCalls
import Sylvanite.Proof.Math.Final.LawsLast
/-! One-more unforgeability on one key with the leakage of the code. -/
open ENNReal
namespace Sylvanite.Leak
open Function Final Model Suite Seeding Scheme Words Privacy
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {M : Model (TQ C N) (TR C N)}
  {L : N.Shows} {W : (C.suite N).Codec} {Good : P.PkWit → Prop} {kept : Kept C N} {n : ℕ}

theorem firstL_index {Q T ι α : Type} {R : Q → Type} (c : T → Comp Q R (Words × Option α))
    (ts : ι → T) (l : List ι) : Prod.map id (Option.map Prod.snd) <$>
      firstL (fun a => Prod.map id (Option.map (a, ·)) <$> c (ts a)) l = firstL c (l.map ts) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [firstL, List.map_cons, bind_map_left, _root_.map_bind, ← ih]
    congr 1; funext ⟨w, o⟩
    cases o
    · simp only [Prod.map, Option.map, Functor.map_map, id]
    · rfl

theorem det_keyAttempt (h : KeyShows L kept n) (t) : (keyAttempt L t).Det := by
  refine Det.of_mapped (f := Prod.snd) (snd_keyAttempt h.ok t ▸ ?_)
  refine Det.bind (Det.ask _) fun r => ?_
  split
  · dsimp only
    split_ifs
    · split
      · refine Det.bind (Det.subst (h.det ..) fun q => Det.ask (R := (C.suite N).R) (.inr (.inr q)))
          fun o => ?_
        cases o
        exacts [.pure _, Det.bind (Det.ask _) fun _ => .pure _]
      · exact .pure _
    · exact .pure _
  · exact .pure _

theorem det_base (q) : ((C.seeding N).base q).Det := by
  rcases q with (_ | _ | _ | _ | _ | _) | _
  all_goals first | exact Det.ask _ |
    exact (Det.ask _).bind fun _ => (Det.ask _).bind fun _ => Det.ask _

theorem det_firstL {Q T α : Type} {R : Q → Type} {c : T → Comp Q R (Words × Option α)}
    (h : ∀ t, (c t).Det) (ts) : (firstL c ts).Det := by
  induction ts with
  | nil => exact .pure _
  | cons t ts ih =>
    refine (h t).bind fun ⟨l, o⟩ => ?_
    cases o
    exacts [ih.map _, .pure _]

theorem det_forFin {Q α : Type} {R : Q → Type} {m} {c : Fin m → Comp Q R α} (h : ∀ i, (c i).Det) :
    (forFin c).Det := by
  induction m with
  | zero => exact .pure _
  | succ m ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .pure _

theorem det_keyGenL (h : KeyShows L kept n) (s) : (keyGen L s).Det := by
  refine Det.bind (Det.bind (det_forFin fun _ => ?_) fun _ => det_forFin fun _ => ?_) fun _ =>
    Det.subst (det_firstL (fun _ => (det_keyAttempt h _).map _) _) det_base
  all_goals exact Det.ask _

/-- The matrix and the id of the key are those that anyone computes. -/
def Public (H : ∀ q, (C.suite N).R q) (sk : (C.suite N).ServerKey) : Prop :=
  C.toA (H (.inl (.expA sk.pk.seed))) = some sk.A ∧ sk.kid = H (.inl (.kid sk.pk sk.π))

theorem attempt_public {H t l sk} (h : (l, some sk) ∈ ((keyAttempt L t).eval H).support) :
    Public H sk := by
  simp only [keyAttempt, eval_bind, Suite.hash, eval_ask, PMF.pure_bind] at h
  split at h
  · rename_i A hA
    split_ifs at h
    · split at h
      · simp only [eval_bind, PMF.mem_support_bind_iff] at h
        obtain ⟨⟨l', _ | π⟩, -, h⟩ := h
        · simp at h
        · simp at h
          obtain ⟨-, rfl⟩ := h
          exact ⟨hA, rfl⟩
      · simp at h
    · split at h <;> simp at h
    · simp at h
  · simp at h

theorem mem_firstP {α} {q : PMF (Words × Option α)} {m s a} (h : (s, some a) ∈ (firstP q m).support) :
    ∃ l, (l, some a) ∈ q.support := by
  induction m generalizing s with
  | zero => simp [firstP] at h
  | succ m ih =>
    obtain ⟨⟨l, _ | b⟩, hx, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    · obtain ⟨⟨s', o⟩, h, e⟩ := (PMF.mem_support_map_iff ..).1 h
      obtain rfl : o = some a := (Prod.mk.inj e).2
      exact ih h
    · obtain rfl : a = b := Option.some.inj (Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 h)).2
      exact ⟨l, hx⟩

variable (kept) in
noncomputable def keptVal (H : ∀ q, (C.suite N).R q) (k : (C.suite N).ServerKey) (p : Words) : Words :=
  ((kept k.pk k.π p).val H).getD []

section
variable (h : KeyShows L kept n) (H : ∀ q, (C.suite N).R q)
include h

theorem eval_kept (k p) : (kept k.pk k.π p).eval H = PMF.pure (keptVal kept H k p) := by
  obtain ⟨l, e⟩ := (h.detKept k.pk k.π p).eval_pure (H := H)
  rw [keptVal, (h.detKept ..).val_of_eval e, e]; rfl

theorem law_keyAttempt : ((PMF.uniformOfFintype _).bind fun t => (keyAttempt L t).eval H) =
    (heldLaw L H).map (moreW fun a => (keptVal kept H a.1 a.2, a.1)) := by
  rw [heldLaw, PMF.map_bind]
  congr 1; funext t
  obtain ⟨⟨l, o⟩, e⟩ := (det_keyAttempt h t).eval_pure (H := H)
  rw [held, eval_map, e, PMF.pure_map, PMF.pure_map]
  cases o with
  | none => rfl
  | some k =>
    simp only [more, Option.elim, keptVal, h.replay H t l k ((det_keyAttempt h t).val_of_eval e)]
    rfl

theorem law_firstL (m) : ((piPMF fun _ : Fin m => PMF.uniformOfFintype (C.seeding N).KT).bind fun ts =>
    (firstL (keyAttempt L) (List.ofFn ts)).eval H) =
      (firstP (heldLaw L H) m).map (moreS fun a => (keptVal kept H a.1 a.2, a.1)) := by
  rw [eval_firstL_iid, law_keyAttempt h, firstP_more]

theorem ex_own (k : (C.suite N).ServerKey) (w : Shown → ℝ≥0∞) :
    onOk (firstP (heldLaw L H) P.keyTries) (fun s a => w (s.1, s.2 ++ keptVal kept H k a.2)) ≤
      Ex ((own L kept k.pk k.π).eval H) w := by
  have e : ((PMF.uniformOfFintype _).bind fun t => ((fun o => o.2.elim (o.1, none) fun _ =>
      (([] : Words), some (pattern L t))) <$> keyAttempt L t).eval H) =
      (heldLaw L H).map (moreW fun a => ([], a.2)) := by
    rw [heldLaw, PMF.map_bind]
    congr 1; funext t
    rw [held, eval_map, eval_map, PMF.map_comp]
    congr 1; funext ⟨l, o⟩; cases o <;> rfl
  unfold Leak.own
  rw [eval_bind, eval_coin]
  simp only [eval_bind]
  rw [← PMF.bind_bind, eval_firstL_iid, e, firstP_more, ex_bind, ex_map]
  refine ex_mono _ fun ⟨s, o⟩ _ => ?_
  cases o with
  | none => exact zero_le
  | some a =>
    refine le_of_eq (Eq.symm ?_)
    show Ex (Comp.eval H (_ <$> _)) _ = _
    rw [eval_map, eval_kept h, PMF.pure_map, ex_pure]
    simp [more]
end

/-- The typed game once the key exists. -/
noncomputable def play (W : (C.suite N).Codec) (t₀ : (C.suite N).H.Tag) (X : OneAdv M ℕ)
    (sk : (C.suite N).ServerKey) : M.Prog Bool :=
  hon (upC (expandKey sk.pk sk.π)) >>= fun ck =>
    serve (rightH W sk ck (W.pk (sk.pk, sk.π))) (X ([0], some (W.pk (sk.pk, sk.π), kref C ck.kid)))
      ([], fun _ => 0) >>= fun o => hon (judgeR sk (parsed W t₀ o.1) o.2.2)

noncomputable def gameR (W : (C.suite N).Codec) (t₀ : (C.suite N).H.Tag) (X : OneAdv M ℕ)
    (ts : Fin P.keyTries → (C.seeding N).KT) : M.Prog Bool :=
  hon (upC (firstSome (fun a => Option.map (a, ·) <$> (C.seeding N).keyAttempt (ts a))
    (List.finRange _))) >>= fun k => k.elim (pure false) fun k => play W t₀ X k.2

theorem typed_gameR (t₀) (X : OneAdv M ℕ) : typedOmu (cache W t₀ X) =
    coin (PMF.uniformOfFintype Digest) >>= fun s =>
      hon (liftR ((C.seeding N).keyTapes s)) >>= gameR W t₀ X := by
  rw [typed_game]
  congr 1; funext s
  unfold Seeding.keyGen liftR Model.hon
  erw [subst_bind, subst_bind, bind_assoc]; rfl

variable {H : ∀ q, TR C N q} {τ : Type} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ)

theorem play_told (hpk : Injective W.pk) (t₀ gen) (A : OneAdv M Shown) {sk} (hs : Public (ind H) sk) :
    (M.at H e t).run (play (M := M) W t₀ (told (M := M) W gen A) sk) =
      ((gen sk.pk sk.π).eval (ind H)).bind fun g => (M.at H e t).run (tail (M := M) W t₀ A sk g) := by
  have ek : (upC (expandKey sk.pk sk.π)).eval H = PMF.pure ⟨sk.kid, sk.full⟩ :=
    (eval_upC ..).trans (congrArg PMF.pure (congr (congrArg ClientKey.mk hs.2.symm)
      (congrArg (Params.FullKey.mk _) (congrArg (Option.getD · 0) hs.1))))
  refine (at_run_hon_bind H e t _ _).trans ((congrArg (PMF.bind · _) ek).trans
    ((PMF.pure_bind ..).trans ?_))
  rw [← eval_upC]
  refine Eq.trans (congrArg _ ?_) (at_run_hon_bind H e t _ _)
  simp only [told, Option.bind_some, partialInv_left hpk _]
  erw [partialInv_left kref_inj _]
  simp only [serve_bind, serve_alone, bind_map_left, bind_assoc]
  rfl

/-- The chance that a game returns `true` under `H`. -/
noncomputable def win (c : M.Prog Bool) : ℝ≥0∞ := Pr ((M.at H e t).run c) (· = true)

theorem win_false : win (H := H) e t (pure false) = 0 :=
  pr_eq_zero fun b hb => by
    obtain rfl := (PMF.mem_support_pure_iff ..).1 ((run_pure' (M := M.at H e t) false) ▸ hb); simp

theorem win_hon {α} (c : Comp (TQ C N) (TR C N) α) (f : α → M.Prog Bool) :
    win (H := H) e t (hon c >>= f) = Ex (c.eval H) fun a => win (H := H) e t (f a) :=
  (congrArg (Pr · (· = true)) (at_run_hon_bind H e t _ _)).trans (pr_bind_ex ..)

theorem win_coin {α} (p : PMF α) (f : α → M.Prog Bool) :
    win (H := H) e t (coin p >>= f) = Ex p fun a => win (H := H) e t (f a) :=
  (congrArg (Pr · (· = true)) (run_coin_bind (M := M.at H e t) p f)).trans (pr_bind_ex ..)

theorem eval_keyGenOn (ts) : ((liftR (keyGenOn L ts)).eval H).map (Prod.map id (Option.map Prod.snd))
    = (firstL (keyAttempt L) (List.ofFn ts)).eval (ind H) := by
  rw [List.ofFn_eq_map, ← firstL_index, eval_map, ← eval_upC]; rfl

theorem win_gameL (t₀) (A : OneAdv M Shown) (ts) : win (H := H) e t (gameL L W t₀ A ts) =
    onOk ((firstL (keyAttempt L) (List.ofFn ts)).eval (ind H)) fun g sk =>
      win (H := H) e t (tail W t₀ A sk g) := by
  rw [gameL, win_hon, ← eval_keyGenOn, onOk, ex_map]
  refine ex_congr _ fun ⟨s, o⟩ _ => ?_
  cases o
  exacts [win_false e t, rfl]

theorem win_gameR (h : L.Ok) (t₀) (X : OneAdv M ℕ) (ts) : win (H := H) e t (gameR W t₀ X ts) =
    onOk ((firstL (keyAttempt L) (List.ofFn ts)).eval (ind H)) fun _ sk =>
      win (H := H) e t (play W t₀ X sk) := by
  rw [gameR, win_hon, ← eval_keyGenOn, onOk, ex_map]
  refine (congrArg (Ex · _) ((congrArg (fun c => (liftR c).eval H) (snd_keyGenOn h ts).symm).trans
    ((congrArg _ (subst_map ..)).trans (eval_map ..)))).trans ((ex_map ..).trans ?_)
  refine ex_congr _ fun ⟨s, o⟩ _ => ?_
  cases o
  exacts [win_false e t, rfl]

theorem ex_tapes (h : KeyShows L kept n) (H m) (u : Shown → (C.suite N).ServerKey → ℝ≥0∞) :
    (Ex (piPMF fun _ : Fin m => PMF.uniformOfFintype (C.seeding N).KT) fun ts =>
      onOk ((firstL (keyAttempt L) (List.ofFn ts)).eval H) u) =
    onOk (firstP (heldLaw L H) m) fun s a => u (s.1, s.2 ++ keptVal kept H a.1 a.2) a.1 := by
  rw [← ex_bind, law_firstL h, ex_map]
  exact ex_congr _ fun ⟨s, o⟩ _ => by cases o <;> rfl

theorem held_public {H m s a} (hx : (s, some a) ∈ (firstP (heldLaw L H) m).support) :
    Public H a.1 := by
  obtain ⟨l', hl⟩ := mem_firstP hx
  obtain ⟨t', -, hl⟩ := (PMF.mem_support_bind_iff ..).1 hl
  rw [held, eval_map] at hl
  obtain ⟨⟨l'', _ | k⟩, hk, e'⟩ := (PMF.mem_support_map_iff ..).1 hl
  · cases e'
  obtain rfl := Option.some.inj (Prod.mk.inj e').2
  exact attempt_public hk

theorem win_told (hpk : Injective W.pk) (t₀ gen) (A : OneAdv M Shown) {sk} (hs : Public (ind H) sk) :
    win (H := H) e t (play W t₀ (told W gen A) sk) =
      Ex ((gen sk.pk sk.π).eval (ind H)) fun g => win (H := H) e t (tail W t₀ A sk g) := by
  unfold win
  rw [play_told e t hpk t₀ gen A hs, pr_bind_ex]

theorem mix_at (h : KeyShows L kept n) (hpk : Injective W.pk) (t₀) (A : OneAdv M Shown) :
    (1 - failP (heldLaw L (ind H)) ^ P.keyTries) * win (H := H) e t
      (coin (piPMF fun _ => PMF.uniformOfFintype _) >>= gameL L W t₀ A) ≤
    win (H := H) e t (coin (piPMF fun _ => PMF.uniformOfFintype _) >>=
      gameR W t₀ (redKey L W kept A)) := by
  rw [win_coin, win_coin]
  simp only [win_gameL, win_gameR e t h.ok]
  rw [ex_tapes h, ex_tapes h, ← (h.apart _).mix _ fun s k p =>
    win (H := H) e t (tail W t₀ A k (s.1, s.2 ++ keptVal kept (ind H) k p))]
  refine ex_mono _ fun ⟨s, o⟩ hx => ?_
  cases o with
  | none => exact le_rfl
  | some a =>
    exact (ex_own h _ a.1 fun g => win (H := H) e t (tail W t₀ A a.1 g)).trans
      (win_told e t hpk t₀ (Leak.own L kept) A (held_public hx)).ge

theorem allFail_at (h : KeyShows L kept n) (m) :
    Pr ((M.at H e t).run (allFail M m)) (· = true) = failP (heldLaw L (ind H)) ^ m := by
  refine (congrArg (Pr · _) ((at_run_hon H e t _).trans (eval_upC ..))).trans ?_
  rw [← funext (snd_keyAttempt h.ok), eval_map, eval_bind, eval_coin, ← failP_firstP]
  simp only [← snd_firstL, eval_map, ← PMF.map_bind]
  rw [law_firstL h, Pr_map, Pr_map, Pr_map, pr_eq_ex]
  exact ex_congr _ fun ⟨s, o⟩ _ => by cases o <;> simp [more]

theorem le_of_mix {f x y θ : ℝ≥0∞} {k m : ℕ} (hθ : θ < 1) (h0 : θ ≠ 0) (hk : k ≠ 0) (hx : x ≤ 1)
    (h : (1 - f ^ k) * x ≤ y) : x ≤ (1 - θ ^ k)⁻¹ * y + (θ ^ m)⁻¹ * f ^ m := by
  rcases le_total f θ with c | c
  · refine le_add_right ?_
    have p : 1 - θ ^ k ≠ 0 := (tsub_pos_of_lt (pow_lt_one₀ zero_le hθ hk)).ne'
    calc x = (1 - θ ^ k)⁻¹ * ((1 - θ ^ k) * x) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel p (by simp), one_mul]
      _ ≤ _ := mul_le_mul_right (le_trans (by gcongr) h) _
  · refine le_add_left (hx.trans ?_)
    rw [← ENNReal.inv_mul_cancel (pow_ne_zero m h0) (pow_ne_top hθ.ne_top)]
    gcongr

theorem le_of_mix' {f x y : ℝ≥0∞} (hx : x ≤ 1) (h : (1 - f) * x ≤ y) : x ≤ y + f := by
  calc x = 1 * x := (one_mul x).symm
    _ ≤ (1 - f + f) * x := by gcongr; exact le_tsub_add
    _ ≤ y + f * 1 := by rw [add_mul]; gcongr
    _ = _ := by rw [mul_one]

/-! ### Queries -/

/-- Strings, seeded queries and the adversary's own. -/
noncomputable abbrev wGame (M : Model (TQ C N) (TR C N)) : M.E ⊕ TQ C N → ℕ :=
  Sum.elim M.cost (Sum.elim (fun _ => 1) (C.seeding N).wSeed)

theorem free_up {α} (c : (C.suite N).M α) : (hon (upC c) : M.Prog α).Cost (wGame M) 0 :=
  Cost.subst (w := Sum.elim (fun _ => 1) (C.seeding N).wSeed) (w' := wGame M)
    (fun q => Cost.ask (R := SumR M.RE (TR C N)) (.inr q)) (Cost.liftR (cost_lift_seed c))

theorem free_alone {G α} {RG : G → Type} (c : (C.suite N).M α) :
    (up c : M.Adv G RG α).Cost (Sum.elim (wGame M) fun _ => 0) 0 :=
  Cost.subst (fun _ => Cost.ask ..) (free_up c)

theorem free_rightH (sk k pk q s) :
    (hon (rightH W sk k pk q s) : M.Prog _).Cost (wGame M) 0 := by
  have m {α β} (f : α → β) (c : (C.suite N).M α) : (hon (f <$> upC c) : M.Prog β).Cost (wGame M) 0 :=
    (congrArg (Cost _ · 0) (subst_map ..)).mpr ((free_up c).map f)
  rcases q with _ | _ | _
  · simp only [rightH, rightEval]
    split
    · split <;> exact m ..
    · exact .pure ..
  · simp only [rightH, rightCheck]
    split
    exacts [m .., .pure ..]
  · exact .pure ..

theorem cost_served {α Λ} {B : M.Adv One (fun q => q.srv.Ans ℕ) α} {q}
    (h : B.Cost (Sum.elim (wGame M) fun _ => 0) q) (sk k pk s) (j : _ → (C.suite N).Forgery × Λ)
    (v : Λ → _) : (serve (rightH W sk k pk) B s >>= fun o =>
      hon (judgeR sk (j o).1 (v (j o).2)) : M.Prog Bool).Cost (wGame M) q := by
  refine Cost.bind (m := 0) (Cost.sim ?_ h s) fun o => ?_
  · rintro (q | q) s
    exacts [(Cost.ask _).map _, free_rightH ..]
  · unfold judgeR
    split_ifs
    exacts [free_up _, .pure ..]

theorem calls_cost {w : (M.E ⊕ TQ C N) ⊕ One → ℕ} {v : One → ℕ} {c : ℕ} (g ld kid)
    (h1 : ∀ t x y b, (up (checkShown W kid t x y b) : M.Adv One (fun q => q.srv.Ans ℕ) _).Cost w c)
    (h2 : ∀ q, w (.inr q) + c * q.wCheck ≤ v q) (q u) : (calls W g ld kid q u).Cost w (v q) := by
  rcases q with _ | _ | _
  · exact ((Cost.ask _).map _).mono (le_self_add.trans (h2 _))
  · exact (Cost.ask _).bind' (fun _ => (h1 ..).map _) (by simpa [One.wCheck] using h2 (.check ..))
  · exact ((Cost.ask _).map _).mono (le_self_add.trans (h2 _))

theorem cost_wrapped {A : OneAdv M Shown} {q} (h : ∀ k, Model.Hashes (A k) q) (g ld kid k) :
    (Prod.fst <$> wrap (calls W g ld kid) (A k) ()).Cost (Sum.elim (wGame M) fun _ => 0) q := by
  refine Cost.map (wrap_eq .. ▸ Cost.sim ?_ (h k) ()) _
  rintro (q | q) s
  · refine Cost.map ((Cost.ask _).mono ?_) _
    rcases q with q | q | q | q
    exacts [le_rfl, le_rfl, Nat.zero_le 1, (ite_le_sup ..).trans (by simp)]
  · exact calls_cost (c := 0) (v := fun _ => 0) g ld kid (fun _ _ _ _ => free_alone _) (by simp) q s

theorem cost_gameL {A : OneAdv M Shown} {q} (h : ∀ k, Model.Hashes (A k) q) (t₀ ts) :
    (gameL L W t₀ A ts).Cost (wGame M) q := by
  refine Cost.bind0 (free_up _) fun ⟨g, o⟩ => ?_
  cases o
  · exact .pure ..
  · exact Cost.bind0 (free_up _) fun ld => cost_served (cost_wrapped h ..) _ _ _ _
      (fun o => (parsed W t₀ o.1, o.2.2)) id

theorem cost_gameR {A : OneAdv M Shown} {q} (h : ∀ k, Model.Hashes (A k) q) (gen t₀ ts) :
    (gameR W t₀ (told W gen A) ts).Cost (wGame M) q := by
  refine Cost.bind0 (free_up _) fun o => ?_
  cases o
  · exact .pure ..
  refine Cost.bind0 (free_up _) fun ck => cost_served ?_ _ _ _ _ (fun o => (parsed W t₀ o.1, o.2.2)) id
  unfold told
  split
  · exact Cost.bind0 (free_alone _) fun _ => Cost.bind0 (free_alone _) fun _ => cost_wrapped h ..
  · exact .pure ..

theorem cost_own (h : L.Ok) {w : (C.suite N).Q → ℕ} {c n}
    (hc : ∀ t, ((C.seeding N).keyAttempt t).Cost w c) (hn : ∀ pk π p, (kept pk π p).Cost w n) (pk π) :
    (own L kept pk π).Cost w (P.keyTries * c + n) := by
  refine Cost.bind0 (.coin _ 0) fun ts => Cost.bind ((cost_firstL _ (n := c) (fun t =>
    Cost.map (cost_keyAttempt h (hc t)) _) _).mono (by simp)) fun r => ?_
  split
  exacts [(hn ..).map _, .pure ..]

theorem kid_attempt (t) : ((C.seeding N).keyAttempt t).Cost wKid 1 := by
  refine .bind' (m := 1) (Cost.ask _) (fun r => ?_) le_rfl
  dsimp only
  split
  · split_ifs
    · split
      · refine .bind0 (Cost.subst (fun q => Cost.ask (w := wKid) (.inr (.inr q))) (Cost.zero _))
          fun π => ?_
        split
        exacts [.bind' (Cost.ask _) (fun _ => .pure _ 0) (Nat.le_refl 1), .pure _ _]
      · exact .pure _ _
    · exact .pure _ _
  · exact .pure _ _

theorem redKey_bounded (h : KeyShows L kept n) {c} (hc : ∀ t, ((C.seeding N).keyAttempt t).QBound c)
    {A : OneAdv M Shown} {qH qE qV} (hA : A.Bounded qH qE qV) :
    (redKey L W kept A).Bounded (qH + P.keyTries * (c + 2) + n + 1 + qV) qE qV := fun k => by
  have q {α} {c : (C.suite N).M α} {n m} (h : c.QBound n) (h' : c.Cost wKid m) :
      Model.Hashes (up c : M.Adv One (fun q => q.srv.Ans ℕ) α) (n + 2 * m) := .hon (qb_up h h')
  have chk (w : (C.suite N).Q → ℕ) {a} (hw : ∀ k t, w (.inl (.ht k t)) = a) (kid t x y b) :
      (checkShown W kid t x y b).Cost w a := by
    unfold checkShown; split
    exacts [hw _ _ ▸ (Cost.ask _).map _, .pure ..]
  have cl (w : One → ℕ) {m} (h : ∀ k, Calls (A k) w m) : Calls (redKey L W kept A k) w m := by
    unfold redKey told
    split
    · exact Cost.bind0 (Calls.alone ..) fun g => Cost.bind0 (Calls.alone ..) fun ld =>
        (Calls.wrap (calls_cost (c := 0) g ld _ (fun _ _ _ _ => Calls.alone ..) (by simp)) (h _) ()).map _
    · exact .pure ..
  refine ⟨?_, cl _ fun k => (hA k).2.1, cl _ fun k => (hA k).2.2⟩
  unfold redKey told
  split
  · refine Cost.bind' (q (cost_own h.ok hc h.cost ..) (cost_own h.ok kid_attempt h.noKid ..))
      (fun g => (q (n := 1) (m := 0) ((Cost.ask _).map _) ((Cost.ask _).map _)).bind fun ld =>
      (Hashes.wrap (w := One.wCheck) (calls_cost (c := 1) g ld _ (fun _ _ _ _ =>
        q (m := 0) (chk _ (fun _ _ => rfl) ..) (chk _ (fun _ _ => rfl) ..)) (by simp))
        (hA _).1 (hA _).2.2 ()).map _) (le_of_eq (by ring))
  · exact .pure ..

/-! ### The reduction -/

section
variable (h : KeyShows L kept n) (hW : W.Ok) (hc : CtFirst W) (hpk : Injective W.pk) {ok}
  (hM : M.Pointwise ok) {ε} (hT : KeyTapes M ε) (t₀) {A : OneAdv M Shown} {qH}
  (hA : ∀ k, Model.Hashes (A k) qH)
include h hW hc hpk hM hT hA

theorem one_le_of {a b : ℝ≥0∞} {m} (num : ∀ f x y : ℝ≥0∞, x ≤ 1 → (1 - f ^ P.keyTries) * x ≤ y →
      x ≤ a * y + b * f ^ m) :
    (freshL L W Good).omuAdv (one A) ≤
      a * (M.run (typedOmu (cache W t₀ (redKey L W kept A))) true + ε qH)
        + b * M.run (allFail M m) true + ε qH := by
  refine (one_le_gameL hW hc (det_keyGenL h) hM t₀ A).trans ?_
  rw [typed_gameR]
  simp only [← pr_true_eq]
  refine (hT _ _ (cost_gameL hA t₀) _).1.trans (add_le_add (le_trans ?_ (add_le_add
    (mul_le_mul_right (hT _ _ (cost_gameR hA _ t₀) _).2 a) le_rfl)) le_rfl)
  have := hM.pr_le_sum (Finset.univ : Finset Bool) (B := fun _ => Bool) (ε := 0)
    (c := coin (piPMF fun _ => PMF.uniformOfFintype _) >>= gameL L W t₀ A) (E := (· = true))
    (d := fun i => cond i (coin (piPMF fun _ => PMF.uniformOfFintype _) >>=
      gameR W t₀ (redKey L W kept A)) (allFail M m)) (F := fun _ => (· = true))
    (a := fun i => cond i a b) fun H _ τ e t => by
      rw [Fintype.sum_bool, add_zero]
      exact (num _ _ _ (Pr_le_one ..) (mix_at e t h hpk t₀ A)).trans_eq
        (congrArg (_ + b * ·) (allFail_at e t h m).symm)
  rwa [Fintype.sum_bool, add_zero] at this

/-- **One key, with leakage.** The forger with its own attempts wins the typed game as often, up to
the factor, `θ^-m` times the chance that `m` attempts fail, and the tape error twice. -/
theorem one_le_rate {θ : ℝ≥0∞} (hθ : θ < 1) (h0 : θ ≠ 0) (hk : P.keyTries ≠ 0) (m : ℕ) :
    (freshL L W Good).omuAdv (one A) ≤
      (1 - θ ^ P.keyTries)⁻¹ * (M.run (typedOmu (cache W t₀ (redKey L W kept A))) true + ε qH)
        + (θ ^ m)⁻¹ * M.run (allFail M m) true + ε qH :=
  one_le_of h hW hc hpk hM hT t₀ hA fun _ _ _ => le_of_mix hθ h0 hk

/-- The same with the chance that KeyGen fails as an additive term. -/
theorem one_le_fail : (freshL L W Good).omuAdv (one A) ≤
    M.run (typedOmu (cache W t₀ (redKey L W kept A))) true + M.run (allFail M P.keyTries) true
      + 2 * ε qH :=
  (one_le_of h hW hc hpk hM hT t₀ hA (a := 1) (b := 1) fun _ _ _ hx h => by
    simpa using le_of_mix' hx h).trans_eq (by ring)
end

end Sylvanite.Leak
