import Nunatak.Whole.Kmac.Proof.Join
/-! # What a program gives when its calls are answered within a class

A solver that answers true whenever the records at names of runs lie in one class, and false whenever they miss a rare class, tells
a function with records of the first class from a random one. The file also follows the dealer of key generation up to its message
of round 2. -/
noncomputable section
namespace Nunatak.Whole.Kmac
open Classical Function Common Common.Channels Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Engine.Keygen.Hybrids
open Nunatak.Engine.Labels (under_keeps_none under_keeps_some)
open scoped ENNReal

/-! ## Answers within a class -/
section Under
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
/-- Each result has `P` on the paths on which each call is answered within `good`. -/
def Under (good : (x : Q) → R x → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Under good P (k b)
  | .ask x k => ∀ r, good x r → Under good P (k r)
namespace Under
variable {good : (x : Q) → R x → Prop} {good' : (x : Q') → R' x → Prop} {P P₁ : α → Prop} {P' : β → Prop} {p : Prog Q R α}
theorem bind {f : α → Prog Q R β} (hp : Under good P p) (hf : ∀ a, P a → Under good P' (f a)) : Under good P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r g => ih r (hp r g)
theorem map (f : α → β) (hp : Under good (fun a => P' (f a)) p) : Under good P' (f <$> p) :=
  hp.bind (f := fun a => Pure.pure (f a)) fun _ h => h
theorem mono (hp : Under good P p) (h : ∀ a, P a → P₁ a) : Under good P₁ p := by
  simpa using hp.bind (f := Pure.pure) (P' := P₁) h
theorem of_leaves (hp : Leaves P p) : Under good P p := by
  induction p with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r _ => ih r (hp r)
theorem all (h : ∀ a, P a) (p : Prog Q R α) : Under good P p := of_leaves (leaves_all h p)
theorem and (hp : Under good P p) (h : Under good P₁ p) : Under good (fun a => P a ∧ P₁ a) p := by
  induction p with
  | ret a => exact ⟨hp, h⟩
  | draw l k ih => exact fun b => ih b (hp b) (h b)
  | ask x k ih => exact fun r g => ih r (hp r g) (h r g)
theorem leaves (hp : Under good P p) (h : ∀ x r, good x r) : Leaves P p := by
  induction p with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r (h x r))
theorem call (x : Q) : Under good (good x) (Common.call x) := fun _ g => g
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Under good' (fun r => good x r.1) (h x s))
    (hp : Under good P p) (s : σ) : Under good' (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact (hh x s).bind fun r g => ih r.1 (hp r.1 g) r.2
theorem via {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, Under good' (good x) (g x)) (hp : Under good P p) :
    Under good' P (p.via g) := by
  induction p with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact (hg x).bind fun r e => ih r (hp r e)
end Under
end Under

/-! ## A solver that tells -/
section Tells
variable {O H Y α : Type} {RO : O → Type}
/-- The answers in which each record at the name of a run has `Φ`. -/
def atRuns (Φ : Y → Prop) : (x : O ⊕ H × Name) → Two RO (fun _ => Y) x → Prop
  | .inl _, _ => True
  | .inr y, v => y.2.isRight → Φ v
variable [Fintype Y] [Nonempty Y]
theorem rare_le {W : Y → Prop} {ε : ℝ≥0∞} (hW : mean (unif Y) (fun v => ind (W v)) ≤ ε)
    {D : Prog (Empty ⊕ H × Name) (Two (fun _ => Unit) fun _ => Y) Prop} (no : Under (atRuns fun v => ¬ W v) Not D) {n : ℕ}
    (hn : D.Calls atRun n) {ω : Type} (g : (x : Empty) → ω → PMF (Unit × ω)) (T : H × Name → Option Y) (w : ω)
    (hT : ∀ y v, T y = some v → y.2.isRight → ¬ W v) :
    mean (lawWith (under g (keeps (V' := fun _ : H × Name => Y) fun _ => unif Y)) D (T, w)) (fun r => ind r.1) ≤ n * ε := by
  induction D generalizing n T w with
  | ret a => exact (mean_lawWith_pure ..).le.trans ((ind_neg no).le.trans zero_le)
  | draw l k ih => exact (mean_lawWith_sample_seq ..).le.trans (mean_le _ fun b _ => ih b (no b) (hn b) T w hT)
  | ask x k ih =>
    rcases x with e | y
    · exact e.elim
    refine (mean_bind _ _ _).le.trans ?_
    rcases h : T y with _ | v
    swap
    · rw [under_keeps_some _ _ h, mean_pure]
      exact (ih v (no v (hT y v h)) (hn.2 v) T w hT).trans (by gcongr; exact Nat.sub_le _ _)
    rw [under_keeps_none _ _ h, mean_map]
    have next (v : Y) (hv : y.2.isRight → ¬ W v) := ih v (no v hv) (hn.2 v)
        (@update _ _ (fun _ _ => propDecidable _) T y (some v)) w fun y' v' e => by
      by_cases c : y' = y
      · subst c; rw [@update_self _ _ (_)] at e; exact Option.some.inj e ▸ hv
      · rw [@update_of_ne _ _ (_) _ _ c] at e; exact hT _ _ e
    by_cases b : y.2.isRight
    · have one : 1 ≤ n := by simpa [atRun, b] using hn.1
      refine (mean_mono (g' := fun v => ind (W v) + (n - 1 : ℕ) * ε) _ fun v _ => ?_).trans ?_
      · by_cases c : W v
        · exact (mean_ind_le_one _ _).trans (by rw [ind_pos c]; exact le_self_add)
        · exact ((next v fun _ => c).trans (le_of_eq (by simp only [atRun, b, Bool.toNat_true]))).trans le_add_self
      · rw [mean_add_const]
        calc _ ≤ 1 * ε + (n - 1 : ℕ) * ε := by rw [one_mul]; gcongr
          _ = n * ε := by rw [← add_mul, ← Nat.cast_one (R := ℝ≥0∞), ← Nat.cast_add, Nat.add_sub_cancel' one]
    · exact mean_le _ fun v _ => (next v fun c => absurd c b).trans (by gcongr; exact Nat.sub_le _ _)
/-- **A solver that tells.** It answers true when the records at names of runs have `Φ`, as those of `F` do, and false when they miss
a class of chance at most `ε`. With `n` calls at names of runs, its advantage is at least `1 - n ε`. -/
theorem tells {K : Type} [Fintype K] [Nonempty K] (F : K → Name → Y) {Φ W : Y → Prop} (hF : ∀ k s, Φ (F k (.inr s))) {ε : ℝ}
    (hε : 0 ≤ ε) (hW : mean (unif Y) (fun v => ind (W v)) ≤ .ofReal ε)
    {D : Prog (Empty ⊕ H × Name) (Two (fun _ => Unit) fun _ => Y) Prop} (yes : Under (atRuns Φ) id D)
    (no : Under (atRuns fun v => ¬ W v) Not D) {n : ℕ} (hn : D.Calls atRun n) : 1 - n * ε ≤ prfMany Env.closed F D := by
  have one : Env.closed.Pr (Prod.fst <$> D.serve (underKeys F) fun _ => none) = 1 := by
    have l : Leaves id (Prod.fst <$> D.serve (underKeys F) fun _ => none) := by
      refine leaves_map _ ((yes.serve (good' := fun _ _ => True) (fun x T => ?_) _).leaves fun _ _ => trivial)
      rcases x with e | ⟨h, s | s⟩
      · exact e.elim
      · exact .all (fun _ => nofun) _
      · simp only [underKeys]
        exact .map _ (.all (fun r _ => hF _ s) _)
    rw [Env.pr_eq_mean, mean_congr _ (g' := fun _ => 1) fun s _ =>
      (mean_congr _ fun r hr => ind_pos (show r.1 from lawWith_leaves l s r hr)).trans (mean_const _ _), mean_const]
    rfl
  have few : Env.closed.Pr (aside (fun _ => unif Y) D) ≤ n * ε := by
    rw [Env.pr_eq_mean]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_le _ fun w _ => ?_)
    simp only [aside, mean_lawWith_map, mean_lawWith_serve]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    exact rare_le hW no hn _ _ w nofun
  rw [prfMany, one]
  linarith
omit [Fintype Y] [Nonempty Y] in
/-- From a game to its solver, which draws the oracles of key generation itself. -/
theorem Under.solver {G : FieldQ} {κ : Keygen.Kem} {Φ : Y → Prop} {P : α → Prop} {p : GProg G κ (H × Name) (fun _ => Y) α}
    (h : Under (atRuns Φ) P p) {v : (x : Keygen.Call G κ ⊕ H × Name) → Prog ((Empty ⊕ H × Name) ⊕ Keygen.Call G κ)
      (Two (Two (fun _ => Unit) fun _ => Y) Keygen.Call.Reply) (Two Keygen.Call.Reply (fun _ => Y) x)}
    (v₂ : ∀ y, v (.inr y) = Common.call (R := Two (Two (fun _ => Unit) fun _ => Y) Keygen.Call.Reply) (.inl (.inr y))) :
    Under (atRuns Φ) P (aside Keygen.Call.law (p.via v)) := by
  let mid : (x : (Empty ⊕ H × Name) ⊕ Keygen.Call G κ) → Two (Two (fun _ => Unit) fun _ => Y) Keygen.Call.Reply x → Prop
    | .inl y, r => atRuns Φ y r
    | .inr _, _ => True
  refine .map _ (Under.serve (good := mid) (fun x T => ?_) (h.via fun x => ?_) _)
  · rcases x with y | z
    exacts [.map _ (.call y), .all (fun _ => trivial) _]
  · rcases x with x | y
    · exact .all (fun _ => trivial) _
    · rw [v₂]; exact Under.call (good := mid) _
end Tells

/-! ## The dealer's first three steps -/
variable {G : FieldQ} {κ : Keygen.Kem} {α β : Type}
/-- The party does not stop and gives a result with `P`, when each call is answered within `good`. -/
def Ends (good : (x : PCall G κ) → x.Reply → Prop) (P : α → Prop) (p : PProg G κ α) : Prop :=
  Under good (fun o => ∃ a, o = some a ∧ P a) p.run
namespace Ends
variable {good : (x : PCall G κ) → x.Reply → Prop} {P : α → Prop} {P' : β → Prop}
theorem pure {a : α} (h : P a) : Ends good P (Pure.pure a) := ⟨a, rfl, h⟩
theorem bind {p : PProg G κ α} {f : α → PProg G κ β} (hp : Ends good P p) (hf : ∀ a, P a → Ends good P' (f a)) :
    Ends good P' (p >>= f) := by
  unfold Ends
  simp only [OptionT.run_bind, Option.elimM]
  exact Under.bind hp fun _ ⟨a, e, h⟩ => by subst e; exact hf a h
theorem skip {p : PProg G κ α} {f : α → PProg G κ β} (hp : Ends good (fun _ => True) p) (hf : ∀ a, Ends good P' (f a)) :
    Ends good P' (p >>= f) := hp.bind fun a _ => hf a
theorem kem (x : PCall G κ) : Ends good (good x) (Keygen.kem x) := fun r g => ⟨r, rfl, g⟩
theorem any (x : PCall G κ) : Ends good (fun _ => True) (Keygen.kem x) := fun r _ => ⟨r, rfl, trivial⟩
theorem ask (x : Keygen.Call G κ) : Ends good (fun _ => True) (Keygen.ask x) := any (.oracle x)
theorem prove (st : PState G κ) (u l₁ v l₂ δ stmt) : Ends good (fun o => LevelsFit 0 o.1) (st.prove 0 u l₁ v l₂ δ stmt) := by
  unfold PState.prove
  refine skip (skip (any _) fun _ => by rw [if_pos rfl]; exact pure trivial) fun _ => skip (skip (any _) fun _ => pure trivial) fun _ =>
    skip (skip (any _) fun _ => pure trivial) fun _ => ?_
  iterate 11 refine skip (ask _) fun _ => ?_
  refine pure fun i k hk => ?_
  fin_cases i <;> exact if_neg (not_lt.2 hk)
end Ends
/-- The dealer's messages of round 2: the digests for the first signer, and for the second the dealt values that complete those of a
record with `Φ`. -/
def Deals (Φ : KRec G → Prop) (roles : Roles) (out : Outbox G κ) : Prop := ∃ xA xB v lv g, Φ v ∧ LevelsFit 0 lv ∧
  out (roles 1) = some (.body (none, none) (.digests g)) ∧ out (roles 2) = some (.body (none, none) (.dealt (dealtTwo xA xB v.dealt) lv))
theorem tail_dealer {good : (x : PCall G κ) → x.Reply → Prop} {Φ : KRec G → Prop} (st : PState G κ) (h : st.role = 0)
    (hg : ∀ v, good (.seed (st.roles 2) (st.keys (st.roles 2)) st.sid) v → Φ v) :
    Ends good (fun r => r.2 = st ∧ Deals Φ st.roles r.1) (tail₂ st) := by
  have hd (j) : st.headsTo 2 j = pure (none, none) := by
    unfold PState.headsTo
    rw [if_pos h, show finalOf 2 st.role (st.roles.symm j) = none by simp [finalOf]]
    rfl
  unfold tail₂
  rw [if_pos h]
  refine .skip (.skip (.any _) fun _ => .pure trivial) fun xA => .skip (.skip (.any _) fun _ => .pure trivial) fun xB =>
    .bind (P := fun o => ∃ v, Φ v ∧ o = v.dealt) (.bind (.kem _) fun v g => .pure ⟨v, hg v g, rfl⟩) ?_
  rintro _ ⟨v, hv, rfl⟩
  refine .bind (.prove st _ _ _ _ _ _) fun ⟨lv, g⟩ fit => ?_
  simp only [PState.sendWith, List.mapM_cons, List.mapM_nil, hd, pure_bind, bind_assoc]
  exact .pure ⟨rfl, xA, xB, v, lv, g, hv, fit, by simp, by simp⟩
variable {Yb X : Type} {RX : X → Type} [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → Yb × KRec G) (c : Party) (A : Rho → Mat)
  (m : Mode G κ Yb X RX) (r : Keygen.Run G κ Yb) (i : Party) (ext : Over) (ib : Outbox G κ)
/-- **The dealer's step of round 2**, with the second signer corrupt. If the pair key of the honest pair has `Ψ` and the records under
such keys have `Φ`, the dealer sends the values that complete those of such a record. -/
theorem dealer_step (hm : m.kem = .uniform) (hi : i ≠ c) (h₂ : (r.party i).stage = 2) (me : (r.party i).me = i)
    (role : (r.party i).role = 0) (hc : (r.party i).roles 2 = c) (ok : (other₂ c (r.party i) ib (r.coins i c)).isSome)
    {good : (x : Keygen.Call G κ ⊕ X) → Two Keygen.Call.Reply RX x → Prop} {Ψ : Str32 → Prop} {Φ : KRec G → Prop}
    (hD : ∀ ss s T, Under good (fun b => Ψ b.1) (Keygen.answer F c m r i (.derive c ss s) T))
    (hS : ∀ k s T, Ψ k → Under good (fun b => Φ b.1) (Keygen.answer F c m r i (.seed c k s) T)) :
    Under good (fun o => (∃ T, o.2 = { r with tables := T }) ∧ ∃ out sid k so, Ψ k ∧ Deals Φ (r.party i).roles out ∧
        o.1 = some (out, state₂ (r.party i) ib sid (keys₂ c i k (F so (.inr sid)).2.pair)))
      (runStep F c A m r i ext ib) := by
  have n₂ : third i (third i c) = c := (by decide : ∀ i c : Party, third i (third i c) = c) _ _
  obtain ⟨so, e⟩ := Option.isSome_iff_exists.1 ok
  unfold runStep
  rw [step_two F c m r i _ ext A ib _ h₂ me hi r.key (fun ct T _ _ => by simp only [Keygen.answer, n₂, hm, if_true, map_pure])
    (fun ek _ _ => by simp only [en, n₂, hm, if_true]), e]
  let mid : (x : PCall G κ) → x.Reply → Prop
    | .seed p k _, v => p = c → Ψ k → Φ v
    | _, _ => True
  refine .map _ ((Under.all (fun _ => trivial) _).bind fun sid _ => (hD _ sid _).bind fun b hb => ?_)
  refine ((tail_dealer (good := mid) (Φ := Φ) (state₂ (r.party i) ib sid (keys₂ c i b.1 (F so (.inr sid)).2.pair)) role
    fun v g => g hc ?_).serve (fun x T => ?_) _).mono ?_
  · show Ψ (keys₂ c i b.1 _ ((r.party i).roles 2))
    rwa [hc, keys₂, if_pos rfl]
  · cases x
    case seed p k s =>
      by_cases a : p = c ∧ Ψ k
      · obtain ⟨rfl, a⟩ := a
        exact (hS k s T a).mono fun _ h _ _ => h
      · exact .all (fun _ h h' => absurd ⟨h, h'⟩ a) _
    all_goals exact .all (fun _ => trivial) _
  · rintro ⟨_, T⟩ ⟨⟨out, _⟩, rfl, rfl, d⟩
    exact ⟨⟨T, rfl⟩, out, sid, b.1, so, hb, d, rfl⟩
/-- What a party gives in round 0 or 1. -/
def firstOut : Option (Outbox G κ × PState G κ) :=
  let st := r.party i
  if st.stage = 0 then some (out₀ st (hello₀ st (kp c m r i))) else (cts₁ st ib fun j ek => (en c m r i j ek).1).map (out₁ st ib)
theorem runStep_first (h : (r.party i).stage ≤ 1) : runStep F c A m r i ext ib = pure (firstOut c m r i ib, r) := by
  unfold runStep firstOut
  by_cases z : (r.party i).stage = 0
  · rw [step_zero F c m r i _ ext A ib _ z]; dsimp only; rw [if_pos z]; rfl
  · rw [step_one F c m r i _ ext A ib _ (by omega)]; dsimp only; rw [if_neg z]; rfl
/-- The run after such a step on the corrupt party's message `bad` and the other honest party's. -/
def stepped (bad : Msg G κ) : Keygen.Run G κ Yb := r.after i (r.party i).stage (firstOut c m r i (inboxOf c r i (some bad) true))
/-- A broadcast of round 0 from party 2, which holds no encapsulation key. -/
def hello₂ : Msg G κ := .hello (0, [])
/-- A broadcast of round 1 from party 2, with two ciphertexts. -/
def cts₂ : Msg G κ := let ct := (κ.encaps (κ.keygen (Classical.arbitrary _)).1 (Classical.arbitrary _)).1; .cts [ct, ct]
/-- A new run in which party `j` has role `j`. -/
def begun (fresh : Party → Str32) (coins : Party → Party → κ.Coins) (key : Str32) : Keygen.Run G κ Yb :=
  ⟨.refl _, coins, fun i => .init i (.refl _) (fresh i), key, fun _ _ _ => none, (fun _ => none, fun _ _ => none)⟩
/-- Party `i` goes on, has answered `n` rounds, and its next step gives broadcasts alone. -/
def Broadcasts (n : ℕ) (bad : Msg G κ) : Prop := (r.party i).stage = n ∧ (r.party i).stopped = false ∧
  ∃ out st, firstOut c m r i (inboxOf c r i (some bad) true) = some (out, st) ∧ ∀ j hd b, out j ≠ some (.body hd b)
/-- **Four deliveries** with party 2 corrupt bring the dealer, party 0, to round 2, where it takes its input. -/
theorem four (fresh coins key) :
    let r₀ : Keygen.Run G κ Yb := begun fresh coins key
    let r₁ := stepped 2 m r₀ 0 hello₂
    let r₂ := stepped 2 m r₁ 1 hello₂
    let r₃ := stepped 2 m r₂ 0 hello₂
    let r₄ := stepped 2 m r₃ 1 hello₂
    Broadcasts 2 m r₀ 0 0 hello₂ ∧ Broadcasts 2 m r₁ 1 0 hello₂ ∧ Broadcasts 2 m r₂ 0 1 hello₂ ∧ Broadcasts 2 m r₃ 1 1 hello₂ ∧
      (r₄.party 0).stage = 2 ∧ (r₄.party 0).stopped = false ∧ (r₄.party 0).me = 0 ∧ (r₄.party 0).roles = .refl _ ∧
      (other₂ 2 (r₄.party 0) (inboxOf 2 r₄ 0 (some cts₂) true) (r₄.coins 0 2)).isSome := by
  intro r₀ r₁ r₂ r₃ r₄
  have plain₀ (st : PState G κ) (h) (j hd b) : (out₀ st h).1 j ≠ some (.body hd b) := by simp only [out₀]; split <;> nofun
  have plain₁ (st : PState G κ) (ib cs) (j hd b) : (out₁ st ib cs).1 j ≠ some (.body hd b) := by simp only [out₁]; split <;> nofun
  have t₂ : Takes₁ (r₂.party 0) (inboxOf 2 r₂ 0 (some hello₂) true) := by
    refine ⟨fun j hj => ?_, fun j => by fin_cases j <;> exact ⟨_, rfl, rfl⟩⟩
    show _ ↔ j ∈ (List.finRange 3).filter (· ≠ 0)
    fin_cases j
    exacts [absurd rfl hj, ⟨fun _ => by decide, fun _ => rfl⟩, ⟨fun _ => by decide, fun _ => rfl⟩]
  have e₂ : firstOut 2 m r₂ 0 (inboxOf 2 r₂ 0 (some hello₂) true) =
      some (out₁ (r₂.party 0) (inboxOf 2 r₂ 0 (some hello₂) true) []) := by
    unfold firstOut cts₁
    dsimp only
    rw [if_neg (show ¬ (r₂.party 0).stage = 0 from Nat.one_ne_zero), if_pos t₂]
    rfl
  have E₃ : r₃ = r₂.after 0 1 (some (out₁ (r₂.party 0) (inboxOf 2 r₂ 0 (some hello₂) true) [])) := congrArg (r₂.after 0 1) e₂
  have t₃ : Takes₁ (r₃.party 1) (inboxOf 2 r₃ 1 (some hello₂) true) := by
    rw [E₃]
    refine ⟨fun j hj => ?_, fun j => by fin_cases j <;> exact ⟨_, rfl, rfl⟩⟩
    show _ ↔ j ∈ (List.finRange 3).filter (· ≠ 1)
    fin_cases j
    exacts [⟨fun _ => by decide, fun _ => rfl⟩, absurd rfl hj, ⟨fun _ => by decide, fun _ => rfl⟩]
  obtain ⟨ct, e₃⟩ : ∃ ct, firstOut 2 m r₃ 1 (inboxOf 2 r₃ 1 (some hello₂) true) =
      some (out₁ (r₃.party 1) (inboxOf 2 r₃ 1 (some hello₂) true) [ct]) := by
    unfold firstOut cts₁
    dsimp only
    rw [if_neg (by rw [E₃]; exact Nat.one_ne_zero), if_pos t₃, E₃]
    exact ⟨_, rfl⟩
  have E₄ : r₄ = r₃.after 1 (r₃.party 1).stage (some (out₁ (r₃.party 1) (inboxOf 2 r₃ 1 (some hello₂) true) [ct])) :=
    congrArg (r₃.after 1 _) e₃
  refine ⟨⟨rfl, rfl, _, _, rfl, plain₀ _ _⟩, ⟨rfl, rfl, _, _, rfl, plain₀ _ _⟩, ⟨rfl, rfl, _, _, e₂, plain₁ (r₂.party 0) (inboxOf 2 r₂ 0 (some hello₂) true) _⟩,
    ⟨by rw [E₃]; rfl, by rw [E₃]; rfl, _, _, e₃, plain₁ (r₃.party 1) (inboxOf 2 r₃ 1 (some hello₂) true) _⟩, ?_⟩
  rw [E₄, E₃]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  have lt {st : PState G κ} {cs j dec enc ct} (me : st.me = 0) (h : 0 < j) (e : (cs j).bind (·[0]?) = some ct) :
      (sharedOf st cs j dec enc).isSome := by rw [sharedOf, me, if_pos h, show ((0 : Party) : ℕ) = 0 from rfl, e]; rfl
  have takes {st : PState G κ} {ib coin ct ct'} (me : st.me = 0) (t : Takes₂ st ib) (e : (heardCts st ib 1).bind (·[0]?) = some ct)
      (e' : (heardCts st ib 2).bind (·[0]?) = some ct') : (other₂ 2 st ib coin).isSome := by
    rw [other₂, me, show third 0 2 = 1 by decide, if_pos ⟨t, lt me (by decide) e⟩]
    exact lt me (by decide) e'
  refine takes rfl ⟨fun j hj => ?_, fun j => by fin_cases j <;> exact ⟨_, rfl, rfl⟩⟩ rfl rfl
  show _ ↔ j ∈ (List.finRange 3).filter (· ≠ 0)
  fin_cases j
  exacts [absurd rfl hj, ⟨fun _ => by decide, fun _ => rfl⟩, ⟨fun _ => by decide, fun _ => rfl⟩]
end Nunatak.Whole.Kmac
