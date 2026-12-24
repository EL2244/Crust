import Refine.Nilas.Proof.Stock.Join
import Nilas.Proof.Quantum
/-! # The forger keeps to the outer interface of the standard -/
noncomputable section
namespace Refine.Nilas.Code
open Common Fips204 Fips204.Derived Nilas.Layers
open Common.Hop (fixed_bind fixed_map fixed_pure)
open _root_.Nilas (byOracle toEuf)

section Only
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {ok : Q → Prop} {ok' : Q' → Prop} {P : α → Prop}
/-- The program makes only calls that `ok` allows, and its result meets `P`. -/
def Only (ok : Q → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Only ok P (k b)
  | .ask x k => ok x ∧ ∀ r, Only ok P (k r)
theorem Only.bind {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Only ok P p) (hf : ∀ a, P a → Only ok P' (f a)) :
    Only ok P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Only.any (h : ∀ x, ok x) (p : Prog Q R α) : Only ok (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨h x, ih⟩
theorem Only.via {p : Prog Q R α} (h : Only ok P p) {r : (x : Q) → Prog Q' R' (R x)} (hr : ∀ x, ok x → Only ok' (fun _ => True) (r x)) :
    Only ok' P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact (hr x h.1).bind fun v _ => ih v (h.2 v)
theorem Only.serve {p : Prog Q R α} (h : Only ok P p) {g : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hg : ∀ x s, ok x → Only ok' (fun _ => True) (g x s)) (s : σ) : Only ok' (P ·.1) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact (hg x s h.1).bind fun v _ => ih v.1 (h.2 v.1) v.2
theorem Only.each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Only ok (fun _ => True) (f i)) : Only ok (fun _ => True) (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ _ => (ih fun i => h i.succ).bind fun _ _ => trivial
end Only

/-- The pure form of a message under a context of at most 255 bytes. -/
def PureForm (m : Bytes) : Prop := ∃ ctx M, ctx.length ≤ 255 ∧ m = Nilas.formatted ctx M
theorem PureForm.pair {m : Bytes} (h : PureForm m) : ∃ ctx M, ctx.length ≤ 255 ∧ pairOf (m.drop 1) = some (ctx, M) ∧
    integerToBytes 0 1 ++ integerToBytes ctx.length 1 ++ ctx ++ M = m := by
  obtain ⟨ctx, M, l, rfl⟩ := h
  have e : (Fin.ofNat 256 ctx.length).val = ctx.length := Nat.mod_eq_of_lt (by omega)
  refine ⟨ctx, M, l, ?_, by rw [integerToBytes_one, integerToBytes_one]; simp [Nilas.formatted]⟩
  show pairOf (Fin.ofNat 256 ctx.length :: (ctx ++ M)) = _
  rw [pairOf, e, if_pos (by simp), List.take_left, List.drop_left]
theorem PureForm.inj {m m' : Bytes} (h : PureForm m) (h' : PureForm m') (e : m.drop 1 = m'.drop 1) : m = m' := by
  obtain ⟨_, _, -, rfl⟩ := h
  obtain ⟨_, _, -, rfl⟩ := h'
  exact congrArg (0 :: ·) e

section Model
variable {P : Nilas.Params} {I : SigScheme Bytes fun _ => Out}
def asksPure {Z : Type} : Z ⊕ ℕ × Bytes → Prop | .inr (_, m) => PureForm m | _ => True
theorem only_lift {α : Type} {E : α → Prop} {p : Nilas.Code I.PK P.b α} (h : Only (fun _ => True) E p) :
    Only asksPure E (Nilas.lift P I p) := h.via fun _ _ => ⟨trivial, fun _ => trivial⟩
theorem only_onRun {α : Type} {E : α → Prop} (ℓ g) {step : Nilas.Run I.PK P.b → Nilas.Code I.PK P.b (Nilas.Result I.PK P.b α)}
    (h : ∀ r, Only (fun _ => True) (fun x => ∀ v, x.1 = .ok v → E v) (step r)) :
    Only asksPure (fun x => ∀ v, x.1 = .ok v → E v) (Nilas.onRun P I ℓ g step) := by
  unfold Nilas.onRun
  split
  · split
    · exact nofun
    · exact (only_lift (h _)).bind fun _ e => e
  · exact nofun
theorem only_finish (a ops r) : Only (fun _ => True) (fun x => ∀ v, x.1 = .ok v → PureForm v) (Nilas.finish (IK := I.PK) P a ops r) := by
  unfold Nilas.finish
  split
  · split
    · exact nofun
    refine (Only.any (fun _ => trivial) _).bind fun pads _ => ?_
    split
    · exact nofun
    · exact fun v e => ⟨_, _, by decide, (Except.ok.inj e).symm⟩
  · exact nofun
theorem only_host (a x g) : Only asksPure (fun _ => True) (Nilas.host P I a x g) := by
  have run {α : Type} (ℓ) (step : Nilas.Run I.PK P.b → Nilas.Code I.PK P.b (Nilas.Result I.PK P.b α)) :=
    only_onRun (E := fun _ => True) ℓ g (step := step) fun r => (bind_pure (m := Prog _ _) (step r)) ▸
      (Only.any (fun _ => trivial) _).bind fun _ _ _ _ => trivial
  have done {α : Type} {E : α → Prop} {p : Nilas.Full P I α} (h : Only asksPure E p) : Only asksPure (fun _ => True) p :=
    (bind_pure (m := Prog _ _) p) ▸ h.bind fun _ _ => trivial
  cases x with
  | point x => exact ⟨trivial, fun _ => trivial⟩
  | offer p L i =>
    simp only [Nilas.host]; split
    · split
      · exact fun _ _ => (only_lift (Only.any (fun _ => trivial) _)).bind fun _ _ => trivial
      · trivial
    · trivial
  | «open» => exact done (run ..)
  | commit => exact fun _ _ => done (run ..)
  | finish ℓ ops =>
    refine (only_onRun ℓ g (only_finish a ops)).bind fun y e => ?_
    obtain ⟨k | m, g'⟩ := y
    · exact trivial
    · exact ⟨e m rfl, fun _ => trivial⟩
  | reveal =>
    refine (run ..).bind fun ⟨y, g'⟩ _ => ?_
    dsimp only
    split <;> trivial
  | answer => exact done (run ..)
  | other p ctx M =>
    simp only [Nilas.host]; split
    · split
      · next c => exact ⟨⟨_, _, c.2.1, rfl⟩, fun _ => trivial⟩
      · trivial
    · trivial
  | corrupt p => simp only [Nilas.host]; split <;> trivial
def signsPure : Bytes ⊕ Bytes → Prop | .inr m => PureForm m | _ => True
theorem only_toEuf [Inhabited I.Sig] (n p : ℕ) (B : Nilas.Adversary P I) (pk) : Only signsPure (PureForm ·.1) (toEuf P I n p B pk) := by
  let ok : (Bytes ⊕ Bytes) ⊕ Nilas.Point I.PK P.b → Prop := Sum.elim signsPure fun _ => True
  have hash {α : Type} (t : Common.P α) : Only ok (fun _ => True) (t.via fun y => call (R := Nilas.Layers.Below P I) (.inl (.inl y))) :=
    (Only.any (ok := fun _ => True) (fun _ => trivial) t).via fun _ _ => ⟨trivial, fun _ => trivial⟩
  have by' (keys x) (h : asksPure x) : Only ok (fun _ => True) (byOracle P I p keys x) := by
    rcases x with x | ⟨q, m⟩
    · cases x <;> exact ⟨trivial, fun _ => trivial⟩
    · unfold byOracle; dsimp only; split
      · exact ⟨h, fun _ => trivial⟩
      · split
        exacts [hash _, trivial]
  rw [toEuf_eq, eufLayer, playing_run]
  refine Only.bind (P := fun r : (Bytes × I.Sig) × _ => PureForm r.1.1)
    (Only.serve (ok := ok) (P := fun r : Bytes × I.Sig => PureForm r.1) ?_ ?_ _) fun _ h => h
  · refine Only.bind (P := fun _ => True) (fun a => (Only.each fun _ => hash _).bind fun _ _ => trivial) fun y _ => ?_
    refine ((Only.any (ok := fun _ => True) (fun _ => trivial) _).serve (fun x g _ => ?_) _).bind fun r _ =>
      ⟨trivial, fun h => ⟨_, _, by decide, rfl⟩⟩
    refine Only.via (ok := asksPure) ?_ (by' _)
    cases x with
    | corrupt q =>
      unfold eufHost; dsimp only; split
      exacts [trivial, only_host ..]
    | _ => exact only_host y.2.1.2.1 _ g
  · rintro (x | z) T h
    · exact ⟨h, fun _ => trivial⟩
    · unfold keeps; dsimp only; split
      exacts [trivial, fun _ => trivial]
end Model

variable {G : Stream} {s : Fips204.Params} (T : Bytes → Long)
theorem serve_outward {α : Type} {E : α → Prop} (sk : Bytes) {t : Prog (Bytes ⊕ Bytes) RealReplies α} (h : Only signsPure E t)
    (φ φ' : α × List (Bytes × Option Bytes) → ENNReal)
    (e : ∀ a log, E a → (∀ x ∈ log, PureForm x.1) → φ (a, log) = φ' (a, log.map fun x => (x.1.drop 1, x.2))) (log) (hl : ∀ x ∈ log, PureForm x.1) :
    mean (Common.fixed T (t.serve ((standardAt G s T).oracle sk) log)) φ =
      mean (Common.fixed T ((t.via fun
        | .inl y => call (R := RealReplies) (.inl y)
        | .inr m => call (R := RealReplies) (.inr (m.drop 1))).serve ((outerAt G s T).oracle sk) (log.map fun x => (x.1.drop 1, x.2)))) φ' := by
  induction t generalizing log with
  | ret a => exact (mean_pure ..).trans ((e a log h hl).trans (mean_pure ..).symm)
  | draw l k ih => exact (mean_bind ..).trans ((congrArg _ (funext fun b => ih b (h b) log hl)).trans (mean_bind ..).symm)
  | ask x k ih =>
    rcases x with y | m
    · exact ih _ (h.2 _) log hl
    · obtain ⟨ctx, M, l, e1, e2⟩ := PureForm.pair h.1
      have sg (rnd) : ((pairOf (m.drop 1)).bind fun c => (Fips204.sign s (xofOf T G) Mldsa.used sk c.2 c.1 rnd).join) =
          signInternal s (xofOf T G) Mldsa.used sk m rnd := by
        rw [e1, Option.bind_some, Fips204.sign, if_neg (not_lt.2 l), e2]
        cases signInternal s (xofOf T G) Mldsa.used sk m rnd <;> rfl
      refine (mean_bind ..).trans ((congrArg _ (funext fun rnd => ?_)).trans (mean_bind ..).symm)
      refine (ih _ (h.2 _) ((m, signInternal s (xofOf T G) Mldsa.used sk m (List.ofFn rnd)) :: log)
        (List.forall_mem_cons.2 ⟨h.1, hl⟩)).trans ?_
      rw [← sg]; rfl
theorem outer_of {F : Forger} (keeps : ∀ pk, Only signsPure (PureForm ·.1) (F pk)) : againstStandard G s F =
    (∫⁻ T, ENNReal.ofReal ((outerAt G s T).euf (Env.fixed T) (outward F)) ∂tables).toReal := by
  rw [againstStandard]
  refine congrArg _ (MeasureTheory.lintegral_congr fun T => ?_)
  refine (ofReal_euf (standardAt G s T) T _).trans (Eq.trans ?_ (ofReal_euf (outerAt G s T) T _).symm)
  rw [← mean_ind_true, ← mean_ind_true]
  simp only [forgeProg, standardAt, outerAt, keyGen, outward, fixed_bind, fixed_sample, fixed_pure, mean_bind, mean_pure, Common.serve_map,
    fixed_map, mean_map]
  refine congrArg _ (funext fun seed => serve_outward T _ (keeps _) _ _ (fun a log ha hl => congrArg ind (propext (and_congr ?_ ?_))) [] nofun)
  · obtain ⟨ctx, M, l, e1, e2⟩ := ha.pair
    simp only [e1, Option.mem_def, Option.some.injEq, exists_eq_left', Fips204.verify, if_neg (not_lt.2 l), e2]
    cases verifyInternal s (xofOf T G) Mldsa.used _ a.1 a.2 <;> simp
  · simp only [Bool.false_eq_true, if_false, List.map_map, List.mem_map, not_exists, not_and, Function.comp]
    exact forall₂_congr fun x hx => not_congr ⟨congrArg _, (hl x hx).inj ha⟩
theorem outer : Outer := fun _ _ _ n p B _ => outer_of fun pk => (only_toEuf n p B pk).via (by
  rintro (y | m) h
  exacts [⟨trivial, fun _ => trivial⟩, ⟨h, fun _ => trivial⟩])
end Refine.Nilas.Code
