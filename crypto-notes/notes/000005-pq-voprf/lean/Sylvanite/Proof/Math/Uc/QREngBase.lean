import Sylvanite.Spec.Math.Uc.QREngBase
import Sylvanite.Proof.Math.Uc.QRunsDefs
import Sylvanite.Proof.Math.Uc.QMixHop
/-!
Costs by runs with postconditions (`Fits`, `Ran`), and lemmas for `reuse` and for `memo` in the worlds `wOne` and
`wTwo`.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Comp
variable {X X' K K' α β σ : Type} {RX : X → Type} {RX' : X' → Type} {t : Tariff X K} {t' : Tariff X' K}
  {P : α → Prop} {P' : β → Prop} {c : Comp X RX α} {n m a : ℕ}

/-- The tariff in which the free queries outside the classes are idle. -/
def Tariff.of (cls : X → Option K) (w : X → ℕ) : Tariff X K := ⟨cls, fun x => w x = 0 ∧ cls x = none, w, 1⟩

theorem Runs.scale_add {s} {v : X → ℕ} {t₂ : Tariff X K} (h : Runs t s c n) (h' : c.Cost v m)
    (hc : t₂.cls = t.cls) (hi : ∀ x, t.idle x → t₂.idle x) (hw : ∀ x, t₂.w x ≤ a * t.w x + v x)
    (he : t₂.e ≤ a * t.e) : Runs t₂ s c (a * n + m) := by
  induction h generalizing m with
  | pure s a n => exact .pure ..
  | hit x f k n hx _ ih =>
    exact .hit _ _ _ _ (hc ▸ hx) fun r => (ih r (h'.of_query.2 r)).mono (by omega)
  | idle s x f n hx _ ih => exact .idle _ _ _ _ (hi x hx) fun r => (ih r (h'.of_query.2 r)).mono (by omega)
  | pay s x f n l hx _ ih =>
    have := Nat.mul_le_mul_left a hx
    have := hw x
    have := h'.of_query.1
    exact .pay _ _ _ (a * n + (m - v x)) _ (by rw [mul_add] at *; omega) fun r => ih r (h'.of_query.2 r)
  | enter s k c n l hx _ ih =>
    have := Nat.mul_le_mul_left a hx
    exact .enter _ k _ (a * n + m) _ (by rw [mul_add] at *; omega) (ih h')
  | sample s p f n _ ih => exact .sample _ _ _ _ fun b => ih b (h'.of_sample b)

theorem Runs.rename {s} {t₂ : Tariff X K'} (g : K → K') (h : Runs t s c n)
    (hc : ∀ x k, t.cls x = some k → t₂.cls x = some (g k)) (hi : ∀ x, t.idle x → t₂.idle x)
    (hw : ∀ x, t₂.w x ≤ t.w x) (he : t₂.e ≤ t.e) : Runs t₂ (s.map g) c n := by
  have := h.subst (t' := t₂) (h := Comp.ask) (g := g) he (fun x e => .ask (.inl (hi x e)))
    (fun x k e => .ask (.inr ⟨nofun, hc x k e⟩)) fun x => .ask x (hw x)
  rwa [subst_ask_id] at this

/-- An answer to the call `x` that respects its class and costs at most `a` times its price. -/
structure Fits (t : Tariff X K) (t' : Tariff X' K) (a : ℕ) (x : X) (c : Comp X' RX' α) : Prop where
  pay : Runs t' none c (a * t.w x)
  idle : t.idle x → Within t' none c
  cls : ∀ k, t.cls x = some k → Within t' (some k) c

namespace Fits
variable {x : X} {d : Comp X' RX' α}
theorem map (h : Fits t t' a x d) (f : α → β) : Fits t t' a x (f <$> d) :=
  ⟨h.pay.map f, fun e => (h.idle e).map f, fun k e => (h.cls k e).map f⟩
theorem quiet (h : Within t' none d) : Fits t t' a x d :=
  ⟨(Runs.of_idle h).mono (Nat.zero_le _), fun _ => h, fun _ _ => h.of_none⟩
theorem pure (b : α) : Fits t t' a x (Pure.pure b : Comp X' RX' α) := quiet (.pure _)
theorem loud (h : Runs t' none d n) (hn : n ≤ a * t.w x) (hi : ¬ t.idle x) (hc : t.cls x = none) : Fits t t' a x d :=
  ⟨h.mono hn, fun e => (hi e).elim, fun _ e => by rw [hc] at e; cases e⟩
theorem mono {b} (h : Fits t t' a x d) (e : a ≤ b) : Fits t t' b x d :=
  ⟨h.pay.mono (Nat.mul_le_mul_right _ e), h.idle, h.cls⟩
theorem ask {cls : X → Option K} {w} {cls' : X' → Option K} {w'} {y : X'} (hc : cls' y = cls x)
    (hw : w' y ≤ a * w x) : Fits (.of cls w) (.of cls' w') a x (Comp.ask y : Comp X' RX' _) :=
  ⟨.ask _ hw, fun e => .ask (.inl ⟨Nat.le_zero.1 (by rw [show w x = 0 from e.1] at hw; exact hw), hc.trans e.2⟩),
    fun _ e => .ask (.inr ⟨nofun, hc.trans e⟩)⟩
end Fits

theorem Within.sim_inv {h : ∀ x, σ → Comp X' RX' (RX x × σ)} {I : σ → Prop} {s}
    (hk : ∀ x u, I u → Fits t t' a x (h x u) ∧ (h x u).Ends (I ·.2)) (hw : Within t s c) {u} (hu : I u) :
    Within t' s (c.sim h u) := by
  have bind : ∀ {γ δ} {p : Comp X' RX' γ} {Q} {f : γ → Comp X' RX' δ}, Within t' s p → p.Ends Q →
      (∀ r, Q r → Within t' s (f r)) → Within t' s (p >>= f) := fun hp hQ hf => by
    induction hp with
    | pure a => cases hQ with | pure _ e => exact hf a e
    | query x g hx _ ih => cases hQ with | query _ _ e => exact .query _ _ hx fun r => ih r (e r)
    | sample p g _ ih => cases hQ with | sample _ _ e => exact .sample _ _ fun r => ih r (e r)
  induction hw generalizing u with
  | pure a => exact .pure _
  | sample p f _ ih => exact .sample _ _ fun b => ih b hu
  | query x f hx _ ih =>
    refine bind ?_ (hk x u hu).2 fun o ho => ih _ ho
    rcases hx with hx | ⟨h0, hx⟩
    · exact ((hk x u hu).1.idle hx).of_none
    · obtain ⟨k, rfl⟩ := Option.ne_none_iff_exists'.1 h0
      exact (hk x u hu).1.cls k hx

theorem Within.subst {h : ∀ x, Comp X' RX' (RX x)} {s} (hk : ∀ x, Fits t t' a x (h x)) (hw : Within t s c) :
    Within t' s (c.subst h) := by
  induction hw with
  | pure a => exact .pure _
  | sample p f _ ih => exact .sample _ _ ih
  | query x f hx _ ih =>
    refine bind ?_ ih
    rcases hx with hx | ⟨h0, hx⟩
    · exact ((hk x).idle hx).of_none
    · obtain ⟨k, rfl⟩ := Option.ne_none_iff_exists'.1 h0
      exact (hk x).cls k hx

/-- `Paid` under a tariff. -/
def Ran (t : Tariff X K) (P : α → Prop) (c : Comp X RX α) (n : ℕ) : Prop := Runs t none c n ∧ c.Ends P

namespace Ran
theorem pure {a : α} (h : P a) : Ran t P (Pure.pure a : Comp X RX α) n := ⟨.pure .., .pure _ h⟩
theorem bind {f : α → Comp X RX β} (h : Ran t P c n) (hf : ∀ a, P a → Ran t P' (f a) m) :
    Ran t P' (c >>= f) (n + m) :=
  ⟨h.1.bind_ends h.2 fun a e => (hf a e).1, h.2.bind fun a e => (hf a e).2⟩
theorem mono (h : Ran t P c n) (e : n ≤ m) : Ran t P c m := ⟨h.1.mono e, h.2⟩
theorem map {f : α → β} (h : Ran t P c n) (e : ∀ a, P a → P' (f a)) : Ran t P' (f <$> c) n :=
  ⟨h.1.map _, (h.2.mono e).mapOf⟩
theorem of (h : Runs t none c n) : Ran t (fun _ => True) c n := ⟨h, .triv _⟩
theorem ofMap {f : α → β} (h : Runs t none c n) (e : ∀ a, P' (f a)) : Ran t P' (f <$> c) n :=
  (of h).map fun a _ => e a
theorem paid (h : Paid t.w P c n) : Ran t P c n := ⟨.of_cost h.1, h.2⟩

theorem sim {k : ∀ q, σ → Comp X' RX' (RX q × σ)} {I : σ → Prop} (h : Ran t P c n) (he : t'.e ≤ a * t.e)
    (hk : ∀ q s, I s → Fits t t' a q (k q s) ∧ (k q s).Ends (I ·.2)) {s} (hs : I s) :
    Ran t' (fun o => P o.1 ∧ I o.2) (c.sim k s) (a * n) :=
  ⟨h.1.sim_inv (g := id) (fun x u e => (hk x u e).2) he (fun x u e => (hk x u e).1.idle)
      (fun x k u e => (hk x u e).1.cls k) (fun x u e => (hk x u e).1.pay) hs,
    (Paid.sim (w := fun _ => 0) (w' := fun _ => 0) ⟨Cost.zero c, h.2⟩
      (fun q s e => ⟨Cost.zero _, (hk q s e).2⟩) hs).2⟩

theorem sim₁ {k : ∀ q, σ → Comp X' RX' (RX q × σ)} {I : σ → Prop} (h : Ran t P c n) (he : t'.e ≤ t.e)
    (hk : ∀ q s, I s → Fits t t' 1 q (k q s) ∧ (k q s).Ends (I ·.2)) {s} (hs : I s) :
    Ran t' (fun o => P o.1 ∧ I o.2) (c.sim k s) n := by
  simpa using h.sim (a := 1) (by omega) hk hs

theorem subst {g : ∀ q, Comp X' RX' (RX q)} (h : Ran t P c n) (he : t'.e ≤ t.e) (hg : ∀ q, Fits t t' 1 q (g q)) :
    Ran t' P (c.subst g) n :=
  ⟨h.1.subst (g := id) he (fun x => (hg x).idle) (fun x => (hg x).cls)
      fun x => one_mul (t.w x) ▸ (hg x).pay, h.2.subst' _⟩

end Ran

variable {X'' : Type} {RX'' : X'' → Type} {t'' : Tariff X'' K} {x : X} {d : Comp X' RX' α} {b : ℕ}

theorem Fits.sim {k : ∀ q, σ → Comp X'' RX'' (RX' q × σ)} {I : σ → Prop} (h : Fits t t' a x d)
    (he : t''.e ≤ b * t'.e) (hk : ∀ q s, I s → Fits t' t'' b q (k q s) ∧ (k q s).Ends (I ·.2)) {s} (hs : I s) :
    Fits t t'' (b * a) x (d.sim k s) :=
  ⟨mul_assoc b a _ ▸ ((Ran.of h.pay).sim he hk hs).1, fun e => (h.idle e).sim_inv hk hs,
    fun j e => (h.cls j e).sim_inv hk hs⟩

theorem Fits.subst {g : ∀ q, Comp X'' RX'' (RX' q)} (h : Fits t t' a x d) (he : t''.e ≤ t'.e)
    (hg : ∀ q, Fits t' t'' 1 q (g q)) : Fits t t'' a x (d.subst g) :=
  ⟨((Ran.of h.pay).subst he hg).1, fun e => (h.idle e).subst hg, fun j e => (h.cls j e).subst hg⟩

open Classical in
theorem reuse_subst {p : X → Prop} {p' : X' → Prop} (f : X → X') (hf : Function.Injective f) {RX' : X' → Type}
    (x : X) (hp : p' (f x) ↔ p x) (u : Option (Σ x, RX' (f x))) :
    reuse (RX := RX') p' (f x) (u.map fun e => ⟨f e.1, e.2⟩) =
      Prod.map id (Option.map fun e => ⟨f e.1, e.2⟩) <$>
        (reuse (RX := fun x => RX' (f x)) p x u).subst fun y => ask (f y) := by
  unfold reuse
  by_cases h : p x
  · rw [if_pos h, if_pos (hp.2 h)]
    rcases u with _ | ⟨y, r⟩
    · rfl
    by_cases e : x = y
    · subst e; simp only [Option.map_some, Option.toList_some, List.dlookup_cons_eq]; rfl
    · simp only [Option.map_some, Option.toList_some]
      rw [List.dlookup_cons_ne _ _ (hf.ne e), List.dlookup_cons_ne _ _ e]; rfl
  · rw [if_neg h, if_neg (mt hp.1 h)]; rfl
end Sylvanite.Comp

namespace Sylvanite.Quantum
open Sylvanite.Comp
variable {Ω Ω' C N A Y α σ : Type} {RΩ : Ω → Type} {R' : Ω' → Type} {RC : C → Type} {RY : Y → Type} {M : Reg Ω}

/-- The calls in `p` among all. -/
def callsIn (p : C → Prop) : Op RΩ M ⊕ (C ⊕ N) → Prop | .inr (.inl x) => p x | _ => False

variable [DecidableEq Ω] [DecidableEq Ω'] [∀ c, Fintype (RΩ c)] [∀ c, Nonempty (RΩ c)]
  [∀ c, Fintype (R' c)] [∀ c, Nonempty (R' c)]

theorem wTwo_memo (Ψ : Phys RΩ R' M C RC Ω' R') (out : N → Ψ.σ → Comp Ω' R' (Option A)) (p : C → Prop)
    (c : Prog RΩ M (C ⊕ N) (Final.Uc.ROut RC N A) α) :
    wTwo (Ψ.memo p) (fun n s => out n s.2) c = wTwo Ψ out (Comp.memo (callsIn p) c) := by
  unfold wTwo Comp.memo
  conv_rhs => erw [sim_map, sim_sim, Functor.map_map, Functor.map_map]
  let f : C → Op RΩ M ⊕ (C ⊕ N) := fun x => .inr (.inl x)
  have := sim_map_state (fun s : (Ψ.memo p).σ => (s.1.map fun e => (⟨f e.1, e.2⟩ : Σ x, SumR OpR (Final.Uc.ROut RC N A) x), s.2))
    (h := fun x s => (fun o => (o.1.1, o.1.2, o.2)) <$> (reuse (callsIn p) x s.1).sim (twoG Ψ out) s.2)
    (h' := twoG (Ψ.memo p) fun n s => out n s.2) (by
      rintro ((I | q) | x | n) ⟨u, s⟩
      · simp [reuse, callsIn, twoG, Phys.step, Phys.memo]
        erw [Functor.map_map]
      · simp [reuse, callsIn, twoG, Phys.step, Phys.memo]
        erw [Functor.map_map, Functor.map_map]
      · have e := reuse_subst (p := p) (p' := callsIn (RΩ := RΩ) (M := M) (N := N) p) f
          (fun _ _ e => by simpa [f] using e) (RX' := SumR OpR (Final.Uc.ROut RC N A)) x Iff.rfl u
        refine (congrArg (fun c => _ <$> Comp.sim _ c s) e).trans ?_
        simp only [twoG, Phys.step, Phys.memo, sim_map, sim_subst, sim_ask, f]
        erw [Functor.map_map, Functor.map_map]
        rfl
      · simp [reuse, callsIn, twoG]
        erw [Functor.map_map]; rfl) c (none, Ψ.init)
  erw [this, Functor.map_map]
  rfl

theorem wOne_memo (one : ∀ x : C ⊕ N, σ → Comp Ω RΩ (Final.Uc.ROut RC N A x × σ)) (s₀) {p : C → Prop}
    (hp : ∀ x, p x → ∀ H, ∃ r, ∀ s, (one (.inl x) s).eval H = PMF.pure (r, s))
    (c : Prog RΩ M (C ⊕ N) (Final.Uc.ROut RC N A) α) : wOne one s₀ (Comp.memo (callsIn p) c) = wOne one s₀ c := by
  unfold wOne
  erw [qrom_run, qrom_run]
  refine out_congr_eval fun H => ?_
  refine (eval_den ..).trans (Eq.trans ?_ (eval_den ..).symm)
  unfold evalAt
  erw [run_map, run_map, run_sim, run_sim]
  congr 3
  generalize Log.overlay [] H = H
  refine run_memo (H := fun | .inr (.inl x), h => (hp x h H).choose | .inl _, h | .inr (.inr _), h => h.elim) ?_ c _
  rintro (_ | x | _) h s
  · exact h.elim
  · simp only [compose, onCalls]
    erw [run_liftR_hAt, (hp x h H).choose_spec, PMF.pure_map, PMF.pure_map]
  · exact h.elim
end Sylvanite.Quantum
