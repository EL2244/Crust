import Sylvanite.Proof.Math.Uc.QFCoh
import Sylvanite.Spec.Lemmas.Math.Quantum.ChainFix
import Sylvanite.Proof.Math.Quantum.ChainOnline
/-! Game B of the renaming is at most world 2 of the physical transformer. -/
open ENNReal Filter
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure

section
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β σ : Type}
  {h : ∀ q, σ → Comp Q' R' (Option (R q × σ))}

private theorem simE_bind' (c : Comp Q R α) (k : α → Comp Q R β) (s) : (c >>= k).simE h s =
    c.simE h s >>= fun o => o.elim (pure none) fun o => (k o.1).simE h o.2 := by
  induction c generalizing s with
  | pure a => rfl
  | sample p c ih => exact congrArg (Comp.sample p) (funext fun b => ih b s)
  | query q c ih =>
    show (h q s >>= _) = (h q s >>= _) >>= _
    rw [bind_assoc]; congr 1; funext o
    cases o with
    | none => rfl
    | some o => exact ih _ _

private theorem simE_ask' (q : Q) (s) : (ask q).simE h s = h q s := by
  show (h q s >>= _) = _
  conv_rhs => rw [← bind_pure (h q s)]
  congr 1; funext o; cases o <;> rfl
end

section
variable {K Q Q' : Type} {RK : K → Type} {R : Q → Type} {R' : Q' → Type} [DecidableEq K]
  [∀ c, Fintype (RK c)] [∀ c, Nonempty (RK c)] [DecidableEq Q] [DecidableEq Q'] [∀ q, Nonempty (R q)]
  [∀ q, Nonempty (R' q)] {M : Reg K} {X β β' : Type} [Fintype X] [DecidableEq X] {x₀ : X}
  {D : Finset Q} {D' : Finset Q'} {H : ∀ q, R q} {H' : ∀ q, R' q}

theorem atH_read_le {c : K} {L : Log K RK} {f : _ → Vec (Bas RK M) → ℝ≥0∞} {f' : _ → _ → ℝ≥0∞} (h₀ : ∀ φ, f none φ = 0)
    (h : ∀ r L' φ, Nizk.Extends L L' → L'.get c = some r →
      f (some (r, L')) φ ≤ f' (some (r, L')) (pad x₀ φ)) (ψ) :
    atH H (AP.compile (β := β) (M := M) (D₂ := D) (.ask c) L).run f ψ ≤
      atH H' (AP.compile (β := β') (M := M.ext x₀) (D₂ := D') (.ask c) L).run f' (pad x₀ ψ) := by
  cases e : L.get c with
  | some r => simp only [AP.compile, e]; exact h r L ψ (.refl _) e
  | none =>
    have new := fun r φ => h r _ φ (Nizk.extends_cons e r) (Log.get_cons_self ..)
    simp only [AP.compile, e, CProg.run_map, atH_map]
    split_ifs with hc
    · rw [CProg.run_cop, CProg.run_cop, COp.run, COp.run, atH_perform, atH_perform]
      refine Finset.sum_le_sum ?_
      rintro (_ | r) -
      · exact (h₀ _).trans_le zero_le
      · refine (new r _).trans_eq (congrArg _ ?_)
        exact ((take_pad ..).symm.trans (congrArg _ (swap_pad ..).symm))
    · exact ex_mono _ fun r _ => new r ψ

omit [∀ q, Nonempty (R' q)] in
theorem atH_act {M : Reg Q} (I : Instr M.W) (f ψ) :
    atH H (ask (Q := Op R M ⊕ Q) (R := SumR OpR R) (.inl (.act I))) f ψ =
      ∑ j, f j ((I.K j).mulVec ψ) := by rw [atH, sim_ask]; rfl

open Classical in
theorem atH_meas (g : Part RK → β) (L) (f ψ) :
    atH H (COp.meas (M := M) (D₂ := D) g L).run f ψ =
      ∑ i : (Finset.univ.image fun db : Db RK M => g (view L db)),
        f i.1 (proj (fun b => g (view L b.2) = i.1) ψ) :=
  (atH_map ..).trans (atH_perform ..)
end

theorem sum_le_one_of {ι : Type} [Fintype ι] {f : ι → ℝ≥0∞} {a} (p : ι → Prop)
    (u : ∀ i j, p i → p j → i = j) (h : ∀ i, p i → f i ≤ a) (h' : ∀ i, ¬ p i → f i = 0) :
    ∑ i, f i ≤ a := by
  by_cases e : ∃ i, p i
  · obtain ⟨i, e⟩ := e
    rw [Fintype.sum_eq_single i fun j n => h' j fun v => n (u _ _ v e)]; exact h i e
  · exact (Finset.sum_eq_zero fun i _ => h' i fun v => e ⟨i, v⟩).trans_le zero_le

namespace Foreign
variable {K T Z : Type} {RK : K → Type} {RZ : Z → Type} {A N Ref Key Ld CK : Type}
  {F : Foreign RK T RZ N Ref Key Ld CK} [DecidableEq Ref] [DecidableEq K] [DecidableEq T]
  [DecidableEq Z] [DecidableEq N] [∀ c, Fintype (RK c)] [∀ c, Nonempty (RK c)] [Fintype A]
  [DecidableEq A] [Nonempty A] [∀ z, Fintype (RZ z)] [∀ z, Nonempty (RZ z)] [Fintype T] [Fintype N]
  {M : Reg (Q3 K T Z)} {dom : Finset Z} {d : ℕ} {α β : Type} (h : F.Laws d) (hi : F.Inside dom)
  {H₁ : T ⊕ N → A} {H₀ : ∀ z, RZ z}

/-- A program of game B; an abort counts as zero. -/
noncomputable def Laws.atB (H₁ : T ⊕ N → A) (H₀ : ∀ z, RZ z) (c : PProg RK A N Ref Key M β) (s : St RK Ref Key)
    (f : β → St RK Ref Key → Vec (Bas RK (base A M)) → ℝ≥0∞) (ψ : Vec (Bas RK (base A M))) : ℝ≥0∞ :=
  atH (R := fun _ => A) H₁ (c.simE (stepP (h.ren H₀) true) s)
    (fun o φ => o.elim 0 fun a => f a.1 a.2 φ) ψ

theorem atB_bind (c : PProg RK A N Ref Key M α) (k : α → PProg RK A N Ref Key M β) (s f ψ) :
    h.atB H₁ H₀ (c >>= k) s f ψ = h.atB H₁ H₀ c s (fun a s => h.atB H₁ H₀ (k a) s f) ψ := by
  rw [Laws.atB, simE_bind', atH_bind]
  congr 1; funext o φ; cases o <;> rfl
theorem atB_map (c : PProg RK A N Ref Key M α) (k : α → β) (s f ψ) :
    h.atB H₁ H₀ (k <$> c) s f ψ = h.atB H₁ H₀ c s (fun a => f (k a)) ψ := atB_bind ..
theorem atB_ren (x s f ψ) : h.atB (M := M) H₁ H₀ (ren x) s f ψ =
    atH (R := fun _ => A) H₁ ((h.ren H₀).step (closed _) true x s)
      (fun o φ => o.elim 0 fun a => f a.1 a.2 φ) ψ := by rw [Laws.atB, ren, simE_ask']; rfl

abbrev jH (H₁ : T ⊕ N → A) (H₀ : ∀ z, RZ z) : ∀ x : Q2 T N Z, R2 A RZ x := joinH H₁ H₀
variable (RZ N dom d) in
noncomputable abbrev pz (φ : Vec (Bas RK (base A M))) :
    Vec (joint (RZ := RZ) RK A N M dom (2 * d)).W := pad (fun _ => none : Work RZ dom (2 * d)) φ

include hi in
theorem query_eq {m₀ : Mixed RK (base A M) (fun _ : T ⊕ N => A) Finset.univ} {m : Mix RK RZ A N M dom}
    (hq : ∀ G, m₀.q G = m.q (joinH G H₀)) (hm : ∀ w x, m.rgt w ≠ some (.inl (.inr x))) {s f} {f' : _ → _ → ℝ≥0∞}
    (hf : ∀ φ, f () s φ ≤ f' () (pz RZ N dom d φ)) (ψ) :
    h.atB H₁ H₀ (ren (.query m₀)) s f ψ ≤ atH (jH H₁ H₀) (F.renamed m s) f' (pz RZ N dom d ψ) := by
  have sw : swapAt s.1 m₀.any = swapAt s.1 m.any := by rw [Mixed.any, hq, m.swapAt_eq]
  have sw' : ∀ f ψ, atH (R := fun _ => A) H₁ ((COp.swap (β := Option Key) s.1 m₀).run) f ψ =
      f () (swapAt s.1 m.any ψ) := fun f ψ =>
    (atH_perform ..).trans ((Fintype.sum_unique _).trans (by rw [sw]))
  have e : h.turnE m s (jH H₁ H₀) = ((h.ren H₀).turned (closed _) m₀ s.1 s.2).σ H₁ := by
    simp only [Laws.turnE, Ren.turned, hq]; rfl
  rw [atH_renamed m s _ h hi hm, atB_ren, e]
  refine le_trans (le_of_eq ?_) (hf _)
  refine (atH_map ..).trans <| (atH_bind ..).trans <| (sw' ..).trans ?_
  dsimp only
  split_ifs with hr
  · refine (atH_bind ..).trans <| (atH_perform ..).trans <| (Fintype.sum_unique _).trans <| (sw' ..).trans ?_
    show f () s (swapAt _ _ (permLin (Equiv.prodCongrLeft fun db =>
      m₀.any.σ (view s.1 db).total) _)) = _
    congr 4
    exact Equiv.ext fun b => Prod.ext (m₀.reads _ _ _ _ fun c e => by simp [hr] at e) rfl
  · exact (atH_bind ..).trans ((atH_query ..).trans (sw' ..))
  · contradiction

/-- The table and `H₀` give `a` as the result. -/
def Sees (H₀ : ∀ z, RZ z) (L : Log K RK) : Comp (K ⊕ Z) (SumR RK RZ) β → β → Prop
  | .pure b, a => b = a
  | .query (.inl c) k, a => ∃ r, L.get c = some r ∧ Sees H₀ L (k r) a
  | .query (.inr z) k, a => Sees H₀ L (k (H₀ z)) a
  | .sample .., _ => False

theorem Sees.log {L} {c : Comp (K ⊕ Z) (SumR RK RZ) β} {a} (hs : Sees H₀ L c a) :
    ∃ G : Log (K ⊕ Z) (SumR RK RZ), G.evalLog c = some a ∧ (∀ z r, G.get (.inr z) = some r → H₀ z = r) ∧
      ∀ c r, G.get (.inl c) = some r → L.get c = some r := by
  induction c with
  | pure b => exact ⟨[], congrArg some hs, by simp [Log.get], by simp [Log.get]⟩
  | sample => exact hs.elim
  | query x k ih =>
    have add : ∀ (G : Log (K ⊕ Z) (SumR RK RZ)) r, G.evalLog (k r) = some a →
        (∀ r', G.get x = some r' → r' = r) → Log.evalLog (⟨x, r⟩ :: G) (.query x k) = some a :=
      fun G r e u => Option.bind_eq_some_iff.2 ⟨r, Log.get_cons_self .., Nizk.evalLog_mono (fun y v hy => by
        by_cases e' : y = x
        · subst e'; rw [u _ hy]; exact Log.get_cons_self ..
        · exact (Log.get_cons_ne e' _ _).trans hy) e⟩
    rcases x with c | z
    · obtain ⟨r, e, hs⟩ := hs
      obtain ⟨G, g₁, g₂, g₃⟩ := ih r hs
      refine ⟨_, add G r g₁ fun r' u => Option.some.inj ((g₃ _ _ u).symm.trans e),
        fun z v u => g₂ _ _ ((Log.get_cons_ne (by simp) _ _).symm.trans u), fun c' v u => ?_⟩
      by_cases e' : c' = c
      · subst e'; rw [Log.get_cons_self] at u; exact e.trans u
      · exact g₃ _ _ ((Log.get_cons_ne (by simpa using e') _ _).symm.trans u)
    · obtain ⟨G, g₁, g₂, g₃⟩ := ih _ hs
      refine ⟨_, add G _ g₁ fun r' u => (g₂ _ _ u).symm, fun z' v u => ?_,
        fun c v u => g₃ _ _ ((Log.get_cons_ne (by simp) _ _).symm.trans u)⟩
      by_cases e' : z' = z
      · subst e'; rw [Log.get_cons_self] at u; exact Option.some.inj u
      · exact g₂ _ _ ((Log.get_cons_ne (by simpa using e') _ _).symm.trans u)

theorem inner_le {c : K} {L s f} {f' : _ → _ → ℝ≥0∞} (hf : ∀ r L' φ, Nizk.Extends L L' → L'.get c = some r →
      f r (L', s) φ ≤ f' (r, L') (pz RZ N dom d φ)) (ψ) :
    h.atB (M := M) H₁ H₀ (ren (.inner c)) (L, s) f ψ ≤
      atH (jH H₁ H₀) (readC (M := M) (dom := dom) (.inl c) L) f' (pz RZ N dom d ψ) := by
  rw [atB_ren, Ren.step, readC, atH_map, atH_map]
  exact atH_read_le (fun _ => rfl) hf ψ

theorem reads_le {c : Comp (K ⊕ Z) (SumR RK RZ) β} (hc : c.Det) {L s f} {f' : _ → _ → ℝ≥0∞}
    (hf : ∀ a L' φ, Nizk.Extends L L' → Sees H₀ L' c a → f a (L', s) φ ≤ f' (a, L') (pz RZ N dom d φ)) (ψ) :
    h.atB (M := M) H₁ H₀ (readKZ H₀ c) (L, s) f ψ ≤
      atH (jH H₁ H₀) (c.sim (readC (M := M) (dom := dom)) L) f' (pz RZ N dom d ψ) := by
  induction hc generalizing L ψ with
  | pure a => exact hf a L ψ (.refl _) rfl
  | query x k _ ih =>
    rw [sim_query]
    refine (atB_bind ..).trans_le (le_trans ?_ (atH_bind ..).ge)
    rcases x with c | z
    · exact inner_le h (fun r L' φ e e' => ih r (fun a L'' φ u v =>
        hf a L'' φ (e.trans u) ⟨r, u _ _ e', v⟩) φ) ψ
    · refine le_trans ?_ ((atH_map ..).trans (atH_ask ..)).ge
      exact ih _ hf ψ

theorem lookup_snoc {s s' : Ren.Fixed Ref Key} (e : ∀ r, s.lookup r = s'.lookup r) {r}
    (hr : s.lookup r = none) (k) (r') : (s ++ [(r, k)]).lookup r' = ((r, k) :: s').lookup r' := by
  rw [List.lookup_append, List.lookup_cons, List.lookup_cons, ← e]
  by_cases u : r' = r
  · simp [u, hr]
  · simp [beq_false_of_ne u]

include hi in
theorem step_le (x : Op (R3 RK A RZ) M ⊕ CQ K T Z Ref Ld N) {s₁} {s : St RK Ref Key}
    (e : ∀ r, s₁.lookup r = s.2.lookup r) {f} {f' : _ → _ → ℝ≥0∞} (f₀ : ∀ φ s, f none s φ = 0) (z : ∀ o s, f o s 0 = 0)
    (hf : ∀ r s₁ s φ, (∀ r, List.lookup r s₁ = s.2.lookup r) → f (some (r, s₁)) s φ ≤ f' (r, s) (pz RZ N dom d φ))
    (ψ) : h.atB H₁ H₀ (F.trStep H₀ x s₁) s f ψ ≤
      atH (jH H₁ H₀) (F.two (F.phys A M dom d) x s) f' (pz RZ N dom d ψ) := by
  classical
  obtain ⟨L, s⟩ := s
  replace e : ∀ r, s₁.lookup r = s.lookup r := e
  have act : ∀ (I : Instr (base A M).W) g ψ, h.atB H₁ H₀ (ren (.act I)) (L, s) g ψ =
      ∑ j, g j (L, s) (onW (I.K j) ψ) := fun I g ψ =>
    (atB_ren ..).trans ((atH_map ..).trans (atH_perform ..))
  rcases x with (I | q) | ((c | t | z) | l | l) | n
  · refine (atB_map ..).trans_le ((act ..).trans_le (le_trans ?_ ((atH_map ..).trans (atH_act ..)).ge))
    refine Finset.sum_le_sum fun j _ => (hf _ _ (L, s) _ e).trans_eq (congrArg _ ?_)
    refine (onW_pad (M := base A M) (Instr.ext (M := M.left) I none) j ψ).symm.trans ?_
    refine (onDb_mulVec _).symm.trans (congrArg (Matrix.mulVec · _) ?_)
    exact (onLeft_split (i := (F.phys A M dom d).decZ) _).symm
  · refine (atB_map ..).trans_le (le_trans ?_ ((atH_map ..).trans (atH_map ..)).ge)
    refine query_eq h hi (fun _ => rfl) (fun w x u => ?_) (fun φ => hf _ _ (L, s) _ e) ψ
    rcases e : q.at' w.1 with _ | _ | _ | _ <;> simp [ofQ, e] at u
  · refine (atB_map ..).trans_le (le_trans ?_ (atH_map ..).ge)
    exact inner_le h (fun r L' φ _ _ => hf _ _ (L', s) _ e) ψ
  · refine (atB_bind ..).trans_le (le_trans ?_ (atH_bind ..).ge)
    refine query_eq h hi (fun _ => rfl) (fun w x u => by cases u) (fun φ => ?_) ψ
    refine (atB_map ..).trans_le ((act ..).trans_le (le_trans ?_ ((atH_map ..).trans (atH_perform ..)).ge))
    exact Finset.sum_le_sum fun j _ => (hf _ _ (L, s) _ e).trans_eq (congrArg _ (onW_pad ..).symm)
  · refine le_trans ?_ ((atH_map ..).trans ((atH_map ..).trans (atH_ask ..))).ge
    exact hf _ _ (L, s) _ e
  · refine (atB_map ..).trans_le (le_trans (le_of_eq ?_) (hf () (l.map (·, none) ++ s₁) (L, l.map (·, none) ++ s) ψ fun r => by
      simp only [List.lookup_append, e]))
    rw [Laws.atB, simE_ask']; rfl
  · refine (atB_bind ..).trans_le (le_trans ?_ (atH_bind ..).ge)
    refine reads_le h (h.det.1 l) ?_ ψ
    rintro (_ | ⟨ck, x⟩) L' φ - hs
    · exact hf _ _ (L', s) _ e
    obtain ⟨G, g₁, g₂, g₃⟩ := hs.log
    dsimp only
    rw [← e]
    split_ifs with hr
    · exact hf _ _ (L', s) _ e
    have hr : s₁.lookup (F.ref ck) = none := Option.not_isSome_iff_eq_none.1 hr
    refine ((atB_bind ..).trans <| (atB_ren ..).trans <| (atH_map ..).trans (atH_meas ..)).trans_le
      (le_trans ?_ ((atH_map ..).trans (atH_meas ..)).ge)
    refine Finset.sum_le_sum fun k _ => ?_
    dsimp only [Option.elim]
    erw [proj_pad (fun db => x (view L' db) = k.1)]
    split_ifs with hk
    swap; · exact (f₀ _ _).trans_le zero_le
    rw [atB_map, atB_ren]
    simp only [Ren.step, ← e, hr]
    rw [atH_map, atH_meas]
    set φ' := proj (fun b : Bas RK (base A M) => x (view L' b.2) = k.1) φ
    have ka : ∀ b, φ' b ≠ 0 → (h.ren H₀).ka (view L' b.2) (F.ref ck) = k.1 := fun b hb => by
      have : x (view L' b.2) = k.1 := by by_contra u; simp [φ', proj, u] at hb
      rw [hk] at this ⊢
      exact h.agree l G ck x g₁ H₀ _ _ g₂ (fun c r u => view_of_get (g₃ c r u) _) this
    refine le_trans ?_ (hf _ (s₁ ++ [(F.ref ck, k.1)]) (L', (F.ref ck, k.1) :: s) φ' (lookup_snoc e hr _))
    refine sum_le_one_of (fun i : {x // x ∈ _} => i.1 = k.1) (fun i j u v => Subtype.ext (u.trans v.symm))
      (fun i u => le_of_eq ?_) fun i u => ?_
    · dsimp only [Option.elim]
      rw [u]; congr 1; funext b
      by_cases v : φ' b = 0 <;> simp [proj, v, ka b]
    · dsimp only [Option.elim]
      convert z _ _
      funext b
      by_cases v : φ' b = 0
      · simp [proj, v]
      · simp [proj, ka b v, Ne.symm u]
  · simp only [trStep, two, phys, ← e]
    cases u : (s₁.lookup (F.colN n)).join with
    | none => exact hf _ _ (L, s) _ e
    | some k =>
      dsimp only
      have pt : ∀ (κ : Option T → Comp (Q2 T N Z) (R2 A RZ) (Option A × St RK Ref Key)) g ψ,
          atH (M := joint (RZ := RZ) RK A N M dom (2 * d)) (jH H₁ H₀) (liftR (liftR (F.point k n) >>= κ)) g ψ =
          atH (jH H₁ H₀) (liftR (κ (evalD H₀ none (F.point k n)))) g ψ := by
        have := h.det.2.2.1 k n
        generalize F.point k n = c at this
        induction this with
        | pure a => exact fun _ _ _ => rfl
        | query z c _ ih => exact fun κ g ψ => (atH_bind (ask _) _ _ _).trans ((atH_ask ..).trans (ih _ κ g ψ))
      refine le_trans ?_ (pt ..).ge
      cases v : evalD H₀ none (F.point k n) with
      | none => exact hf _ _ (L, s) _ e
      | some t =>
        have w := (h.inv H₀ k t n).2 v
        have lk : s.lookup ((h.ren H₀).col (.inl t)) = some (some k) := by
          rw [← e, show (h.ren H₀).col (.inl t) = F.colN n from (h.col _ _ _ _ w).symm]
          exact Option.join_eq_some_iff.1 u
        dsimp only
        rw [atB_map, atB_ren]
        simp only [Ren.step, lk]
        refine (atH_map ..).trans_le ((atH_ask ..).trans_le
          (le_trans ?_ ((atH_bind (ask _) _ _ _).trans (atH_ask ..)).ge))
        refine (le_of_eq ?_).trans (hf (some (H₁ (.inr n))) _ (L, s) _ e)
        simp [Ren.turn, Laws.ren, swap, w]

include hi in
theorem run_le (c : F.Ctx A M α) (g : α → ℝ≥0∞) {s₁} {s : St RK Ref Key}
    (e : ∀ r, s₁.lookup r = s.2.lookup r) (ψ) :
    h.atB H₁ H₀ (c.simE (F.trStep H₀) s₁) s (fun o _ φ => o.elim 0 (g ·.1) * nsq φ) ψ ≤
      atH (jH H₁ H₀) (c.sim (F.two (F.phys A M dom d)) s) (out fun o => g o.1) (pz RZ N dom d ψ) := by
  induction c generalizing s₁ s ψ with
  | pure a => exact le_of_eq (congrArg (g a * ·) (nsq_pad ψ).symm)
  | sample p c ih => exact ex_mono _ fun b _ => ih b e ψ
  | query x c ih =>
    erw [sim_query]
    refine (atB_bind ..).trans_le (le_trans ?_ (atH_bind ..).ge)
    refine step_le h hi x e (fun φ s => zero_mul _) (fun o s => atH_zero _ ?_)
      (fun r s₁ s φ e => ih r e φ) ψ
    rintro (_ | a) <;> simp [nsq]

include hi in
/-- Game B is at most world 2. -/
theorem Laws.valB (c : F.Ctx A M α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    Below (h.val true c g) (Ex (F.w2 (F.phys A M dom d) c) g) := by
  set P := Prod.fst <$> c.sim (F.two (F.phys A M dom d)) (F.phys A M dom d).init
  have m := Nizk.mean_right (den ask P) hg []
  have e : Ex (F.w2 (F.phys A M dom d) c) g = Ex ((den ask P).run
      (prodH (ro (unif _)) (ro (unif RZ))) ([], [])) fun o => g o.1 := by
    refine (congrArg (Ex · g) (qrom_run P)).trans ((ex_map ..).trans ?_)
    exact ((congrArg (Ex · fun o => g o.1) (run_ro_split (unif _) (den ask P) []).symm).trans
      (ex_map ..)).symm
  rw [e]
  refine le_trans (limsup_le_limsup (.of_forall fun D => ex_mono _ fun H₀ _ => ?_)) m.limsup_eq.le
  refine (Mean.le_add (ε := 0) (mean_qrom _ fun o => ?_) (mean_out _ hg []) fun H₁ => ?_).trans_eq
    (add_zero _)
  · rcases o with _ | ⟨_ | a, _⟩ <;> simp [hg]
  · have e₂ : ((den ask P).subst (Nizk.fixQ H₀)).eval H₁ = evalAt P (jH H₁ H₀) :=
      (eval_subst_of _ _ _ (by rintro (q | q) <;> rfl) _).trans (eval_den ..)
    refine (ex_evalAt_atH ..).trans_le (le_trans ?_ ((add_zero _).trans
      ((congrArg (Ex · g) e₂).trans (ex_evalAt_atH ..))).ge)
    refine le_trans (le_of_eq ?_) ((run_le h hi (H₁ := H₁) (H₀ := H₀) c g (s₁ := []) (s := ([], [])) (fun _ => rfl)
      (start RK (base A M))).trans (le_of_eq ?_))
    · refine Eq.trans ?_ ((atB_map h (H₁ := H₁) (H₀ := H₀) (c.simE (F.trStep H₀) []) (Option.map Prod.fst)
        ([], []) (fun o _ φ => o.elim 0 g * nsq φ) (start RK (base A M))).trans ?_)
      · refine congrArg (atH H₁ _ · _) ?_
        funext o φ; cases o <;> simp [out]
      · congr 1; funext o _ φ; cases o <;> rfl
    · rw [pz, pad_start]
      exact (atH_map (H := jH H₁ H₀) (c.sim (F.two (F.phys A M dom d)) _) Prod.fst (out g) _).symm

end Foreign
end Sylvanite.Quantum
