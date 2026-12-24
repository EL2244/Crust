import Graupel.Outside.Statement.Vouchers
import Graupel.Outside.Proof.Couple
/-! # A false signature is a forgery -/
noncomputable section
namespace Graupel.Outside
open Common Classical Finset Function
open scoped ENNReal
variable {S : Type}

namespace Vouchers
variable (W : Vouchers S)
/-- The game's answers as one host, on the book and the table of G. -/
def hostOf (f : (c : W.Use) → Prog G G.Ans c.Ans) := under (ro G.dist) (W.noting f)
theorem hostOf_pure {f : (c : W.Use) → Prog G G.Ans c.Ans} {c : W.Use} {v : c.Ans} (h : f c = pure v) (b : W.Book) (T : Tab G.Ans) :
    W.hostOf f c (b, T) = .pure (v, b.note c v, T) := by
  simp only [hostOf, under, noting, h]; exact PMF.pure_map _ _
theorem hostOf_label {f : (c : W.Use) → Prog G G.Ans c.Ans} {z : G} (h : f (.label z) = call z) (b : W.Book) (T : Tab G.Ans) :
    W.hostOf f (.label z) (b, T) = (ro G.dist z T).map fun r => (r.1, b, r.2) := by
  simp only [hostOf, under, noting, h]
  rw [show (fun r => (r, b.note (.label z) r)) <$> (call z : Prog G G.Ans z.Ans) = call z >>= fun r => pure (r, b) from rfl,
    lawWith_call_seq, PMF.map_bind]
  exact congrArg _ (funext fun r => PMF.pure_map _ _)
theorem mean_run (f : (c : W.Use) → Prog G G.Ans c.Ans) (X : Prog W.Use Use.Ans Unit) (T : Tab G.Ans) {β : Type}
    (l : W.Book → β) (φ : β → ℝ≥0∞) :
    mean (lawWith (ro G.dist) (X.serve (W.noting f) ([], []) >>= fun r => pure (l r.2)) T) (fun r => φ r.1) =
      mean (lawWith (W.hostOf f) X (([], []), T)) fun r => φ (l r.2.1) := by
  rw [mean_lawWith_seq]; simp only [mean_lawWith_pure]
  exact mean_lawWith_serve _ _ _ _ _ fun r => φ (l r.1.2)
theorem forged_eq (bad : Finset Member) (C : Finset Party) (X : W.Forger) : W.forged bad C X =
    (mean (lawWith (ro G.dist) (W.deal >>= fun k => (X (W.shown (· ∈ bad) (· ∈ C) k)).serve (W.noting (W.answer k)) ([], []) >>=
      fun r => pure (r.2.False bad C)) fun _ => none) fun r => ind r.1).toReal := by
  rw [forged, Env.pr_eq_mean]; exact congrArg _ (mean_pure _ _)
end Vouchers

variable (Γ : Signing) (members : Finset Member) (encode : S → Bytes) (listed : (Member → Γ.VK) → Member → Γ.VK)
  (bad : Finset Member) (C : Finset Party)
/-- The dealt records for the key pairs k. -/
def keysDealt (k : Member → Γ.VK × Γ.SK) : (signed Γ members encode listed).Dealt :=
  (listed fun e => (k e).1, fun e => (k e).2, fun _ => ())
/-- All key pairs. -/
def allKeys : PMF (Member → Γ.VK × Γ.SK) := each 256 fun _ => Γ.keygen
theorem signed_eq (X : (signed Γ members encode listed).Forger) : (signed Γ members encode listed).forged bad C X =
    (mean (allKeys Γ) fun k => let W := signed Γ members encode listed; let d := keysDealt Γ members encode listed k
      mean (lawWith (W.hostOf (W.answer d)) (X (W.shown (· ∈ bad) (· ∈ C) d)) (([], []), fun _ => none))
        fun r => ind (r.2.1.False bad C)).toReal := by
  rw [Vouchers.forged_eq]
  refine congrArg _ ((mean_lawWith_sample_seq _ _ (allKeys Γ) _ _).trans (congrArg _ (funext fun k => ?_)))
  exact Vouchers.mean_run _ _ _ _ (·.False bad C) ind
/-- The forger's answers. -/
def eufAnswer (e : Member) (d : (signed Γ members encode listed).Dealt) (c : (signed Γ members encode listed).Use) :
    Prog ((Empty ⊕ Bytes) ⊕ G) (Two (Two Nothing fun _ => Option Γ.Sig) G.Ans) c.Ans := match c with
  | .vouch e' s => if e' = e then (fun σ _ => σ) <$> call (R := Two (Two Nothing fun _ => Option Γ.Sig) G.Ans) (.inl (.inr (encode s)))
      else pure ((signed Γ members encode listed).vouch (d.2.1 e') e' s)
  | c => ((signed Γ members encode listed).answer d c).via fun z => call (Sum.inr z)
/-- The forger's output. -/
def eufOut (e : Member) (b : (signed Γ members encode listed).Book) : Bytes × Γ.Sig :=
  (b.2.find? fun x => x.1 = e ∧ (e, x.2.2.1) ∉ b.1).elim ([], default) fun x => (encode x.2.2.1, x.2.2.2)
def planted (e : Member) (pk : Γ.VK) (k : Member → Γ.VK × Γ.SK) : (signed Γ members encode listed).Dealt :=
  (listed (update (fun e' => (k e').1) e pk), fun e' => (k e').2, fun _ => ())
theorem toEuf_eq (e : Member) (X : (signed Γ members encode listed).Forger) (pk : Γ.VK) :
    toEuf Γ members encode listed bad C e X pk = aside G.dist (sample (allKeys Γ) >>= fun k =>
      let W := signed Γ members encode listed; let d := planted Γ members encode listed e pk k
      (X (W.shown (· ∈ bad) (· ∈ C) d)).serve (W.noting (eufAnswer Γ members encode listed e d)) ([], []) >>= fun r =>
        pure (eufOut Γ members encode listed e r.2)) := by
  unfold toEuf
  refine congrArg (aside G.dist) (congrArg (sample (allKeys Γ) >>= ·) (funext fun k => ?_))
  refine congrArg (fun f => (X _).serve ((signed Γ members encode listed).noting f) ([], []) >>= fun r =>
    pure (eufOut Γ members encode listed e r.2)) (funext fun c => ?_)
  cases c <;> rfl
/-- The signer and the table of G, below the forger's answers. -/
def eufLow (sk : Γ.SK) (c : (Empty ⊕ Bytes) ⊕ G) (u : Tab G.Ans × List (Bytes × Option Γ.Sig) × Unit) :
    PMF (Two (Two Nothing fun _ => Option Γ.Sig) G.Ans c × Tab G.Ans × List (Bytes × Option Γ.Sig) × Unit) :=
  under (under Env.closed.answer (Γ.scheme.oracle sk)) (keeps G.dist) c u
theorem euf_eq (e : Member) (X : (signed Γ members encode listed).Forger) :
    Γ.euf (toEuf Γ members encode listed bad C e X) = (mean Γ.keygen fun k₀ => mean (allKeys Γ) fun k =>
      let W := signed Γ members encode listed; let d := planted Γ members encode listed e k₀.1 k
      mean (lawWith (under (eufLow Γ k₀.2) (W.noting (eufAnswer Γ members encode listed e d))) (X (W.shown (· ∈ bad) (· ∈ C) d))
        (([], []), (fun _ => none), [], ())) fun r => let y := eufOut Γ members encode listed e r.2.1
          ind (Γ.verify k₀.1 y.1 y.2 ∧ y.1 ∉ r.2.2.2.1.map Prod.fst)).toReal := by
  unfold Signing.euf SigScheme.euf
  rw [Env.pr_eq_mean]
  refine congrArg _ ((mean_pure _ _).trans ((mean_lawWith_sample_seq _ _ Γ.keygen _ _).trans (congrArg _ (funext fun k₀ => ?_))))
  refine (mean_lawWith_seq _ _ _ _ _).trans ?_
  refine Eq.trans (b := mean (lawWith Env.closed.answer ((toEuf Γ members encode listed bad C e X k₀.1).serve (Γ.scheme.oracle k₀.2) []) ())
    fun r => ind (Γ.verify k₀.1 r.1.1.1 r.1.1.2 ∧ r.1.1.1 ∉ r.1.2.map Prod.fst)) (congrArg _ (funext fun r => mean_pure _ _)) ?_
  refine (mean_lawWith_serve _ _ _ _ _ _).trans ?_
  rw [toEuf_eq, aside]
  refine (mean_lawWith_map _ _ _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ((mean_lawWith_sample_seq _ _ _ _ _).trans ?_))
  refine congrArg _ (funext fun k => (mean_lawWith_seq _ _ _ _ _).trans ?_)
  refine Eq.trans (congrArg _ (funext fun r => mean_pure _ _)) ?_
  exact mean_lawWith_serve _ _ _ _ _ _
/-- The forger's book and table are the game's, its signer's log holds strings of e alone, and each entry passed. -/
def EufInv (e : Member) (pk : Member → Γ.VK) (u : (signed Γ members encode listed).Book × Tab G.Ans)
    (v : (signed Γ members encode listed).Book × Tab G.Ans × List (Bytes × Option Γ.Sig) × Unit) : Prop :=
  u.1 = v.1 ∧ u.2 = v.2.1 ∧ (∀ m ∈ v.2.2.1.map Prod.fst, ∃ s, (e, s) ∈ u.1.1 ∧ encode s = m) ∧
    ∀ x ∈ u.1.2, Γ.verify (pk x.1) (encode x.2.2.1) x.2.2.2
theorem low_side (sk : Γ.SK) (z : G) (T l) : eufLow Γ sk (.inr z) (T, l) = (ro G.dist z T).map fun r => (r.1, r.2, l) := by
  cases h : T z with
  | some v => rw [ro_some _ h, PMF.pure_map]; simp only [eufLow, under, keeps, h]; exact PMF.pure_map _ _
  | none =>
    rw [ro_none _ h, PMF.map_comp]; simp only [eufLow, under, keeps, h]
    exact (PMF.map_bind ..).trans (congrArg _ (funext fun v => PMF.pure_map _ _))
theorem low_sign (sk : Γ.SK) (m : Bytes) (T l) :
    eufLow Γ sk (.inl (.inr m)) (T, l, ()) = .pure (Γ.sign sk m, T, (m, Γ.sign sk m) :: l, ()) := by
  have e : under Env.closed.answer (Γ.scheme.oracle sk) (.inr m) (l, ()) = .pure (Γ.sign sk m, (m, Γ.sign sk m) :: l, ()) :=
    PMF.pure_map _ _
  show (PMF.bind (under Env.closed.answer (Γ.scheme.oracle sk) (.inr m) (l, ())) _).map _ = _
  rw [e, PMF.pure_bind]; exact PMF.pure_map _ _
theorem under_pure {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} (g : (y : Q') → τ → PMF (R' y × τ))
    {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {x s r} (h : k x s = pure r) (t : τ) : under g k x (s, t) = .pure (r.1, r.2, t) := by
  simp only [under, h]; exact PMF.pure_map _ _
theorem under_call {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} (g : (y : Q') → τ → PMF (R' y × τ))
    {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {x s y} {j : R' y → R x × σ} (h : k x s = call y >>= fun v => pure (j v)) (t : τ) :
    under g k x (s, t) = (g y t).map fun r => ((j r.1).1, (j r.1).2, r.2) := by
  simp only [under, h]; rw [lawWith_call_seq, PMF.map_bind]
  exact congrArg _ (funext fun r => PMF.pure_map _ _)
theorem euf_step (e : Member) (k : Member → Γ.VK × Γ.SK) (k₀ : Γ.VK × Γ.SK) (c u v)
    (h : EufInv Γ members encode listed e (listed fun e' => (update k e k₀ e').1) u v) :
    let W := signed Γ members encode listed
    Coupled (fun r r' => r.1 = r'.1 ∧ EufInv Γ members encode listed e (listed fun e' => (update k e k₀ e').1) r.2 r'.2) 1 0
      (W.hostOf (W.answer (keysDealt Γ members encode listed (update k e k₀))) c u)
      (under (eufLow Γ k₀.2) (W.noting (eufAnswer Γ members encode listed e (planted Γ members encode listed e k₀.1 k))) c v) := by
  obtain ⟨b, T⟩ := u; obtain ⟨b', T', l, ⟨⟩⟩ := v
  obtain ⟨rfl, rfl, h3, h4⟩ := h
  intro W
  cases c with
  | label z =>
    refine couple_congr (Vouchers.hostOf_label W rfl b T) ((under_call (eufLow Γ k₀.2) (x := Vouchers.Use.label z)
      (k := W.noting (eufAnswer Γ members encode listed e (planted Γ members encode listed e k₀.1 k))) (y := .inr z) (j := fun v => (v, b)) rfl _).trans
      ((congrArg _ (low_side Γ k₀.2 z T _)).trans (PMF.map_comp _ _ _))) ?_
    exact coupled_maps _ _ _ fun r _ => ⟨rfl, rfl, rfl, h3, h4⟩
  | vouch e' s =>
    rw [Vouchers.hostOf_pure W rfl]
    by_cases he : e' = e
    · subst he
      rw [under_call (eufLow Γ k₀.2) (y := .inl (.inr (encode s))) (j := fun σ => (fun _ => σ, ((e', s) :: b.1, b.2)))
        (by simp only [Vouchers.noting, eufAnswer, if_true]; rfl), low_sign, PMF.pure_map]
      refine Coupled.pure ⟨by simp only [keysDealt, update_self]; rfl, rfl, rfl, fun m hm => ?_, h4⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨s, List.mem_cons_self .., rfl⟩
      · obtain ⟨s', h1, h2⟩ := h3 m hm; exact ⟨s', List.mem_cons_of_mem _ h1, h2⟩
    · rw [under_pure (eufLow Γ k₀.2) (r := (fun _ => Γ.sign (k e').2 (encode s), ((e', s) :: b.1, b.2)))
        (by simp only [Vouchers.noting, eufAnswer, if_neg he]; rfl)]
      refine Coupled.pure ⟨by simp only [keysDealt, update_of_ne he]; rfl, rfl, rfl, fun m hm => ?_, h4⟩
      obtain ⟨s', h1, h2⟩ := h3 m hm; exact ⟨s', List.mem_cons_of_mem _ h1, h2⟩
  | test e' i s w =>
    have ek : (fun e' => (update k e k₀ e').1) = update (fun e' => (k e').1) e k₀.1 :=
      funext fun x => apply_update (fun _ (y : Γ.VK × Γ.SK) => y.1) k e k₀ x
    let ok : Prop := e' ∈ members ∧ Γ.verify (listed (fun e' => (update k e k₀ e').1) e') (encode s) w
    refine couple_congr (Vouchers.hostOf_pure W (c := .test e' i s w) (v := ok) rfl b T)
      (under_pure (eufLow Γ k₀.2) (r := (ok, b.note (.test e' i s w) ok)) (by simp only [ok, ek]; rfl) _) ?_
    refine Coupled.pure ⟨rfl, rfl, rfl, ?_⟩
    by_cases hk : ok
    · simp only [Vouchers.Book.note, if_pos hk]
      exact ⟨h3, fun x hx => (List.mem_cons.1 hx).elim (fun ex => ex ▸ hk.2) (h4 x)⟩
    · simp only [Vouchers.Book.note, if_neg hk]; exact ⟨h3, h4⟩
theorem passed_member (k : (signed Γ members encode listed).Dealt) (X : Prog (signed Γ members encode listed).Use Vouchers.Use.Ans Unit) (T) :
    ∀ r ∈ (lawWith ((signed Γ members encode listed).hostOf ((signed Γ members encode listed).answer k)) X (([], []), T)).support,
      ∀ x ∈ r.2.1.2, x.1 ∈ members := by
  refine lawWith_inv (Inv := fun u : (signed Γ members encode listed).Book × Tab G.Ans => ∀ x ∈ u.1.2, x.1 ∈ members) (fun c ⟨b, T⟩ h r hr => ?_) X (by simp)
  cases c with
  | label z => rw [Vouchers.hostOf_label _ rfl, PMF.mem_support_map_iff] at hr; obtain ⟨y, -, rfl⟩ := hr; exact h
  | vouch e s => rw [Vouchers.hostOf_pure _ rfl, PMF.mem_support_pure_iff] at hr; subst hr; exact h
  | test e i s w =>
    rw [Vouchers.hostOf_pure _ rfl, PMF.mem_support_pure_iff] at hr; subst hr
    simp only [Vouchers.Book.note]
    split_ifs with hk
    · exact fun x hx => (List.mem_cons.1 hx).elim (fun ex => ex ▸ hk.1) (h x)
    · exact h
theorem eufOut_spec (e : Member) (b : (signed Γ members encode listed).Book) (h : ∃ x ∈ b.2, x.1 = e ∧ (e, x.2.2.1) ∉ b.1) :
    ∃ y ∈ b.2, (y.1 = e ∧ (e, y.2.2.1) ∉ b.1) ∧ eufOut Γ members encode listed e b = (encode y.2.2.1, y.2.2.2) := by
  unfold eufOut
  generalize hf : List.find? _ b.2 = o
  cases o with
  | none => obtain ⟨x, hx, hn⟩ := h; exact absurd (decide_eq_true hn) (List.find?_eq_none.1 hf x hx)
  | some y => exact ⟨y, List.mem_of_find?_eq_some hf, by have := List.find?_some hf; exact of_decide_eq_true this, rfl⟩
theorem signed_le (X : (signed Γ members encode listed).Forger) (hi : Injective encode) (hl : ∀ pk, ∀ e ∉ bad, listed pk e = pk e) :
    (signed Γ members encode listed).forged bad C X ≤ ∑ e ∈ members \ bad, Γ.euf (toEuf Γ members encode listed bad C e X) := by
  let W := signed Γ members encode listed
  let run (k) := lawWith (W.hostOf (W.answer (keysDealt Γ members encode listed k)))
    (X (W.shown (· ∈ bad) (· ∈ C) (keysDealt Γ members encode listed k))) (([], []), fun _ => none)
  let New (e : Member) (b : W.Book) : Prop := ∃ x ∈ b.2, x.1 = e ∧ (e, x.2.2.1) ∉ b.1
  have one (e) (he : e ∉ bad) : (mean (allKeys Γ) fun k => mean (run k) fun r => ind (New e r.2.1)).toReal ≤
      Γ.euf (toEuf Γ members encode listed bad C e X) := by
    rw [euf_eq]
    refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_ind_le_one _ _) ?_
    refine (mean_each_update (fun _ => Γ.keygen) e _).trans_le (mean_mono _ fun k₀ _ => mean_mono _ fun k _ => ?_)
    have ek : (fun e' => (update k e k₀ e').1) = update (fun e' => (k e').1) e k₀.1 :=
      funext fun x => apply_update (fun _ (y : Γ.VK × Γ.SK) => y.1) k e k₀ x
    have es : W.shown (· ∈ bad) (· ∈ C) (keysDealt Γ members encode listed (update k e k₀)) =
        W.shown (· ∈ bad) (· ∈ C) (planted Γ members encode listed e k₀.1 k) := by
      simp only [Vouchers.shown, keysDealt, planted, ek]
      refine Prod.ext rfl (Prod.ext (funext fun x => ?_) rfl)
      dsimp only
      by_cases hx : x ∈ bad
      · simp only [if_pos hx, update_of_ne (show x ≠ e by rintro rfl; exact he hx)]
      · simp only [if_neg hx]
    simp only [run, es]
    refine couple_le (alongside (euf_step Γ members encode listed e k k₀) _ (s := (([], []), fun _ => none))
      (t := (([], []), (fun _ => none), [], ())) ⟨rfl, rfl, by simp, by simp⟩) (fun _ => ind_le_one _) fun r r' ⟨_, e1, _, h3, h4⟩ => ind_mono fun ⟨x, hx, hn⟩ => ?_
    obtain ⟨y, hy, py, ey⟩ := eufOut_spec Γ members encode listed e r.2.1 ⟨x, hx, hn⟩
    have v := h4 y hy
    rw [py.1, hl _ e he, update_self] at v
    simp only [← e1, ey]
    exact ⟨v, fun hm => by obtain ⟨s, h1, h2⟩ := h3 _ hm; exact py.2 (hi h2 ▸ h1)⟩
  rw [signed_eq]
  refine le_trans ?_ (sum_le_sum fun e he => one e (mem_sdiff.1 he).2)
  rw [← ENNReal.toReal_sum fun _ _ => mean_ne_top _ fun _ => mean_ind_le_one _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => mean_ne_top _ fun _ => mean_ind_le_one _ _) ?_
  rw [← mean_sum]
  refine mean_mono _ fun k _ => le_trans (mean_mono _ fun r hr => ?_) (mean_ind_exists_le (members \ bad) (run k) fun e r => New e r.2.1)
  exact ind_mono fun ⟨x, hx, h1, _, h3⟩ =>
    ⟨x.1, mem_sdiff.2 ⟨passed_member Γ members encode listed _ _ _ r hr x hx, h1⟩, x, hx, rfl, h3⟩
theorem signed_calls (X : (signed Γ members encode listed).Forger) (n e) (pk : Γ.VK) (h : ∀ x, Law.Calls Vouchers.Use.isVouch (X x) n) :
    Law.Calls Sum.isRight (toEuf Γ members encode listed bad C e X pk) n := by
  rw [toEuf_eq, aside]
  let o : (Empty ⊕ Bytes) ⊕ G → Bool := Sum.elim Sum.isRight fun _ => false
  refine calls_map _ (calls_serve (o := o) (fun x T => ?_) (fun k _ => ?_) _)
  · rcases x with x | z
    · exact calls_map _ (Hop.calls_call _ le_rfl)
    · simp only [keeps]; split
      · trivial
      · exact fun _ _ => trivial
  · refine calls_map (fun r : Unit × (signed Γ members encode listed).Book => eufOut Γ members encode listed e r.2)
      (calls_serve (fun c b => calls_map _ ?_) (h _) _)
    cases c with
    | label z => exact Hop.calls_call _ le_rfl
    | vouch e' s =>
      simp only [eufAnswer]; split
      · exact calls_map _ (Hop.calls_call _ le_rfl)
      · trivial
    | test => trivial
theorem signatures : Signatures := fun _ Γ members encode listed bad C X hi hl =>
  ⟨signed_le Γ members encode listed bad C X hi hl, fun n e pk h => signed_calls Γ members encode listed bad C X n e pk h⟩
end Graupel.Outside
