import MoulinMajority.Proof.KemSeedCount
import MoulinMajority.Proof.KemSeedPlay
open Common.Hop Shared.Gauss
noncomputable section
namespace MoulinMajority.KemSeed
open Classical Function Shared.Games Common Shared.Gauss.Tool.Hyb
open Common (Layer Game Nothing)
open scoped ENNReal
variable {G : Setup} (k : Kit G) (b : ℕ)

abbrev KCell (b : ℕ) := Keyed.Cell Common.Dig (Fin b) Rest
abbrev KAns (b : ℕ) : KCell b → Type := Keyed.Cell.Ans (fun _ : Rest => Stream)
abbrev KLaw (b : ℕ) : (c : KCell b) → PMF (KAns b c) := Keyed.Cell.law (fun _ : Rest => unif Stream)

section
variable {τ : Type} (hb : (x : KCall b) → τ → Prog (KCell b) (KAns b) (KReply b x × τ))
def boxLaw (y : KCall b) (s : τ × Tab (KAns b)) : PMF (KReply b y × τ × Tab (KAns b)) :=
  (lawWith (tab (KLaw b)) (hb y s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
abbrev Top (G : Setup) (b : ℕ) (τ : Type) := (Safe G × KemState G × ℕ) × (τ × Tab (KAns b)) × Tab Fun.Ans
def topLaw (x : SecretCall G) (s : Top G b τ) : PMF (x.Reply × Top G b τ) :=
  (lawWith (Tool.Hyb.both (boxLaw b hb) Fun.law) ((layer k b).host x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)

theorem chance_box (s₀ : τ) (C : Linking.Caller G) :
    (Hop.box (KLaw b) s₀ hb fun _ => True).chance ((layer k b).run C) = (avg (unif (Party G → Common.Dig)) fun x =>
      val (topLaw k b hb) (fun a _ => indB a) (C (KemHyb.keysOf k x))
        ((({ pk := KemHyb.keysOf k x } : Safe G), (x, []), 0), (s₀, fun _ => none), fun _ => none)).toReal := by
  rw [Hop.box, Tool.Hyb.chance_on fixes, play, val_bind, val_pure, val_bind]
  simp only [val_pure, decide_true, Bool.and_true]
  rw [val_project (h' := boxLaw b hb) (fun s t => (s, t)) (fun y s t F => by simp only [boxLaw, Tool.Hyb.avg_map]; rfl)
    (fun a _ => indB a)]
  rw [Layer.run, val_aside, val_bind]
  dsimp only [layer]
  rw [val_map, val_sample]
  refine congrArg ENNReal.toReal (congrArg _ (funext fun x => ?_))
  refine (val_bind ..).trans ?_
  simp only [val_pure]
  exact val_project (h' := topLaw k b hb) (fun s t => (s, t)) (fun y s t F => by simp only [topLaw, Tool.Hyb.avg_map]; rfl)
    (fun a _ => indB a) _ _ _
end

section
variable {Q Q' β σ τ : Type} {R : Q → Type} {R' : Q' → Type}
theorem pmf_bind_congr {γ δ : Type} {p : PMF γ} {f g : γ → PMF δ} (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext d
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp only [PMF.mem_support_iff, ne_eq, not_not] at ha
    simp [ha]
theorem lawWith_via (g : (y : Q') → τ → PMF (R' y × τ)) (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R β) (t : τ) :
    lawWith g (p.via h) t = lawWith (fun x t => lawWith g (h x) t) p t := by
  induction p generalizing t with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b t)
  | ask x k ih => exact (lawWith_bind (h x) _ t).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem lawWith_lump {hE : (x : Q) → σ → PMF (R x × σ)} {hR : (x : Q) → τ → PMF (R x × τ)} (φ : σ → τ) (Inv : σ → Prop)
    (step : ∀ x s, Inv s → (hE x s).map (fun r => (r.1, φ r.2)) = hR x (φ s))
    (keep : ∀ x s, Inv s → ∀ r ∈ (hE x s).support, Inv r.2) (p : Prog Q R β) (s : σ) (hs : Inv s) :
    (lawWith hE p s).map (fun r => (r.1, φ r.2)) = lawWith hR p (φ s) ∧ ∀ r ∈ (lawWith hE p s).support, Inv r.2 := by
  induction p generalizing s with
  | ret a =>
    refine ⟨PMF.pure_map _ _, fun r hr => ?_⟩
    rw [lawWith, PMF.mem_support_pure_iff] at hr
    exact hr ▸ hs
  | draw q k ih =>
    refine ⟨(PMF.map_bind ..).trans (congrArg q.bind (funext fun c => (ih c s hs).1)), fun r hr => ?_⟩
    obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact (ih c s hs).2 r hc
  | ask x k ih =>
    refine ⟨?_, fun r hr => ?_⟩
    · show ((hE x s).bind fun r => lawWith hE (k r.1) r.2).map _ = (hR x (φ s)).bind fun r => lawWith hR (k r.1) r.2
      rw [PMF.map_bind, ← step x s hs, PMF.bind_map]
      exact pmf_bind_congr fun r hr => (ih r.1 r.2 (keep x s hs r hr)).1
    · obtain ⟨c, hc, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      exact (ih c.1 c.2 (keep x s hs c hc)).2 r hr
end

theorem enc1_inj {n n' : Common.Dig} {t t' : Bytes} (h : encode [List.ofFn n] ++ t = encode [List.ofFn n'] ++ t') : n = n' ∧ t = t' := by
  have hl : (encode [List.ofFn n]).length = (encode [List.ofFn n']).length := by simp [encode_form]
  obtain ⟨h1, h2⟩ := List.append_inj h hl
  refine ⟨List.ofFn_injective ?_, h2⟩
  simpa [encode_form] using h1

theorem lawWith_answer {Q : Type} {R : Q → Type} {σ : Type} (g : (y : Q) → σ → PMF (R y × σ)) (table : Bool) (own : ℕ → Bool)
    (y : KemCall G) (r : KemState G) (t : σ) :
    lawWith g (KemCall.answer (Q := Q) (R := R) k table own y r) t = (KemHyb.law k table own y r).map fun q => (q, t) := by
  rcases y with i | ⟨i, ct⟩
  · simp only [KemCall.answer, KemHyb.law]
    split_ifs
    all_goals first
      | (change PMF.pure _ = _; rw [PMF.pure_map])
      | (rw [lawWith_map]
         change PMF.map _ (PMF.map (fun m => (m, t)) _) = _
         simp only [PMF.map_comp]
         rfl)
  · simp only [KemCall.answer, KemHyb.law]
    change PMF.pure _ = _
    rw [PMF.pure_map]

def mergeTab (Tb : Tab (KAns b)) (Tf : Tab Fun.Ans) : Tab Fun.Ans
  | .g l y => if h : Named y then Tb (.base h.choose (l, [h.choose_spec.choose])) else Tf (.g l y)
  | f => Tf f

theorem named_eq {y y' : Bytes} (h : Named y) (h' : Named y') (e : h.choose = h'.choose) (e' : h.choose_spec.choose = h'.choose_spec.choose) :
    y = y' := by
  exact h.choose_spec.choose_spec.trans ((congrArg₂ (fun (a : Common.Dig) (t : Bytes) => encode [List.ofFn a] ++ t) e e').trans
    h'.choose_spec.choose_spec.symm)
theorem merge_update_base {l y : Bytes} (h : Named y) (Tb : Tab (KAns b)) (Tf : Tab Fun.Ans) (v : Stream) :
    mergeTab b (update Tb (.base h.choose (l, [h.choose_spec.choose])) (some v)) Tf = update (mergeTab b Tb Tf) (.g l y) (some v) := by
  funext f
  by_cases ef : f = .g l y
  · subst ef
    simp only [mergeTab, dif_pos h, update_self]
  · rw [update_of_ne ef]
    cases f with
    | g l' y' =>
      simp only [mergeTab]
      split
      · rename_i h'
        rw [update_of_ne]
        intro c
        simp only [Keyed.Cell.base.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at c
        exact ef (by rw [c.2.1, named_eq h' h c.1 c.2.2])
      · rfl
    | hash y' => rfl
    | prf key l' y' => rfl
theorem merge_update_side (f : Fun) (hf : ∀ l y, f = .g l y → ¬ Named y) (Tb : Tab (KAns b)) (Tf : Tab Fun.Ans)
    (v : f.Ans) : mergeTab b Tb (update Tf f (some v)) = update (mergeTab b Tb Tf) f (some v) := by
  funext f'
  by_cases ef : f' = f
  · subst ef
    cases f' with
    | g l y => simp only [mergeTab, dif_neg (hf l y rfl), update_self]
    | hash y => simp only [mergeTab, update_self]
    | prf key l y => simp only [mergeTab, update_self]
  · rw [update_of_ne ef]
    cases f' with
    | g l y =>
      simp only [mergeTab]
      split
      · rfl
      · rw [update_of_ne ef]
    | hash y => simp only [mergeTab]; rw [update_of_ne ef]
    | prf key l y => simp only [mergeTab]; rw [update_of_ne ef]
theorem merge_name (h : Fin b) (Tb : Tab (KAns b)) (Tf : Tab Fun.Ans) (v) :
    mergeTab b (update Tb (.name h) v) Tf = mergeTab b Tb Tf := by
  funext f
  cases f with
  | g l y =>
    simp only [mergeTab]
    split
    · rw [update_of_ne (fun c => by cases c)]
    · rfl
  | hash y => rfl
  | prf key l y => rfl
def hostEarly : (x : KCall b) → Unit → Prog (KCell b) (KAns b) (KReply b x × Unit)
  | .ask n x, s => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.name h) fun n => .ask (.base n x) fun y => .ret (y, s)
  | .show h, s => .ask (.name h) fun n => .ret (n, s)
theorem early_box : Keyed.early (may b) (fun _ : Rest => unif Stream) = Hop.box (KLaw b) () (hostEarly b) fun _ => True := by
  unfold Keyed.early
  congr 1
  funext x s
  cases x <;> rfl

section
variable {τ : Type} (hb : (x : KCall b) → τ → Prog (KCell b) (KAns b) (KReply b x × τ))
abbrev InE (G : Setup) (b : ℕ) (τ : Type) := (KemState G × ℕ) × (τ × Tab (KAns b)) × Tab Fun.Ans
def innerE (z : (KemCall G ⊕ Fun) ⊕ Rest) (u : InE G b τ) : PMF (Two (Two KemCall.Reply Fun.Ans) (fun _ : Rest => Stream) z × InE G b τ) :=
  (lawWith (Tool.Hyb.both (boxLaw b hb) Fun.law) (inner k b z u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
end
def innerR (r : Rest → Sf G Stream) (z : (KemCall G ⊕ Fun) ⊕ Rest) (t : Low G) :
    PMF (Two (Two KemCall.Reply Fun.Ans) (fun _ : Rest => Stream) z × Low G) :=
  lawWith (Tool.Hyb.both (KemHyb.law k false fun _ => true) Fun.law) (route (fun z => .ask z .ret) r z) t
def inDown {τ : Type} (u : InE G b τ) : Low G := (u.1.1, mergeTab b u.2.1.2 u.2.2)
def Fresh {τ : Type} (u : InE G b τ) : Prop := ∀ h : Fin b, u.1.2 ≤ h.val → u.2.1.2 (.name h) = none

theorem enc_cons (a : Bytes) (l : List Bytes) : encode (a :: l) = encode [a] ++ encode l := by
  simp [encode_form]
theorem named_choose' {y : Bytes} {n : Common.Dig} {t : Bytes} (h : Named y) (hy : y = encode [List.ofFn n] ++ t) :
    h.choose = n ∧ h.choose_spec.choose = t := enc1_inj (h.choose_spec.choose_spec.symm.trans hy)
theorem named_cons (n : Common.Dig) (rest : List Bytes) : Named (encode (List.ofFn n :: rest)) := ⟨n, encode rest, enc_cons _ _⟩
theorem merge_at (Tb : Tab (KAns b)) (Tf : Tab Fun.Ans) (l : Bytes) (n : Common.Dig) (rest : List Bytes) :
    mergeTab b Tb Tf (.g l (encode (List.ofFn n :: rest))) = Tb (.base n (l, [encode rest])) := by
  have h := named_cons n rest
  have c := named_choose' h (enc_cons _ _)
  simp only [mergeTab, dif_pos h]
  rw [c.2, c.1]
theorem merge_update_at (Tb : Tab (KAns b)) (Tf : Tab Fun.Ans) (l : Bytes) (n : Common.Dig) (rest : List Bytes) (v : Stream) :
    mergeTab b (update Tb (.base n (l, [encode rest])) (some v)) Tf =
      update (mergeTab b Tb Tf) (.g l (encode (List.ofFn n :: rest))) (some v) := by
  have h := named_cons n rest
  have c := named_choose' h (enc_cons _ _)
  have := merge_update_base b (l := l) h Tb Tf v
  rw [c.2, c.1] at this
  exact this

theorem side_step (f : Fun) (hfc : funCall b f = .ask (.inr f) .ret) (hf : ∀ l y, f = .g l y → ¬ Named y)
    (r : KemState G) (w : ℕ) (Tb : Tab (KAns b)) (Tf : Tab Fun.Ans) :
    (innerE k b (hostEarly b) (.inl (.inr f)) ((r, w), ((), Tb), Tf)).map (fun r => (r.1, inDown b r.2)) =
      innerR k sealed (.inl (.inr f)) (inDown b ((r, w), ((), Tb), Tf)) := by
  have eM : mergeTab b Tb Tf f = Tf f := by
    cases f with
    | g l y => simp only [mergeTab, dif_neg (hf l y rfl)]
    | hash y => rfl
    | prf key l y => rfl
  simp only [innerE, innerR, inner, route, hfc, lawWith_map, lawWith, Tool.Hyb.both, Tool.Hyb.tab, inDown, eM,
    PMF.map_comp, Prod.mk.eta, PMF.bind_pure]
  cases hc : Tf f
  · simp only [Option.elim, PMF.map_comp, Function.comp_def, merge_update_side b f hf]
  · simp only [Option.elim, PMF.pure_map, Function.comp_def]

theorem sealed_law (e : Rest) (t : Low G) : innerR k sealed (.inr e) t =
    PMF.bind (unif (Fin 64 → Fin 256)) fun c => innerR k sealed (.inl (.inr (.g e.1 (encode (List.ofFn c :: e.2))))) t := by
  simp only [innerR, route, sealed, fresh]
  rfl

theorem fallback_eq (e : Rest) (r : KemState G) (w : ℕ) (Tb : Tab (KAns b)) (Tf : Tab Fun.Ans) (hw : ¬ w < b) :
    innerE k b (hostEarly b) (.inr e) ((r, w), ((), Tb), Tf) =
      (unif (Fin 64 → Fin 256)).bind fun c => innerE k b (hostEarly b) (.inl (.inr (.g e.1 (encode (List.ofFn c :: e.2)))))
        ((r, w), ((), Tb), Tf) |>.map fun q => (q.1, (q.2.1.1, w + 1), q.2.2) := by
  simp only [innerE, inner, dif_neg hw]
  show PMF.map _ (PMF.bind (unif (Fin 64 → Fin 256)) fun c => lawWith _ (Prog.bind
    (funCall b (.g e.1 (encode (List.ofFn c :: e.2)))) fun u => Prog.ret (u, r, w + 1)) _) = _
  rw [PMF.map_bind]
  refine congrArg₂ PMF.bind rfl (funext fun c => ?_)
  simp only [lawWith_bind, lawWith_map, lawWith, PMF.map_comp, PMF.map_bind,
    PMF.pure_map, Function.comp_def]
  rfl

theorem fun_early (f : Fun) (r : KemState G) (w : ℕ) (Tb : Tab (KAns b)) (Tf : Tab Fun.Ans) :
    (innerE k b (hostEarly b) (.inl (.inr f)) ((r, w), ((), Tb), Tf)).map (fun r => (r.1, inDown b r.2)) =
      innerR k sealed (.inl (.inr f)) (inDown b ((r, w), ((), Tb), Tf)) := by
  cases f with
  | g l y =>
    by_cases h : Named y
    · have eM : mergeTab b Tb Tf (.g l y) = Tb (.base h.choose (l, [h.choose_spec.choose])) := by
        simp only [mergeTab, dif_pos h]
      simp only [innerE, innerR, inner, route, funCall, dif_pos h, lawWith_map, lawWith, Tool.Hyb.both,
        boxLaw, hostEarly, Tool.Hyb.tab, inDown, eM, PMF.map_comp, PMF.map_bind, Prod.mk.eta, PMF.bind_pure]
      cases hc : Tb (.base h.choose (l, [h.choose_spec.choose]))
      · simp only [Option.elim, PMF.map_comp, PMF.pure_map, PMF.bind_map, Function.comp_def, merge_update_base b h]
        rfl
      · simp only [Option.elim, PMF.pure_bind, PMF.pure_map, Function.comp_def]
    · exact side_step k b (.g l y) (by simp only [funCall, dif_neg h]) (fun l' y' e => by cases e; exact h) r w Tb Tf
  | hash y => exact side_step k b (.hash y) rfl (fun _ _ e => by cases e) r w Tb Tf
  | prf key l y => exact side_step k b (.prf key l y) rfl (fun _ _ e => by cases e) r w Tb Tf

theorem inner_early (z : (KemCall G ⊕ Fun) ⊕ Rest) (u : InE G b Unit) (hu : Fresh b u) :
    (innerE k b (hostEarly b) z u).map (fun r => (r.1, inDown b r.2)) = innerR k sealed z (inDown b u) := by
  obtain ⟨⟨r, w⟩, ⟨⟨⟩, Tb⟩, Tf⟩ := u
  rcases z with (y | f) | e
  · simp only [innerE, innerR, inner, route, lawWith_map, lawWith_answer, PMF.map_comp, lawWith, Prod.mk.eta,
      PMF.bind_pure, Tool.Hyb.both, inDown]
    rfl
  · exact fun_early k b f r w Tb Tf
  · by_cases hw : w < b
    · have hn : Tb (.name ⟨w, hw⟩) = none := hu ⟨w, hw⟩ le_rfl
      simp only [innerE, innerR, inner, route, dif_pos hw, lawWith, Tool.Hyb.both, boxLaw,
        hostEarly, Tool.Hyb.tab, inDown, hn, Option.elim, sealed, fresh,
        PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, PMF.map_comp, Function.comp_def, sample]
      refine (?_ : _ = PMF.bind (unif (Fin 64 → Fin 256)) fun c => lawWith (Tool.Hyb.both (KemHyb.law k false fun _ => true)
        Fun.law) (Prog.ask (Sum.inr (Fun.g e.1 (encode (List.ofFn c :: e.2)))) Prog.ret) (r, mergeTab b Tb Tf))
      refine congrArg₂ PMF.bind rfl (funext fun n => ?_)
      change Common.Dig at n
      have ne : (Keyed.Cell.base n (e.1, [encode e.2]) : KCell b) ≠ .name ⟨w, hw⟩ := fun c => by cases c
      rw [update_of_ne ne]
      simp only [lawWith, Tool.Hyb.both, Tool.Hyb.tab, merge_at, Prod.mk.eta, PMF.bind_pure]
      cases hc : Tb (.base n (e.1, [encode e.2]))
      · simp only [Option.elim, PMF.bind_map, PMF.pure_map, Function.comp_def, PMF.map_comp]
        refine (congrArg₂ PMF.bind rfl (funext fun x => ?_)).trans rfl
        show _ = PMF.pure _
        congr 3
        exact (merge_update_at b _ Tf e.1 n e.2 x).trans
          (congrArg (fun T => update T (Fun.g e.1 (encode (List.ofFn n :: e.2))) (some x)) (merge_name b _ Tb Tf _))
      · simp only [Option.elim, PMF.pure_bind, PMF.pure_map, merge_name]
    · rw [fallback_eq k b e r w Tb Tf hw, PMF.map_bind, sealed_law]
      refine congrArg₂ PMF.bind rfl (funext fun c => ?_)
      rw [PMF.map_comp]
      exact fun_early k b _ r w Tb Tf
theorem names_funCall (f : Fun) (Tb : Tab (KAns b)) (Tf : Tab Fun.Ans) :
    ∀ q ∈ (lawWith (Tool.Hyb.both (boxLaw b (hostEarly b)) Fun.law) (funCall b f) (((), Tb), Tf)).support,
      ∀ h : Fin b, q.2.1.2 (.name h) = Tb (.name h) := by
  intro q hq h
  have side : funCall b f = .ask (.inr f) .ret → q.2.1.2 (.name h) = Tb (.name h) := by
    intro e
    rw [e] at hq
    simp only [lawWith, Tool.Hyb.both, Tool.Hyb.tab, PMF.bind_map, Function.comp_def] at hq
    cases hc : Tf f <;> simp only [hc, Option.elim] at hq
    · obtain ⟨a, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 hq
      rw [PMF.mem_support_pure_iff] at ha
      rw [ha]
    · rw [PMF.pure_bind, PMF.mem_support_pure_iff] at hq
      rw [hq]
  cases f with
  | g l y =>
    by_cases hN : Named y
    · simp only [funCall, dif_pos hN, lawWith, Tool.Hyb.both, boxLaw, hostEarly, Tool.Hyb.tab, PMF.map_bind,
        Function.comp_def, PMF.map_comp] at hq
      cases hc : Tb (.base hN.choose (l, [hN.choose_spec.choose])) <;> simp only [hc, Option.elim] at hq
      · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff, PMF.pure_map] at hq
        obtain ⟨_, ⟨_, ⟨v, -, rfl⟩, rfl⟩, rfl⟩ := hq
        show update Tb (.base hN.choose (l, [hN.choose_spec.choose])) (some v) (.name h) = Tb (.name h)
        exact update_of_ne (fun c => by cases c) _ _
      · simp only [PMF.pure_bind, PMF.pure_map, PMF.mem_support_pure_iff] at hq
        rw [hq]
    · exact side (by simp only [funCall, dif_neg hN])
  | hash y => exact side rfl
  | prf key l y => exact side rfl

theorem names_fun_step (f : Fun) (r : KemState G) (w : ℕ) (Tb : Tab (KAns b)) (Tf : Tab Fun.Ans) :
    ∀ a ∈ (innerE k b (hostEarly b) (.inl (.inr f)) ((r, w), ((), Tb), Tf)).support,
      a.2.1.2 = w ∧ ∀ h : Fin b, a.2.2.1.2 (.name h) = Tb (.name h) := by
  intro q hq
  simp only [innerE, inner, lawWith_map, PMF.map_comp] at hq
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hq
  exact ⟨rfl, names_funCall b f Tb Tf a ha⟩

theorem keep_early (z : (KemCall G ⊕ Fun) ⊕ Rest) (u : InE G b Unit) (hu : Fresh b u) :
    ∀ r ∈ (innerE k b (hostEarly b) z u).support, Fresh b r.2 := by
  obtain ⟨⟨r, w⟩, ⟨⟨⟩, Tb⟩, Tf⟩ := u
  intro q hq
  rcases z with (y | f) | e
  · simp only [innerE, inner, lawWith_map, lawWith_answer, PMF.map_comp] at hq
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hq
    exact hu
  · obtain ⟨e1, e2⟩ := names_fun_step k b f r w Tb Tf q hq
    intro h hh
    rw [e2 h]
    exact hu h (e1 ▸ hh)
  · by_cases hw : w < b
    · have hn : Tb (.name ⟨w, hw⟩) = none := hu ⟨w, hw⟩ le_rfl
      simp only [innerE, inner, dif_pos hw, lawWith, Tool.Hyb.both, boxLaw, hostEarly, Tool.Hyb.tab, hn,
        Option.elim, PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, PMF.map_comp, Function.comp_def] at hq
      obtain ⟨n, -, hq⟩ := (PMF.mem_support_bind_iff ..).1 hq
      rw [update_of_ne (show (Keyed.Cell.base n (e.1, [encode e.2]) : KCell b) ≠ .name ⟨w, hw⟩ from fun c => by cases c)]
        at hq
      cases hc : Tb (.base n (e.1, [encode e.2])) <;> simp only [hc] at hq
      · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff, PMF.pure_map] at hq
        obtain ⟨_, ⟨v, -, rfl⟩, rfl⟩ := hq
        intro h hh
        have hw1 : w + 1 ≤ h.val := hh
        have hne : (Keyed.Cell.name h : KCell b) ≠ .name ⟨w, hw⟩ := fun c => by cases c; simp at hw1
        show update (update Tb (.name ⟨w, hw⟩) (some n)) (.base n (e.1, [encode e.2])) (some v) (.name h) = none
        rw [update_of_ne (fun c => by cases c), update_of_ne hne]
        exact hu h (show w ≤ h.val by omega)
      · simp only [PMF.mem_support_pure_iff, PMF.pure_map, PMF.pure_bind] at hq
        subst hq
        intro h hh
        have hw1 : w + 1 ≤ h.val := hh
        have hne : (Keyed.Cell.name h : KCell b) ≠ .name ⟨w, hw⟩ := fun c => by cases c; simp at hw1
        show update Tb (.name ⟨w, hw⟩) (some n) (.name h) = none
        rw [update_of_ne hne]
        exact hu h (show w ≤ h.val by omega)
    · rw [fallback_eq k b e r w Tb Tf hw] at hq
      obtain ⟨c, -, hq⟩ := (PMF.mem_support_bind_iff ..).1 hq
      obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hq
      obtain ⟨e1, e2⟩ := names_fun_step k b _ r w Tb Tf a ha
      intro h hh
      show a.2.2.1.2 (.name h) = none
      rw [e2 h]
      exact hu h (by simp at hh; omega)

def topDown {τ : Type} (s : Top G b τ) : Safe G × Low G := (s.1.1, s.1.2.1, mergeTab b s.2.1.2 s.2.2)
theorem top_early (x : SecretCall G) (s : Top G b Unit) (hs : Fresh b (s.1.2, s.2)) :
    (topLaw k b (hostEarly b) x s).map (fun r => (r.1, topDown b r.2)) = hostLaw k (fun x s => s.answer k true x) x (topDown b s) ∧
    ∀ r ∈ (topLaw k b (hostEarly b) x s).support, Fresh b (r.2.1.2, r.2.2) := by
  obtain ⟨⟨sS, r, w⟩, bx, Tf⟩ := s
  have L := lawWith_lump (hE := innerE k b (hostEarly b)) (hR := innerR k sealed) (inDown b) (Fresh b)
    (fun z u hu => inner_early k b z u hu) (fun z u hu => keep_early k b z u hu) (SafeS.answer k sS x) ((r, w), bx, Tf) hs
  have eT : topLaw k b (hostEarly b) x ((sS, r, w), bx, Tf) =
      (lawWith (innerE k b (hostEarly b)) (SafeS.answer k sS x) ((r, w), bx, Tf)).map fun q => (q.1.1, (q.1.2, q.2.1), q.2.2) := by
    simp only [topLaw, layer, lawWith_map, lawWith_serve, PMF.map_comp]
    rfl
  have eR : hostLaw k (fun x s => s.answer k true x) x (sS, inDown b ((r, w), bx, Tf)) =
      (lawWith (innerR k sealed) (SafeS.answer k sS x) (inDown b ((r, w), bx, Tf))).map fun q => (q.1.1, q.1.2, q.2) := by
    simp only [hostLaw]
    rw [← sealed_answer, lawWith_via]
    rfl
  refine ⟨?_, fun q hq => ?_⟩
  · show _ = hostLaw k _ x (sS, inDown b ((r, w), bx, Tf))
    rw [eT, eR, ← L.1, PMF.map_comp, PMF.map_comp]
    rfl
  · rw [eT] at hq
    obtain ⟨q', hq', rfl⟩ := (PMF.mem_support_map_iff ..).1 hq
    exact L.2 q' hq'

theorem early_eq' (C : Linking.Caller G) : (Keyed.early (may b) fun _ : Rest => unif Stream).chance ((layer k b).run C) =
    Game.chance ((safe k true).comp (kemGame k)) C := by
  rw [early_box, chance_box, safe_mk, chance_mk]
  refine congrArg ENNReal.toReal (congrArg _ (funext fun x => ?_))
  have lump := lawWith_lump (hE := topLaw k b (hostEarly b)) (hR := hostLaw k fun x s => s.answer k true x) (topDown b)
    (fun s => Fresh b (s.1.2, s.2)) (fun x s hs => (top_early k b x s hs).1) (fun x s hs => (top_early k b x s hs).2)
    (C (KemHyb.keysOf k x)) ((({ pk := KemHyb.keysOf k x } : Safe G), (x, []), 0), ((), fun _ => none), fun _ => none)
    (fun h _ => rfl)
  have e0 : topDown b ((({ pk := KemHyb.keysOf k x } : Safe G), (x, []), 0), ((), fun _ => none), fun _ => none) =
      (({ pk := KemHyb.keysOf k x } : Safe G), (x, []), fun _ => none) := by
    simp only [topDown, Prod.mk.injEq, true_and]
    funext f
    cases f <;> simp [mergeTab]
  rw [e0] at lump
  simp only [val]
  rw [← lump.1, Tool.Hyb.avg_map]

theorem lawWith_lump_count {Q σ τ β : Type} {R : Q → Type} {hE : (x : Q) → σ → PMF (R x × σ)} {hR : (x : Q) → τ → PMF (R x × τ)}
    (φ : σ → τ) (c : Q → Bool) (Inv : ℕ → σ → Prop)
    (step : ∀ x s m, Inv m s → (c x = true → 1 ≤ m) → (hE x s).map (fun r => (r.1, φ r.2)) = hR x (φ s))
    (keep : ∀ x s m, Inv m s → (c x = true → 1 ≤ m) → ∀ r ∈ (hE x s).support, Inv (m - (c x).toNat) r.2)
    (p : Prog Q R β) (m : ℕ) (hp : Law.Calls c p m) (s : σ) (hs : Inv m s) :
    (lawWith hE p s).map (fun r => (r.1, φ r.2)) = lawWith hR p (φ s) := by
  induction p generalizing s m with
  | ret a => exact PMF.pure_map _ _
  | draw q k ih => exact (PMF.map_bind ..).trans (pmf_bind_congr fun a ha => ih a m (hp a ha) s hs)
  | ask x k ih =>
    have h1 : c x = true → 1 ≤ m := fun hc => by have := hp.1; simp [hc] at this; omega
    show ((hE x s).bind fun r => lawWith hE (k r.1) r.2).map _ = (hR x (φ s)).bind fun r => lawWith hR (k r.1) r.2
    rw [PMF.map_bind, ← step x s m hs h1, PMF.bind_map]
    exact pmf_bind_congr fun r hr => ih r.1 _ (hp.2 r.1) r.2 (keep x s m hs h1 r hr)

def isReq : (KemCall G ⊕ Fun) ⊕ Rest → Bool | .inr _ => true | _ => false
theorem req_lift {β : Type} (p : Sf G β) : Law.Calls isReq (lift p) 0 := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact fun c _ => ih c
  | ask z f ih => exact ⟨le_rfl, fun r => ih r⟩
theorem req_next (s : Safe G) (n : ℕ) : Law.Calls isReq (SafeS.next s n) 1 := by
  refine Law.calls_map.2 ?_
  split
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact True.intro
theorem req_answer (s : Safe G) (x : SecretCall G) : Law.Calls isReq (SafeS.answer k s x) (if Linking.Sec.isOra x then 0 else 2) := by
  cases x
  all_goals first
    | exact Law.calls_mono (req_lift _) (Nat.zero_le _)
    | skip
  · exact Law.calls_map.2 ⟨by simp [Linking.Sec.isOra, isReq], fun _ => trivial⟩
  · exact Law.calls_mono (req_next s 64) (by simp [Linking.Sec.isOra])
  · exact Law.calls_map.2 (Law.calls_mono (req_next s 64) (by simp [Linking.Sec.isOra]))
  · exact calls_bind_le (req_next s 32) (fun p => Law.calls_mono (req_lift _) (Nat.zero_le _)) (by simp [Linking.Sec.isOra])
  · exact calls_bind_le (⟨le_rfl, fun _ => trivial⟩ : Law.Calls isReq (SafeS.source s) 1)
      (fun s' => calls_bind_le (req_next s' 64) (fun p => Law.calls_mono (req_lift _) (Nat.zero_le _)) (by simp [Linking.Sec.isOra]))
      (by simp [Linking.Sec.isOra])
end MoulinMajority.KemSeed
