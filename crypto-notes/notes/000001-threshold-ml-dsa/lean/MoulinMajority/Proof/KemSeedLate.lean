import MoulinMajority.Proof.KemSeedBlank
import MoulinMajority.Proof.KemSeedKeys
open Common.Hop Shared.Gauss
noncomputable section
namespace MoulinMajority.KemSeed
open Classical Function Shared.Games Common Shared.Gauss.Tool.Hyb
open Common (Layer Game Nothing)
open scoped ENNReal
variable {G : Setup} (k : Kit G) (b : ℕ)

section
variable {N H X : Type} (Y : X → Type) (mayG : H → X → Prop) [Fintype N] [Nonempty N]
def hostLateG : (x : Keyed.Call N mayG) → List (H × N) →
    Prog (Keyed.Cell N H X) (Keyed.Cell.Ans Y) (Keyed.Call.Reply Y mayG x × List (H × N))
  | .ask n x, s => match s.find? fun p => p.2 = n ∧ mayG p.1 x with
    | some p => .ask (.own p.1 x) fun y => .ret (y, s)
    | none => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.own h x) fun y => .ret (y, s)
  | .show h, s => match s.find? (·.1 = h) with
    | some p => .ret (p.2, s)
    | none => .draw (unif N) fun n => .ret (n, s ++ [(h, n)])
theorem late_boxG (ν : (x : X) → PMF (Y x)) :
    Keyed.late (N := N) mayG ν = Hop.box (Keyed.Cell.law (N := N) (H := H) ν) [] (hostLateG (N := N) Y mayG) fun _ => True := by
  unfold Keyed.late
  congr 1
end
abbrev hostLate := hostLateG (N := Common.Dig) (fun _ : Rest => Stream) (may b)
theorem late_box : Keyed.late (may b) (fun _ : Rest => unif Stream) = Hop.box (KLaw b) [] (hostLate b) fun _ => True :=
  late_boxG _ _ _

def FreshL (u : InE G b (List (Fin b × Common.Dig))) : Prop :=
  u.2.1.1 = [] ∧ ∀ h : Fin b, u.1.2 ≤ h.val → ∀ x, u.2.1.2 (.own h x) = none

theorem merge_own (h : Fin b) (x : Rest) (Tb : Tab (KAns b)) (Tf : Tab Fun.Ans) (v) :
    mergeTab b (update Tb (.own h x) v) Tf = mergeTab b Tb Tf := by
  funext f
  cases f with
  | g l y =>
    simp only [mergeTab]
    split
    · rw [update_of_ne (fun c => by cases c)]
    · rfl
  | hash y => rfl
  | prf key l y => rfl

theorem box_ask (n : Common.Dig) (x : Rest) (Tb : Tab (KAns b)) :
    boxLaw b (hostLate b) (.ask n x) ([], Tb) = (boxLaw b (hostEarly b) (.ask n x) ((), Tb)).map fun q => (q.1, [], q.2.2) := by
  simp only [boxLaw, hostLateG, hostEarly, List.find?_nil, lawWith, PMF.map_bind, PMF.pure_map]

theorem funCall_relabel (f : Fun) (Tb : Tab (KAns b)) (Tf : Tab Fun.Ans) :
    lawWith (Tool.Hyb.both (boxLaw b (hostLate b)) Fun.law) (funCall b f) (([], Tb), Tf) =
      (lawWith (Tool.Hyb.both (boxLaw b (hostEarly b)) Fun.law) (funCall b f) (((), Tb), Tf)).map
        fun q => (q.1, ([], q.2.1.2), q.2.2) := by
  have side : funCall b f = .ask (.inr f) .ret → lawWith (Tool.Hyb.both (boxLaw b (hostLate b)) Fun.law) (funCall b f) (([], Tb), Tf) =
      (lawWith (Tool.Hyb.both (boxLaw b (hostEarly b)) Fun.law) (funCall b f) (((), Tb), Tf)).map
        fun q => (q.1, ([], q.2.1.2), q.2.2) := by
    intro e
    rw [e]
    simp only [lawWith, Tool.Hyb.both, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
  cases f with
  | g l y =>
    by_cases h : Named y
    · simp only [funCall, dif_pos h, lawWith, Tool.Hyb.both, box_ask, PMF.map_bind, PMF.bind_map, PMF.pure_map,
        Function.comp_def, PMF.map_comp]
    · exact side (by simp only [funCall, dif_neg h])
  | hash y => exact side rfl
  | prf key l y => exact side rfl

theorem fun_relabel (f : Fun) (r : KemState G) (w : ℕ) (Tb : Tab (KAns b)) (Tf : Tab Fun.Ans) :
    innerE k b (hostLate b) (.inl (.inr f)) ((r, w), ([], Tb), Tf) =
      (innerE k b (hostEarly b) (.inl (.inr f)) ((r, w), ((), Tb), Tf)).map fun q => (q.1, q.2.1, ([], q.2.2.1.2), q.2.2.2) := by
  simp only [innerE, inner, lawWith_map, funCall_relabel, PMF.map_comp]
  rfl

theorem fun_late (f : Fun) (r : KemState G) (w : ℕ) (Tb : Tab (KAns b)) (Tf : Tab Fun.Ans) :
    (innerE k b (hostLate b) (.inl (.inr f)) ((r, w), ([], Tb), Tf)).map (fun q => (q.1, inDown b q.2)) =
      innerR k (fun _ => sample (unif Stream)) (.inl (.inr f)) (inDown b ((r, w), (([] : List (Fin b × Common.Dig)), Tb), Tf)) := by
  rw [fun_relabel, PMF.map_comp]
  exact fun_early k b f r w Tb Tf

theorem req_late (e : Rest) (r : KemState G) (w : ℕ) (hw : w < b) (Tb : Tab (KAns b)) (Tf : Tab Fun.Ans)
    (hn : Tb (.own ⟨w, hw⟩ (e.1, [encode e.2])) = none) :
    (innerE k b (hostLate b) (.inr e) ((r, w), (([] : List (Fin b × Common.Dig)), Tb), Tf)).map (fun q => (q.1, inDown b q.2)) =
      innerR k (fun _ => sample (unif Stream)) (.inr e) (inDown b ((r, w), (([] : List (Fin b × Common.Dig)), Tb), Tf)) := by
  simp only [innerE, innerR, inner, route, dif_pos hw, lawWith, Tool.Hyb.both, boxLaw, hostLateG, Tool.Hyb.tab,
    inDown, hn, Option.elim, sample, PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def, PMF.pure_map, merge_own]
  rfl

theorem ring_late (y : KemCall G) (u : InE G b (List (Fin b × Common.Dig))) :
    (innerE k b (hostLate b) (.inl (.inl y)) u).map (fun q => (q.1, inDown b q.2)) =
      innerR k (fun _ => sample (unif Stream)) (.inl (.inl y)) (inDown b u) := by
  obtain ⟨⟨r, w⟩, ⟨L, Tb⟩, Tf⟩ := u
  simp only [innerE, innerR, inner, route, lawWith_map, lawWith_answer, PMF.map_comp, lawWith, Prod.mk.eta,
    PMF.bind_pure, Tool.Hyb.both, inDown]
  rfl

theorem own_funCall_early (f : Fun) (Tb : Tab (KAns b)) (Tf : Tab Fun.Ans) :
    ∀ q ∈ (lawWith (Tool.Hyb.both (boxLaw b (hostEarly b)) Fun.law) (funCall b f) (((), Tb), Tf)).support,
      ∀ h : Fin b, ∀ x, q.2.1.2 (.own h x) = Tb (.own h x) := by
  intro q hq h x'
  have side : funCall b f = .ask (.inr f) .ret → q.2.1.2 (.own h x') = Tb (.own h x') := by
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
        show update Tb (.base hN.choose (l, [hN.choose_spec.choose])) (some v) (.own h x') = Tb (.own h x')
        exact update_of_ne (fun c => by cases c) _ _
      · simp only [PMF.pure_bind, PMF.pure_map, PMF.mem_support_pure_iff] at hq
        rw [hq]
    · exact side (by simp only [funCall, dif_neg hN])
  | hash y => exact side rfl
  | prf key l y => exact side rfl

theorem own_funCall (f : Fun) (Tb : Tab (KAns b)) (Tf : Tab Fun.Ans) :
    ∀ q ∈ (lawWith (Tool.Hyb.both (boxLaw b (hostLate b)) Fun.law) (funCall b f) ((([] : List (Fin b × Common.Dig)), Tb), Tf)).support,
      q.2.1.1 = [] ∧ ∀ h : Fin b, ∀ x, q.2.1.2 (.own h x) = Tb (.own h x) := by
  intro q hq
  rw [funCall_relabel] at hq
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hq
  exact ⟨rfl, fun h x => own_funCall_early b f Tb Tf a ha h x⟩

theorem keep_late {B : ℕ} (hB : B ≤ b) (z : (KemCall G ⊕ Fun) ⊕ Rest) (u : InE G b (List (Fin b × Common.Dig))) (m : ℕ)
    (hu : FreshL b u ∧ u.1.2 + m ≤ B) (hm : isReq z = true → 1 ≤ m) : ∀ r ∈ (innerE k b (hostLate b) z u).support,
      FreshL b r.2 ∧ r.2.1.2 + (m - (isReq z).toNat) ≤ B := by
  obtain ⟨⟨r, w⟩, ⟨L, Tb⟩, Tf⟩ := u
  obtain ⟨⟨hL, hT⟩, hc⟩ := hu
  dsimp only at hL hT hc
  subst hL
  intro q hq
  rcases z with (y | f) | e
  · simp only [innerE, inner, lawWith_map, lawWith_answer, PMF.map_comp] at hq
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hq
    exact ⟨⟨rfl, hT⟩, by simpa [isReq] using hc⟩
  · simp only [innerE, inner, lawWith_map, PMF.map_comp] at hq
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hq
    obtain ⟨e1, e2⟩ := own_funCall b f Tb Tf a ha
    refine ⟨⟨e1, fun h hh x => ?_⟩, by simpa [isReq] using hc⟩
    show a.2.1.2 (.own h x) = none
    rw [e2 h x]
    exact hT h hh x
  · have hw : w < b := by have := hm rfl; omega
    have hn : Tb (.own ⟨w, hw⟩ (e.1, [encode e.2])) = none := hT ⟨w, hw⟩ le_rfl _
    simp only [innerE, inner, dif_pos hw, lawWith, Tool.Hyb.both, boxLaw, hostLateG, Tool.Hyb.tab, hn,
      Option.elim, PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
      PMF.pure_map] at hq
    obtain ⟨v, -, hq⟩ := (PMF.mem_support_bind_iff ..).1 hq
    rw [PMF.mem_support_pure_iff] at hq
    subst hq
    refine ⟨⟨rfl, fun h hh x => ?_⟩, ?_⟩
    · have hne : (Keyed.Cell.own h x : KCell b) ≠ .own ⟨w, hw⟩ (e.1, [encode e.2]) := fun c => by
        cases c; simp at hh
      show update Tb (.own ⟨w, hw⟩ (e.1, [encode e.2])) (some v) (.own h x) = none
      rw [update_of_ne hne]
      exact hT h (by simp at hh; omega) x
    · have := hm rfl
      simp [isReq]
      omega

theorem inner_late {B : ℕ} (hB : B ≤ b) (z : (KemCall G ⊕ Fun) ⊕ Rest) (u : InE G b (List (Fin b × Common.Dig))) (m : ℕ)
    (hu : FreshL b u ∧ u.1.2 + m ≤ B) (hm : isReq z = true → 1 ≤ m) :
    (innerE k b (hostLate b) z u).map (fun q => (q.1, inDown b q.2)) = innerR k (fun _ => sample (unif Stream)) z (inDown b u) := by
  obtain ⟨⟨r, w⟩, ⟨L, Tb⟩, Tf⟩ := u
  obtain ⟨⟨hL, hT⟩, hc⟩ := hu
  dsimp only at hL hT hc
  subst hL
  rcases z with (y | f) | e
  · exact ring_late k b y _
  · exact fun_late k b f r w Tb Tf
  · have hw : w < b := by have := hm rfl; omega
    exact req_late k b e r w hw Tb Tf (hT ⟨w, hw⟩ le_rfl _)

theorem lawWith_keep_count {Q σ β : Type} {R : Q → Type} {hE : (x : Q) → σ → PMF (R x × σ)} (c : Q → Bool) (Inv : ℕ → σ → Prop)
    (keep : ∀ x s m, Inv m s → (c x = true → 1 ≤ m) → ∀ r ∈ (hE x s).support, Inv (m - (c x).toNat) r.2)
    (p : Prog Q R β) (m : ℕ) (hp : Law.Calls c p m) (s : σ) (hs : Inv m s) : ∀ r ∈ (lawWith hE p s).support, ∃ m', Inv m' r.2 := by
  induction p generalizing s m with
  | ret a =>
    intro r hr
    rw [lawWith, PMF.mem_support_pure_iff] at hr
    exact ⟨m, hr ▸ hs⟩
  | draw q f ih =>
    intro r hr
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih a m (hp a ha) s hs r hr
  | ask x f ih =>
    intro r hr
    have h1 : c x = true → 1 ≤ m := fun hc => by have := hp.1; simp [hc] at this; omega
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih a.1 _ (hp.2 a.1) a.2 (keep x s m hs h1 a ha) r hr

theorem top_late (x : SecretCall G) (s : Top G b (List (Fin b × Common.Dig))) (mt : ℕ)
    (hs : FreshL b (s.1.2, s.2) ∧ s.1.2.2 + 2 * mt ≤ b) (hm : (!Linking.Sec.isOra x) = true → 1 ≤ mt) :
    (topLaw k b (hostLate b) x s).map (fun r => (r.1, topDown b r.2)) = hostLaw k (hostB k) x (topDown b s) ∧
    ∀ r ∈ (topLaw k b (hostLate b) x s).support,
      FreshL b (r.2.1.2, r.2.2) ∧ r.2.1.2.2 + 2 * (mt - (!Linking.Sec.isOra x).toNat) ≤ b := by
  obtain ⟨⟨sS, r, w⟩, bx, Tf⟩ := s
  obtain ⟨hF, hc⟩ := hs
  dsimp only at hF hc
  have hB : w + (if Linking.Sec.isOra x then 0 else 2) ≤ b := by
    cases ho : Linking.Sec.isOra x
    · have := hm (by simp [ho]); simp only [Bool.false_eq_true, if_false]; omega
    · simp only [if_true]; omega
  have L := lawWith_lump_count (hE := innerE k b (hostLate b)) (hR := innerR k fun _ => sample (unif Stream)) (inDown b) isReq
    (fun m u => FreshL b u ∧ u.1.2 + m ≤ w + (if Linking.Sec.isOra x then 0 else 2))
    (fun z u m hu hm => inner_late k b hB z u m hu hm) (fun z u m hu hm => keep_late k b hB z u m hu hm)
    (SafeS.answer k sS x) _ (req_answer k sS x) ((r, w), bx, Tf) ⟨hF, le_rfl⟩
  have K := lawWith_keep_count isReq (fun m u => FreshL b u ∧ u.1.2 + m ≤ w + (if Linking.Sec.isOra x then 0 else 2))
    (fun z u m hu hm => keep_late k b hB z u m hu hm) (SafeS.answer k sS x) _ (req_answer k sS x) ((r, w), bx, Tf) ⟨hF, le_rfl⟩
  have eT : topLaw k b (hostLate b) x ((sS, r, w), bx, Tf) =
      (lawWith (innerE k b (hostLate b)) (SafeS.answer k sS x) ((r, w), bx, Tf)).map fun q => (q.1.1, (q.1.2, q.2.1), q.2.2) := by
    simp only [topLaw, layer, lawWith_map, lawWith_serve, PMF.map_comp]
    rfl
  have eR : hostLaw k (hostB k) x (sS, inDown b ((r, w), bx, Tf)) =
      (lawWith (innerR k fun _ => sample (unif Stream)) (SafeS.answer k sS x) (inDown b ((r, w), bx, Tf))).map
        fun q => (q.1.1, q.1.2, q.2) := by
    simp only [hostLaw, hostB]
    rw [lawWith_via]
    rfl
  refine ⟨?_, fun q hq => ?_⟩
  · show _ = hostLaw k (hostB k) x (sS, inDown b ((r, w), bx, Tf))
    rw [eT, eR, ← L, PMF.map_comp, PMF.map_comp]
    rfl
  · rw [eT] at hq
    obtain ⟨q', hq', rfl⟩ := (PMF.mem_support_map_iff ..).1 hq
    obtain ⟨m', hF', hc'⟩ := K q' hq'
    refine ⟨hF', ?_⟩
    show q'.2.1.2 + _ ≤ b
    cases ho : Linking.Sec.isOra x
    · have := hm (by simp [ho]); simp only [ho, if_false, Bool.false_eq_true] at hc'; simp only [Bool.not_false, Bool.toNat_true]; omega
    · simp only [ho, if_true] at hc'; simp only [Bool.not_true, Bool.toNat_false]; omega

theorem late_eq' (C : Linking.Caller G) {N : ℕ} (hN : Sends Linking.Sec.isOra C N) (hb : 2 * N ≤ b) :
    (Keyed.late (may b) fun _ : Rest => unif Stream).chance ((layer k b).run C) =
      Game.chance ((safeB k).comp (kemGame k)) C := by
  rw [late_box, chance_box, safeB_mk, chance_mk]
  refine congrArg ENNReal.toReal (congrArg _ (funext fun x => ?_))
  have lump := lawWith_lump_count (hE := topLaw k b (hostLate b)) (hR := hostLaw k (hostB k)) (topDown b)
    (fun x => !Linking.Sec.isOra x) (fun mt s => FreshL b (s.1.2, s.2) ∧ s.1.2.2 + 2 * mt ≤ b)
    (fun x s mt hs hm => (top_late k b x s mt hs hm).1) (fun x s mt hs hm => (top_late k b x s mt hs hm).2)
    (C (KemHyb.keysOf k x)) N (hN _)
    ((({ pk := KemHyb.keysOf k x } : Safe G), (x, []), 0), (([] : List (Fin b × Common.Dig)), fun _ => none), fun _ => none)
    ⟨⟨rfl, fun _ _ _ => rfl⟩, by simpa using hb⟩
  have e0 : topDown b ((({ pk := KemHyb.keysOf k x } : Safe G), (x, []), 0), (([] : List (Fin b × Common.Dig)), fun _ => none),
      fun _ => none) = (({ pk := KemHyb.keysOf k x } : Safe G), (x, []), fun _ => none) := by
    simp only [topDown, Prod.mk.injEq, true_and]
    funext f
    cases f <;> simp [mergeTab]
  rw [e0] at lump
  simp only [val]
  show _ = avg (lawWith (hostLaw k (hostB k)) _ _) _
  rw [← lump, Tool.Hyb.avg_map]
end MoulinMajority.KemSeed
