import Ml87.Nilas.Proof.LeakLink
import Ml87.Nilas.Proof.LeakTop
import Ml87.Nilas.Proof.UAll
-- A copy of `Nilas.Proof.LeakWhole` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # One move through `gather`, its counts, and Theorem B when runs leak -/
noncomputable section
namespace Nilas.Leak
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Split Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {α : Type}

section Moves
variable (γ : (x : Point I.PK P.b) → x.Ans) (a : Rho × Mat) {K : List (I.PK × I.SK)} {g : Seen P I} {s : Taken P I} {t : State P I}
/-- The list of keys on which a party's move is played. -/
abbrev keysOf (s : Taken P I) (p : ℕ) : List (I.PK × I.SK) := ((s.known p).map (List.replicate (p + 1))).getD []
theorem keysOf_get {p : ℕ} : (keysOf s p)[p]? = s.known p := by
  unfold keysOf; cases s.known p <;> simp
theorem signs_keysOf {p : ℕ} (e : s.known p = K[p]?) : signs γ (keysOf s p) p = signs γ K p := by
  funext m; simp only [signs, signing, keysOf_get, e]
theorem mean_asParty (p : ℕ) (x : Move P I) (s : Taken P I) (t : State P I) (F : x.Reply × Taken P I × State P I → ℝ≥0∞) :
    mean ((lawWith (answers γ a K) (asParty P I a p x s) t).map fun r => (r.1.1, r.1.2, r.2)) F =
      mean (answers γ a (keysOf s p) x { s.g with keys := keysOf s p }) fun r => F (r.1, { s with g := r.2 }, t) := by
  rw [asParty, lawWith_map, law_onKept, mean_map, mean_map, mean_map]
def through (K : List (I.PK × I.SK)) (x : Call P I) (u : Taken P I × State P I) : PMF (Reply P I x × Taken P I × State P I) :=
  (lawWith (answers γ a K) (pass P I (K.map (·.1)) a x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
theorem step_request {β : Type} {ans : ℕ → List (I.PK × I.SK) → State P I → PMF (β × State P I)} (o : OnRuns γ ans)
    (h : Link K g s t) (ℓ : ℕ) {here : ℕ → Below P I (β × Taken P I)} {there : ℕ → Below P I β}
    (e1 : ∀ p F, mean ((lawWith (answers γ a K) (here p) t).map fun r => (r.1.1, r.1.2, r.2)) F =
      mean (ans ℓ (keysOf s p) { s.g with keys := keysOf s p }) fun r => F (r.1, { s with g := r.2 }, t))
    (e2 : ∀ b, lawWith (answers γ a K) (there b) t = ans b K t) {F : β × Seen P I → ℝ≥0∞} {F' : β × Taken P I × State P I → ℝ≥0∞}
    (H : ∀ r g' u, Link K g' u.1 u.2 → F (r, g') ≤ F' (r, u)) : mean ((ans ℓ K g.1).map fun r => (r.1, r.2, g.2)) F ≤
      mean ((lawWith (answers γ a K) (request P I ℓ s here there) t).map fun r => (r.1.1, r.1.2, r.2)) F' := by
  obtain ⟨no, act, h1, h2, h3, h4⟩ := o
  have keep (sg r) : ∀ y ∈ (act sg r).support, y.2.1.p = r.p := fun y hy => by
    have := h4 sg r.p r
    rw [show renumber r.p r = r from rfl] at this
    rw [this] at hy
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    rfl
  unfold request
  cases eg : g.1.runs ℓ with
  | none =>
    have out : s.made.length ≤ (s.made.map (·.1)).idxOf ℓ := by
      rw [List.idxOf_eq_length_iff.2, List.length_map]
      intro m
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 m
      obtain ⟨b, hb⟩ := List.getElem?_of_mem hz
      obtain ⟨y, ey, -⟩ := (h.made b z.1 z.2 hb).2
      rw [eg] at ey; cases ey
    simp only [h.absent ℓ eg, lawWith_map, e2, h1 ℓ K _ eg, h1 _ K _ (h.beyond _ out), PMF.pure_map, mean_pure]
    exact H _ g (s, t) h
  | some r =>
    cases kn : s.known r.p with
    | none =>
      obtain ⟨k1, b, k2, k3⟩ := h.there ℓ r eg kn
      simp only [k1, lawWith_map, e2, h.index k2, h3 ℓ K _ r eg (h.free _ kn).2, h3 b K _ r k3 (h.free _ kn).1, mean_map]
      exact mean_mono _ fun y hy => H _ _ (s, _) (h.step_there eg kn k2 (keep _ _ y hy) _)
    | some k =>
      have nk : s.known r.p ≠ none := by simp [kn]
      have es := h.here ℓ r eg nk
      simp only [es]
      rw [e1]
      by_cases c : r.p ∈ g.1.corrupt
      · rw [h2 ℓ K _ r eg c, h2 ℓ _ { s.g with keys := keysOf s r.p } r es (h.corrupt ▸ c), PMF.pure_map]
        exact pure_le (H _ g (_, t) (h.rekey _))
      · rw [h3 ℓ K _ r eg c, h3 ℓ _ { s.g with keys := keysOf s r.p } r es (h.corrupt ▸ c),
          signs_keysOf γ (kn.trans (h.known _ k kn).1.symm)]
        simp only [mean_map]
        refine mean_mono _ fun y hy => H _ _ (_, t) ?_
        have := h.put_here (keysOf s r.p) nk (keep _ _ y hy) (h.numbered ℓ r eg) le_rfl
          (fun z e => by rw [eg] at e; cases e; rfl) (y.2.2.map (r.p, ·)) (y.2.2.map (r.p, ·) ++ s.g.log)
        rw [← h.next] at this
        simpa only [stepped, h.next] using this
theorem through_offer {p L i} (kn : s.known p = none) (F : Except Abort (Dig × Vec 8 Fq) × Taken P I × State P I → ℝ≥0∞) :
    mean (through γ a K (.inl (.offer p L i)) (s, t)) F = mean (answers γ a K (.offer p L i) t) fun r => match r.1 with
      | .ok y => F (.ok y, { s with g := { s.g with next := s.g.next + 1 }, made := s.made ++ [(s.g.next, p)] }, r.2)
      | .error e => F (.error e, s, r.2) := by
  refine (congrArg (fun d => mean (PMF.map _ (lawWith _ d t)) F) (if_neg (by simp [kn]))).trans ((mean_map ..).trans
    ((congrArg (mean · _) (lawWith_call_seq ..)).trans ((mean_bind ..).trans (congrArg _ (funext fun r => ?_)))))
  obtain ⟨e | y, t'⟩ := r <;> exact mean_pure ..
theorem answers_other (K) (g : State P I) (p ctx M) : answers γ a K (.other p ctx M) g =
    (if (g.keys[p]?).isSome ∧ p ∉ g.corrupt ∧ ctx.length ≤ 255 ∧ ¬ Reserved P.T ctx M then signs γ K p (formatted ctx M)
      else .pure none).map (·, g) := by
  simp only [answers, Nilas.host]
  cases g.keys[p]? with
  | none => simp only [Option.isSome_none, Bool.false_eq_true, false_and, if_false, PMF.pure_map]; rfl
  | some k =>
    simp only [Option.isSome_some, true_and]
    split_ifs
    · simp only [Common.via_map, Split.fixed_map, signBy, Common.via_call, signs]
    · rw [PMF.pure_map]; rfl
theorem step_leak (ℓ : ℕ) (F : Reply P I (.inr ℓ) × Seen P I → ℝ≥0∞) (F' : Reply P I (.inr ℓ) × Taken P I × State P I → ℝ≥0∞)
    (h : Link K g s t) (H : ∀ r g' u, Link K g' u.1 u.2 → F (r, g') ≤ F' (r, u)) :
    mean (above γ a K (.inr ℓ) g) F ≤ mean (through γ a K (.inr ℓ) (s, t)) F' := by
  have wider (m) (hm : m ∈ g.2) : m ∈ if (g.1.runs ℓ).isSome then ℓ :: g.2 else g.2 := by
    split_ifs
    · exact List.mem_cons_of_mem _ hm
    · exact hm
  simp only [above, through, host, pass, Common.via_pure, Split.fixed_pure, mean_pure]
  cases e : s.made.lookup ℓ with
  | none =>
    have es : s.g.runs ℓ = g.1.runs ℓ := by
      cases eg : g.1.runs ℓ with
      | none => exact h.absent ℓ eg
      | some r =>
        refine h.here ℓ r eg fun kn => ?_
        obtain ⟨-, b, k2, -⟩ := h.there ℓ r eg kn
        simpa using List.lookup_eq_none_iff.1 e _ (List.mem_of_getElem? k2)
    simp only [lawWith_pure, PMF.pure_map, mean_pure, es]
    exact H _ _ (s, t) ⟨h.keys, h.below, h.corrupt, h.next, h.count, fun q k d => ⟨(h.known q k d).1, (h.known q k d).2.imp_right
      fun ⟨j, hj, r⟩ => ⟨j, wider j hj, r⟩⟩, h.free, h.numbered, h.here, h.there, h.absent, h.made, h.once, h.beyond, h.log,
      h.exists⟩
  | some p =>
    obtain ⟨l₁, l₂, el, -⟩ := List.lookup_eq_some_iff.1 e
    obtain ⟨b, hb⟩ := List.getElem?_of_mem (show (ℓ, p) ∈ s.made by simp [el])
    obtain ⟨⟨r₀, e0, p0⟩, r, eg, hp⟩ := h.made b ℓ p hb
    obtain ⟨s', t', law, c1, -, kn, lk⟩ := law_takeParty γ a h p
    have l := lk g.1.corrupt _ (fun _ m => m) (fun _ m => .inl m) wider fun _ => .inr ⟨ℓ, by simp [eg], r, eg, hp⟩
    have l' : Link K (g.1, if (g.1.runs ℓ).isSome then ℓ :: g.2 else g.2) s' t' := by
      have e' : ({ s' with g := { s'.g with corrupt := g.1.corrupt } } : Taken P I) = s' := by rw [← c1]
      exact e' ▸ l
    have es : s'.g.runs ℓ = g.1.runs ℓ := eg ▸ l'.here ℓ r eg (by rw [hp, kn]; exact hp ▸ h.exists ℓ r eg)
    simp only [lawWith_map, law, PMF.pure_map, mean_pure, es]
    exact H _ _ (s', t') l'
theorem step_other (p ctx M) (F : Reply P I (.inl (.other p ctx M)) × Seen P I → ℝ≥0∞) (F' : Reply P I (.inl (.other p ctx M)) × Taken P I × State P I → ℝ≥0∞)
    (h : Link K g s t) (H : ∀ r g' u, Link K g' u.1 u.2 → F (r, g') ≤ F' (r, u)) :
    mean (above γ a K (.inl (.other p ctx M)) g) F ≤ mean (through γ a K (.inl (.other p ctx M)) (s, t)) F' := by
  rw [above_inl]
  cases kn : s.known p with
  | none =>
    refine le_trans ?_ (congrArg (fun d => mean (PMF.map (fun r => (r.1.1, r.1.2, r.2)) (lawWith (answers γ a K) d t)) F')
      (if_neg (by simp [kn]) : pass P I (K.map (·.1)) a (.inl (.other p ctx M)) s = (·, s) <$> call (Move.other p ctx M))).ge
    rw [lawWith_map, lawWith_call, answers_other, answers_other]
    simp only [mean_map, h.keys, h.below, (h.free p kn).1, (h.free p kn).2]
    exact mean_mono _ fun y _ => H _ g (s, t) h
  | some k =>
    have e := kn.trans (h.known p k kn).1.symm
    refine le_trans ?_ ((congrArg (fun d => mean (PMF.map (fun r => (r.1.1, r.1.2, r.2)) (lawWith (answers γ a K) d t)) F')
      (if_pos (by simp [kn]) : pass P I (K.map (·.1)) a (.inl (.other p ctx M)) s = asParty P I a p (.other p ctx M) s)).trans
        (mean_asParty γ a p (.other p ctx M) s t F')).ge
    rw [answers_other, answers_other, signs_keysOf γ e]
    simp only [mean_map, h.keys, keysOf_get, e, h.corrupt]
    exact mean_mono _ fun y _ => H _ g (_, t) (by simpa only [h.corrupt] using h.rekey (keysOf s p))
theorem step_corrupt (p : ℕ) (F : Reply P I (.inl (.corrupt p)) × Seen P I → ℝ≥0∞) (F' : Reply P I (.inl (.corrupt p)) × Taken P I × State P I → ℝ≥0∞)
    (h : Link K g s t) (H : ∀ r g' u, Link K g' u.1 u.2 → F (r, g') ≤ F' (r, u)) :
    mean (above γ a K (.inl (.corrupt p)) g) F ≤ mean (through γ a K (.inl (.corrupt p)) (s, t)) F' := by
  rw [above_inl]
  obtain ⟨s', t', law, c1, c2, kn, lk⟩ := law_takeParty γ a h p
  have e0 : lawWith (answers γ a K) (takeParty P I (K.map (·.1)) p s >>= asParty P I a p (.corrupt p)) t =
      lawWith (answers γ a K) (asParty P I a p (.corrupt p) s') t' := by rw [lawWith_seq, law, PMF.pure_bind]
  refine le_trans ?_ ((congrArg (fun d => mean (PMF.map (fun r => (r.1.1, r.1.2, r.2)) d) F') e0).trans
    (mean_asParty γ a p (.corrupt p) s' t' F')).ge
  rw [mean_map]
  cases e : K[p]? with
  | none =>
    rw [answers_nobody γ a _ (h.keys ▸ e), answers_nobody γ a _ (keysOf_get.trans (kn.trans e)), mean_pure, mean_pure]
    have l := (lk g.1.corrupt g.2 (fun _ m => m) (fun _ m => .inl m) (fun _ m => m) fun d => (d e).elim).rekey (keysOf s' p)
    refine H _ g (_, t') ?_
    show Link K g { s' with g := { s'.g with keys := keysOf s' p, corrupt := s'.g.corrupt } } t'
    rw [c1]; exact l
  | some k =>
    rw [answers_corrupt γ a _ (h.keys ▸ e), answers_corrupt γ a _ (keysOf_get.trans (kn.trans e)), mean_pure, mean_pure]
    have l := (lk (p :: g.1.corrupt) g.2 (fun _ m => List.mem_cons_of_mem _ m)
      (fun q m => (List.mem_cons.1 m).symm.imp_right fun d => ⟨d, by simp [e]⟩) (fun _ m => m)
      fun _ => .inl List.mem_cons_self).rekey (keysOf s' p)
    have same (ℓ : ℕ) : (s'.g.runs ℓ).filter (·.p = p) = (g.1.runs ℓ).filter (·.p = p) := by
      cases eg : g.1.runs ℓ with
      | none => rw [show s'.g.runs ℓ = none from l.absent ℓ eg]
      | some r =>
        by_cases c : s'.known r.p = none
        · have ne : r.p ≠ p := fun d => by rw [d, kn, e] at c; cases c
          rw [show s'.g.runs ℓ = none from (l.there ℓ r eg c).1]; simp [Option.filter, ne]
        · rw [show s'.g.runs ℓ = some r from l.here ℓ r eg c]
    have e2 := congrArg List.range c2
    simp only [same, c1, e2]
    exact H _ _ (_, t') l
theorem step_offer (p L i) (F : Reply P I (.inl (.offer p L i)) × Seen P I → ℝ≥0∞) (F' : Reply P I (.inl (.offer p L i)) × Taken P I × State P I → ℝ≥0∞)
    (h : Link K g s t) (H : ∀ r g' u, Link K g' u.1 u.2 → F (r, g') ≤ F' (r, u)) :
    mean (above γ a K (.inl (.offer p L i)) g) F ≤ mean (through γ a K (.inl (.offer p L i)) (s, t)) F' := by
  rw [above_inl]
  rw [mean_map]
  cases kn : s.known p with
  | none =>
    refine le_trans ?_ (through_offer γ a kn F').ge
    by_cases d : ∃ k, K[p]? = some k ∧ L.Ok ∧ L.t = P.T ∧ L.key i = some k.1
    · obtain ⟨k, e, d⟩ := d
      refine (answers_offer γ a K p (h.keys ▸ e) ⟨(h.free p kn).2, d⟩ _).trans_le (le_trans ?_
        (answers_offer γ a K p (h.below ▸ e) ⟨(h.free p kn).1, d⟩ _).ge)
      exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun y _ => H _ _ (_, _)
        (h.offer_there (r := renumber p y.1) rfl kn (by simp [e]))
    · rw [answers_refused γ a K fun k e d' => d ⟨k, h.keys ▸ e, d'.2⟩, answers_refused γ a K fun k e d' => d ⟨k, h.below ▸ e, d'.2⟩]
      exact pure_le (H _ g (s, t) h)
  | some k =>
    have e := (h.known p k kn).1
    refine le_trans ?_ ((congrArg (fun d => mean (PMF.map (fun r => (r.1.1, r.1.2, r.2)) (lawWith (answers γ a K) d t)) F')
      (if_pos (by simp [kn]) : pass P I (K.map (·.1)) a (.inl (.offer p L i)) s = asParty P I a p (.offer p L i) s)).trans
        (mean_asParty γ a p (.offer p L i) s t F')).ge
    have e' : ({ s.g with keys := keysOf s p } : State P I).keys[p]? = some k := keysOf_get.trans kn
    by_cases d : p ∉ g.1.corrupt ∧ L.Ok ∧ L.t = P.T ∧ L.key i = some k.1
    · refine (answers_offer γ a K p (h.keys ▸ e) d _).trans_le (le_trans ?_
        (answers_offer γ a _ p e' ⟨h.corrupt ▸ d.1, d.2⟩ _).ge)
      refine mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun y _ => H _ _ (_, t) ?_
      have := h.put_here (r' := renumber p y.1) (keysOf s p) (by simp [kn]) rfl (Nat.lt_succ_self g.1.next) (Nat.le_succ _)
        (fun z ez => absurd (h.numbered _ z ez) (lt_irrefl _)) [] s.g.log
      simpa only [h.next, List.nil_append] using this
    · rw [answers_refused γ a K fun k' ek d' => d (Option.some.inj ((h.keys ▸ ek).symm.trans e) ▸ d'),
        answers_refused γ a _ fun k' ek d' => d (Option.some.inj (ek.symm.trans e') ▸ h.corrupt ▸ d')]
      exact pure_le (H _ g (_, t) (h.rekey _))
theorem step_through (x : Call P I) (g : Seen P I) (u : Taken P I × State P I) (F : Reply P I x × Seen P I → ℝ≥0∞)
    (F' : Reply P I x × Taken P I × State P I → ℝ≥0∞) (h : Link K g u.1 u.2)
    (H : ∀ r g' u, Link K g' u.1 u.2 → F (r, g') ≤ F' (r, u)) : mean (above γ a K x g) F ≤ mean (through γ a K x u) F' := by
  obtain ⟨s, t⟩ := u
  dsimp only at h
  rcases x with x | ℓ
  swap
  · exact step_leak γ a ℓ F F' h H
  cases x with
  | other p ctx M => exact step_other γ a p ctx M F F' h H
  | corrupt p => exact step_corrupt γ a p F F' h H
  | offer p L i => exact step_offer γ a p L i F F' h H
  | point x =>
    rw [above_inl]
    simp only [through, pass, lawWith_map, lawWith_call, mean_map]
    exact pure_le (H _ g (s, t) h)
  | «open» ℓ S ds salt sum τ =>
    rw [above_inl]
    exact step_request γ a (onRuns_open γ a S ds salt sum τ) h ℓ (fun p => mean_asParty γ a p (.open ℓ S ds salt sum τ) s t)
      (there := fun b => call (Move.open b S ds salt sum τ))
      (fun b => lawWith_call (answers γ a K) (Move.open b S ds salt sum τ) t) H
  | commit ℓ =>
    rw [above_inl]
    exact step_request γ a (onRuns_commit γ a) h ℓ (fun p => mean_asParty γ a p (.commit ℓ) s t)
      (there := fun b => call (Move.commit b))
      (fun b => lawWith_call (answers γ a K) (Move.commit b) t) H
  | finish ℓ ops =>
    rw [above_inl]
    exact step_request γ a (onRuns_finish γ a ops) h ℓ (fun p => mean_asParty γ a p (.finish ℓ ops) s t)
      (there := fun b => call (Move.finish b ops))
      (fun b => lawWith_call (answers γ a K) (Move.finish b ops) t) H
  | reveal ℓ k salt ds sum ctx M =>
    rw [above_inl]
    exact step_request γ a (onRuns_reveal γ a k salt ds sum ctx M) h ℓ
      (fun p => mean_asParty γ a p (.reveal ℓ k salt ds sum ctx M) s t)
      (there := fun b => call (Move.reveal b k salt ds sum ctx M))
      (fun b => lawWith_call (answers γ a K) (Move.reveal b k salt ds sum ctx M) t) H
  | answer ℓ k ops =>
    rw [above_inl]
    exact step_request γ a (onRuns_answer γ a k ops) h ℓ (fun p => mean_asParty γ a p (.answer ℓ k ops) s t)
      (there := fun b => call (Move.answer b k ops))
      (fun b => lawWith_call (answers γ a K) (Move.answer b k ops) t) H
theorem link_last {out : Output I} (h : Link K g s t) :
    fixed γ (wins P I a out (touched g)) True ≤ fixed γ (wins P I a out t) True := by
  rw [fixed_jwins, fixed_jwins]
  have e : vouchTests γ (touched g) a out = vouchTests γ t a out := by
    simp only [vouchTests, vouchTest, touched, h.keys, h.below]
  rw [e]
  refine mean_ind_mono _ fun vs _ ⟨T, nd, p, k, hk, hc, hp, few⟩ => ⟨T, nd, p, k, h.below ▸ h.keys ▸ hk, ?_, hp,
    (h.log _).trans_lt few⟩
  cases kn : s.known p with
  | none => exact (h.free p kn).1
  | some y =>
    refine (hc ((h.known p y kn).2.elim (List.mem_append_right _) fun ⟨ℓ, m, r, e1, e2⟩ => List.mem_append_left _ ?_)).elim
    exact List.mem_filterMap.2 ⟨ℓ, m, by simp [e1, e2]⟩
theorem whole_from (𝒜 : Adversary P I) :
    (mean (fixed γ (((𝒜 (a, K.map (·.1))).serve (host P I a) (⟨K, [], fun _ => none, 0, []⟩, [])).via (signing P I K)))
      fun r => fixed γ (wins P I a r.1 (touched r.2)) True) ≤
    mean (fixed γ (((gather P I 𝒜 (a, K.map (·.1))).serve (Nilas.host P I a) ⟨K, [], fun _ => none, 0, []⟩).via (signing P I K)))
      fun r => fixed γ (wins P I a r.1 r.2) True := by
  rw [Common.via_serve, Common.via_serve, Split.fixed_serve, Split.fixed_serve]
  have e : lawWith (answers γ a K) (gather P I 𝒜 (a, K.map (·.1))) ⟨K, [], fun _ => none, 0, []⟩ =
      (lawWith (through γ a K) (𝒜 (a, K.map (·.1))) (⟨⟨[], [], fun _ => none, 0, []⟩, fun _ => none, []⟩,
        ⟨K, [], fun _ => none, 0, []⟩)).map fun r => (r.1, r.2.2) := by
    rw [gather, lawWith_map, lawWith_serve, PMF.map_comp]
    rfl
  refine le_trans ?_ ((congrArg (mean · _) e).trans (mean_map ..)).ge
  exact related (h₁ := above γ a K) (h₂ := through γ a K) (fun g u => Link K g u.1 u.2) (fun _ => False)
    (fun x g u F F' r _ h => step_through γ a x g u F F' r h) (fun _ _ b => b.elim) (fun out g u r => link_last γ a r)
    (fun _ _ b => b.elim) _ ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ h => (nomatch h), fun _ _ => ⟨nofun, nofun⟩, fun _ _ h => (nomatch h),
      fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ => rfl, fun _ _ _ h => (nomatch h), List.nodup_nil,
      fun _ _ => rfl, fun _ => le_rfl, fun _ _ h => nomatch h⟩
end Moves
theorem whole_le (n : ℕ) (𝒜 : Adversary P I) : whole P I n 𝒜 ≤ Nilas.chance P I n (gather P I 𝒜) := by
  unfold whole wholeOf Nilas.chance
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_trans (le_sum_of_fixed Point.law {()} _
    (fun _ => game P I n (gather P I 𝒜)) fun γ => ?_) (Finset.sum_singleton ..).le)
  rw [Finset.sum_singleton, ← mean_ind_true, ← mean_ind_true]
  simp only [game, Split.fixed_seq, Split.fixed_sample, mean_bind, mean_ind_true]
  exact mean_mono _ fun a _ => mean_mono _ fun made _ => whole_from γ a 𝒜
theorem whole_covers (n : ℕ) (𝒜 : Adversary P I) : wholeOf P I (Verified.wins P I) n 𝒜 ≤ whole P I n 𝒜 := by
  unfold whole wholeOf
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_trans (le_sum_of_fixed Point.law {()} _ (fun _ => _) fun γ => ?_)
    (Finset.sum_singleton ..).le)
  rw [Finset.sum_singleton, ← mean_ind_true, ← mean_ind_true]
  simp only [Split.fixed_seq, Split.fixed_sample, mean_bind, mean_ind_true]
  exact mean_mono _ fun a _ => mean_mono _ fun made _ => mean_mono _ fun r _ => wins_le γ _

/-! ## Counts -/
section Counts
variable {o : Move P I → Bool} {pks : List I.PK} {a : Rho × Mat} {k : ℕ}
theorem calls_takeParty (p) (s : Taken P I) (h : (o (.corrupt p)).toNat ≤ k) : (takeParty P I pks p s).Calls o k :=
  Prog.Calls.ite trivial (Prog.Calls.bind_le (b := 0) ((Prog.Calls.call _).mono h) (fun _ => by split <;> trivial) le_rfl)
/-- A move costs its own code here, and at most one move below: the same move, or a corruption. -/
theorem calls_pass {j : ℕ} {x : Call P I} (hx : ¬ x.isOracle) (own : ∀ y : Move P I, ¬ y.isOracle → ∀ s, (onKept P I a y s).Calls o j)
    (same : ∀ p L i, x = .inl (.offer p L i) → (o (.offer p L i)).toNat ≤ k)
    (rest : ∀ y : Move P I, ¬ y.isOracle → ¬ y.isOffer → (o y).toNat ≤ k) (s : Taken P I) : (pass P I pks a x s).Calls o (k + j) := by
  have no : ¬ false = true := Bool.false_ne_true
  have as (p) (y : Move P I) (hy : ¬ y.isOracle) (s) : (asParty P I a p y s).Calls o j := (own y hy _).map
  have rq {β : Type} (ℓ) {here : ℕ → Below P I (β × Taken P I)} {there : ℕ → Below P I β} (h1 : ∀ p, (here p).Calls o j)
      (h2 : ∀ b, (there b).Calls o k) : (request P I ℓ s here there).Calls o (k + j) := by
    unfold request; split
    · exact (h1 _).mono (by omega)
    · exact ((h2 _).mono (by omega)).map
  rcases x with x | ℓ
  swap
  · simp only [pass]; split
    · exact ((calls_takeParty _ s (rest (.corrupt _) no no)).mono (by omega)).map
    · trivial
  cases x with
  | point x => exact (hx rfl).elim
  | offer p L i =>
    exact Prog.Calls.ite ((as p (.offer p L i) no s).mono (by omega)) (Prog.Calls.bind_le (b := 0)
      ((Prog.Calls.call _).mono (same p L i rfl)) (fun y => by cases y <;> trivial) (by omega))
  | other p ctx M =>
    exact Prog.Calls.ite ((as p (.other p ctx M) no s).mono (by omega))
      (((Prog.Calls.call _).mono (rest (.other p ctx M) no no)).mono (by omega)).map
  | corrupt p => exact Prog.Calls.bind (calls_takeParty p s (rest (.corrupt p) no no)) fun s' => as p (.corrupt p) no s'
  | «open» ℓ S ds salt sum τ =>
    exact rq ℓ (there := fun b => call (Move.open b S ds salt sum τ)) (fun p => as p (.open ℓ S ds salt sum τ) no s) fun b =>
      (Prog.Calls.call _).mono (rest (.open b S ds salt sum τ) no no)
  | commit ℓ => exact rq ℓ (there := fun b => call (Move.commit b)) (fun p => as p (.commit ℓ) no s) fun b =>
      (Prog.Calls.call _).mono (rest (.commit b) no no)
  | finish ℓ ops => exact rq ℓ (there := fun b => call (Move.finish b ops)) (fun p => as p (.finish ℓ ops) no s) fun b =>
      (Prog.Calls.call _).mono (rest (.finish b ops) no no)
  | reveal ℓ n salt ds sum ctx M =>
    exact rq ℓ (there := fun b => call (Move.reveal b n salt ds sum ctx M)) (fun p => as p (.reveal ℓ n salt ds sum ctx M) no s) fun b =>
      (Prog.Calls.call _).mono (rest (.reveal b n salt ds sum ctx M) no no)
  | answer ℓ n ops =>
    exact rq ℓ (there := fun b => call (Move.answer b n ops)) (fun p => as p (.answer ℓ n ops) no s) fun b =>
      (Prog.Calls.call _).mono (rest (.answer b n ops) no no)
/-- A mark on moves other than oracle calls, which each move of this game matches. -/
theorem calls_gather {c : Call P I → Bool} (pt : ∀ y, o (.point y) = false)
    (same : ∀ p L i, (o (.offer p L i)).toNat ≤ (c (.inl (.offer p L i))).toNat)
    (rest : ∀ x : Call P I, ¬ x.isOracle → ∀ y : Move P I, ¬ y.isOracle → ¬ y.isOffer → (o y).toNat ≤ (c x).toNat)
    {𝒜 : Adversary P I} {m : ℕ} {i} (h : (𝒜 i).Calls c m) : (gather P I 𝒜 i).Calls o m := by
  refine ((Prog.Calls.serve (k := 1) (fun x s => ?_) h _).mono (by omega)).map
  by_cases hx : x.isOracle
  · rcases x with x | ℓ
    · cases x with
      | point y => exact ((Prog.Calls.call _).mono (by simp [pt])).map
      | _ => cases hx
    · cases hx
  · exact (calls_pass (j := 0) hx (fun y _ s => quiet_onKept pt y s) (fun p L i e => e ▸ same p L i) (rest x hx) s).mono (by omega)
theorem pass_oracles {qI : ℕ} (hI : Bounded I qI) {x : Call P I} (hx : ¬ x.isOracle) (s : Taken P I) :
    (pass P I pks a x s).Calls Move.isOracle (P.T + 5 + qI) :=
  (calls_pass (k := 0) hx (fun y hy s => ((Prog.Calls.via (k := 1) (fun y => Prog.Calls.call _)
    (calls_host (Marks.all fun _ => true) hI a _ hy s.1)).mono (show _ ≤ P.T + 5 + qI by unfold cost; omega)).map)
    (fun _ _ _ _ => le_rfl) (fun y hy _ => by simp [hy]) s).mono (by omega)
variable (P I) in
def gatherLayer : Layer ((Rho × Mat) × List I.PK) (Reply P I) (Output I) ((Rho × Mat) × List I.PK)
    (Move.Reply (P := P) (I := I)) (Output I) where
  σ := ((Rho × Mat) × List I.PK) × Taken P I
  Z := Empty
  V := Nothing
  ν := fun e => e.elim
  first i := pure (i, i, ⟨⟨[], [], fun _ => none, 0, []⟩, fun _ => none, []⟩)
  host x s := Split.left ((fun r => (r.1, s.1, r.2)) <$> pass P I s.1.2 s.1.1 x s.2)
  last out _ := pure out
theorem gather_eq (𝒜 : Adversary P I) : gather P I 𝒜 = (gatherLayer P I).run 𝒜 := by
  funext i
  have e : (gatherLayer P I).run 𝒜 i = aside (V' := Nothing) (fun e : Empty => e.elim) (Split.left (gather P I 𝒜 i)) := by
    unfold Layer.run gatherLayer gather Split.left
    refine congrArg _ ?_
    rw [LawfulMonad.pure_bind]
    dsimp only
    rw [← Common.via_serve, serve_const (fun (c : (Rho × Mat) × List I.PK) x s => pass P I c.2 c.1 x s) i, Common.via_map,
      Common.via_map, bind_map_left, bind_pure_comp]
  rw [e, aside, serve_left, Functor.map_map, id_map']
end Counts
theorem ranked_gather {R : ℕ} {𝒜 : Adversary P I} (h : Ranked R 𝒜) : U.Ranked R (gather P I 𝒜) := fun i =>
  Leaves.map _ (leaves_served (h i) _ _)
theorem gathers_all : Gathers := fun P I n 𝒜 => ⟨whole_covers n 𝒜, whole_le n 𝒜, fun _ => ranked_gather, fun qS U w qI hI h => by
  refine ⟨fun i => ⟨calls_gather (fun _ => rfl) (fun _ _ _ => le_rfl) (fun x hx y hy _ => by simp [hx, hy]) (h i).1,
    calls_gather (fun _ => rfl) (fun _ _ _ => le_rfl) (fun x _ y _ hy => by simp [hy]) (h i).2.1,
    Leaves.map _ (leaves_served (h i).2.2 _ _)⟩, fun q hq i => ?_, fun v hv => ?_⟩
  · refine ((Prog.Calls.serve_two (k := 1) (k' := P.T + 5 + qI) (fun x s => ?_) (hq _) (h _).1 _).mono
      (by unfold extra; rw [Nat.mul_comm qS]; omega)).map
    split_ifs with c
    · rcases x with x | ℓ
      · cases x with
        | point x => exact (Prog.Calls.call _).map
        | _ => cases c
      · cases c
    · exact pass_oracles hI c s
  · rw [gather_eq]
    refine rulesPass _ _ _ _ _ _ _ _ (gatherLayer P I) _ _ _ (fun x s hx => ?_)
      ⟨(((0, 0), []), ⟨⟨[], [], fun _ => none, 0, []⟩, fun _ => none, []⟩)⟩ 𝒜 v _ (fun i => ?_) hv
    · rcases x with x | ℓ
      · cases x with
        | point x => exact ⟨call (R := Two Move.Reply Nothing) (.inl (.point x)), rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
        | _ => cases hx
      · cases hx
    · exact Hop.Pass.mine_mono (mine_of (L := gatherLayer P I) (fun _ => 0) (fun _ => True) (w₁ := 0) (N := qS)
        (fun x s hx => Hop.spends_of (calls_left (pass_oracles hI hx s.2).map).law
          (leaves_imp (Hop.leaves_true _) fun _ _ => Nat.zero_le _))
        (fun _ _ _ _ => trivial) (Hop.leaves_true _) (h i).1.law (by simp)) (by unfold extra; rw [Nat.mul_comm qS]; omega)⟩
theorem boundU_all : BoundU := fun P I _ W σ0 eS μ n R q qS U w qI 𝒜 fit sp hI hA hq hR =>
  let ⟨_, a, _, b⟩ := gathers_all P I n 𝒜
  let ⟨m, c, _⟩ := b qS U w qI hI hA
  a.trans (Nilas.U.bound_all P I W σ0 eS μ n R _ qS U w qI _ fit sp hI (fun i => ⟨c q hq i, m i⟩) (ranked_gather hR))
theorem boundRulesU_all : BoundRulesU := fun P I _ W σ0 eS μ n R qS U w qI 𝒜 v fit sp hI hA hR hv =>
  let ⟨_, a, _, b⟩ := gathers_all P I n 𝒜
  let ⟨m, _, c⟩ := b qS U w qI hI hA
  a.trans (Nilas.U.boundRules_all P I W σ0 eS μ n R qS U w qI _ _ fit sp hI m (ranked_gather hR) (c v hv))
end Nilas.Leak
