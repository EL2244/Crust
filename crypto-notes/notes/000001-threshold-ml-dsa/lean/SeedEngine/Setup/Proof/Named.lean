import SeedEngine.Setup.Proof.Feeds
import SeedEngine.Setup.Proof.Whole
import SeedEngine.Keyed.Proof.Eager
/-! The engine on stored keys, where the function under seeds reads the name of the set-up. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Feed
open Finset Classical Common _root_.SeedEngine.Setup.Setting Stored
open Function hiding eval
open SeedEngine.Setting (KCall Has hiddenKeys asks partly)
open SeedEngine.Keyed (answering mixed)
open SeedEngine.Keyed.Proof (IsFix)
open scoped ENNReal

variable {E : SeedEngine.Setting} [E.Chosen] {K : E.Keying} {P : Setting} (T : Serves E K P) (X : E.Profile) (F : P.Dg → K.Fn) (F₀ : K.Fn)
  {B α : Type} {RB : B → Type} (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB) (C : Finset E.Sets)

variable (K P) in
/-- Streams by name and label. -/
abbrev ByName := (z : P.Dg × K.Label) → K.Ans z.2

/-- Reads under hidden keys of sets come from `G`. -/
def readM (G : ByName K P) (w : Draws P) : Reader E K P := fun s i m l =>
  if K.keyOf l ∈ hiddenSets C then G ((s.name m).getD (Classical.arbitrary _), l) else value T F (seen w s) i m l

/-- The oracle of the engine beside fixed streams and a fixed table. -/
def under₂ (G : ByName K P) (u : Draws P) := fun x t =>
  lawWith (fun x t => lawWith (ro (hashLaw E)) (answering (Y := fun z : P.Dg × K.Label => K.Ans z.2) G x) t) (answering u x) t
/-- The state of this world. -/
def embM (x : Below E S) : ((S.σ × P.Func) × E.Real) × Hashes E := ((x.2.2, x.1), x.2.1)

theorem openRead_still (G : ByName K P) (u : Draws P) (s : P.Func) (H i m l) :
    Still (under₂ G u) H (openRead T F C s i m l) (readM T F C G u s i m l) := by
  unfold openRead readM
  split_ifs
  · exact Still.ask (h := under₂ G u) (x := .inl (.inr _)) (lawWith_call ..) id
  · refine fromRun_still T F (fun c => ?_) i m l
    unfold Still
    rw [lawWith_via_still (g := u) fun z => Still.ask (h := under₂ G u) rfl id, Stored.fixed_map, step_look, PMF.pure_map, PMF.pure_map]

theorem onBoth_eq (G : ByName K P) (u : Draws P) (c x) : under (under₂ G u) (onBoth T X F opens S C) c (embM S x) =
    (midL X opens S (readM T F C G u) u c x).map fun r => (r.1, embM S r.2) := by
  rcases c with c | n | ⟨c, runs⟩ | ⟨i, m, a, y⟩
  · simp only [under, onBoth, lawWith_map]
    rw [lawWith_via_still (g := u) fun z => Still.ask (h := under₂ G u) rfl id]
    simp only [midL, Stored.low, PMF.map_comp]; rfl
  · rw [midL_fix, PMF.pure_map]; exact PMF.pure_map _ _
  · by_cases hc : IsFix c
    · obtain ⟨_, rfl⟩ := hc; rw [midL_void, PMF.pure_map]; exact PMF.pure_map _ _
    have e : onBoth T X F opens S C (.inr (.run c runs)) (x.2.2, x.1) = (fun r => (r.1, x.2.2, r.2)) <$> (asks X c x.1).via fun
        | .inl z => .ask (.inl (.inl z)) .ret
        | .inr (j, p, w) => K.read p w <$> (runs j).elim (pure (Classical.arbitrary _)) fun m => openRead T F C x.2.2.2 j m (.inl w) := by
      cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc
    rw [midL_run _ _ _ _ _ _ hc, under, embM, e, lawWith_map]
    have := via_beside (h := under₂ G u) (ν := hashLaw E) (a := readL (readM T F C G u x.2.2.2) runs) id
      (k := fun
        | .inl z => .ask (.inl (.inl z)) .ret
        | .inr (j, p, w) => K.read p w <$> (runs j).elim (pure (Classical.arbitrary _)) fun m => openRead T F C x.2.2.2 j m (.inl w))
      (fun z H => (lawWith_one ..).trans ((lawWith_call ..).trans ((lawWith_call ..).trans (PMF.map_id _).symm)))
      (fun y H => still_map (by
        cases runs y.1
        exacts [Still.pure _, openRead_still T F C G u _ H ..]) _) (asks X c x.1) x.2.1
    refine (congrArg (fun z => PMF.map _ (PMF.map _ z)) this).trans ?_
    simp only [PMF.map_comp]; rfl
  · rw [midL_stream, PMF.pure_map]
    exact (congrArg (PMF.map _) (still_map (openRead_still T F C G u x.2.2.2 x.2.1 i m _) _)).trans (PMF.pure_map _ _)

variable (φ : α → ℝ≥0∞)
theorem mean_revealed (G : ByName K P) (p : Joint K P B RB α) :
    mean (E.oracle.law ((revealed T X F opens S C p).via (answering G))) φ = mean S.first fun s => mean (tables (Draw.Ans P)) fun u =>
      mean (lawWith (hostL T X opens S (readM T F C G u) u) p (start S s)) fun r => φ r.1 := by
  rw [Env.mean_law]
  refine (mean_pure ..).trans ?_
  show mean (lawWith (ro (hashLaw E)) _ fun _ => none) (fun r : α × Hashes E => φ r.1) = _
  rw [lawWith_via, revealed, mean_lawWith_sample_seq]
  refine mean_congr _ fun s _ => ?_
  rw [law_eq, aside_tables]
  refine mean_congr _ fun u _ => ?_
  rw [lawWith_via, mean_lawWith_map, mean_lawWith_serve, hostL, ← mean_lawWith_serve _ _ p _ _ fun r => φ r.1.1]
  exact (run_along (I := fun _ => True) (embM S) (fun c x _ => onBoth_eq T X F opens S C G u c x) (fun _ _ _ _ _ => trivial) _
    (fun a : α × Gate E P => φ a.1) (s := (start S s).2) trivial).symm

variable {A : Type}
/-- The worlds with these reads as calls. -/
def shown (ν : PMF A) (G : A → ByName K P) : Side T X opens S A (Gate E P × Below E S) :=
  sideL T X opens S ν fun w a => readM T F C (G a) w

theorem mean_shown (ν : PMF A) (G : A → ByName K P) (p : Joint K P B RB α) :
    mean ν (fun a => mean (E.oracle.law ((revealed T X F opens S C p).via (answering (G a)))) φ) =
      (shown T X F opens S C ν G).whole φ p := by
  simp only [mean_revealed]
  exact (mean_comm ..).trans (mean_congr _ fun s _ => mean_comm ..)

theorem match_pairs {n v} (d u r) (G : ByName K P) {g : K.Streams}
    (hg : ∀ l, K.keyOf l ∈ hiddenKeys C → g l = if K.keyOf l ∈ honestPairs E then r l else G (n, l)) :
    Match T F F₀ C n v (readM T F C G (putPairs T n d u r)) (putPairs T n d u r) u g := by
  refine ⟨fun _ => pairs_other T n d u r, fun _ _ => by rw [pairs_keys], fun s j m τ l f e hj has => ?_⟩
  rw [readM, given, value_pairs T F F₀ d u r l f e hj has, (kept_iff.1 e).2.1, Option.getD_some]
  by_cases c : K.keyOf l ∈ hiddenKeys C
  · rw [if_pos c, hg l c]
    by_cases q : K.keyOf l ∈ honestPairs E
    · rw [if_neg fun z : _ ∈ hiddenSets C => (mem_sdiff.1 z).2 q, if_pos q, if_pos q]
    · rw [if_pos (show _ ∈ hiddenSets C from mem_sdiff.2 ⟨c, q⟩), if_neg q]
  · rw [if_neg c, if_neg fun z : _ ∈ hiddenSets C => c (mem_sdiff.1 z).1, if_neg fun z => c ?_]
    obtain ⟨-, b, hb⟩ := mem_filter.1 z
    exact hb ▸ pair_hidden.1 (hb ▸ z)

variable {T S C} in
theorem shown_opens (ν : PMF A) (G : A → ByName K P) {n v x x' p c f} (new : ¬ x.1.shown n)
    (l : ∀ rd w u g, Match T F F₀ C n v rd w u g →
      mean (lawWith (hostL T X opens S rd w) (.ask c f) x) (fun r => φ r.1) = afterR T X F F₀ opens S C φ p n v x' u g)
    (d : Sym2 P.H) (u₀) (g : A → K.Streams → K.Streams)
    (hg : ∀ a r l, K.keyOf l ∈ hiddenKeys C → g a r l = if K.keyOf l ∈ honestPairs E then r l else G a (n, l)) :
    (shown T X F opens S C ν G).run φ (.ask c f) x u₀ = mean (tables (Draw.Ans P)) fun u => mean ν fun a => mean (tables K.Ans) fun r =>
      afterR T X F F₀ opens S C φ p n v x' (merge (Lock T x.1.shown) u₀ u) (g a r) := by
  rw [Side.run, mean_putPairs T n d]
  refine mean_congr _ fun u _ => (mean_comm ..).trans (mean_congr _ fun a _ => mean_congr _ fun r _ => ?_)
  rw [merge_pairs T n d new]
  exact l _ _ _ _ (match_pairs T F F₀ C d _ r (G a) (hg a r))

variable (K P) in
/-- Uniform keys, and streams by name and label. -/
def bothNamed : PMF (K.Keys × ByName K P) :=
  (tables fun _ : E.KeyName => K.Key).bind fun k => (tables fun z : P.Dg × K.Label => K.Ans z.2).map (k, ·)

/-- The streams of the mixed game. -/
def mix (D : Finset E.KeyName) (a : K.Keys × ByName K P) : ByName K P := fun z =>
  if K.keyOf z.2 ∈ D then a.2 z else F z.1 (a.1 (K.keyOf z.2)) z.2

theorem mean_mixed (D : Finset E.KeyName) (p : Joint K P B RB α) :
    mean (E.oracle.law (mixed (fun k (z : P.Dg × K.Label) => F z.1 k z.2) (fun z => K.keyOf z.2) D (revealed T X F opens S C p))) φ =
      (shown T X F opens S C (bothNamed K P) (mix F D)).whole φ p := by
  rw [(Keyed.Proof.mixed_eager (i := Pi.instFintype) _ _ D _).env_law, ← mean_shown, Env.law_sample_seq, mean_bind,
    unif_tables (V := fun _ : E.KeyName => K.Key), bothNamed, mean_bind]
  refine mean_congr _ fun k _ => ?_
  rw [Env.law_sample_seq, mean_bind, unif_tables (V := fun z : P.Dg × K.Label => K.Ans z.2), mean_map]
  refine mean_congr _ fun g _ => congrArg (fun G : ByName K P => mean (E.oracle.law ((revealed T X F opens S C p).via (answering G))) φ)
    (funext fun z => ?_)
  unfold mix; congr 1

variable {C} in
theorem above_mixed (hC : ∀ U ∈ C, E.corrupt ⊆ U.1) (p : Joint K P B RB α) : (idealWith opens S).law (above T X F p) =
    E.oracle.law (mixed (fun k (z : P.Dg × K.Label) => F z.1 k z.2) (fun z => K.keyOf z.2) ∅ (revealed T X F opens S C p)) :=
  ext_mean fun φ => by
    rw [mean_above, mean_mixed]
    refine whole_eq φ _ _ (fun c f x u₀ h hc => ?_) p
    obtain ⟨n, v, x', p, new, l, -⟩ := opens_at (C := C) X F (F (Classical.arbitrary _)) opens φ h hc f
    obtain ⟨i, -⟩ := hc
    rw [stored_opens X F _ opens φ hC new l s(T.same i, T.same i), shown_opens X F _ opens φ _ _ new l s(T.same i, T.same i) u₀
      (fun a r => streams (F n) a.1 r) fun a r l _ => by simp [streams, mix]]
    simp only [mean_both, bothNamed, mean_bind, mean_map, mean_const]

theorem mixed_partly (p : Joint K P B RB α) :
    E.oracle.law (mixed (fun k (z : P.Dg × K.Label) => F z.1 k z.2) (fun z => K.keyOf z.2) (hiddenSets C) (revealed T X F opens S C p)) =
      partly X C F₀ (hiddenKeys C) (beneath T F opens S C p) :=
  ext_mean fun φ => by
    rw [mean_mixed, mean_partly]
    refine whole_eq φ _ _ (fun c f x u₀ h hc => ?_) p
    obtain ⟨n, v, x', p, new, l, r⟩ := opens_at (C := C) X F F₀ opens φ h hc f
    obtain ⟨i, -⟩ := hc
    rw [shown_opens X F _ opens φ _ _ new l s(T.same i, T.same i) u₀
      (fun a r l => if K.keyOf l ∈ hiddenKeys C then merge (K.keyOf · ∈ honestPairs E) (fun l => a.2 (n, l)) r l
        else F₀ (a.1 (K.keyOf l)) l) fun a r l c => by
        rw [if_pos c, merge]
        split_ifs with q
        exacts [rfl, (if_pos (show _ ∈ hiddenSets C from mem_sdiff.2 ⟨c, q⟩)).symm]]
    refine mean_congr _ fun u _ => ?_
    simp only [sideR, r, mean_both, bothNamed, mean_bind, mean_map]
    refine mean_congr _ fun k _ => ?_
    rw [mean_merge (V := K.Ans) (K.keyOf · ∈ honestPairs E),
      join_tables (V := fun z : P.Dg × K.Label => K.Ans z.2) (ι := fun l : K.Label => (n, l)) (fun _ => .refl _)
        fun _ _ e => (Prod.mk.inj e).2]
    refine mean_congr _ fun w _ => ?_
    have e (g : ByName K P) (l) : join (V := fun z : P.Dg × K.Label => K.Ans z.2) (fun l : K.Label => (n, l)) (fun _ => .refl _) g w (n, l) = w l :=
      join_on _ _ (fun _ _ e => (Prod.mk.inj e).2) g w l
    simp only [e, mean_const]

end Feed
open Finset Common _root_.SeedEngine.Setup.Setting Feed Gated
open SeedEngine.Setting (hiddenKeys)

theorem onStep_of (each : Keyed.EachKey) (engine : Keyed.RealizesPartly) : OnStep := by
  intro E _ K P T X F C M k link apart δ h B RB opens S A N m hN
  have a := each _ _ _ _ _ (fun z : P.Dg × K.Label => K.Ans z.2) E.oracle (fun k z => F z.1 k z.2) (fun z => K.keyOf z.2) ∅
    (hiddenSets C) (revealed T X F opens S C A) (empty_subset _)
  have b := engine E h.setting X M h.profile k link h.one h.rings h.linked K δ apart h.reads (Classical.arbitrary _) C h.plus _
    (Subset.refl _) (beneath T F opens S C A) N m (keeps_beneath T F opens S C hN.1) (beneath_mark _ _ _ _ _ hN.2)
  rw [SeedEngine.Setting.terms, sum_eq_zero fun x hx => by simp at hx, abs_zero, add_zero, ← mixed_partly] at b
  rw [Env.Pr, Env.Pr, ← above_mixed T X F opens S h.within] at a
  have c : setTerms T X F opens S C A = _ := (sum_congr (by ext; simp) fun _ _ => rfl).trans a.symm
  rw [price, goal, c, Env.Pr]
  exact (abs_sub_le _ _ _).trans ((add_comm ..).trans_le (add_le_add b le_rfl))

end SeedEngine.Setup.Proof
