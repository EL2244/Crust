import SeedEngine.Specified.Proof.JoinFeeds
import SeedEngine.Specified.Proof.JoinCalls
/-! The engine as specified on the ideal step of the set-up. -/
noncomputable section
namespace SeedEngine.Specified.Proof.Join
open Finset Classical Common Streaming
open Function hiding eval
open SeedEngine.Setting (Has hiddenKeys)
open Setup.Setting (Serves Gate Look Draw naming idealWith hiddenSets honestPairs)
open Setup.Proof.Stored
open Setup.Proof.Feed (run_along Match Lock merge mean_merge both mean_both streams unif_tables ByName readM match_pairs mean_putPairs
  merge_pairs bothNamed mix)
open Keyed (answering mixed)
open scoped ENNReal

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (T : Serves E S.short P)
  (X : E.Profile) (I : Intake E) (F : P.Dg → S.short.Fn) (F₀ : S.short.Fn) {B α : Type} {RB : B → Type}
  (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (C : Finset E.Sets) (φ : α → ℝ≥0∞)

theorem mean_revealed (G : ByName S.short P) (p : Joint S P B RB α) :
    mean (Y.oracle.law ((revealed T X I F opens Z C p).via (answering G))) φ = mean Z.first fun s => mean (tables (Draw.Ans P)) fun u =>
      mean (lawWith (hostL T X I opens Z (readM T F C G u) u) p (start Y Z s)) fun r => φ r.1 := by
  rw [Env.mean_law]
  refine (mean_pure ..).trans ?_
  show mean (lawWith (ro Y.law) _ fun _ => none) (fun r : α × Tab Y.Ans => φ r.1) = _
  rw [lawWith_via, revealed_eq, mean_lawWith_sample_seq]
  refine mean_congr _ fun s _ => ?_
  rw [law_eq, aside_tables]
  refine mean_congr _ fun u _ => ?_
  rw [lawWith_via, mean_lawWith_map, mean_lawWith_serve, gated, mean_lawWith_map, hostL,
    ← mean_lawWith_serve _ _ p _ _ fun r => φ r.1.1]
  exact (run_along (I := fun _ => True) (embM Z) (fun c x _ => onBoth_eq T X I F opens Z C u x G c) (fun _ _ _ _ _ => trivial) _
    (fun a : α × Gate E P => φ a.1) (s := (start Y Z s).2) trivial).symm

variable {A : Type}
/-- The worlds with reads under hidden keys of sets as calls. -/
def shown (ν : PMF A) (G : A → ByName S.short P) : Side T X I opens Z A (Gate E P × Below Y Z) :=
  sideL T X I opens Z ν fun w a => readM T F C (G a) w

theorem mean_shown (ν : PMF A) (G : A → ByName S.short P) (p : Joint S P B RB α) :
    mean ν (fun a => mean (Y.oracle.law ((revealed T X I F opens Z C p).via (answering (G a)))) φ) =
      (shown T X I F opens Z C ν G).whole φ p := by
  simp only [mean_revealed]
  exact (mean_comm ..).trans (mean_congr _ fun s _ => mean_comm ..)

variable {T Z C} in
theorem shown_opens (ν : PMF A) (G : A → ByName S.short P) {n v x x' p c f} (new : ¬ x.1.shown n)
    (l : ∀ rd w u g, Match T F F₀ C n v rd w u g →
      mean (lawWith (hostL T X I opens Z rd w) (.ask c f) x) (fun r => φ r.1) = afterR T X I F F₀ opens Z C φ p n v x' u g)
    (d : Sym2 P.H) (u₀) (g : A → S.short.Streams → S.short.Streams)
    (hg : ∀ a r l, S.short.keyOf l ∈ hiddenKeys C → g a r l = if S.short.keyOf l ∈ honestPairs E then r l else G a (n, l)) :
    (shown T X I F opens Z C ν G).run φ (.ask c f) x u₀ = mean (tables (Draw.Ans P)) fun u => mean ν fun a =>
      mean (tables S.short.Ans) fun r => afterR T X I F F₀ opens Z C φ p n v x' (merge (Lock T x.1.shown) u₀ u) (g a r) := by
  rw [Side.run, mean_putPairs T n d]
  refine mean_congr _ fun u _ => (mean_comm ..).trans (mean_congr _ fun a _ => mean_congr _ fun r _ => ?_)
  rw [merge_pairs T n d new]
  exact l _ _ _ _ (match_pairs T F F₀ C d _ r (G a) (hg a r))

omit [E.Chosen] in
/-- A game with random functions in place of some keys, with all values drawn at the start. -/
theorem mixed_drawn (D : Finset E.KeyName) (p : Solving S P α) :
    mean (Y.oracle.law (mixed (fun k (z : P.Dg × S.short.Label) => F z.1 k z.2) (fun z => S.short.keyOf z.2) D p)) φ =
      mean (bothNamed S.short P) fun a => mean (Y.oracle.law (p.via (answering (mix F D a)))) φ := by
  rw [(Keyed.Proof.mixed_eager (i := Pi.instFintype) _ _ D _).env_law, Env.law_sample_seq, mean_bind,
    unif_tables (V := fun _ : E.KeyName => S.short.Key), bothNamed, mean_bind]
  refine mean_congr _ fun k _ => ?_
  rw [Env.law_sample_seq, mean_bind, unif_tables (V := fun z : P.Dg × S.short.Label => S.short.Ans z.2), mean_map]
  refine mean_congr _ fun g _ => congrArg (fun G : ByName S.short P => mean (Y.oracle.law (p.via (answering G))) φ) (funext fun z => ?_)
  unfold mix; congr 1

variable {C} in
theorem above_mixed (hC : ∀ U ∈ C, E.corrupt ⊆ U.1) (p : Joint S P B RB α) : (idealWith opens Z).law (above T X I F p) =
    Y.oracle.law (mixed (fun k (z : P.Dg × S.short.Label) => F z.1 k z.2) (fun z => S.short.keyOf z.2) ∅ (revealed T X I F opens Z C p)) :=
  ext_mean fun φ => by
    rw [mean_above, mixed_drawn, mean_shown]
    refine whole_eq φ _ _ (fun c f x u₀ h hc => ?_) p
    obtain ⟨n, v, x', p, new, l, -⟩ := opens_at (C := C) X I F (F (Classical.arbitrary _)) opens φ h hc f
    obtain ⟨i, -⟩ := hc
    rw [stored_opens X I F _ opens φ hC new l s(T.same i, T.same i), shown_opens X I F _ opens φ _ _ new l s(T.same i, T.same i) u₀
      (fun a r => streams (F n) a.1 r) fun a r l _ => by simp [streams, mix]]
    simp only [mean_both, bothNamed, mean_bind, mean_map, mean_const]

theorem mixed_keyed (p : Joint S P B RB α) :
    Y.oracle.law (mixed (fun k (z : P.Dg × S.short.Label) => F z.1 k z.2) (fun z => S.short.keyOf z.2) (hiddenSets C)
      (revealed T X I F opens Z C p)) = keyed X I C F₀ (hiddenKeys C) (beneath T F opens Z p) :=
  ext_mean fun φ => by
    rw [mixed_drawn, mean_shown, mean_keyed]
    refine whole_eq φ _ _ (fun c f x u₀ h hc => ?_) p
    obtain ⟨n, v, x', p, new, l, r⟩ := opens_at (C := C) X I F F₀ opens φ h hc f
    obtain ⟨i, -⟩ := hc
    rw [shown_opens X I F _ opens φ _ _ new l s(T.same i, T.same i) u₀
      (fun a r l => if S.short.keyOf l ∈ hiddenKeys C then merge (S.short.keyOf · ∈ honestPairs E) (fun l => a.2 (n, l)) r l
        else F₀ (a.1 (S.short.keyOf l)) l) fun a r l c => by
        rw [if_pos c, merge]
        split_ifs with q
        exacts [rfl, (if_pos (show _ ∈ hiddenSets C from mem_sdiff.2 ⟨c, q⟩)).symm]]
    refine mean_congr _ fun u _ => ?_
    simp only [sideR, r, mean_both, bothNamed, mean_bind, mean_map]
    refine mean_congr _ fun k _ => ?_
    rw [mean_merge (V := S.short.Ans) (S.short.keyOf · ∈ honestPairs E),
      join_tables (V := fun z : P.Dg × S.short.Label => S.short.Ans z.2) (ι := fun l : S.short.Label => (n, l)) (fun _ => .refl _)
        fun _ _ e => (Prod.mk.inj e).2]
    refine mean_congr _ fun w _ => ?_
    have e (g : ByName S.short P) (l) : join (V := fun z : P.Dg × S.short.Label => S.short.Ans z.2) (fun l : S.short.Label => (n, l))
        (fun _ => .refl _) g w (n, l) = w l := join_on _ _ (fun _ _ e => (Prod.mk.inj e).2) g w l
    simp only [e, mean_const]

/-- With random functions in place of the hidden keys of sets, the run lies within the price of the ideal world. -/
theorem mixed_goal (engine : RealizesUnkeyed) {M z} (h : Premises S X M C z) {A : Joint S P B RB Prop} {N p m} (hN : Counted A N p m) :
    |Y.oracle.Pr (mixed (fun k (z : P.Dg × S.short.Label) => F z.1 k z.2) (fun z => S.short.keyOf z.2) (hiddenSets C)
      (revealed T X I F opens Z C A)) - goal T X I F opens Z C M A| ≤ price Y X z N p m := by
  rw [Env.Pr, mixed_keyed T X I F (Classical.arbitrary _)]
  exact (abs_apply_sub_le _ _ True).trans (engine E Y S X M C z h I _ _ _ N p m (keeps_beneath T F opens Z hN))

end Join
open Finset Common Join
open Setup.Setting (hiddenSets)

theorem onStep_of (engine : RealizesUnkeyed) (each : Keyed.EachKey) : OnStep := by
  intro E _ Y S P T X M C z h hC I F B RB opens Z A N p m hN
  have a := each _ _ _ _ _ (fun z : P.Dg × S.short.Label => S.short.Ans z.2) Y.oracle (fun k z => F z.1 k z.2) (fun z => S.short.keyOf z.2)
    ∅ (hiddenSets C) (revealed T X I F opens Z C A) (empty_subset _)
  have b := mixed_goal T X I F opens Z C engine h hN
  rw [Env.Pr, ← above_mixed T X I F opens Z hC, ← Env.Pr] at a
  have c : setTerms T X I F opens Z C A = _ := (sum_congr (by ext; simp) fun _ _ => rfl).trans a.symm
  rw [c]
  exact (abs_sub_le _ _ _).trans ((add_comm ..).trans_le (add_le_add b le_rfl))

end SeedEngine.Specified.Proof
