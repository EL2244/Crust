import Ogive.Proof.Three.NamesGrow
/-! # Score in both games -/
noncomputable section
namespace Ogive.Three.Proof.Naming
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting} {α : Type} {A : Mat} {g : Table Γ} {w : Written Γ} {x₀ : Option Pair} {β : Books Γ} {e : Extra Γ}
  {st : Γ.Party × Hash → List (Scored Γ)} {cl : Hash → List (Closed Γ)} {k : (Γ.Party → Pair) × Vec 6 Fq} {i : Γ.Party} {d : Hash}
  {l : Listed (Ask .three Γ)} {P : Pool Γ}

/-- Fine results of p are tidy and keep settled points. -/
def Kept (A : Mat) (g : Table Γ) (w : Written Γ) (β : Books Γ) (y : Both Γ α × Written Γ) : Prop :=
  y.1.2.2.Fine → Tidy tabled y.1.2.1 y.1.2.2 ∧ ∀ z, Settled β z → seen .late A g y.2 z = seen .late A g w z
def Good (A : Mat) (g : Table Γ) (x₀ : Option Pair) (y : Both Γ α × Written Γ) (st : Γ.Party × Hash → List (Scored Γ)) (cl : Hash → List (Closed Γ)) : Prop :=
  Valued (seen .late A g y.2) A x₀ y.1.2.1 y.1.2.2 st ∧ Shut (seen .late A g y.2) A x₀ y.1.2.1 y.1.2.2 cl fun _ _ => False
/-- The program p' follows the program p. -/
def Sim (A : Mat) (g : Table Γ) (w : Written Γ) (x₀ : Option Pair) (β : Books Γ) (p p' : C Γ (Both Γ α)) : Prop := ∀ F F' : Both Γ α × Written Γ → ENNReal,
  (∀ y, ¬ y.1.2.2.Fine → F y = 0) → (∀ y st cl, y.1.2.2.Fine → Tidy tabled y.1.2.1 y.1.2.2 → Good A g x₀ y st cl → F y ≤ F' (both st cl y.1, y.2)) →
  (∀ y ∈ (onG .late A g w p).support, Kept A g w β y) → avg (onG .late A g w p) F ≤ avg (onG .late A g w p') F'
theorem sim_dead {p p' : C Γ (Both Γ α)} {y} (h : onG .late A g w p = .pure y) (d : ¬ y.1.2.2.Fine) : Sim A g w x₀ β p p' := fun F F' z _ _ => by
  rw [h, avg_pure, z y d]; exact zero_le
theorem sim_of {p p' : C Γ (Both Γ α)} {γ : Type} (μ : PMF γ) (f f' : γ → Both Γ α × Written Γ) (h : onG .late A g w p = μ.map f) (h' : onG .late A g w p' = μ.map f')
    (r : ∀ c ∈ μ.support, (f c).1.2.2.Fine → Tidy tabled (f c).1.2.1 (f c).1.2.2 → (∀ z, Settled β z → seen .late A g (f c).2 z = seen .late A g w z) →
      ∃ st cl, f' c = (both st cl (f c).1, (f c).2) ∧ Good A g x₀ (f c) st cl) : Sim A g w x₀ β p p' := fun F F' z le kept => by
  rw [h, h', avg_map, avg_map]
  refine avg_le_avg fun c hc => ?_
  show F (f c) ≤ F' (f' c)
  by_cases d : (f c).1.2.2.Fine
  · obtain ⟨t, s⟩ := kept (f c) (by rw [h, PMF.mem_support_map_iff]; exact ⟨c, hc, rfl⟩) d
    obtain ⟨st, cl, e, good⟩ := r c hc d t s
    rw [e]; exact le _ st cl d t good
  · rw [z _ d]; exact zero_le
theorem last_lift {G} (T : Tidy tabled β e) (V : Valued G A x₀ β e st) (hk : β.key = some k) (x) :
    ∃ f : Scored Γ → Fin 3 → Counts Γ, (st x).getLast? = (β.stages x).getLast?.map fun y => { y with st := { y.st with o := f y } } := by
  obtain ⟨f, h⟩ := st_get T V hk x
  exact ⟨f, by rw [h, List.getLast?_map]⟩
theorem others_congr {G : (z : Ora .three Γ) → z.Ans} {β' : Books Γ} {pid D D'} {t t' : ℕ} {s X} (hD : Γ.u ∈ univ.image P.S → D' = D)
    (h : ∀ q, P.S q ≠ Γ.u → (β'.stages (P.S q, d))[t']?.elim X (·.T) = if q = P.p then X else (β.stages (P.S q, d))[t]?.elim X (·.T)) (q) :
    Hop.eval G (if P.S q = Γ.u then (do pure (tables s.places.length q s.o (← pieces pid { P with p := q } s) (← own q fun g => stream pid P.S g (.stage D'))) : Three.Code Γ _)
      else pure ((β'.stages (P.S q, d))[t']?.elim X (·.T))) = Hop.eval G (others β P pid d t D s X) q := by
  simp only [others, eval_each]
  by_cases c : P.S q = Γ.u
  · rw [if_pos c, if_pos c, hD (mem_image.2 ⟨q, mem_univ _, c⟩)]
  · rw [if_neg c, if_neg c, h q c]
variable (T : Tidy tabled β e) (V : Valued (seen .late A g w) A x₀ β e st) (W : Shut (seen .late A g w) A x₀ β e cl fun _ _ => False)
  (hk : β.key = some k) (h : β.at i d = some (l, P))
include T V W hk h
theorem sim_score {rq} (pre : Pre β e (.score i d rq)) :
    Sim A g w x₀ β (score tabled A β e i P k.1 x₀ k.2 d l rq) (score named A (lift st cl β) (strip e) i P k.1 x₀ k.2 d l rq) := by
  have D := T.digests (by decide)
  obtain ⟨S, seat, hon, -, -⟩ := at_facts T h
  have inj : Injective P.S := StrictMono.injective S
  set G := seen .late A g w with hG
  have bg : Hop.eval G (begin d (st (i, d)).getLast? rq) = Hop.eval G (begin d (β.stages (i, d)).getLast? rq) := by
    obtain ⟨f, hf⟩ := last_lift T V hk (i, d)
    rw [hf]; cases rq <;> cases (β.stages (i, d)).getLast? <;> rfl
  rcases hb : Hop.eval G (begin d (β.stages (i, d)).getLast? rq) with ⟨coin, d₂, done, pb₀⟩
  set places := Hop.eval G (picks A k.2 d l coin done rq.sizes.1) with hp
  set z := newDig β e i P l.pid d d₂ places G rq coin with hz
  have pk : Hop.eval (seenPub g w) (picks A k.2 d l coin done rq.sizes.1) = places := (plain_picks.seen_pub .late A g w).symm
  have ln := st_length T V hk (i, d)
  set o := trueO G A P l.pid k.1 x₀ rq.sizes.2 places with ho
  set t := (β.stages (i, d)).length with ht
  set pb : Hash := G (pt (.asked pb₀ rq)) with hpb
  by_cases ss : SameStage e i d z
  swap
  · refine sim_dead (y := ((([], 0), β, { e with odd := True }), w)) ?_ fun c => c.1 trivial
    simp only [score, onG_bind, onG_run _ _ _ _ nd_begin, PMF.pure_bind, ← hG, hb, onG_run _ _ _ _ (noDraw_H _), onG_open _ _ _ _ (noDraw_picks ..), pk,
      show tabled.named = false from rfl, Bool.false_eq_true, if_false, onG_byDigest, ← hz, if_neg ss, Option.elim, oddly, onG_pure]
  let Tl (X : Tables Γ) : Tables Γ := if ∀ q, q ≠ P.p → P.S q ≠ Γ.u → (e.digs (P.S q, d))[t]?.map (·.d) = some z.d then
    closing A β P l.pid d k.1 x₀ places G t rq.sizes.2 z.d (cut places.length X) else cut places.length X
  let y (o : Fin 3 → Counts Γ) (T : Tables Γ) : Scored Γ := ⟨rq, pb, d₂, coin, done + rq.sizes.1, ⟨places, rq.sizes.2, o⟩, T⟩
  let reply (o : Fin 3 → Counts Γ) (T : Tables Γ) := (places.map (·.1), o P.p + Hop.eval G (veils l.pid P d₂ places rq.sizes.2 P.p),
    Hop.eval G (veils l.pid P d₂ places rq.sizes.2 (P.p + 2)), T)
  let kits := update e.kits (i, l.pid) (rq.sizes.2 + places.length)
  let noted (T : Tables Γ) : Books Γ := noteStage (lift st cl β) i d (y (namedOf P.S P.p o) T)
  let s (T : Tables Γ) : Stage Γ := ⟨places, rq.sizes.2, (noted T).shown P.S d t (namedOf P.S P.p o)⟩
  let first := firstBit places.length (trueBit G A P l.pid k.1 x₀ rq.sizes.2 places)
  let c (T : Tables Γ) := Hop.eval G (close (noted T) P l.pid d rq.sizes.1 d₂ (s T) first T)
  refine sim_of (unif (Tables Γ)) (fun X => ((reply (ownOf P.p o) (Tl X), noteStage β i d (y (ownOf P.p o) (Tl X)), noteDig e i d z kits), w))
    (fun X => let T := cut places.length X
      (if (noted T).Closes P.S d t rq then (if ∀ q, q ≠ P.p → P.S q ≠ Γ.u → (st (P.S q, d))[t]?.map (·.st.places) = some places then
        (reply (namedOf P.S P.p o) (c T).2, { noted (c T).2 with closed := update cl d (cl d ++ [⟨(c T).1, s T, first⟩]) }, { strip e with kits := kits })
        else (([], 0), lift st cl β, { strip e with odd := True })) else (reply (namedOf P.S P.p o) T, noted T, { strip e with kits := kits }), w)) ?_ ?_ ?_
  · simp only [score, onG_bind, onG_run _ _ _ _ nd_begin, PMF.pure_bind, ← hG, hb, onG_run _ _ _ _ (noDraw_H _), onG_open _ _ _ _ (noDraw_picks ..), pk,
      show tabled.named = false from rfl, Bool.false_eq_true, if_false, onG_byDigest, ← hz, if_pos ss, PMF.bind_map]
    refine congrArg _ (funext fun X => ?_)
    simp only [comp_apply, Option.elim, onG_bind, onG_run _ _ _ _ nd_veils, PMF.pure_bind, onG_pure]; rfl
  · simp only [score, onG_bind, onG_run _ _ _ _ nd_begin, PMF.pure_bind, ← hG, show (lift st cl β).stages = st from rfl, bg, hb, onG_run _ _ _ _ (noDraw_H _),
      onG_open _ _ _ _ (noDraw_picks ..), pk, show named.named = true from rfl, if_true, onG_byName _ _ _ _ S, PMF.bind_map, ln]
    refine congrArg _ (funext fun X => ?_)
    simp only [comp_apply]
    by_cases c₁ : (noted (cut places.length X)).Closes P.S d t rq
    · rw [if_pos c₁, if_pos (by exact c₁)]
      split_ifs
      · simp only [Option.elim, onG_bind, onG_run _ _ _ _ nd_veils, PMF.pure_bind, onG_pure]; rfl
      · rfl
    · rw [if_neg c₁, if_neg (by exact c₁)]
      simp only [Option.elim, onG_bind, onG_run _ _ _ _ nd_veils, PMF.pure_bind, onG_pure]; rfl
  intro X _ _ T₁ _
  have D₁ := T₁.digests (by decide)
  have V₁ := V.score (pb := pb) (kits := kits) T D hk h pre hb hp (Tl X)
  have W₁ := W.grow (i := i) (d := d) (y₁ := y (ownOf P.p o) (Tl X)) (z₁ := z) (kits := kits) D
  have hy : ((noteStage β i d (y (ownOf P.p o) (Tl X))).stages (i, d))[t]? = some (y (ownOf P.p o) (Tl X)) := get_grown.2 (.inr ⟨rfl, rfl, rfl⟩)
  have hz' : ((noteDig e i d z kits).digs (i, d))[t]? = some z := get_grown.2 (.inr ⟨rfl, (D.length _).symm, rfl⟩)
  have ne {q} (c : q ≠ P.p) : (P.S q, d) ≠ (i, d) := fun e => c (inj ((Prod.mk.inj e).1.trans seat.symm))
  have met : (∀ q, q ≠ P.p → P.S q ≠ Γ.u → (e.digs (P.S q, d))[t]?.map (·.d) = some z.d) ↔ Met (noteDig e i d z kits) P.S d t z.d := by
    refine ⟨fun c q hq => ?_, fun c q a hq => by simpa only [update_of_ne (ne a)] using c q hq⟩
    by_cases a : q = P.p
    · rw [a, seat, hz']; rfl
    · simpa only [update_of_ne (ne a)] using c q a hq
  have cls (T') : (noted T').Closes P.S d t rq ↔ Met (noteDig e i d z kits) P.S d t z.d := (closes_congr (y := y (namedOf P.S P.p o) T') (y' := y (namedOf P.S P.p o) (Tl X)) rfl P.S t rq).trans
    ⟨met_of_closes T₁ D₁ V₁ hk h W₁ (W.short T D hk h) hy hz' (β' := noted (Tl X)) rfl rfl, closes_of_met T₁ D₁ V₁ hk h W₁ (W.short T D hk h) hy hz' (β' := noted (Tl X)) rfl rfl⟩
  have rp (T') : reply (namedOf P.S P.p o) T' = reply (ownOf P.p o) T' := by simp only [reply, namedOf, ownOf, ne_eq, not_true, and_false, if_false, if_neg (fin3 P.p).1]
  by_cases M : Met (noteDig e i d z kits) P.S d t z.d
  swap
  · have tl : Tl X = cut places.length X := if_neg (mt met.1 M)
    refine ⟨_, cl, ?_, V₁, W₁.apart T₁ h hz' M⟩
    simp only [if_neg (mt (cls _).1 M), rp, tl]; rfl
  have tl : Tl X = closing A β P l.pid d k.1 x₀ places G t rq.sizes.2 z.d (cut places.length X) := if_pos (met.2 M)
  have other {q} (a : q ≠ P.p) (hq : P.S q ≠ Γ.u) : ∃ y', (β.stages (P.S q, d))[t]? = some y' ∧ y'.st.places = places ∧
      (st (P.S q, d))[t]?.map (fun y => (y.st.places, y.T)) = some (y'.st.places, y'.T) := by
    have b := (met_same D₁ hz' M hq (Nat.lt_succ_self t)).trans hz'
    simp only [update_of_ne (ne a)] at b
    obtain ⟨y', hy'⟩ := stage_of_dig D b
    obtain ⟨f, hf⟩ := st_get T V hk (P.S q, d)
    exact ⟨y', hy', (D.dig _ _ y' z hy' b).2.2.1.symm, by rw [hf, List.getElem?_map, hy']; rfl⟩
  have sT (T') : s T' = ⟨places, rq.sizes.2, o⟩ := congrArg (Stage.mk places rq.sizes.2)
    ((shown_congr (y := y (namedOf P.S P.p o) T') (y' := y (namedOf P.S P.p o) (Tl X)) rfl P.S t _).trans (shown_true T₁ D₁ V₁ hk h hz' M (β' := noted (Tl X)) rfl))
  have lc : (cl d).length = t := ((cls X).2 M).1
  have dg (T') (hu : Γ.u ∈ univ.image P.S) : (c T').1 = z.d := by
    rw [← close_digest T₁ D₁ V₁ hk h hy hz' M W₁ lc hu]
    simp only [c, close, eval_bind, eval_H, eval_pure]
    exact congrArg (stageOf G · z) (eval_elim G (cl d).getLast? (pure d₂) fun c => H (claimAt P c 0 c.st.places.length))
  have tb : (c (cut places.length X)).2 = Tl X := by
    rw [tl]; simp only [c, close, eval_bind, eval_each, eval_pure, closing, sT]
    refine congrArg (mend _ _ · _) (sum_congr rfl fun q _ => congrArg _ (others_congr (fun hu => ?_) (fun q hq => ?_) q))
    · rw [← dg (cut places.length X) hu]; simp only [c, close, eval_bind, eval_pure, sT]
    · show (update st (i, d) (st (i, d) ++ [_]) (P.S q, d))[(cl d).length]?.elim _ _ = _
      rw [lc]; split_ifs with a
      · rw [a, seat, get_grown.2 (.inr ⟨rfl, ln.symm, rfl⟩)]; rfl
      · obtain ⟨y', a₁, -, a₂⟩ := other a hq
        obtain ⟨y'', b₁, b₂⟩ := Option.map_eq_some_iff.1 a₂
        rw [update_of_ne (ne a), a₁, b₁]; exact (Prod.mk.inj b₂).2
  refine ⟨_, update cl d (cl d ++ [⟨(c (cut places.length X)).1, s (cut places.length X), first⟩]), ?_, V₁,
    W₁.close T₁ D₁ hk h hz' M lc ⟨sT _, rfl, dg _⟩ (T₁.lists.coined i d (by rw [(T₁.lists.stage i d l t _ (at_some h).1 hy).2.2.2.2.1]; rfl))⟩
  dsimp only
  rw [if_pos ((cls _).2 M), if_pos fun q a hq => ?_, rp, tb]
  · rfl
  · obtain ⟨y', -, a₁, a₂⟩ := other a hq
    obtain ⟨y'', b₁, b₂⟩ := Option.map_eq_some_iff.1 a₂
    rw [b₁, ← a₁]; exact congrArg some (Prod.mk.inj b₂).1
end Ogive.Three.Proof.Naming
