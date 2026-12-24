import Ml87.Glaze.Game.Statement.Parted
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.PartsTable
import Ml87.Glaze.Common.Tools.Same
import Ml87.Glaze.Common.Tools.OracleTable
-- A copy of `Glaze.Game.Proof.Parts.Tables` at the constants of ML-DSA-87.
/-! # Tables of parts against tables of whole answers -/
noncomputable section
namespace Glaze.Game.OnParts
open Common hiding Vec
open Function Classical MoulinUnaided.EngineWire.Parts
open scoped ENNReal

/-- Programs that act alike under each host make the same numbers of calls. -/
theorem calls_same {Q α : Type} {R : Q → Type} (ne : ∀ x, Nonempty (R x)) {o : Q → Bool} {p p' : Prog Q R α} (e : p.Same p') {n : ℕ}
    (h : Law.Calls o p' n) : Law.Calls o p n := by
  let H (x : Q) (s : List ((x : Q) × R x) × ℕ) : PMF (R x × List ((x : Q) × R x) × ℕ) :=
    .pure (s.1.head?.elim (ne x).some fun y => if c : y.1 = x then c ▸ y.2 else (ne x).some, s.1.tail, s.2 + (o x).toNat)
  have up (q : Prog Q R α) : ∀ s, ∀ r ∈ (lawWith H q s).support, s.2 ≤ r.2.2 := by
    induction q with
    | ret a => intro s r hr; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact le_rfl
    | draw l k ih => intro s r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b s r hr
    | ask x k ih => intro s r hr; rw [lawWith, PMF.pure_bind] at hr; exact (Nat.le_add_right ..).trans (ih _ _ r hr)
  have down (q : Prog Q R α) : ∀ n, Law.Calls o q n → ∀ s, ∀ r ∈ (lawWith H q s).support, r.2.2 ≤ s.2 + n := by
    induction q with
    | ret a => intro n _ s r hr; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact Nat.le_add_right ..
    | draw l k ih => intro n c s r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b n (c b hb) s r hr
    | ask x k ih =>
      intro n c s r hr; rw [lawWith, PMF.pure_bind] at hr
      have := ih _ _ (c.2 _) _ r hr; have := c.1; dsimp only at *; omega
  have back (q : Prog Q R α) : ∀ n c, (∀ l, ∀ r ∈ (lawWith H q (l, c)).support, r.2.2 ≤ c + n) → Law.Calls o q n := by
    induction q with
    | ret a => intros; trivial
    | draw l k ih => exact fun n c h b hb => ih b n c fun l r hr => h l r ((PMF.mem_support_bind_iff ..).2 ⟨b, hb, hr⟩)
    | ask x k ih =>
      intro n c h
      have first : (o x).toNat ≤ n := by
        obtain ⟨r, hr⟩ := (lawWith H (.ask x k) ([], c)).support_nonempty
        have a := h _ r hr
        rw [lawWith, PMF.pure_bind] at hr
        have := up _ _ r hr; dsimp only at *; omega
      refine ⟨first, fun v => ih v _ (c + (o x).toNat) fun l r hr => ?_⟩
      have := h (⟨x, v⟩ :: l) r (by rw [lawWith, PMF.pure_bind]; simpa using hr)
      omega
  exact back p n 0 fun l r hr => down p' n h (l, 0) r (e _ H _ ▸ hr)

variable {O α : Type} {RO : O → Type} (κ : (z : O) → Cut (RO z)) (ν : (z : O) → PMF (RO z))
abbrev shape : Shape := ⟨O, RO, ν, fun z => (κ z).toSplit⟩
def curry (T : Tab (Part.Ans κ)) : Known (shape κ ν) := fun z i => T ⟨z, i⟩
/-- The parts of the answers in a table. -/
def cutUp (W : Tab RO) : Tab (Part.Ans κ) := fun y => (W y.1).map ((κ y.1).e · y.2)
def onPart (y : Part κ) : Prog (Call (shape κ ν)) (Call.Ans _) y.Ans := call (Call.part (Λ := shape κ ν) y.1 y.2)
theorem curry_update {d : DecidableEq (Part κ)} {d₁ : DecidableEq O} (T : Tab (Part.Ans κ)) (z i b) {d₂ : DecidableEq (κ z).ι} :
    curry κ ν (@update _ (fun y => Option (Part.Ans κ y)) d T ⟨z, i⟩ (some b)) =
      @update _ _ d₁ (curry κ ν T) z (@update _ _ d₂ (curry κ ν T z) i (some b)) := by
  funext z' i'
  by_cases e : z' = z
  · subst e
    by_cases e' : i' = i
    · subst e'; simp [curry]
    · simp [curry, e']
  · simp [curry, e]
theorem ro_part (y : Part κ) (T) : (ro (Part.law κ) y T).map (fun r => (r.1, curry κ ν r.2)) =
    byParts (Λ := shape κ ν) (.part y.1 y.2) (curry κ ν T) := by
  obtain ⟨z, i⟩ := y
  rcases e : T ⟨z, i⟩ with _ | b
  · rw [ro_none _ e, byParts, show curry κ ν T z i = none from e, Option.elim_none, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun b => congrArg (b, ·) (by dsimp only; convert curry_update κ ν T z i b))
  · rw [ro_some _ e, byParts, show curry κ ν T z i = some b from e, Option.elim_some, PMF.pure_map, PMF.pure_map,
      ← e]
    exact congrArg (fun t => PMF.pure (b, t)) (by rw [show T ⟨z, i⟩ = curry κ ν T z i from rfl, update_eq_self, update_eq_self])
theorem law_parts (p : Prog (Part κ) (Part.Ans κ) α) (T) : (lawWith (ro (Part.law κ)) p T).map (fun r => (r.1, curry κ ν r.2)) =
    lawWith byParts (p.via (onPart κ ν)) (curry κ ν T) := by
  rw [lawWith_via]
  exact lawWith_abs _ (fun y T => (ro_part κ ν y T).trans (lawWith_call ..).symm) p T
variable {κ ν} (fair : ∀ z, (κ z).Fair (ν z))
include fair
theorem part_whole (z : O) (i) (t : Known (shape κ ν)) (F : RO z × Known (shape κ ν) → ℝ≥0∞) :
    mean (byParts (.part z i) t) (fun r => mean (byParts (.whole z) r.2) F) = mean (byParts (.whole z) t) F := by
  simp only [byParts, mean_map, update_self, update_idem]
  rcases e : t z i with _ | b
  · rw [Option.elim_none, (fair z).mean i]
    refine mean_congr _ fun b _ => mean_congr _ fun v _ => ?_
    have : (fun j => (update (t z) i (some b) j).getD ((κ z).e v j)) =
        fun j => (t z j).getD ((κ z).e ((κ z).e.symm (update ((κ z).e v) i b)) j) := by
      funext j
      by_cases c : j = i
      · subst c; simp [e]
      · simp [c]
    simp only [this, funext_iff.1 this]
  · rw [Option.elim_some, mean_pure, ← e, update_eq_self]
theorem gather_whole (z : O) (t : Known (shape κ ν)) : lawWith byParts ((gather κ z).via (onPart κ ν)) t = byParts (.whole z) t := by
  let read (l : List (κ z).ι) (v : (i : (κ z).ι) → (κ z).B i) : Prog (Call (shape κ ν)) (Call.Ans _) _ :=
    l.foldlM (fun v i => update v i <$> onPart κ ν ⟨z, i⟩) v
  have via (l v) : (List.foldlM (fun v i => update v i <$> call (R := Part.Ans κ) ⟨z, i⟩) v l).via (onPart κ ν) = read l v := by
    induction l generalizing v with
    | nil => rfl
    | cons i l ih => simp only [read, List.foldlM_cons, via_bind, via_map, via_call, ih]
  have A (l v t) (F : RO z × Known (shape κ ν) → ℝ≥0∞) : mean (lawWith byParts (read l v) t) (fun r => mean (byParts (.whole z) r.2) F) =
      mean (byParts (.whole z) t) F := by
    induction l generalizing v t with
    | nil => exact mean_pure ..
    | cons i l ih =>
      simp only [read, List.foldlM_cons, mean_lawWith_seq, mean_lawWith_map, onPart, lawWith_call] at ih ⊢
      simp only [ih]
      exact part_whole fair z i t F
  have B (l v t) : ∀ r ∈ (lawWith byParts (read l v) t).support, ∀ i, (i ∈ l ∨ t z i = some (v i)) → r.2 z i = some (r.1 i) := by
    induction l generalizing v t with
    | nil => intro r hr i hi; obtain rfl := mem_lawWith_pure.1 hr; exact hi.resolve_left List.not_mem_nil
    | cons j l ih =>
      intro r hr i hi
      obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hx
      rw [onPart, lawWith_call] at hy
      obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      refine ih _ _ r hr i ?_
      by_cases c : i = j
      · subst c; exact .inr (by simp)
      · exact hi.imp (fun h => (List.mem_cons.1 h).resolve_left c) fun h => by simpa [c] using h
  refine ext_mean fun F => ?_
  rw [gather, via_map, via, mean_lawWith_map, ← A]
  refine mean_congr _ fun r hr => ?_
  have all i := B _ _ _ r hr i (.inl (Finset.mem_toList.2 (Finset.mem_univ i)))
  simp only [byParts, mean_map, all, Option.getD_some, mean_const]
  rw [show (fun i => some (r.1 i)) = r.2 z from funext fun i => (all i).symm, update_eq_self]
omit fair in
theorem ro_whole (z : O) (W : Tab RO) : ro ν z W = atOnce (Λ := shape κ ν) (.whole z) W := by
  rcases e : W z with _ | v
  · rw [ro_none _ e, atOnce, e, Option.elim_none]
  · rw [ro_some _ e, atOnce, e, Option.elim_some, PMF.pure_map, ← e, update_eq_self]
variable (κ) in
/-- A call for a part or for a whole answer, on oracles for parts and on oracles for whole answers. -/
def onParts : (c : Part κ ⊕ O) → Prog (Part κ) (Part.Ans κ) (Two (Part.Ans κ) RO c) | .inl y => call y | .inr z => gather κ z
variable (κ) in
def onWholes : (c : Part κ ⊕ O) → Prog O RO (Two (Part.Ans κ) RO c) | .inl y => ((κ y.1).e · y.2) <$> call y.1 | .inr z => call z
theorem parts_wholes (p : Prog (Part κ ⊕ O) (Two (Part.Ans κ) RO) α) (W : Tab RO) :
    (lawWith (ro (Part.law κ)) (p.via (onParts κ)) (cutUp κ W)).map Prod.fst = (lawWith (ro ν) (p.via (onWholes κ)) W).map Prod.fst := by
  let emb : (c : Part κ ⊕ O) → Prog (Call (shape κ ν)) (Call.Ans _) (Two (Part.Ans κ) RO c)
    | .inl y => onPart κ ν y | .inr z => call (Call.whole (Λ := shape κ ν) z)
  have a : lawWith byParts ((p.via (onParts κ)).via (onPart κ ν)) (curry κ ν (cutUp κ W)) = lawWith byParts (p.via emb) (MoulinUnaided.EngineWire.Parts.spread W) := by
    rw [via_via, lawWith_via, lawWith_via]
    refine congrArg (lawWith · p _) (funext fun c => funext fun t => ?_)
    rcases c with y | z
    · rfl
    · exact (gather_whole fair z t).trans (lawWith_call ..).symm
  have b : lawWith (ro ν) (p.via (onWholes κ)) W = lawWith atOnce (p.via emb) W := by
    rw [lawWith_via, lawWith_via]
    refine congrArg (lawWith · p _) (funext fun c => funext fun t => ?_)
    rcases c with y | z
    · rw [onWholes, lawWith_map, lawWith_call, ro_whole (κ := κ)]
      exact (PMF.map_comp ..).trans (lawWith_call atOnce (Call.part (Λ := shape κ ν) y.1 y.2) t).symm
    · exact (lawWith_call ..).trans ((ro_whole (κ := κ) z t).trans (lawWith_call ..).symm)
  refine ext_mean fun F => ?_
  rw [b, mean_map, mean_map, ← means fair, ← a, ← law_parts, mean_map]

omit fair in
def folded {Q Z σ : Type} {R : Q → Type} {V : Z → Type} (g : (x : Q) → σ → PMF (R x × σ)) : (c : Q ⊕ Z) → σ → Prog Z V (Two R V c × σ)
  | .inl y, s => sample (g y s) | .inr z, s => (·, s) <$> call z
omit fair in
theorem law_folded {Q Z σ : Type} {R : Q → Type} {V : Z → Type} (μ : (z : Z) → PMF (V z)) (g : (x : Q) → σ → PMF (R x × σ))
    (p : Prog (Q ⊕ Z) (Two R V) α) (T : Tab V) (s : σ) : lawWith g (Prod.fst <$> p.serve (keeps μ) T) s =
      (lawWith (ro μ) (p.serve (folded g) s) T).map Prod.fst := by
  refine ext_mean fun F => ?_
  rw [lawWith_map, mean_map, mean_map]
  induction p using Prog.induction_do generalizing T s with
  | hp a => simp only [serve_pure, mean_lawWith_pure]
  | hs _ l k ih => simp only [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq, ih]
  | hc y k ih =>
    simp only [serve_seq, serve_call, mean_lawWith_seq, ih]
    rcases y with y | z
    · simp only [keeps, folded, mean_lawWith_map, lawWith_call, mean_lawWith_sample]
    · simp only [keeps, folded, mean_lawWith_map, lawWith_call]
      rcases e : T z with _ | v
      · simp only [ro_none _ e, mean_map, mean_lawWith_map, mean_lawWith_sample]
      · simp only [ro_some _ e, mean_pure, mean_lawWith_pure]
variable (κ) in
/-- A call for a part, as a call for the whole answer. -/
def widened {Q : Type} {R : Q → Type} : (c : Q ⊕ Part κ) → Prog (Q ⊕ O) (Two R RO) (Two R (Part.Ans κ) c)
  | .inl y => call (R := Two R RO) (.inl y) | .inr y => ((κ y.1).e · y.2) <$> call (R := Two R RO) (.inr y.1)
/-- A private table of parts acts as a private table of whole answers. -/
theorem keeps_same {Q : Type} {R : Q → Type} (p : Prog (Q ⊕ Part κ) (Two R (Part.Ans κ)) α) (W : Tab RO) :
    (Prod.fst <$> p.serve (keeps (Part.law κ)) (cutUp κ W)).Same (Prod.fst <$> (p.via (widened κ)).serve (keeps ν) W) := fun σ g s => by
  rw [law_folded, law_folded]
  have := parts_wholes fair ((p.serve (folded g) s).via fun y => call (R := Two (Part.Ans κ) RO) (.inl y)) W
  rw [via_via, via_via] at this
  erw [via_self] at this
  rw [this, serve_via, via_serve]
  refine congrArg (fun h => (lawWith _ (p.serve h s) _).map Prod.fst) (funext fun c => funext fun s => ?_)
  rcases c with y | y <;> rfl

end Glaze.Game.OnParts
