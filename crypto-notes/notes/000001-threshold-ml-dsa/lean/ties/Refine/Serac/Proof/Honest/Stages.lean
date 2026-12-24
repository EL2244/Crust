import Refine.Serac.Proof.Honest.Mask
/-! # The stages: the pads of a pair run along the blocks that both open, and cancel -/
noncomputable section
namespace Refine.Serac.Proof.Honest
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.NunatakCores (Pads block)
open Refine.NunatakCores.Proof.Honest (Paired cancel mem_listed sum_listed sum_others mapM_map many_len)
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)

theorem mapM_draws_cons {α β : Type} (f : α → Draws β) (z : α) (zs : List α) (i : ℕ) :
    (z :: zs).mapM f i = (f z i).bind fun a => (zs.mapM f a.2).bind fun b => some (a.1 :: b.1, b.2) := by
  simp only [List.mapM_cons]
  rfl
theorem mapM_draws_nil {α β : Type} (f : α → Draws β) (i : ℕ) : ([] : List α).mapM f i = some ([], i) := rfl

theorem many_add (t : Tape) : ∀ (a b i : ℕ), manyBelowQ t (a + b) i =
    (manyBelowQ t a i).bind fun r => (manyBelowQ t b r.2).map fun s => (r.1 ++ s.1, s.2)
  | 0, b, i => by
    rw [Nat.zero_add]
    show _ = (some ([], i)).bind _
    rw [Option.bind_some]
    cases manyBelowQ t b i <;> rfl
  | a + 1, b, i => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show (belowQ t i).bind _ = ((belowQ t i).bind _).bind _
    cases belowQ t i with
    | none => rfl
    | some x =>
      simp only [Option.bind_some]
      rw [many_add t a b x.2]
      cases manyBelowQ t a x.2 with
      | none => rfl
      | some r =>
        simp only [Option.bind_some, Option.map_some, Option.bind_some]
        cases manyBelowQ t b r.2 <;> rfl

theorem zipWith_append_right {α β γ : Type} (f : α → β → γ) (l : List α) (A B : List β) (h : l.length ≤ A.length) :
    List.zipWith f l (A ++ B) = List.zipWith f l A := by
  induction l generalizing A with
  | nil => simp
  | cons a l ih =>
    cases A with
    | nil => simp at h
    | cons b A => simp only [List.cons_append, List.zipWith_cons_cons, ih A (by simpa using h)]

/-- The size of the parts that l opens, among the first n. -/
def before (l : ℕ) (zs : List (Part × List Fq)) (n : ℕ) : ℕ := (((zs.take n).filter (·.1.2.2.testBit l)).map (·.1.2.1)).sum
def padOf (t : Tape) (σ : ℤ) (l : ℕ) (z : Part × List Fq) : Draws (List Fq) := if z.1.2.2.testBit l then padQ t σ z.2 else pure z.2

theorem mapM_pad {t : Tape} {σ : ℤ} {l : ℕ} : ∀ (zs : List (Part × List Fq)) (i : ℕ) (ys : List (List Fq)) (i' : ℕ),
    (∀ z ∈ zs, z.2.length = z.1.2.1) → zs.mapM (padOf t σ l) i = some (ys, i') →
    ∃ vals, manyBelowQ t (((zs.filter (·.1.2.2.testBit l)).map (·.1.2.1)).sum) i = some (vals, i') ∧
      ys = zs.mapIdx fun n z => if z.1.2.2.testBit l then
        List.zipWith (fun (v : Fq) (p : ℕ) => v + σ * p) z.2 (vals.drop (before l zs n)) else z.2
  | [], i, ys, i', _, e => by
    rw [mapM_draws_nil] at e; cases e
    exact ⟨[], rfl, rfl⟩
  | z :: zs, i, ys, i', hz, e => by
    rw [mapM_draws_cons] at e
    obtain ⟨a, ea, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨b, eb, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    obtain ⟨vals, ev, hb⟩ := mapM_pad zs a.2 b.1 b.2 (fun w hw => hz w (by simp [hw])) eb
    rw [hb]
    have lz := hz z (by simp)
    by_cases c : z.1.2.2.testBit l
    · simp only [padOf, c, if_true, padQ] at ea
      obtain ⟨A, eA, rfl⟩ := Option.map_eq_some_iff.1 ea
      have lA := many_len eA
      refine ⟨A.1 ++ vals, ?_, ?_⟩
      · rw [List.filter_cons_of_pos (by simpa using c), List.map_cons, List.sum_cons, ← lz, many_add, eA, Option.bind_some, ev]; rfl
      · simp only [List.mapIdx_cons, c, if_true, before, List.take_zero, List.filter_nil, List.map_nil, List.sum_nil, List.drop_zero]
        rw [zipWith_append_right _ _ _ _ (by rw [lA])]
        refine congrArg (List.cons _) (congrArg (fun f => List.mapIdx f zs) (funext fun n => funext fun w => ?_))
        split
        · congr 1
          rw [List.take_succ_cons, List.filter_cons_of_pos (by simpa using c), List.map_cons, List.sum_cons, ← lz, ← lA, List.drop_append]
          simp [before]
        · rfl
    · simp only [padOf, c, Bool.false_eq_true, if_false, pure, StateT.pure] at ea
      cases ea
      refine ⟨vals, ?_, ?_⟩
      · rw [List.filter_cons_of_neg (by simpa using c)]; exact ev
      · simp only [List.mapIdx_cons, c, Bool.false_eq_true, if_false]
        refine congrArg (List.cons _) (congrArg (fun f => List.mapIdx f zs) (funext fun n => funext fun w => ?_))
        split
        · congr 2
          simp only [before, List.take_succ_cons]
          rw [List.filter_cons_of_neg (by simpa using c)]
        · rfl


/-- Where the pads with l stand for part n of a list of parts, how many the stream gives, and the pad at place k of part n. -/
def posOf (l : ℕ) (own : List Part) (n : ℕ) : ℕ := (((own.take n).filter (·.2.2.testBit l)).map (·.2.1)).sum
def countOf' (l : ℕ) (own : List Part) : ℕ := ((own.filter (·.2.2.testBit l)).map (·.2.1)).sum
def padAt (t : Tape) (l : ℕ) (own : List Part) (n k : ℕ) : ℕ := ((manyBelowQ t (countOf' l own) 0).getD default).1[posOf l own n + k]!

theorem filter_zip_fst {α β : Type} (p : α → Bool) (f : α → ℕ) : ∀ (own : List α) (v : List β), own.length ≤ v.length →
    (((own.zip v).filter (p ·.1)).map (f ·.1)) = (own.filter p).map f
  | [], _, _ => rfl
  | a :: own, b :: v, h => by
    have ih := filter_zip_fst p f own v (by simpa using h)
    by_cases c : p a <;> simp [List.filter_cons, c, ih]
  | _ :: _, [], h => by simp at h

theorem pos_add_le (l : ℕ) (own : List Part) (n : ℕ) (hn : n < own.length) (c : own[n].2.2.testBit l = true) :
    posOf l own n + own[n].2.1 ≤ countOf' l own := by
  have e : own = own.take n ++ own[n] :: own.drop (n + 1) := by simp
  unfold posOf countOf'
  conv => rhs; rw [e]
  rw [List.filter_append, List.filter_cons_of_pos (p := fun x : Part => x.2.2.testBit l) (by simpa using c), List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

theorem getElem!_zipWith {α β γ : Type} [Inhabited α] [Inhabited β] [Inhabited γ] (f : α → β → γ) (a : List α) (b : List β) (k : ℕ)
    (ha : k < a.length) (hb : k < b.length) : (List.zipWith f a b)[k]! = f a[k]! b[k]! := by
  rw [getElem!_pos _ k (by simp [ha, hb]), List.getElem_zipWith, getElem!_pos a k ha, getElem!_pos b k hb]

theorem take_zip' {α β : Type} : ∀ (n : ℕ) (a : List α) (b : List β), (a.zip b).take n = (a.take n).zip (b.take n)
  | 0, _, _ => by simp
  | _ + 1, [], _ => by simp
  | _ + 1, _ :: _, [] => by simp
  | n + 1, x :: a, y :: b => by simp [take_zip' n a b]

/-- One pass of the pads with l, from the start of its stream. -/
theorem mapM_pad_at {t : Tape} {σ : ℤ} {l : ℕ} (own : List Part) (v : List (List Fq)) (ys : List (List Fq)) (i' : ℕ)
    (hv : v.length = own.length) (hs : ∀ n < own.length, v[n]!.length = own[n]!.2.1)
    (e : (own.zip v).mapM (padOf t σ l) 0 = some (ys, i')) :
    ys.length = own.length ∧ (∀ n < own.length, ys[n]!.length = own[n]!.2.1) ∧ ∀ n < own.length, ∀ k < own[n]!.2.1,
      (ys[n]!)[k]! = (v[n]!)[k]! + if own[n]!.2.2.testBit l then (σ : Fq) * (padAt t l own n k : Fq) else 0 := by
  have hz : ∀ z ∈ own.zip v, z.2.length = z.1.2.1 := fun z hz => by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hz
    have h1 : n < own.length := by simp at hn; exact hn.1
    have := hs n h1
    rw [getElem!_pos _ n (by omega), getElem!_pos _ n h1] at this
    simpa using this
  obtain ⟨vals, ev, rfl⟩ := mapM_pad (own.zip v) 0 ys i' hz e
  have cnt : ((own.zip v).filter (·.1.2.2.testBit l)).map (·.1.2.1) = (own.filter (·.2.2.testBit l)).map (·.2.1) :=
    filter_zip_fst (·.2.2.testBit l) (·.2.1) own v (by omega)
  rw [cnt] at ev
  have lv := many_len ev
  have bef : ∀ n, before l (own.zip v) n = posOf l own n := fun n => by
    unfold before posOf
    rw [take_zip']
    exact congrArg List.sum (filter_zip_fst (fun x : Part => x.2.2.testBit l) (fun x : Part => x.2.1) _ _ (by simp; omega))
  have at_n : ∀ n (hn : n < own.length), (List.mapIdx (fun n z => if z.1.2.2.testBit l = true then
      List.zipWith (fun (v : Fq) (p : ℕ) => v + (σ : Fq) * (p : Fq)) z.2 (List.drop (before l (own.zip v) n) vals) else z.2) (own.zip v))[n]! =
      if own[n].2.2.testBit l = true then List.zipWith (fun (v : Fq) (p : ℕ) => v + (σ : Fq) * (p : Fq)) v[n]! (vals.drop (posOf l own n)) else v[n]! :=
    fun n hn => by
      rw [getElem!_pos _ n (by simp [hv, hn]), List.getElem_mapIdx, List.getElem_zip, bef, getElem!_pos v n (by omega)]
  refine ⟨by simp [hv], fun n hn => ?_, fun n hn k hk => ?_⟩
  · have h2 := hs n hn
    rw [at_n n hn, getElem!_pos own n hn]
    rw [getElem!_pos own n hn] at h2
    split
    · rename_i c
      have := pos_add_le l own n hn c
      unfold countOf' at this
      rw [List.length_zipWith, List.length_drop, lv, h2]; omega
    · exact h2
  · rw [at_n n hn]
    rw [getElem!_pos own n hn] at hk ⊢
    split
    · rename_i c
      have := pos_add_le l own n hn c
      unfold countOf' at this
      have h2 := hs n hn
      rw [getElem!_pos own n hn] at h2
      rw [getElem!_zipWith _ _ _ _ (by rw [h2]; exact hk) (by rw [List.length_drop, lv]; omega), List.getElem!_drop, padAt, countOf', ev,
        Option.getD_some]
    · rw [add_zero]

/-- The pads of all other signers, in turn. -/
theorem fold_stage (t : ℕ → Tape) (σ : ℕ → ℤ) (own : List Part) : ∀ (L : List ℕ) (v w : List (List Fq)),
    v.length = own.length → (∀ n < own.length, v[n]!.length = own[n]!.2.1) →
    L.foldlM (fun v l => ((own.zip v).mapM (padOf (t l) (σ l) l)).run' 0) v = some w →
    w.length = own.length ∧ (∀ n < own.length, w[n]!.length = own[n]!.2.1) ∧ ∀ n < own.length, ∀ k < own[n]!.2.1,
      (w[n]!)[k]! = (v[n]!)[k]! + (L.map fun l => if own[n]!.2.2.testBit l then (σ l : Fq) * (padAt (t l) l own n k : Fq) else 0).sum
  | [], v, w, hv, hs, e => by cases e; exact ⟨hv, hs, fun n _ k _ => by simp⟩
  | l :: L, v, w, hv, hs, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨y, ey, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨ys, i'⟩, eys, rfl⟩ := Option.map_eq_some_iff.1 ey
    obtain ⟨l1, l2, l3⟩ := mapM_pad_at own v ys i' hv hs eys
    obtain ⟨m1, m2, m3⟩ := fold_stage t σ own L ys w l1 l2 e
    refine ⟨m1, m2, fun n hn k hk => ?_⟩
    rw [m3 n hn k hk, l3 n hn k hk, List.map_cons, List.sum_cons, add_assoc]

theorem drop_take_get (r : List Fq) (a b k : ℕ) (hk : k < b) (h : a + b ≤ r.length) : ((r.drop a).take b)[k]! = r[a + k]! := by
  rw [getElem!_pos _ k (by simp; omega), List.getElem_take, List.getElem_drop, getElem!_pos r (a + k) (by omega)]

/-- The values that a signer sends at a stage, part by part. -/
theorem stage_values {sh : key.Share} {layer S d s rest b} (hr : ∀ x ∈ own sh S, x.1 + x.2.1 ≤ rest.length)
    (e : stageMessage sh layer S d s rest = some b) : let P := padsOf sh layer S d
    ∃ w : List (List Fq), b = qBytes w.flatten ∧ w.length = (own sh S).length ∧ (∀ n < (own sh S).length, w[n]!.length = (own sh S)[n]!.2.1) ∧
      ∀ n < (own sh S).length, ∀ k < (own sh S)[n]!.2.1, (w[n]!)[k]! =
        weight pointQ 0 (own sh S)[n]!.2.2 sh.me.val * rest[(own sh S)[n]!.1 + k]! + (P.others.map fun l =>
          if (own sh S)[n]!.2.2.testBit l then (P.sign l : Fq) * (padAt (P.tape "serac/stage" s l) l (own sh S) n k : Fq) else 0).sum := by
  intro P
  obtain ⟨w, ew, rfl⟩ := Option.map_eq_some_iff.1 e
  set values := (own sh S).map fun x => ((rest.drop x.1).take x.2.1).map (weight pointQ 0 x.2.2 sh.me.val * ·)
  have hv : values.length = (own sh S).length := by simp [values]
  have hval : ∀ n < (own sh S).length, values[n]! =
      (((rest.drop (own sh S)[n]!.1).take (own sh S)[n]!.2.1).map (weight pointQ 0 (own sh S)[n]!.2.2 sh.me.val * ·)) := fun n hn => by
    rw [getElem!_pos values n (by rw [hv]; exact hn), getElem!_pos (own sh S) n hn]
    simp [values]
  have hs : ∀ n < (own sh S).length, values[n]!.length = (own sh S)[n]!.2.1 := fun n hn => by
    have := hr _ (List.getElem_mem hn)
    rw [hval n hn, List.length_map, List.length_take, List.length_drop, getElem!_pos (own sh S) n hn]
    omega
  obtain ⟨f1, f2, f3⟩ := fold_stage (fun l => P.tape "serac/stage" s l) (fun l => P.sign l) (own sh S) P.others values w hv hs ew
  refine ⟨w, rfl, f1, f2, fun n hn k hk => ?_⟩
  rw [f3 n hn k hk]
  congr 1
  have := hr _ (List.getElem_mem hn)
  rw [hval n hn]
  rw [getElem!_pos (own sh S) n hn] at hk ⊢
  rw [getElem!_pos _ k (by simp; omega), List.getElem_map, ← getElem!_pos _ k (by simp; omega), drop_take_get rest _ _ k hk this]

end Refine.Serac.Proof.Honest
