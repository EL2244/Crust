import Ogive.Proof.Three.NamesQuiet
import Ogive.Proof.Three.Base
/-! # The laws of Score on a fixed table, by digests and by requests -/
noncomputable section
namespace Ogive.Three.Proof.Naming
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting} {α γ : Type}
variable {A : Mat} {β : Books Γ} {e : Extra Γ} {i : Γ.Party} {P : Pool Γ} {pid d₁ d₂ d : Hash} {r : Γ.Party → Pair} {x₀ : Option Pair} {kit : ℕ}
  {places : List (ℕ × Attempt × Pick)} {st : Stage Γ}

abbrev Any : Ora .three Γ → Prop := fun _ => True
theorem any_streams {pid} {S : Seats Γ} {g x} : Streams Any pid S g x := ⟨trivial, fun _ => trivial⟩
theorem any_kitted {pid} : Kitted (Γ := Γ) Any pid := fun _ => ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩
theorem nd_realO {g} : NoDraw (realO A P pid r x₀ kit places g) := (only_realO (U := Any) (fun _ _ => trivial) fun _ _ => ⟨any_streams, any_streams⟩).noDraw
theorem nd_count {s S x c g} : NoDraw (count (Γ := Γ) A s S x c g) := (only_count (U := Any) any_streams any_streams).noDraw
theorem nd_own [Zero α] {p} {x : Fin 3 → Three.Code Γ α} (h : ∀ g, NoDraw (x g)) : NoDraw (own p x) := noDraw_each fun g => noDraw_ite trivial (h g)
theorem nd_pieces : NoDraw (pieces pid P st) := (only_pieces (U := Any) any_kitted).noDraw
theorem nd_toldOf {told c n} : NoDraw (toldOf P pid st told c n) := (only_toldOf (U := Any) any_kitted).noDraw
theorem nd_tables {q s o} : NoDraw (do pure (tables s q o (← pieces pid P st) (← own q fun g => stream pid P.S g (.stage d))) : Three.Code Γ (Tables Γ)) :=
  noDraw_bind nd_pieces fun _ => noDraw_bind (nd_own fun _ => noDraw_stream _ _ _ _) fun _ => trivial
theorem nd_others {k T} : NoDraw (others β P pid d₁ k d st T) := noDraw_each fun q => noDraw_ite (nd_tables (P := sit P q)) trivial
theorem nd_close {n first T} : NoDraw (close β P pid d₁ n d₂ st first T) :=
  noDraw_bind (noDraw_elim trivial fun _ => noDraw_H _) fun _ => noDraw_bind (noDraw_H _) fun _ =>
    noDraw_bind (noDraw_each fun q => noDraw_ite (nd_tables (P := sit P q)) trivial) fun _ => trivial
theorem nd_counts : NoDraw (counts A P pid r kit places) := (only_counts (U := Any) (fun _ _ => trivial) fun _ _ _ _ => ⟨any_streams, any_streams⟩).noDraw
theorem nd_veils {g} : NoDraw (veils pid P d₂ places kit g) := (only_veils (U := Any) fun _ _ => any_streams).noDraw
theorem nd_begin {y rq} : NoDraw (begin (Γ := Γ) d₁ y rq) := (only_begin (U := Any) fun _ => trivial).noDraw

section
variable (G : (z : Ora .three Γ) → z.Ans) (A β e i P pid r x₀ d₁ d₂ places) (rq : Request Γ) (coin : Fin 3 → Key)
/-- The Claim of a Score, and the digest before the stage. -/
def startPair : Option (Told Γ) × Hash := match rq, (β.stages (i, d₁)).getLast?, (e.digs (i, d₁)).getLast? with
  | .later _ _ told, some y, some z => let c := Hop.eval G (toldOf P pid y.st told 0 y.st.places.length)
    (some c, G (pt (.claim z.d c.1 y.st.places.length 0 c.2)))
  | _, _, _ => (none, d₂)
def newDig : Dig Γ := ⟨coin, (startPair β e i P pid d₁ d₂ G rq).1, rq.sizes.1, rq.sizes.2, places,
  G (pt (.stage (startPair β e i P pid d₁ d₂ G rq).2 rq.sizes.1 rq.sizes.2 (places.map (·.2.2.ctilde))))⟩
/-- The tables at a closing on the digest D. -/
def closing (k kit : ℕ) (D : Hash) (T : Tables Γ) : Tables Γ :=
  let o := trueO G A P pid r x₀ kit places
  mend places.length (firstBit places.length (trueBit G A P pid r x₀ kit places)) (∑ q, share q o (Hop.eval G (others β P pid d₁ k D ⟨places, kit, o⟩ T) q)) T
end
variable (g : Table Γ) (w : Written Γ) (rq : Request Γ) (coin : Fin 3 → Key) (noted : (Fin 3 → Counts Γ) → Tables Γ → Books Γ)
theorem onG_byDigest : onG .late A g w (scoreByDigest tabled A β e i P pid r x₀ d₁ rq coin d₂ places noted) =
    let G := seen .late A g w; let z := newDig β e i P pid d₁ d₂ places G rq coin; let o := ownOf P.p (trueO G A P pid r x₀ rq.sizes.2 places)
    if SameStage e i d₁ z then (unif (Tables Γ)).map fun X =>
      let T := if ∀ q, q ≠ P.p → P.S q ≠ Γ.u → (e.digs (P.S q, d₁))[(β.stages (i, d₁)).length]?.map (·.d) = some z.d then
        closing A β P pid d₁ r x₀ places G (β.stages (i, d₁)).length rq.sizes.2 z.d (cut places.length X) else cut places.length X
      (some (o, T, noted o T, { e with digs := update e.digs (i, d₁) (e.digs (i, d₁) ++ [z]) }), w)
    else .pure (none, w) := by
  have st : onG .late A g w (match rq, (β.stages (i, d₁)).getLast?, (e.digs (i, d₁)).getLast? with
      | .later _ _ told, some y, some z => run do
        let c ← toldOf P pid y.st told 0 y.st.places.length; pure (some c, ← H (.claim z.d c.1 y.st.places.length 0 c.2))
      | _, _, _ => pure (none, d₂) : C Γ (Option (Told Γ) × Hash)) = .pure (startPair β e i P pid d₁ d₂ (seen .late A g w) rq, w) := by
    unfold startPair; split
    · rw [onG_run _ _ _ _ (noDraw_bind nd_toldOf fun _ => noDraw_bind (noDraw_H _) fun _ => noDraw_pure _)]; simp only [eval_bind, eval_pure, eval_H]
    · rfl
  simp only [scoreByDigest, onG_bind]
  refine (congrArg (PMF.bind · _) st).trans ?_
  simp only [onG_bind, PMF.pure_bind, onG_run _ _ _ _ (noDraw_H _), eval_H, onG_ite, onG_run _ _ _ _ (nd_own fun _ => nd_realO), eval_own,
    show tabled.tables = true from rfl, if_true, onG_sample, PMF.bind_map, onG_pure]
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  refine congrArg _ (funext fun X => ?_)
  simp only [comp_apply]
  by_cases c : ∀ q, q ≠ P.p → P.S q ≠ Γ.u → (e.digs (P.S q, d₁))[(β.stages (i, d₁)).length]?.map (·.d) = some (newDig β e i P pid d₁ d₂ places (seen .late A g w) rq coin).d
  · simp only [if_pos c]
    rw [if_pos (by exact c), onG_run _ _ _ _ (noDraw_bind (noDraw_each fun _ => nd_realO) fun _ => noDraw_bind (noDraw_each fun _ =>
      (only_staged (U := Any) fun _ _ _ => only_piece (fun _ => ⟨trivial, fun _ => trivial⟩) fun _ => trivial).noDraw) fun _ => noDraw_bind nd_others fun _ => noDraw_pure _)]
    simp only [PMF.pure_bind, eval_bind, eval_each, eval_pure]; rfl
  · simp only [if_neg c]; rw [if_neg (by exact c)]; rfl
theorem onG_stagedC [Zero α] {l : List γ} {x : Fin 64 → γ → C Γ α} {a : Fin 64 → γ → α} (h : ∀ k y, onG .late A g w (x k y) = .pure (a k y, w)) :
    onG .late A g w (stagedC l x) = .pure (fun k => l[k.val]?.elim 0 (a k), w) := onG_each _ _ _ _ fun k => by cases l[k.val]? <;> simp [h]
theorem onG_countOf {s S x c q} : onG .late A g w (countOf named A s S x c q) = .pure (Hop.eval (seen .late A g w) (count A s S x c q), w) := by
  rw [countOf, if_neg (by simp [show named.direct = false from rfl]), onG_run _ _ _ _ nd_count]
theorem onG_byName (S : Seated .three P.S) : onG .late A g w (scoreByName named A β e i P pid r x₀ d₁ rq d₂ places noted) =
    let G := seen .late A g w; let o := namedOf P.S P.p (trueO G A P pid r x₀ rq.sizes.2 places); let k := (β.stages (i, d₁)).length
    (unif (Tables Γ)).map fun X => let T := cut places.length X
      (if (noted o T).Closes P.S d₁ k rq then
        let st : Stage Γ := ⟨places, rq.sizes.2, (noted o T).shown P.S d₁ k o⟩
        let first := firstBit places.length (trueBit G A P pid r x₀ rq.sizes.2 places)
        let y := Hop.eval G (close (noted o T) P pid d₁ rq.sizes.1 d₂ st first T)
        if ∀ q, q ≠ P.p → P.S q ≠ Γ.u → (β.stages (P.S q, d₁))[k]?.map (·.st.places) = some places then
          some (o, y.2, { noted o y.2 with closed := update β.closed d₁ (β.closed d₁ ++ [⟨y.1, st, first⟩]) }, e) else none
      else some (o, T, noted o T, e), w) := by
  have bits : onG .late A g w (firstBit places.length <$> stagedC places fun m x => verdictOf named A (allOf r x₀) P.S x.2.1 x.2.2.c (run (F (.number pid (rq.sizes.2 + m))))) =
      .pure (firstBit places.length (trueBit (seen .late A g w) A P pid r x₀ rq.sizes.2 places), w) := by
    rw [onG_map, onG_stagedC g w (a := fun m x => Γ.ρ.verdict (seen .late A g w (ky (.number pid (rq.sizes.2 + m)))) 0
      ((∑ q, Hop.eval (seen .late A g w) (count A (allOf r x₀) P.S x.2.1 x.2.2.c q) : ℤ) + Γ.ρ.lo)) fun k y => by
        simp only [verdictOf, onG_bind, onG_each _ _ _ _ fun _ => onG_countOf g w, PMF.pure_bind, onG_run _ _ _ _ (noDraw_F _), eval_F, onG_pure], PMF.pure_map]
    refine congrArg (fun b => PMF.pure (b, w)) (firstBit_congr fun m hm => ?_)
    rw [trueBit_eq _ _ _ _ _ _ _ _ (List.getElem?_eq_getElem hm)]; simp only [List.getElem?_eq_getElem hm, Option.elim]
  have more {α : Type} (k : Counts Γ → C Γ α) : onG .late A g w (if (named.bare = true ∨ ¬ Hidden P.S P.p) then pure 0 >>= k else (stagedC places fun _ x =>
      (fun c : ℤ => (c : Γ.ρ.Circle)) <$> countOf named A (allOf r x₀) P.S x.2.1 x.2.2.c P.p) >>= k) = onG .late A g w (k (if Hidden P.S P.p then
        fun m : Fin 64 => places[m.val]?.elim 0 fun x => ((Hop.eval (seen .late A g w) (count A (allOf r x₀) P.S x.2.1 x.2.2.c P.p) : ℤ) : Γ.ρ.Circle) else 0)) := by
    by_cases h : Hidden P.S P.p
    · rw [if_neg (by simp [h, show named.bare = false from rfl]), if_pos h, onG_bind, onG_stagedC g w fun _ _ => by rw [onG_map, onG_countOf, PMF.pure_map], PMF.pure_bind]
    · rw [if_pos (.inr h), if_neg h, pure_bind]
  simp only [scoreByName, onG_bind, onG_run _ _ _ _ nd_counts, PMF.pure_bind]
  rw [more]
  simp only [show update (Hop.eval _ (counts A P pid r rq.sizes.2 places)) P.p _ = _ from counts_named (seen .late A g w) A P pid r x₀ rq.sizes.2 places S P.p _ rfl,
    onG_bind, onG_sample, PMF.bind_map, show named.direct = false from rfl, show named.bare = false from rfl, Bool.false_eq_true, if_false]
  refine congrArg _ (funext fun X => ?_)
  simp only [comp_apply, onG_ite, onG_bind, bits, PMF.pure_bind, onG_run _ _ _ _ nd_close, onG_pure]
  split_ifs <;> rfl
end Ogive.Three.Proof.Naming
