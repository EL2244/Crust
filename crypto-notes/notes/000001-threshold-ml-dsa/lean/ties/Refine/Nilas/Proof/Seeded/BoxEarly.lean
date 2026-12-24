import Refine.Nilas.Proof.Seeded.BoxLayers
/-! # The real box is the early world of the first step -/
noncomputable section
namespace Refine.Nilas.Seeded
open Common Common.Hop Rust Classical Function Refine.Nilas.Code
open Rime.Keygen.Shown (any)

theorem put_split {o : ℕ} {z : Bytes} (h : Long o z) : put o (split o z).1 (split o z).2 = z := by
  have l : (z.take o).length = o := List.length_take_of_le (by unfold Long at h; omega)
  have e : List.ofFn (fix 64 (z.drop o)) = (z.drop o).take 64 := by
    refine List.ext_getElem (by unfold Long at h; rw [List.length_ofFn, List.length_take, List.length_drop]; omega) fun i h1 h2 => ?_
    rw [List.getElem_ofFn, List.getElem_take, fix, List.getD_eq_getElem]
  rw [put, split, e, List.take_left' l, List.drop_left' l, ← List.drop_drop, List.append_assoc, List.take_append_drop,
    List.take_append_drop]
theorem long_put {o : ℕ} (n : Dig) {r : Bytes} (h : o ≤ r.length) : Long o (put o n r) := by
  rw [Long, put, List.length_append, List.length_append, List.length_ofFn, List.length_take_of_le h]; omega
theorem split_put {o : ℕ} (n : Dig) {r : Bytes} (h : o ≤ r.length) : split o (put o n r) = (n, r) := by
  have l : (r.take o).length = o := List.length_take_of_le h
  rw [split, put, List.append_assoc, List.drop_left' l, List.take_left' l, ← List.drop_drop, List.drop_left' l,
    List.drop_left' List.length_ofFn, List.take_append_drop]
  refine Prod.ext (funext fun i => ?_) rfl
  show (List.ofFn n ++ r.drop o).getD i 0 = n i
  rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getD_eq_getElem _ _
    (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]

variable (weak : Bool) (K : ℕ)
abbrev Wide1 := Cell ⊕ Keyed.Cell Dig (Fin K) Bytes
abbrev Wide1.Ans : Wide1 K → Type := Two Cell.Ans (Keyed.Cell.Ans Y1)
def earlyHost : (c : KC1 K) → Unit → Prog (Keyed.Cell Dig (Fin K) Bytes) (Keyed.Cell.Ans Y1) (KR1 K c × Unit)
  | .ask n x, s => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.name h) fun n => .ask (.base n x) fun y => .ret (y, s)
  | .show h, s => .ask (.name h) fun n => .ret (n, s)
theorem early_eq : Keyed.early (N := Dig) (any (H := Fin K)) law1 =
    Hop.box (Keyed.Cell.law law1) () (earlyHost K) fun _ => True := by
  unfold Keyed.early; congr 1; funext c s; cases c <;> rfl
/-- Where each cell of the real box lies. -/
def spotAt : Cell → Wide1 K
  | .inl z => if ¬ z.1 ∧ Long (place weak false) z.2 then
      .inr (.base (split (place weak false) z.2).1 (split (place weak false) z.2).2) else .inl (.inl z)
  | .inr h => if hh : h < K then .inr (.name ⟨h, hh⟩) else .inl (.inr h)
theorem ans_spotAt (z : Cell) : Wide1.Ans K (spotAt weak K z) = z.Ans := by
  cases z <;> simp only [spotAt] <;> split <;> rfl
theorem spotAt_inj : Injective (spotAt weak K) := by
  rintro (⟨b, z⟩ | h) (⟨b', z'⟩ | h') e <;> simp only [spotAt] at e <;> split_ifs at e with c c' <;> try cases e
  all_goals try rfl
  obtain ⟨e1, e2⟩ := Keyed.Cell.base.inj (Sum.inr.inj e)
  rw [← put_split c.2, ← put_split c'.2, e1, e2, Bool.eq_false_iff.2 c.1, Bool.eq_false_iff.2 c'.1]
def route (z : Cell) : Prog (Wide1 K) (Wide1.Ans K) z.Ans := cast (ans_spotAt weak K z) <$> call (spotAt weak K z)
theorem cast_at {T : Type} {w w' : Wide1 K} (e : w = w') (h : Wide1.Ans K w = T) (h' : Wide1.Ans K w' = T) :
    (cast h <$> call w : Prog (Wide1 K) (Wide1.Ans K) T) = cast h' <$> call w' ∧
    (laws Cell.law (Keyed.Cell.law law1) w).map (cast h) = (laws Cell.law (Keyed.Cell.law law1) w').map (cast h') := by
  subst e; exact ⟨rfl, rfl⟩
theorem law_spotAt (z : Cell) : (laws Cell.law (Keyed.Cell.law law1) (spotAt weak K z)).map (cast (ans_spotAt weak K z)) = z.law := by
  rcases z with z | h
  · by_cases c : ¬ z.1 ∧ Long (place weak false) z.2
    · exact (cast_at K (if_pos c) _ rfl).2.trans (PMF.map_id _)
    · exact (cast_at K (if_neg c) _ rfl).2.trans (PMF.map_id _)
  · by_cases c : h < K
    · exact (cast_at K (dif_pos c) _ rfl).2.trans (PMF.map_id _)
    · exact (cast_at K (dif_neg c) _ rfl).2.trans (PMF.map_id _)
theorem route_long {b : Bool} {z : Bytes} (c : ¬ b ∧ Long (place weak false) z) : route weak K (.inl (b, z)) =
    .ask (.inr (.base (split (place weak false) z).1 (split (place weak false) z).2)) .ret := (cast_at K (if_pos c) _ rfl).1
theorem route_short {b : Bool} {z : Bytes} (c : ¬ (¬ b ∧ Long (place weak false) z)) : route weak K (.inl (b, z)) =
    .ask (.inl (.inl (b, z))) .ret := (cast_at K (if_neg c) _ rfl).1
theorem route_name {h : ℕ} (c : h < K) : route weak K (.inr h) = .ask (.inr (.name ⟨h, c⟩)) .ret := (cast_at K (dif_pos c) _ rfl).1

theorem early_step (x : Ask) (d : Desk) : Law.nest (host1 weak K) (under Cell.Ans (earlyHost K)) x (d, ()) =
    (fun r => (r.1, r.2, ())) <$> (realHost weak K x d).via (route weak K) := by
  rcases x with ⟨b, z⟩ | ⟨h, r⟩ | ⟨ℓ, r⟩ | h <;> simp only [Law.nest, host1, realHost]
  · by_cases c : ¬ b ∧ Long (place weak false) z
    · rw [if_pos c, Prog.via, route_long weak K c]; rfl
    · rw [if_neg c, Prog.via, route_short weak K c]; rfl
  · by_cases v : d.Share weak K h r
    · rw [dif_pos v, if_pos v, Prog.via, route_name weak K v.2.1]
      refine congrArg (Prog.ask _) (funext fun n => ?_)
      show _ = _ <$> Prog.via _ (Prog.ask _ _)
      rw [Prog.via, route_long weak K ⟨by simp, long_put n v.2.2.1⟩, split_put n v.2.2.1]; rfl
    · rw [dif_neg v, if_neg v]; rfl
  · by_cases v : d.Nonce ℓ r
    · rw [if_pos v, if_pos v, Prog.via, route_short weak K (by simp)]; rfl
    · rw [if_neg v, if_neg v]; rfl
  · by_cases v : h < K
    · rw [dif_pos v, if_pos v, Prog.via, route_name weak K v]; rfl
    · rw [dif_neg v, if_neg v]; rfl
theorem serve_unit {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type} {H : (x : Q) → σ × Unit → Prog Z V (R x × σ × Unit)}
    {h : (x : Q) → σ → Prog Z V (R x × σ)} (e : ∀ x s, H x (s, ()) = (fun r => (r.1, r.2, ())) <$> h x s)
    (f : α × σ × Unit → Prog Z V β) (p : Prog Q R α) (s : σ) :
    p.serve H (s, ()) >>= f = p.serve h s >>= fun r => f (r.1, r.2, ()) := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    show (H x (s, ()) >>= fun r => (k r.1).serve H r.2) >>= f = (h x s >>= fun r => (k r.1).serve h r.2) >>= _
    rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, e, bind_map_left]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem earlyEq : EarlyEq := fun weak K B => by
  rw [early_eq, Hop.box, comp_on, real, Hop.box, ← on_via (ν' := laws Cell.law (Keyed.Cell.law law1)) (route weak K)
    fun p => Hop.tables.1 _ _ _ _ _ _ _ (spotAt weak K) _ p (spotAt_inj weak K) (law_spotAt weak K), chance_on, chance_on]
  exact congrArg (fun p => (lazy _ p (fun _ => none) true).toReal)
    (serve_unit (early_step weak K) (fun r => pure (r.1 && @decide True (Classical.propDecidable _))) (B ()) ⟨[], [], []⟩).symm
end Refine.Nilas.Seeded
