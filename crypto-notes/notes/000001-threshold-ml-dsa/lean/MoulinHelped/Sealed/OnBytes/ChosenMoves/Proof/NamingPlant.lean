import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.NamingPlantBase
/-! # Names may be drawn ahead and used in order -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Naming
open Classical Finset Function Common Common.Hop
open MoulinHelped.Sessions (pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
open MoulinMajority.Linking.Guess (put put_self put_ne)
variable {G : Setup} {M : ℕ} {late : Bool} {u : Shelf G} {rids : List Dig} {sown : List (Sown G)} {S : Finset Dig} {S' : Finset (Sown G)}
  {T T' : Tab (Below₀ G)}

/-- The two games agree on p from tied states. -/
def Even (M : ℕ) (late : Bool) (p : Prog (Ser G) Ser.Ans Bool) (S : Finset Dig) (S' : Finset (Sown G)) : Prop := ∀ u rids sown T T',
  Tied u rids sown S S' T T' → Key.lv (law₀ G) (ser late) (fun a _ => indB a) p u T =
    avg (unif (Names G M)) fun f => worth (law₀ G) (numbered late) (fun a _ => indB a) p ⟨merged T rids sown f, u, rids, sown⟩ T'
variable {x : Ser G} {k : x.Ans → Prog (Ser G) Ser.Ans Bool}
/-- The mean after the answer o. -/
abbrev onward (late : Bool) (k : x.Ans → Prog (Ser G) Ser.Ans Bool) (T' : Tab (Below₀ G)) (o : Op (Below₀ G) (x.Ans × Held G M)) : ℝ≥0∞ :=
  o.val (law₀ G) T' fun r T => worth (law₀ G) (numbered late) (fun a _ => indB a) (k r.1) r.2 T
theorem even_now (ih : ∀ r, Even M late (k r) S S') (h : Tied u rids sown S S' T T') (a : x.Ans) :
    after (law₀ G) (ser late) (fun a _ => indB a) k (.ret (a, u)) T =
      avg (unif (Names G M)) fun f => onward late k T' (.now (a, ⟨merged T rids sown f, u, rids, sown⟩)) := ih a u rids sown T T' h
theorem even_one (ih : ∀ r, Even M late (k r) S S') (h : Tied u rids sown S S' T T') (z : Cell G ⊕ Ora) (n : ¬ IsName z) (g : Below₀ G z → x.Ans) :
    after (law₀ G) (ser late) (fun a _ => indB a) k (.ask z fun y => .ret (g y, u)) T =
      avg (unif (Names G M)) fun f => onward late k T' (.one z fun y => (g y, ⟨merged T rids sown f, u, rids, sown⟩)) := by
  rw [after_ask]
  refine Eq.trans ?_ (Key.avg_cell (μ := law₀ G) (T := T') _ z fun f y T₁ =>
    worth (law₀ G) (numbered late) (fun a _ => indB a) (k (g y)) ⟨merged T rids sown f, u, rids, sown⟩ T₁).symm
  refine cell_same (h.same z n) fun y => ?_
  rw [← merged_put n y]
  exact ih (g y) u rids sown _ _ (h.put n y)
theorem even_ask (h : Tied u rids sown S S' T T') (p : Spot G) {k : p.Ans → Prog (Ser G) Ser.Ans Bool} (ih : ∀ r, Even M true (k r) S S') :
    after (law₀ G) (ser true) (fun a _ => indB a) (x := .aid (.ask p)) k (up₀ ((·, u) <$> u.ask p)) T =
      avg (unif (Names G M)) fun f => onward (x := .aid (.ask p)) true k T' (u.meets ⟨merged T rids sown f, u, rids, sown⟩ p) := by
  have one (c : Cell G) (n : ¬ IsName (.inl c)) (g : c.Ans → p.Ans) := even_one (x := .aid (.ask p)) ih h (.inl c) n g
  have base := one (.base p) id id
  cases p with
  | streams rk a =>
    simp only [Shelf.ask, Shelf.meets, h.streams, way]
    cases u.keys.find? _
    exacts [one (.base (.streams rk a)) id id, one (.streams ..) id id]
  | bindKey rk rid p =>
    simp only [Shelf.ask, Shelf.meets]
    cases u.keys.find? _
    exacts [one (.base (.bindKey rk rid p)) id id, one (.bindKey _ rid _) id id]
  | bindSeed y n i c =>
    simp only [Shelf.ask, Shelf.meets]
    cases u.seed y i c
    exacts [one (.base (.bindSeed y n i c)) id id, one (.bindSeed _ c) id id]
  | dither y rid salt i c =>
    simp only [Shelf.ask, Shelf.meets]
    cases u.seed y i c with
    | none => exact one (.base (.dither y rid salt i c)) id id
    | some z =>
      by_cases e : rid = z.rid
      · subst e; simp only [Option.elim, if_true, Shelf.dither, h.dithers]; exact one (.dither z salt c) id id
      · simp only [Option.elim, if_neg e]; exact one (.dither _ salt c) id id
  | _ => exact base

theorem even (p : Prog (Ser G) Ser.Ans Bool) : ∀ S S', Law.Calls Ser.barred p 0 → Few Ser.rid p S M → Few Ser.sown p S' M → Even M late p S S' := by
  induction p with
  | ret a => exact fun _ _ _ _ _ _ _ _ _ _ _ => by simp only [Key.lv_ret, worth_ret, Key.avg_const]
  | draw q k ih =>
    intro S S' c f f' u rids sown T T' h
    simp only [Key.lv_draw, worth_draw]; rw [Key.avg_comm]
    exact le_antisymm (avg_le_avg fun b m => (ih b S S' (c b m) (f b m) (f' b m) _ _ _ _ _ h).le)
      (avg_le_avg fun b m => (ih b S S' (c b m) (f b m) (f' b m) _ _ _ _ _ h).ge)
  | ask x k ih =>
    intro S S' c f f' u rids sown T T' h
    have ih (r) := ih r _ _ (by simpa using c.2 r) (f r) (f' r)
    have few := few_le _ _ (f (Classical.arbitrary _)); have few' := few_le _ _ (f' (Classical.arbitrary _))
    simp only [worth_ask]
    show after (law₀ G) (ser late) (fun a _ => indB a) k (ser late x u) T =
      avg (unif (Names G M)) fun f => onward late k T' (numbered late x ⟨merged T rids sown f, u, rids, sown⟩)
    rcases x with (c' | p | ⟨rid, p⟩ | ⟨rid, p⟩ | ⟨y, c'⟩ | ⟨y, c'⟩ | ⟨y, y', c'⟩ | ⟨y, salt, c'⟩ | _ | _) | ⟨rid, a, b⟩ | y | z | z | ⟨rid, p⟩
    · refine even_one ih h (.inl c') (fun n => ?_) id
      have : ¬ Barred c' := by simpa [Ser.barred] using c.1
      cases c' <;> first | exact n | exact this trivial
    · cases late
      exacts [even_one ih h (.inl (.base p)) id id, even_ask h p ih]
    · by_cases s : Shut p
      swap
      · simp only [ser, Aid.under, Aid.serve, numbered, s, not_false_eq_true, or_true, if_true, if_false]
        exact even_now ih (h.mono (sub_ins ..) (Finset.Subset.refl _)) 0
      obtain ⟨h, e, j, ej, ej'⟩ := h.enter rid few
      rw [← e]
      simp only [ser, Aid.under, Aid.serve, numbered, s, not_true, or_false, if_true, ej, Option.elim]
      cases late
      · exact key_fixed (late := false) (fin := fun a _ => indB a) (x := .aid (.bindKey rid p)) (k := k)
          (F := fun g => onward (x := .aid (.bindKey rid p)) false k T' (at₁ (.base (.bindKey (g (.inl (j, p))) rid (nums none ∅ p.1 p.2))) ⟨g, u, enter M rids rid, sown⟩)) h ej' p
          (fun n => .ask (.inl (.base (.bindKey n rid (nums none ∅ p.1 p.2)))) fun r => .ret (r, u)) fun n T₁ h₁ w => by
            refine (even_one ih h₁ (.inl (.base (.bindKey n rid (nums none ∅ p.1 p.2)))) id id).trans (congrArg _ (funext fun f => ?_))
            rw [← w f]; rfl
      · exact even_one ih h (.inl (.bindKey rid rid p)) id id
    · by_cases s : Shut p
      swap
      · simp only [ser, Aid.under, Aid.serve, numbered, s, if_false]
        exact even_now ih (h.mono (sub_ins ..) (Finset.Subset.refl _)) 0
      obtain ⟨h, e, j, ej, ej'⟩ := h.enter rid few
      rw [← e]
      simp only [ser, Aid.under, Aid.serve, numbered, s, if_true, ej, Option.elim]
      exact key_fixed (F := fun g => onward (x := .aid (.showKey rid p)) late k T'
          (.now (g (.inl (j, p)), ⟨g, { u with keys := u.keys ++ [(rid, p, g (.inl (j, p)))] }, _, sown⟩))) h ej' p _
        fun n T₁ h₁ w => by simp only [w]; exact even_now (u := { u with keys := u.keys ++ [(rid, p, n)] }) ih { h₁ with } n
    · by_cases s : u.Free y
      swap
      · simp only [ser, Aid.under, Aid.serve, numbered, s, not_false_eq_true, or_true, if_true, if_false]
        exact even_now ih (h.mono (Finset.Subset.refl _) (sub_ins ..)) 0
      cases late
      · obtain ⟨j, ej, w⟩ := seeds_fixed (late := false) (fin := fun a _ => indB a) (x := .aid (.bindSeed y c')) (k := k)
          (F := fun g => onward (x := .aid (.bindSeed y c')) false k T' (numbered false (.aid (.bindSeed y c')) ⟨g, u, rids, sown⟩)) h s few'
          fun v => .ask (.inl (.base (.bindSeed (v c') y.nonce (G.point y.i) c'))) fun r => .ret (r, { u with sown := u.sown ++ [(y, v)] })
        simp only [ser, Aid.under, s, not_true, Bool.false_eq_true, or_false, if_false]
        refine w fun v T₁ h₁ w => ?_
        simp only [numbered, s, if_true, ej, Option.elim, Bool.false_eq_true, if_false]
        refine (even_one ih h₁ (.inl (.base (.bindSeed (v c') y.nonce (G.point y.i) c'))) id id).trans (congrArg _ (funext fun f => ?_))
        rw [show v = _ from funext fun c => (w f c).symm]; rfl
      · obtain ⟨j, ej, w⟩ := seeds_fixed (late := true) (fin := fun a _ => indB a) (x := .aid (.bindSeed y c')) (k := k)
          (F := fun g => onward (x := .aid (.bindSeed y c')) true k T' (numbered true (.aid (.bindSeed y c')) ⟨g, u, rids, sown⟩)) h s few'
          fun v => .ask (.inl (.bindSeed y c')) fun r => .ret (r, { u with sown := u.sown ++ [(y, v)] })
        simp only [ser, Aid.under, Aid.serve, s, true_or, if_true]
        refine w fun v T₁ h₁ w => ?_
        simp only [numbered, s, if_true, ej, Option.elim, w]
        exact even_one ih h₁ (.inl (.bindSeed y c')) id id
    · simp only [ser, Aid.under, Aid.serve, numbered]
      cases u.sown.lookup y with
      | none => exact even_now ih h 0
      | some v => exact even_now (u := { u with released := (y.i, y.rid, c') :: u.released }) ih { h with } (v c')
    · exact even_now ih h _
    · simp only [ser, Aid.under, Aid.serve, numbered, Shelf.dither, h.dithers]
      cases u.sown.lookup y with
      | none => cases late <;> exact even_now ih h 0
      | some v =>
        cases late
        exacts [even_one ih h (.inl (.base (.dither (v c') y.rid salt (G.point y.i) c'))) id id, even_one ih h (.inl (.dither y salt c')) id id]
    · exact even_now ih h ()
    · exact even_now ih h ()
    · by_cases s : Shut (pairOf a b)
      swap
      · simp only [ser, numbered, s, not_false_eq_true, or_true, if_true, if_false]
        exact even_one ih (h.mono (sub_ins ..) (Finset.Subset.refl _)) (.inl (.streams rid a b)) id id
      obtain ⟨h, e, j, ej, ej'⟩ := h.enter rid few
      rw [← e]
      simp only [ser, numbered, s, not_true, or_false, if_true, ej, Option.elim]
      cases late
      · exact key_fixed (late := false) (fin := fun a _ => indB a) (x := .table rid a b) (k := k)
          (F := fun g => onward (x := .table rid a b) false k T' (at₁ (.base (.streams (g (.inl (j, pairOf a b))) (nums none ∅ a b))) ⟨g, u, enter M rids rid, sown⟩))
          h ej' _ (fun n => .ask (.inl (.base (.streams n (nums none ∅ a b)))) fun r => .ret (r, u)) fun n T₁ h₁ w => by
            refine (even_one ih h₁ (.inl (.base (.streams n (nums none ∅ a b)))) id id).trans (congrArg _ (funext fun f => ?_))
            rw [← w f]; rfl
      · exact even_one ih h (.inl (.streams rid a b)) id id
    · exact even_now ih h _
    · exact even_one ih h (.inr z) id id
    · exact even_one ih h (.inr z) id id
    · exact even_one ih h (.inl (.lane rid p)) id id
theorem planted : Planted := fun G M B late h => by
  have e := even (late := late) (B ()) ∅ ∅ h.cells h.rids h.sown {} [] [] (fun _ => none) (fun _ => none)
    ⟨.nil, nofun, .nil, nofun, fun _ _ _ => rfl, fun _ _ _ _ => rfl, nofun, nofun, fun _ _ => rfl, rfl, rfl⟩
  have m : merged (G := G) (M := M) (fun _ => none) [] [] = id := funext fun f => funext fun a => by cases a <;> rfl
  rw [m] at e
  rw [serGame, chance_on]
  exact congrArg ENNReal.toReal ((Key.lazy_end (B ()) fun a _ => a).trans e)
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Naming
