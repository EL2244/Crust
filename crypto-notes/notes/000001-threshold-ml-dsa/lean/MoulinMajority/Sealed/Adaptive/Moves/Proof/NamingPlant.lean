import MoulinMajority.Sealed.Adaptive.Moves.Proof.NamingPlantBase
/-! # Names may be drawn ahead and used in order -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Naming
open Classical Finset Function Common Common.Hop
open MoulinMajority.Adaptive.Sessions (pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {M : ℕ} {late : Bool} {u : Shelf G} {rids : List Dig} {sown : List (Sown G)} {S : Finset Dig} {S' : Finset (Sown G)}
  {T T' : Tab (Below₀ G)}

/-- The two games agree on p from tied states. -/
def Even (M : ℕ) (late : Bool) (p : Prog (Ser G) Ser.Ans Bool) (S : Finset Dig) (S' : Finset (Sown G)) : Prop := ∀ u rids sown T T',
  Tied u rids sown S S' T T' → Key.lv (law₀ G) (ser late) (fun a _ => indB a) p u T =
    avg (unif (Names G M)) fun f => worth (law₀ G) (numbered late) (fun a _ => indB a) p ⟨merged T u.listed rids sown f, u, rids, sown⟩ T'
variable {x : Ser G} {k : x.Ans → Prog (Ser G) Ser.Ans Bool}
/-- The mean after the answer o. -/
abbrev onward (late : Bool) (k : x.Ans → Prog (Ser G) Ser.Ans Bool) (T' : Tab (Below₀ G)) (o : Op (Below₀ G) (x.Ans × Held G M)) : ℝ≥0∞ :=
  o.val (law₀ G) T' fun r T => worth (law₀ G) (numbered late) (fun a _ => indB a) (k r.1) r.2 T
theorem even_now (ih : ∀ r, Even M late (k r) S S') (h : Tied u rids sown S S' T T') (a : x.Ans) :
    after (law₀ G) (ser late) (fun a _ => indB a) k (.ret (a, u)) T =
      avg (unif (Names G M)) fun f => onward late k T' (.now (a, ⟨merged T u.listed rids sown f, u, rids, sown⟩)) := ih a u rids sown T T' h
theorem even_one (ih : ∀ r, Even M late (k r) S S') (h : Tied u rids sown S S' T T') (z : Cell G ⊕ Ora) (n : Spare u sown z) (g : Below₀ G z → x.Ans) :
    after (law₀ G) (ser late) (fun a _ => indB a) k (.ask z fun y => .ret (g y, u)) T =
      avg (unif (Names G M)) fun f => onward late k T' (.one z fun y => (g y, ⟨merged T u.listed rids sown f, u, rids, sown⟩)) := by
  rw [after_ask]
  refine Eq.trans ?_ (Key.avg_cell (μ := law₀ G) (T := T') _ z fun f y T₁ =>
    worth (law₀ G) (numbered late) (fun a _ => indB a) (k (g y)) ⟨merged T u.listed rids sown f, u, rids, sown⟩ T₁).symm
  refine cell_same (h.same z n.no) fun y => ?_
  rw [← merged_put n y]
  exact ih (g y) u rids sown _ _ (h.put n y)
theorem even_ask (h : Tied u rids sown S S' T T') (p : Spot G) {k : p.Ans → Prog (Ser G) Ser.Ans Bool} (ih : ∀ r, Even M true (k r) S S') :
    after (law₀ G) (ser true) (fun a _ => indB a) (x := .aid (.ask p)) k (up₀ ((·, u) <$> u.ask p)) T =
      avg (unif (Names G M)) fun f => onward (x := .aid (.ask p)) true k T' (u.meets ⟨merged T u.listed rids sown f, u, rids, sown⟩ p) := by
  have one (c : Cell G) (n : Spare u sown (.inl c)) (g : c.Ans → p.Ans) := even_one (x := .aid (.ask p)) ih h (.inl c) n g
  have base := one (.base p) trivial id
  cases p with
  | streams rk a =>
    simp only [Shelf.ask, Shelf.meets, h.streams, way]
    cases u.keys.find? _
    exacts [one (.base (.streams rk a)) trivial id, one (.streams ..) trivial id]
  | bindKey rk rid p =>
    simp only [Shelf.ask, Shelf.meets]
    cases u.keys.find? _
    exacts [one (.base (.bindKey rk rid p)) trivial id, one (.bindKey _ rid _) trivial id]
  | bindSeed y n i c =>
    simp only [Shelf.ask, Shelf.meets]
    cases u.seed y i c
    exacts [one (.base (.bindSeed y n i c)) trivial id, one (.bindSeed _ c) trivial id]
  | dither y rid salt i c =>
    simp only [Shelf.ask, Shelf.meets]
    cases u.seed y i c with
    | none => exact one (.base (.dither y rid salt i c)) trivial id
    | some z =>
      by_cases e : rid = z.rid
      · subst e; simp only [Option.elim, if_true, Shelf.dither, h.dithers]; exact one (.dither z salt c) trivial id
      · simp only [Option.elim, if_neg e]; exact one (.dither _ salt c) trivial id
  | _ => exact base
theorem listed_iff (rid p) : u.Listed rid p ↔ Within u.listed rid p := Iff.rfl
/-- The seeds of a fallen party are names that the table has fixed, or no names. -/
theorem even_seeds (h : Tied u rids sown S S' T T') (few : #S' ≤ M) {i r th} (a : i ∈ u.fallen) {k : (Fin 64 → Dig) → Prog (Ser G) Ser.Ans Bool}
    (ih : ∀ r, Even M late (k r) S S') :
    after (law₀ G) (ser late) (fun a _ => indB a) (x := .aid (.seedsOf i r th)) k (.ask (.inl (.seeds i r th)) fun y => .ret (y, u)) T =
      avg (unif (Names G M)) fun f => onward (x := .aid (.seedsOf i r th)) late k T'
        (numbered late (.aid (.seedsOf i r th)) ⟨merged T u.listed rids sown f, u, rids, sown⟩) := by
  simp only [numbered, if_pos a]
  cases e : sownAt M sown i r th with
  | none =>
    refine even_one (x := .aid (.seedsOf i r th)) ih h (.inl (.seeds i r th)) ⟨fun x m w => ?_, a⟩ id
    cases o : sown.find? fun x => (x.i, x.s, x.th) = (i, r, th) with
    | none => exact List.find?_eq_none.1 o x m (decide_eq_true w)
    | some y =>
      obtain ⟨j, v, -⟩ := numbers h.snd h.ssub few (List.mem_of_find?_eq_some o)
      rw [sownAt, o, Option.bind_some, v] at e; cases e
  | some j =>
    obtain ⟨y, m, w⟩ := sownAt_some e
    cases w
    obtain ⟨v, -, c⟩ := h.mem' y (List.mem_of_getElem? m)
    rw [after_ask, Key.cell, c]
    refine (even_now (x := .aid (.seedsOf y.i y.s y.th)) ih h v).trans (congrArg _ (funext fun f => ?_))
    simp only [Option.elim_some, merged, fixedAt, m, Option.bind_some, if_true, c, Option.map_some, Option.getD_some]

theorem even (p : Prog (Ser G) Ser.Ans Bool) : ∀ S S', Law.Calls Ser.barred p 0 → MoulinMajority.Sealed.Few Ser.rid p S M → MoulinMajority.Sealed.Few Ser.sown p S' M →
    Even M late p S S' := by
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
    have few := MoulinMajority.Sealed.Few.le _ _ (f (Classical.arbitrary _)); have few' := MoulinMajority.Sealed.Few.le _ _ (f' (Classical.arbitrary _))
    simp only [worth_ask]
    show after (law₀ G) (ser late) (fun a _ => indB a) k (ser late x u) T =
      avg (unif (Names G M)) fun f => onward late k T' (numbered late x ⟨merged T u.listed rids sown f, u, rids, sown⟩)
    rcases x with x | ⟨rid, a, b⟩ | rid | y | z | z
    · cases x with
      | cell c' =>
        refine even_one ih h (.inl c') ?_ id
        have : ¬ Barred c' := by simpa [Ser.barred] using c.1
        cases c' <;> first | trivial | exact (this trivial).elim
      | ask p =>
        cases late
        exacts [even_one ih h (.inl (.base p)) trivial id, even_ask h p ih]
      | list rid A =>
        obtain ⟨h', e⟩ := h.list rid A few
        have : ser late (.aid (.list rid A)) u = .ret ((), { u with listed := listing u.listed u.fallen rid A }) := by
          simp only [ser, Aid.under, Aid.serve, listing]; split <;> rfl
        rw [this, ← e]
        exact even_now ih h' ()
      | bindKey rid p =>
        by_cases s : Within u.listed rid p
        swap
        · simp only [ser, Aid.under, Aid.serve, numbered, listed_iff, s, not_false_eq_true, or_true, if_true, if_false]
          exact even_now ih h 0
        obtain ⟨j, ej, ej'⟩ := numbers h.rnd h.rsub few (h.listed rid p s)
        simp only [ser, Aid.under, Aid.serve, numbered, listed_iff, s, not_true, or_false, if_true, ej, Option.elim]
        cases late
        · exact key_fixed (late := false) (fin := fun a _ => indB a) (x := .aid (.bindKey rid p)) (k := k)
            (F := fun g => onward (x := .aid (.bindKey rid p)) false k T' (at₁ (.base (.bindKey (g (.inl (j, p))) rid (nums none ∅ p.1 p.2))) ⟨g, u, rids, sown⟩)) h ej' s
            (fun n => .ask (.inl (.base (.bindKey n rid (nums none ∅ p.1 p.2)))) fun r => .ret (r, u)) fun n T₁ h₁ w => by
              refine (even_one ih h₁ (.inl (.base (.bindKey n rid (nums none ∅ p.1 p.2)))) trivial id).trans (congrArg _ (funext fun f => ?_))
              rw [← w f]; rfl
        · exact even_one ih h (.inl (.bindKey rid rid p)) trivial id
      | showKey rid p =>
        by_cases s : Within u.listed rid p
        swap
        · simp only [ser, Aid.under, Aid.serve, numbered, listed_iff, s, if_false]
          exact even_now ih h 0
        obtain ⟨j, ej, ej'⟩ := numbers h.rnd h.rsub few (h.listed rid p s)
        simp only [ser, Aid.under, Aid.serve, numbered, listed_iff, s, if_true, ej, Option.elim]
        exact key_fixed (F := fun g => onward (x := .aid (.showKey rid p)) late k T'
            (.now (g (.inl (j, p)), ⟨g, { u with keys := u.keys ++ [(rid, p, g (.inl (j, p)))] }, _, sown⟩))) h ej' s _
          fun n T₁ h₁ w => by simp only [w]; exact even_now (u := { u with keys := u.keys ++ [(rid, p, n)] }) ih { h₁ with } n
      | runKey rid p =>
        simp only [ser, Aid.under, Aid.serve, numbered, listed_iff]
        split_ifs with s o
        exacts [even_now ih h _, even_one ih h (.inl (.key rid p)) ⟨s, o⟩ id, even_now ih h 0]
      | bindSeed y c' =>
        by_cases s : u.Free y ∧ y.i ∉ u.fallen
        swap
        · simp only [ser, Aid.under, Aid.serve, numbered, s, not_false_eq_true, or_true, if_true, if_false]
          exact even_now ih (h.mono (Finset.Subset.refl _) (sub_ins ..)) 0
        cases late
        · obtain ⟨j, ej, w⟩ := seeds_fixed (late := false) (fin := fun a _ => indB a) (x := .aid (.bindSeed y c')) (k := k)
            (F := fun g => onward (x := .aid (.bindSeed y c')) false k T' (numbered false (.aid (.bindSeed y c')) ⟨g, u, rids, sown⟩)) h s few'
            fun v => .ask (.inl (.base (.bindSeed (v c') y.nonce (G.point y.i) c'))) fun r => .ret (r, { u with sown := u.sown ++ [(y, v)] })
          simp only [ser, Aid.under, Bool.false_eq_true, false_or, if_neg (not_not.2 s)]
          refine w fun v T₁ h₁ w => ?_
          simp only [numbered, if_pos s, ej, Option.elim, Bool.false_eq_true, if_false]
          refine (even_one ih h₁ (.inl (.base (.bindSeed (v c') y.nonce (G.point y.i) c'))) trivial id).trans (congrArg _ (funext fun f => ?_))
          rw [show v = _ from funext fun c => (w f c).symm]; rfl
        · obtain ⟨j, ej, w⟩ := seeds_fixed (late := true) (fin := fun a _ => indB a) (x := .aid (.bindSeed y c')) (k := k)
            (F := fun g => onward (x := .aid (.bindSeed y c')) true k T' (numbered true (.aid (.bindSeed y c')) ⟨g, u, rids, sown⟩)) h s few'
            fun v => .ask (.inl (.bindSeed y c')) fun r => .ret (r, { u with sown := u.sown ++ [(y, v)] })
          simp only [ser, Aid.under, Aid.serve, if_pos s, true_or, if_true]
          refine w fun v T₁ h₁ w => ?_
          simp only [numbered, if_pos s, if_true, ej, Option.elim, w]
          exact even_one ih h₁ (.inl (.bindSeed y c')) trivial id
      | showSeed y c' =>
        simp only [ser, Aid.under, Aid.serve, numbered]
        cases u.sown.lookup y with
        | none => exact even_now ih h 0
        | some v => exact even_now (u := { u with released := (y.i, y.rid, c') :: u.released }) ih { h with } (v c')
      | addSeeds => exact even_now ih h _
      | seedsOf i r th =>
        by_cases a : i ∈ u.fallen
        · simp only [ser, Aid.under, Aid.serve, if_pos a]; exact even_seeds h few' a ih
        · simp only [ser, Aid.under, Aid.serve, numbered, if_neg a]; exact even_now ih h 0
      | dither y salt c' =>
        simp only [ser, Aid.under, Aid.serve, numbered, Shelf.dither, h.dithers]
        cases u.sown.lookup y with
        | none => cases late <;> exact even_now ih h 0
        | some v =>
          cases late
          exacts [even_one ih h (.inl (.base (.dither (v c') y.rid salt (G.point y.i) c'))) trivial id, even_one ih h (.inl (.dither y salt c')) trivial id]
      | setStreams => exact even_now ih h ()
      | setDither => exact even_now ih h ()
      | fall j => exact even_now ih (h.fall j) ()
    · by_cases s : Within u.listed rid (pairOf a b)
      swap
      · simp only [ser, tabled, numbered, listed_iff, s, not_false_eq_true, or_true, if_true, if_false]
        split
        exacts [even_one ih h (.inl (.streams rid a b)) trivial id, even_now ih h 0]
      obtain ⟨j, ej, ej'⟩ := numbers h.rnd h.rsub few (h.listed rid _ s)
      simp only [ser, tabled, numbered, listed_iff, s, s.some, not_true, or_false, if_true, ej, Option.elim]
      cases late
      · exact key_fixed (late := false) (fin := fun a _ => indB a) (x := .table rid a b) (k := k)
          (F := fun g => onward (x := .table rid a b) false k T' (at₁ (.base (.streams (g (.inl (j, pairOf a b))) (nums none ∅ a b))) ⟨g, u, rids, sown⟩))
          h ej' s (fun n => .ask (.inl (.base (.streams n (nums none ∅ a b)))) fun r => .ret (r, u)) fun n T₁ h₁ w => by
            refine (even_one ih h₁ (.inl (.base (.streams n (nums none ∅ a b)))) trivial id).trans (congrArg _ (funext fun f => ?_))
            rw [← w f]; rfl
      · exact even_one ih h (.inl (.streams rid a b)) trivial id
    · exact even_now ih h _
    · exact even_now ih h _
    · exact even_one ih h (.inr z) trivial id
    · exact even_one ih h (.inr z) trivial id
theorem planted : Planted := fun G M B late h => by
  have e := even (late := late) (B ()) ∅ ∅ h.cells h.rids h.sown {} [] [] (fun _ => none) (fun _ => none)
    ⟨.nil, nofun, .nil, nofun, fun _ _ w => (by cases w.some), fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, nofun, nofun, fun _ _ => rfl, rfl, rfl⟩
  have m : merged (G := G) (M := M) (fun _ => none) [] [] [] = id := funext fun f => funext fun a => by cases a <;> rfl
  rw [show ({} : Shelf G).listed = [] from rfl, m] at e
  rw [serGame, chance_on]
  exact congrArg ENNReal.toReal ((Key.lazy_end (B ()) fun a _ => a).trans e)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Naming
