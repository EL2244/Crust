import RobustTools.Proof.BatchToCellsDefs
/-! Couplings in both directions, and the calls of the wider engine with reads against the same calls on the hidden streams. -/
noncomputable section
namespace RobustTools.Proof.Batch.Boxed
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal

/-- A coupling in both directions. -/
def Twin {α β : Type} (Rel : α → β → Prop) (p : PMF α) (p' : PMF β) : Prop := Coupled Rel 1 0 p p' ∧ Coupled (fun b a => Rel a b) 1 0 p' p
namespace Twin
variable {α β α' β' γ : Type} {Rel : α → β → Prop} {Rel' : α' → β' → Prop} {p : PMF α} {p' : PMF β}
theorem pure {a b} (r : Rel a b) : Twin Rel (.pure a) (.pure b) := ⟨.pure r, .pure r⟩
theorem mono {Rel₂ : α → β → Prop} (c : Twin Rel p p') (k : ∀ a b, Rel a b → Rel₂ a b) : Twin Rel₂ p p' :=
  ⟨c.1.mono k le_rfl le_rfl, c.2.mono (fun b a => k a b) le_rfl le_rfl⟩
theorem bind {f : α → PMF α'} {f' : β → PMF β'} (c : Twin Rel p p') (k : ∀ a b, Rel a b → Twin Rel' (f a) (f' b)) :
    Twin Rel' (p.bind f) (p'.bind f') := by
  have a := c.1.bind fun a b r => (k a b r).1
  have b := c.2.bind (Rel₂ := fun b a => Rel' a b) fun b a r => (k a b r).2
  rw [mul_one, add_zero] at a b
  exact ⟨a, b⟩
theorem map (f : α → α') (g : β → β') (c : Twin Rel p p') (k : ∀ a b, Rel a b → Rel' (f a) (g b)) : Twin Rel' (p.map f) (p'.map g) :=
  c.bind fun a b r => pure (k a b r)
theorem refl (p : PMF α) : Twin Eq p p := ⟨.refl p, (Coupled.refl p).mono (fun _ _ => Eq.symm) le_rfl le_rfl⟩
theorem of_maps {f : α → γ} {g : β → γ} (e : p.map f = p'.map g) : Twin (fun a b => f a = g b) p p' :=
  ⟨.of_map (.of_eq e), (Coupled.of_map (.of_eq e.symm)).mono (fun _ _ => Eq.symm) le_rfl le_rfl⟩
theorem right (g : β → β') {Rel₂ : α → β' → Prop} (c : Twin Rel p p') (k : ∀ a b, Rel a b → Rel₂ a (g b)) : Twin Rel₂ p (p'.map g) := by
  rw [← PMF.map_id p]; exact c.map id g k
theorem run {Q σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {S : σ → τ → Prop}
    (step : ∀ x s t, S s t → Twin (fun r r' => r.1 = r'.1 ∧ S r.2 r'.2) (h x s) (h' x t)) (A : Prog Q R α) {s t} (hs : S s t) :
    Twin (fun r r' => r.1 = r'.1 ∧ S r.2 r'.2) (lawWith h A s) (lawWith h' A t) := by
  induction A generalizing s t with
  | ret a => exact pure ⟨rfl, hs⟩
  | draw l k ih => exact (refl l).bind fun a b e => by subst e; exact ih a hs
  | ask x k ih => exact (step x s t hs).bind fun r r' e => by rw [← e.1]; exact ih r.1 e.2
end Twin

variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {α : Type}

section Fixed
variable {Q : Type} {R : Q → Type} (hash : (z : G.Hash) → Prog Q R (Setting.Hash.Ans G z)) (t₀ : G.Table)
/-- The reads on one table. -/
def fixedAt (p : Mixed E α) : Prog Q R α := p.via fun | .inl z => hash z | .inr r => pure (r.φ t₀)
theorem fixed_speaks (L : G.Live) (tbl : G.Table → G.Table) (j : G.H) :
    fixedAt hash t₀ (speaksP (E := E) L tbl j) = (speaks (E := E) X L (tbl t₀) j).via hash := by
  unfold fixedAt speaksP speaks Live.send
  dsimp only
  split_ifs
  · simp only [via_bind, via_map, via_pure, grow_via, hashP, readP, via_call, map_bind, map_pure, pure_bind]
  · simp only [via_bind, via_map, via_pure, readP, via_call, map_bind, map_pure, pure_bind]
  · rfl
theorem fixed_hears (L : G.Live) (tbl : G.Table → G.Table) (j : G.H) (e : G.Str) :
    fixedAt hash t₀ (hearsP (E := E) X L tbl j e) = (hears (E := E) X L (tbl t₀) j e).via hash := by
  unfold hearsP hears
  rw [advance_via hashP, fixedAt, via_bind, via_bind, via_via]
  simp only [hashP, via_call]
  refine congrArg _ (funext fun o => ?_)
  cases o with
  | none => rfl
  | some v => simp only [via_map]; exact congrArg _ (fixed_speaks hash t₀ _ tbl j)
end Fixed

variable {b : Bool} {w : G.Table} {cur : G.Dg → Option G.Table} {U : Tb₁ E} {T : Tape G} {d : (Tape G × Tb₁ E) × Bx G}
/-- The tapes agree apart from the mark, and the box holds these tables. -/
structure Dp (w : G.Table) (cur : G.Dg → Option G.Table) (U : Tb₁ E) (T : Tape G) (d : (Tape G × Tb₁ E) × Bx G) : Prop where
  (tape : Swap.wipe T = Swap.wipe d.1.1) (tb : d.1.2 = U) (w : d.2.w = w) (cur : d.2.cur = cur)

theorem low_law (c : Low G) (d : (Tape G × Tb₁ E) × Bx G) :
    lawWith (deep X b) (low c) d = (tape X c d.1.1).map fun r => (r.1, (r.2, d.1.2), d.2) := by
  rw [low, lawWith_call]
  simp only [deep, outer, Lock.beside, tapeSeen, PMF.map_comp]; rfl
theorem box_law (x : BoxAsk E) (d : (Tape G × Tb₁ E) × Bx G) :
    lawWith (deep X b) (boxD x) d = (Cells.box (split G) b x d.2).map fun r => (r.1, d.1, r.2) := by
  rw [boxD, lawWith_call]; rfl
theorem read_law (n S k φ) (d : (Tape G × Tb₁ E) × Bx G) : lawWith (deep X b) (boxD (.read n S k φ)) d =
    .pure (φ (d.2.table n), d.1, d.2.read (split G) n S φ) := by
  rw [box_law, Cells.box, PMF.pure_map]
theorem Dp.read (h : Dp w cur U T d) (n S) {k : Kd} (φ : G.Table → Ty E k) : Dp w cur U T (d.1, d.2.read (split G) n S φ) := ⟨h.tape, h.tb, h.w, h.cur⟩
theorem Dp.table (h : Dp w cur U T d) (n) : d.2.table n = (cur n).getD w := by rw [Cells.Box.table, h.w, h.cur]

theorem twin_low (c : Low G) (h : Dp w cur U T d) :
    Twin (fun r r' => r.1 = r'.1 ∧ Dp w cur U r.2 r'.2) (tape X c T) (lawWith (deep X b) (low c) d) := by
  rw [low_law]
  exact (Twin.of_maps ((Swap.tape_wipe c T).trans ((congrArg _ h.tape).trans (Swap.tape_wipe c d.1.1).symm))).right _ fun x y e =>
    ⟨(Prod.mk.inj e).1, (Prod.mk.inj e).2, h.tb, h.w, h.cur⟩
theorem twin_lows (p : Prog (Low G) Low.Ans α) (h : Dp w cur U T d) :
    Twin (fun r r' => r.1 = r'.1 ∧ Dp w cur U r.2 r'.2) (lawWith (tape X) p T) (lawWith (deep X b) (p.via low) d) := by
  rw [lawWith_via]
  exact Twin.run (fun c _ _ h => twin_low c h) p h
theorem twin_owned (n : G.Dg) (p : Mixed E α) (h : Dp w cur U T d) :
    Twin (fun r r' => r.1 = r'.1 ∧ Dp w cur U r.2 r'.2) (lawWith (tape X) (fixedAt (fun z => call (Low.hash z)) ((cur n).getD w) p) T)
      (lawWith (deep X b) (owned (fun z => low (.hash z)) boxD n p) d) := by
  rw [fixedAt, owned, lawWith_via, lawWith_via]
  refine Twin.run ?_ p h
  rintro (z | r) T d h
  · dsimp only; rw [lawWith_call]; exact twin_low (X := X) (b := b) (.hash z) h
  · dsimp only; rw [read_law, h.table]; exact .pure ⟨rfl, h.read _ _ _⟩

/-- Salts and runs come after the known streams. -/
def Known (s : G.Real) : Prop := s.known.isSome ∨ ((∀ i, s.salt i = none) ∧ ∀ i n, living (s.runs i n) = none)
theorem Known.of_run {s : G.Real} (k : Known s) {i n L} (e : living (s.runs i n) = some L) : s.known.isSome :=
  k.resolve_right fun a => by rw [a.2] at e; cases e
def knownAfter : Plus G → Option (G.Program → G.Table) → Option (G.Program → G.Table) | .fix k, o => some (o.getD k) | _, o => o
def Post : (c : Plus G) → c.Ans → G.Real × Aux G → Prop
  | .spoil _ rid, o, s => o ≠ none → s.2.spoiled rid ∧ s.1.known.isSome
  | _, _, _ => True
/-- What a call leaves on both sides. -/
structure Left (w : G.Table) (cur : G.Dg → Option G.Table) (U : Tb₁ E) (c : Plus G) (r : G.Real) (a : Aux G) (x : c.Ans × RS G)
    (y : (c.Ans × G.Real × Aux G) × (Tape G × Tb₁ E) × Bx G) : Prop where
  (ans : x.1 = y.1.1) (real : x.2.1.1 = plugR y.1.2.1 w) (aux : x.2.2 = y.1.2.2) (deep : Dp w cur U x.2.1.2 y.2) (kn : Known y.1.2.1)
  (sp : ∀ rid, a.spoiled rid → y.1.2.2.spoiled rid) (known : y.1.2.1.known = knownAfter c r.known) (post : Post c y.1.1 y.1.2)

theorem sane_iff {r : G.Real} {T' : Tape G} (e : Swap.wipe T = Swap.wipe T') : Sane X M (plugR r w, T) ↔ Sane X M (r, T') := by
  simp only [Sane, e]; rfl
theorem put_same {β : Type} {f : G.H → ℕ → β} {i n x} (e : f i n = x) : put f i n x = f := by
  subst e; simp [put]
theorem put_at {β : Type} (f : G.H → ℕ → β) (i n x) : put f i n x i n = x := by simp [put]

theorem send_speaks (L : G.Live) (t : G.Table) (j : G.H) : (fun o => (spoken o.1 (.live (copy o.2)), o.2)) <$> L.send X t j E.entry =
    (fun o => (some (o.2.view, o.1), o.2)) <$> speaks (E := E) X L t j := by
  unfold speaks Live.send
  dsimp only
  split_ifs <;> simp only [map_bind, map_pure, pure_bind, Functor.map_map] <;> rfl
theorem speaks_view (L : G.Live) (t : G.Table) (j : G.H) : (fun o => (some (o.2.view, o.1), o.2)) <$> speaks (E := E) X L t j =
    (fun o => (some (L.view, o.1), o.2)) <$> speaks (E := E) X L t j := by
  unfold speaks Live.send
  dsimp only
  split_ifs <;> simp only [map_bind, map_pure, pure_bind, Functor.map_map]

theorem twin_plus (c : Plus G) (r : G.Real) (a : Aux G) (h : Dp w cur U T d) (sp : ∀ rid, cur rid ≠ none → a.spoiled rid) (kn : Known r)
    (fr : ∀ P rid, c = .spoil P rid → cur rid = none) :
    Twin (Left w cur U c r a) (plusReal E.entry X M c ((plugR r w, T), a)) (lawWith (deep X b) (plusB X M c (r, a)) d) := by
  have still (c : Plus G) (o : c.Ans) (k : knownAfter c r.known = r.known) (p : Post c o (r, a)) :
      Twin (Left w cur U c r a) (.pure (o, (plugR r w, T), a)) (lawWith (deep X b) (pure (o, r, a)) d) :=
    .pure ⟨rfl, rfl, rfl, h, kn, fun _ => id, k.symm, p⟩
  have base {rid} (q : ¬ a.spoiled rid) : (cur rid).getD w = w := by
    rw [show cur rid = none from by_contra fun z => q (sp rid z)]; rfl
  cases c with
  | hash z =>
    rw [plusReal, plusB, real_hash, PMF.map_comp, lawWith_map]
    exact (twin_low _ h).map _ _ fun x y e => ⟨e.1, rfl, rfl, e.2, kn, fun _ => id, rfl, trivial⟩
  | fix k =>
    simp only [plusReal, plusB, realHost, under, engine₀, engine, lift_pure, pure_bind, via_bind, via_call, via_pure, lawWith_map,
      lawWith_seq, lawWith_call, low_law, tape, PMF.pure_map, PMF.pure_bind, lawWith_pure]
    erw [low_law (.mark _)]
    simp only [tape, PMF.pure_map, PMF.pure_bind]
    apply Twin.pure
    refine ⟨rfl, rfl, rfl, ⟨?_, h.tb, h.w, h.cur⟩, .inl rfl, fun _ => id, rfl, trivial⟩
    have := h.tape
    obtain ⟨⟨⟨a1, a2, a3, _ | a4, a5, a6, a7, a8, a9, a10, a11⟩, _⟩, _⟩ := d <;>
      obtain ⟨b1, b2, b3, _ | b4, b5, b6, b7, b8, b9, b10, b11⟩ := T <;> simp_all [Swap.wipe]
  | draw i =>
    simp only [plusReal, plusB, realHost, under, engine₀, PMF.map_comp, lawWith_map]
    by_cases q : i ∉ G.corrupt ∧ r.known.isSome
    · rw [if_pos (by exact q), if_pos q, lawWith_map, via_map, lawWith_map, PMF.map_comp, PMF.map_comp]
      exact (twin_lows _ h).map _ _ fun x y e => ⟨congrArg some e.1, by rw [comp_apply, e.1]; rfl, rfl, e.2, .inl q.2, fun _ => id, rfl, trivial⟩
    · rw [if_neg (by exact q), if_neg q]
      simp only [via_pure, lawWith_pure, PMF.pure_map]
      exact .pure ⟨rfl, rfl, rfl, h, kn, fun _ => id, rfl, trivial⟩
  | start i x priv =>
    simp only [plusReal, plusB, realHost, under, engine₀, engine, PMF.map_comp, lawWith_map]
    cases e : X.parse x with
    | none =>
      simp only [lift_pure, via_pure, lawWith_pure, PMF.pure_map]
      exact .pure ⟨rfl, rfl, rfl, h, kn, fun _ => id, rfl, trivial⟩
    | some y =>
      dsimp only
      by_cases q : y.Fits i (r.salt i) priv (fun g k o => (r.memory i g k o).bind (·.address)) (r.stood i)
      · rw [if_pos (by exact q), if_pos q]
        simp only [lift_bind, lift_pure, via_bind, via_pure, lawWith_seq, lawWith_pure, PMF.map_bind, PMF.pure_map]
        refine (twin_lows _ h).bind fun x y e => .pure ⟨by rw [comp_apply, e.1]; rfl, by rw [comp_apply, e.1]; rfl, rfl, e.2,
          .inl (kn.resolve_right fun z => ?_), fun _ => id, rfl, trivial⟩
        have := q.2.1
        rw [z.1] at this; cases this
      · rw [if_neg (by exact q), if_neg q]
        simp only [lift_pure, via_pure, lawWith_pure, PMF.pure_map]
        exact .pure ⟨rfl, rfl, rfl, h, kn, fun _ => id, rfl, trivial⟩
  | result i n => exact still _ _ rfl trivial
  | enter i n =>
    simp only [plusReal, plusB, show (plugR r w).runs = r.runs from rfl]
    cases e : r.runs i n with
    | joining L =>
      dsimp only
      split_ifs with q
      · have k := kn.of_run (L := L) (by rw [e]; rfl)
        rw [real_eq (c := .join i n _ _) nofun nofun]
        simp only [engine, show (plugR r w).runs = r.runs from rfl, e, if_true, bind_pure_comp, onTape_map, PMF.map_comp, lawWith_map]
        have := twin_owned (X := X) (b := b) L.view.rid (speaksP (E := E) L (fun t => (plugR r t).table L.req.prog) i) h
        rw [base q.1, fixed_speaks (X := X)] at this
        have s := congrArg (fun p => lawWith (tape X) (lift p) T) (send_speaks (X := X) (E := E) L ((plugR r w).table L.req.prog) i)
        simp only [lift_map, lawWith_map] at s
        have s' := congrArg (PMF.map fun o : (Option (G.View × Option G.Msg) × G.Live) × Tape G => ((o.1.1, (({ plugR r w with
          runs := put r.runs i n (.live o.1.2), joined := put r.joined i n (some (L.req.prog, L.view.rid)) }, o.2), a)) :
            (Plus.enter (G := G) i n).Ans × RS G)) s
        rw [PMF.map_comp, PMF.map_comp] at s'
        refine (congrArg (Twin _ · _) (Eq.trans (congrArg (PMF.map · _) (funext fun o => ?_)) s')).mpr
          (this.map _ _ fun x y e => ⟨by rw [comp_apply, e.1], by rw [comp_apply, e.1]; rfl, rfl, e.2, .inl k, fun _ => id, rfl, trivial⟩)
        simp only [comp_apply, put_at]; rfl
      · exact still _ _ rfl trivial
    | _ => exact still _ _ rfl trivial
  | hear i n m =>
    simp only [plusReal, plusB, show (plugR r w).runs = r.runs from rfl]
    cases e : r.runs i n with
    | live L =>
      dsimp only
      by_cases q : a.spoiled L.view.rid
      · rw [if_neg (not_not.2 q), if_neg fun z => z.1 q]; exact still _ _ rfl trivial
      rw [if_pos q, real_eq (c := .reply i n m _) nofun nofun]
      simp only [engine, show (plugR r w).runs = r.runs from rfl, e]
      by_cases lt : L.view.len < L.req.prog.last
      · have k := kn.of_run (L := L) (by rw [e]; rfl)
        rw [if_pos lt, if_pos ⟨q, lt⟩, lawWith_map]
        have := twin_owned (X := X) (b := b) L.view.rid (hearsP (E := E) X L (fun t => (plugR r t).table L.req.prog) i m) h
        rw [base q, fixed_hears] at this
        refine (congrArg (Twin _ · _) ?_).mpr (this.map (fun o => ((o.1.1, (({ plugR r w with runs := put r.runs i n (.live o.1.2) }, o.2), a)) :
          (Plus.hear (G := G) i n m).Ans × RS G)) _
          fun x y e => ⟨by rw [e.1], by rw [e.1]; rfl, rfl, e.2, .inl k, fun _ => id, rfl, trivial⟩)
        rw [onTape_bind, PMF.map_bind, hears]
        change _ = PMF.map _ (lawWith (tape X) (lift (_ >>= _)) T)
        rw [lift_bind, lawWith_seq, PMF.map_bind]
        refine congrArg _ (funext fun ⟨o, T'⟩ => ?_)
        cases o with
        | none =>
          simp only [onTape_pure, PMF.pure_map, lift_pure, lawWith_pure, put_at, if_true, put_same e]; rfl
        | some v =>
          have s := congrArg (fun p => lawWith (tape X) (lift p) T') ((send_speaks (X := X) (E := E) { L with view := v }
            ((plugR r w).table L.req.prog) i).trans (speaks_view _ _ _))
          simp only [lift_map, lawWith_map] at s
          simp only [bind_pure_comp, onTape_map, PMF.map_comp, lift_map, lawWith_map]
          have s' := congrArg (PMF.map fun o : (Option (G.View × Option G.Msg) × G.Live) × Tape G =>
            ((o.1.1, (({ plugR r w with runs := put r.runs i n (.live o.1.2) }, o.2), a)) : (Plus.hear (G := G) i n m).Ans × RS G)) s
          rw [PMF.map_comp, PMF.map_comp] at s'
          refine Eq.trans (congrArg (PMF.map · _) (funext fun o => ?_)) s'
          simp only [comp_apply, put_at, reduceCtorEq, if_false]; rfl
      · rw [if_neg lt, if_neg fun z => lt z.2, onTape_pure, PMF.pure_map]
        simp only [put_at, if_true]
        exact still (.hear i n m) _ rfl trivial
    | _ => exact still _ _ rfl trivial
  | probe i P v =>
    rw [plusReal, plusB, lawWith_map]
    by_cases q : Ripe r a i P v
    · rw [if_pos q, read_law, PMF.pure_map, h.table, base q.1]
      have : (¬ a.spoiled v.rid ∧ AllIn (mirrors r) P v.rid ∧ (∃ n L, r.runs i n = .live L ∧ L.view = v) ∧ v.len = P.last ∧
          (∀ j ∈ P.preparers \ G.corrupt, ∃ k L, r.runs j k = .live L ∧ L.view = v) ∧ Zero X P v (carOf r P v.rid) ((plugR r w).table P)) =
          Zero X P v (carOf r P v.rid) ((plugR r w).table P) := propext ⟨fun z => z.2.2.2.2.2, fun z => ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2, z⟩⟩
      exact .pure ⟨this, rfl, congrArg (fun ok : Prop => ({ a with good := fun v' => a.good v' ∨ (ok ∧ v' = v) } : Aux G)) this,
        h.read _ _ _, kn, fun _ => id, rfl, trivial⟩
    · rw [if_neg q, lawWith_pure, PMF.pure_map]
      have : (¬ a.spoiled v.rid ∧ AllIn (mirrors r) P v.rid ∧ (∃ n L, r.runs i n = .live L ∧ L.view = v) ∧ v.len = P.last ∧
          (∀ j ∈ P.preparers \ G.corrupt, ∃ k L, r.runs j k = .live L ∧ L.view = v) ∧ Zero X P v (carOf r P v.rid) ((plugR r w).table P)) =
          False := eq_false fun z => q ⟨z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1⟩
      exact .pure ⟨this, rfl, congrArg (fun ok : Prop => ({ a with good := fun v' => a.good v' ∨ (ok ∧ v' = v) } : Aux G)) this,
        h, kn, fun _ => id, rfl, trivial⟩
  | finish i n =>
    simp only [plusReal, plusB, show (plugR r w).runs = r.runs from rfl]
    cases e : r.runs i n with
    | live L =>
      dsimp only
      have k := kn.of_run (L := L) (by rw [e]; rfl)
      split_ifs with q q'
      · rw [real_eq (c := .verdict i n _) nofun nofun]
        simp only [engine, show (plugR r w).runs = r.runs from rfl, e]
        rw [if_pos ⟨q'.1, q'.2, fun c _ => neg_add_cancel _⟩, onTape_pure, PMF.pure_map, lawWith_map, read_law, PMF.pure_map, h.table, base q.1]
        exact .pure ⟨rfl, rfl, rfl, h.read _ _ _, .inl k, fun _ => id, rfl, trivial⟩
      · rw [real_eq (c := .verdict i n _) nofun nofun]
        simp only [engine, show (plugR r w).runs = r.runs from rfl, e]
        rw [if_neg fun z => q' ⟨z.1, z.2.1⟩, onTape_pure, PMF.pure_map]
        exact .pure ⟨rfl, rfl, rfl, h, .inl k, fun _ => id, rfl, trivial⟩
      · exact still _ _ rfl trivial
    | _ => exact still _ _ rfl trivial
  | track P rid => exact still (.track P rid) _ rfl trivial
  | spoil P rid =>
    rw [plusReal, plusB]
    by_cases q : ¬ a.spoiled rid ∧ AllIn (mirrors r) P rid
    · rw [if_pos (by exact q), if_pos q, lawWith_map, read_law, PMF.pure_map, h.table, fr P rid rfl]
      obtain ⟨j, hj⟩ := q.2.1
      obtain ⟨n, L, e, -⟩ := AllIn.run (s := (r, T)) q.2 hj
      exact .pure ⟨rfl, rfl, rfl, h.read _ _ _, kn, fun _ => .inl, rfl, fun _ => ⟨.inr rfl, kn.of_run e⟩⟩
    · rw [if_neg (by exact q), if_neg q]
      exact still (.spoil P rid) _ rfl fun z => absurd rfl z
  | look => exact still .look _ rfl trivial
  | clash =>
    rw [plusReal, plusB, lawWith_map, seeTape, lawWith_call]
    simp only [deep, outer, Lock.beside, tapeSeen, PMF.pure_map]
    exact .pure ⟨congrArg Not (propext (sane_iff h.tape)), rfl, rfl, h, kn, fun _ => id, rfl, trivial⟩

end RobustTools.Proof.Batch.Boxed
