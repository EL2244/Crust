import Graupel.Adaptive.Quantum.Proof.Strong.Split
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Outer
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # The strong form after influenced keys: two signatures at one point solve MSIS, and otherwise the list is packed -/
noncomputable section
namespace Graupel.Adaptive.After.Strong
open Classical Function Common Common.Threshold Graupel.Falls Graupel.Proof.Hops.Tool
open Common (avg)
open Graupel.Adaptive.Strong (Mark ask planted pointGoal beyondGoal)
open Graupel.Adaptive.Strong.Split (hashOf up sieve spot sure lost sum_le packed fixed_point fixed_beyond planted_eq)
open Graupel.OneMore (marked)
open Graupel.OneMore.Up (boxed yields_mapM yields_accepts yields_marked pure_out via_marked)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Sign.Table (lazy_fromTable)
open Graupel.Proof.Text (via_twice map_twice map_then then_map then_assoc pure_then)
open Graupel.Tamper.Release (Test Opens)
open Graupel.Tamper.Strong (keysAt passOn)
variable {S : Source} {E : Evaluator} (F : Primitives E) (T N : ℕ) {α β : Type} (g : (z : Query) → z.Ans) (n : ℕ)
attribute [local irreducible] Tamper.Short
namespace Front

/-! ## The game at a fixed table -/
/-- The view and the first state, for a given seed of the matrix. -/
def startAt (ρ : Key) : Prog Query Query.Ans (Given E × Play F T N) := do
  let κ ← (keysAt ρ).via up
  let c ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  pure ((fill 0 κ.table, fun _ => none), ⟨false, false, κ,
    ⟨⟨κ.table, []⟩, fun i => (⟨Release.dealt F T N κ c K i, fun _ => .idle, fun _ => none⟩, []), ()⟩, []⟩)
/-- The log holds the public key pk, and its notes are those of the outputs. -/
def Kept (pk : PK) (c : Config (scheme F T N)) : Prop := c.log.pub.pk = pk ∧ Adaptive.Strong.Split.Kept F T N c.log.pub c
theorem started (ρ) : ∀ d ∈ (fixed g (startAt F T N ρ)).support,
    d.1.1.pk.A = g (.inl (.expandA ρ)) ∧ d.2.κ.table.pk = d.1.1.pk ∧ Kept F T N d.1.1.pk d.2.g := fun d m => by
  simp only [startAt, keysAt, Hop.via_bind, Common.via_sample, Hop.via_pure] at m
  simp only [sample, call, bind, pure, Prog.via, Prog.bind, fixed, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := m
  exact ⟨rfl, rfl, rfl, rfl, nofun⟩
theorem kept_move {pk} (x) (c : Config (scheme F T N)) (h : Kept F T N pk c) :
    ∀ r ∈ (fixed g ((model F T N).answer x c)).support, Kept F T N pk r.2 := fun r hr =>
  have u := Adaptive.Strong.Split.kept_step F T N g _ x (c, []) h.2 (r.1, r.2, _)
    ((fixed_map ..).symm ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
  ⟨(congrArg Table.pk u.1).trans h.1, rfl, u.2⟩
theorem kept_step (test pk x) (s : Play F T N) (h : s.κ.table.pk = pk ∧ Kept F T N pk s.g) :
    ∀ r ∈ (fixed g (answer S F T N test x s)).support, r.2.κ.table.pk = pk ∧ Kept F T N pk r.2.g := by
  obtain ⟨a, b, κ, c, l⟩ := s
  intro r hr
  rcases x with (x | d) | y
  · cases b
    · erw [answer_early, fixed_map] at hr
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      refine ⟨h.1, ?_⟩
      rcases x with z | _ | i | ⟨_, x⟩
      · exact kept_move F T N g _ c h.2 u hu
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hu; exact h.2
      · erw [early, fixed_map] at hu
        obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
        exact kept_move F T N g _ c h.2 v hv
      · exact x.elim
    · erw [answer_late, fixed_map] at hr
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact ⟨h.1, kept_move F T N g _ c h.2 u hu⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    dsimp only
    split_ifs
    exacts [⟨h.1, h.1, rfl, h.2.2.2⟩, h]
  · cases a
    · obtain ⟨_, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h
/-- The run from a seed of the matrix, with a last step that may read the seed. -/
def whole (A : Plays F T N S α) (last : Key → α × Play F T N → Prog Query Query.Ans Bool) : Prog Query Query.Ans Bool :=
  sample (unif Key) >>= fun ρ => startAt F T N ρ >>= fun d => (A d.1).serve (answer S F T N Opens) d.2 >>= last ρ
theorem success_eq (win : List Mark → Goal (scheme F T N) α) (A : Plays F T N S α) : success F T N Opens win A =
    (lazy Query.law (whole F T N A fun _ r => verdict F T N win r.1 r.2) (fun _ => none) true).toReal := by
  rw [success_play]
  refine congrArg (fun p => (lazy Query.law p (fun _ => none) true).toReal) ?_
  simp only [play, whole, startAt, opening, Tamper.dealer, keyGen, keysAt, map_then, Hop.via_bind, Common.via_sample, Hop.via_pure,
    then_assoc, pure_then]
  rfl
theorem fixed_whole (A : Plays F T N S α) (last) : fixed g (whole F T N A last) true = avg (unif Key) fun ρ =>
    avg (fixed g (startAt F T N ρ)) fun d => avg (fixed g ((A d.1).serve (answer S F T N Opens) d.2)) fun r => fixed g (last ρ r) true := by
  refine (bind_true ..).trans (congrArg _ (funext fun ρ => ?_))
  refine (congrArg (· true) (fixed_bind g (startAt F T N ρ) _)).trans ((bind_true ..).trans (congrArg _ (funext fun d => ?_)))
  exact (congrArg (· true) (fixed_bind ..)).trans (bind_true ..)

/-! ## The first layers -/
theorem run_first (last : α → PK → Prog (Call S F T N) (Reply S F T N) β) (A : Plays F T N S α) (i) : let L := passOn E last
    (⟨PK, L.Z, L.V, L.ν, fun i => pure (i, i.1.pk), L.host, L.last⟩ : Common.Layer (Given E) _ α (Given E) _ β).run A i =
      A i >>= fun a => last a i.1.pk :=
  Tamper.Strong.Front.run_passOn (E := E) (last := last) (fun _ => A i) (i.1, fun _ => none)
theorem yields (s : Play F T N) (y) : Yields (fun p : Prog _ (Reply S F T N) β => fixed g (p.serve (answer S F T N Opens) s))
    (hash S F T N y) (hashOf g y) := fun k => by
  obtain ⟨a, _ | _, κ, c, l⟩ := s <;> rfl
theorem fixed_last {last : α → Prog (Call S F T N) (Reply S F T N) β} {w : α → β} (h : ∀ s a, Yields
    (fun p : Prog _ (Reply S F T N) β => fixed g (p.serve (answer S F T N Opens) s)) (last a) (w a)) (p : Prog _ (Reply S F T N) α) (s) :
    fixed g ((p >>= last).serve (answer S F T N Opens) s) = (fixed g (p.serve (answer S F T N Opens) s)).map fun r => (w r.1, r.2) := by
  refine (congrArg _ (Law.serve_bind ..)).trans ((fixed_bind ..).trans (congrArg _ (funext fun r => ?_)))
  exact (congrArg (fun p => fixed g (Prog.serve (answer S F T N Opens) p r.2)) (bind_pure _).symm).trans (h r.2 r.1 pure)
theorem fixed_sifted (A : Plays F T N S Many) (i s) : fixed g (((sifting S F T N n).run A i).serve (answer S F T N Opens) s) =
    (fixed g ((A i).serve (answer S F T N Opens) s)).map fun r => ((r.1.1, r.1.2.1, sieve g i.1.pk r.1.2.1 (r.1.2.2.take n)), r.2) := by
  refine (congrArg (fun p => fixed g (Prog.serve _ p s)) (run_first F T N _ A i)).trans (fixed_last F T N g
    (w := fun a : Many => ((a.1, a.2.1, sieve g i.1.pk a.2.1 (a.2.2.take n)) : Many)) (fun s a => ?_) _ s)
  have := (yields_mapM (fun x => (yields_accepts (yields F T N g (S := S) (β := Many) s) i.1.pk a.2.1 x).map (·, x)) (a.2.2.take n)).map
    fun m => ((a.1, a.2.1, ((m.filter fun e => decide e.1).map (·.2)).dedup) : Many)
  simpa only [sieve, List.filter_map, List.map_map, comp_def, List.map_id'] using this
theorem fixed_packed (A : Plays F T N S Many) (i s) : fixed g (((packing S F T N n).run A i).serve (answer S F T N Opens) s) =
    (fixed g ((A i).serve (answer S F T N Opens) s)).map fun r => (boxed r.1 (OneMore.Up.marks (hashOf g) i.1.pk r.1.2.1 (r.1.2.2.take n)), r.2) :=
  (congrArg (fun p => fixed g (Prog.serve _ p s)) (run_first F T N _ A i)).trans (fixed_last F T N g
    (fun s a => (yields_marked (yields F T N g s) n i.1.pk a).map (boxed a)) _ s)

/-! ## The reduction to MSIS -/
def solving (M : Mat) (r : Many × Play F T N) : Prog Query Query.Ans Bool :=
  (fun m => decide (OneMore.Up.Solves M (OneMore.Up.gap m))) <$> marked n ask r.2.g.log.pub.pk r.1
variable (A : Plays F T N S Many)
def solver : Prog Query Query.Ans Bool := sample (unif Key) >>= fun ρ => .ask (Sum.inl (Oracle.expandA ρ)) fun M =>
  startAt F T N ρ >>= fun d => (A d.1).serve (answer S F T N Opens) d.2 >>= solving F T N n M
theorem msis_body (a : Rho × Mat) : ((toMsis S F T N n).first a >>= fun y => (A y.1).serve (toMsis S F T N n).host y.2 >>= fun r =>
    (toMsis S F T N n).last r.1 r.2) = (startAt F T N a.1 >>= fun d => (A d.1).serve (answer S F T N Opens) d.2 >>= fun r =>
      (fun m => (OneMore.Up.gap m, -a.2.app (OneMore.Up.gap m))) <$> marked n ask r.2.g.log.pub.pk r.1).via (planted a) := by
  have one (z : Query) : Prog.via (planted a) (call (R := Query.Ans) z) = planted a z := bind_pure (planted a z)
  simp only [startAt, Hop.via_bind, Hop.via_serve, Hop.via_map, via_marked, toMsis, then_assoc, via_twice, one, Common.via_sample, pure_then]
  refine (then_assoc ..).trans (congrArg (Prog.via (fun z => planted a (.inl z)) (keysAt a.1) >>= ·) (funext fun κ => ?_))
  refine congrArg (Prog.draw _) (funext fun c => congrArg (Prog.draw _) (funext fun K => ?_))
  exact (congrArg (· >>= _) (Key.serve_carry (fun a x s => (answer S F T N Opens x s).via (planted a)) a _ _)).trans (map_then ..)
theorem msis_eq : World.rom.msis65 ((toMsis S F T N n).run A) = (lazy Query.law (solver F T N n A) (fun _ => none) true).toReal := by
  have a (p : Common.P Prop) : World.rom.env.Pr p =
      (lazy (fun _ => unif Out) ((fun b : Prop => decide b) <$> p) (fun _ => none) true).toReal := by
    rw [lazy_map, Core.map_decide]
    exact congrArg (fun q : PMF Prop => (q True).toReal) ((PMF.pure_bind ..).trans (Key.random_law ..))
  refine (a _).trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_)
  refine (Reprogram.unif_prod _).trans (congrArg _ (funext fun ρ => ?_))
  refine Eq.trans ?_ (lazy_ask_none _ rfl).symm
  refine congrArg _ (funext fun M => ?_)
  refine (congrArg (lazy _ · _) (pure_out ((toMsis S F T N n).run A (ρ, M)) fun y => (y.1, y.2) ≠ 0 ∧
    M.app y.1 + y.2 = 0 ∧ size (centred y.1) ≤ 1048182 ∧ size (centred y.2) ≤ 1047554)).trans ?_
  refine (lazy_map ..).trans ((congrArg (fun p => (lazy _ (aside Query.law p) _).map _) (msis_body F T N n A (ρ, M))).trans ?_)
  rw [planted_eq, ← via_twice]
  erw [Out.lazy_side]
  refine (congrArg (PMF.map _) (Moment.tables.1 Query (Bytes ⊕ Query) _ Query.Ans (Two (fun _ => Out) Query.Ans) Query.law
    (laws (fun _ => unif Out) Query.law) Sum.inr (fun _ => id) _ Sum.inr_injective fun _ => PMF.map_id _)).trans ?_
  rw [lazy_fromTable, ← lazy_map]
  simp only [Option.or_none, then_map, map_twice]
  rfl

/-! ## The split -/
theorem points_le (short : ∀ x, Leaves (·.2.2.length ≤ n) (A x)) : forge F T N Opens A ≤
    World.rom.msis65 ((toMsis S F T N n).run ((sifting S F T N n).run A)) + beyond S F T N ((sorted S F T N n).run A) := by
  have e : (sorted S F T N n).run A = (packing S F T N n).run ((sifting S F T N n).run A) := composes ..
  rw [e, forge, beyond, success_eq, success_eq, msis_eq]
  refine sum_le fun g => ?_
  rw [fixed_whole, fixed_whole, show fixed g (solver F T N n _) = fixed g (whole F T N _ fun ρ =>
    solving F T N n (g (.inl (.expandA ρ)))) from rfl, fixed_whole, ← Hyb.avg_add]
  refine avg_le_avg fun ρ _ => ?_
  rw [← Hyb.avg_add]
  refine avg_le_avg fun d hd => ?_
  rw [fixed_packed, fixed_sifted, avg_map, avg_map, avg_map, ← Hyb.avg_add]
  refine avg_le_avg fun r hr => ?_
  obtain ⟨mat, start⟩ := started F T N g ρ d hd
  obtain ⟨len, -, pub, kept⟩ := Key.serve_keeps g (J := fun s : Play F T N => s.κ.table.pk = d.1.1.pk ∧ Kept F T N d.1.1.pk s.g)
    (kept_step F T N g Opens _) (short _) _ start r hr
  obtain ⟨⟨o, m, l⟩, s⟩ := r
  have three (a) : fixed g (solving F T N n (g (.inl (.expandA ρ))) (a, s)) = _ := ((yields_marked (δ := Bool) (ev := fixed g)
    (v := hashOf g) (hash := ask) (fun _ _ => rfl) n _ a).map _).fixed
  simp only [comp_apply, verdict, three, fixed_beyond, fixed_map, fixed_point, PMF.pure_map, List.take_of_length_le len]
  refine lost fun ⟨ch, ok, prot, win⟩ => ?_
  have key : o.key = s.g.log.pub.pk := kept.origin F T N prot
  have mem {x} : x ∈ sieve g s.g.log.pub.pk m l ↔ x ∈ l ∧ OneMore.Up.Fine (hashOf g) s.g.log.pub.pk m x := by
    rw [sieve, List.mem_dedup, List.mem_filter, decide_eq_true_iff]
  have nd : (sieve g s.g.log.pub.pk m l).Nodup := List.nodup_dedup _
  have few : (sieve g s.g.log.pub.pk m l).length ≤ n := (List.dedup_sublist _).length_le.trans ((List.length_filter_le ..).trans len)
  dsimp only at win pub
  rw [key] at win
  rw [← mat, ← pub, List.take_of_length_le few]
  exact (packed (k := s.record.map (·, none)) (fun _ u => (mem.1 u).2) nd prot (win.imp (.imp fun _ v => ⟨mem.2 ⟨v.1, v.2.1⟩, v.2.2⟩)
    fun ⟨x, u, x', u', a, b, ne, e⟩ v => ne ((List.nodup_map_iff_inj_on nd).1 v x (mem.2 ⟨u, a⟩) x' (mem.2 ⟨u', b⟩) e))).elim
    (fun e => le_add_left (sure ⟨ch, ok, e⟩)) fun e => le_add_right (sure e)
end Front
theorem split : Split := fun _ _ F T N A _ _ _ _ _ k => Front.points_le F T N k A
end Graupel.Adaptive.After.Strong
