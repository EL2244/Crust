import Graupel.Proof.Strong.Release.Split
import Graupel.Proof.Tamper.Strong.FrontCounts
open Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel after a steered key generation: two signatures at one point solve MSIS, and otherwise the list is packed -/
noncomputable section
namespace Graupel.Tamper.Strong.Front
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (avg lazy_map via_call)
open Graupel.Out (Conf direct answer_eq law_random lazy_side)
open Graupel.OneMore (planted marked)
open Graupel.OneMore.Up (Fine marks gap boxed Solves ask yields_mapM yields_accepts yields_marked planted_eq pure_out via_marked)
open Graupel.Release.Marks (Mark pointGoal beyondGoal)
open Graupel.Release.Marks.Up (Off Wins Beyond sieve fixed_point fixed_beyond)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Sign.Table (lazy_fromTable)
open Graupel.Proof.Text (via_twice map_twice map_then then_map then_assoc pure_then)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} (C : Finset Party) {Q α β : Type} {R : Q → Type} (G : Course F T N R)
  {hash : Bytes → Prog Q R Out} (n : ℕ) (g : (z : Oracle) → z.Ans)

/-- The log holds the public key pk, and its notes are those of the outputs. -/
def Kept (pk : PK) (c : Conf F T N) : Prop := c.log.pub.pk = pk ∧ OneMore.Up.Kept F T N c.log.pub (c, ())
theorem kept_answer {pk} (x s) (h : Kept pk s) : ∀ r ∈ (fixed g ((model F T N).answer x s)).support, Kept pk r.2 := fun r hr =>
  have u := OneMore.Up.kept_step F T N _ g x _ h.2 (r.1, r.2, ()) (answer_eq F T N g x s ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
  ⟨(congrArg Table.pk u.1).trans h.1, rfl, u.2⟩
variable (hash) in
/-- The course shows the dealer's public key, it answers the hash by the oracle, and it keeps the key and the notes. -/
structure Fits : Prop where
  view : ∀ y, (G.start y).1.1.pk = y.1.1.pk
  first : ∀ y, G.config (G.start y).2 = y.2.2
  read : ∀ y s, (hash y).serve G.answer s = (·, s) <$> ask y
  keep : ∀ g pk x s, Kept pk (G.config s) → ∀ r ∈ (fixed g (G.answer x s)).support, Kept pk (G.config r.2)

/-! ## The game at a fixed table -/
theorem opening_at : opening F T N C = sample (unif Key) >>= openingAt F T N C := by
  simp only [opening, dealer, keyGen, then_map, then_assoc, pure_then]; rfl
theorem opened_at (ρ) : ∀ d ∈ (fixed g (openingAt F T N C ρ)).support,
    d.1.1.pk.A = g (.expandA ρ) ∧ Kept d.1.1.pk d.2.2 := fun d m => by
  simp only [openingAt, keysAt, sample, call, bind, pure, Prog.bind, fixed, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := m
  exact ⟨rfl, rfl, rfl, fun _ _ _ _ _ m => by obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e⟩
/-- The run up to the adversary's output, and the verdict. -/
def played (A : Given E → Prog Q R α) (d : Given E × Keys × Conf F T N) : Prog Oracle Oracle.Ans (α × G.σ) :=
  (A (G.start d).1).serve G.answer (G.start d).2
def verdict (win : List Mark → Goal (scheme F T N) α) (r : α × G.σ) : Prog Oracle Oracle.Ans Bool :=
  (fun b : Prop => @decide (G.passed r.2 ∧ b) (propDecidable _)) <$> win (blank (G.record r.2)) r.1 (G.config r.2)
def whole (A : Given E → Prog Q R α) (last : Key → α × G.σ → Prog Oracle Oracle.Ans Bool) : Prog Oracle Oracle.Ans Bool :=
  sample (unif Key) >>= fun ρ => openingAt F T N C ρ >>= fun d => played G A d >>= last ρ
theorem success_eq (win : List Mark → Goal (scheme F T N) α) (A : Given E → Prog Q R α) :
    G.success C win A = (lazy Oracle.dist (whole C G A fun _ => verdict G win) (fun _ => none) true).toReal := by
  have e : whole C G A (fun _ => verdict G win) = (fun b : Prop => decide b) <$> (G.start <$> opening F T N C >>= fun y =>
      (A y.1).serve G.answer y.2 >>= fun r => (fun won => G.passed r.2 ∧ won) <$> win (blank (G.record r.2)) r.1 (G.config r.2)) := by
    simp only [whole, played, opening_at, then_map, map_then, then_assoc, map_twice]
    rfl
  rw [e, lazy_map, Core.map_decide, ← law_random]; rfl
theorem fixed_whole (A : Given E → Prog Q R α) (last) : fixed g (whole C G A last) true = avg (unif Key) fun ρ =>
    avg (fixed g (openingAt F T N C ρ)) fun d => avg (fixed g (played G A d)) fun r => fixed g (last ρ r) true := by
  refine (bind_true ..).trans (congrArg _ (funext fun ρ => ?_))
  refine (congrArg (· true) (fixed_bind g (openingAt F T N C ρ) _)).trans ((bind_true ..).trans (congrArg _ (funext fun d => ?_)))
  exact (congrArg (· true) (fixed_bind ..)).trans (bind_true ..)
theorem fixed_passOn {last : α → PK → Prog Q R β} {w : α → PK → β} (h : ∀ s a pk, Yields (fun p : Prog Q R β =>
    fixed g (p.serve G.answer s)) (last a pk) (w a pk)) (A : Given E → Prog Q R α) (d) :
    fixed g (played G ((passOn E last).run A) d) = (fixed g (played G A d)).map fun r => (w r.1 (G.start d).1.1.pk, r.2) := by
  rw [played, run_passOn]
  refine (congrArg _ (Law.serve_bind ..)).trans ((fixed_bind ..).trans (congrArg _ (funext fun r => ?_)))
  exact (congrArg (fun p => fixed g (Prog.serve G.answer p r.2)) (bind_pure _).symm).trans (h r.2 r.1 _ pure)
variable {G} in
theorem Fits.yields (h : Fits G hash) (s y) : Yields (fun p : Prog Q R β => fixed g (p.serve G.answer s)) (hash y) (g (.H y)) :=
  fun k => (congrArg (fixed g) (Law.serve_bind (hash y) k s)).trans (by rw [h.read]; rfl)

/-! ## The reduction to MSIS -/
def solving (M : Mat) (r : Many × G.σ) : Prog Oracle Oracle.Ans Bool :=
  (fun m => decide (Solves M (gap m))) <$> marked n ask (G.config r.2).log.pub.pk r.1
def solver (A : Given E → Prog Q R Many) : Prog Oracle Oracle.Ans Bool := sample (unif Key) >>= fun ρ =>
  .ask (Oracle.expandA ρ) fun M => openingAt F T N C ρ >>= fun d => played G A d >>= solving G n M
theorem msis_body (A : Given E → Prog Q R Many) (a : Rho × Mat) : ((G.toMsis C n).first a >>= fun y =>
    (A y.1).serve (G.toMsis C n).host y.2 >>= fun r => (G.toMsis C n).last r.1 r.2) = (openingAt F T N C a.1 >>= fun d =>
      played G A d >>= fun r => (fun m => (gap m, -a.2.app (gap m))) <$> marked n ask (G.config r.2).log.pub.pk r.1).via (planted a) := by
  simp only [played, Hop.via_bind, Hop.via_serve, Hop.via_map, via_marked, Course.toMsis]
  refine (map_then ..).trans (congrArg _ (funext fun d => ?_))
  refine (congrArg (· >>= _) (Key.serve_carry (fun a x s => (G.answer x s).via (planted a)) a _ _)).trans ((map_then ..).trans ?_)
  simp only [via_call, ask]
  rfl
theorem msis_eq (A : Given E → Prog Q R Many) :
    World.rom.msis65 ((G.toMsis C n).run A) = (lazy Oracle.dist (solver C G n A) (fun _ => none) true).toReal := by
  have a (p : Common.P Prop) : World.rom.env.Pr p =
      (lazy (fun _ => unif Out) ((fun b : Prop => decide b) <$> p) (fun _ => none) true).toReal := by
    rw [lazy_map, Core.map_decide]
    exact congrArg (fun q : PMF Prop => (q True).toReal) ((PMF.pure_bind ..).trans (Key.random_law ..))
  refine (a _).trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_)
  refine (Reprogram.unif_prod _).trans (congrArg _ (funext fun ρ => ?_))
  refine Eq.trans ?_ (lazy_ask_none _ rfl).symm
  refine congrArg _ (funext fun M => ?_)
  refine (congrArg (lazy _ · _) (pure_out ((G.toMsis C n).run A (ρ, M)) fun y => (y.1, y.2) ≠ 0 ∧
    M.app y.1 + y.2 = 0 ∧ size (centred y.1) ≤ 1048182 ∧ size (centred y.2) ≤ 1047554)).trans ?_
  refine (lazy_map ..).trans ((congrArg (fun p => (lazy _ (aside Oracle.dist p) _).map _) (msis_body C G n A (ρ, M))).trans ?_)
  rw [planted_eq, ← via_twice]
  erw [lazy_side]
  refine (congrArg (PMF.map _) (Moment.tables.1 Oracle (Bytes ⊕ Oracle) _ Oracle.Ans (Two (fun _ => Out) Oracle.Ans) Oracle.dist
    (laws (fun _ => unif Out) Oracle.dist) Sum.inr (fun _ => id) _ Sum.inr_injective fun _ => PMF.map_id _)).trans ?_
  rw [lazy_fromTable, ← lazy_map]
  simp only [Option.or_none, then_map, map_twice]
  rfl

/-! ## The split -/
variable {g} in
/-- The valid signatures of a winning list, each once, win as a list of distinct valid signatures. -/
theorem wins_sieve {l a w} (h : Off F T N g l a w) : Wins F T N g l (a.1, a.2.1, sieve g a.1.key a.2.1 a.2.2) w := by
  have mem {s} : s ∈ sieve g a.1.key a.2.1 a.2.2 ↔ s ∈ a.2.2 ∧ Fine (fun y => g (.H y)) a.1.key a.2.1 s := by
    rw [sieve, List.mem_dedup, List.mem_filter, decide_eq_true_iff]
  have nd : (sieve g a.1.key a.2.1 a.2.2).Nodup := List.nodup_dedup _
  exact ⟨⟨fun _ m => let ⟨_, v, e⟩ := List.mem_map.1 m; e ▸ (mem.1 v).2, nd, h.1⟩,
    h.2.imp (.imp fun _ v => ⟨mem.2 ⟨v.1, v.2.1⟩, v.2.2⟩) fun ⟨s, m, s', m', a, b, ne, e⟩ => .inr fun v =>
      ne ((List.nodup_map_iff_inj_on nd).1 v s (mem.2 ⟨m, a⟩) s' (mem.2 ⟨m', b⟩) e)⟩
variable {G} in
theorem split_le (h : Fits G hash) (A : Given E → Prog Q R Many) (short : ∀ x, Leaves (·.2.2.length ≤ n) (A x)) :
    G.success C (pointGoal F T N) A ≤ World.rom.msis65 ((G.toMsis C n).run ((sifting E hash n).run A)) +
      G.success C (beyondGoal F T N) ((packing E hash n).run ((sifting E hash n).run A)) := by
  rw [success_eq, success_eq, msis_eq, add_comm, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Oracle.dist _ _ _ 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero])
  have sift (d) := fixed_passOn G g (w := fun (a : Many) pk => ((a.1, a.2.1, sieve g pk a.2.1 (a.2.2.take n)) : Many))
    (fun s a pk => by
      have := (yields_mapM (fun x => (yields_accepts (h.yields (β := Many) g s) pk a.2.1 x).map (·, x)) (a.2.2.take n)).map fun m =>
        ((a.1, a.2.1, ((m.filter fun e => decide e.1).map (·.2)).dedup) : Many)
      simpa only [sieve, List.filter_map, List.map_map, comp_def, List.map_id'] using this) A d
  have pack (d) := fixed_passOn G g (fun s a pk => (yields_marked (h.yields g s) n pk a).map (boxed a)) ((sifting E hash n).run A) d
  rw [one_mul, add_zero, fixed_whole, fixed_whole, show fixed g (solver C G n _) = fixed g (whole C G _ fun ρ =>
    solving G n (g (.expandA ρ))) from rfl, fixed_whole, ← Hyb.avg_add]
  refine avg_le_avg fun ρ _ => ?_
  rw [← Hyb.avg_add]
  refine avg_le_avg fun d hd => ?_
  erw [pack, sift, avg_map, avg_map, avg_map, ← Hyb.avg_add]
  refine avg_le_avg fun r hr => ?_
  obtain ⟨mat, start⟩ := opened_at C g ρ d hd
  obtain ⟨len, kept⟩ := Key.serve_keeps g (J := fun s => Kept d.1.1.pk (G.config s)) (h.keep g _) (short _) _
    (h.first d ▸ start) r hr
  have one : fixed g (verdict G (pointGoal F T N) r) = _ := (fixed_map ..).trans ((congrArg _ (fixed_point ..)).trans (PMF.pure_map ..))
  have two (f) : fixed g (verdict G (beyondGoal F T N) (f, r.2)) = _ :=
    (fixed_map ..).trans ((congrArg _ (fixed_beyond ..)).trans (PMF.pure_map ..))
  have three (a) : fixed g (solving G n (g (.expandA ρ)) (a, r.2)) = _ := ((yields_marked (δ := Bool) (ev := fixed g)
    (v := fun y => g (.H y)) (hash := ask) (fun _ _ => rfl) n _ a).map _).fixed
  refine (congrArg (· true) one).trans_le (le_of_le_of_eq ?_ (congrArg₂ (· true + · true) (two _) (three _)).symm)
  by_cases yes : G.passed r.2 ∧ Off F T N g (blank (G.record r.2)) r.1 (G.config r.2).log
  swap; · exact le_of_eq_of_le ((congrArg (PMF.pure · true) (@decide_eq_false _ (propDecidable _) yes)).trans
      (PMF.pure_apply_of_ne _ _ (by decide))) zero_le
  have key : r.1.1.key = (G.config r.2).log.pub.pk := kept.2.origin F T N yes.2.1
  have few : (sieve g r.1.1.key r.1.2.1 r.1.2.2).length ≤ n :=
    (List.dedup_sublist _).length_le.trans ((List.length_filter_le ..).trans len)
  have win := (wins_sieve yes.2).packed key
  have view : (G.start d).1.1.pk = r.1.1.key := (h.view d).trans (key.trans kept.1).symm
  refine (PMF.coe_le_one ..).trans (win.elim (fun e => le_add_right ?_) fun e => le_add_left ?_) <;>
    refine ((congrArg (PMF.pure · true) (@decide_eq_true _ (propDecidable _) ?_)).trans (PMF.pure_apply_self _)).ge <;>
    dsimp only <;> rw [view, List.take_of_length_le len, List.take_of_length_le few]
  · exact ⟨yes.1, by rw [← key] at e; exact e⟩
  · exact (congrArg PK.A kept.1).trans mat ▸ e

/-! ## The game after a tampered key generation -/
variable (F T N) in
theorem kept_release (test pk x s) (h : Kept pk s.1.2.2) :
    ∀ r ∈ (fixed g (Release.answer F T N C test x s)).support, Kept pk r.2.1.2.2 := by
  rcases x with x | d
  · simp only [Release.answer, Tamper.answer]
    split_ifs
    · rw [map_twice, fixed_map]
      intro r hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact kept_answer g x _ h y hy
    · intro r hr
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      exact h
  · intro r hr
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    dsimp only
    split_ifs
    exacts [h, ⟨h.1, rfl, h.2.2⟩]
variable (F T N) in
theorem fits (test) : Fits (course F T N C test) (Strong.hash F T N) :=
  ⟨fun _ => rfl, fun _ => rfl, fun y s => by
    simp only [Strong.hash, course, call, Prog.serve, Release.answer, Tamper.answer, Move.isOracle, or_true, if_true]; rfl,
    fun g => kept_release F T N C g test⟩
end Graupel.Tamper.Strong.Front
theorem Graupel.Tamper.Strong.split : Graupel.Tamper.Strong.Split := fun _ F T N C n A => Front.split_le C n (Front.fits F T N C _) A
