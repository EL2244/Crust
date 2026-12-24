import Graupel.Proof.Strong.Release.Split
import Graupel.Turns.Keys.Strong.Proof.Plain.Plan
import Graupel.Turns.Keys.Strong.Proof.Tokens.Split
open Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # After key generation, the strong forms of Graupel: from a list of signatures to MSIS and the packed list -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Plain.Sorting
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.OneMore (planted)
open Graupel.OneMore.Up (Fine gap Solves boxed yields_mapM yields_accepts)
open Graupel.Release.Marks (Mark beyondGoal)
open Graupel.Release.Marks.Up (Wins fixed_beyond)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Sign.Table (lazy_fromTable)
open Graupel.Proof.Text (via_twice serve_kept serve_then map_twice map_then leaves_then leaves_via)
open Graupel.Turns.Keys.FormZero
open Graupel.Tamper (Change)
open Graupel.Tamper.Release (Opens)
open Tokens.Upper (outward aside_empty run_map)
open scoped ENNReal
attribute [local irreducible] Tamper.Short
variable {Q α β : Type} {R : Q → Type} {E : Evaluator} (F : Primitives E) (T N : ℕ) (o : Origin) (C : Finset Party)
  (g : (z : Oracle) → z.Ans)

/-! ## The first layers at a fixed table -/
/-- The answers of the real game, without and with the stages. -/
abbrev real : Runs.Host (scheme F T N) Oracle.Ans Unit := fun x c => (fun r => (r.1, r.2, ())) <$> (model F T N).answer x c.1
abbrev hosted := (graupel F T N C).hosted o (real F T N) (noting F T N Opens) fun _ u => u
theorem hosted_oracle (z s) : hosted F T N o C (.inl (.inl (.oracle z))) s = (·, s) <$> call z := staged_live (.inr rfl)
theorem fixed_ending {last : ∀ {Q : Type} {R : Q → Type}, (Bytes → Prog Q R Out) → PK → α → Prog Q R β} {w : PK → α → β}
    (val : ∀ {Q X : Type} {R : Q → Type} {ev : Prog Q R β → X} {hash}, (∀ y, Yields ev (hash y) (g (.H y))) →
      ∀ pk a, Yields ev (last hash pk a) (w pk a)) (A : Caller F T N o α) (i s) :
    fixed g (((ending Change (scheme F T N) o call last).run A i).serve (hosted F T N o C) s) =
      (fixed g ((A i).serve (hosted F T N o C) s)).map fun r => (w i.1.pk r.1, r.2) := by
  have e : (ending Change (scheme F T N) o call last).run A i =
      A i >>= fun a => ((ending Change (scheme F T N) o call last).last a i.1.pk).via outward := by
    refine (aside_empty ..).trans ((congrArg (fun p => Prog.via outward (p >>= _)) (serve_kept (fun _ => rfl) (A i))).trans ?_)
    exact (congrArg _ (map_then ..)).trans ((Hop.via_bind ..).trans (congrArg (· >>= _) ((via_twice ..).trans (via_self _))))
  rw [e, serve_then, fixed_bind]
  refine congrArg _ (funext fun r => (congrArg (fun p => fixed g ((Prog.via outward p).serve _ r.2)) (bind_pure _).symm).trans ?_)
  exact val (ev := fun p => fixed g ((p.via outward).serve (hosted F T N o C) r.2))
    (fun y k => congrArg (fun p => fixed g (p >>= _)) (hosted_oracle F T N o C (.H y) r.2)) _ _ pure
/-- The output of the layer sifts. -/
def sieve (n : ℕ) (pk : PK) (a : Graupel.Many) : Graupel.Many :=
  (a.1, a.2.1, ((a.2.2.take n).filter fun s => decide (Fine (fun y => g (.H y)) pk a.2.1 s)).dedup)
theorem fixed_sifts (n A i s) : fixed g (((sifts F T N o n).run A i).serve (hosted F T N o C) s) =
    (fixed g ((A i).serve (hosted F T N o C) s)).map fun r => (sieve g n i.1.pk r.1, r.2) := by
  refine fixed_ending F T N o C g (w := sieve g n) (fun h pk a k => ?_) A i s
  refine ((yields_mapM (fun s => (yields_accepts h pk a.2.1 s).map (·, s)) _).map _ k).trans ?_
  simp only [sieve, List.filter_map, List.map_map, comp_def, List.map_id']
theorem fixed_packs (n A i s) : fixed g (((packs F T N o n).run A i).serve (hosted F T N o C) s) =
    (fixed g ((A i).serve (hosted F T N o C) s)).map fun r =>
      (boxed r.1 (OneMore.Up.marks (fun y => g (.H y)) i.1.pk r.1.2.1 (r.1.2.2.take n)), r.2) :=
  fixed_ending F T N o C g (w := fun pk a => boxed a (OneMore.Up.marks _ pk a.2.1 (a.2.2.take n)))
    (fun h pk a => (OneMore.Up.yields_marked h n pk a).map (boxed a)) A i s

/-! ## The reduction to MSIS -/
/-- The dealer for the seed ρ of the matrix. -/
def seeded (ρ : Key) : Dealt (scheme F T N) Change := { graupel F T N C with deal := do
    let κ ← keysAt ρ; let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
    pure (κ, fun i => (⟨Release.dealt F T N κ a K i, fun _ => .idle, fun _ => none⟩ : State E), ()) }
/-- The last step of the reduction. -/
def solving (n : ℕ) (M : Mat) (a : Graupel.Many) (c : Out.Conf F T N × Unit) : Prog Oracle Oracle.Ans (Vec 5 Fq × Vec 6 Fq) :=
  (fun m => (gap m, -M.app (gap m))) <$> OneMore.marked n OneMore.Up.ask c.1.log.pub.pk a
theorem run_msis (n) (B : Caller F T N o Graupel.Many) (a) : (msis F T N o C n).run B a = aside Oracle.dist
    ((Runs.run (seeded F T N C a.1) o C call () (real F T N) (fun _ _ _ _ => ([] : List Unit)) (fun y _ c => solving F T N n a.2 y c)
      (0, 0) (fun _ u => u) B).via (planted a)) := by
  let L (a : Rho × Mat) := (seeded F T N C a.1).playing o C Oracle.dist (planted a) ()
    (fun x c => (fun r => (r.1, r.2, ())) <$> ((model F T N).answer x c.1).via (planted a)) (fun _ _ _ _ => ([] : List Unit))
    (fun (y : Graupel.Many) _ c => (fun m => (gap m, -a.2.app (gap m))) <$>
      OneMore.marked n (fun x => (OneMore.Up.ask x).via (planted a)) c.1.log.pub.pk y) (0, 0)
  have e : (msis F T N o C n).run B a = (L a).run B () :=
    congrArg (aside _) ((map_then ..).trans (bind_congr fun y =>
      (congrArg (· >>= _) (Key.serve_carry (σ := Staged (Dealt.Held (scheme F T N) Unit Unit))
        (Q' := Bytes ⊕ Oracle) (R' := Two (fun _ => Out) Oracle.Ans) (fun a => (L a).host) a (B y.1) y.2)).trans (map_then ..)))
  rw [e, Runs.playing_run, Runs.run_via]
  simp only [solving, real, Hop.via_map, OneMore.Up.via_marked, via_call]
/-- The test of the solution. -/
def solved (n : ℕ) (M : Mat) (a : Graupel.Many) (c : Out.Conf F T N × Unit) : Prog Oracle Oracle.Ans Bool :=
  (fun m => decide (Solves M (gap m))) <$> OneMore.marked n OneMore.Up.ask c.1.log.pub.pk a
def solver (n : ℕ) (B : Caller F T N o Graupel.Many) : Prog Oracle Oracle.Ans Bool :=
  sample (unif Key) >>= fun ρ => .ask (.expandA ρ) fun M => Runs.run (seeded F T N C ρ) o C call () (real F T N) (noting F T N Opens)
    (fun a _ c => solved F T N n M a c) false (fun _ u => u) B
theorem msis_eq (n B) : World.rom.msis65 ((msis F T N o C n).run B) =
    (lazy Oracle.dist (solver F T N o C n B) (fun _ => none) true).toReal := by
  have a (p : Common.P Prop) : World.rom.env.Pr p =
      (lazy (fun _ => unif Out) ((fun b : Prop => decide b) <$> p) (fun _ => none) true).toReal := by
    rw [lazy_map, Core.map_decide]
    exact congrArg (fun q : PMF Prop => (q True).toReal) ((PMF.pure_bind ..).trans (Key.random_law ..))
  refine (a _).trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_)
  refine (Reprogram.unif_prod _).trans (congrArg _ (funext fun ρ => ?_))
  refine Eq.trans ?_ (lazy_ask_none _ rfl).symm
  refine congrArg _ (funext fun M => ?_)
  refine (congrArg (lazy _ · _) (OneMore.Up.pure_out ((msis F T N o C n).run B (ρ, M)) fun y => (y.1, y.2) ≠ 0 ∧
    M.app y.1 + y.2 = 0 ∧ size (Common.centred y.1) ≤ 1048182 ∧ size (Common.centred y.2) ≤ 1047554)).trans ?_
  rw [lazy_map, run_msis, OneMore.Up.planted_eq, ← via_twice]
  erw [Out.lazy_side]
  refine (congrArg (PMF.map _) (Moment.tables.1 Oracle (Bytes ⊕ Oracle) _ Oracle.Ans (Two (fun _ => Out) Oracle.Ans)
    Oracle.dist (laws (fun _ => unif Out) Oracle.dist) Sum.inr (fun _ => id) _ Sum.inr_injective fun _ => PMF.map_id _)).trans ?_
  rw [lazy_fromTable, ← lazy_map, run_map]
  simp only [Option.or_none, solving, map_twice]
  refine congrArg₂ (lazy Oracle.dist) ?_ rfl
  rw [@decide_eq_false _ (propDecidable _) fun h => h.1 rfl]
  exact WithTokens.Upper.run_onto (seeded F T N C ρ) o C call () (real F T N) (noting F T N Opens) id (fun _ => [])
    (fun _ _ => (id_map _).symm) rfl (fun _ _ _ _ _ => rfl) (fun a _ c => solved F T N n M a c) false B

/-! ## The split -/
/-- The log keeps the public key, and its notes are those of the outputs. -/
def Kept (pk : PK) (w : Log (scheme F T N)) : Prop := w.pub.pk = pk ∧ ∀ i r x y k, Event.step i r x y k ∈ w.events → k = notes y
theorem kept_step (pk x s) (h : Kept F T N pk s.2.2.1.2.1.log) : Leaves (Kept F T N pk ·.2.2.2.1.2.1.log) (hosted F T N o C x s) := by
  rcases x with (x | d) | c <;> simp only [staged] <;> split_ifs
  any_goals first | exact h | exact fun _ => h
  refine leaves_then (leaves_then (leaves_then (P := (Kept F T N pk ·.2.log)) ?_ fun _ => id) fun _ => id) fun _ => id
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact fun _ => h
  · rw [Model.answer]
    split_ifs
    swap; · exact h
    refine leaves_bind (leaves_true _) fun c _ => leaves_bind (P := fun y : ((Output × _) × _) × _ => y.1.1.2 = notes y.1.1.1)
      (Text.leaves_serve (P := fun y : (Output × _) × _ => y.1.2 = notes y.1.1) ?_ _ _) fun y e =>
        ⟨h.1, fun _ _ _ _ _ m => (List.mem_cons.1 m).elim (fun u => by cases u; exact e) (h.2 _ _ _ _ _)⟩
    refine leaves_via ?_ _
    cases input (s.2.2.1.2.1.state i : State E).secrets x
    exacts [rfl, leaves_map _ fun _ => rfl]
  · rw [Model.answer, if_neg fun c => c.1]; exact h
  · exact x.elim
variable {F T N} in
theorem Kept.origin {c : Out.Conf F T N} {pk h} (k : Kept F T N pk c.log) (p : (model F T N).Protects c.log true h) :
    h.key = c.log.pub.pk := OneMore.Up.Kept.origin F T N (s := (c, ())) ⟨rfl, k.2⟩ p
section
variable (last : α → List Mark → Out.Conf F T N × Unit → Prog Oracle Oracle.Ans Bool) (A : Caller F T N o α)
/-- The run after the dealer's output y. -/
abbrev after (y : View (scheme F T N) × Keys × Out.Conf F T N) :=
  fixed g ((A ((graupel F T N C).hide y.1)).serve (hosted F T N o C) (some (), none, (y.2.1, y.2.2, ()), []))
theorem fixed_seeded (ρ) : fixed g (Runs.run (seeded F T N C ρ) o C call () (real F T N) (noting F T N Opens) last false (fun _ u => u) A) true =
    avg (fixed g ((seeded F T N C ρ).opening C)) fun y => avg (after F T N o C g A y) fun r =>
      worth (fun a t => fixed g (last a t.2 t.1.2) true) r.1 r.2 := by
  rw [Runs.fixed_run, via_self]
  exact congrArg _ (funext fun y => (congrArg (· true) (fixed_bind ..)).trans ((bind_true ..).trans
    (congrArg _ (funext fun r => fixed_ended ..))))
theorem fixed_dealt : fixed g (Runs.run (graupel F T N C) o C call () (real F T N) (noting F T N Opens) last false (fun _ u => u) A) true =
    avg (unif Key) fun ρ => avg (fixed g ((seeded F T N C ρ).opening C)) fun y => avg (after F T N o C g A y) fun r =>
      worth (fun a t => fixed g (last a t.2 t.1.2) true) r.1 r.2 :=
  (bind_true ..).trans (congrArg _ (funext fun ρ => fixed_seeded F T N o C g last A ρ))
end
theorem seeded_start (ρ) : ∀ y ∈ (fixed g ((seeded F T N C ρ).opening C)).support,
    y.1.1.A = g (.expandA ρ) ∧ Kept F T N y.1.1.pk y.2.2.log := fun y m => by
  simp only [seeded, Dealt.opening, keysAt, sample, call, Functor.map, bind, pure, Prog.bind, fixed, comp_apply,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := m
  exact ⟨rfl, rfl, fun _ _ _ _ _ m => by obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e⟩
theorem list_le (win : Aim F T N Graupel.Many) (n) (A B : Caller F T N o Graupel.Many) (f : _ → PK → Graupel.Many → Graupel.Many)
    (short : ∀ i, Leaves (·.2.2.length ≤ n) (A i))
    (front : ∀ g i s, fixed g ((B i).serve (hosted F T N o C) s) =
      (fixed g ((A i).serve (hosted F T N o C) s)).map fun r => (f g i.1.pk r.1, r.2))
    (sub : ∀ g l a c, a.2.2.length ≤ n → Kept F T N c.log.pub.pk c.log → ∃ p : Prop, fixed g (win l a c) = .pure p ∧
      (p → Wins F T N g l (f g c.log.pub.pk a) c.log ∧ (f g c.log.pub.pk a).2.2.length ≤ n)) :
    chance F T N o C Opens win A ≤
      World.rom.msis65 ((msis F T N o C n).run B) + chance F T N o C Opens (beyondGoal F T N) ((packs F T N o n).run B) := by
  simp only [chance, Runs.chance_eq, msis_eq]
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
    ?_
  refine (lazy_le Oracle.dist _ _ _ 1 0 fun g => ?_).trans_eq ((add_zero _).trans (congrArg (· + _) (one_mul _)))
  rw [one_mul, add_zero]
  refine (fixed_dealt ..).trans_le (le_of_le_of_eq ?_ (congrArg₂ (· + ·) ((bind_true ..).trans
    (congrArg _ (funext fun ρ => fixed_seeded F T N o C g (fun a _ c => solved F T N n (g (.expandA ρ)) a c) B ρ))) (fixed_dealt ..)).symm)
  simp only [← Hyb.avg_add]
  refine avg_le_avg fun ρ _ => avg_le_avg fun y hy => ?_
  simp only [after, fixed_packs, front, avg_map, ← Hyb.avg_add]
  refine avg_le_avg fun r hr => ?_
  obtain ⟨matrix, start⟩ := seeded_start F T N C g ρ y hy
  obtain ⟨len, kept⟩ := Key.serve_keeps g (fun x s j => Crew.mem_fixed (kept_step F T N o C _ x s j) g) (short _) _ start r hr
  obtain ⟨a, t, b, ⟨κ, c, u⟩, l⟩ := r
  have key : c.log.pub.pk = y.1.1.pk := kept.1
  obtain ⟨p, eq, wins⟩ := sub g l a c len (key ▸ kept)
  simp only [worth, comp_apply]
  split_ifs
  swap; · exact zero_le
  have ora (y) : Yields (fixed g : Prog _ _ (List (Prop × OneMore.High × Sig)) → _) (OneMore.Up.ask y) (g (.H y)) := fun _ => rfl
  simp only [fixed_map, eq, fixed_beyond, solved, PMF.pure_map, (OneMore.Up.yields_marked ora _ _ _).fixed]
  by_cases yes : p
  swap; · simp [yes]
  have one {q : Prop} (h : q) : 1 ≤ (PMF.pure (decide q) : PMF Bool) true := by simp [h]
  rw [show ((graupel F T N C).hide y.1).1.pk = c.log.pub.pk from key.symm, ← matrix,
    show y.1.1.A = c.log.pub.A from (congrArg PK.A key).symm, List.take_of_length_le (wins yes).2]
  refine (PMF.coe_le_one ..).trans ?_
  rcases (wins yes).1.packed (kept.origin (wins yes).1.1.2.2) with e | e
  exacts [le_add_left (one e), le_add_right (one e)]
end Sorting
open Classical Common Sorting Graupel.Release.Marks.Up in
theorem split : Split := fun form _ F T N o C n A short => by
  cases form
  swap
  · refine Sorting.list_le F T N o C _ n A A (fun _ _ a => a) short (fun _ _ _ => (PMF.map_id _).symm) fun g l a c len _ =>
      ⟨Listed F T N g a c.log ∧ Release.Marks.released F T N l c.log a.1 a.2.1 < a.2.2.length,
        ((front g (ev := (fixed g : Prog _ _ Prop → _)) (fun _ _ => rfl) a).1 _).trans
          (congrArg PMF.pure (by simp only [Listed, and_assoc])), fun u => ⟨u.imp_right fun u => .inr (.inl u), len⟩⟩
  refine le_of_le_of_eq (Sorting.list_le F T N o C _ n A _ (Sorting.sieve · n) short (fixed_sifts F T N o C · n A) fun g l a c len kept =>
    ⟨_, fixed_point .., fun ⟨prot, win⟩ => ?_⟩) (congrArg₂ (World.rom.msis65 · + chance F T N o C _ _ ·)
      (composes ..).symm (composes ..).symm)
  have mem {s} : s ∈ (Sorting.sieve g n c.log.pub.pk a).2.2 ↔ s ∈ a.2.2 ∧ OneMore.Up.Fine (fun y => g (.H y)) a.1.key a.2.1 s := by
    rw [kept.origin prot, Sorting.sieve, List.take_of_length_le len, List.mem_dedup, List.mem_filter, decide_eq_true_iff]
  refine ⟨⟨⟨fun _ m => let ⟨_, v, e⟩ := List.mem_map.1 m; e ▸ (mem.1 v).2, List.nodup_dedup _, prot⟩,
    win.imp (.imp fun _ v => ⟨mem.2 ⟨v.1, v.2.1⟩, v.2.2⟩) fun ⟨s, m, s', m', u, v, ne, e⟩ => .inr fun w => ne ?_⟩,
    (List.dedup_sublist _).length_le.trans ((List.length_filter_le ..).trans (List.length_take_le ..))⟩
  exact (List.nodup_map_iff_inj_on (List.nodup_dedup _)).1 w s (mem.2 ⟨m, u⟩) s' (mem.2 ⟨m', v⟩) e
end Graupel.Turns.Keys.Strong.Plain
