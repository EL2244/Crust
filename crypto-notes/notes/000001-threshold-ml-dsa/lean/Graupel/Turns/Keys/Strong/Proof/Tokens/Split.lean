import Graupel.Turns.Keys.Proof.Tokens.Split
import Graupel.Turns.Keys.Strong.Proof.Tokens.Goals
import Graupel.Turns.Keys.Strong.Proof.Tokens.Plan
import Graupel.Turns.Whole.Proof.TokenTools
open Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # After key generation, the strong forms with tokens: from a list of signatures to MSIS and the packed list -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens.Upper
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.OneMore (High unpack pack)
open Graupel.OneMore.Up (Fine gap Solves either yields_mapM yields_accepts)
open Graupel.Release.Marks.Up (spot)
open Graupel.Proof.Hops.Core (muOf highOf)
open Graupel.Proof.Sign (Yields yields_recompute)
open Graupel.Proof.Sign.Table (fromTable lazy_fromTable)
open Graupel.Proof.Text (via_twice serve_kept serve_then map_twice map_then then_map then_assoc pure_then leaves_then leaves_via)
open Graupel.Turns.Whole.Mirror (Barred)
open Graupel.Turns.Whole.Mirror.Booked (pickedVal Beyond fixed_beyond)
open Graupel.Turns.Keys.FormZero
open Graupel.Tamper.Release (Opens)
open WithTokens (dealt noting)
open scoped ENNReal
attribute [local irreducible] Tamper.Short
variable {Q α β : Type} {R : Q → Type} {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party)
  (g : (z : Crew.Oracle) → z.Ans)

/-! ## The first layers at a fixed table -/
def outward : (x : Q ⊕ Empty) → Prog Q R (Two R Nothing x) | .inl x => call x | .inr e => e.elim
theorem aside_empty (ν U) (p : Prog (Q ⊕ Empty) (Two R Nothing) α) : Prod.fst <$> p.serve (keeps ν) U = p.via outward := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => rcases x with x | e; exacts [congrArg (Prog.ask x) (funext ih), e.elim]
/-- The answers of the real game, without and with the stages. -/
abbrev real : Runs.Host (Whole.scheme F Z) Crew.Oracle.Ans Unit := fun x c => (fun r => (r.1, r.2, ())) <$> (Whole.model F Z).answer x c.1
abbrev hosted := (dealt F Z C).hosted o (real F Z) (noting F Z Opens) fun _ u => u
theorem hosted_oracle (z s) : hosted F Z o C (.inl (.inl (.oracle z))) s = (·, s) <$> call z := staged_live (.inr rfl)
theorem fixed_ending {last : ∀ {Q : Type} {R : Q → Type}, (Bytes → Prog Q R Out) → PK → α → Prog Q R β} {w : PK → α → β}
    (val : ∀ {Q X : Type} {R : Q → Type} {ev : Prog Q R β → X} {hash}, (∀ y, Yields ev (hash y) (g (.inl (.H y)))) →
      ∀ pk a, Yields ev (last hash pk a) (w pk a)) (A : Caller F Z o α) (i s) :
    fixed g (((ending Shift (Whole.scheme F Z) o ora last).run A i).serve (hosted F Z o C) s) =
      (fixed g ((A i).serve (hosted F Z o C) s)).map fun r => (w i.1.pk r.1, r.2) := by
  have e : (ending Shift (Whole.scheme F Z) o ora last).run A i =
      A i >>= fun a => ((ending Shift (Whole.scheme F Z) o ora last).last a i.1.pk).via outward := by
    refine (aside_empty ..).trans ((congrArg (fun p => Prog.via outward (p >>= _)) (serve_kept (fun _ => rfl) (A i))).trans ?_)
    exact (congrArg _ (map_then ..)).trans ((Hop.via_bind ..).trans (congrArg (· >>= _) ((via_twice ..).trans (via_self _))))
  rw [e, serve_then, fixed_bind]
  refine congrArg _ (funext fun r => (congrArg (fun p => fixed g ((Prog.via outward p).serve _ r.2)) (bind_pure _).symm).trans ?_)
  exact val (ev := fun p => fixed g ((p.via outward).serve (hosted F Z o C) r.2))
    (fun y k => congrArg (fun p => fixed g (p >>= _)) (hosted_oracle F Z o C (.inl (.H y)) r.2)) _ _ pure
theorem yields_marked {δ X : Type} {ev : Prog Q R δ → X} {hash} {v : Bytes → Out} (h : ∀ y, Yields ev (hash y) (v y)) (n pk) (a : Listed) :
    Yields ev (marked n hash pk a) (OneMore.Up.marks v pk a.2.1 (a.2.2.take n)) :=
  yields_mapM (fun s => (yields_accepts h pk a.2.1 s).bind ((yields_recompute h pk a.2.1 s).bind
    (f := fun r => pure (Fine v pk a.2.1 s, r.2.1, s)) (.pure _))) _
/-- The outputs of the layers sifts and packs. -/
def sieve (n : ℕ) (pk : PK) (a : Listed) : Listed :=
  (a.1, a.2.1, ((a.2.2.take n).filter fun s => decide (Fine (fun y => g (.inl (.H y))) pk a.2.1 s)).dedup)
def boxed (a : Listed) (m : List (Prop × High × Sig)) : Forgery Crew.types :=
  ⟨a.1, a.2.1, ⟨if (∀ e ∈ m, e.1) ∧ (m.map (·.2.1)).Nodup then pack (m.map (·.2)) else [], 0, fun _ => false⟩⟩
theorem fixed_sifts (n A i s) : fixed g (((sifts F Z o n).run A i).serve (hosted F Z o C) s) =
    (fixed g ((A i).serve (hosted F Z o C) s)).map fun r => (sieve g n i.1.pk r.1, r.2) := by
  refine fixed_ending F Z o C g (w := sieve g n) (fun h pk a k => ?_) A i s
  refine ((yields_mapM (fun s => (yields_accepts h pk a.2.1 s).map (·, s)) _).map _ k).trans ?_
  simp only [sieve, List.filter_map, List.map_map, comp_def, List.map_id']
theorem fixed_packs (n A i s) : fixed g (((packs F Z o n).run A i).serve (hosted F Z o C) s) =
    (fixed g ((A i).serve (hosted F Z o C) s)).map fun r =>
      (boxed r.1 (OneMore.Up.marks (fun y => g (.inl (.H y))) i.1.pk r.1.2.1 (r.1.2.2.take n)), r.2) :=
  fixed_ending F Z o C g (w := fun pk a => boxed a (OneMore.Up.marks _ pk a.2.1 (a.2.2.take n)))
    (fun h pk a => (yields_marked h n pk a).map (boxed a)) A i s

/-! ## The reduction to MSIS -/
/-- The dealer for the seed ρ of the matrix. -/
def seeded (ρ : Key) : Dealt (Whole.scheme F Z) Shift := { dealt F Z C with deal := do
    let κ ← (keysAt ρ).via ora; let a ← sample (unif (Fin Z.f → RQ)); let K ← sample (unif (Party × Party → Key))
    let b ← sample (unif (Fin Z.f → Vec 5 Fq))
    pure (κ, Whole.Pass.dealt F Z κ a K b, ()) }
theorem opening_at : (dealt F Z C).opening C = sample (unif Key) >>= fun ρ => (seeded F Z C ρ).opening C := rfl
def cellOf (a : Rho × Mat) : Tab Crew.Oracle.Ans := update (fun _ => none) (.inl (.expandA a.1)) (some a.2)
abbrev planted (a : Rho × Mat) (z : Crew.Oracle) : Prog (Bytes ⊕ Crew.Oracle) (Two (fun _ => Out) Crew.Oracle.Ans) z.Ans :=
  (fromTable (cellOf a) z).via fun z => id <$> call (Sum.inr z)
theorem msis_planted (n) : msis F Z o C n = toMsis o ora n C (Whole.model F Z) (seeded F Z C) planted := by
  refine congrArg (toMsis o ora n C (Whole.model F Z) (seeded F Z C)) (funext fun a => funext ?_)
  rintro (z | z)
  · cases z
    case expandA ρ =>
      by_cases h : ρ = a.1
      · subst h; simp only [planted, fromTable, cellOf, update_self, if_true]; rfl
      · rw [planted, fromTable, cellOf, update_of_ne (by simpa using h)]; exact if_neg h
    all_goals rw [planted, fromTable, cellOf, update_of_ne (by intro h; cases h)]; rfl
  · rw [planted, fromTable, cellOf, update_of_ne (by intro h; cases h)]; rfl
theorem via_marked {Q' : Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x)) (n) (hash : Bytes → Prog Q R Out) (pk) (a : Listed) :
    (marked n hash pk a).via r = marked n (fun y => (hash y).via r) pk a := OneMore.Up.via_marked n r hash pk (⟨pk, 0, ∅, ()⟩, a.2)
/-- The last step of the reduction. -/
def solving (n : ℕ) (M : Mat) (a : Listed) (c : Whole.Conf F Z × Unit) : Prog Crew.Oracle Crew.Oracle.Ans (Vec 5 Fq × Vec 6 Fq) :=
  (fun m => (gap m, -M.app (gap m))) <$> marked n (fun y => ora (.H y)) c.1.log.pub.pk a
theorem run_msis (n) (B : Caller F Z o Listed) (a) : (msis F Z o C n).run B a = aside Crew.Oracle.dist ((Runs.run (seeded F Z C a.1) o C
    call () (real F Z) (fun _ _ _ _ => ([] : List Unit)) (fun y _ c => solving F Z n a.2 y c) (0, 0) (fun _ u => u) B).via (planted a)) := by
  let L (a : Rho × Mat) := (seeded F Z C a.1).playing o C Crew.Oracle.dist (planted a) ()
    (fun x c => (fun r => (r.1, r.2, ())) <$> ((Whole.model F Z).answer x c.1).via (planted a)) (fun _ _ _ _ => ([] : List Unit))
    (fun (y : Listed) _ c => (fun m => (gap m, -a.2.app (gap m))) <$> marked n (fun x => (ora (.H x)).via (planted a)) c.1.log.pub.pk y) (0, 0)
  have e : (toMsis o ora n C (Whole.model F Z) (seeded F Z C) planted).run B a = (L a).run B () :=
    congrArg (aside _) ((map_then ..).trans (bind_congr fun y =>
      (congrArg (· >>= _) (Key.serve_carry (σ := Staged (Dealt.Held (Whole.scheme F Z) Unit Unit))
        (Q' := Bytes ⊕ Crew.Oracle) (R' := Two (fun _ => Out) Crew.Oracle.Ans) (fun a => (L a).host) a (B y.1) y.2)).trans (map_then ..)))
  rw [msis_planted, e, Runs.playing_run, Runs.run_via]
  have e' := via_marked (planted a) n fun y => ora (.H y)
  simp only [solving, real, Hop.via_map, e', via_call]
theorem run_map {Aux Mark O D N σ γ Y : Type} {RO : O → Type} {S : Scheme (terms Aux Mark) O RO} {K : Dealt S D} {V : Y → Type} (f : β → γ)
    (ora) (u : σ) (host) (note : Noting S N) (last : α → List N → Config S × σ → Prog Y V β) (lost turn A) :
    f <$> Runs.run K o C ora u host note last lost turn A =
      Runs.run K o C ora u host note (fun a l s => f <$> last a l s) (f lost) turn A := by
  refine (then_map ..).trans (bind_congr fun y => (then_map ..).trans (bind_congr ?_))
  rintro ⟨a, t, _ | b, s⟩
  · rfl
  · exact (map_twice ..).trans (Eq.symm ((map_twice ..).trans (by cases b <;> rfl)))
/-- The test of the solution. -/
def solved (n : ℕ) (M : Mat) (a : Listed) (c : Whole.Conf F Z × Unit) : Prog Crew.Oracle Crew.Oracle.Ans Bool :=
  (fun m => decide (Solves M (gap m))) <$> marked n (fun y => ora (.H y)) c.1.log.pub.pk a
def solver (n : ℕ) (B : Caller F Z o Listed) : Prog Crew.Oracle Crew.Oracle.Ans Bool :=
  sample (unif Key) >>= fun ρ => .ask (.inl (.expandA ρ)) fun M => Runs.run (seeded F Z C ρ) o C call () (real F Z) (noting F Z Opens)
    (fun a _ c => solved F Z n M a c) false (fun _ u => u) B
theorem msis_eq (n B) : World.rom.msis65 ((msis F Z o C n).run B) =
    (lazy Crew.Oracle.dist (solver F Z o C n B) (fun _ => none) true).toReal := by
  have a (p : Common.P Prop) : World.rom.env.Pr p =
      (lazy (fun _ => unif Out) ((fun b : Prop => decide b) <$> p) (fun _ => none) true).toReal := by
    rw [lazy_map, Core.map_decide]
    exact congrArg (fun q : PMF Prop => (q True).toReal) ((PMF.pure_bind ..).trans (Key.random_law ..))
  refine (a _).trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_)
  refine (Reprogram.unif_prod _).trans (congrArg _ (funext fun ρ => ?_))
  refine Eq.trans ?_ (lazy_ask_none _ rfl).symm
  refine congrArg _ (funext fun M => ?_)
  refine (congrArg (lazy _ · _) (OneMore.Up.pure_out ((msis F Z o C n).run B (ρ, M)) fun y => (y.1, y.2) ≠ 0 ∧
    M.app y.1 + y.2 = 0 ∧ size (Common.centred y.1) ≤ 1048182 ∧ size (Common.centred y.2) ≤ 1047554)).trans ?_
  rw [lazy_map, run_msis, ← via_twice]
  erw [Out.lazy_side]
  refine (congrArg (PMF.map _) (Moment.tables.1 Crew.Oracle (Bytes ⊕ Crew.Oracle) _ Crew.Oracle.Ans (Two (fun _ => Out) Crew.Oracle.Ans)
    Crew.Oracle.dist (laws (fun _ => unif Out) Crew.Oracle.dist) Sum.inr (fun _ => id) _ Sum.inr_injective fun _ => PMF.map_id _)).trans ?_
  rw [lazy_fromTable, ← lazy_map, run_map]
  simp only [Option.or_none, solving, map_twice]
  refine congrArg₂ (lazy Crew.Oracle.dist) ?_ (funext fun _ => by simp only [cellOf]; congr)
  rw [@decide_eq_false _ (propDecidable _) fun h => h.1 rfl]
  exact WithTokens.Upper.run_onto (seeded F Z C ρ) o C call () (real F Z) (noting F Z Opens) id (fun _ => [])
    (fun _ _ => (id_map _).symm) rfl (fun _ _ _ _ _ => rfl) (fun a _ c => solved F Z n M a c) false B

/-! ## Lists that win -/
/-- The log keeps the public key, and no step has a note. -/
def Kept (pk : PK) (w : Log (Whole.scheme F Z)) : Prop := w.pub.pk = pk ∧ ∀ i r x y k, Event.step i r x y k ∈ w.events → k = []
theorem kept_step (pk x s) (h : Kept F Z pk s.2.2.1.2.1.log) : Leaves (Kept F Z pk ·.2.2.2.1.2.1.log) (hosted F Z o C x s) := by
  rcases x with (x | d) | c <;> simp only [staged] <;> split_ifs
  any_goals first | exact h | exact fun _ => h
  refine leaves_then (leaves_then (leaves_then (P := (Kept F Z pk ·.2.log)) ?_ fun _ => id) fun _ => id) fun _ => id
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact fun _ => h
  · rw [Model.answer]
    split_ifs
    swap; · exact h
    refine fun c => leaves_bind (P := fun _ => True) (p := .ret c) trivial fun c _ => leaves_bind (P := (·.1.1.2 = []))
      (Text.leaves_serve (P := fun y : (_ × List _) × _ => y.1.2 = []) ?_ _ _) fun y e => ⟨h.1, fun _ _ _ _ _ m => (List.mem_cons.1 m).elim (fun u => by cases u; exact e) (h.2 _ _ _ _ _)⟩
    refine leaves_via ?_ _
    cases Whole.input Z (s.2.2.1.2.1.state i : Whole.State E).secrets x
    exacts [rfl, leaves_map _ fun _ => rfl]
  · rw [Model.answer, if_neg fun c => c.1]; exact h
  · exact x.elim
variable {F Z}
theorem Kept.origin {pk w h} (k : Kept F Z pk w) (p : (Whole.model F Z).Protects w true h) : h.key = pk := by
  rcases p.1 with e | ⟨_, -, i, -, run, aux, -, x, y, n, ev, m⟩
  · rw [show h = _ from e]; exact k.1
  · rw [k.2 _ _ _ _ _ ev] at m; cases m
/-- Distinct valid signatures, with a point that was not picked, more entries than attempts that excuse, or two at one point. -/
def Wins (l : List Whole.Pass.Entry) (a : Listed) (w : Log (Whole.scheme F Z)) : Prop :=
  (∀ s ∈ a.2.2, Fine (fun y => g (.inl (.H y))) w.pub.pk a.2.1 s) ∧ a.2.2.Nodup ∧ (Whole.model F Z).Protects w true a.1 ∧
  ((∃ s ∈ a.2.2, spot (fun z => g (.inl z)) w.pub.pk a.2.1 s ∉ pickedVal g l w a.1 a.2.1) ∨
    excused F Z l w a.1 a.2.1 < a.2.2.length ∨ ¬ (a.2.2.map (spot (fun z => g (.inl z)) w.pub.pk a.2.1)).Nodup)
variable {g} in
/-- A member was barred, two of the signatures solve MSIS, or the packed list goes beyond the attempts that excuse. -/
theorem Wins.packed {k a w} (win : Wins (F := F) (Z := Z) g k a w) :
    let v (y : Bytes) : Out := g (.inl (.H y)); let x := OneMore.Up.marks v w.pub.pk a.2.1 a.2.2
    Barred w ((Whole.named F Z w).map fun m => (m, muOf v w.pub.pk m)) ∨ Solves w.pub.A (gap x) ∨ Beyond g k w (boxed a x) := by
  obtain ⟨h, m, l⟩ := a
  obtain ⟨fine, nd, prot, win⟩ := win
  dsimp only at fine nd prot win ⊢
  refine (Classical.em _).imp_right fun free => (either (pk := w.pub.pk) (a := (⟨w.pub.pk, 0, ∅, ()⟩, m, l)) fine nd).symm.imp_right
    fun e => ⟨prot, free, ?_⟩
  by_cases more : excused F Z k w h m < l.length
  · exact .inr (more.trans_eq e.symm)
  replace win := win.imp_right (·.resolve_left more)
  have some : l ≠ [] := by rintro rfl; simp at win
  simp only [boxed, OneMore.Up.boxed] at e ⊢
  split_ifs at e ⊢ with c
  swap; · exact (some (List.eq_nil_of_length_eq_zero (e.symm.trans (by simp [unpack])))).elim
  obtain ⟨x, hx, new⟩ := win.resolve_right (not_not.2 (by
    have := c.2
    simp only [OneMore.Up.marks, List.map_map] at this
    exact (List.nodup_map_iff_inj_on nd).2 fun a ha b hb e => (List.nodup_map_iff_inj_on nd).1 this a ha b hb
      (Games.encodings.2.1 (List.append_cancel_left e))))
  refine .inl ⟨(highOf (fun y => g (.inl (.H y))) w.pub.pk x, x), ?_, new⟩
  rw [OneMore.unpacks _ fun e he => ?_]
  · exact List.mem_map.2 ⟨_, List.mem_map_of_mem hx, rfl⟩
  · obtain ⟨_, he', rfl⟩ := List.mem_map.1 he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he'
    exact (congrArg List.length (fine y hy).1.2).trans (length_take48 _)
theorem fixed_barred (a : α) (c : Whole.Conf F Z) : fixed g (Whole.barred F Z a c) = .pure
    (Barred c.log ((Whole.named F Z c.log).map fun m => (m, muOf (fun y => g (.inl (.H y))) c.log.pub.pk m))) :=
  (Mirror.yields_then (yields_mapM (fun _ => (Sign.yields_digest (yields_hash g) _ _).map _) _) _).fixed
variable (F Z)

/-! ## The split -/
section
variable (last : α → List Whole.Pass.Entry → Whole.Conf F Z × Unit → Prog Crew.Oracle Crew.Oracle.Ans Bool) (A : Caller F Z o α)
/-- The run after the dealer's output y. -/
abbrev after (y : View (Whole.scheme F Z) × Keys × Whole.Conf F Z) :=
  fixed g ((A ((dealt F Z C).hide y.1)).serve (hosted F Z o C) (some (), none, (y.2.1, y.2.2, ()), []))
theorem fixed_seeded (ρ) : fixed g (Runs.run (seeded F Z C ρ) o C call () (real F Z) (noting F Z Opens) last false (fun _ u => u) A) true =
    avg (fixed g ((seeded F Z C ρ).opening C)) fun y => avg (after F Z o C g A y) fun r =>
      worth (fun a t => fixed g (last a t.2 t.1.2) true) r.1 r.2 := by
  rw [Runs.fixed_run, via_self]
  exact congrArg _ (funext fun y => (congrArg (· true) (fixed_bind ..)).trans ((bind_true ..).trans
    (congrArg _ (funext fun r => fixed_ended ..))))
theorem fixed_dealt : fixed g (Runs.run (dealt F Z C) o C call () (real F Z) (noting F Z Opens) last false (fun _ u => u) A) true =
    avg (unif Key) fun ρ => avg (fixed g ((seeded F Z C ρ).opening C)) fun y => avg (after F Z o C g A y) fun r =>
      worth (fun a t => fixed g (last a t.2 t.1.2) true) r.1 r.2 :=
  (bind_true ..).trans (congrArg _ (funext fun ρ => fixed_seeded F Z o C g last A ρ))
end
theorem seeded_start (ρ) : ∀ y ∈ (fixed g ((seeded F Z C ρ).opening C)).support,
    y.1.1.A = g (.inl (.expandA ρ)) ∧ Kept F Z y.1.1.pk y.2.2.log := fun y m => by
  simp only [seeded, Dealt.opening, keysAt, ora, sample, call, Prog.via, Functor.map, bind, pure, Prog.bind, fixed, comp_apply,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := m
  exact ⟨rfl, rfl, fun _ _ _ _ _ m => by obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e⟩
theorem list_le (win : Whole.Pass.Aim F Z Listed) (n) (A B : Caller F Z o Listed) (f : _ → PK → Listed → Listed)
    (short : ∀ i, Leaves (·.2.2.length ≤ n) (A i))
    (front : ∀ g i s, fixed g ((B i).serve (hosted F Z o C) s) =
      (fixed g ((A i).serve (hosted F Z o C) s)).map fun r => (f g i.1.pk r.1, r.2))
    (sub : ∀ g l a c, a.2.2.length ≤ n → Kept F Z c.log.pub.pk c.log → ∃ p : Prop, fixed g (win l a c) = .pure p ∧
      (p → Wins g l (f g c.log.pub.pk a) c.log ∧ (f g c.log.pub.pk a).2.2.length ≤ n)) :
    WithTokens.chance F Z o C Opens win A ≤ WithTokens.chance F Z o C Opens (WithTokens.barred F Z) A +
      World.rom.msis65 ((msis F Z o C n).run B) + WithTokens.chance F Z o C Opens (beyond F Z) ((packs F Z o n).run B) := by
  simp only [WithTokens.chance, Runs.chance_eq, msis_eq]
  rw [add_assoc, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩⟩)
    ((Sign.Tokens.Tool.lazy_le_sum Crew.Oracle.dist _ _ ![_, _] fun g => le_of_le_of_eq ?_ (congrArg _ (Fin.sum_univ_two _).symm)).trans_eq
      (congrArg _ (Fin.sum_univ_two _)))
  refine (fixed_dealt ..).trans_le (le_of_le_of_eq ?_ (congrArg₂ (· + ·) (fixed_dealt ..) (congrArg₂ (· + ·) ((bind_true ..).trans
    (congrArg _ (funext fun ρ => fixed_seeded F Z o C g (fun a _ c => solved F Z n (g (.inl (.expandA ρ))) a c) B ρ))) (fixed_dealt ..))).symm)
  simp only [← Hyb.avg_add]
  refine avg_le_avg fun ρ _ => avg_le_avg fun y hy => ?_
  simp only [after, fixed_packs, front, avg_map, ← Hyb.avg_add]
  refine avg_le_avg fun r hr => ?_
  obtain ⟨matrix, start⟩ := seeded_start F Z C g ρ y hy
  obtain ⟨len, kept⟩ := Key.serve_keeps g (fun x s j => Crew.mem_fixed (kept_step F Z o C _ x s j) g) (short _) _ start r hr
  obtain ⟨a, t, b, ⟨κ, c, u⟩, l⟩ := r
  have key : c.log.pub.pk = y.1.1.pk := kept.1
  obtain ⟨p, eq, wins⟩ := sub g l a c len (key ▸ kept)
  simp only [worth, comp_apply]
  split_ifs
  swap; · exact zero_le
  simp only [fixed_map, eq, fixed_beyond, WithTokens.barred, fixed_barred, solved, PMF.pure_map,
    (yields_marked (yields_hash g) _ _ _).fixed]
  by_cases yes : p
  swap; · simp [yes]
  have one {q : Prop} (h : q) : 1 ≤ (PMF.pure (decide q) : PMF Bool) true := by simp [h]
  rw [show ((dealt F Z C).hide y.1).1.pk = c.log.pub.pk from key.symm, ← matrix, show y.1.1.A = c.log.pub.A from (congrArg PK.A key).symm,
    List.take_of_length_le (wins yes).2]
  refine (PMF.coe_le_one ..).trans ?_
  rcases (wins yes).1.packed with e | e | e
  exacts [le_add_right (one e), le_add_left (le_add_right (one e)), le_add_left (le_add_left (one e))]
end Upper
open Classical Common Upper in
theorem split : Split := fun form _ F Z o C n A short => by
  cases form
  swap
  · exact list_le F Z o C _ n A A (fun _ _ a => a) short (fun _ _ _ => (PMF.map_id _).symm) fun g l a c len kept =>
      ⟨_, fixed_oneMore .., fun ⟨ok, nd, prot, more⟩ => ⟨⟨kept.origin prot ▸ ok, nd, prot, .inr (.inl more)⟩, len⟩⟩
  refine le_of_le_of_eq (list_le F Z o C _ n A _ (sieve · n) short (fixed_sifts F Z o C · n A) fun g l a c len kept =>
    ⟨_, fixed_byPoints .., fun ⟨prot, win⟩ => ?_⟩) (congrArg₂ (_ + World.rom.msis65 · + WithTokens.chance F Z o C _ _ ·)
      (composes ..).symm (composes ..).symm)
  rw [kept.origin prot] at win
  have mem {s} : s ∈ (sieve g n c.log.pub.pk a).2.2 ↔ s ∈ a.2.2 ∧ OneMore.Up.Fine (fun y => g (.inl (.H y))) c.log.pub.pk a.2.1 s := by
    rw [sieve, List.take_of_length_le len, List.mem_dedup, List.mem_filter, decide_eq_true_iff]
  refine ⟨⟨fun _ m => (mem.1 m).2, List.nodup_dedup _, prot, win.imp (.imp fun _ v => ⟨mem.2 ⟨v.1, v.2.1⟩, v.2.2⟩)
    fun ⟨s, m, s', m', u, v, ne, e⟩ => .inr fun w => ne ?_⟩,
    (List.dedup_sublist _).length_le.trans ((List.length_filter_le ..).trans (List.length_take_le ..))⟩
  exact (List.nodup_map_iff_inj_on (List.nodup_dedup _)).1 w s (mem.2 ⟨m, u⟩) s' (mem.2 ⟨m', v⟩) e
end Graupel.Turns.Keys.Strong.Tokens
