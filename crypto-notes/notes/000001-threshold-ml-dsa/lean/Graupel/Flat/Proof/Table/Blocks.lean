import Graupel.Flat.Proof.Table.Batch
import Graupel.Proof.SignLabelLwr
/-! # Flat Graupel: the games on written blocks, the generator's solver and fresh blocks -/
noncomputable section
namespace Graupel.Flat.Signer.Routes
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps asked)
open Graupel.Proof.Sign.Labels (Tied layer_tied with_told fixed_second)
open Graupel.Lock (told told_map told_bind told_sample told_each told_pure told_call told_via fixed_told with_via)
open scoped ENNReal
variable {Q Z β γ ρ σ : Type} {R : Q → Type} {V : Z → Type} (C : Caps)

def marks (z : Mid) (T : Marks) : Prog Mid Mid.Ans (z.Ans × Marks) := (·, T) <$> match z with
  | .inl z => call (Sum.inl z)
  | .inr z => T.read (fun z => call (Sum.inr z)) z
def mixed (real : Bool) (K : GeneratorSeed) (x : Batch) (n : ℕ) (T : Marks) : PMF (Option (Digest × List Named × Marks)) :=
  if n + x.extra < C.blocks then ((unif _).bind fun ids => rewritten (making real K) ids x T).map some else .pure none
def mixing (b : Bool) (k : Holder × GeneratorSeed) : Code Mid.Ans Mid.Ans Named Batch Digest Try Marks :=
  real C k.1 (fun z => call (Sum.inl z)) marks fun x n T => sample (mixed C b k.2 x n T)
/-- Batches write their points, and blocks come from the seed or are fresh. -/
def hybrid (b : Bool) : Game Given MidReply Output := .on Mid.dist
  (do let k ← sample holders; let K ← sample (unif GeneratorSeed); pure (k.toGiven, (k, K), Tries.start, fun _ => none))
  (hosting C (mixing C b) (·.1.pk)) fun o s => (mixing C b s.1).forges s.1.1.pk o s.2
section
variable (k : Holder) {up : (z : Inner) → Prog Q R z.Ans} (ora : (z : Z) → σ → Prog Q R (V z × σ))
  (more : γ → ℕ → σ → Prog Q R (Option (ρ × List Named × σ))) {a : (x : Q) → PMF (R x)} {G : (z : Inner) → z.Ans}
  (h : ∀ z, told a (up z) = .pure (G z))
include h
theorem told_use (u : Use) (t : Tries Named Try) (s : σ) : told a ((real C k up ora more).serve C k.pk (.use u) (t, s)) =
    (fixed G (trying C k u t)).map fun r => (r.1, after t r.2.1, s) := by
  rw [real_use, told_map, told_via, fixed_told, funext h]
theorem told_forges (o : Output) (t : Tries Named Try) (s : σ) :
    told a ((real C k up ora more).forges k.pk o (t, s)) = fixed G (ending C k o t) := by
  rw [real_forges, told_via, fixed_told, funext h]
end
theorem fixed_drawn (g : (z : Z) → V z) (p : PMF β) : fixed g (sample p) = p := PMF.bind_pure p
instance : ∀ z : Inner, Countable z.Ans
  | .inl (.H _) => inferInstanceAs (Countable Out)
  | .inl (.last ..) => inferInstanceAs (Countable LastStream)
  | .inr _ => inferInstanceAs (Countable LockMatrix)
instance : ∀ z : Label, Countable z.Ans
  | .coin .. => inferInstanceAs (Countable Digest)
  | .blockId .. => inferInstanceAs (Countable Seed)
  | .streams _ => inferInstanceAs (Countable Streams)

/-! ## The solver of the generator -/
def aside' (a : (x : Q) → PMF (R x)) (G : (z : Mid) → z.Ans) : (y : Q ⊕ Mid) → PMF (Two R Mid.Ans y)
  | .inl x => a x
  | .inr z => .pure (G z)
theorem told_side (a : (x : Q) → PMF (R x)) (G : (z : Mid) → z.Ans) (z : Inner) :
    told (aside' a G) (call (Sum.inr (Sum.inl z))) = .pure (G (.inl z)) := told_call ..
theorem told_mid (G : (z : Mid) → z.Ans) (z : Inner) : told (fun z => .pure (G z)) (call (Sum.inl z)) = .pure (G (.inl z)) :=
  told_call ..
theorem told_marking {a : (x : Q) → PMF (R x)} (G : (z : Mid) → z.Ans) {make : Prog Q R (Streams × Clear)} {k : Holder}
    {K : GeneratorSeed} {b : Bool} (h : told a make = making b K) (x) (t : Tries Named Try) (T : Marks) :
    told (aside' a G) ((marking C make k).serve C k.pk x (t, T)) = fixed G ((mixing C b (k, K)).serve C k.pk x (t, T)) := by
  rcases x with (z | z) | x | u
  · exact PMF.pure_bind ..
  · refine (told_map ..).trans (Eq.trans (congrArg _ ?_) (fixed_map ..).symm)
    refine (told_map ..).trans (Eq.trans (congrArg _ ?_) (fixed_map ..).symm)
    show told _ ((T z).elim _ _) = fixed G ((T z).elim _ _)
    cases T z; exacts [PMF.pure_bind .., rfl]
  · refine (told_map ..).trans (Eq.trans (congrArg _ ?_) (fixed_map ..).symm)
    show told _ (if _ then _ else _) = fixed G (sample (mixed ..))
    rw [mixed, fixed_drawn]
    split_ifs; swap; · rfl
    rw [told_bind, told_sample, PMF.map_bind, ← h]
    refine congrArg _ (funext fun ids => ?_)
    rw [told_map, told_rewrite, told_via]
    exact congrArg (fun a => (rewritten (told a make) ids x T).map some) (funext fun _ => told_call ..)
  · exact (told_use C _ _ _ (told_side a G) ..).trans ((fixed_told ..).trans (told_use C _ _ _ (told_mid G) ..)).symm
variable (B : Given → Prog (Call Mid Batch) MidReply Output)
abbrev Asked : Unit → Type := fun _ => Streams × Clear
theorem inward {α : Type} (p : Prog Inner Inner.Ans α) :
    Law.Calls Sum.isLeft (p.via fun z => call (R := Two Asked Mid.Ans) (Sum.inr (Sum.inl z))) 0 := by
  refine Lock.calls_none (fun _ => ?_) p
  exact ⟨le_rfl, fun _ => trivial⟩
theorem marking_spends (k : Holder) (x) (t : Tries Named Try) (T : Marks) (m : ℕ) (le : C.blocks - t.blocks.length ≤ m) :
    Law.Spends Sum.isLeft ((marking C (R := Asked) (call ()) k).serve C k.pk x (t, T)) m
      fun y j => C.blocks - y.2.1.blocks.length ≤ j := by
  rcases x with (z | z) | x | u
  · exact ⟨Nat.zero_le _, fun _ => le⟩
  · refine Law.spends_map.2 (Law.spends_map.2 ?_)
    show Law.Spends _ ((T z).elim _ _) _ _
    cases T z; exacts [⟨Nat.zero_le _, fun _ => le⟩, le]
  · refine Law.spends_map.2 ?_
    show Law.Spends _ (if _ then _ else _) _ _
    by_cases room : t.blocks.length + x.extra < C.blocks
    swap; · rw [if_neg room]; exact le
    rw [if_pos room]
    intro ids _
    refine Law.spends_map.2 ?_
    intro d _
    refine (Law.spends_bind (p := each (x.extra + 1) fun _ => call (R := Two Asked Mid.Ans) (Sum.inl ()))).2
      (Law.spends_of_calls (calls_each (n := 1) fun _ => calls_one _) (by omega) fun r j e => ?_)
    show C.blocks - (t.blocks ++ List.ofFn _).length ≤ j
    rw [List.length_append, List.length_ofFn]; omega
  · rw [marking, real_use]
    exact Law.spends_map.2 (Law.spends_of_calls (inward _) (Nat.zero_le _) fun _ _ e => le.trans e)
theorem blocks_asks : Asks ((toBlocks C).run B ()) C.blocks := by
  have run (k : Holder) := calls_run (c := Sum.isLeft) (h := hosting C (marking C (R := Asked) (call ())) (·.pk))
    (l := fun o s => (marking C (call ()) s.1).forges s.1.pk o s.2) (fun s => C.blocks - s.2.1.blocks.length)
    (fun x s m le => Law.spends_map.2 (marking_spends C s.1 x s.2.1 s.2.2 m le))
    (fun o ⟨k, t, T⟩ => by rw [marking, real_forges]; exact inward _) (B k.toGiven) (k, .start, fun _ => none) _ (Nat.sub_le ..)
  exact calls_aside Mid.dist fun k _ => run k
theorem blocks_eq (cap : C.blocks ≤ 2 ^ 64) (b : Bool) :
    (hybrid C b).chance B = (generator b).chance fun _ => (toBlocks C).run B () := by
  have : ∀ z, Countable (Two Mid.Ans Nothing z) := fun
    | .inl (.inl z) => inferInstanceAs (Countable z.Ans)
    | .inl (.inr z) => inferInstanceAs (Countable z.Ans)
    | .inr e => e.elim
  have keep (g : (z : Mid ⊕ Empty) → Two Mid.Ans Nothing z) {α : Type} (p : Prog _ _ α) (K : GeneratorSeed) :
      lawWith (fun y t => fixed g (Hop.under Mid.Ans (fun x s => (·, s) <$> sample (making b s)) y t)) p K =
        (told (aside' (fun _ : Unit => making b K) fun z => g (.inl z)) p).map (·, K) := with_told (fun
    | .inl _ => (fixed_second ..).trans ((fixed_map ..).trans (congrArg _ (fixed_drawn ..)))
    | .inr z => (PMF.pure_map (·, K) (g (.inl z))).symm) p
  refine Eq.trans ?_ (capped_chance _ _ (Law.calls_mono (blocks_asks C B) cap)).symm
  show _ = (asked (unif GeneratorSeed) fun K (_ : Unit) => making b K).chance ((toBlocks C).run B)
  unfold hybrid Proof.Sign.asked toBlocks
  apply layer_tied Moment.tables (ν := Mid.dist) (ν₀ := Mid.dist) Sum.inl (fun _ => id) Sum.inl_injective
    (fun _ => PMF.map_id _) fun s (t : Holder × Tries Named Try × Marks) (K : GeneratorSeed) => s = ((t.1, K), t.2)
  · intro g
    simp only [keep, fixed_bind, fixed_map, fixed_drawn, fixed_pure, told_map, told_sample, PMF.bind_map, PMF.map_comp, comp_def]
    rw [PMF.bind_comm]
    exact .same fun _ => .maps fun _ => ⟨rfl, rfl⟩
  · rintro g x _ ⟨k, t, U⟩ K rfl
    rw [keep, hosting, hosting, fixed_map, told_map, told_marking C (a := fun _ : Unit => making b K)
      (make := call ()) _ (told_call ..), PMF.map_comp]
    exact .maps fun _ => ⟨rfl, rfl⟩
  · rintro g o _ ⟨k, t, U⟩ K rfl
    rw [keep, PMF.bind_map]
    refine ((fixed_told ..).trans (told_forges C _ _ _ (told_mid _) ..)).trans (Eq.trans ?_ (PMF.bind_pure _).symm)
    exact (told_forges C _ _ _ (told_side (fun _ : Unit => making b K) fun z => g (.inl z)) ..).symm

/-! ## Fresh blocks -/
theorem rewritten_apart (p : PMF Streams) (q : PMF β) (ids x T) : rewritten (p.bind fun α => q.map (α, ·)) ids x T =
    (each (x.extra + 1) fun b => q.map (ids (number x b), ·)).bind fun b =>
      (rewritten (p.map (·, ())) ids x T).map fun r => (r.1, List.ofFn b, r.2.2) := by
  have one : (p.bind fun α => q.map (α, ·)) = q.bind fun b => p.map (·, b) := PMF.bind_comm ..
  rw [rewritten, one]
  simp only [rewritten, Lock.each_bind, Lock.each_pmf_map, PMF.map_bind, PMF.bind_map, PMF.map_comp, comp_def]
  exact PMF.bind_comm ..
def turn : (z : Mid) → Two Label.Ans Inner.Ans z.swap → z.Ans | .inl _, y => y | .inr _, y => y
theorem top_eq : (hybrid C false).chance B = (tried C (whole C) ()).chance (toInner.run B) := by
  have : ∀ z, Countable (Two Label.Ans Inner.Ans z) := fun
    | .inl z => inferInstanceAs (Countable z.Ans)
    | .inr z => inferInstanceAs (Countable z.Ans)
  unfold hybrid tried toInner
  apply layer_tied Moment.tables (ν := Mid.dist) (ν₀ := Label.dist) (ν₁ := Inner.dist) Sum.swap turn
    Sum.swap_leftInverse.injective (fun | .inl _ => PMF.map_id _ | .inr _ => PMF.map_id _)
    fun (s : (Holder × GeneratorSeed) × Tries Named Try × Marks) (U : Marks) (u : Holder × Tries Named Try × Unit) =>
      s.2.2 = U ∧ u = (s.1.1, s.2.1, ())
  · intro g
    simp only [fixed_bind, fixed_map, fixed_drawn, PMF.bind_map]
    exact .same fun k => .left fun K => .pure ⟨rfl, rfl, rfl⟩
  · rintro g x ⟨⟨k, K⟩, t, U⟩ _ _ ⟨rfl, rfl⟩
    have below (z : Inner) : told (fun z => .pure (g (.inr z))) (call z) = .pure (g (.inr z)) := told_call ..
    rcases x with (z | z) | x | u
    · exact .eqs rfl (PMF.pure_bind ..) (.pure ⟨rfl, rfl, rfl⟩)
    · show Tied _ (fixed _ (_ <$> _ <$> _ <$> (U z).elim _ _)) (lawWith _ (_ <$> (U z).elim _ _) _)
      cases U z
      · exact .eqs rfl (PMF.pure_bind ..) (.pure ⟨rfl, rfl, rfl⟩)
      · exact .pure ⟨rfl, rfl, rfl⟩
    · show Tied _ (fixed _ (_ <$> _ <$> sample (mixed ..))) (PMF.bind (fixed _ (second (_ <$> _ <$> fresh ..))) _)
      rw [fixed_second, fixed_map, fixed_map, fixed_map, fixed_map, mixed, fresh, fixed_drawn]
      split_ifs; swap
      · simp only [fixed_pure, PMF.pure_map, PMF.pure_bind]; exact .pure ⟨rfl, rfl, rfl⟩
      rw [show making false K = (unif Streams).bind fun α => freshClear.map (α, ·) from rfl]
      simp only [rewritten_apart, fixed_bind, fixed_map, fixed_drawn, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp]
      refine .same fun ids => .same fun b => ?_
      have e (H : (y : Call Inner (Fin 8) ⊕ Label) → _ → PMF (Two InReply Label.Ans y × _)) (s : Holder × Tries Named Try × Unit) :
          lawWith H (rewrite ((·, ()) <$> sample (unif Streams)) ids x U) s =
            (rewritten ((unif Streams).map (·, ())) ids x U).map (·, s) := by
        refine (congrArg (lawWith H · s) (via_rewrite (R := Nothing) (fun e => e.elim)
          ((·, ()) <$> sample (unif Streams)) ids x U).symm).trans ?_
        rw [with_via H (g := fun _ => ()) fun e => e.elim, told_rewrite, told_map, told_sample]
      refine .eqs rfl ((Lock.with_map ..).trans (congrArg _ (e ..))) ?_
      rw [PMF.map_comp]
      exact .maps fun _ => ⟨rfl, rfl, rfl⟩
    · show Tied _ (fixed _ (_ <$> _)) (PMF.bind (fixed _ (second (_ <$> _))) _)
      rw [fixed_second, fixed_map, fixed_map, fixed_told, fixed_told]
      refine .eqs (congrArg _ (told_use C _ _ _ (told_mid _) ..))
        (congrArg (fun p => PMF.bind (PMF.map _ p) _) (told_use C _ _ _ below ..)) ?_
      rw [PMF.map_comp, PMF.map_comp, PMF.bind_map]
      exact .same fun _ => .pure ⟨rfl, rfl, rfl⟩
  · rintro g o ⟨⟨k, K⟩, t, U⟩ _ _ ⟨rfl, rfl⟩
    have below (z : Inner) : told (fun z => .pure (g (.inr z))) (call z) = .pure (g (.inr z)) := told_call ..
    refine ((fixed_told ..).trans (told_forges C _ _ _ (told_mid _) ..)).trans (Eq.trans ?_ (PMF.pure_bind ..).symm)
    exact ((fixed_told ..).trans (told_forges C _ _ _ below ..)).symm
end Graupel.Flat.Signer.Routes
