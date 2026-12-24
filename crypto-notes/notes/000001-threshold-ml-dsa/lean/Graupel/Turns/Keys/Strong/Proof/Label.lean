import Graupel.Proof.Strong.Release.SignLabel
import Graupel.Turns.Keys.Strong.Proof.Set
open Common.Hop Common.Reprogram
/-! # After key generation, the strong forms: the blocks become fresh -/
noncomputable section
namespace Graupel.Turns.Keys.Strong
namespace Labelled
open Classical Function Common Graupel.Proof Graupel.Proof.Games Graupel.Proof.Hops.Tool Graupel.Proof.Sign
  Graupel.Proof.Sign.Labels
open Graupel.Proof.Hops (tools)
open Graupel.IdealKeygen (sampled drawOn box_late pass_late joint_tied chance_alike late_on)
open Graupel.Release (recorded relast)
open Graupel.Release.Marks (Points noting noting_eq pointed pointed_profile told_ending)
open Graupel.Reductions (labelled)
open WithTokens (Moved gamma alike_gamma chance_gamma toInner)
open Cells (winning won_eq)
open Graupel.Tamper (Named any own_late profile_late)
open Common (Gains Game Layer onBelow)
open Graupel.Lock (told told_map told_bind told_sample told_pure told_call fixed_told with_map with_call with_via each_pmf_pure)
variable {σ S : Type} {P : Label → Prop} {ε : ℝ} (C : Caps) (E : Two.Sign.Engine) (o : Origin) (up : Sign.Output → Prop)

/-- The law of Γ at the change, and the new state, where the state holds the generator's seed as well. -/
abbrev law {σ : Type} (d : Moved o) (s : ((Holder × GeneratorSeed) × σ) × Points) : PMF Gamma := gamma o d s.1.1.1.s s.1.1.1.γ
abbrev turning {σ : Type} (_ : Moved o) (γ : Gamma) (s : ((Holder × GeneratorSeed) × σ) × Points) :
    ((Holder × GeneratorSeed) × σ) × Points := ((({ s.1.1.1 with γ }, s.1.1.2), s.1.2), s.2)
/-- The honest steps on Mid, for a way to answer calls and a way to make blocks. -/
def played (ora : σ → (z : Mid) → Prog Mid Mid.Ans z.Ans)
    (more : GeneratorSeed → Sign.Batch → ℕ → σ → Prog Mid Mid.Ans (Option (Dig × List E.Block × σ))) (s : σ) :
    Game Sign.Given (Named MidReply (Moved o)) Sign.Output :=
  let code (k : Holder × GeneratorSeed) := Sign.real C E (fun z => call (Sum.inl z)) ora (more k.2) k.1
  drawOn Mid.dist (do
      let k ← sample (Two.Sign.holders E); let K ← sample (unif GeneratorSeed)
      pure (k.given, ((k, K), Tries.start, s), Points.start))
    (noting C code (·.1.pk)) (winning up code (·.1.pk)) Sign.Call.isOra any (law o) (turning o)
/-- The last step on the oracles of the attempts. -/
def closing (pk : PK) (y : Sign.Output) (n : Points) : Prog Inner Inner.Ans Bool := won up n (fun y => call (Sum.inl (Base.h y))) pk y
theorem told_won {Q Z γ ρ : Type} {R : Q → Type} {V : Z → Type} {r : (z : Inner) → Prog Q R z.Ans}
    {ora : σ → (z : Z) → Prog Q R (V z)} {more : γ → ℕ → σ → Prog Q R (Option (ρ × List E.Block × σ))} {k : Holder}
    {a : (x : Q) → PMF (R x)} {G : (z : Inner) → z.Ans} (h : ∀ z, told a (r z) = .pure (G z)) (n : Points) (s pk y) :
    told a (won up n ((Sign.real C E r ora more k).hash s) pk y) = fixed G (closing up pk y n) :=
  won_eq (told a) (fixed G) rfl (told_ending C E h ..)
/-- The layer that makes blocks from the streams of the labels' box, with the record, and the same with the draw of Γ. -/
def builder := pointed (Two.Sign.Labels.outside C E) (fun s => (s.1, s.2, ())) (·.1.pk) fun y s n =>
  (closing up s.1.1.pk y n).via inward
def outside := sampled (builder C E up) Sign.Call.isOra any false (law o) (turning o)
theorem outside_bounds (B) (v : Gains) (b : v.Bounds Tamper.ora B) :
    (v.under (max · 1) 0).Bounds Sum.isLeft ((outside C E o up).run B) := by
  have prof : (Two.Sign.Labels.outside C E).Profile Sign.Call.isOra Sum.isLeft (max · 1) := fun x s hx => by
    rcases x with (z | z) | _ | _
    · exact ⟨_, rfl, fun _ => weigh_side z (le_max_right ..)⟩
    · exact ⟨_, rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
    all_goals cases hx
  have none {α : Type} (p : Prog Inner Inner.Ans α) (n) : Law.Calls (onBelow Sum.isLeft) (p.via inward) n :=
    Law.calls_mono (Lock.calls_none (r := inward) (fun _ => ⟨le_rfl, fun _ => trivial⟩) p) (Nat.zero_le _)
  refine Pass.bounds_layer (L := outside C E o up) (.none, (((Two.Sign.holders E).support_nonempty.some, 0), .start), .start)
    (profile_late (pointed_profile prof)) (own_late (L := builder C E up)
      (move := fun d s => (fun γ => (true, turning o d γ s)) <$> sample (law o d s)) (fun _ => 0)
      (fun _ => Law.spends_map.2 fun _ _ _ _ => le_rfl)
      (fun x s n hx _ => Law.spends_map.2 ?_) (fun _ _ _ l _ _ => l) (fun _ _ => none ..) B) b
  rcases x with _ | x | u
  · exact (hx rfl).elim
  · exact ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩
  · exact Law.spends_map.2 (Law.spends_of_calls (none _ 0) (Nat.zero_le _) fun _ _ _ => Nat.zero_le _)

theorem played_eq {ora : σ → (z : Mid) → Prog Mid Mid.Ans z.Ans} {more} {s₀ : σ} (m : ℕ) (new : Bool)
    (f : (x : Sign.Batch) → Labels.On S P ε (Made x)) (W : σ → (Label → Option Labels.Cell) → Prop) (start : W s₀ fun _ => none)
    (inner : ∀ s z, ora s (.inl z) = call (Sum.inl z))
    (label : ∀ (g : (z : Mid) → Whole z) s U z, W s U →
      fixed (fun z => Labels.seen z (g z)) (ora s (.inr z)) = .pure (shows z (look (fun z => g (.inr z)) U z)))
    (batch : ∀ (g : (z : Mid) → Whole z) K x c s U, W s U → Tied (Fits E W K x c U)
      (fixed (fun z => Labels.seen z (g z)) (more K x c s)) (lawWith (lawOf m new fun z => g (.inr z)) (f x) (c, U))) (B) :
    (played C E o up ora more s₀).chance B = (Labels.staged m new (lab f)).chance ((outside C E o up).run B) := by
  have : ∀ z, Countable (Whole z) := fun | .inl z => inferInstanceAs (Countable z.Ans) | .inr _ => inferInstanceAs (Countable Labels.Cell)
  have below (g : (z : Mid) → Whole z) (z : Inner) :
      told (fun z => .pure (Labels.seen z (g z))) (call (Sum.inl z)) = .pure (g (.inl z)) := PMF.pure_bind ..
  have keep (g : (z : Mid) → Whole z) {α : Type} (p : Prog Inner Inner.Ans α) (t) :
      lawWith (fun y t => fixed g (Hop.under Inner.Ans (fun x => (lab f x).serve (Labels.wide m new)) y t)) (p.via inward) t =
        (fixed (fun z => g (.inl z)) p).map (·, t) := by
    rw [with_via _ (r := inward) (g := fun z => g (.inl z)) fun _ => with_call .., ← fixed_told]
  refine Eq.trans ?_ (box_late (builder C E up) (law o) (turning o)).symm
  unfold played builder pointed recorded Two.Sign.Labels.outside
  apply joint_tied (ν := Mid.dist) (ν₁ := fun _ => unif Labels.Cell) ⟨_, Inner, Inner.Ans, Inner.dist, _, _, _⟩ id Labels.seen injective_id
    (fun | .inl _ => PMF.map_id _ | .inr z => shows_law z) fun (s : ((Holder × GeneratorSeed) × Tries E.Block × σ) × Points)
      (t : ((Holder × GeneratorSeed) × Tries E.Block) × Points) (u : Sheet Label Labels.Cell) =>
        s.1.1 = t.1.1 ∧ s.1.2.1 = t.1.2 ∧ s.2 = t.2 ∧ u.1 = s.1.2.1.blocks.length ∧ W s.1.2.2 u.2
  · exact fun g => (PMF.pure_bind ..).symm ▸ .same fun k => .same fun K => .pure ⟨rfl, rfl, rfl, rfl, rfl, start⟩
  · rintro g x ⟨⟨k, t, s⟩, n⟩ ⟨⟨_, _⟩, _⟩ ⟨_, U⟩ ⟨rfl, rfl, rfl, rfl, w⟩
    rw [noting_eq, fixed_map, with_map]
    refine Tied.map (S := fun a b => a.1 = b.1.1 ∧ k = b.1.2.1 ∧ a.2.1 = b.1.2.2 ∧ b.2.1 = a.2.1.blocks.length ∧ W a.2.2 b.2.2)
      ?_ fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, congrArg₂ (n.next k.1.pk.A t · x ·) h.2.2.1 h.1, h.2.2.2⟩
    dsimp only at w ⊢
    rcases x with (z | z) | x | u
    · have e : fixed (fun z => Labels.seen z (g z)) ((·, t, s) <$> ora s (.inl z)) = .pure (g (.inl z), t, s) := by rw [inner]; rfl
      exact .eqs e (PMF.pure_bind ..) (.pure ⟨rfl, rfl, rfl, rfl, w⟩)
    · refine ((fixed_map ..).trans (congrArg _ (label g s U z w))) ▸ (with_map ..) ▸ Tied.map (S := fun a b => (a, _, U) = b)
        ?_ fun _ _ e => e ▸ ⟨rfl, rfl, rfl, rfl, w⟩
      rw [with_call, Hop.under, fixed_second, fixed_staged, lab, with_map, with_call, lawOf, PMF.pure_map]; exact .pure rfl
    · refine (fixed_map ..) ▸ (with_map ..) ▸ Tied.map (S := Fits E W k.2 x t.blocks.length U) ?_ ?_
      · rw [with_call, Hop.under, fixed_second, fixed_staged]; exact batch g k.2 x _ s U w
      · rintro _ _ (⟨rfl, rfl⟩ | ⟨u, α, s', U', rfl, rfl, w'⟩)
        · exact ⟨rfl, rfl, rfl, rfl, w⟩
        · exact ⟨rfl, rfl, rfl, by simp [add_assoc], w'⟩
    · refine ((fixed_told ..).trans (told_use C E _ _ _ (below g) ..)) ▸ (with_map ..) ▸ ?_
      rw [keep, PMF.map_comp]
      exact .maps fun _ => ⟨rfl, rfl, rfl, rfl, w⟩
  · rintro g a ⟨⟨k, t, s⟩, n⟩ ⟨⟨_, _⟩, _⟩ ⟨_, U⟩ ⟨rfl, rfl, rfl, rfl, w⟩
    refine ((fixed_told ..).trans (told_won C E up (below g) ..)).trans ?_
    rw [keep, PMF.bind_map]; exact (PMF.bind_pure _).symm
  · rintro d ⟨⟨k, t, s⟩, n⟩ ⟨⟨_, _⟩, _⟩ ⟨_, U⟩ ⟨rfl, rfl, rfl, rfl, w⟩
    exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, w⟩⟩
theorem core_out (B) : (played C E o up (fun _ => call) (fun K => Sign.batch C E (fun z => call (Sum.inr z)) K) ()).chance B =
    (Labels.staged C.blocks false (lab tauCode)).chance ((outside C E o up).run B) := by
  refine played_eq C E o up _ _ _ (fun _ U => U = fun _ => none) rfl (fun _ _ => rfl) (by rintro g s _ z rfl; rfl) ?_ B
  rintro g K x c s _ rfl
  rw [tau_law, Sign.batch]
  split_ifs with room e
  · cases e
  · simp only [fixed_bind, fixed_sample, fixed_call, fixed_map, fixed_each, PMF.pure_bind, PMF.pure_map, each_pmf_pure]
    exact .same fun u => .right fun _ => .pure (.inr ⟨u, _, s, _, rfl, rfl, rfl⟩)
  · exact .pure (.inl ⟨rfl, rfl⟩)
/-- Written cells, and blocks from the seed or fresh. -/
def hybrid (real : Bool) : Game Sign.Given (Named MidReply (Moved o)) Sign.Output := played C E o up Labels.marks (mixing C E real) fun _ => none
theorem out_hybrid (B) :
    (hybrid C E o up true).chance B = (Labels.staged C.blocks true (lab (genCode C.blocks))).chance ((outside C E o up).run B) := by
  refine played_eq C E o up (ora := Labels.marks) (more := mixing C E true) (s₀ := fun _ => none) C.blocks true (genCode C.blocks) Shown
    (fun _ => rfl) (fun _ _ => rfl) (fun g s U z w => ?_) (fun g K x c s U w => ?_) B
  · rw [Labels.marks, Sign.Marks.read, look, w z]; cases U z <;> rfl
  rw [gen_law, mixing, fixed_sample]
  split_ifs with room e
  rotate_left
  · exact (e rfl).elim
  · exact .pure (.inl ⟨rfl, rfl⟩)
  have one : Tied (fun r (d : Labels.Cell × Labels.Cell) => r = (d.1.2.1, d.2.2.2, E.generate K d.2.2.2))
      ((unif Seed).bind fun n => (making E true K).map (n, ·)) (unif (Labels.Cell × Labels.Cell)) := by
    rw [← PMF.bind_pure (unif (Labels.Cell × Labels.Cell)), Reprogram.unif_prod, making]
    refine (Tied.onto cell_name).bind fun _ a e => ?_
    simp only [↓reduceIte, PMF.map_bind]
    refine (Tied.onto cell_gen).bind fun _ b e' => ?_
    subst e e'
    rw [show (pure (E.generate K b.2.2) : PMF E.Block) = PMF.pure _ from rfl, PMF.pure_map, PMF.pure_map]
    exact .pure rfl
  rw [rewritten, PMF.map_bind, Reprogram.unif_prod]
  refine .same fun u => (Tied.onto cell_tau).bind fun _ y e => ?_
  rw [e, PMF.map_comp]
  refine (Tied.each fun _ => one).map fun r d h => ?_
  obtain rfl := funext h
  refine .inr ⟨u, _, _, _, rfl, rfl, ?_⟩
  have w' : Shown (update s (spot x u) (some y.1)) (update U (spot x u) (some y)) := w.put (spot x u) y
  generalize update s (spot x u) (some y.1) = s', List.finRange _ = L at w' ⊢
  clear w
  induction L generalizing s' U with
  | nil => exact w'
  | cons b L ih =>
    refine ih _ _ ?_
    have e : update (wrote true U (named x y.1 b) (d b)) (spot x u) (some y) = update (update (update U (spot x u) (some y))
        (named x y.1 b) (some (d b).1)) (.gen (d b).1.2.1) (some (d b).2) := by
      rw [wrote, if_pos rfl, update_comm (show Label.gen _ ≠ named x y.1 b from nofun),
        update_comm (show Label.gen _ ≠ spot x u from nofun), update_comm (show named x y.1 b ≠ spot x u from nofun)]
    exact e ▸ (w'.put (named x y.1 b) (d b).1).put (.gen (d b).1.2.1) (d b).2

/-- The solver of the generator, for any caps and engine. -/
def generating := pointed (Reductions.toBlocks C E) id (·.1.pk) fun y s n =>
  won up n ((Sign.marking C E (fun _ => call ()) s.1).hash s.2.2) s.1.1.pk y
def blocksAt := sampled (generating C E up) Sign.Call.isOra any false (law o) (turning o)
theorem blocks_eq (real : Bool) (B) : (hybrid C E o up real).chance B = (Sign.blocks E real).chance ((blocksAt C E o up).run B) := by
  have : ∀ z, Countable (Two Mid.Ans Nothing z) := fun
    | .inl (.inl z) => inferInstanceAs (Countable z.Ans)
    | .inl (.inr (.tau _)) => inferInstanceAs (Countable Dig)
    | .inl (.inr (.name ..)) => inferInstanceAs (Countable Seed)
    | .inl (.inr (.gen _)) => inferInstanceAs (Countable Streams)
    | .inr e => e.elim
  have keep (g : (z : Mid ⊕ Empty) → Two Mid.Ans Nothing z) {α : Type} (p : Prog _ _ α) (K : GeneratorSeed) :
      lawWith (fun y t => fixed g (Hop.under Mid.Ans (fun x s => (·, s) <$> sample (making E real s)) y t)) p K =
        (told (Labels.beside (fun _ : Unit => making E real K) fun z => g (.inl z)) p).map (·, K) := with_told (fun
    | .inl _ => (fixed_second ..).trans ((fixed_map ..).trans (congrArg _ (fixed_sample ..)))
    | .inr z => (PMF.pure_map (·, K) (g (.inl z))).symm) p
  refine Eq.trans ?_ (box_late (Z := Empty) (V := Nothing) (ν := fun e => e.elim) (o := Sign.Call.isOra) (no := any) (A := B)
    (f₁ := ((), ·) <$> sample (unif GeneratorSeed)) (h₁ := fun _ K => (·, K) <$> sample (making E real K))
    (generating C E up) (law o) (turning o)).symm
  unfold hybrid played generating pointed recorded Reductions.toBlocks labelled
  apply joint_tied (ν := Mid.dist) ⟨_, Mid, Mid.Ans, Mid.dist, _, _, _⟩ Sum.inl (fun _ => id) Sum.inl_injective (fun _ => PMF.map_id _)
    fun s (t : ((Holder × GeneratorSeed) × Tries E.Block × Marks) × Points) (K : GeneratorSeed) => s = (((t.1.1.1, K), t.1.2), t.2)
  · intro g
    simp only [keep, fixed_bind, fixed_map, fixed_sample, fixed_pure, told_bind, told_map, told_sample, told_pure, PMF.bind_map,
      PMF.map_bind, PMF.pure_map, comp_def]
    rw [PMF.bind_comm (unif GeneratorSeed)]
    exact .same fun _ => .same fun _ => .right fun _ => .pure ⟨rfl, rfl⟩
  · rintro g x _ ⟨⟨⟨k, K'⟩, t, U⟩, n⟩ K rfl
    rw [keep, noting_eq, fixed_map, told_map]
    dsimp only [id, Sign.hosting]
    rw [told_map, told_marking C E (a := fun _ : Unit => making E real K)
      (make := fun _ => call ()) _ (told_call ..), PMF.map_comp, PMF.map_comp]
    exact .maps fun _ => ⟨rfl, rfl⟩
  · rintro g a _ ⟨⟨⟨k, K'⟩, t, U⟩, n⟩ K rfl
    rw [keep, PMF.bind_map]
    refine ((fixed_told ..).trans (told_won C E up (told_mid _) ..)).trans (Eq.trans ?_ (PMF.bind_pure _).symm)
    exact (told_won C E up (told_side (fun _ : Unit => making E real K) fun z => g (.inl z)) ..).symm
  · rintro d _ ⟨⟨⟨k, K'⟩, t, U⟩, n⟩ K rfl; exact ⟨rfl, fun _ => Prod.ext rfl rfl⟩

theorem top_eq (B) : (hybrid C E o up false).chance B = Game.chance (sampled (Cells.unstaged C E up .real) Sign.Call.isOra any false
    (Cells.law o) (Cells.turning o)) ((toInner o).run B) := by
  have : ∀ z, Countable (Two Label.Ans Inner.Ans z) := fun
    | .inl (.tau _) => inferInstanceAs (Countable Dig)
    | .inl (.name ..) => inferInstanceAs (Countable Seed)
    | .inl (.gen _) => inferInstanceAs (Countable Streams)
    | .inr z => inferInstanceAs (Countable z.Ans)
  refine Eq.trans ?_ (pass_late Reductions.toInner (Graupel.Solver.shaped_profile inner_shaped.1) (fun _ => trivial)
    (Cells.law o (σ := Tries E.Block × Cover)) (Cells.turning o)).symm
  unfold hybrid played Reductions.toInner
  apply joint_tied (ν := Mid.dist) (ν₁ := Inner.dist) ⟨_, Label, Label.Ans, Label.dist, _, _, _⟩ Sum.swap turn Sum.swap_leftInverse.injective
    (fun | .inl _ => PMF.map_id _ | .inr _ => PMF.map_id _) fun (s : ((Holder × GeneratorSeed) × Tries E.Block × Marks) × Points)
      (U : Marks) (u : (Holder × Tries E.Block × Cover) × Points) => s.1.2.2 = U ∧ u = ((s.1.1.1, s.1.2.1, fun _ => none), s.2)
  · intro g
    simp only [fixed_bind, fixed_map, fixed_sample, PMF.bind_map]
    exact .same fun k => .left fun K => .pure ⟨rfl, rfl, rfl⟩
  · rintro g x ⟨⟨⟨k, K⟩, t, U⟩, n⟩ _ _ ⟨rfl, rfl⟩
    have below (z : Inner) : told (fun z => .pure (g (.inr z))) (call z) = .pure (g (.inr z)) := Lock.told_call ..
    rcases x with (z | z) | x | u
    · exact .eqs rfl (PMF.pure_bind ..) (.pure ⟨rfl, rfl, rfl⟩)
    · show Tied _ (fixed _ (_ <$> _ <$> _ <$> (U z).elim _ _)) (lawWith _ (_ <$> (U z).elim _ _) _)
      cases U z
      · exact .eqs rfl (PMF.pure_bind ..) (.pure ⟨rfl, rfl, rfl⟩)
      · exact .pure ⟨rfl, rfl, rfl⟩
    · show Tied _ (fixed _ (_ <$> _ <$> _ <$> mixing ..)) (PMF.bind (fixed _ (second (_ <$> _ <$> _ <$> Sign.fresh ..))) _)
      rw [fixed_second, fixed_map, fixed_map, fixed_map, fixed_map, fixed_map, fixed_map, mixing, Sign.fresh, fixed_sample]
      split_ifs; swap
      · simp only [fixed_pure, PMF.pure_map, PMF.pure_bind]; exact .pure ⟨rfl, rfl, rfl⟩
      rw [making_top, rewritten_apart, fixed_map, fixed_sample]
      simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp]
      refine .same fun b => ?_
      have e (H : (y : Sign.Call Inner (Fin 8) ⊕ Label) → _ → PMF (Two InReply Label.Ans y × _))
          (s : (Holder × Tries E.Block × Cover) × Points) : lawWith H (rewrite ((·, ()) <$> sample (unif Streams)) x U) s =
            (rewritten ((unif Streams).map (·, ())) x U).map (·, s) := by
        refine (congrArg (lawWith H · s) (via_rewrite (R := Nothing) (fun e => e.elim)
          ((·, ()) <$> sample (unif Streams)) x U).symm).trans ?_
        rw [with_via H (g := fun _ => ()) fun e => e.elim, told_rewrite, told_map, told_sample]
      refine .eqs rfl ((Lock.with_map ..).trans (congrArg _ (e ..))) ?_
      rw [PMF.map_comp]
      exact .maps fun _ => ⟨rfl, rfl, rfl⟩
    · show Tied _ (fixed _ (_ <$> _ <$> _)) (PMF.bind (fixed _ (second (_ <$> _ <$> _))) _)
      rw [fixed_second, fixed_map, fixed_map, fixed_map, fixed_map, fixed_told, fixed_told]
      refine .eqs (congrArg _ (congrArg _ (told_use C E _ _ _ (told_mid _) ..)))
        (congrArg (fun p => PMF.bind (PMF.map _ (PMF.map _ p)) _) (told_use C E _ _ _ below ..)) ?_
      rw [PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.bind_map]
      exact .same fun _ => .pure ⟨rfl, rfl, by cases u <;> rfl⟩
  · rintro g a ⟨⟨⟨k, K⟩, t, U⟩, n⟩ _ _ ⟨rfl, rfl⟩
    have below (z : Inner) : told (fun z => .pure (g (.inr z))) (call z) = .pure (g (.inr z)) := Lock.told_call ..
    refine ((fixed_told ..).trans (told_won C E up (told_mid _) ..)).trans (Eq.trans ?_ (PMF.pure_bind ..).symm)
    simp only [fixed_map, decide_true, Bool.and_true]
    exact ((PMF.map_id _).trans ((fixed_told ..).trans (told_won C E up below ..))).symm
  · rintro d ⟨⟨⟨k, K⟩, t, U⟩, n⟩ _ _ ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
theorem free_eq (B) : Game.chance (tableFree o up) B = (played caps engine o up (fun _ => call)
    (fun K => Sign.batch caps engine (fun z => call (Sum.inr z)) K) ()).chance B := by
  let Γ := Release.Marks.core caps engine
  refine Eq.trans (congrArg (fun l => Game.chance (Tamper.late (relast Γ l) _ _ _ _) B)
    (funext₂ fun a s => (apply_ite lower (up a) (pure true) _).symm)) ?_
  exact (chance_gamma o (relast Γ _) _ _ (·.1.1.1) (fun k s => (((k, s.1.1.2), s.1.2), s.2)) B).trans
    (late_on (μ := law o) (put := turning o))
theorem _root_.Graupel.Turns.Keys.Strong.hop12 : Hop12 := fun o up B v p b => by
  have near := redraws_near caps.blocks tools (n := Sign.own caps) (by unfold Sign.own; omega) ((outside caps engine o up).run B)
    (v.under (max · 1) 0) (fun k n m μ h => p _ _ m μ h) (outside_bounds caps engine o up B v b)
  rw [← core_out, ← out_hybrid] at near
  simp only [Gains.under, max_self, mul_zero, add_zero] at near
  have step : gap (Sign.blocks engine.toEngine) ((toBlocks o up).run B ()) =
      |(hybrid caps engine o up true).chance B - (hybrid caps engine o up false).chance B| :=
    have a := alike_gamma o (generating caps engine up) Sign.Call.isOra any false (·.1.1.1)
      (fun k s => (((k, s.1.1.2), s.1.2), s.2)) B
    congrArg₂ (fun a b => |a - b|) ((chance_alike _ a).trans (blocks_eq caps engine o up true B).symm)
      ((chance_alike _ a).trans (blocks_eq caps engine o up false B).symm)
  have le := le_abs_self ((hybrid caps engine o up true).chance B - (hybrid caps engine o up false).chance B)
  have top : (hybrid caps engine o up false).chance B = Game.chance (tried o up .real) ((toInner o).run B) :=
    (top_eq caps engine o up B).trans (Cells.tried_drawn ..).symm
  have free := free_eq o up B
  rw [← step, top] at le
  rw [free]
  exact chains.2.2.1 _ _ _ _ _ _ _ (by linarith) le_rfl near
end Labelled
end Graupel.Turns.Keys.Strong
