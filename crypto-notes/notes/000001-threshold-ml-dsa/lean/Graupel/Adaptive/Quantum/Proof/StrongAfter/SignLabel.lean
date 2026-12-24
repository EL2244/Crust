import Graupel.Adaptive.Quantum.Proof.StrongAfter.SignBase
open Common.Hop Common.Reprogram
/-! # After influenced keys, with the record of picked points: the blocks become fresh -/
noncomputable section
namespace Graupel.Falls.Signer.Pointed.Shifted
open Classical Function Common Graupel.Proof Graupel.Proof.Games Graupel.Proof.Hops.Tool Graupel.Proof.Sign
  Graupel.Proof.Sign.Labels
open Graupel.Proof.Hops (tools)
open Graupel.Adaptive.Strong (next pointed)
open Graupel.Falls.Signer.Steady (past past_layer past_positive someHolder)
open Graupel.Release (recorded_own)
open Graupel.Release.Marks (Points told_ending calls_beaten)
open Common (Gains Game Layer onBelow)
open Graupel.Falls.Signer.Moved (withGamma gammaOf inner_profile)
open Graupel.Tamper (any passing own_late)
open Graupel.IdealKeygen (sampled drawOn box_late pass_late joint_tied late_on chance_map alike_late chance_alike)
open Graupel.Lock (told told_map told_bind told_sample told_pure told_call told_via fixed_told with_map with_call with_via each_pmf_pure)
variable {σ S : Type} {P : Label → Prop} {ε : ℝ} {Δ : Type} (gm : Δ → Holder → PMF Gamma) (C : Caps) (E : Engine)

/-- The law of Γ at the change and the new state, where the state holds the generator's seed as well. -/
abbrev seededLaw {σ : Type} (d : Δ) (s : ((Holder × GeneratorSeed) × σ) × Points) : PMF Gamma := gm d s.1.1.1
abbrev seeded {σ : Type} (_ : Δ) (γ : Gamma) (s : ((Holder × GeneratorSeed) × σ) × Points) : ((Holder × GeneratorSeed) × σ) × Points :=
  (((withGamma s.1.1.1 γ, s.1.1.2), s.1.2), s.2)
/-- The honest steps on Mid, for a way to answer calls and a way to make blocks. -/
def playedAt (ora : σ → (z : Mid) → Prog Mid Sign.Mid.Ans z.Ans)
    (more : GeneratorSeed → Batch → ℕ → σ → Prog Mid Sign.Mid.Ans (Option (Dig × List E.Block × σ))) (s : σ) :
    Game Given (Tamper.Named (MidReply C) Δ) Output :=
  let code (k : Holder × GeneratorSeed) := Sign.real C E (fun z => call (Sum.inl z)) ora (more k.2) k.1
  drawOn Sign.Mid.dist (do
      let k ← sample (holders E); let K ← sample (unif GeneratorSeed)
      pure (k.given, ((k, K), (Sign.Tries.start, s), Strings.start), Points.start))
    (keeping C code (fun k => real C E (fun z => call (Sum.inl z)) k.1.D) (·.1.pk)) (ending code (·.1.pk))
    Call.isOra any (seededLaw gm) seeded
/-- The state of the layer that makes blocks from the streams of the labels' box, and that layer with the draw of Γ. -/
abbrev Outside := (((Holder × GeneratorSeed) × Tries E.Block) × Strings) × Points
abbrev outLaw (d : Δ) (s : Outside E) : PMF Gamma := gm d s.1.1.1.1
abbrev outPut (_ : Δ) (γ : Gamma) (s : Outside E) : Outside E := ((((withGamma s.1.1.1.1 γ, s.1.1.1.2), s.1.1.2), s.1.2), s.2)
def outsideAt := sampled (outside C E) Call.isOra any false (outLaw gm E) (outPut E)
theorem played_eq {ora : σ → (z : Mid) → Prog Mid Sign.Mid.Ans z.Ans} {more} {s₀ : σ} (m : ℕ) (new : Bool)
    (f : (x : Batch) → Labels.On S P ε (Made x)) (W : σ → (Label → Option Labels.Cell) → Prop) (start : W s₀ fun _ => none)
    (inner : ∀ s z, ora s (.inl z) = call (Sum.inl z))
    (label : ∀ (g : (z : Mid) → Whole z) s U z, W s U →
      fixed (fun z => Labels.seen z (g z)) (ora s (.inr z)) = .pure (Labels.shows z (look (fun z => g (.inr z)) U z)))
    (batch : ∀ (g : (z : Mid) → Whole z) K x c s U, W s U → Tied (Fits E W K x c U)
      (fixed (fun z => Labels.seen z (g z)) (more K x c s)) (lawWith (lawOf m new fun z => g (.inr z)) (f x) (c, U))) (B) :
    (playedAt gm C E ora more s₀).chance B = (Labels.staged m new (lab f)).chance ((outsideAt gm C E).run B) := by
  have : ∀ z, Countable (Whole z) := fun | .inl z => inferInstanceAs (Countable z.Ans) | .inr _ => inferInstanceAs (Countable Labels.Cell)
  have up (g : (z : Mid) → Whole z) (z : Inner) :
      told (fun z => .pure (Labels.seen z (g z))) (call (Sum.inl z)) = .pure (g (.inl z)) := PMF.pure_bind ..
  have keep (g : (z : Mid) → Whole z) {α : Type} (p : Prog Inner Sign.Inner.Ans α) (t) :
      lawWith (fun y t => fixed g (Hop.under Sign.Inner.Ans (fun x => (lab f x).serve (Labels.wide m new)) y t)) (p.via inward) t =
        (fixed (fun z => g (.inl z)) p).map (·, t) := by
    rw [with_via _ (r := inward) (g := fun z => g (.inl z)) fun _ => with_call .., ← fixed_told]
  refine Eq.trans ?_ (box_late (outside C E) (outLaw gm E) (outPut E)).symm
  unfold playedAt outside pointed Release.recorded Signer.outside
  apply joint_tied (ν := Sign.Mid.dist) (ν₁ := fun _ => unif Labels.Cell) ⟨_, Inner, Sign.Inner.Ans, Sign.Inner.dist, _, _, _⟩ id Labels.seen injective_id
    (fun | .inl _ => PMF.map_id _ | .inr z => shows_law z) fun (s : State (Holder × GeneratorSeed) E.Block σ × Points)
      (t : (((Holder × GeneratorSeed) × Tries E.Block) × Strings) × Points) (u : Sheet Label Labels.Cell) => s.2 = t.2 ∧
        s.1.1 = t.1.1.1 ∧ s.1.2.1.1 = t.1.1.2 ∧ s.1.2.2 = t.1.2 ∧ u.1 = s.1.2.1.1.blocks.length ∧ W s.1.2.1.2 u.2
  · exact fun g => (PMF.pure_bind ..).symm ▸ .same fun k => .same fun K => .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, start⟩
  · rintro g x ⟨⟨k, ⟨t, s⟩, n⟩, p⟩ ⟨⟨⟨_, _⟩, _⟩, _⟩ ⟨_, U⟩ ⟨rfl, rfl, rfl, rfl, rfl, w⟩
    rw [keeping, fixed_map, with_map]
    refine Tied.map (S := fun a (b : (_ × ((Holder × GeneratorSeed) × Tries E.Block) × Strings) × Sheet Label Labels.Cell) =>
        a.1 = b.1.1 ∧ a.2.1 = b.1.2.1.1 ∧ a.2.2.1.1 = b.1.2.1.2 ∧ a.2.2.2 = b.1.2.2 ∧ b.2.1 = a.2.2.1.1.blocks.length ∧ W a.2.2.1.2 b.2.2)
      ?_ fun _ _ h => ⟨h.1, congrArg₂ (next p k.1.pk.A t · x ·) h.2.2.1 h.1, h.2⟩
    have old (x : Sign.Call Mid Batch) : Tied (fun a (b : (_ × ((Holder × GeneratorSeed) × Tries E.Block) × Strings) × Sheet Label Labels.Cell) =>
        a.1 = b.1.1 ∧ a.2.1 = b.1.2.1.1 ∧ a.2.2.1.1 = b.1.2.1.2 ∧ a.2.2.2 = b.1.2.2 ∧ b.2.1 = a.2.2.1.1.blocks.length ∧ W a.2.2.1.2 b.2.2)
        (fixed (fun z => Labels.seen z (g z)) (noting C (fun k : Holder × GeneratorSeed =>
          Sign.real C E (fun z => call (Sum.inl z)) ora (more k.2) k.1) (·.1.pk) x (k, (t, s), n)))
        (lawWith (fun y t => fixed g (Hop.under Sign.Inner.Ans (fun x => (lab f x).serve (Labels.wide m new)) y t))
          (outer C E x ((k, t), n)) (t.blocks.length, U)) := by
      rw [noting, outer, fixed_map, with_map]
      refine Tied.map (S := fun a b => a.1 = b.1.1 ∧ k = b.1.2.1 ∧ a.2.1 = b.1.2.2 ∧ b.2.1 = a.2.1.blocks.length ∧ W a.2.2 b.2.2)
        ?_ fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, congrArg (n.note t · x) h.2.2.1, h.2.2.2⟩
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
      · refine ((fixed_told ..).trans (told_use C E _ _ _ (up g) ..)) ▸ (with_map ..) ▸ ?_
        rw [keep, PMF.map_comp]
        exact .maps fun _ => ⟨rfl, rfl, rfl, rfl, w⟩
    rcases x with z | x | x | x
    · rw [hosting_ora]; exact old (.ora z)
    · rw [hosting_more]; exact old (.more x)
    · rw [hosting_moment]; exact old (.use (.moment x))
    · rw [hosting_round, fixed_map, fixed_told]
      refine .eqs (congrArg _ (told_round C E (up g) ..)) ((with_map ..).trans (congrArg _ (keep ..))) ?_
      rw [PMF.map_comp]
      exact .maps fun _ => ⟨rfl, rfl, rfl, rfl, rfl, w⟩
  · rintro g o ⟨⟨k, ⟨t, s⟩, n⟩, p⟩ ⟨⟨⟨_, _⟩, _⟩, _⟩ ⟨_, U⟩ ⟨rfl, rfl, rfl, rfl, rfl, w⟩
    refine ((fixed_told ..).trans (told_ending C E (up g) ..)).trans ?_
    rw [keep, PMF.bind_map]; exact (PMF.bind_pure _).symm
  · rintro d ⟨⟨k, ⟨t, s⟩, n⟩, p⟩ ⟨⟨⟨_, _⟩, _⟩, _⟩ ⟨_, U⟩ ⟨rfl, rfl, rfl, rfl, rfl, w⟩
    exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, w⟩⟩
theorem core_out (B) : (playedAt gm C E (fun _ => call) (fun K => Sign.batch C E (fun z => call (Sum.inr z)) K) ()).chance B =
    (Labels.staged C.blocks false (lab tauCode)).chance ((outsideAt gm C E).run B) := by
  refine played_eq gm C E _ _ _ (fun _ U => U = fun _ => none) rfl (fun _ _ => rfl) (by rintro g s _ z rfl; rfl) ?_ B
  rintro g K x c s _ rfl
  rw [tau_law, Sign.batch]
  split_ifs with room e
  · cases e
  · simp only [fixed_bind, fixed_sample, fixed_call, fixed_map, fixed_each, PMF.pure_bind, PMF.pure_map, each_pmf_pure]
    exact .same fun u => .right fun _ => .pure (.inr ⟨u, _, s, _, rfl, rfl, rfl⟩)
  · exact .pure (.inl ⟨rfl, rfl⟩)
/-- Written cells, and blocks from the seed or fresh. -/
def hybridAt (real : Bool) : Game Given (Tamper.Named (MidReply C) Δ) Output := playedAt gm C E Labels.marks (mixing C E real) fun _ => none
theorem out_hybrid (B) :
    (hybridAt gm C E true).chance B = (Labels.staged C.blocks true (lab (genCode C.blocks))).chance ((outsideAt gm C E).run B) := by
  refine played_eq gm C E (ora := Labels.marks) (more := mixing C E true) (s₀ := fun _ => none) C.blocks true (genCode C.blocks) Shown
    (fun _ => rfl) (fun _ _ => rfl) (fun g s U z w => ?_) (fun g K x c s U w => ?_) B
  · rw [Labels.marks, Marks.read, look, w z]; cases U z <;> rfl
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
  have w' : Shown (update s (Labels.spot x u) (some y.1)) (update U (Labels.spot x u) (some y)) := w.put (Labels.spot x u) y
  generalize update s (Labels.spot x u) (some y.1) = s', List.finRange _ = L at w' ⊢
  clear w
  induction L generalizing s' U with
  | nil => exact w'
  | cons b L ih =>
    refine ih _ _ ?_
    have e : update (wrote true U (Labels.named x y.1 b) (d b)) (Labels.spot x u) (some y) = update (update (update U (Labels.spot x u) (some y))
        (Labels.named x y.1 b) (some (d b).1)) (.gen (d b).1.2.1) (some (d b).2) := by
      rw [wrote, if_pos rfl, update_comm (show Sign.Label.gen _ ≠ Labels.named x y.1 b from nofun),
        update_comm (show Sign.Label.gen _ ≠ Labels.spot x u from nofun), update_comm (show Labels.named x y.1 b ≠ Labels.spot x u from nofun)]
    exact e ▸ (w'.put (Labels.named x y.1 b) (d b).1).put (.gen (d b).1.2.1) (d b).2

/-- The solver of the generator, with the draw of Γ. -/
def blocksAt := sampled (blocking C E) Call.isOra any false (seededLaw gm) seeded
theorem blocks_eq (real : Bool) (B) : (hybridAt gm C E real).chance B = (Sign.blocks E real).chance ((blocksAt gm C E).run B) := by
  have : ∀ z, Countable (Two Sign.Mid.Ans Nothing z) := fun
    | .inl (.inl z) => inferInstanceAs (Countable z.Ans)
    | .inl (.inr (.tau _)) => inferInstanceAs (Countable Dig)
    | .inl (.inr (.name ..)) => inferInstanceAs (Countable Seed)
    | .inl (.inr (.gen _)) => inferInstanceAs (Countable Streams)
    | .inr e => e.elim
  have keep (g : (z : Mid ⊕ Empty) → Two Sign.Mid.Ans Nothing z) {α : Type} (p : Prog _ _ α) (K : GeneratorSeed) :
      lawWith (fun y t => fixed g (Hop.under Sign.Mid.Ans (fun x s => (·, s) <$> sample (making E real s)) y t)) p K =
        (told (beside (fun _ : Unit => making E real K) fun z => g (.inl z)) p).map (·, K) := with_told (fun
    | .inl _ => (fixed_second ..).trans ((fixed_map ..).trans (congrArg _ (fixed_sample ..)))
    | .inr z => (PMF.pure_map (·, K) (g (.inl z))).symm) p
  refine Eq.trans ?_ (box_late (Z := Empty) (V := Nothing) (ν := fun e => e.elim) (o := Call.isOra) (no := any) (A := B)
    (f₁ := ((), ·) <$> sample (unif GeneratorSeed)) (h₁ := fun _ K => (·, K) <$> sample (making E real K))
    (blocking C E) (seededLaw gm) seeded).symm
  unfold hybridAt playedAt blocking pointed Release.recorded Signer.toBlocks
  apply joint_tied (ν := Sign.Mid.dist) ⟨_, Mid, Sign.Mid.Ans, Sign.Mid.dist, _, _, _⟩ Sum.inl (fun _ => id) Sum.inl_injective (fun _ => PMF.map_id _)
    fun s (t : State (Holder × GeneratorSeed) E.Block Marks × Points) (K : GeneratorSeed) => s = (((t.1.1.1, K), t.1.2), t.2)
  · intro g
    simp only [keep, fixed_bind, fixed_map, fixed_sample, fixed_pure, told_bind, told_map, told_sample, told_pure, PMF.bind_map,
      PMF.map_bind, PMF.pure_map, comp_def]
    rw [PMF.bind_comm (unif GeneratorSeed)]
    exact .same fun _ => .same fun _ => .right fun _ => .pure ⟨rfl, rfl⟩
  · rintro g x _ ⟨⟨⟨k, K'⟩, ⟨t, U⟩, n⟩, p⟩ K rfl
    rw [keep, keeping, fixed_map, told_map]
    dsimp only [id]
    rcases x with z | x | x | x
    rotate_right
    · rw [hosting_round, hosting_round, fixed_map, told_map, fixed_told, told_round C E (told_mid _),
        told_round C E (told_side _ _), PMF.map_comp, PMF.map_comp, PMF.map_comp]
      exact .maps fun _ => ⟨rfl, rfl⟩
    all_goals
      simp only [hosting_ora, hosting_more, hosting_moment, noting]
      rw [fixed_map, told_map, told_marking C E (a := fun _ : Unit => making E real K)
        (make := fun _ => call ()) _ (told_call ..), PMF.map_comp, PMF.map_comp, PMF.map_comp]
      exact .maps fun _ => ⟨rfl, rfl⟩
  · rintro g o _ ⟨⟨⟨k, K'⟩, ⟨t, U⟩, n⟩, p⟩ K rfl
    rw [keep, PMF.bind_map]
    refine ((fixed_told ..).trans (told_ending C E (told_mid _) ..)).trans (Eq.trans ?_ (PMF.bind_pure _).symm)
    exact (told_ending C E (told_side (fun _ : Unit => making E real K) fun z => g (.inl z)) ..).symm
  · rintro d _ ⟨⟨⟨k, K'⟩, ⟨t, U⟩, n⟩, p⟩ K rfl; exact ⟨rfl, fun _ => rfl⟩

theorem top_eq (B) : (hybridAt gm C E false).chance B = Game.chance (sampled (tried C E .real false) Call.isOra any false
    (law gm) turning) ((passing (toInner C) Call.isOra any none id fun _ s => pure s).run B) := by
  have : ∀ z, Countable (Two Sign.Label.Ans Sign.Inner.Ans z) := fun
    | .inl (.tau _) => inferInstanceAs (Countable Dig)
    | .inl (.name ..) => inferInstanceAs (Countable Seed)
    | .inl (.gen _) => inferInstanceAs (Countable Streams)
    | .inr z => inferInstanceAs (Countable z.Ans)
  refine Eq.trans ?_ (pass_late (toInner C) (inner_profile C) (fun _ => trivial)
    (law (σ := (Tries E.Block × Cover) × Strings) gm) turning).symm
  unfold hybridAt playedAt toInner
  apply joint_tied (ν := Sign.Mid.dist) (ν₁ := Sign.Inner.dist) ⟨_, Label, Sign.Label.Ans, Sign.Label.dist, _, _, _⟩ Sum.swap turn
    Sum.swap_leftInverse.injective (fun | .inl _ => PMF.map_id _ | .inr _ => PMF.map_id _)
    fun (s : State (Holder × GeneratorSeed) E.Block Marks × Points) (U : Marks) (u : State Holder E.Block Cover × Points) =>
      s.1.2.1.2 = U ∧ u = ((s.1.1.1, (s.1.2.1.1, fun _ => none), s.1.2.2), s.2)
  · intro g
    simp only [fixed_bind, fixed_map, fixed_sample, PMF.bind_map]
    exact .same fun k => .left fun K => .pure ⟨rfl, rfl, rfl⟩
  · rintro g x ⟨⟨⟨k, K⟩, ⟨t, U⟩, n⟩, p⟩ _ _ ⟨rfl, rfl⟩
    have below (z : Inner) : told (fun z => .pure (g (.inr z))) (call z) = .pure (g (.inr z)) := Lock.told_call ..
    rcases x with (z | z) | x | u | u
    · exact .eqs rfl (PMF.pure_bind ..) (.pure ⟨rfl, rfl, rfl⟩)
    · show Tied _ (fixed _ (_ <$> _ <$> _ <$> _ <$> (U z).elim _ _)) (lawWith _ (_ <$> (U z).elim _ _) _)
      cases U z
      · exact .eqs rfl (PMF.pure_bind ..) (.pure ⟨rfl, rfl, rfl⟩)
      · exact .pure ⟨rfl, rfl, rfl⟩
    · show Tied _ (fixed _ (_ <$> _ <$> _ <$> _ <$> mixing ..)) (PMF.bind (fixed _ (second (_ <$> _ <$> _ <$> _ <$> fresh ..))) _)
      rw [fixed_second, fixed_map, fixed_map, fixed_map, fixed_map, fixed_map, fixed_map, fixed_map, fixed_map, mixing, fresh, fixed_sample]
      split_ifs; swap
      · simp only [fixed_pure, PMF.pure_map, PMF.pure_bind]; exact .pure ⟨rfl, rfl, rfl⟩
      rw [making_top, rewritten_apart, fixed_map, fixed_sample]
      simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp]
      refine .same fun b => ?_
      have e (H : (y : Call Inner (Fin 8) ⊕ Label) → _ → PMF (Two (InReply C) Sign.Label.Ans y × _))
          (s : State Holder E.Block Cover × Points) : lawWith H (rewrite ((·, ()) <$> sample (unif Streams)) x U) s =
            (rewritten ((unif Streams).map (·, ())) x U).map (·, s) := by
        refine (congrArg (lawWith H · s) (via_rewrite (R := Nothing) (fun e => e.elim)
          ((·, ()) <$> sample (unif Streams)) x U).symm).trans ?_
        rw [with_via H (g := fun _ => ()) fun e => e.elim, told_rewrite, told_map, told_sample]
      refine .eqs rfl ((Lock.with_map ..).trans (congrArg _ (e ..))) ?_
      rw [PMF.map_comp]
      exact .maps fun _ => ⟨rfl, rfl, rfl⟩
    · show Tied _ (fixed _ (_ <$> _ <$> _ <$> _)) (PMF.bind (fixed _ (second (_ <$> _ <$> _ <$> _))) _)
      rw [fixed_second, fixed_map, fixed_map, fixed_map, fixed_map, fixed_map, fixed_map, fixed_told, fixed_told]
      refine .eqs (congrArg _ (congrArg _ (congrArg _ (told_use C E _ _ _ (told_mid _) ..))))
        (congrArg (fun p => PMF.bind (PMF.map _ (PMF.map _ (PMF.map _ p))) _) (told_use C E _ _ _ below ..)) ?_
      rw [PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.bind_map]
      exact .same fun _ => .pure ⟨rfl, rfl, rfl⟩
    · show Tied _ (fixed _ (_ <$> _ <$> _ <$> _)) (PMF.bind (fixed _ (second (_ <$> _ <$> _ <$> _))) _)
      rw [fixed_second, fixed_map, fixed_map, fixed_map, fixed_map, fixed_map, fixed_map, fixed_told]
      refine .eqs (congrArg _ (congrArg _ (congrArg _ (told_round C E (told_mid _) ..)))) rfl ?_
      rw [PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.bind_map]
      exact .same fun _ => .pure ⟨rfl, rfl, Prod.ext rfl ((next_round ..).trans (next_round ..).symm)⟩
  · rintro g o ⟨⟨⟨k, K⟩, ⟨t, U⟩, n⟩, p⟩ _ _ ⟨rfl, rfl⟩
    have below (z : Inner) : told (fun z => .pure (g (.inr z))) (call z) = .pure (g (.inr z)) := Lock.told_call ..
    refine ((fixed_told ..).trans (told_ending C E (told_mid _) ..)).trans (Eq.trans ?_ (PMF.pure_bind ..).symm)
    simp only [fixed_map, decide_true, Bool.and_true]
    exact ((PMF.map_id _).trans ((fixed_told ..).trans (told_ending C E below ..))).symm
  · rintro d ⟨⟨⟨k, K⟩, ⟨t, U⟩, n⟩, p⟩ _ _ ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
omit gm in
theorem blocks_sends (mv : Δ → Holder → PMF Holder) (B) : Sends (fun _ => false) ((Tamper.late (blocking C E) Call.isOra any false
    fun (d : Δ) s => (fun k => (true, ((k, s.1.1.2), s.1.2), s.2)) <$> sample (mv d s.1.1.1)).run B) C.blocks := by
  refine Pass.sends_layer (Tamper.profile_late (pointed_profile (blocks_profile C E true))) ?_
  have old (y : Sign.Call Mid Batch) (hy : ¬ y.isOra) (s : State (Holder × GeneratorSeed) E.Block Marks) (k)
      (l : C.blocks - s.2.1.1.blocks.length ≤ k) := Law.spends_map.1 (Two.Sign.marking_step C E
    (R := fun _ : Unit => Streams × E.Block) (fun _ => call ()) (onBelow fun _ => !false) 0 (1 * 1) k (fun _ => le_rfl)
    (fun K => calls_via (c := fun _ => true) (k := 1) (calls_one _) fun _ => calls_one _) y hy (s.1, s.2.1) (fun s j => C.blocks - s.2.1.blocks.length ≤ j)
    ⟨Nat.zero_le _, fun s' _ a _ i => by rw [a]; dsimp only; omega⟩
    fun n room => ⟨by dsimp only at room; omega, fun s' _ a _ i => by rw [a]; dsimp only at room ⊢; omega⟩)
  have round (D stage x s) : Law.Calls (onBelow fun _ => !false) ((real C E (R := Two (fun _ : Unit => Streams × E.Block) Sign.Mid.Ans)
      (fun z => call (Sum.inr (Sum.inl z))) D).serve stage x s) 0 := by
    refine calls_real E (fun z => ?_) ..; exact ⟨le_rfl, fun _ => trivial⟩
  refine own_late (L := blocking C E) (move := fun (d : Δ) s => (fun k => (true, ((k, s.1.1.2), s.1.2), s.2)) <$> sample (mv d s.1.1.1))
    (fun s => C.blocks - s.1.2.1.1.blocks.length) (fun _ _ _ _ _ => le_rfl) (fun x s k hx l => Law.spends_map.2 ?_) (fun _ _ _ l _ _ => l)
    (fun o s => Law.calls_mono (calls_beaten s.2 _
      ((marking_use C E (fun _ => call ()) _ 0 (fun _ => le_rfl) s.1.1).hash s.1.2.1.2) o) (Nat.zero_le _)) B
  rcases x with _ | x | x | x
  · exact (hx rfl).elim
  · exact Law.spends_map.2 (Law.spends_map.2 (old (.more x) nofun s.1 k l))
  · exact Law.spends_map.2 (Law.spends_map.2 (old (.use (.moment x)) nofun s.1 k l))
  · exact Law.spends_map.2 (Law.spends_map.2 (Law.spends_of_calls (round ..) k.zero_le fun _ _ i => l.trans i))
omit gm C E in
theorem hop12 {S} (D : Adaptive.After.Drift S) {B} {v : Gains} (p : Positive v) (g : (past v 0).Bounds (onBelow Call.isOra) B) (n : ℕ) :
    let w := past v n
    Common.Near (Game.chance (free D) B) (Game.chance (fresher D .real false) ((Adaptive.After.toInner D).run B))
      (2 * w.freshX 1 (Sign.own caps) caps.blocks eTau + w.freshX 1 (Sign.own caps) caps.blocks eName)
      (2 * w.freshE 1 (Sign.own caps) caps.blocks eTau + w.freshE 1 (Sign.own caps) caps.blocks eName +
        gap (Sign.blocks engine.toEngine) ((Adaptive.After.Strong.toBlocks D).run B ())) := by
  have prof : (Signer.outside caps engine true).Profile Call.isOra Sum.isLeft (max · 1) := fun x s hx => by
    rcases x with (z | z) | _ | _ | _
    · exact ⟨inward z, rfl, fun _ => weigh_side z (le_max_right ..)⟩
    · exact ⟨call (Sum.inl (Sum.inl z)), rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
    all_goals cases hx
  have none {α : Type} (p : Prog Inner Sign.Inner.Ans α) (n) : Law.Calls (onBelow Sum.isLeft) (p.via inward) n :=
    Law.calls_mono (Lock.calls_none (r := inward) (fun _ => ⟨le_rfl, fun _ => trivial⟩) p) (Nat.zero_le _)
  have mine : (outsideAt (gammaOf D) caps engine).Own (onBelow Call.isOra) (onBelow Sum.isLeft) B 0 := by
    refine own_late (L := outside caps engine)
      (move := fun d s => (fun γ => (true, outPut engine d γ s)) <$> sample (outLaw (gammaOf D) engine d s)) (fun _ => 0)
      (fun _ _ _ _ _ => le_rfl) (fun x s n hx _ => Law.spends_map.2 ?_) (fun _ _ _ l _ _ => l) (fun _ _ => none ..) B
    rcases x with _ | x | u | u
    · exact (hx rfl).elim
    · exact ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩
    · exact Law.spends_map.2 (Law.spends_map.2 (Law.spends_of_calls (none _ 0) (Nat.zero_le _) fun _ _ _ => Nat.zero_le _))
    · exact Law.spends_map.2 (Law.spends_of_calls (none _ 0) (Nat.zero_le _) fun _ _ _ => Nat.zero_le _)
  have near := redraws_near caps.blocks tools (n := Sign.own caps) (by unfold Sign.own; omega)
    ((outsideAt (gammaOf D) caps engine).run B) (past v n) (past_positive p n)
    (past_layer (L := outsideAt (gammaOf D) caps engine) (Tamper.profile_late (pointed_profile prof))
      (.none, (((someHolder engine, Classical.arbitrary _), .start), .start), .start) mine g n.zero_le)
  rw [← core_out, ← out_hybrid] at near
  have step : gap (Sign.blocks engine.toEngine) ((Adaptive.After.Strong.toBlocks D).run B ()) =
      |(hybridAt (gammaOf D) caps engine true).chance B - (hybridAt (gammaOf D) caps engine false).chance B| :=
    have a := alike_late (blocking caps engine) Call.isOra any false (seededLaw (gammaOf D)) (fun _ s => withGamma s.1.1.1)
      (fun k s => (((k, s.1.1.2), s.1.2), s.2)) B
    congrArg₂ (fun a b => |a - b|) ((chance_alike _ a).trans (blocks_eq (gammaOf D) caps engine true B).symm)
      ((chance_alike _ a).trans (blocks_eq (gammaOf D) caps engine false B).symm)
  have le := le_abs_self ((hybridAt (gammaOf D) caps engine true).chance B - (hybridAt (gammaOf D) caps engine false).chance B)
  have top : (hybridAt (gammaOf D) caps engine false).chance B =
      Game.chance (fresher D .real false) ((Adaptive.After.toInner D).run B) := (top_eq (gammaOf D) caps engine B).trans (tried_drawn ..).symm
  have start : Game.chance (free D) B = _ := (chance_map (core caps engine) _ _ (seededLaw (gammaOf D))
    (fun _ s => withGamma s.1.1.1) (fun k s => (((k, s.1.1.2), s.1.2), s.2)) B).trans (late_on (μ := seededLaw (gammaOf D)) (put := seeded))
  rw [← step, top] at le
  rw [start]
  exact chains.2.2.1 _ _ _ _ _ _ _ (by linarith) le_rfl near
end Graupel.Falls.Signer.Pointed.Shifted
