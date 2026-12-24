import Graupel.Adaptive.Whole.Proof.SignBase
import Graupel.Proof.TwoSignLabelAll
open Common.Hop Common.Reprogram
/-! # Graupel under adaptive corruption: the blocks become fresh -/
noncomputable section
namespace Graupel.Falls.Signer
open Classical Function Common Graupel.Proof Graupel.Proof.Games Graupel.Proof.Hops.Tool Graupel.Proof.Sign
  Graupel.Proof.Sign.Labels
open Graupel.Proof.Hops (tools)
open Common (Gains Game Layer onBelow)
open Graupel.Lock (told told_map told_bind told_sample told_pure told_call told_via fixed_told with_map with_call with_via each_pmf_pure)
variable {σ S : Type} {P : Label → Prop} {ε : ℝ} (C : Caps) (E : Engine) (rel : Bool)

theorem told_round {Q : Type} {R : Q → Type} {up : (z : Inner) → Prog Q R z.Ans} {a : (x : Q) → PMF (R x)}
    {G : (z : Inner) → z.Ans} (h : ∀ z, told a (up z) = .pure (G z)) (D stage x s) :
    told a ((real C E up D).serve stage x s) = fixed G ((real C E call D).serve stage x s) := by
  rw [real_round, told_via, fixed_told, funext h]
/-- The honest steps on Mid, for a way to answer calls and a way to make blocks. -/
def played (ora : σ → (z : Mid) → Prog Mid Sign.Mid.Ans z.Ans)
    (more : GeneratorSeed → Batch → ℕ → σ → Prog Mid Sign.Mid.Ans (Option (Dig × List E.Block × σ))) (s : σ) :
    Game Given (MidReply C) Output :=
  let code (k : Holder × GeneratorSeed) := Sign.real C E (fun z => call (Sum.inl z)) ora (more k.2) k.1
  .on Sign.Mid.dist (do
      let k ← sample (holders E); let K ← sample (unif GeneratorSeed)
      pure (k.given, (k, K), (Sign.Tries.start, s), Strings.start))
    (hosting C code (fun k => real C E (fun z => call (Sum.inl z)) k.1.D) (·.1.pk)) fun o s => forges (code s.1) s.1.1.pk rel o s.2
/-- The static steps that make blocks from the streams of the labels' box. -/
def making' : (y : Sign.Call Mid Batch) → (Holder × GeneratorSeed) × Tries E.Block →
    Labels.Up (Sign.MidReply y × (Holder × GeneratorSeed) × Tries E.Block)
  | .ora (.inl z), s => (·, s) <$> inward z
  | .ora (.inr z), s => (·, s) <$> (call (Sum.inl (Sum.inl z)) : Labels.Up z.Ans)
  | .more x, s => (fun | some r => (some r.1, s.1, { s.2 with blocks := s.2.blocks ++ List.ofFn fun b => E.generate s.1.2 (r.2 b) })
                       | none => (none, s)) <$> (call (Sum.inl (Sum.inr x)) : Labels.Up (Made x))
  | .use u, s => (fun r => (r.1, s.1, Labels.after s.2 r.2.1)) <$> (trying C E s.1.1 u s.2).via inward
/-- A call of the static rules in the layer below. -/
def outer (y : Sign.Call Mid Batch) (s : ((Holder × GeneratorSeed) × Tries E.Block) × Strings) :
    Labels.Up (Sign.MidReply y × ((Holder × GeneratorSeed) × Tries E.Block) × Strings) :=
  (fun r => (r.1, r.2, s.2.note s.1.2 r.2.2 y)) <$> making' C E y s.1
/-- The layer that makes blocks from the streams of the labels' box. -/
def outside : Layer Given (MidReply C) Output Unit Lab.Reply Bool where
  σ := ((Holder × GeneratorSeed) × Tries E.Block) × Strings
  Z := Inner
  V := Sign.Inner.Ans
  ν := Sign.Inner.dist
  first _ := do let k ← sample (holders E); let K ← sample (unif GeneratorSeed); pure (k.given, ((k, K), .start), .start)
  host
    | .ora z, s => outer C E (.ora z) s
    | .more x, s => outer C E (.more x) s
    | .moment x, s => outer C E (.use (.moment x)) s
    | .round x, s => (fun r => (r.1, s.1, r.2)) <$> ((real C E call s.1.1.1.D).serve s.1.2.stage x s.2).via inward
  last o s := (Labels.closing C E s.1.1.1 o (listed rel ((s.1.2, ()), s.2))).via inward
theorem outside_calls (B) (n : ℕ) (b : ∀ i, Law.Calls Call.isOra (B i) n) (i) :
    Law.Calls Sum.isLeft ((outside C E rel).run B i) (n + 0) := by
  have prof : (outside C E rel).Profile Call.isOra Sum.isLeft (max · 1) := fun x s hx => by
    rcases x with (z | z) | _ | _ | _
    · exact ⟨inward z, rfl, fun _ => weigh_side z (le_max_right ..)⟩
    · exact ⟨call (Sum.inl (Sum.inl z)), rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
    all_goals cases hx
  have none {α : Type} (p : Prog Inner Sign.Inner.Ans α) (n) : Law.Calls (onBelow Sum.isLeft) (p.via inward) n :=
    Law.calls_mono (Lock.calls_none (r := inward) (fun _ => ⟨le_rfl, fun _ => trivial⟩) p) (Nat.zero_le _)
  refine calls_layer (k := 1) prof (by decide) (Lock.own_of (outside C E rel) _ _ (fun _ => 0) 0 (fun _ _ _ _ _ => le_rfl)
    (fun x s n hx _ => ?_) (fun _ _ _ => none ..) B) b i
  rcases x with _ | x | u | u
  · exact (hx rfl).elim
  · exact ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩
  · exact Law.spends_map.2 (Law.spends_map.2 (Law.spends_of_calls (none _ 0) (Nat.zero_le _) fun _ _ _ => Nat.zero_le _))
  · exact Law.spends_map.2 (Law.spends_of_calls (none _ 0) (Nat.zero_le _) fun _ _ _ => Nat.zero_le _)

theorem played_eq {ora : σ → (z : Mid) → Prog Mid Sign.Mid.Ans z.Ans} {more} {s₀ : σ} (m : ℕ) (new : Bool)
    (f : (x : Batch) → Labels.On S P ε (Made x)) (W : σ → (Label → Option Labels.Cell) → Prop) (start : W s₀ fun _ => none)
    (inner : ∀ s z, ora s (.inl z) = call (Sum.inl z))
    (label : ∀ (g : (z : Mid) → Whole z) s U z, W s U →
      fixed (fun z => Labels.seen z (g z)) (ora s (.inr z)) = .pure (shows z (look (fun z => g (.inr z)) U z)))
    (batch : ∀ (g : (z : Mid) → Whole z) K x c s U, W s U → Tied (Fits E W K x c U)
      (fixed (fun z => Labels.seen z (g z)) (more K x c s)) (lawWith (lawOf m new fun z => g (.inr z)) (f x) (c, U))) (B) :
    (played C E rel ora more s₀).chance B = (Labels.staged m new (lab f)).chance ((outside C E rel).run B) := by
  have : ∀ z, Countable (Whole z) := fun | .inl z => inferInstanceAs (Countable z.Ans) | .inr _ => inferInstanceAs (Countable Labels.Cell)
  have up (g : (z : Mid) → Whole z) (z : Inner) :
      told (fun z => .pure (Labels.seen z (g z))) (call (Sum.inl z)) = .pure (g (.inl z)) := PMF.pure_bind ..
  have keep (g : (z : Mid) → Whole z) {α : Type} (p : Prog Inner Sign.Inner.Ans α) (t) :
      lawWith (fun y t => fixed g (Hop.under Sign.Inner.Ans (fun x => (lab f x).serve (Labels.wide m new)) y t)) (p.via inward) t =
        (fixed (fun z => g (.inl z)) p).map (·, t) := by
    rw [with_via _ (r := inward) (g := fun z => g (.inl z)) fun _ => with_call .., ← fixed_told]
  unfold played Labels.staged outside
  apply layer_tied tools.tables (ν := Sign.Mid.dist) (ν₀ := Sign.Inner.dist) (ν₁ := fun _ => unif Labels.Cell) id Labels.seen injective_id
    (fun | .inl _ => PMF.map_id _ | .inr z => shows_law z) fun (s : State (Holder × GeneratorSeed) E.Block σ)
      (t : ((Holder × GeneratorSeed) × Tries E.Block) × Strings) (u : Sheet Label Labels.Cell) =>
        s.1 = t.1.1 ∧ s.2.1.1 = t.1.2 ∧ s.2.2 = t.2 ∧ u.1 = s.2.1.1.blocks.length ∧ W s.2.1.2 u.2
  · exact fun g => (PMF.pure_bind ..).symm ▸ .same fun k => .same fun K => .pure ⟨rfl, rfl, rfl, rfl, rfl, start⟩
  · rintro g x ⟨k, ⟨t, s⟩, n⟩ ⟨⟨_, _⟩, _⟩ ⟨_, U⟩ ⟨rfl, rfl, rfl, rfl, w⟩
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
  · rintro g o ⟨k, ⟨t, s⟩, n⟩ ⟨⟨_, _⟩, _⟩ ⟨_, U⟩ ⟨rfl, rfl, rfl, rfl, w⟩
    refine ((fixed_told ..).trans (told_forges C E _ _ _ (up g) ..)).trans ?_
    rw [keep, PMF.bind_map]; exact (PMF.bind_pure _).symm
theorem core_out (B) : (core C E rel).chance B = (Labels.staged C.blocks false (lab tauCode)).chance ((outside C E rel).run B) := by
  refine played_eq C E rel _ _ _ (fun _ U => U = fun _ => none) rfl (fun _ _ => rfl) (by rintro g s _ z rfl; rfl) ?_ B
  rintro g K x c s _ rfl
  rw [tau_law, Sign.batch]
  split_ifs with room e
  · cases e
  · simp only [fixed_bind, fixed_sample, fixed_call, fixed_map, fixed_each, PMF.pure_bind, PMF.pure_map, each_pmf_pure]
    exact .same fun u => .right fun _ => .pure (.inr ⟨u, _, s, _, rfl, rfl, rfl⟩)
  · exact .pure (.inl ⟨rfl, rfl⟩)
/-- Written cells, and blocks from the seed or fresh. -/
def hybrid (real : Bool) : Game Given (MidReply C) Output := played C E rel marks (mixing C E real) fun _ => none
theorem out_hybrid (B) :
    (hybrid C E rel true).chance B = (Labels.staged C.blocks true (lab (genCode C.blocks))).chance ((outside C E rel).run B) := by
  refine played_eq C E rel (ora := marks) (more := mixing C E true) (s₀ := fun _ => none) C.blocks true (genCode C.blocks) Shown
    (fun _ => rfl) (fun _ _ => rfl) (fun g s U z w => ?_) (fun g K x c s U w => ?_) B
  · rw [marks, Marks.read, look, w z]; cases U z <;> rfl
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
      rw [wrote, if_pos rfl, update_comm (show Sign.Label.gen _ ≠ named x y.1 b from nofun),
        update_comm (show Sign.Label.gen _ ≠ spot x u from nofun), update_comm (show named x y.1 b ≠ spot x u from nofun)]
    exact e ▸ (w'.put (named x y.1 b) (d b).1).put (.gen (d b).1.2.1) (d b).2

theorem blocks_eq (real : Bool) (B) : (hybrid C E rel real).chance B = (Sign.blocks E real).chance ((toBlocks C E rel).run B) := by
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
  show _ = (Sign.asked (unif GeneratorSeed) fun K (_ : Unit) => making E real K).chance ((toBlocks C E rel).run B)
  unfold hybrid played Sign.asked toBlocks
  apply layer_tied tools.tables (ν := Sign.Mid.dist) (ν₀ := Sign.Mid.dist) Sum.inl (fun _ => id) Sum.inl_injective (fun _ => PMF.map_id _)
    fun s (t : State (Holder × GeneratorSeed) E.Block Marks) (K : GeneratorSeed) => s = ((t.1.1, K), t.2)
  · intro g
    simp only [keep, fixed_bind, fixed_map, fixed_sample, fixed_pure, told_bind, told_sample, told_pure, PMF.bind_map,
      PMF.map_bind, PMF.pure_map, comp_def]
    rw [PMF.bind_comm (unif GeneratorSeed)]
    exact .same fun _ => .same fun _ => .right fun _ => .pure ⟨rfl, rfl⟩
  · rintro g x _ ⟨⟨k, K'⟩, ⟨t, U⟩, n⟩ K rfl
    rw [keep]
    rcases x with z | x | x | x
    rotate_right
    · rw [hosting_round, hosting_round, fixed_map, told_map, fixed_told, told_round C E (told_mid _),
        told_round C E (told_side _ _), PMF.map_comp]
      exact .maps fun _ => ⟨rfl, rfl⟩
    all_goals
      simp only [hosting_ora, hosting_more, hosting_moment, noting]
      rw [fixed_map, told_map, told_marking C E (a := fun _ : Unit => making E real K)
        (make := fun _ => call ()) _ (told_call ..), PMF.map_comp]
      exact .maps fun _ => ⟨rfl, rfl⟩
  · rintro g o _ ⟨⟨k, K'⟩, ⟨t, U⟩, n⟩ K rfl
    rw [keep, PMF.bind_map]
    refine ((fixed_told ..).trans (told_forges C E _ _ _ (told_mid _) ..)).trans (Eq.trans ?_ (PMF.bind_pure _).symm)
    exact (told_forges C E _ _ _ (told_side (fun _ : Unit => making E real K) fun z => g (.inl z)) ..).symm

theorem top_eq (B) : (hybrid C E rel false).chance B = (tried C E rel .real false).chance ((toInner C).run B) := by
  have : ∀ z, Countable (Two Sign.Label.Ans Sign.Inner.Ans z) := fun
    | .inl (.tau _) => inferInstanceAs (Countable Dig)
    | .inl (.name ..) => inferInstanceAs (Countable Seed)
    | .inl (.gen _) => inferInstanceAs (Countable Streams)
    | .inr z => inferInstanceAs (Countable z.Ans)
  unfold hybrid played tried toInner
  apply layer_tied tools.tables (ν := Sign.Mid.dist) (ν₀ := Sign.Label.dist) (ν₁ := Sign.Inner.dist) Sum.swap turn
    Sum.swap_leftInverse.injective (fun | .inl _ => PMF.map_id _ | .inr _ => PMF.map_id _)
    fun (s : State (Holder × GeneratorSeed) E.Block Marks) (U : Marks) (u : State Holder E.Block Cover) =>
      s.2.1.2 = U ∧ u = (s.1.1, (s.2.1.1, fun _ => none), s.2.2)
  · intro g
    simp only [fixed_bind, fixed_map, fixed_sample, PMF.bind_map]
    exact .same fun k => .left fun K => .pure ⟨rfl, rfl, rfl⟩
  · rintro g x ⟨⟨k, K⟩, ⟨t, U⟩, n⟩ _ _ ⟨rfl, rfl⟩
    have below (z : Inner) : told (fun z => .pure (g (.inr z))) (call z) = .pure (g (.inr z)) := Lock.told_call ..
    rcases x with (z | z) | x | u | u
    · exact .eqs rfl (PMF.pure_bind ..) (.pure ⟨rfl, rfl, rfl⟩)
    · show Tied _ (fixed _ (_ <$> _ <$> _ <$> (U z).elim _ _)) (lawWith _ (_ <$> (U z).elim _ _) _)
      cases U z
      · exact .eqs rfl (PMF.pure_bind ..) (.pure ⟨rfl, rfl, rfl⟩)
      · exact .pure ⟨rfl, rfl, rfl⟩
    · show Tied _ (fixed _ (_ <$> _ <$> _ <$> mixing ..)) (PMF.bind (fixed _ (second (_ <$> _ <$> _ <$> fresh ..))) _)
      rw [fixed_second, fixed_map, fixed_map, fixed_map, fixed_map, fixed_map, fixed_map, mixing, fresh, fixed_sample]
      split_ifs; swap
      · simp only [fixed_pure, PMF.pure_map, PMF.pure_bind]; exact .pure ⟨rfl, rfl, rfl⟩
      rw [making_top, rewritten_apart, fixed_map, fixed_sample]
      simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp]
      refine .same fun b => ?_
      have e (H : (y : Call Inner (Fin 8) ⊕ Label) → _ → PMF (Two (InReply C) Sign.Label.Ans y × _))
          (s : State Holder E.Block Cover) : lawWith H (rewrite ((·, ()) <$> sample (unif Streams)) x U) s =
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
      exact .same fun _ => .pure ⟨rfl, rfl, rfl⟩
    · show Tied _ (fixed _ (_ <$> _ <$> _)) (PMF.bind (fixed _ (second (_ <$> _ <$> _))) _)
      rw [fixed_second, fixed_map, fixed_map, fixed_map, fixed_map, fixed_told]
      refine .eqs (congrArg _ (congrArg _ (told_round C E (told_mid _) ..))) rfl ?_
      rw [PMF.map_comp, PMF.map_comp, PMF.bind_map]
      exact .same fun _ => .pure ⟨rfl, rfl, rfl⟩
  · rintro g o ⟨⟨k, K⟩, ⟨t, U⟩, n⟩ _ _ ⟨rfl, rfl⟩
    have below (z : Inner) : told (fun z => .pure (g (.inr z))) (call z) = .pure (g (.inr z)) := Lock.told_call ..
    refine ((fixed_told ..).trans (told_forges C E _ _ _ (told_mid _) ..)).trans (Eq.trans ?_ (PMF.pure_bind ..).symm)
    simp only [fixed_map, decide_true, Bool.and_true]
    exact ((PMF.map_id _).trans ((fixed_told ..).trans (told_forges C E _ _ _ below ..))).symm
omit C E rel in
/-- The classical form of a bound in roots. -/
theorem near_le {a b e : ℝ} (h : Near a b 0 e) (ha : 0 ≤ a) (hb : 0 ≤ b + e) : a ≤ b + e := by
  have := chains.2.2.2 _ _ _ _ ha h
  rwa [add_zero, Real.sq_sqrt hb] at this
omit C E rel in
theorem counted_positive (q : ℕ) : Positive (Gains.counted q) := fun _ _ _ _ _ => by
  simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity
omit C E rel in
theorem hop12 : Hop12 := fun C E rel B n b => by
  have near := redraws_near C.blocks tools (n := Sign.own C) (by unfold Sign.own; omega) ((outside C E rel).run B)
    (Gains.counted n) (counted_positive n) ((Pass.meets _ _ _ _ _).1 _ _ (outside_calls C E rel B n b))
  rw [← core_out, ← out_hybrid] at near
  simp only [Gains.counted, mul_zero, add_zero, Nat.cast_one, one_mul] at near
  have step : gap (Sign.blocks E) ((toBlocks C E rel).run B ()) =
      |(hybrid C E rel true).chance B - (hybrid C E rel false).chance B| :=
    congrArg₂ (fun a b => |a - b|) (blocks_eq C E rel true B).symm (blocks_eq C E rel false B).symm
  have le := le_abs_self ((hybrid C E rel true).chance B - (hybrid C E rel false).chance B)
  rw [← step, top_eq] at le
  have t : 0 ≤ eTau := by unfold eTau; positivity
  have t' : 0 ≤ eName := by unfold eName; positivity
  have := near_le near (Sign.chance_nonneg ..) (add_nonneg (Sign.chance_nonneg ..) (by generalize eTau = a, eName = b at *; positivity))
  linarith

/-! ## The solver of the generator asks for at most C.blocks samples -/
theorem blocks_profile : (toBlocks C E rel).Profile Call.isOra (fun _ => false) fun _ => 1 := fun x s hx => by
  rcases x with (z | z) | _ | _ | _
  · exact ⟨call (Sum.inr (Sum.inl z)), rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · exact ⟨s.2.1.2.read (fun z => call (Sum.inr (Sum.inr z))) z, (Functor.map_map ..).trans (Functor.map_map ..), fun _ =>
      weigh_marks s.2.1.2 (fun z => weigh_side (V := Sign.Mid.Ans) (Sum.inr z) le_rfl) z⟩
  all_goals cases hx
theorem blocks_sends (B) : Sends (fun _ => false) ((toBlocks C E rel).run B) C.blocks := by
  refine (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (blocks_profile C E rel)).2.1 B _ ?_
  have old (y : Sign.Call Mid Batch) (hy : ¬ y.isOra) (s : State (Holder × GeneratorSeed) E.Block Marks) (k)
      (l : C.blocks - s.2.1.1.blocks.length ≤ k) := Law.spends_map.1 (Two.Sign.marking_step C E
    (R := fun _ : Unit => Streams × E.Block) (fun _ => call ()) (onBelow fun _ => !false) 0 (1 * 1) k (fun _ => le_rfl)
    (fun K => calls_via (c := fun _ => true) (k := 1) (calls_one _) fun _ => calls_one _) y hy (s.1, s.2.1) (fun s j => C.blocks - s.2.1.blocks.length ≤ j)
    ⟨Nat.zero_le _, fun s' _ a _ i => by rw [a]; dsimp only; omega⟩
    fun n room => ⟨by dsimp only at room; omega, fun s' _ a _ i => by rw [a]; dsimp only at room ⊢; omega⟩)
  have round (D stage x s) : Law.Calls (onBelow fun _ => !false) ((real C E (R := Two (fun _ : Unit => Streams × E.Block) Sign.Mid.Ans)
      (fun z => call (Sum.inr (Sum.inl z))) D).serve stage x s) 0 := by
    refine calls_real E (fun z => ?_) ..; exact ⟨le_rfl, fun _ => trivial⟩
  refine SetAt.own_of (toBlocks C E rel) _ _ (fun s => C.blocks - s.2.1.1.blocks.length) _ (fun _ _ _ _ _ => le_rfl)
    (fun x s k hx l => ?_) (fun o s => Law.calls_mono ((marking_use C E (fun _ => call ()) _ 0 (fun _ => le_rfl) s.1).forges
      s.1.1.pk o _) (Nat.zero_le _)) B
  rcases x with _ | x | x | x
  · exact (hx rfl).elim
  · exact Law.spends_map.2 (Law.spends_map.2 (old (.more x) nofun s k l))
  · exact Law.spends_map.2 (Law.spends_map.2 (old (.use (.moment x)) nofun s k l))
  · exact Law.spends_map.2 (Law.spends_map.2 (Law.spends_of_calls (round ..)
      k.zero_le fun _ _ i => l.trans i))
end Graupel.Falls.Signer
