import Graupel.Proof.LastMessage.SignFirst
import Graupel.Proof.LastMessage.SignPlan
import Graupel.Proof.TwoSignLabelAll
open Common Common.Hop Common.Reprogram Graupel.Lock Graupel.Proof.Sign
/-! # Graupel: the blocks become fresh, for a last step that reads no list -/
noncomputable section
namespace Graupel.Proof.Two.Sign.Blind.Labels
export Graupel.Proof.Sign.Labels (Made Up after closing inward trying)
end Graupel.Proof.Two.Sign.Blind.Labels
namespace Graupel.Proof.Two.Sign.Blind.Labels
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops (Tools)
open Common.Hop (Tables)
open Common (Gains Game Layer onBelow)
open Graupel.Lock (told told_map told_via fixed_told fixed_serve own_of calls_none)
open Common (via_call via_sample via_each)
variable {Q Z γ ρ σ : Type} {V : Z → Type} (C : Caps) (E : Engine)
/-- The honest steps on Mid, for a way to answer calls and a way to make blocks. -/
def played (ora : σ → (z : Mid) → Prog Mid Sign.Mid.Ans z.Ans)
    (more : GeneratorSeed → Batch → ℕ → σ → Prog Mid Sign.Mid.Ans (Option (Dig × List E.Block × σ))) (s : σ) : Game Given MidReply Output :=
  let code (k : Holder × GeneratorSeed) := real C E (fun z => call (Sum.inl z)) ora (more k.2) k.1
  .on Mid.dist (do let k ← sample (holders E); let K ← sample (unif GeneratorSeed); pure (k.given, (k, K), Sign.Tries.start, s))
    (hosting C code (·.1.pk)) fun o s => (code s.1).forges s.1.1.pk o (blank s.2)
/-- The layer runs the tries and makes blocks from the streams that the label's box gives. -/
def outside : Layer Given MidReply Output Unit Sign.Labels.Lab.Reply Bool where
  σ := (Holder × GeneratorSeed) × Tries E.Block
  Z := Inner
  V := Sign.Inner.Ans
  ν := Inner.dist
  first _ := do let k ← sample (holders E); let K ← sample (unif GeneratorSeed); pure (k.given, (k, K), Sign.Tries.start)
  host
    | .ora (.inl z), s => (·, s) <$> inward z
    | .ora (.inr z), s => (·, s) <$> (call (Sum.inl (Sum.inl z)) : Up z.Ans)
    | .more x, s => (fun | some r => (some r.1, s.1, { s.2 with blocks := s.2.blocks ++ List.ofFn fun b => E.generate s.1.2 (r.2 b) })
                         | none => (none, s)) <$> (call (Sum.inl (Sum.inr x)) : Up (Made x))
    | .use u, s => (fun r => (r.1, s.1, after s.2 r.2.1)) <$> (trying C E s.1.1 u s.2).via inward
  last o s := (closing C E s.1.1 o { s.2 with mus := [] }).via inward
theorem outside_bounds (T : Tools) (B) (v : Gains) (b : v.Bounds Sign.Call.isOra B) :
    (v.under (max · 1) 0).Bounds Sum.isLeft ((outside C E).run B) := by
  have prof : (outside C E).Profile Sign.Call.isOra Sum.isLeft (max · 1) := fun x s hx => by
    rcases x with (z | z) | _ | _
    · exact ⟨_, rfl, fun _ => weigh_side z (le_max_right ..)⟩
    · exact ⟨_, rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
    all_goals cases hx
  have none {α : Type} (p : Prog Inner Sign.Inner.Ans α) (n) : Law.Calls (onBelow Sum.isLeft) (p.via inward) n :=
    Law.calls_mono (Lock.calls_none (r := inward) (fun _ => ⟨le_rfl, fun _ => trivial⟩) p) (Nat.zero_le _)
  refine (T.passes _ _ _ _ _ _ _ _ (outside C E) _ _ _ prof).1 ⟨⟨((holders E).support_nonempty.some, 0), .start⟩⟩ B v 0
    (own_of (outside C E) _ _ (fun _ => 0) 0 (fun _ _ _ _ _ => le_rfl) (fun x s n hx _ => ?_) (fun _ _ _ => none ..) B) b
  rcases x with _ | x | u
  · exact (hx rfl).elim
  · exact ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩
  · exact Law.spends_map.2 (Law.spends_of_calls (none _ 0) (Nat.zero_le _) fun _ _ _ => Nat.zero_le _)
end Graupel.Proof.Two.Sign.Blind.Labels
namespace Graupel.Proof.Two.Sign.Blind.Labels
export Graupel.Proof.Sign.Labels (Cell Fits Made On Sheet Shown Tied Whole cell_gen cell_name cell_tau fixed_call fixed_each fixed_sample fixed_second fixed_staged genCode gen_law inward lab lawOf layer_tied look making marks mixing named rewritten seen shows shows_law spot staged tauCode tau_law told_forges told_use wide wrote)
end Graupel.Proof.Two.Sign.Blind.Labels
namespace Graupel.Proof.Two.Sign.Blind.Labels
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops (Tools)
open Common (Gains Game Layer)
open Graupel.Lock (told told_map told_bind told_sample told_each told_pure fixed_told fixed_serve with_map with_call with_via)
open Common.Reprogram (unif_prod)
variable {Q σ β S : Type} {P : Label → Prop} {ε : ℝ} (C : Caps) (E : Engine)
theorem played_eq (T : Tools) {ora : σ → (z : Mid) → Prog Mid Sign.Mid.Ans z.Ans} {more} {s₀ : σ} (m : ℕ) (new : Bool)
    (f : (x : Batch) → On S P ε (Made x)) (W : σ → (Label → Option Cell) → Prop) (start : W s₀ fun _ => none)
    (inner : ∀ s z, ora s (.inl z) = call (Sum.inl z))
    (label : ∀ (g : (z : Mid) → Whole z) s U z, W s U →
      fixed (fun z => seen z (g z)) (ora s (.inr z)) = .pure (shows z (look (fun z => g (.inr z)) U z)))
    (batch : ∀ (g : (z : Mid) → Whole z) K x c s U, W s U → Tied (Fits E W K x c U)
      (fixed (fun z => seen z (g z)) (more K x c s)) (lawWith (lawOf m new fun z => g (.inr z)) (f x) (c, U))) (B) :
    (played C E ora more s₀).chance B = (staged m new (lab f)).chance ((outside C E).run B) := by
  have : ∀ z, Countable (Whole z) := fun | .inl z => inferInstanceAs (Countable z.Ans) | .inr _ => inferInstanceAs (Countable Cell)
  have up (g : (z : Mid) → Whole z) (z : Inner) : told (fun z => .pure (seen z (g z))) (call (Sum.inl z)) = .pure (g (.inl z)) :=
    PMF.pure_bind ..
  have keep (g : (z : Mid) → Whole z) {α : Type} (p : Prog Inner Sign.Inner.Ans α) (t) :
      lawWith (fun y t => fixed g (Hop.under Sign.Inner.Ans (fun x => (lab f x).serve (wide m new)) y t)) (p.via inward) t =
        (fixed (fun z => g (.inl z)) p).map (·, t) := by
    rw [with_via _ (r := inward) (g := fun z => g (.inl z)) fun _ => with_call .., ← fixed_told]
  unfold played staged outside
  apply layer_tied T.tables (ν := Mid.dist) (ν₀ := Inner.dist) (ν₁ := fun _ => unif Cell) id seen injective_id
    (fun | .inl _ => PMF.map_id _ | .inr z => shows_law z) fun (s : (Holder × GeneratorSeed) × Tries E.Block × σ)
      (t : (Holder × GeneratorSeed) × Tries E.Block) (u : Sheet Label Cell) => s.1 = t.1 ∧ s.2.1 = t.2 ∧ u.1 = s.2.1.blocks.length ∧ W s.2.2 u.2
  · exact fun g => (PMF.pure_bind ..).symm ▸ .same fun k => .same fun K => .pure ⟨rfl, rfl, rfl, rfl, start⟩
  · rintro g x ⟨k, t, s⟩ ⟨_, _⟩ ⟨_, U⟩ ⟨rfl, rfl, rfl, w⟩
    rw [hosting, fixed_map, ← PMF.map_id (lawWith ..)]
    refine Sign.Labels.Tied.map (S := fun a b => a.1 = b.1.1 ∧ k = b.1.2.1 ∧ a.2.1 = b.1.2.2 ∧ b.2.1 = a.2.1.blocks.length ∧ W a.2.2 b.2.2)
      ?_ fun _ _ h => h
    dsimp only at w ⊢
    rcases x with (z | z) | x | u
    · have e : fixed (fun z => seen z (g z)) ((·, t, s) <$> ora s (.inl z)) = .pure (g (.inl z), t, s) := by rw [inner]; rfl
      exact .eqs e (PMF.pure_bind ..) (.pure ⟨rfl, rfl, rfl, rfl, w⟩)
    · refine ((fixed_map ..).trans (congrArg _ (label g s U z w))) ▸ (with_map ..) ▸ Sign.Labels.Tied.map (S := fun a b => (a, _, U) = b)
        ?_ fun _ _ e => e ▸ ⟨rfl, rfl, rfl, rfl, w⟩
      rw [with_call, Hop.under, fixed_second, fixed_staged, lab, with_map, with_call, lawOf, PMF.pure_map]; exact .pure rfl
    · refine (fixed_map ..) ▸ (with_map ..) ▸ Sign.Labels.Tied.map (S := Fits E W k.2 x t.blocks.length U) ?_ ?_
      · rw [with_call, Hop.under, fixed_second, fixed_staged]; exact batch g k.2 x _ s U w
      · rintro _ _ (⟨rfl, rfl⟩ | ⟨u, α, s', U', rfl, rfl, w'⟩)
        · exact ⟨rfl, rfl, rfl, rfl, w⟩
        · exact ⟨rfl, rfl, rfl, by simp [add_assoc], w'⟩
    · refine ((fixed_told ..).trans (told_use C E _ _ _ (up g) ..)) ▸ (with_map ..) ▸ ?_
      rw [keep, PMF.map_comp]
      exact .maps fun _ => ⟨rfl, rfl, rfl, rfl, w⟩
  · rintro g o ⟨k, t, s⟩ ⟨_, _⟩ ⟨_, U⟩ ⟨rfl, rfl, rfl, w⟩
    refine ((fixed_told ..).trans (told_forges C E _ _ _ (up g) ..)).trans ?_
    rw [keep, PMF.bind_map]; exact (PMF.bind_pure _).symm
theorem core_out (T : Tools) (B) : (core C E).chance B = (staged C.blocks false (lab tauCode)).chance ((outside C E).run B) := by
  refine played_eq C E T _ _ _ (fun _ U => U = fun _ => none) rfl (fun _ _ => rfl) (by rintro g s _ z rfl; rfl) ?_ B
  rintro g K x c s _ rfl
  rw [tau_law, batch]
  split_ifs with room e
  · cases e
  · simp only [fixed_bind, fixed_sample, fixed_call, fixed_map, fixed_each, PMF.pure_bind, PMF.pure_map, each_pmf_pure]
    exact .same fun u => .right fun _ => .pure (.inr ⟨u, _, s, _, rfl, rfl, rfl⟩)
  · exact .pure (.inl ⟨rfl, rfl⟩)
/-- Written cells, and blocks from K or from the law G. -/
def hybrid (real : Bool) : Game Given MidReply Output := played C E marks (mixing C E real) fun _ => none
theorem out_hybrid (T : Tools) (B) :
    (hybrid C E true).chance B = (staged C.blocks true (lab (genCode C.blocks))).chance ((outside C E).run B) := by
  refine played_eq C E T (ora := marks) (more := mixing C E true) (s₀ := fun _ => none) C.blocks true (genCode C.blocks) Shown
    (fun _ => rfl) (fun _ _ => rfl) (fun g s U z w => ?_) (fun g K x c s U w => ?_) B
  · rw [marks, Sign.Marks.read, look, w z]; cases U z <;> rfl
  rw [gen_law, mixing, fixed_sample]
  split_ifs with room e
  rotate_left
  · exact (e rfl).elim
  · exact .pure (.inl ⟨rfl, rfl⟩)
  have one : Tied (fun r (d : Cell × Cell) => r = (d.1.2.1, d.2.2.2, E.generate K d.2.2.2))
      ((unif Seed).bind fun n => (making E true K).map (n, ·)) (unif (Cell × Cell)) := by
    rw [← PMF.bind_pure (unif (Cell × Cell)), Reprogram.unif_prod, making]
    refine (Sign.Labels.Tied.onto cell_name).bind fun _ a e => ?_
    simp only [↓reduceIte, PMF.map_bind]
    refine (Sign.Labels.Tied.onto cell_gen).bind fun _ b e' => ?_
    subst e e'
    rw [show (pure (E.generate K b.2.2) : PMF E.Block) = PMF.pure _ from rfl, PMF.pure_map, PMF.pure_map]
    exact .pure rfl
  rw [rewritten, PMF.map_bind, Reprogram.unif_prod]
  refine .same fun u => (Sign.Labels.Tied.onto cell_tau).bind fun _ y e => ?_
  rw [e, PMF.map_comp]
  refine (Sign.Labels.Tied.each fun _ => one).map fun r d h => ?_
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
end Graupel.Proof.Two.Sign.Blind.Labels
namespace Graupel.Proof.Two.Sign.Blind.Labels
export Graupel.Proof.Sign.Labels (beside fixed_sample fixed_second layer_tied told_forges told_marking told_mid told_side with_told)
end Graupel.Proof.Two.Sign.Blind.Labels
namespace Graupel.Proof.Two.Sign.Blind.Labels
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops (Tools rank)
open Common (Nothing)
open Graupel.Lock (told told_map told_bind told_sample told_each told_pure told_call told_via fixed_told)
open Common.Reprogram (unif_prod)
variable {Q σ α : Type} (C : Caps) (E : Engine)
theorem blocks_eq (T : Tools) (real : Bool) (B) :
    (hybrid C E real).chance B = (blocks E real).chance ((toBlocks C E).run B) := by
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
  show _ = (asked (unif GeneratorSeed) fun K (_ : Unit) => making E real K).chance ((labelled C E fun _ => call ()).run B)
  unfold hybrid played asked labelled
  apply layer_tied T.tables (ν := Mid.dist) (ν₀ := Mid.dist) Sum.inl (fun _ => id) Sum.inl_injective
    (fun _ => PMF.map_id _) fun s (t : (Holder × GeneratorSeed) × Tries E.Block × Marks) (K : GeneratorSeed) => s = ((t.1.1, K), t.2)
  · intro g
    simp only [keep, fixed_bind, fixed_map, fixed_sample, fixed_pure, told_bind, told_sample, told_pure, PMF.bind_map,
      PMF.map_bind, PMF.pure_map, comp_def]
    rw [PMF.bind_comm (unif GeneratorSeed)]
    exact .same fun _ => .same fun _ => .right fun _ => .pure ⟨rfl, rfl⟩
  · rintro g x _ ⟨⟨k, K'⟩, t, U⟩ K rfl
    rw [keep, hosting, hosting, fixed_map, told_map, told_marking C E (a := fun _ : Unit => making E real K)
      (make := fun _ => call ()) _ (told_call ..), PMF.map_comp]
    exact .maps fun _ => ⟨rfl, rfl⟩
  · rintro g o _ ⟨⟨k, K'⟩, t, U⟩ K rfl
    rw [keep, PMF.bind_map]
    refine ((fixed_told ..).trans (told_forges C E _ _ _ (told_mid _) ..)).trans (Eq.trans ?_ (PMF.bind_pure _).symm)
    exact (told_forges C E _ _ _ (told_side (fun _ : Unit => making E real K) fun z => g (.inl z)) ..).symm
end Graupel.Proof.Two.Sign.Blind.Labels
namespace Graupel.Proof.Two.Sign.Blind.Labels
export Graupel.Proof.Sign.Labels (Tied fixed_sample fixed_second layer_tied making_top mixing redraws_near rewritten rewritten_apart told_forges told_mid told_rewrite told_use turn via_rewrite)
end Graupel.Proof.Two.Sign.Blind.Labels
namespace Graupel.Proof
namespace Two
namespace Sign
namespace Blind
namespace Labels
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops (Tools rank)
open Common (Nothing)
open Graupel.Lock (told told_map told_sample fixed_told with_via with_call)
open Common (via_sample via_each)
open Common.Reprogram (unif_prod)
variable {Q Q' β : Type} {R : Q → Type} (C : Caps) (E : Engine)
theorem top_eq (T : Tools) (B) : (hybrid C E false).chance B = (tried C E .real).chance (toInner.run B) := by
  have : ∀ z, Countable (Two Sign.Label.Ans Sign.Inner.Ans z) := fun
    | .inl (.tau _) => inferInstanceAs (Countable Dig)
    | .inl (.name ..) => inferInstanceAs (Countable Seed)
    | .inl (.gen _) => inferInstanceAs (Countable Streams)
    | .inr z => inferInstanceAs (Countable z.Ans)
  unfold hybrid played tried toInner
  apply layer_tied T.tables (ν := Mid.dist) (ν₀ := Label.dist) (ν₁ := Inner.dist) Sum.swap turn Sum.swap_leftInverse.injective
    (fun | .inl _ => PMF.map_id _ | .inr _ => PMF.map_id _) fun (s : (Holder × GeneratorSeed) × Tries E.Block × Marks) (U : Marks)
      (u : Holder × Tries E.Block × Cover) => s.2.2 = U ∧ u = (s.1.1, s.2.1, fun _ => none)
  · intro g
    simp only [fixed_bind, fixed_map, fixed_sample, PMF.bind_map]
    exact .same fun k => .left fun K => .pure ⟨rfl, rfl, rfl⟩
  · rintro g x ⟨⟨k, K⟩, t, U⟩ _ _ ⟨rfl, rfl⟩
    have below (z : Inner) : told (fun z => .pure (g (.inr z))) (call z) = .pure (g (.inr z)) := Lock.told_call ..
    rcases x with (z | z) | x | u
    · exact .eqs rfl (PMF.pure_bind ..) (.pure ⟨rfl, rfl, rfl⟩)
    · show Tied _ (fixed _ (_ <$> _ <$> (U z).elim _ _)) (lawWith _ (_ <$> (U z).elim _ _) _)
      cases U z
      · exact .eqs rfl (PMF.pure_bind ..) (.pure ⟨rfl, rfl, rfl⟩)
      · exact .pure ⟨rfl, rfl, rfl⟩
    · show Tied _ (fixed _ (_ <$> _ <$> mixing ..)) (PMF.bind (fixed _ (second (_ <$> _ <$> fresh ..))) _)
      rw [fixed_second, fixed_map, fixed_map, fixed_map, fixed_map, mixing, fresh, fixed_sample]
      split_ifs; swap
      · simp only [fixed_pure, PMF.pure_map, PMF.pure_bind]; exact .pure ⟨rfl, rfl, rfl⟩
      rw [making_top, rewritten_apart, fixed_map, fixed_sample]
      simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp]
      refine .same fun b => ?_
      have e (H : (y : Call Inner (Fin 8) ⊕ Label) → _ → PMF (Two InReply Sign.Label.Ans y × _)) (s : Holder × Tries E.Block × Cover) :
          lawWith H (rewrite ((·, ()) <$> sample (unif Streams)) x U) s = (rewritten ((unif Streams).map (·, ())) x U).map (·, s) := by
        refine (congrArg (lawWith H · s) (via_rewrite (R := Nothing) (fun e => e.elim)
          ((·, ()) <$> sample (unif Streams)) x U).symm).trans ?_
        rw [with_via H (g := fun _ => ()) fun e => e.elim, told_rewrite, told_map, told_sample]
      refine .eqs rfl ((Lock.with_map ..).trans (congrArg _ (e ..))) ?_
      rw [PMF.map_comp]
      exact .maps fun _ => ⟨rfl, rfl, rfl⟩
    · show Tied _ (fixed _ (_ <$> _)) (PMF.bind (fixed _ (second (_ <$> _))) _)
      rw [fixed_second, fixed_map, fixed_map, fixed_told, fixed_told]
      refine .eqs (congrArg _ (told_use C E _ _ _ (told_mid _) ..))
        (congrArg (fun p => PMF.bind (PMF.map _ p) _) (told_use C E _ _ _ below ..)) ?_
      rw [PMF.map_comp, PMF.map_comp, PMF.bind_map]
      exact .same fun _ => .pure ⟨rfl, rfl, rfl⟩
  · rintro g o ⟨⟨k, K⟩, t, U⟩ _ _ ⟨rfl, rfl⟩
    have below (z : Inner) : told (fun z => .pure (g (.inr z))) (call z) = .pure (g (.inr z)) := Lock.told_call ..
    refine ((fixed_told ..).trans (told_forges C E _ _ _ (told_mid _) ..)).trans (Eq.trans ?_ (PMF.pure_bind ..).symm)
    simp only [fixed_map, decide_true, Bool.and_true]
    exact ((PMF.map_id _).trans ((fixed_told ..).trans (told_forges C E _ _ _ below ..))).symm
theorem hybrid_le (T : Tools) (B) :
    (hybrid C E true).chance B ≤ (hybrid C E false).chance B + gap (blocks E) ((toBlocks C E).run B ()) := by
  have step : gap (blocks E) ((toBlocks C E).run B ()) = |(hybrid C E true).chance B - (hybrid C E false).chance B| :=
    congrArg₂ (fun a b => |a - b|) (blocks_eq C E T true B).symm (blocks_eq C E T false B).symm
  rw [step]
  linarith [le_abs_self ((hybrid C E true).chance B - (hybrid C E false).chance B)]
end Labels
open Graupel.Proof.Two.Sign.Blind.Labels
theorem hop12 : Hop12 := fun C E B v p b => by
  have T := Hops.tools
  have near := redraws_near C.blocks T (n := own C) (by unfold own; omega) ((outside C E).run B) (v.under (max · 1) 0)
    (fun k n m μ h => p _ _ m μ h) (outside_bounds C E T B v b)
  rw [← core_out C E T, ← out_hybrid C E T] at near
  simp only [Gains.under, max_self, mul_zero, add_zero] at near
  have le := hybrid_le C E T B
  rw [top_eq C E T] at le
  exact chains.2.2.1 _ _ _ _ _ _ _ (by linarith) le_rfl near
end Blind
end Sign
end Two
end Graupel.Proof
