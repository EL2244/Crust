import Rime.Proof.Identity.Game.ShakeSwing
import Rime.Reasons.Proof.Shake.Identity.Flat
import Rime.Reasons.Proof.Shake.Identity.SwingMove
import Rime.Reasons.Proof.Shake.TurnSim
open Common Common.Hop Rime.Model Rime.Reasons Rime.Shake.Swing Shared.Games.Roster.Core.Sim
noncomputable section
namespace Rime.Shake.Identity.Swung
open Rime.Reasons (secrets)
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen
open Rime.Shake.Swing hiding moving down' up' law_called' step_swing val_swing val_dead val_relabel' lowStep low_eq rest' probe_eq after flat
open Common.Hop (fixed_bind fixed_map fixed_pure avg_map avg_le_avg val_ret bind_true fixed_run chance_on)
open Shared.Games.Roster.Core.Sim (lawWith_map lawWith_via avg_mono)
open Rime.Model.Sim (nested val_aside val_bind val_map val_serve lazy_mono val_zero)
open scoped ENNReal
variable {ρ : Row} {σ α VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
namespace Shown
def flat (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (use : Bool) (y : Model.Move ρ (marked W₀ lab σ)) (s : All ρ (marked W₀ lab σ)) :
    Prog Ground (GroundAns C) (Told ShownValues y × All ρ (marked W₀ lab σ)) := Shown.flatBy C.L (readingAt C (Shown.runOf C use y s)) y s
theorem host_move {C : Whole.Coding (signer ρ (marked W₀ lab σ))} (use : Bool) (τ : Equiv.Perm VK) (h : Pairs C τ)
    (y : Model.Move ρ (marked W₀ lab σ)) (n : ∀ p, y ≠ .name p) (s) :
    flat C use y (moveAll τ s) = (fun r => (r.1, moveAll τ r.2)) <$> (flat C use y s).via (ren C τ) := by
  rw [flat, flat, Shown.runOf_move]; exact Shown.host_moveAt τ _ (h _) y n s
theorem name_move {C : Whole.Coding (signer ρ (marked W₀ lab σ))} (use : Bool) (τ : Equiv.Perm VK) (p : Description (setting ρ (marked W₀ lab σ))) (s) :
    flat C use (.name (turn (G := setting ρ (marked W₀ lab σ)) τ p)) (moveAll τ s) =
      (fun r => (r.1, moveAll τ r.2)) <$> (flat C use (.name p) s).via (ren C τ) := Shown.name_moveAt τ 0 p s
theorem host_dead {C : Whole.Coding (signer ρ (marked W₀ lab σ))} (use : Bool) (y : Model.Move ρ (marked W₀ lab σ)) (n : ∀ p, y ≠ .name p) (s)
    (d : Dead s.2.2.2.2) : Leaves (fun r => Dead r.2.2.2.2.2) (flat C use y s) := Shown.host_deadAt _ y n s d
end Shown
variable {w : Encoding.Wire (setting ρ (marked W₀ lab σ))}
variable (S : Coded (code w).L VK σ) (use : Bool) (i : HonestParty (setting ρ (marked W₀ lab σ))) (g : (z : Ground) → GroundAns (code w) z)
namespace Shown
def down' : (y : Hash ⊕ Model.Move ρ (marked W₀ lab σ)) → All ρ (marked W₀ lab σ) →
    PMF (Two (Ans (code w).L) (Told ShownValues) y × All ρ (marked W₀ lab σ))
  | .inl z, s => .pure (g (.inl z), s) | .inr y, s => fixed g (flat (code w) use y s)
def up' : (y : (Hash ⊕ Model.Move ρ (marked W₀ lab σ)) ⊕ Want ρ.n) → (Fin ρ.n → Key) × All ρ (marked W₀ lab σ) →
    Prog Ground (GroundAns (code w)) (Shown.Mid ρ (marked W₀ lab σ) σ (code w).L y × (Fin ρ.n → Key) × All ρ (marked W₀ lab σ))
  | .inl (.inl z), s => (·, s) <$> call (Sum.inl z)
  | .inl (.inr y), s => (fun r => (r.1, s.1, r.2)) <$> flat (code w) use y s.2
  | .inr (j, y, rnd), s => (·, s) <$> if j ∈ W₀.C then pure none else hashes (code w) (S.sign (s.1 j) y.1 y.2 rnd)
theorem law_called' (p : Code (code w).L α) (t) :
    lawWith (Sim.bare (down' use g)) (Shown.called p) t = (fixed (fun z => g (.inl z)) p).map (·, t) :=
  lawWith_via (Sim.bare (down' use g)) (a := fun z => .ask (.inl (.inl z)) .ret) (g := fun z => g (.inl z)) (t := t)
    (fun _ => PMF.bind_pure _) p
end Shown
variable (xi : Fin ρ.n → Key) (τ : Equiv.Perm VK)
namespace Shown
theorem step_swing (h : Pairs (code w) τ)
    (y s) : nested (Sim.bare (down' use g)) (Shown.relHost S) y ((seeds (W₀ := W₀) xi, some τ), moveAll τ s) =
      (fixed g ((up' S use y (xi, s)).via (ren (code w) τ))).map (fun r => (r.1, (seeds (W₀ := W₀) xi, some τ), moveAll τ r.2.2)) ∧
    ∀ r ∈ (fixed g ((up' S use y (xi, s)).via (ren (code w) τ))).support, r.2.1 = xi := by
  refine ⟨?_, fun r hr => ?_⟩
  · rcases y with (z | y) | ⟨j, y, rnd⟩
    · simp only [nested, Shown.rel_hash, up', Common.via_map, Common.via_call, Roster.Core.Sim.lawWith_map, law_called', fixed_map, PMF.map_comp, Option.getD_some]
      cases z <;> rfl
    · have e (y' : Model.Move ρ (marked W₀ lab σ)) (m : Told ShownValues y' → Told ShownValues y) (a : Shown.relHost S (.inl (.inr y)) (seeds (W₀ := W₀) xi, some τ) =
          .ask (.inl (.inr y')) fun r => .ret (m r, seeds (W₀ := W₀) xi, some τ))
          (b : (fun r => (m r.1, r.2)) <$> flat (code w) use y' (moveAll τ s) =
            (fun r => (r.1, moveAll τ r.2)) <$> (flat (code w) use y s).via (ren (code w) τ)) :
          nested (Sim.bare (down' use g)) (Shown.relHost S) (.inl (.inr y)) ((seeds (W₀ := W₀) xi, some τ), moveAll τ s) =
          (fixed g ((up' S use (.inl (.inr y)) (xi, s)).via (ren (code w) τ))).map
            (fun r => (r.1, (seeds (W₀ := W₀) xi, some τ), moveAll τ r.2.2)) := by
        have c := congrArg (fun p => (fixed g p).map fun r => (r.1, (seeds (W₀ := W₀) xi, some τ), r.2)) b
        simp only [fixed_map, PMF.map_comp] at c
        rw [nested, a, up', Common.via_map, fixed_map, PMF.map_comp]
        refine Eq.trans ?_ c
        show PMF.map _ (PMF.bind (fixed g (flat (code w) use y' (moveAll τ s))) _) = _
        rw [PMF.map_bind]
        simp only [lawWith, PMF.pure_map]; rfl
      by_cases n : ∃ p, y = .name p
      · obtain ⟨p, rfl⟩ := n
        exact e (.name (turn (G := setting ρ (marked W₀ lab σ)) τ p)) id rfl ((id_map _).trans (name_move use τ p s))
      · exact e y id (Shown.rel_move S y _ fun p e => n ⟨p, e⟩) ((id_map _).trans (host_move use τ h y (fun p e => n ⟨p, e⟩) s))
    · simp only [nested, Shown.rel_want, up', Common.via_map, Roster.Core.Sim.lawWith_map, fixed_map, PMF.map_comp, Option.getD_some, seeds]
      split_ifs
      · rw [Common.via_pure, fixed_pure, PMF.pure_map]; exact PMF.pure_map ..
      · rw [Option.elim_some, law_called', PMF.map_comp, hashes_ren, fixed_hashes]; rfl
  · rcases y with (z | y) | ⟨j, y, rnd⟩ <;> simp only [up', Common.via_map, fixed_map] at hr <;>
      obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr <;> rfl
theorem val_swing (h : Swing.Pair (G := setting ρ (marked W₀ lab σ)) τ (fun c => (reading (code w) c).via (ren (code w) τ)) (reading (code w)))
    (h' : Pairs (code w) τ)
    (p : Prog _ (Shown.Mid ρ (marked W₀ lab σ) σ (code w).L) (Model.Output ρ (marked W₀ lab σ))) (s) :
    val (nested (Sim.bare (down' use g)) (Shown.relHost S)) (fun f u => fixed g (ends (code w) use i f u.2) true) p
      ((seeds (W₀ := W₀) xi, some τ), moveAll τ s) ≤
    val (fun y s => fixed g ((up' S use y s).via (ren (code w) τ))) (fun f s => fixed g ((ends (code w) use i f s.2).via (ren (code w) τ)) true)
      p (xi, s) := by
  refine (simulates _ _ _ _ _ _ _ _ _ p).1 (fun u s => s.1 = xi ∧ u = ((seeds (W₀ := W₀) xi, some τ), moveAll τ s.2)) ?_ ?_ _ _ ⟨rfl, rfl⟩
  · rintro f _ s ⟨_, rfl⟩
    exact (congrArg (fixed g · true) (ends_move use τ h i f s.2)).le
  · rintro y _ ⟨_, s⟩ F F' ⟨rfl, rfl⟩ le
    obtain ⟨a, b⟩ := step_swing S use g _ τ h' y s
    rw [a, avg_map]
    exact avg_le_avg fun r hr => le _ _ _ ⟨b r hr, rfl⟩
theorem val_dead (p : Prog _ (Shown.Mid ρ (marked W₀ lab σ) σ (code w).L) (Model.Output ρ (marked W₀ lab σ))) (k) (s : All ρ (marked W₀ lab σ))
    (d : Dead s.2.2.2.2) : val (nested (Sim.bare (down' use g)) (Shown.relHost S)) (fun f u => fixed g (ends (code w) use i f u.2) true) p
      ((k, none), s) = 0 := by
  refine val_zero _ (D := fun u => u.1.2 = none ∧ Dead u.2.2.2.2.2) (fun f u d => ?_) (fun y u d r hr => ?_) p _ ⟨rfl, d⟩
  · rw [ends_dead use i f u.2 d.2, fixed_pure]; simp
  · obtain ⟨⟨k, _⟩, s⟩ := u
    obtain ⟨rfl, d⟩ := d
    rcases y with (z | y) | ⟨j, y, rnd⟩
    · simp only [nested, Shown.rel_hash, Roster.Core.Sim.lawWith_map, law_called', PMF.map_comp] at hr
      obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨rfl, d⟩
    · by_cases n : ∃ p, y = .name p
      · obtain ⟨p, rfl⟩ := n
        obtain ⟨a, b, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        obtain rfl := (PMF.mem_support_pure_iff ..).1 b; exact ⟨rfl, d⟩
      · rw [nested, Shown.rel_move S y _ fun p e => n ⟨p, e⟩] at hr
        obtain ⟨a, b, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        obtain ⟨c, e, b⟩ := (PMF.mem_support_bind_iff ..).1 b
        obtain rfl := (PMF.mem_support_pure_iff ..).1 b
        exact ⟨rfl, leaves_fixed g (host_dead use y (fun p e => n ⟨p, e⟩) s d) c e⟩
    · simp only [nested, Shown.rel_want, Roster.Core.Sim.lawWith_map, PMF.map_comp] at hr
      obtain ⟨a, b, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      cases e : k j with
      | none => rw [e] at b; obtain rfl := (PMF.mem_support_pure_iff ..).1 b; exact ⟨rfl, d⟩
      | some x =>
        rw [e, Option.elim_some, law_called'] at b
        obtain ⟨c, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 b; exact ⟨rfl, d⟩
theorem val_relabel' (sh : Shows w.vk lab) {kv : Key → VK} (hk : ∀ x, fixed (fun z => g (.inl z)) (S.key x) = .pure (kv x)) (fin) (X) (xi : Fin ρ.n → Option Key) (t) :
    val (down' use g) fin ((Shown.relabel (code w) S).run X fun j => (xi j).map lab) t =
    val (nested (Sim.bare (down' use g)) (Shown.relHost S)) (fun f u => fin f u.2) (X fun j => (xi j).map kv)
      ((xi, carrier (fun j => (xi j).map kv) fun j => (xi j).map lab), t) := by
  have e : (fun j => ((xi j).map lab).map (seedOf (code w).w.vk)) = xi := funext fun j => by
    cases xi j; exacts [rfl, congrArg some (sh _)]
  have f : lawWith (Sim.bare (down' use g)) ((Shown.relabel (code w) S).first fun j => (xi j).map lab) t =
      .pure ((fun j => (xi j).map kv, xi, carrier (fun j => (xi j).map kv) fun j => (xi j).map lab), t) := by
    refine (Roster.Core.Sim.lawWith_map ..).trans ?_
    rw [law_called', e, fixed_each _ _ _ (fun j => (xi j).map kv) fun j => ?_, PMF.pure_map, PMF.pure_map]; · rfl
    cases xi j
    · rfl
    · rw [Option.elim_some, fixed_map, hk, PMF.pure_map]; rfl
  refine (val_aside _ _ fin _ t).trans ((val_bind ..).trans ?_)
  rw [f, avg_pure]
  exact (val_serve _ (Shown.relHost S) (Shown.relabel (code w) S).last fin _ _ t).trans (congrArg (val _ · _ _) (funext₂ fun f u => val_ret ..))
end Shown
omit g
namespace Shown
def lowStep : (y : Hash ⊕ Model.Move ρ (marked W₀ lab σ)) → All ρ (marked W₀ lab σ) →
    Prog Ground (GroundAns (code w)) (Two (Ans (code w).L) (Told ShownValues) y × All ρ (marked W₀ lab σ))
  | .inl z, s => (·, s) <$> call (Sum.inl z) | .inr y, s => flat (code w) use y s
theorem low_eq (Y) : (Shown.lowProbe (code w) use i).chance Y = (lazy (groundLaw (code w)) (play ((fun xi : Fin ρ.n → Key =>
    (Swing.shown fun j => lab (xi j), begun' fun j => lab (xi j))) <$> sample (unif _)) (lowStep use) (ends (code w) use i) Y) (fun _ => none) true).toReal :=
  (chance_on ..).trans (congrArg (fun p => (lazy (groundLaw (code w)) p (fun _ => none) true).toReal) (play_congr rfl
    (funext₂ fun | .inl _, _ => rfl | .inr y, s => Shown.moving_flat _ use y s) (funext₂ (Shake.Swing.Shown.found_ends use i)) Y))
end Shown
variable (X : Model.Keys ρ (marked W₀ lab σ) → Prog _ (Shown.Mid ρ (marked W₀ lab σ) σ (code w).L) (Model.Output ρ (marked W₀ lab σ)))
namespace Shown
def rest' (a : (Fin ρ.n → Key) × (Fin ρ.n → VK)) : Prog Ground (GroundAns (code w)) Bool :=
  (X (Swing.shown a.2)).serve (up' S use) (a.1, begun' a.2) >>= fun r => ends (code w) use i r.1 r.2.2
theorem probe_eq : (Shown.probe (code w) S use i false).chance X = (lazy (groundLaw (code w)) (pre' S >>= rest' S use i X) (fun _ => none) true).toReal := by
  refine (chance_on ..).trans (congrArg (fun p => (lazy (groundLaw (code w)) p (fun _ => none) true).toReal) ?_)
  refine (play_congr (f' := (fun a => (Swing.shown a.2, a.1, begun' a.2)) <$> pre' S) (h' := up' S use)
    (l' := fun f s => ends (code w) use i f s.2) ?_ ?_ (funext₂ fun f s => Shake.Swing.Shown.found_ends use i f s.2) X).trans (bind_map_left ..)
  · rw [pre', _root_.map_bind]
    refine congrArg _ (funext fun xi => Eq.trans ?_ (Functor.map_map ..).symm)
    exact bind_pure_comp (fun vks => (Swing.shown vks, xi, begun' vks)) _
  · funext y s
    rcases y with (_ | y) | ⟨_, _, _⟩
    exacts [rfl, congrArg (Functor.map fun r => (r.1, s.1, r.2)) (Shown.moving_flat _ use y s.2), congrArg (Functor.map (·, s)) (want_old S s.1 ..)]
theorem after (so : (code w).Sound) (hw : Wired w) (sh : Shows w.vk lab) (n : ρ.n ≤ 5) (g : (z : Ground) → GroundAns (code w) z) {kv : Key → VK}
    (hk : ∀ x, fixed (fun z => g (.inl z)) (S.key x) = .pure (kv x)) (xi : Fin ρ.n → Key) (vks : Fin ρ.n → VK)
    (e : ∀ j ∉ W₀.C, vks j = kv (xi j)) :
    val (down' use g) (fun f s => fixed g (ends (code w) use i f s) true) ((Shown.relabel (code w) S).run X (Swing.shown fun j => lab (xi j)))
      (begun' fun j => lab (xi j)) ≤
    fixed g ((rest' S use i X (xi, vks)).via (ren (code w) (carried (W₀ := W₀) (lab := lab) (σ := σ) (xi, vks)))) true := by
  have s₁ := shown_eq (W₀ := W₀) (lab := lab) (σ := σ) xi lab (fun j => lab (xi j)) fun _ _ => rfl
  have s₂ := shown_eq (W₀ := W₀) (lab := lab) (σ := σ) xi kv vks e
  rw [rest', Common.via_bind, Common.via_serve, carried, s₁, s₂, val_relabel' S use g sh hk]
  cases u : carrier (fun j => (seeds (W₀ := W₀) xi j).map kv) fun j => (seeds (W₀ := W₀) xi j).map lab with
  | none => exact (val_dead S use i g _ _ (begun' fun j => lab (xi j)) ⟨rfl, rfl, rfl⟩).trans_le zero_le
  | some π =>
    have v : ∀ j, ((seeds (W₀ := W₀) xi j).map kv).map π = (seeds (W₀ := W₀) xi j).map lab := carrier_spec u
    have t : moveAll π (begun' (W₀ := W₀) (lab := lab) (σ := σ) vks) = begun' fun j => lab (xi j) := by
      have : (fun j => (Swing.shown (W₀ := W₀) (lab := lab) (σ := σ) vks j).map π) =
          Swing.shown (W₀ := W₀) (lab := lab) (σ := σ) fun j => lab (xi j) := by
        rw [s₁, s₂]; exact funext v
      exact congrArg (fun vk => (_, (), (), none, (⟨0, vk, none, [], [], [], _, []⟩ : Rime.State _), _)) this
    rw [← t]
    exact (val_swing S use i g xi π (pair π so hw n) (pair_at so hw n π) _ _).trans_eq
      (fixed_run g (fun y s => (up' S use y s).via (ren (code w) π)) (fun f s => (ends (code w) use i f s.2).via (ren (code w) π)) _ _).symm
end Shown
end Rime.Shake.Identity.Swung
namespace Rime.Shake.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Shake.Identity.Swung
open Rime.Shake.Swing (pre' calls_pre' movePoint ans_move move_inj moving_move move_off law_move ends shown begun' fixed_hashes)
open Common.Hop (fixed_bind fixed_map fixed_pure avg_map bind_true)
open Shared.Games.Roster.Core.Sim (avg_mono)
open Rime.Model.Sim (lazy_mono)
namespace Shown
theorem swings : Plan.Shown.Swings := fun ρ hρ W₀ VK σ lab w S c hw ok use i X => by
  have so : (code w).Sound := Whole.sounds.2 ρ hρ _ w hw.1 hw.2.2
  have n : ρ.n ≤ 5 := (allowed_sizes ρ hρ).1.2.2
  have ren' := rename _ _ _ _ (groundLaw (code w)) (Swing.moving (code w)) (pre' S) (Identity.Swung.Shown.rest' S use i X)
    (fun a => movePoint (code w) (Swing.carried (W₀ := W₀) (lab := lab) (σ := σ) a))
    (fun a z => cast (ans_move (code w) _ z)) (calls_pre' S hρ hw ok.short) (fun a => move_inj _ _ hw.1)
    (fun a => moving_move _ _ hw.1) (fun a z h => ⟨move_off _ _ h, fun v => (cast_eq_iff_heq).2 (eqRec_heq ..).symm⟩)
    fun a => law_move _ _
  rw [Shown.rekey_run S hw.1.vk, Identity.Swung.Shown.low_eq, Identity.Swung.Shown.probe_eq, ← ren']
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono _ fun g => ?_)
  choose kv hk using fun xi => Sim.Drawless.pure (fun z => g (.inl z)) (ok.plain.1 xi)
  refine (Sim.fixed_play (H := Identity.Swung.Shown.down' use g) (L := fun f s => fixed g (ends (code w) use i f s) true)
    (F := (unif (Fin ρ.n → Key)).map fun xi => (Swing.shown fun j => lab (xi j), begun' fun j => lab (xi j))) rfl
    (fun | .inl _, _ => rfl | .inr _, _ => rfl) fun _ _ => rfl).trans_le ?_
  have e : fixed g (pre' S) = (unif (Fin ρ.n → Key)).map fun xi => (xi, fun j => if j ∈ W₀.C then lab 0 else kv (xi j)) := by
    refine congrArg (PMF.bind _) (funext fun xi => (fixed_map ..).trans ?_)
    rw [fixed_hashes, fixed_each _ _ _ (fun j => if j ∈ W₀.C then lab 0 else kv (xi j)) fun j => ?_, PMF.pure_map]; · rfl
    split_ifs; exacts [rfl, hk _]
  rw [fixed_bind, bind_true, e, avg_map, avg_map]
  exact avg_mono fun xi => Identity.Swung.Shown.after S use i X so hw ok.shows n g hk xi _ fun _ c => if_neg c
end Shown
end Rime.Shake.Identity
