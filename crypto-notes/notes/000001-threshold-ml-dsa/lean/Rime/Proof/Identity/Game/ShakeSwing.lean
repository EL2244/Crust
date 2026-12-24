import Rime.Proof.Identity.Game.ShakeFlat
import Rime.Proof.Identity.Game.ShakeSwingMove
import Rime.Proof.Shake.Swing
open Common Common.Hop Rime.Shake Rime.Shake.Identity Rime.Shake.Swing Shared.Games.Roster.Core.Sim
noncomputable section
namespace Rime
namespace Model
namespace Shake
namespace Ident
namespace Swung
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen
open Rime.Shake.Swing hiding moving down' up' law_called' step_swing val_swing val_dead val_relabel' lowStep low_eq rest' probe_eq after flat
open Common.Hop (fixed_bind fixed_map fixed_pure avg_map avg_le_avg val_ret bind_true fixed_run chance_on)
open Shared.Games.Roster.Core.Sim (lawWith_map lawWith_via avg_mono)
open Rime.Model.Sim (nested val_aside val_bind val_map val_serve lazy_mono val_zero)
open scoped ENNReal
variable {ρ : Row} {σ α VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
def _root_.Rime.Shake.Identity.Swung.flat (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (use : Bool) (y : Move ρ (marked W₀ lab σ)) (s : All ρ (marked W₀ lab σ)) :
    Prog Ground (GroundAns C) (y.Reply × All ρ (marked W₀ lab σ)) := flatBy C.L (readingAt C (runOf C use y s)) y s
abbrev _root_.Rime.Shake.Identity.Swung.Pairs (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (τ : Equiv.Perm VK) : Prop :=
  ∀ m, Swing.Pair (G := setting ρ (marked W₀ lab σ)) τ (fun c => (readingAt C m c).via (ren C τ)) (readingAt C m)
theorem _root_.Rime.Shake.Identity.Swung.host_move {C : Whole.Coding (signer ρ (marked W₀ lab σ))} (use : Bool) (τ : Equiv.Perm VK) (h : Identity.Swung.Pairs C τ)
    (y : Move ρ (marked W₀ lab σ)) (n : ∀ p, y ≠ .name p) (s) :
    Identity.Swung.flat C use y (moveAll τ s) = (fun r => (r.1, moveAll τ r.2)) <$> (Identity.Swung.flat C use y s).via (ren C τ) := by
  rw [Identity.Swung.flat, Identity.Swung.flat, runOf_move]; exact host_moveAt τ _ (h _) y n s
theorem _root_.Rime.Shake.Identity.Swung.name_move {C : Whole.Coding (signer ρ (marked W₀ lab σ))} (use : Bool) (τ : Equiv.Perm VK) (p : Description (setting ρ (marked W₀ lab σ))) (s) :
    Identity.Swung.flat C use (.name (Shake.turn (G := setting ρ (marked W₀ lab σ)) τ p)) (moveAll τ s) =
      (fun r => (r.1, moveAll τ r.2)) <$> (Identity.Swung.flat C use (.name p) s).via (ren C τ) := name_moveAt τ 0 p s
theorem _root_.Rime.Shake.Identity.Swung.host_dead {C : Whole.Coding (signer ρ (marked W₀ lab σ))} (use : Bool) (y : Move ρ (marked W₀ lab σ)) (n : ∀ p, y ≠ .name p) (s)
    (d : Dead s.2.2.2.2) : Leaves (fun r => Dead r.2.2.2.2.2) (Identity.Swung.flat C use y s) := host_deadAt _ y n s d
theorem _root_.Rime.Shake.Identity.Swung.want_old {C : Whole.Coding (signer ρ (marked W₀ lab σ))} (S : Shake.Coded C.L VK σ) (xi : Fin ρ.n → Key) (j y rnd) :
    want C S false xi (j, y, rnd) = if j ∈ W₀.C then pure none else hashes C (S.sign (xi j) y.1 y.2 rnd) := by
  simp only [want, Bool.false_eq_true, false_and, or_false, if_false]
variable {w : Encoding.Wire (setting ρ (marked W₀ lab σ))}
variable (S : Shake.Coded (code w).L VK σ) (use : Bool) (i : HonestParty (setting ρ (marked W₀ lab σ))) (g : (z : Ground) → GroundAns (code w) z)
def _root_.Rime.Shake.Identity.Swung.down' : (y : Hash ⊕ Move ρ (marked W₀ lab σ)) → All ρ (marked W₀ lab σ) →
    PMF (Two (Ans (code w).L) Move.Reply y × All ρ (marked W₀ lab σ))
  | .inl z, s => .pure (g (.inl z), s) | .inr y, s => fixed g (Identity.Swung.flat (code w) use y s)
def _root_.Rime.Shake.Identity.Swung.up' : (y : (Hash ⊕ Move ρ (marked W₀ lab σ)) ⊕ Want ρ.n) → (Fin ρ.n → Key) × All ρ (marked W₀ lab σ) →
    Prog Ground (GroundAns (code w)) (Shake.Mid ρ (marked W₀ lab σ) σ (code w).L y × (Fin ρ.n → Key) × All ρ (marked W₀ lab σ))
  | .inl (.inl z), s => (·, s) <$> call (Sum.inl z)
  | .inl (.inr y), s => (fun r => (r.1, s.1, r.2)) <$> Identity.Swung.flat (code w) use y s.2
  | .inr (j, y, rnd), s => (·, s) <$> if j ∈ W₀.C then pure none else hashes (code w) (S.sign (s.1 j) y.1 y.2 rnd)
theorem _root_.Rime.Shake.Identity.Swung.law_called' (p : Code (code w).L α) (t) :
    lawWith (Sim.bare (Identity.Swung.down' use g)) (called p) t = (fixed (fun z => g (.inl z)) p).map (·, t) :=
  lawWith_via (Sim.bare (Identity.Swung.down' use g)) (a := fun z => .ask (.inl (.inl z)) .ret) (g := fun z => g (.inl z)) (t := t)
    (fun _ => PMF.bind_pure _) p
variable (xi : Fin ρ.n → Key) (τ : Equiv.Perm VK)
theorem _root_.Rime.Shake.Identity.Swung.step_swing (h : Identity.Swung.Pairs (code w) τ)
    (y s) : nested (Sim.bare (Identity.Swung.down' use g)) (relHost S) y ((seeds (W₀ := W₀) xi, some τ), moveAll τ s) =
      (fixed g ((Identity.Swung.up' S use y (xi, s)).via (ren (code w) τ))).map (fun r => (r.1, (seeds (W₀ := W₀) xi, some τ), moveAll τ r.2.2)) ∧
    ∀ r ∈ (fixed g ((Identity.Swung.up' S use y (xi, s)).via (ren (code w) τ))).support, r.2.1 = xi := by
  refine ⟨?_, fun r hr => ?_⟩
  · rcases y with (z | y) | ⟨j, y, rnd⟩
    · simp only [nested, rel_hash, Identity.Swung.up', Common.via_map, Common.via_call, Roster.Core.Sim.lawWith_map, Identity.Swung.law_called', fixed_map, PMF.map_comp, Option.getD_some]
      cases z <;> rfl
    · have e (y' : Move ρ (marked W₀ lab σ)) (m : y'.Reply → y.Reply) (a : relHost S (.inl (.inr y)) (seeds (W₀ := W₀) xi, some τ) =
          .ask (.inl (.inr y')) fun r => .ret (m r, seeds (W₀ := W₀) xi, some τ))
          (b : (fun r => (m r.1, r.2)) <$> Identity.Swung.flat (code w) use y' (moveAll τ s) =
            (fun r => (r.1, moveAll τ r.2)) <$> (Identity.Swung.flat (code w) use y s).via (ren (code w) τ)) :
          nested (Sim.bare (Identity.Swung.down' use g)) (relHost S) (.inl (.inr y)) ((seeds (W₀ := W₀) xi, some τ), moveAll τ s) =
          (fixed g ((Identity.Swung.up' S use (.inl (.inr y)) (xi, s)).via (ren (code w) τ))).map
            (fun r => (r.1, (seeds (W₀ := W₀) xi, some τ), moveAll τ r.2.2)) := by
        have c := congrArg (fun p => (fixed g p).map fun r => (r.1, (seeds (W₀ := W₀) xi, some τ), r.2)) b
        simp only [fixed_map, PMF.map_comp] at c
        rw [nested, a, Identity.Swung.up', Common.via_map, fixed_map, PMF.map_comp]
        refine Eq.trans ?_ c
        show PMF.map _ (PMF.bind (fixed g (Identity.Swung.flat (code w) use y' (moveAll τ s))) _) = _
        rw [PMF.map_bind]
        simp only [lawWith, PMF.pure_map]; rfl
      by_cases n : ∃ p, y = .name p
      · obtain ⟨p, rfl⟩ := n
        exact e (.name (Shake.turn (G := setting ρ (marked W₀ lab σ)) τ p)) id rfl ((id_map _).trans (Identity.Swung.name_move use τ p s))
      · exact e y id (rel_move S y _ fun p e => n ⟨p, e⟩) ((id_map _).trans (Identity.Swung.host_move use τ h y (fun p e => n ⟨p, e⟩) s))
    · simp only [nested, rel_want, Identity.Swung.up', Common.via_map, Roster.Core.Sim.lawWith_map, fixed_map, PMF.map_comp, Option.getD_some, seeds]
      split_ifs
      · rw [Common.via_pure, fixed_pure, PMF.pure_map]; exact PMF.pure_map ..
      · rw [Option.elim_some, Identity.Swung.law_called', PMF.map_comp, hashes_ren, fixed_hashes]; rfl
  · rcases y with (z | y) | ⟨j, y, rnd⟩ <;> simp only [Identity.Swung.up', Common.via_map, fixed_map] at hr <;>
      obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr <;> rfl
theorem _root_.Rime.Shake.Identity.Swung.val_swing (h : Swing.Pair (G := setting ρ (marked W₀ lab σ)) τ (fun c => (reading (code w) c).via (ren (code w) τ)) (reading (code w)))
    (h' : Identity.Swung.Pairs (code w) τ)
    (p : Prog _ (Shake.Mid ρ (marked W₀ lab σ) σ (code w).L) (Output ρ (marked W₀ lab σ))) (s) :
    val (nested (Sim.bare (Identity.Swung.down' use g)) (relHost S)) (fun f u => fixed g (ends (code w) use i f u.2) true) p
      ((seeds (W₀ := W₀) xi, some τ), moveAll τ s) ≤
    val (fun y s => fixed g ((Identity.Swung.up' S use y s).via (ren (code w) τ))) (fun f s => fixed g ((ends (code w) use i f s.2).via (ren (code w) τ)) true)
      p (xi, s) := by
  refine (simulates _ _ _ _ _ _ _ _ _ p).1 (fun u s => s.1 = xi ∧ u = ((seeds (W₀ := W₀) xi, some τ), moveAll τ s.2)) ?_ ?_ _ _ ⟨rfl, rfl⟩
  · rintro f _ s ⟨_, rfl⟩
    exact (congrArg (fixed g · true) (ends_move use τ h i f s.2)).le
  · rintro y _ ⟨_, s⟩ F F' ⟨rfl, rfl⟩ le
    obtain ⟨a, b⟩ := Identity.Swung.step_swing S use g _ τ h' y s
    rw [a, avg_map]
    exact avg_le_avg fun r hr => le _ _ _ ⟨b r hr, rfl⟩
theorem _root_.Rime.Shake.Identity.Swung.val_dead (p : Prog _ (Shake.Mid ρ (marked W₀ lab σ) σ (code w).L) (Output ρ (marked W₀ lab σ))) (k) (s : All ρ (marked W₀ lab σ))
    (d : Dead s.2.2.2.2) : val (nested (Sim.bare (Identity.Swung.down' use g)) (relHost S)) (fun f u => fixed g (ends (code w) use i f u.2) true) p
      ((k, none), s) = 0 := by
  refine val_zero _ (D := fun u => u.1.2 = none ∧ Dead u.2.2.2.2.2) (fun f u d => ?_) (fun y u d r hr => ?_) p _ ⟨rfl, d⟩
  · rw [ends_dead use i f u.2 d.2, fixed_pure]; simp
  · obtain ⟨⟨k, _⟩, s⟩ := u
    obtain ⟨rfl, d⟩ := d
    rcases y with (z | y) | ⟨j, y, rnd⟩
    · simp only [nested, rel_hash, Roster.Core.Sim.lawWith_map, Identity.Swung.law_called', PMF.map_comp] at hr
      obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨rfl, d⟩
    · by_cases n : ∃ p, y = .name p
      · obtain ⟨p, rfl⟩ := n
        obtain ⟨a, b, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        obtain rfl := (PMF.mem_support_pure_iff ..).1 b; exact ⟨rfl, d⟩
      · rw [nested, rel_move S y _ fun p e => n ⟨p, e⟩] at hr
        obtain ⟨a, b, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        obtain ⟨c, e, b⟩ := (PMF.mem_support_bind_iff ..).1 b
        obtain rfl := (PMF.mem_support_pure_iff ..).1 b
        exact ⟨rfl, leaves_fixed g (Identity.Swung.host_dead use y (fun p e => n ⟨p, e⟩) s d) c e⟩
    · simp only [nested, rel_want, Roster.Core.Sim.lawWith_map, PMF.map_comp] at hr
      obtain ⟨a, b, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      cases e : k j with
      | none => rw [e] at b; obtain rfl := (PMF.mem_support_pure_iff ..).1 b; exact ⟨rfl, d⟩
      | some x =>
        rw [e, Option.elim_some, Identity.Swung.law_called'] at b
        obtain ⟨c, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 b; exact ⟨rfl, d⟩
theorem _root_.Rime.Shake.Identity.Swung.val_relabel' (sh : Shows w.vk lab) {kv : Key → VK} (hk : ∀ x, fixed (fun z => g (.inl z)) (S.key x) = .pure (kv x)) (fin) (X) (xi : Fin ρ.n → Option Key) (t) :
    val (Identity.Swung.down' use g) fin ((relabel (code w) S).run X fun j => (xi j).map lab) t =
    val (nested (Sim.bare (Identity.Swung.down' use g)) (relHost S)) (fun f u => fin f u.2) (X fun j => (xi j).map kv)
      ((xi, carrier (fun j => (xi j).map kv) fun j => (xi j).map lab), t) := by
  have e : (fun j => ((xi j).map lab).map (seedOf (code w).w.vk)) = xi := funext fun j => by
    cases xi j; exacts [rfl, congrArg some (sh _)]
  have f : lawWith (Sim.bare (Identity.Swung.down' use g)) ((relabel (code w) S).first fun j => (xi j).map lab) t =
      .pure ((fun j => (xi j).map kv, xi, carrier (fun j => (xi j).map kv) fun j => (xi j).map lab), t) := by
    refine (Roster.Core.Sim.lawWith_map ..).trans ?_
    rw [Identity.Swung.law_called', e, fixed_each _ _ _ (fun j => (xi j).map kv) fun j => ?_, PMF.pure_map, PMF.pure_map]; · rfl
    cases xi j
    · rfl
    · rw [Option.elim_some, fixed_map, hk, PMF.pure_map]; rfl
  refine (val_aside _ _ fin _ t).trans ((val_bind ..).trans ?_)
  rw [f, avg_pure]
  exact (val_serve _ (relHost S) (relabel (code w) S).last fin _ _ t).trans (congrArg (val _ · _ _) (funext₂ fun f u => val_ret ..))
omit g
def _root_.Rime.Shake.Identity.Swung.lowStep : (y : Hash ⊕ Move ρ (marked W₀ lab σ)) → All ρ (marked W₀ lab σ) →
    Prog Ground (GroundAns (code w)) (Two (Ans (code w).L) Move.Reply y × All ρ (marked W₀ lab σ))
  | .inl z, s => (·, s) <$> call (Sum.inl z) | .inr y, s => Identity.Swung.flat (code w) use y s
theorem _root_.Rime.Shake.Identity.Swung.low_eq (Y) : (Identity.lowProbe (code w) use i).chance Y = (lazy (groundLaw (code w)) (play ((fun xi : Fin ρ.n → Key =>
    (Swing.shown fun j => lab (xi j), begun' fun j => lab (xi j))) <$> sample (unif _)) (Identity.Swung.lowStep use) (ends (code w) use i) Y) (fun _ => none) true).toReal :=
  (chance_on ..).trans (congrArg (fun p => (lazy (groundLaw (code w)) p (fun _ => none) true).toReal) (play_congr rfl
    (funext₂ fun | .inl _, _ => rfl | .inr y, s => moving_flat _ use y s) (funext₂ (found_ends use i)) Y))
variable (X : Keys ρ (marked W₀ lab σ) → Prog _ (Shake.Mid ρ (marked W₀ lab σ) σ (code w).L) (Output ρ (marked W₀ lab σ)))
def _root_.Rime.Shake.Identity.Swung.rest' (a : (Fin ρ.n → Key) × (Fin ρ.n → VK)) : Prog Ground (GroundAns (code w)) Bool :=
  (X (Swing.shown a.2)).serve (Identity.Swung.up' S use) (a.1, begun' a.2) >>= fun r => ends (code w) use i r.1 r.2.2
theorem _root_.Rime.Shake.Identity.Swung.probe_eq : (Identity.probe (code w) S use i false).chance X = (lazy (groundLaw (code w)) (pre' S >>= Identity.Swung.rest' S use i X) (fun _ => none) true).toReal := by
  refine (chance_on ..).trans (congrArg (fun p => (lazy (groundLaw (code w)) p (fun _ => none) true).toReal) ?_)
  refine (play_congr (f' := (fun a => (Swing.shown a.2, a.1, begun' a.2)) <$> pre' S) (h' := Identity.Swung.up' S use)
    (l' := fun f s => ends (code w) use i f s.2) ?_ ?_ (funext₂ fun f s => found_ends use i f s.2) X).trans (bind_map_left ..)
  · rw [pre', _root_.map_bind]
    refine congrArg _ (funext fun xi => Eq.trans ?_ (Functor.map_map ..).symm)
    exact bind_pure_comp (fun vks => (Swing.shown vks, xi, begun' vks)) _
  · funext y s
    rcases y with (_ | y) | ⟨_, _, _⟩
    exacts [rfl, congrArg (Functor.map fun r => (r.1, s.1, r.2)) (moving_flat _ use y s.2), congrArg (Functor.map (·, s)) (Identity.Swung.want_old S s.1 ..)]
theorem _root_.Rime.Shake.Identity.Swung.after (so : (code w).Sound) (hw : Wired w) (sh : Shows w.vk lab) (n : ρ.n ≤ 5) (g : (z : Ground) → GroundAns (code w) z) {kv : Key → VK}
    (hk : ∀ x, fixed (fun z => g (.inl z)) (S.key x) = .pure (kv x)) (xi : Fin ρ.n → Key) (vks : Fin ρ.n → VK)
    (e : ∀ j ∉ W₀.C, vks j = kv (xi j)) :
    val (Identity.Swung.down' use g) (fun f s => fixed g (ends (code w) use i f s) true) ((relabel (code w) S).run X (Swing.shown fun j => lab (xi j)))
      (begun' fun j => lab (xi j)) ≤
    fixed g ((Identity.Swung.rest' S use i X (xi, vks)).via (ren (code w) (carried (W₀ := W₀) (lab := lab) (σ := σ) (xi, vks)))) true := by
  have s₁ := shown_eq (W₀ := W₀) (lab := lab) (σ := σ) xi lab (fun j => lab (xi j)) fun _ _ => rfl
  have s₂ := shown_eq (W₀ := W₀) (lab := lab) (σ := σ) xi kv vks e
  rw [Identity.Swung.rest', Common.via_bind, Common.via_serve, carried, s₁, s₂, Identity.Swung.val_relabel' S use g sh hk]
  cases u : carrier (fun j => (seeds (W₀ := W₀) xi j).map kv) fun j => (seeds (W₀ := W₀) xi j).map lab with
  | none => exact (Identity.Swung.val_dead S use i g _ _ (begun' fun j => lab (xi j)) ⟨rfl, rfl, rfl⟩).trans_le zero_le
  | some π =>
    have v : ∀ j, ((seeds (W₀ := W₀) xi j).map kv).map π = (seeds (W₀ := W₀) xi j).map lab := carrier_spec u
    have t : moveAll π (begun' (W₀ := W₀) (lab := lab) (σ := σ) vks) = begun' fun j => lab (xi j) := by
      have : (fun j => (Swing.shown (W₀ := W₀) (lab := lab) (σ := σ) vks j).map π) =
          Swing.shown (W₀ := W₀) (lab := lab) (σ := σ) fun j => lab (xi j) := by
        rw [s₁, s₂]; exact funext v
      exact congrArg (fun vk => (_, (), (), none, (⟨0, vk, none, [], [], [], _, []⟩ : Rime.State _), _)) this
    rw [← t]
    exact (Identity.Swung.val_swing S use i g xi π (pair π so hw n) (pair_at so hw n π) _ _).trans_eq
      (fixed_run g (fun y s => (Identity.Swung.up' S use y s).via (ren (code w) π)) (fun f s => (ends (code w) use i f s.2).via (ren (code w) π)) _ _).symm
end Swung
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Shake.Identity.Swung
open Rime.Shake.Swing (pre' calls_pre' movePoint ans_move move_inj moving_move move_off law_move ends shown begun' fixed_hashes)
open Common.Hop (fixed_bind fixed_map fixed_pure avg_map bind_true)
open Shared.Games.Roster.Core.Sim (avg_mono)
open Rime.Model.Sim (lazy_mono)
theorem _root_.Rime.Shake.Identity.swings : Identity.Plan.Swings := fun ρ hρ W₀ VK σ lab w S c hw ok use i X => by
  have so : (code w).Sound := Whole.sounds.2 ρ hρ _ w hw.1 hw.2.2
  have n : ρ.n ≤ 5 := (by decide +kernel : ∀ ρ ∈ allowed, ρ.n ≤ 5) ρ hρ
  have ren' := Shake.rename _ _ _ _ (groundLaw (code w)) (Swing.moving (code w)) (pre' S) (Identity.Swung.rest' S use i X)
    (fun a => movePoint (code w) (Swing.carried (W₀ := W₀) (lab := lab) (σ := σ) a))
    (fun a z => cast (ans_move (code w) _ z)) (calls_pre' S hρ hw ok.short) (fun a => move_inj _ _ hw.1)
    (fun a => moving_move _ _ hw.1) (fun a z h => ⟨move_off _ _ h, fun v => (cast_eq_iff_heq).2 (eqRec_heq ..).symm⟩)
    fun a => law_move _ _
  rw [rekey_run S hw.1.vk, Identity.Swung.low_eq, Identity.Swung.probe_eq, ← ren']
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono _ fun g => ?_)
  choose kv hk using fun xi => Sim.Drawless.pure (fun z => g (.inl z)) (ok.plain.1 xi)
  refine (Sim.fixed_play (H := Identity.Swung.down' use g) (L := fun f s => fixed g (ends (code w) use i f s) true)
    (F := (unif (Fin ρ.n → Key)).map fun xi => (Swing.shown fun j => lab (xi j), begun' fun j => lab (xi j))) rfl
    (fun | .inl _, _ => rfl | .inr _, _ => rfl) fun _ _ => rfl).trans_le ?_
  have e : fixed g (pre' S) = (unif (Fin ρ.n → Key)).map fun xi => (xi, fun j => if j ∈ W₀.C then lab 0 else kv (xi j)) := by
    refine congrArg (PMF.bind _) (funext fun xi => (fixed_map ..).trans ?_)
    rw [fixed_hashes, fixed_each _ _ _ (fun j => if j ∈ W₀.C then lab 0 else kv (xi j)) fun j => ?_, PMF.pure_map]; · rfl
    split_ifs; exacts [rfl, hk _]
  rw [fixed_bind, bind_true, e, avg_map, avg_map]
  exact avg_mono fun xi => Identity.Swung.after S use i X so hw ok.shows n g hk xi _ fun _ c => if_neg c
end Ident
end Shake
end Model
end Rime
