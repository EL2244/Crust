import Rime.Proof.Shake.TurnRename
import Rime.Proof.Shake.TurnSim
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake
open Classical Function Shared.Games Shared.GamesRime Common
open Common.Hop (fixed_bind fixed_map fixed_pure avg_map avg_le_avg val_ret bind_true fixed_run chance_on calls_add calls_each)
open Shared.Games.Roster.Core.Sim (lawWith_map avg_mono)
open Rime.Model.Sim (nested val_aside val_bind val_map val_serve lazy_mono)
open scoped ENNReal
variable {ρ : Row} {σ α VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} {w : Encoding.Wire (setting ρ (marked W₀ lab σ))}
theorem fixed_each {Z β : Type} {V : Z → Type} (g : (z : Z) → V z) : ∀ (n : ℕ) (f : Fin n → Prog Z V β) (v : Fin n → β),
    (∀ i, fixed g (f i) = .pure (v i)) → fixed g (each n f) = .pure v
  | 0, _, v, _ => congrArg PMF.pure (funext fun i => i.elim0)
  | n + 1, f, v, h => by
    rw [each, fixed_bind, h, PMF.pure_bind, fixed_bind, fixed_each g n _ _ fun i => h i.succ, PMF.pure_bind, fixed_pure]
    exact congrArg _ (Fin.cons_self_tail v)
theorem calls_fewer {Z β : Type} {V : Z → Type} {c c' : Z → Bool} (i : ∀ z, c' z → c z) {p : Prog Z V β} (h : Law.Calls c p 0) :
    Law.Calls c' p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask z k ih =>
    have a : c z = false := by have := h.1; revert this; cases c z <;> simp
    have b : c' z = false := by cases e : c' z; exacts [rfl, by rw [i z e] at a; cases a]
    exact ⟨by simp [b], fun r => by simpa [b] using ih r (by simpa [a] using h.2 r)⟩
variable (S : Coded (code w).L VK σ)
def pre : Code (code w).L (Model.Keys ρ (marked W₀ lab σ) × Model.State ρ (marked W₀ lab σ) × (Fin ρ.n → Option Key)) := do
  let y ← opening (code w) S
  let xi ← each ρ.n fun j => if j ∈ W₀.C then pure none else some <$> text (code w) (.h (.identity (y.2.base.seed j)))
  pure (y.1, y.2.base, xi)
def isDescribed : Hash → Bool | .inl _ => false | .inr y => Described (code w) y
theorem calls_host (hw : Wired w) (seed : Key) : Law.Calls (isDescribed (w := w)) (text (code w) (.h (.identity seed))) 0 :=
  ⟨by simp [isDescribed, not_described_h hw.2.2 (.identity seed) nofun nofun], fun _ => trivial⟩
theorem calls_pre (hρ : ρ ∈ allowed) (hw : Wired w) (short : ∀ xi, Law.Calls long (S.key xi) 0) :
    Law.Calls (isDescribed (w := w)) (pre S) 0 := by
  have n : 0 < ρ.n := (by decide +kernel : ∀ ρ ∈ allowed, 0 < ρ.n) ρ hρ
  have key (xi) : Law.Calls (isDescribed (w := w)) (S.key xi) 0 := calls_fewer (fun z h => by
    rcases z with y | y
    · cases h
    · have := described_long (C := code w) hw.1 n (of_decide_eq_true h)
      exact decide_eq_true (by omega)) (short xi)
  refine calls_add (m := 0) (n := 0) (calls_add (m := 0) (n := 0) (fun _ _ => trivial) fun seed => calls_add (m := 0) (n := 0)
    (calls_each (n := 0) fun j => ?_) fun _ => trivial) fun y => calls_add (m := 0) (n := 0) (calls_each (n := 0) fun j => ?_) fun _ => trivial
  · split_ifs
    · trivial
    · exact calls_add (m := 0) (n := 0) (calls_add (m := 0) (n := 0) (calls_host hw _) key) fun _ => trivial
  · split_ifs
    · trivial
    · exact calls_add (m := 0) (n := 0) (calls_host hw _) fun _ => trivial

section
variable (g : (z : Hash) → Ans (code w).L z) (kv : Key → VK)
def xiAt (seed : Fin ρ.n → Key) (j : Fin ρ.n) : Option Key := if j ∈ W₀.C then none else some (hostAt g (seed j))
def begun (seed : Fin ρ.n → Key) (vk : Model.Keys ρ (marked W₀ lab σ)) : Model.State ρ (marked W₀ lab σ) :=
  ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, []⟩
theorem fixed_host (seed : Key) : fixed g (text (code w) (.h (.identity seed))) = .pure (hostAt g seed) := rfl
variable {S kv}
theorem fixed_opening (hk : ∀ xi, fixed g (S.key xi) = .pure (kv xi)) : fixed g (opening (code w) S) = (unif (Fin ρ.n → Key)).map
    fun seed => (fun j => (xiAt g seed j).map kv, ⟨begun seed fun j => (xiAt g seed j).map kv, fun _ => none⟩) := by
  refine congrArg (PMF.bind _) (funext fun seed => (fixed_bind ..).trans ((PMF.pure_bind ..).trans ((fixed_bind ..).trans ?_)))
  rw [fixed_each g _ _ (fun j => (xiAt g seed j).map kv) fun j => ?_, PMF.pure_bind]; · rfl
  unfold xiAt
  split_ifs
  · rfl
  · rw [fixed_map, fixed_bind, fixed_host, PMF.pure_bind, hk, PMF.pure_map]; rfl
theorem fixed_pre (hk : ∀ xi, fixed g (S.key xi) = .pure (kv xi)) : fixed g (pre S) = (unif (Fin ρ.n → Key)).map
    fun seed => (fun j => (xiAt g seed j).map kv, begun seed fun j => (xiAt g seed j).map kv, xiAt g seed) := by
  rw [pre, fixed_bind, fixed_opening g hk, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun seed => (fixed_bind ..).trans ?_)
  rw [fixed_each g _ _ (xiAt g seed) fun j => ?_, PMF.pure_bind]; · rfl
  unfold xiAt
  split_ifs
  · rfl
  · rw [fixed_map, fixed_host, PMF.pure_map]; rfl
theorem fixed_low : fixed g ((setup (W := marked W₀ lab σ)).via (guarded (code w))) = (unif (Fin ρ.n → Key)).map
    fun seed => (fun j => (xiAt g seed j).map lab, begun seed fun j => (xiAt g seed j).map lab) := by
  refine congrArg (PMF.bind _) (funext fun seed => (congrArg (fixed g) (Common.via_bind ..)).trans ((fixed_bind ..).trans
    ((PMF.pure_bind ..).trans ((congrArg (fixed g) (Common.via_bind ..)).trans ((fixed_bind ..).trans ?_)))))
  rw [via_each, fixed_each g _ _ (xiAt g seed) fun j => ?_, PMF.pure_bind]; · rfl
  unfold xiAt
  split_ifs <;> rfl
theorem two_equal {seed : Fin ρ.n → Key} (h : carrier (fun j => (xiAt g seed j).map kv) (fun j => (xiAt g seed j).map lab) = none) :
    ∃ i j, i ≠ j ∧ i ∉ W₀.C ∧ j ∉ W₀.C ∧ (xiAt g seed i).map kv = (xiAt g seed j).map kv := by
  by_contra c
  have one : Injective fun j : {j // j ∉ W₀.C} => kv (hostAt g (seed j)) := fun i j e => by
    by_contra ne
    exact c ⟨i, j, fun u => ne (Subtype.ext u), i.2, j.2, by simp only [xiAt, if_neg i.2, if_neg j.2]; exact congrArg some e⟩
  have two : Injective fun j : {j // j ∉ W₀.C} => lab (hostAt g (seed j)) := fun i j e => one (congrArg kv (lab.injective e))
  obtain ⟨τ, u⟩ := Equiv.Perm.exists_extending_pair _ _ one two
  have v (j) : ((xiAt g seed j).map kv).map τ = (xiAt g seed j).map lab := by
    unfold xiAt
    split_ifs with m
    · rfl
    · exact congrArg some (u ⟨j, m⟩)
  exact nomatch h ▸ carrier_some v
variable (x : Tests) (fin : Model.Output ρ (marked W₀ lab σ) → Model.State ρ (marked W₀ lab σ) → ℝ≥0∞)
theorem val_relabel (sh : Shows w.vk lab) (hk : ∀ xi, fixed g (S.key xi) = .pure (kv xi)) (X) (xi : Fin ρ.n → Option Key) (t) :
    val (lowHost x g) fin ((relabel (code w) S).run X fun j => (xi j).map lab) t =
    val (nested (Sim.bare (lowHost x g)) (relHost S)) (fun f u => fin f u.2) (X fun j => (xi j).map kv)
      ((xi, carrier (fun j => (xi j).map kv) fun j => (xi j).map lab), t) := by
  have e : (fun j => ((xi j).map lab).map (seedOf (code w).w.vk)) = xi := funext fun j => by
    cases xi j; exacts [rfl, congrArg some (sh _)]
  have f : lawWith (Sim.bare (lowHost x g)) ((relabel (code w) S).first fun j => (xi j).map lab) t =
      .pure ((fun j => (xi j).map kv, xi, carrier (fun j => (xi j).map kv) fun j => (xi j).map lab), t) := by
    refine (Roster.Core.Sim.lawWith_map ..).trans ?_
    rw [law_called, e, fixed_each g _ _ (fun j => (xi j).map kv) fun j => ?_, PMF.pure_map, PMF.pure_map]; · rfl
    cases xi j
    · rfl
    · rw [Option.elim_some, fixed_map, hk, PMF.pure_map]; rfl
  refine (val_aside _ _ fin _ t).trans ((val_bind ..).trans ?_)
  rw [f, avg_pure]
  exact (val_serve _ (relHost S) (relabel (code w) S).last fin _ _ t).trans (congrArg (val _ · _ _) (funext₂ fun f u => val_ret ..))
end

theorem turns : Plan.Turns := fun ρ hρ W₀ VK σ lab w S c hw ok x k least weak X => by
  let τ (a : Model.Keys ρ (marked W₀ lab σ) × Model.State ρ (marked W₀ lab σ) × (Fin ρ.n → Option Key)) : Equiv.Perm VK :=
    (carrier a.1 fun j => (a.2.2 j).map lab).getD 1
  let l (f : Model.Output ρ (marked W₀ lab σ)) (s) := (Model.final k least weak (f, 0) s).via (guarded (code w))
  let rest (a : Model.Keys ρ (marked W₀ lab σ) × Model.State ρ (marked W₀ lab σ) × (Fin ρ.n → Option Key)) :=
    (X a.1).serve (midHost x S) a.2.1 >>= fun r => l r.1 r.2
  let e (a) : Hash → Hash := fun | .inl y => .inl y | .inr y => .inr (moveString (code w) (τ a) y)
  let m (a) : (z : Hash) → Ans (code w).L (e a z) → Ans (code w).L z := fun | .inl _, r => r | .inr _, r => r
  have sw (a) : (fun z => m a z <$> call (e a z)) = swap (code w) (τ a) := funext fun z => by cases z <;> rfl
  have ren := rename _ _ _ _ (law (code w).L) isDescribed (pre S) rest e m (calls_pre S hρ hw ok.short)
    (fun a y y' h => by
      rcases y with y | y <;> rcases y' with y' | y' <;> simp only [e, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢
      exacts [h, moveString_inj hw.1 h])
    (fun a z => by
      rcases z with y | y
      · rfl
      · exact decide_eq_decide.2 (described_move hw.1))
    (fun a z h => by
      rcases z with y | y
      · exact ⟨rfl, fun _ => rfl⟩
      · have u : moveString (code w) (τ a) y = y := moveString_off fun d => h (decide_eq_true d)
        refine ⟨congrArg Sum.inr u, fun v => ?_⟩
        have w' : ∀ (y' : Bytes) (u : y' = y) (v : Ans (code w).L (.inr y')), (show Ans (code w).L (.inr y) from v) =
          (congrArg Sum.inr u : (Sum.inr y' : Hash) = .inr y) ▸ v := by rintro _ rfl _; rfl
        exact w' _ u v)
    (fun a z => by cases z <;> exact PMF.map_id _)
  simp only [sw] at ren
  have : ∀ z, Countable (Ans (code w).L z) := fun | .inl _ => inferInstanceAs (Countable Wide.Stream) | .inr _ => inferInstanceAs (Countable (B _))
  have mid : middle x (code w) S (guarded _) k least weak =
      Game.on (law (code w).L) ((fun y => (y.1, y.2.base)) <$> opening (code w) S) (midHost x S) l := rfl
  rw [mid, rekey_run S hw.1.vk]
  unfold chance Model.game
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((lazy_mono _ (p' := pre S >>= rest) fun g => ?_).trans ?_)
  · choose kv hk using fun xi => Sim.Drawless.pure g (ok.plain.1 xi)
    rw [play, fixed_bind, fixed_bind, fixed_map, fixed_opening g hk, fixed_pre g hk, PMF.map_comp, PMF.bind_map, PMF.bind_map]
    rfl
  rw [← ren]
  refine lazy_mono _ fun g => ?_
  choose kv hk using fun xi => Sim.Drawless.pure g (ok.plain.1 xi)
  refine le_of_le_of_eq ?_ (Sim.fixed_play (H := lowHost x g) (L := fun f s => fixed g ((Model.final k least weak f s).via (guarded (code w))) true)
    (fixed_low g) (fun _ _ => rfl) fun _ _ => rfl).symm
  rw [fixed_bind, bind_true, fixed_pre g hk, avg_map, avg_map]
  refine avg_mono fun seed => ?_
  simp only [comp, rest, Common.via_bind, Common.via_serve]
  refine (fixed_run g _ (fun f s => (l f s).via _) _ _).trans_le ?_
  refine le_of_le_of_eq ?_ ((val_map ..).trans (val_relabel g x _ ok.shows hk X (xiAt g seed) _)).symm
  cases u : carrier (fun j => (xiAt g seed j).map kv) fun j => (xiAt g seed j).map lab with
  | none =>
    obtain ⟨i, j, ne, hi, hj, q⟩ := two_equal g u
    exact (val_none x S g k least weak ne hi hj _ _ (begun seed fun j => (xiAt g seed j).map kv) ⟨rfl, q⟩).trans_le zero_le
  | some π =>
    have v : ∀ j, ((xiAt g seed j).map kv).map π = (xiAt g seed j).map lab := carrier_spec u
    have t : turned (W := marked W₀ lab σ) π (begun seed fun j => (xiAt g seed j).map kv) = begun seed fun j => (xiAt g seed j).map lab :=
      congrArg (begun seed) (funext v)
    simp only [τ, u, Option.getD_some]
    rw [← t]
    exact val_turn x S g (xiAt g seed) π k least weak hw _ (begun seed fun j => (xiAt g seed j).map kv) ⟨nofun, fun _ => rfl⟩
end Rime.Shake
