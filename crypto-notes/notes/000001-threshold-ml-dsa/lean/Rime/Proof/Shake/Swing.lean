import Rime.Proof.HashBytes.Read
import Rime.Proof.Shake.ForgeGames
import Rime.Proof.Shake.SwingSim
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake.Swing
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen
open Common.Hop (fixed_bind fixed_map fixed_pure avg_map avg_le_avg val_ret bind_true fixed_run chance_on calls_add calls_each calls_via)
open Shared.Games.Roster.Core.Sim (avg_mono)
open Rime.Model.Sim (nested lazy_mono)
open scoped ENNReal
variable {ρ : Row} {σ α VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} {w : Encoding.Wire (setting ρ (marked W₀ lab σ))}
variable (S : Coded (code w).L VK σ)
def pre' : Prog Ground (GroundAns (code w)) ((Fin ρ.n → Key) × (Fin ρ.n → VK)) := do
  let xi ← sample (unif (Fin ρ.n → Key))
  (xi, ·) <$> hashes (code w) (each ρ.n fun j => if j ∈ W₀.C then pure (lab 0) else S.key (xi j))
def shown (vks : Fin ρ.n → VK) : Model.Keys ρ (marked W₀ lab σ) := (Shell.begin (T := signer ρ (marked W₀ lab σ)) fun j => vks j.1).1
def begun' (vks : Fin ρ.n → VK) : All ρ (marked W₀ lab σ) :=
  (⟨0, fun _ => none, fun _ => none, fun _ => none⟩, (), (), none, (Shell.begin (T := signer ρ (marked W₀ lab σ)) fun j => vks j.1).2)
theorem shown_eq (xi : Fin ρ.n → Key) (u : Key → VK) (vks : Fin ρ.n → VK) (h : ∀ j ∉ W₀.C, vks j = u (xi j)) :
    shown (W₀ := W₀) (lab := lab) (σ := σ) vks = fun j => (seeds (W₀ := W₀) xi j).map u := funext fun j => by
  by_cases c : j ∈ W₀.C
  · rw [seeds, if_pos c]; exact dif_neg (not_not.2 c)
  · rw [seeds, if_neg c]; exact (dif_pos c).trans (congrArg some (h j c))
theorem calls_pre' (hρ : ρ ∈ allowed) (hw : Wired w) (short : ∀ xi, Law.Calls long (S.key xi) 0) :
    Law.Calls (moving (code w)) (pre' S) 0 := by
  have n : 0 < ρ.n := (by decide +kernel : ∀ ρ ∈ allowed, 0 < ρ.n) ρ hρ
  have key (xi) : Law.Calls (isDescribed (w := w)) (S.key xi) 0 := calls_fewer (fun z h => by
    rcases z with y | y
    · cases h
    · have := described_long (C := code w) hw.1 n (of_decide_eq_true h)
      exact decide_eq_true (by omega)) (short xi)
  have up {β : Type} (p : Code (code w).L β) (h : Law.Calls (isDescribed (w := w)) p 0) : Law.Calls (moving (code w)) (hashes (code w) p) 0 := by
    induction p with
    | ret _ => trivial
    | draw q k ih => exact fun b hb => ih b (h b hb)
    | ask z k ih => exact ⟨by cases z <;> exact h.1, fun r => by
      have := ih r (by simpa using h.2 r); cases z <;> exact (Nat.zero_sub _).symm ▸ this⟩
  refine calls_add (m := 0) (n := 0) (fun _ _ => trivial) fun xi => calls_add (m := 0) (n := 0) (up _ (calls_each (n := 0) fun j => ?_))
    fun _ => trivial
  split_ifs
  exacts [trivial, key _]
variable (use : Bool) (i : HonestParty (setting ρ (marked W₀ lab σ)))
theorem play_congr {I Q α Z s : Type} {R : Q → Type} {V : Z → Type} {f f' : Prog Z V (I × s)} {h h' : (x : Q) → s → Prog Z V (R x × s)}
    {l l' : α → s → Prog Z V Bool} (a : f = f') (b : h = h') (c : l = l') (A) : play f h l A = play f' h' l' A := by rw [a, b, c]
def lowStep : (y : Hash ⊕ Model.Move ρ (marked W₀ lab σ)) → All ρ (marked W₀ lab σ) →
    Prog Ground (GroundAns (code w)) (Two (Ans (code w).L) Model.Move.Reply y × All ρ (marked W₀ lab σ))
  | .inl z, s => (·, s) <$> call (Sum.inl z) | .inr y, s => flat (code w) use y s
theorem low_eq (Y) : (lowProbe (code w) use i).chance Y = (lazy (groundLaw (code w)) (play ((fun xi : Fin ρ.n → Key =>
    (shown fun j => lab (xi j), begun' fun j => lab (xi j))) <$> sample (unif _)) (lowStep use) (ends (code w) use i) Y) (fun _ => none) true).toReal :=
  (chance_on ..).trans (congrArg (fun p => (lazy (groundLaw (code w)) p (fun _ => none) true).toReal) (play_congr rfl
    (funext₂ fun | .inl _, _ => rfl | .inr y, s => chain_flat use y s) (funext₂ (found_ends use i)) Y))
variable (X : Model.Keys ρ (marked W₀ lab σ) → Prog _ (Mid ρ (marked W₀ lab σ) σ (code w).L) (Model.Output ρ (marked W₀ lab σ)))
def rest' (a : (Fin ρ.n → Key) × (Fin ρ.n → VK)) : Prog Ground (GroundAns (code w)) Bool :=
  (X (shown a.2)).serve (up' S use) (a.1, begun' a.2) >>= fun r => ends (code w) use i r.1 r.2.2
theorem probe_eq : (probe (code w) S use i).chance X = (lazy (groundLaw (code w)) (pre' S >>= rest' S use i X) (fun _ => none) true).toReal := by
  refine (chance_on ..).trans (congrArg (fun p => (lazy (groundLaw (code w)) p (fun _ => none) true).toReal) ?_)
  refine (play_congr (f' := (fun a => (shown a.2, a.1, begun' a.2)) <$> pre' S) (h' := up' S use)
    (l' := fun f s => ends (code w) use i f s.2) ?_ ?_ (funext₂ fun f s => found_ends use i f s.2) X).trans (bind_map_left ..)
  · rw [pre', _root_.map_bind]
    refine congrArg _ (funext fun xi => Eq.trans ?_ (Functor.map_map ..).symm)
    exact bind_pure_comp (fun vks => (shown vks, xi, begun' vks)) _
  · funext y s
    rcases y with (_ | y) | ⟨_, _, _⟩
    exacts [rfl, congrArg (Functor.map fun r => (r.1, s.1, r.2)) (chain_flat use y s.2), rfl]
def carried (a : (Fin ρ.n → Key) × (Fin ρ.n → VK)) : Equiv.Perm VK :=
  (carrier (shown (W₀ := W₀) (lab := lab) (σ := σ) a.2) fun j => (seeds (W₀ := W₀) a.1 j).map lab).getD 1
theorem after (so : (code w).Sound) (hw : Wired w) (sh : Shows w.vk lab) (n : ρ.n ≤ 5) (g : (z : Ground) → GroundAns (code w) z) {kv : Key → VK}
    (hk : ∀ x, fixed (fun z => g (.inl z)) (S.key x) = .pure (kv x)) (xi : Fin ρ.n → Key) (vks : Fin ρ.n → VK)
    (e : ∀ j ∉ W₀.C, vks j = kv (xi j)) :
    val (down' use g) (fun f s => fixed g (ends (code w) use i f s) true) ((relabel (code w) S).run X (shown fun j => lab (xi j)))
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
      have : (fun j => (shown (W₀ := W₀) (lab := lab) (σ := σ) vks j).map π) =
          shown (W₀ := W₀) (lab := lab) (σ := σ) fun j => lab (xi j) := by
        rw [s₁, s₂]; exact funext v
      exact congrArg (fun vk => (_, (), (), none, (⟨0, vk, none, [], [], [], _, []⟩ : Rime.State _), _)) this
    rw [← t]
    exact (val_swing S use i g xi π (pair π so hw n) _ _).trans_eq
      (fixed_run g (fun y s => (up' S use y s).via (ren (code w) π)) (fun f s => (ends (code w) use i f s.2).via (ren (code w) π)) _ _).symm
end Rime.Shake.Swing
namespace Rime.Shake
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Shake.Swing
open Common.Hop (fixed_bind fixed_map fixed_pure avg_map bind_true)
open Shared.Games.Roster.Core.Sim (avg_mono)
open Rime.Model.Sim (lazy_mono)
theorem swings : Plan.Swings := fun ρ hρ W₀ VK σ lab w S c hw ok use i X => by
  have so : (code w).Sound := Whole.sounds.2 ρ hρ _ w hw.1 hw.2.2
  have n : ρ.n ≤ 5 := (by decide +kernel : ∀ ρ ∈ allowed, ρ.n ≤ 5) ρ hρ
  have ren' := rename _ _ _ _ (groundLaw (code w)) (moving (code w)) (pre' S) (rest' S use i X)
    (fun a => movePoint (code w) (carried (W₀ := W₀) (lab := lab) (σ := σ) a))
    (fun a z => cast (ans_move (code w) _ z)) (calls_pre' S hρ hw ok.short) (fun a => move_inj _ _ hw.1)
    (fun a => moving_move _ _ hw.1) (fun a z h => ⟨move_off _ _ h, fun v => (cast_eq_iff_heq).2 (eqRec_heq ..).symm⟩)
    fun a => law_move _ _
  rw [rekey_run S hw.1.vk, low_eq, probe_eq, ← ren']
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono _ fun g => ?_)
  choose kv hk using fun xi => Sim.Drawless.pure (fun z => g (.inl z)) (ok.plain.1 xi)
  refine (Sim.fixed_play (H := down' use g) (L := fun f s => fixed g (ends (code w) use i f s) true)
    (F := (unif (Fin ρ.n → Key)).map fun xi => (shown fun j => lab (xi j), begun' fun j => lab (xi j))) rfl
    (fun | .inl _, _ => rfl | .inr _, _ => rfl) fun _ _ => rfl).trans_le ?_
  have e : fixed g (pre' S) = (unif (Fin ρ.n → Key)).map fun xi => (xi, fun j => if j ∈ W₀.C then lab 0 else kv (xi j)) := by
    refine congrArg (PMF.bind _) (funext fun xi => (fixed_map ..).trans ?_)
    rw [fixed_hashes, fixed_each _ _ _ (fun j => if j ∈ W₀.C then lab 0 else kv (xi j)) fun j => ?_, PMF.pure_map]; · rfl
    split_ifs; exacts [rfl, hk _]
  rw [fixed_bind, bind_true, e, avg_map, avg_map]
  exact avg_mono fun xi => after S use i X so hw ok.shows n g hk xi _ fun _ c => if_neg c
end Rime.Shake
