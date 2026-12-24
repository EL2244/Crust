import Seed.Proof.EpochRealFreshPath
/-! # The adversary of the simulated phase, and its calls -/
noncomputable section
namespace Seed.EpochReal.World
open Classical Finset Common Seed.Keys Seed.KeysSim
open Session.Real (XCall xAnswer)
variable {w : World} (c : Phase.Real.Code w.keys.keys w.Dg) (x : w.Fixed)

def toSim (y : w.Seeds) (𝒜 : w.Adversary) : (sim x).Adversary w.Lb Bool :=
  (·.1.1) <$> (both c x y.1 𝒜).serve (fun u (xs : List w.SeedCall) => match u with
    | .inl z => pure (xAnswer (signing (phaseKeys y.1)) false w.kem y.2 xs z, z :: xs)
    | .inr z => (·, xs) <$> call z) []
theorem toKey_eq (𝒜 : w.Adversary) : toKey c 𝒜 =
    sample (unif w.Seeds) >>= fun y => sample (unif w.Fixed) >>= fun x => Frame.toKey (toSim c x y 𝒜) := rfl
variable (a b : Bool) (o : Timelock.Call w.Lb w.C → Bool)
def simMark : (sim x).Call w.Lb → Bool
  | .keys _ (.round ..) => a | .keys _ (.hashWeigh ..) => b | .seal y => o y | _ => false
def objMark : Phase.Real.KCall w.keys.keys → Bool | .act (.round ..) => a | .hashWeigh .. => b | _ => false
def innerMark : w.Inner → Bool
  | .keys (.act (.round ..)) => a | .keys (.hashWeigh ..) => b | .seal y => o y | _ => false
def outerMark : w.Call → Bool | .round .. => a | .look (.hashWeigh ..) => b | .seal y => o y | _ => false
theorem down_calls (T y L) :
    (KeysOpen.downAt w.Lb w.kem x.1 c x.2 T y L).Calls (simMark x a b o) (innerMark a b o (.keys y)).toNat := by
  unfold KeysOpen.downAt
  split_ifs
  · trivial
  refine Prog.Calls.map (one_mul (innerMark a b o (.keys y)).toNat ▸
    Prog.Calls.via (o := objMark a b) (k := 1) (fun u => ?_) ?_)
  · rw [one_mul]
    rcases u with (_ | _ | _ | _) | (_ | _ | _ | _ | _) | _ | _ <;> first | exact (Prog.Calls.call _).map | trivial
  · rcases y with (_ | _ | _ | _) | _ | _ | _ | _
    case hashStream => rw [Phase.Real.handle]; split; exacts [(Prog.Calls.call _).map, trivial]
    case hashWeigh => rw [Phase.Real.handle]; split; exacts [(Prog.Calls.call _).map, trivial]
    case hash => trivial
    all_goals exact (Prog.Calls.call _).map
theorem sim_calls (y : w.Seeds) {𝒜 : w.Adversary} {n : ℕ} (h : 𝒜.Calls (outerMark a b o) n) :
    (toSim c x y 𝒜).Calls (simMark x a b o) n := by
  let m : w.SeedCall ⊕ (sim x).Call w.Lb → Bool := Sum.elim (fun _ => false) (simMark x a b o)
  have on : ∀ {β : Type} {q : (sim x).Adversary w.Lb β} {k}, q.Calls (simMark x a b o) k → (onSim x q).Calls m k :=
    fun {_ _ k} hq => one_mul k ▸ Prog.Calls.via (k := 1) (fun u => (Prog.Calls.call _).mono (one_mul _).ge) hq
  have i : (inner 𝒜).Calls (innerMark a b o) n := Prog.Calls.map (one_mul n ▸ Prog.Calls.serve (k := 1) (fun u s =>
    (front_calls ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
      (fun _ _ _ _ _ => id) (fun z e hz => ?_) (fun _ => id) u s
        (.inr (.inr ⟨fun _ => rfl, fun _ _ _ => rfl⟩))).mono (one_mul _).ge) h _)
  swap
  · cases z
    case act => exact absurd rfl (hz _)
    all_goals exact e
  have j : (both c x y.1 𝒜).Calls m n := Prog.Calls.map (one_mul n ▸ Prog.Calls.serve (k := 1) (fun u s => ?_) i _)
  · refine Prog.Calls.map (one_mul n ▸ Prog.Calls.serve (k := 1) (fun u s => ?_) j _)
    cases u
    exacts [trivial, ((Prog.Calls.call _).mono (one_mul _).ge).map]
  rw [one_mul]
  obtain ⟨s, L⟩ := s
  cases u with
  | seed z => exact (Prog.Calls.call _).map
  | begin r u t =>
    refine bind_zero (mapM_zero (fun v => Prog.Calls.map (Prog.Calls.map ?_)) _) fun _ =>
      bind_zero (on (.call _)) fun _ => trivial
    exact .ite (.call _) (.call _)
  | keys z =>
    rcases s with _ | ⟨r, T⟩
    · trivial
    refine .bind_le (a := 0) ?_ (fun T => (on (down_calls c x a b o T z L)).map) (by simp)
    unfold pointAt
    split
    exacts [(Prog.Calls.call _).map, trivial]
  | «seal» z => exact (on (.call _)).map
  | sign => trivial
  | secret => trivial
end Seed.EpochReal.World
