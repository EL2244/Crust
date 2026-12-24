import MoulinMajority.Proof.RealYKept
import MoulinMajority.WithoutKeyFile.Proof.Combined.Plan
import MoulinMajority.WithoutKeyFile.Proof.Combined.UnionLast
open Common.Hop MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch MoulinMajority.WithoutKeyFile.ByteMove
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes
open Classical Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.ByteMove.YKept
open Common (Game)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α β γ : Type} (k : Kit G)

theorem on_union₃ {I Q Z σ : Type} {R : Q → Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z))
    (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) {l l₁ l₂ l₃ : α → σ → Prog Z V Bool}
    (u : ∀ g a s, fixed g (l a s) true ≤ fixed g (l₁ a s) true + (fixed g (l₂ a s) true + fixed g (l₃ a s) true))
    (A : I → Prog Q R α) : (Game.on ν f h l).chance A ≤
      (Game.on ν f h l₁).chance A + (Game.on ν f h l₂).chance A + (Game.on ν f h l₃).chance A := by
  have e (l : α → σ → Prog Z V Bool) (g) : fixed g (play f h l A) true =
      avg (fixed g (f >>= fun y => (A y.1).serve h y.2)) fun r => fixed g (l r.1 r.2) true := by
    rw [← bind_true, ← fixed_bind]; exact congrArg (fixed g · true) (Law.bind_assoc ..).symm
  have b (g) : fixed g (play f h l A) true ≤
      fixed g (play f h l₁ A) true + (fixed g (play f h l₂ A) true + fixed g (play f h l₃ A) true) := by
    rw [e, e, e, e, ← Key.avg_add, ← Key.avg_add]; exact avg_le_avg fun r _ => u g r.1 r.2
  have n (p : Prog Z V Bool) := PMF.apply_ne_top (lazy ν p fun _ => none) true
  rw [chance_on, chance_on, chance_on, chance_on, add_assoc, ← ENNReal.toReal_add (n _) (n _),
    ← ENNReal.toReal_add (n _) (ENNReal.add_ne_top.2 ⟨n _, n _⟩)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨n _, ENNReal.add_ne_top.2 ⟨n _, n _⟩⟩) ?_
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  have c (g : (z : Z) → V z) : cover (fun _ => none) g = g := rfl
  simp only [← avg_true, lazy_eq_integral, c] at b ⊢
  refine (MeasureTheory.lintegral_mono b).trans (le_of_eq ?_)
  rw [MeasureTheory.lintegral_add_left (measurable_fixed _ indB), MeasureTheory.lintegral_add_left (measurable_fixed _ indB)]

abbrev Floor (G : Setup) := GameState G × HiddenStore G × Linking.Log
def hostV (x : Vault G) (σ : Floor G) : Mc (x.Reply × Floor G) := (x.answer false).serve (Linking.low k) σ
def ending (last : β → State G → X Bool) (e : γ → Prog (Vault G) Vault.Reply β) (c : γ) (σ : Floor G) : Mc Bool :=
  (e c).serve (hostV k) σ >>= fun r => (Log.verdict · r.2.2) <$> onOra (last r.1 r.2.1.2)
theorem shut_run (last : β → State G → X Bool) (D : Linking.Above G γ) (e : γ → Prog (Vault G) Vault.Reply β) :
    (shut k).chance (((vault false _ β).comp (core last)).run fun pk => D pk >>= e) =
      (Game.on (laws Ora.law Cell.law) (second (begin k) >>= fun y => pure (y.1, GameState.init, y.2)) (hostV k)
        (ending k last e)).chance D := by
  rw [composes, funext (vault_run false _), shut_eq, chance_via, chance_on, chance_on]
  congr 3
  unfold play
  congr 1; funext y
  exact (congrArg (· >>= _) (serve_bind' ..)).trans (Law.bind_assoc ..)

def wired' (B : ByteAdversary G α) : Linking.Above G (α × Wires G) := fun pk => (B pk).serve (Wires.answer k) { pk := pk }
def tiedV (r : α × Wires G) : Prog (Vault G) Vault.Reply Bool := .ask .look fun y => .ret (decide (¬ Matches r.2 y.2))
def probedV (r : α × Wires G) : Prog (Vault G) Vault.Reply (α × Bool) :=
  .ask .look fun y => (fun b => (r.1, b || decide (¬ Matches r.2 y.2))) <$> probeV r.2
theorem tied_run (B : ByteAdversary G α) : (wireTied k α).run B = fun pk => wired' k B pk >>= tiedV := by
  funext pk
  refine Eq.trans (congrArg (aside _) ?_) (aside_via _ _)
  rw [Hop.via_bind, wired', Hop.via_serve]; rfl
theorem probed_run (last : α → State G → X Bool) (B : ByteAdversary G α) : (probedOf k last).run B =
    ((vault false _ (α × Bool)).comp (core fun o s => (o.2 || ·) <$> last o.1 s)).run fun pk => wired' k B pk >>= probedV := by
  rw [probedOf, composes]
  congr 1; funext pk
  refine Eq.trans (congrArg (aside _) ?_) (aside_via _ _)
  rw [Hop.via_bind, wired', Hop.via_serve]
  refine congrArg (Prog.bind _) (funext fun (r : α × Wires G) => congrArg (Prog.ask _) (funext fun y => ?_))
  rw [probe_via]; exact (Hop.via_map ..).symm

theorem look_eq (σ : Floor G) : ∃ y, hostV k .look σ = pure (y, σ) := ⟨_, rfl⟩
def part (σ : Floor G) := (σ.1, σ.2.2, σ.2.1.cts)
def Echo : Vault G → Prop | .sec (.tag ..) _ | .sec (.check ..) _ => True | _ => False
theorem echo_keeps (g : Fix') (x : Vault G) (σ : Floor G) (h : Echo x) : At g (fun r => part r.2 = part σ) (hostV k x σ) := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | ⟨x, f⟩ <;> try exact h.elim
  cases x <;> try exact h.elim
  all_goals
    rw [hostV, Vault.answer, safely, serve_one]
    unfold Linking.low
    refine at_map (at_cell g ?_)
    unfold noted
    refine at_map ?_
    dsimp only [Linking.plain, HiddenStore.answer]
  · exact at_map (at_any fun _ => rfl)
  · split_ifs
    exacts [at_pure rfl, at_map (at_any fun _ => rfl)]
theorem probe_only (w : Wires G) : Only Echo (probeV w) :=
  only_bind (fun _ => trivial) fun _ => only_map _ (only_mapM fun _ =>
    only_bind ⟨trivial, fun _ => trivial⟩ fun _ => only_map _ ⟨trivial, fun _ => trivial⟩)

theorem ending_le (last : α → State G → X Bool) (g : Fix') (r : α × Wires G) (σ : Floor G) :
    fixed g (ending k (fun o s => (o.2 || ·) <$> last o.1 s) probedV r σ) true ≤
      fixed g (ending k last (fun r => pure r.1) r σ) true + (fixed g (ending k lastB (fun r => probeV r.2) r σ) true +
        fixed g (ending k lastB tiedV r σ) true) := by
  obtain ⟨y, e⟩ := look_eq k σ
  let m := decide (¬ Matches r.2 y.2)
  let P := fixed g ((probeV r.2).serve (hostV k) σ)
  let L (z : State G) := fixed g (onOra (last r.1 z))
  have e0 : fixed g (ending k (fun o s => (o.2 || ·) <$> last o.1 s) probedV r σ) true =
      avg P fun p => avg (L p.2.1.2) fun c => indB (Log.verdict (p.1 || m || c) p.2.2) := by
    have : (probedV r).serve (hostV k) σ = (fun p => ((r.1, p.1 || m), p.2)) <$> (probeV r.2).serve (hostV k) σ := by
      show hostV k .look σ >>= _ = _
      rw [e]; exact Mch.serve_map ..
    rw [ending, this, fixed_bind, bind_true, fixed_map, avg_map]
    refine congrArg _ (funext fun p => ?_)
    show fixed g (_ <$> onOra (_ <$> last r.1 p.2.1.2)) true = _
    rw [onOra, Hop.via_map, Functor.map_map, fixed_map, map_true]; rfl
  have e1 : fixed g (ending k last (fun r => pure r.1) r σ) true = avg (L σ.1.2) fun c => indB (Log.verdict c σ.2) := by
    show fixed g (_ <$> onOra (last r.1 σ.1.2)) true = _
    rw [fixed_map, map_true]
  have e2 : fixed g (ending k lastB (fun r => probeV r.2) r σ) true = avg P fun p => indB (Log.verdict p.1 p.2.2) := by
    rw [ending, fixed_bind, bind_true]
    exact congrArg _ (funext fun p => (avg_true _).symm.trans (avg_pure ..))
  have e3 : fixed g (ending k lastB tiedV r σ) true = indB (Log.verdict m σ.2) := by
    have : (tiedV r).serve (hostV k) σ = pure (m, σ) := by
      show hostV k .look σ >>= _ = _
      rw [e]; rfl
    rw [ending, this]
    exact (avg_true _).symm.trans (avg_pure ..)
  rw [e0, e1, e2, e3, ← avg_const P (avg (L σ.1.2) _), ← avg_const P (indB _), ← Key.avg_add, ← Key.avg_add]
  refine avg_le_avg fun p hp => ?_
  have same := at_only part (echo_keeps k g) (probe_only r.2) σ p hp
  simp only [part, Prod.mk.injEq] at same
  rw [same.1, ← avg_const (L σ.1.2) (indB _ + indB _), ← Key.avg_add]
  refine avg_le_avg fun c _ => ?_
  simp only [Log.verdict, same.2.1, same.2.2]
  generalize σ.2.2.bad = b, decide σ.2.1.cts.Nodup = n, p.1 = u
  cases b <;> cases n <;> cases u <;> cases m <;> cases c <;> simp [indB]

theorem union : Union := fun G k α B => by
  refine ⟨fun last => ?_, fun _ _ _ c d => shut_union c d k B⟩
  have w : (wire k α).run B = fun pk => wired' k B pk >>= fun r => pure r.1 := funext (wire_run k B)
  have e₁ : (above k last).run B = ((vault false _ α).comp (core last)).run fun pk => wired' k B pk >>= fun r => pure r.1 := by
    rw [above, composes, w]
  have e₂ : (aboveKeyed k α).run B = ((vault false _ Bool).comp (core lastB)).run fun pk => wired' k B pk >>= fun r => probeV r.2 := by
    rw [aboveKeyed, composes, funext (keyed_run k B)]; rfl
  have e₃ : (aboveTied k α).run B = ((vault false _ Bool).comp (core lastB)).run fun pk => wired' k B pk >>= tiedV := by
    rw [aboveTied, composes, tied_run]
  rw [probed_run, e₁, e₂, e₃, shut_run, shut_run, shut_run, shut_run]
  exact on_union₃ _ _ _ (ending_le k last) _
end MoulinMajority.WithoutKeyFile.OnBytes
