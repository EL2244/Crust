import Graupel.Proof.Tamper.SignCounts
import Graupel.Proof.Top.NumGains
open Common.Hop Graupel.Proof
/-! # Graupel after a tampered key generation: the calls of the layers above the ideal signer -/
noncomputable section
namespace Graupel.Tamper
open Classical Finset Function Common Common.Threshold
open Common (Layer Gains Sends)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Whole (Pays Tallied sided costs_add costs_map costs_call costs_via)
open Graupel.Proof.Up (Counts)
open Graupel.Proof.Two.Up.Held (Ask)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {d g e k : ℕ}

theorem steps_silent {c : Below (E := E) T N C ⊕ Cell → Bool} (mark : ∀ y, (c y).toNat ≤ sided (rateBelow d g) e y)
    (l : 16 * d + 112 * g + 312 * e ≤ k) : (silent F T N C).Steps Move.isOracle c (fun _ => True) k :=
  have s := steps_toWide (F := F) mark l
  ⟨fun _ => Law.calls_iff.1 ((Whole.Costs.mono (n := d + (d + (d + 0))) (costs_add (costs_relay _) fun _ => costs_add (costs_relay _)
    fun _ => costs_add (costs_relay _) fun _ => Whole.costs_drawn fun _ => costs_pure) (by omega)).calls mark), s.host, s.last⟩
theorem tallied_toWide : Tallied (toWide F T N C) (isOracle F T N) (onBelow Wide.Call.isOra) (max · 1) 16 112 312 := by
  refine tallied_passing (L := silent F T N C) ⟨profile_toWide, steps_silent F T N C (d := 1) (g := 0) (e := 0) ?_ le_rfl,
    steps_silent F T N C (d := 0) (g := 1) (e := 0) ?_ le_rfl, steps_silent F T N C (d := 0) (g := 0) (e := 1) ?_ le_rfl⟩ (by decide)
    (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => ⟨show 1 ≤ 111 by decide, fun _ => trivial⟩) fun _ _ => ⟨le_rfl, fun _ => trivial⟩
  all_goals rintro (y | y) <;> first | exact le_rfl | exact Nat.zero_le _ | cases y <;> exact le_rfl
theorem tallied : Tallied (control F T N C) (onBelow Wide.Call.isOra) (onBelow Wide.Op.isOra) id 32 128 0 ∧
    Tallied (toHanded F T N C) (onBelow Wide.Op.isOra) (onBelow Ask.isOra) (max · 2) 3 1 128 ∧
    Tallied (toHeld E T N C) (onBelow Ask.isOra) (onBelow Up.Held.Call.isOra) id 3 1 128 ∧
    Tallied (toSign E T N C) (onBelow Up.Held.Call.isOra) ora id 133 1 0 := by
  obtain ⟨a, b, c, d⟩ := layered caps engine (setup E T N C) (rosters E T N C) (links F T N C) 0 Sign.Output Sign.Output given
  refine ⟨tallied_passing a (by decide) ?_ ?_ ?_, tallied_passing b le_rfl ?_ ?_ ?_, tallied_passing c le_rfl ?_ ?_ ?_,
    tallied_passing d le_rfl ?_ ?_ ?_⟩ <;> exact fun _ _ => trivial
theorem counts_toWide : Counts (toWide F T N C) (isOracle F T N) (onBelow Wide.Call.isOra) (max · 1) 16 112 :=
  let t := tallied_toWide F T N C
  ⟨(inferInstance : Nonempty (Holding F T N)).elim fun s => ⟨(none, s)⟩, t.1, t.2.1, t.2.2.1⟩
theorem counts_control : Counts (control F T N C) (onBelow Wide.Call.isOra) (onBelow Wide.Op.isOra) id 32 128 :=
  counts_passing (Wide.counts_control ..) (by decide) (fun _ _ => trivial) fun _ _ => trivial
theorem counts_toHanded : Counts (toHanded F T N C) (onBelow Wide.Op.isOra) (onBelow Ask.isOra) (max · 2) 3 1 :=
  counts_passing (Wide.counts_toHanded ..) le_rfl (fun _ _ => trivial) fun _ _ => trivial
theorem counts_shares : Counts (shares F T N C) (onBelow Wide.Op.isOra) Commit.Call.isOra id 6 1 :=
  counts_late (Wide.counts_shares _ _ _ _ _ (fair _).2) (fun _ _ => trivial) fun _ _ => trivial
variable (E) in
theorem counts_toHeld : Counts (toHeld E T N C) (onBelow Ask.isOra) (onBelow Up.Held.Call.isOra) id 3 1 :=
  counts_passing (Up.Held.counts_held ..) le_rfl (fun _ _ => trivial) fun _ _ => trivial
variable (E) in
theorem counts_toSign : Counts (toSign E T N C) (onBelow Up.Held.Call.isOra) ora id 133 1 :=
  counts_passing (Up.Held.counts_sign ..) le_rfl (fun _ _ => trivial) fun _ _ => trivial
theorem leaves_kept {I Q α I' Q' α' D D' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o no lost} {down : D → D'}
    {move} {P : α → Prop} {P' : α' → Prop} (f : α → L.σ → α') (e : ∀ a s, L.last a s = pure (f a s)) (h : ∀ a s, P a → P' (f a s))
    (u : P' lost) {A} (v : ∀ i, Leaves P (A i)) (i) : Leaves P' ((passing L o no lost down move).run A i) :=
  leaves_passing (fun a s w => e a s ▸ h a s w) u v i
attribute [local irreducible] Leaves in
/-- No layer lets a signature with more than 55 hints through. -/
theorem hinted_held (A : Adversary F T N) (i) : Leaves Key.Hinted
    ((toHeld E T N C).run ((toHanded F T N C).run ((control F T N C).run ((toWide F T N C).run A))) i) := by
  have none : Key.Hinted none := nofun
  have few (f : Forgery types) : Key.Hinted (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else Option.none) := by
    intro x hx; split_ifs at hx with h
    · cases hx; exact h
    · cases hx
  have a (i) : Leaves Key.Hinted ((toWide F T N C).run A i) :=
    leaves_kept (P := fun _ => True) _ (fun _ _ => rfl) (fun f _ _ => few f) none (fun i => leaves_true (A i)) i
  have b (i) : Leaves (fun o : Sign.Output × _ => Key.Hinted o.1) ((control F T N C).run ((toWide F T N C).run A) i) := by
    refine leaves_kept (L := Reductions.control ..) (fun o s => (o, s.2.log)) (fun _ _ => rfl) (fun _ _ h => ?_) ?_ a i; exacts [h, none]
  have c (i) : Leaves Key.Hinted ((toHanded F T N C).run _ i) := 
    leaves_kept (fun o _ => o.1) (fun _ _ => rfl) (fun _ _ h => h) none b i
  exact leaves_kept _ (fun _ _ => rfl) (fun _ _ h => h) none c i
attribute [local irreducible] Leaves in
theorem hinted (A : Adversary F T N) (i) : Leaves Key.Hinted (freshBlocks F T N C A i) := by
  have none : Key.Hinted none := nofun
  have e (i) : Leaves Key.Hinted (central F T N C A i) :=
    leaves_kept _ (fun _ _ => rfl) (fun _ _ h => h) none (hinted_held F T N C A) i
  have f (i) : Leaves Key.Hinted (tableless F T N C A i) := leaves_kept _ (fun _ _ => rfl) (fun _ _ h => h) none e i
  exact leaves_kept _ (fun _ _ => rfl) (fun _ _ h => h) none f i

/-! ## The reductions to the PRF and to the hash -/
section
variable {Q' α' σ Z : Type} {R' : Q' → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {ora u} {lost : α'} {host last}
theorem pays_keeping {w' : Q' → ℕ} (h : ∀ z, Whole.Costs (sided w' d) (ora z) d) (i) :
    Whole.Costs (sided w' d) ((keeping (σ := σ) (R' := R') (α' := α') F T N C ν ora u host last).first i) (d * 3) :=
  costs_map (costs_via (w := fun _ => d) h (costs_map (Whole.costs_of_calls (c := fun _ => true)
    (fun _ _ _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩)
    fun _ => (mul_one d).ge)))
theorem pays_playing {w' : Q' → ℕ} {w b} (h : ∀ z, Whole.Costs (sided w' d) (ora z) d) (step : ∀ x s, Whole.Costs (sided w' d) (host x s) (w x))
    (ends : ∀ f s, Whole.Costs (sided w' d) (last f s) b) :
    Pays (playing (σ := σ) (R' := R') F T N C ν ora u lost host last) w' d (Sum.elim w fun _ => 0) (d * 3) b :=
  pays_late ⟨pays_keeping F T N C h, fun x s => costs_map (step x s.2), fun f s => ends f s.2⟩ fun _ _ => trivial
end
variable (mo : Moment)
theorem pays_toPrf : Pays (toPrf F T N C mo) (fun _ => e) d
    (Sum.elim (fun x => if x.isOracle then d else 8960 * d + 14504 * e) fun _ => 0) (d * 3) (d * 4) :=
  have p := Graupel.pays_toPrf F T N mo C (d := d) (e := e)
  pays_playing F T N C (fun z => costs_call (Sum.inr z) le_rfl) p.host p.last
theorem pays_toCollision : Pays (toCollision F T N C) (fun _ => 0) d
    (Sum.elim (fun x => if x.isOracle then d else 8960 * d + 14504 * d) fun _ => 0) (d * 3) 0 :=
  have p := Graupel.pays_toCollision F T N C (d := d)
  pays_playing F T N C (fun z => costs_call (Sum.inr (Sum.inl z)) le_rfl) p.host p.last
theorem profile_toPrf : (toPrf F T N C mo).Profile (isOracle F T N) (fun _ => false) fun _ => 1 := profile_late <| by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr z), rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem profile_toCollision : (toCollision F T N C).Profile (isOracle F T N) (fun _ => false) fun _ => 1 := profile_late <| by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr (Sum.inl z)), rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
end Graupel.Tamper
