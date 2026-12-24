import Glaze.Game.Statement.HonestWhole
import MoulinUnaided.Witness.EngineWireRelay
import Common.Tools.Calls
/-! # The calls of the honest network -/
noncomputable section
namespace Glaze.Game.Tally
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image

section Lead
variable {Q α β ι σ : Type} {R : Q → Type} {o : Q → Bool}
theorem bind_le {p : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} {a b m : ℕ} (hp : p.run.Calls o a) (hf : ∀ x, (f x).run.Calls o b) (l : a + b ≤ m) :
    (p >>= f).run.Calls o m :=
  Prog.Calls.bind_le hp (fun | none => trivial | some x => hf x) l
theorem each_le {n a : ℕ} {f : Fin n → OptionT (Prog Q R) α} (hf : ∀ i, (f i).run.Calls o a) : (each n f).run.Calls o (n * a) := by
  induction n with
  | zero => trivial
  | succ n ih => exact bind_le (hf 0) (fun _ => bind_le (b := 0) (ih fun i => hf i.succ) (fun _ => trivial) le_rfl) (by ring_nf; rfl)
theorem first_le {a : ℕ} {f : ι → OptionT (Prog Q R) α} (hf : ∀ i, (f i).run.Calls o a) : ∀ l : List ι, (l.firstM f).run.Calls o (l.length * a)
  | [] => trivial
  | i :: l => Prog.Calls.bind_le (hf i) (b := l.length * a) (fun | none => first_le hf l | some _ => trivial) (by simp [Nat.succ_mul, Nat.add_comm])
theorem mapM_le {a : ℕ} {f : ι → Prog Q R α} (hf : ∀ i, (f i).Calls o a) : ∀ l : List ι, (l.mapM f).Calls o (l.length * a)
  | [] => trivial
  | i :: l => by
    rw [List.mapM_cons]
    exact (hf i).bind_le (fun _ => (mapM_le hf l).bind_le (b := 0) (fun _ => trivial) le_rfl) (by simp [Nat.succ_mul, Nat.add_comm])
theorem fold_le {a : ℕ} {f : α → ι → Prog Q R α} (hf : ∀ y i, (f y i).Calls o a) : ∀ (l : List ι) y, (l.foldlM f y).Calls o (l.length * a)
  | [], _ => trivial
  | i :: l, y => by
    rw [List.foldlM_cons]
    exact (hf y i).bind_le (fold_le hf l) (by simp [Nat.succ_mul, Nat.add_comm])
theorem each_kept {n : ℕ} {f : Fin n → StateT σ (Prog Q R) α} {g : Fin n → Prog Q R α} {s : σ} (e : ∀ i, f i s = (·, s) <$> g i) :
    each n f s = (·, s) <$> each n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show f 0 s >>= _ = _ <$> (g 0 >>= _)
    rw [e, bind_map_left, _root_.map_bind]
    refine bind_congr fun a => ?_
    show each n (fun i => f i.succ) s >>= _ = _
    rw [ih fun i => e i.succ, bind_map_left, _root_.map_bind]; rfl
theorem serve_kept {Q' : Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {g : (x : Q) → Prog Q' R' (R x)} {s : σ}
    (e : ∀ x, h x s = (·, s) <$> g x) (p : Prog Q R α) : p.serve h s = (·, s) <$> p.via g := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    show h x s >>= _ = _ <$> (g x >>= _)
    rw [e, bind_map_left, _root_.map_bind]
    exact bind_congr ih
end Lead

variable {Γ : Setting} {O α : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO}
/-- The mark of calls of oracles (`a`) and of rounds (`b`). -/
def kind (a b : Bool) : Act 𝒮 → Bool | .oracle _ => a | .net _ => false | .round _ => b
variable (a b : Bool) (J : Job Γ)
theorem act_le (x : Act 𝒮) : (act x).run.Calls (kind a b) (kind a b x).toNat := ⟨le_rfl, fun _ => trivial⟩
theorem round_le [Zero α] (x) (read : 𝒮.Out → Option α) : (J.round x read).run.Calls (kind a b) b.toNat :=
  bind_le (b := 0) (act_le a b (.round x)) (fun _ => by split_ifs <;> trivial) le_rfl
theorem block_le (pub c) : (J.block pub c).run.Calls (kind a b) (5 * b.toNat + (2 + Γ.ρ.K * (Γ.ρ.N + 128)) * a.toNat) := by
  have one (x) : (act (𝒮 := scheme Γ) (.oracle x)).run.Calls (kind a b) a.toNat := act_le a b _
  refine bind_le (round_le ..) (fun _ => bind_le (round_le ..) (fun _ => bind_le (round_le ..) (fun _ => bind_le (a := 2 * a.toNat) ?_ (fun _ =>
    bind_le (each_le (a := (Γ.ρ.N + 128) * a.toNat) fun _ => ?_) (b := 2 * b.toNat) (fun _ => ?_) le_rfl) le_rfl) le_rfl) le_rfl) (by ring_nf; rfl)
  · exact bind_le (one _) (fun _ => bind_le (b := 0) (one _) (fun _ => trivial) le_rfl) (by omega)
  · refine bind_le (each_le (a := a.toNat) fun _ => ?_) (fun _ => bind_le (each_le fun _ => one _) (fun _ => bind_le (b := 0)
      (each_le fun _ => bind_le (b := 0) (one _) (fun _ => trivial) le_rfl) (fun _ => trivial) le_rfl) le_rfl) (by ring_nf; rfl)
    split_ifs
    exacts [one _, trivial]
  · split
    · refine bind_le (round_le ..) (fun _ => bind_le (b := 0) (round_le ..) (fun _ => ?_) le_rfl) (by omega)
      cases combine .. <;> trivial
    · trivial
variable {step : Party Γ.ρ → ℕ → Command (types Γ) ⊕ In₂ Γ → State₂ Γ → Calls₂ Γ (Said₂ Γ × State₂ Γ)}
theorem lead_le (pub last) : (J.lead₂ (step := step) pub last).run.Calls (kind a b)
    ((8 + 5 * J.B) * b.toNat + J.B * (2 + Γ.ρ.K * (Γ.ρ.N + 128)) * a.toNat) := by
  have blocks := Prog.Calls.serve (o' := kind a b) (k := 1) (h := boarded (step := step))
    (fun | .oracle (.inl _), _ | .oracle (.inr _), _ | .round _, _ => ⟨(one_mul _).ge, fun _ => trivial⟩ | .net _, _ => trivial)
    (first_le (block_le a b J pub) (List.range J.B)) fun _ => none
  refine bind_le (round_le ..) (fun _ => bind_le (act_le a b _) (fun _ => bind_le (round_le ..) (fun _ => bind_le (round_le ..) (fun _ => bind_le (round_le ..)
    (fun _ => bind_le (round_le ..) (fun _ => bind_le (round_le ..) (fun _ => bind_le (round_le ..) (fun _ => bind_le (round_le ..) (fun _ => blocks.map)
      le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) ?_
  simp only [List.length_range, kind, Bool.toNat_false]
  ring_nf; rfl
/-- The moves of the network when no party is corrupt. -/
def bring (S : Finset (Party Γ.ρ)) : (x : Act 𝒮) → Prog (Move 𝒮) Move.Reply x.Ans
  | .oracle x => call (R := Move.Reply) (.oracle x)
  | .net x => (fun _ => ()) <$> call (R := Move.Reply) (.ideal none x)
  | .round x => forMembers S none fun i => (·.map (·.1)) <$> call (R := Move.Reply) (.step i 0 x)
theorem carrying_eq (S : Finset (Party Γ.ρ)) (K : Public × Pair → Prog (Act 𝒮) Act.Ans α) (code pub) : carrying S K code (pub, fun _ => none) = (K pub).via (bring S) := by
  refine (congrArg _ (serve_kept (g := bring S) (fun x => ?_) _)).trans ((Functor.map_map ..).trans (id_map _))
  rcases x with x | x | x
  · rfl
  · rfl
  · exact each_kept fun i => by split_ifs <;> rfl
/-- The mark of calls of oracles and of steps. -/
def sort (a b : Bool) : Move 𝒮 → Bool | .oracle _ => a | .step .. => b | _ => false
theorem bring_hash (S) (x : Act 𝒮) : (bring S x).Calls (sort true false) (1 * (kind true false x).toNat) := by
  rcases x with x | x | x
  exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, Prog.Calls.mono (a := Γ.ρ.N * 0) (Prog.Calls.each fun _ => .ite ⟨le_rfl, fun _ => trivial⟩ trivial) (by simp)]
theorem bring_step (S) (x : Act 𝒮) : (bring S x).Calls (sort false true) (Γ.ρ.N * (kind false true x).toNat) := by
  rcases x with x | x | x
  exacts [⟨Nat.zero_le _, fun _ => trivial⟩, ⟨Nat.zero_le _, fun _ => trivial⟩, Prog.Calls.each (a := 1) fun _ => .ite ⟨le_rfl, fun _ => trivial⟩ trivial]
theorem sizes : ∀ ρ ∈ rows, 8 ≤ ρ.K ∧ ρ.N ≤ 20 ∧ ρ.T ≤ 20 ∧ max (ρ.chain - 1) 6 + 7 ≤ 28 := by decide +kernel
/-- The calls of a network that carries a coordinator with the counts of `lead_le`. -/
theorem carried_le {Qa Qs} (row : Γ.ρ ∈ rows) (fits : J.Fits Qa Qs) {K : Public × Pair → Prog (Act 𝒮) Act.Ans α} {code pub}
    (u : ∀ a b, (K pub).Calls (kind a b) ((8 + 5 * J.B) * b.toNat + J.B * (2 + Γ.ρ.K * (Γ.ρ.N + 128)) * a.toNat)) :
    (carrying J.S K code (pub, fun _ => none)).Calls (sort true false) (2 ^ 24) ∧ (carrying J.S K code (pub, fun _ => none)).Calls (sort false true) (2 ^ 20 - 2 ^ 10) := by
  obtain ⟨hK, hN, -⟩ := sizes _ row
  have c := fits.2.1
  have hB : J.B * 8 ≤ J.B * Γ.ρ.K := Nat.mul_le_mul_left _ hK
  rw [carrying_eq]
  refine ⟨(Prog.Calls.via (bring_hash _) (u ..)).mono ?_, (Prog.Calls.via (bring_step _) (u ..)).mono ?_⟩ <;> simp only [Bool.toNat_true, Bool.toNat_false]
  · have : J.B * Γ.ρ.K * (Γ.ρ.N + 128) ≤ J.B * Γ.ρ.K * 148 := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add J.B, ← Nat.mul_assoc J.B]; omega
  · have : Γ.ρ.N * (8 + 5 * J.B) ≤ 20 * (8 + 5 * J.B) := Nat.mul_le_mul_right _ hN
    simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero]; omega
theorem opened_le (x : Act (scheme₂ Γ)) (m) : (opened x m).Calls (kind a b) (1 * (kind a b x).toNat) := by
  rcases x with (x | z) | x | x
  exacts [⟨(one_mul _).ge, fun _ => trivial⟩, ⟨(one_mul _).ge, fun _ => trivial⟩,
    by cases x <;> first | exact ⟨Nat.zero_le _, fun _ => trivial⟩ | exact trivial, ⟨(one_mul _).ge, fun _ => trivial⟩]
theorem network_le {Qa Qs} (row : Γ.ρ ∈ rows) (fits : J.Fits Qa Qs) (last pub) :
    (J.network₃ last (pub, fun _ => none)).Calls (sort true false) (2 ^ 24) ∧ (J.network₃ last (pub, fun _ => none)).Calls (sort false true) (2 ^ 20 - 2 ^ 10) :=
  carried_le J row fits fun a b => (Prog.Calls.serve (opened_le a b) (lead_le a b J pub last) _).map.mono (one_mul _).le

/-- The moves of a relay. -/
def relayed {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {Φ : MoulinUnaided.EngineWire.Suite G} : MoulinUnaided.EngineWire.Move F Φ → Bool
  | .base _ | .G _ | .key .. => false | _ => true
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Witness in
/-- The relay of a session calls no oracle and makes one move for each party and round, and one more. -/
theorem relay_le {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {Φ : Suite G} {o : MoulinUnaided.EngineWire.Move F Φ → Bool} {b : Bool} (t L n v x)
    (h : ∀ y, relayed y → o y → b) : (MoulinUnaided.EngineWire.Witness.relay (F := F) (Γ := Φ) t L n v x).Calls o ((#t.old * (n + 2) + 1) * b.toNat) := by
  let c := b.toNat
  have turns {β : Type} (d : β) (f : ℕ → Moulin.Engine.Party G → Player F Φ β) (hf : ∀ k j, (f k j).Calls o c) : (turn (t.old.sort (· ≤ ·)) d f).Calls o (#t.old * c) := by
    have := mapM_le (f := fun x : Moulin.Engine.Party G × ℕ => f x.2 x.1) (fun _ => hf ..) (t.old.sort (· ≤ ·)).zipIdx
    rw [List.length_zipIdx, length_sort] at this
    exact this.map
  have one (y : MoulinUnaided.EngineWire.Move F Φ) (e : relayed y) : (call y : Player F Φ _).Calls o c :=
    (Prog.Calls.call y).mono (by have := h y e; cases _ : o y <;> cases b <;> simp_all [c])
  unfold MoulinUnaided.EngineWire.Witness.relay
  refine Prog.Calls.bind_le (turns _ _ fun _ j => one (.start j t) rfl) (fun _ => Prog.Calls.bind_le (turns _ _ fun k _ => one (.begin k (nonces t)) rfl) (fun y =>
    Prog.Calls.bind_le (b := c) (fold_le (f := fun y => round t y F L) (fun _ _ => turns _ _ fun _ _ => one (.reply ..) rfl) (List.range n) y) (fun _ => ?_) le_rfl) le_rfl) ?_
  · cases (t.old.sort (· ≤ ·)).head?
    exacts [trivial, (one (.pass ..) rfl).map]
  · rw [List.length_range]; exact le_of_eq (by ring)
end Glaze.Game.Tally
