import Graupel.Keygen.Quantum.Joins.Proof.Layers.Code
import Graupel.Keygen.Quantum.Proof.Claim.Acting
/-! # The game and the solvers are named layers -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Common Common.Channels Whole Links MoulinUnaided MoulinUnaided.EngineWire _root_.Graupel.Keygen.Joins
open _root_.Graupel.Keygen.Quantum.Keys
section
attribute [local irreducible] reading Is Codes Pays Layer.comp Layers.reading Solvers.keys Crossed.real
section
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Links.Joint (Program.setup T N C R)} {loads : Table → Prop} {O α : Type} {RO : O → Type}
  {F : Later O RO J.late.Hist α} {ρ : Routing O RO} {Q k l : ℕ} (L : Limits) (n : ℕ) {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key]
  [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N) (G : K₀ → Written.Input (OnKem.format J) κ → Key)
theorem pays_real (a : Answers F ρ) : Pays (Paced F ρ k l) (Layers.real loads F ρ Q L n party G)
    (fun (A : Adversary J loads F ρ Q κ σ) (_ : Unit) => real L n party G A) mark Sum.isLeft 0 (8960 + 2 * k) l (2 * (1282 + N)) :=
  have := (pays_reading (loads := loads) (Q := Q) (k := k) (l := l) L n a).then (keying (π := J.plan) Sum.isLeft party (OnKem.half party G) J.prf J.flat)
  by unfold Layers.real real; convert this.mono (w' := 8960 + 2 * k) (m' := 2 * (1282 + N)) (by omega) (by omega)
end
attribute [local irreducible] real rooted toRuns toErrors Links.toHash Drawer.reader toCca toPrfOfSlots Crossed.network Crossed.toSession
  Crossed.toStored Crossed.judged Crossed.apart Crossed.toClash Layers.real Solvers.toClash
theorem keySolvers : KeySolvers := by
  intro T N C R J loads O α RO F ρ Q L n K₀ κ σ _ _ _ party G Φ a k l
  have y := pays_real (loads := loads) (Q := Q) (k := k) (l := l) L n party G a
  have d := pays_reading (loads := loads) (Q := Q) (k := k) (l := l)
    (RX := Crossed.Asks.Ans J.plan κ σ (Written.Sender (OnKem.format J) κ) Key) L n a
  have e := d.then (networking Sum.isLeft party J.prf J.flat)
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · exact ((y.then rooting).mono (by omega) (by omega)).codes
  · exact ((y.then running).mono (by omega) (by omega)).codes
  · exact (((y.then reader).then erring).mono (by omega) (by omega)).codes
  · exact (((y.then reader).then colliding).mono (by omega) (by omega)).codes
  · exact ((e.then (cca Sum.isLeft _ a)).mono (by omega) (by omega)).codes
  · exact ((e.then (slots Sum.isLeft _)).mono (by omega) (by omega)).codes
  · refine ((d.then (session Sum.isLeft party (OnKem.half party G) J.prf J.flat)).mono ?_ ?_).codes <;> omega
  · refine ((d.then (storing Sum.isLeft party (OnKem.half party G) J.flat)).mono ?_ ?_).codes <;> omega
  · unfold Layers.finder
    refine ((d.then (clashing Sum.isLeft party (OnKem.half party G) J.flat _ _)).mono ?_ ?_).codes <;> omega
end
attribute [local irreducible] Layer.run real in
theorem played : Played := by
  intro T N C R J loads O α RO F ρ Q L n K₀ κ σ _ _ _ party G Φ a k l
  have c := ((pays_real (loads := loads) (Q := Q) (k := k) (l := l) L n party G a).then rooting).then (Keys.keyed Φ)
  refine ⟨(c.mono (by omega) (by omega)).codes, fun 𝒜 q d h u => ?_⟩
  have := c.born (Oracles.law J ρ) u
  rwa [c.1] at this

/-! ## The engine's solvers -/
section
open Moulin.Engine (Setup Face Rules Crs Mode)
open MoulinUnaided.Engine.Shared (Naming trapdoors)
open Program.Quantum (Lean)
open Program.Quantum (Cheap Few top shape)
open Quantum.Layers (spends_lower calls_lower)
section
variable {G : Setup} {F : Face G} {α ι β : Type} {K : Moulin.Engine.After F α} {c : F.Q → Bool} {w k l : ℕ} {p : Prop}
/-- The steps of the later game are cheap and raise a credit, which its last step spends. -/
def Spending (K : Moulin.Engine.After F α) (c : F.Q → Bool) (w k l : ℕ) : Prop :=
  Cheap ({ K with last := fun _ _ => pure false } : Moulin.Engine.After F α) c w ∧ ∃ ψ : K.σ → ℕ, Leaves (fun r => ψ r.2 = 0) K.init ∧
    (∀ x s, Reach (fun r => ψ r.2 ≤ ψ s + k * (top (!c ·) true x).toNat) (K.around x s)) ∧ ∀ a s, Law.Calls (fun _ => true) (K.last a s) (l + ψ s)
theorem pays_under (ν : Naming G) (r : Rules G) (pw : Law.Pointwise c (fun _ => true) 1 K.answer) (outer : ∀ y, c y → F.outer y)
    (u : p → Spending K c w k l) (pre : ι → Moulin.Engine.M β) {f : β → _ → Crs ν.N × Mode F} (accept) (hf : p → ∀ b π, Lean c (f b π).2) :
    let S := Engine.Shared.under ν r K pre (fun b => trapdoors ν >>= fun π => pure (f b π)) accept
    Pays p S S.run (Join.netMark c false) (fun _ => false) 1 (w + k) l 0 ∧
      S.Steps (Join.netMark c false) (Graupel.Proof.Solver.messages fun _ => false) (fun _ => True) 0 := by
  have quiet : (Engine.Shared.under ν r K pre (fun b => trapdoors ν >>= fun π => pure (f b π)) accept).Steps (Join.netMark c false)
      (Graupel.Proof.Solver.messages fun _ => false) (fun _ => True) 0 :=
    ⟨fun _ => Law.calls_iff.1 (calls_lower _), fun _ _ _ _ => Law.calls_iff.1 (calls_lower _), fun _ _ _ => calls_lower _⟩
  refine ⟨⟨fun _ => rfl, fun x s hx => ?_, fun h A M s => ⟨?_, (Hop.owns _ _ _ _ _ _ _ _ _ _ _ A M s).1 _ _ quiet⟩⟩, quiet⟩
  · obtain ⟨y, u, e⟩ := Program.Quantum.shape_pointwise (str := Prod.fst) (pre := pre) (accept := accept)
      (ans := fun p => Engine.Shared.answer r (ν.str p.1) p.2) (post := fun b => trapdoors ν >>= fun π => pure (f b π)) pw
      (fun (p : Crs ν.N × Mode F) _ _ hy => Program.Quantum.answer_base r Engine.Shared.noStr p.2 (outer _ hy) _) x s hx
    exact ⟨y, Quantum.Layers.leans_plain u, e⟩
  obtain ⟨cheap, ψ, init, around, last⟩ := u h
  have start (b) : Law.Spends (top (F := F) (fun _ => true) true) (ofCoins (trapdoors ν >>= fun π => pure (f b π))) 0 fun p _ => Lean c p.2 :=
    Program.Quantum.spends_post (D := trapdoors ν) (MoulinUnaided.JoinedReal.cnt_trapdoors (fun _ _ => rfl) ν) (hf h b)
  refine own_paced (L := shape K Prod.fst (fun p : Crs ν.N × Mode F => Engine.Shared.answer r (ν.str p.1) p.2) pre
    (fun b => trapdoors ν >>= fun π => pure (f b π)) accept) (B := fun t => Lean c t.1.2) (ψ := fun t => ψ t.2.2)
    (fun j => spends_lower ?_) (fun x t hx ht => spends_lower (Law.spends_map.2 ?_))
    (fun a t _ => Law.calls_iff.2 (spends_lower (Law.calls_iff.1 (Law.calls_map.2 (last _ _))))) s
  · refine Law.spends_bind.2 (Law.spends_of_calls Program.Quantum.calls_draws (Nat.zero_le _) fun b m hm => Law.spends_bind.2
      ((Quantum.Layers.spends_leaves (Law.spends_of_calls (P := fun _ _ => True) cheap.init (by omega) fun _ _ _ => trivial) init).imp
        fun y _ hy => Law.spends_bind.2 ((Spends.and (Program.Quantum.spends_serve (fun x s hx => ?_) (start b) _ _)
          (reach_serve (n := 0) around (Law.calls_iff.2 (Spends.less ?_ ((start b).imp fun _ _ _ => trivial) le_rfl)) y.2)).imp
            fun _ _ e => ⟨e.1, e.2.trans (by simp [hy.2])⟩)))
    · cases x <;> first | exact absurd rfl hx | exact fun _ _ => trivial
    · rintro (_ | _ | _) e <;> first | rfl | exact e
  · have few := Program.QuantumWire.few_shared r cheap (ν.str t.1.1) ht x hx t.2.1
    have n := cheap.few few t.2.2
    rw [show Moulin.Engine.After.around ({ K with last := fun _ _ => pure false } : Moulin.Engine.After F α) = K.around from
      funext fun x => by cases x <;> rfl] at n
    have one {a : ℕ} {b : Bool} : a * b.toNat ≤ a := (Nat.mul_le_mul_left _ (Bool.toNat_le _)).trans (mul_one _).le
    exact (Spends.and (Law.calls_iff.1 (Law.calls_mono n one)) (reach_serve around few.2 t.2.2)).imp
      fun _ _ e => ⟨ht, e.2.trans (Nat.add_le_add_left one _)⟩
end
attribute [local irreducible] Lean in
theorem engineSolvers (h : Early.Named) : EngineSolvers := fun T N C R J loads O α RO F ρ Q L n K₀ κ σ _ _ _ party G _ a k l => by
  have u := is_compiled (loads := loads) (F := F) (ρ := ρ) (Q := Q) (κ := κ) L party G h
  have p := profile_compiled (loads := loads) (F := F) (ρ := ρ) (Q := Q) (κ := κ) L party G h
  rw [Program.Quantum.mark_eq] at u p
  have pw := opened_marked (loads := loads) (Q := Q) (c := fun _ => true) follows_drawn a (fun _ => rfl) fun _ => rfl
  have spend : Paced F ρ k l → Spending (drawn J loads F ρ Q) (Program.Quantum.onCalls fun x => shared (.inl x)) (8960 + k) k l :=
    fun ⟨φ, h₀, h₁, h₂, h₃⟩ => ⟨cheap a fun x g hx => Law.calls_iff.2 ((h₂ x g hx).imp fun _ _ _ => trivial), credit φ, h₀,
      reach_drawn a h₁ h₂, fun x s => Law.calls_map.2 (calls_routed (h₃ x _))⟩
  have ne (A : Adversary J loads F ρ Q κ σ) : Nonempty α :=
    Early.nonempty_out (Claim.some_two Claim.some_asking Claim.some_asks) (A ((), ⟨0, 0, 0, 0, 0, 0, 0⟩))
  have row {ι : Type} {S : Layer _ _ α ι Nothing Bool} (v : Pays (Paced F ρ k l) S S.run _ (fun _ => false) 1 (8960 + k + k) l 0 ∧ S.Steps _ _ (fun _ => True) 0) :=
    ((Pays.behind u p ne v.1 v.2).mono (w' := 2 ^ 21 + 2 ^ 9 * k) (by omega) le_rfl).codes
  have solve {ι : Type} (i back) (pre : ι → _) := row (S := Engine.Shared.solving (naming L (Program.setup T N C R)) (Program.rules T N C R n)
    (drawn J loads F ρ Q) i back pre) (pays_under _ _ pw (fun _ => Program.Quantum.outer_of) spend pre _
      fun v _ _ => Program.QuantumWire.lean_shared _ (spend v).1 ..)
  exact ⟨fun r => row (pays_under _ _ pw (fun _ => Program.Quantum.outer_of) spend _ _
      fun _ _ _ => by unfold Lean; exact Program.Quantum.few_real _ _),
    fun i back => ⟨solve i back _, fun _ => solve i back _, solve i back _, solve i back _⟩⟩
end
end Graupel.Keygen.Quantum.Joins
