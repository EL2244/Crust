import Graupel.Keygen.Program.Proof.Quantum.Real
import Graupel.Keygen.Program.Proof.Quantum
import Graupel.Keygen.Program.Proof.Wire.Top
/-! # The game, the reduction and the solvers around a quantum adversary, on real messages -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Program.QuantumWire
open Classical Common Common.Channels _root_.Quantum _root_.Quantum.Lifting MoulinUnaided.EngineWire
open Graupel.Keygen.Program.Quantum hiding mark lifted Played Covers Lifted Solvers Bound Counts
open Moulin.Engine (Setup Face After Rules Crs Mode Top learning)
open MoulinUnaided.Engine.Shared (Naming simulator trapdoors trapdoorTerms hidingTerms)
open MoulinUnaided.Joined (cnt_crs)
open MoulinUnaided.JoinedReal (cnt_trapdoors cnt_shared)
open MoulinUnaided.EngineWire.Join (weight)
attribute [local irreducible] layout names Moulin.Engine.crs trapdoors

/-! ## The engine with named matrices -/
section
variable {G : Setup} {F : Face G} {α : Type} {K : After F α} {c : F.Q → Bool} {w : ℕ} (ν : Naming G) (ρ : Rules G)
theorem few_shared (k : Cheap K c w) (S) {μ : Mode F} (l : Lean c μ) (x) (hx : ¬ MoulinUnaided.EngineWire.Join.netMark c false x) (z) :
    Few c (MoulinUnaided.Engine.Shared.answer ρ S μ x z) (MoulinUnaided.EngineWire.Join.netMark (!c ·) true x).toNat := by
  cases x with
  | coin e d =>
    have := few_answer k ρ MoulinUnaided.Engine.Shared.noStr l (.coin e d) hx z
    exact ⟨.ite trivial this.1, .ite trivial this.2⟩
  | start j t => exact few_answer k ρ (S t) l _ hx z
  | _ => exact few_answer k ρ MoulinUnaided.Engine.Shared.noStr l _ hx z
theorem lean_shared (k : Cheap K c w) (S π i own back) : Lean c (MoulinUnaided.Engine.Shared.hybrid (F := F) ρ S π i own back) :=
  fun z j a v => by
    show Few c ((if _ then _ else _ : F.W → _) v) 1
    split
    exacts [few_final k .., few_real ..]
theorem runs_shared (k : Cheap K c w) {ℬ : _root_.Quantum.Attacker (F.I × Crs ν.N) (Moulin.Engine.Move F) Moulin.Engine.Move.Reply α} {q d h M}
    (u : ℬ.Caps (MoulinUnaided.EngineWire.Join.netMark c false) 1 q d h) (hm : ∀ i, Law.Calls (MoulinUnaided.EngineWire.Join.netMark (!c ·) true) (ℬ.shadow i) M) {ι β : Type}
    (pre : ι → Moulin.Engine.M β) {f : β → _ → Crs ν.N × Mode F} (accept) (hf : ∀ b π, Lean c (f b π).2) :
    Runs ℬ (MoulinUnaided.Engine.Shared.under ν ρ K pre (fun b => trapdoors ν >>= fun π => pure (f b π)) accept) q d (h + w * (M + 2)) :=
  runs_shape (str := Prod.fst) (ans := fun p => MoulinUnaided.Engine.Shared.answer ρ (ν.str p.1) p.2) (B := fun p => Lean c p.2) k u hm
    (fun p _ _ hy => answer_base ρ MoulinUnaided.Engine.Shared.noStr p.2 (k.outer _ hy) _) (fun _ x z hp hx => few_shared ρ k _ hp x hx z)
    fun b => spends_post (cnt_trapdoors (fun _ _ => rfl) _) (hf b)
attribute [local irreducible] Prog.Same in
theorem learning_alike {I Q : Type} {R : Q → Type} {d N k m} (L : Layer I R α _ Nothing Bool) {A B : I → Prog Q R α}
    (e : ∀ i, Alike (A i) (B i)) : learning d N k m (L.run A) = learning d N k m (L.run B) := by
  have s (j) : (L.run A j).Same (L.run B j) := by
    refine Prog.Same.map (Prog.Same.serve (Prog.Same.right _ fun y => ?_) _ _) _
    exact (Prog.Same.serve (.of_alike (e y.1)) _ _).left _
  have o (p : Closed _) : odds (p >>= L.run A) = odds (p >>= L.run B) := by rw [odds, odds, (Prog.Same.right p s).fixed_eq]
  simp only [learning, o]
theorem terms_alike {A B} (e : ∀ i, Alike (A i) (B i)) :
    trapdoorTerms ν ρ K A = trapdoorTerms ν ρ K B ∧ hidingTerms ν ρ K A = hidingTerms ν ρ K B := by
  simp only [trapdoorTerms, hidingTerms, learning_alike _ e, and_self]
end

variable {α : Type} {H : Whole.Host α} {o : H.Q → Bool} {T N R n w q d h M : ℕ} {C : Finset Party} {Γ : Suite (setup T N C R)}
  (Φ : Wider Γ) (L : Limits) {𝒜 : Caller (rest H T N C R).face Γ α}
theorem mark_wire : mark o = wireMark (F := (rest H T N C R).face) (Γ := Γ) (onCalls o) false := funext fun x => by
  rcases x with ((_ | _) | _ | _ | _ | _ | _ | _) | _ <;> rfl
theorem loud (u : Counts o 𝒜 q d h M) (i) : Law.Calls (wireMark (!onCalls o ·) true) (𝒜.shadow i) M :=
  calls_of_le (fun x => by rcases x with ((_ | _) | _ | _ | _ | _ | _ | _) | _ <;> first | exact id | exact fun _ => rfl) (u.2 i)
theorem played : Played := fun _ H o T N C R n _ Φ L _ _ _ _ a u => byBorn _ u.1
  ((plays_toPrf (K := (rest H T N C R).after layout) Φ (rules T N C R n) L (functionality_pointwise a) (fun _ => outer_of)
    (mark_wire (o := o) ▸ u)).loose (keys_pointwise Φ.F) (fun a _ => .ret a) _)
theorem covers : Covers := fun _ _ _ _ _ _ _ _ A _ _ c s => let ⟨𝒜, e, u⟩ := covered A c; ⟨𝒜, e, u, e ▸ s⟩

/-! ## The reduction -/
theorem relays_shared {V : Type} [Zero V] (e : (y : (rest H T N C R).Call) → Option ((rest H T N C R).Reply y) → V) (ν) :
    Relays (MoulinUnaided.EngineWire.Join.netMark (F := (rest H T N C R).face) (onCalls o) false) (onBelow (onCalls o)) (netCode e) (simCode fun x => e (.inl x))
      (simulator (F := (rest H T N C R).face) (α := α) ν (rules T N C R n)).host := by
  refine ⟨fun x t hx => ?_, fun x t hx => Law.calls_mono (Quantum.calls_quiet (.map _ (cnt_shared (b := onCalls o) (t := false)
    (fun _ _ => rfl) (fun _ _ => rfl) (by rintro (_ | ⟨_ | _, _ | _⟩) <;> rfl)
    (by rintro (_ | _) (_ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩) ..))) (by simpa using hx)⟩
  obtain ⟨y | y, hy, rfl⟩ := base_of hx
  · exact ⟨.inl (.inl y), some, hy, by
      simp only [MoulinUnaided.Engine.Shared.simulator, MoulinUnaided.Engine.Shared.answer]; erw [answer_base _ _ _ rfl]; rfl, fun _ => rfl⟩
  · cases hy
theorem plays_lifted {b : Prop} {enc} (u : ∀ i, Plays (mark o) (Fit b (mark o) enc) 𝒜.start q d h (𝒜.shadow i) (𝒜.tree i)) (i) :
    Plays (idealMark H o) (Fit b (idealMark H o) (idealCode H fun x => enc (.inl (.base (.inl x))))) 𝒜.start q d h
      (Fixed.reduce H T N C R n Φ L 𝒜.shadow i) ((lifted n Φ L 𝒜).tree i) :=
  (Plays.layer (𝒜 := compiled Φ L 𝒜) (code := callCode fun x => enc (.inl (.base (.inl x)))) _ (plays_compiled Φ L (mark_wire (o := o) ▸ u))
    (relays_shared _ _) (fun _ _ => rfl) (fun _ => Quantum.calls_quiet (cnt_crs.bind (m := 0) fun _ =>
      (cnt_trapdoors (fun _ _ => rfl) _).bind (m := 0) fun _ => .pure _)) (fun _ _ => by trivial) i).under (relays_translator _) _
theorem calls_compiled (u : Counts o 𝒜 q d h M) (x) : Law.Calls (MoulinUnaided.EngineWire.Join.netMark (F := (rest H T N C R).face) (!onCalls o ·) true)
    (Fixed.compileParts L (drawingParts Φ 𝒜.shadow) x) (2 * M) :=
  Fixed.calls_compileParts L (fun x => by cases x <;> first | exact le_rfl | exact Nat.le_mul_of_pos_left _ two_pos)
    (calls_drawing Φ (fun _ _ _ _ _ _ => rfl) (loud u)) x
theorem reduce_sends (u : Counts o 𝒜 q d h M) : Sends (idealMark H o) (Fixed.reduce H T N C R n Φ L 𝒜.shadow) M := fun i =>
  calls_of_le (by rintro (_ | _) <;> exact id) (Fixed.counted α H T N C R n Γ Φ L _ (!o ·) true M (fun i => calls_of_le
    (by rintro (((_ | _) | _ | _ | _ | _ | _ | _) | _) <;> first | exact id | nofun) (u.2 i)) i)
theorem compiled_plays (u : 𝒜.Caps (mark o) 1 q d h) (x) : Plays (MoulinUnaided.EngineWire.Join.netMark (onCalls o) false) (Law.Plain (MoulinUnaided.EngineWire.Join.netMark (onCalls o) false) · 1)
    𝒜.start q d h (Fixed.compileParts L (drawingParts Φ 𝒜.shadow) x) ((compiled Φ L 𝒜).tree x) :=
  (plays_compiled Φ L (plays_caps (mark_wire (o := o) ▸ u) fun _ _ => 0) x).plain
theorem liftedClaim : Lifted := fun α H o T N C R n Γ Φ L 𝒜 q d h M u => by
  have p := plays_lifted (n := n) Φ L (plays_caps u.1 fun _ _ => 0)
  refine ⟨⟨fun x => (compiled_plays Φ L u.1 x).alike, u.1.1, fun x => ?_⟩, fun i => (p i).alike,
    ⟨⟨u.1.1, fun i => (p i).plain.caps⟩, fun i => ((p i).alike.calls_iff _).1 (reduce_sends Φ L u i)⟩, fun enc v =>
    ⟨v.1, fun i => (plays_lifted Φ L (plays_usual v) i).caps.mono (fun _ e => e.2 trivial) le_rfl le_rfl le_rfl⟩⟩
  rw [mark_eq]
  exact (compiled_plays Φ L u.1 x).caps

/-! ## The solvers and the bound -/
attribute [local irreducible] Runs Lean Solves in
theorem solvers : Solvers := fun α H o w T N C R n Γ Φ L 𝒜 q d h M s u => by
  have p := compiled_plays Φ L u.1
  have v : (compiled Φ L 𝒜).Caps (MoulinUnaided.EngineWire.Join.netMark (onCalls o) false) 1 q d h := ⟨u.1.1, fun x => (p x).caps⟩
  have m (x) := ((p x).alike.calls_iff _).1 (calls_compiled Φ L u x)
  have solving {ι : Type} (i back) (pre : ι → _) : Runs (compiled Φ L 𝒜) (MoulinUnaided.Engine.Shared.solving (naming L _) (rules T N C R n)
      ((draw H T N C R).after layout) i back pre) q d (h + w * (2 * M + 2)) :=
    runs_shared _ _ (cheap_draw s) v m pre _ fun _ _ => lean_shared _ (cheap_draw s) ..
  exact ⟨⟨fun r => runs_shared _ _ (cheap_draw s) v m _ _ fun _ _ => by unfold Lean; exact few_real _ _,
      fun i back => ⟨solving i back _, fun _ => solving i back _, solving i back _, solving i back _⟩⟩,
    solves_prf Φ _ L (cheap_rest s) (mark_wire (o := o) ▸ u.1) (loud u),
    solves_collision Φ _ L (cheap_rest s) (mark_wire (o := o) ▸ u.1) (loud u)⟩
attribute [local irreducible] Prog.Same in
theorem prf_alike {O X Y Z κ : Type} {RO : O → Type} [Fintype κ] [Nonempty κ] [Fintype Y] [Nonempty Y] (E : Env O RO) (f : κ → X → Y)
    {D D' : Prog (O ⊕ Z × X) (Two RO fun _ => Y) Prop} (e : Alike D D') : prfMany E f D = prfMany E f D' := by
  rw [prfMany, prfMany, aside, aside, (((Prog.Same.of_alike e).serve _ _).map _).pr, (((Prog.Same.of_alike e).serve (keeps _) _).map _).pr]
theorem collision_alike {O X Y : Type} {RO : O → Type} (E : Env O RO) (f : X → Prog O RO Y) {D D' : Prog O RO (X × X)} (e : Alike D D') :
    Common.collision E f D = Common.collision E f D' := ((Prog.Same.of_alike e).left _).pr E
theorem bound (hW : Fixed.OnWire) : Bound := fun α H o T N C R n Γ Φ L 𝒜 q d h m g z a u k => by
  have := hW α H T N C R n Γ Φ L 𝒜.shadow m g z k
  have t := terms_alike (K := (draw H T N C R).after layout) _ (rules T N C R n) fun x => (compiled_plays Φ L u x).alike
  have v := mark_wire (o := o) ▸ u
  simp only [Fixed.wholeCost] at this ⊢
  rwa [t.1, t.2, everyChance_alike fun i => (plays_lifted (n := n) Φ L (plays_caps u fun _ _ => 0) i).alike,
    prf_alike _ _ (plays_toPrf Φ _ L (functionality_pointwise a) (fun _ => outer_of) v).alike,
    collision_alike _ _ (plays_toCollision Φ _ L (functionality_pointwise a) (fun _ => outer_of) v).alike] at this
end Graupel.Keygen.Program.QuantumWire
