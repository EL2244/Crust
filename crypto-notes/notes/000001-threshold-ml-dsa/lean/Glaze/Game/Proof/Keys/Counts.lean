import Glaze.Game.Proof.Keys.Plan
/-! # The calls of the inner adversary and of the reduction -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.OnKeys
open Common hiding Vec
open Common.Threshold Common.Channels Function Classical OnEngine
open Finset hiding image
open Moulin.Engine (Setup Face Crs)
open MoulinUnaided.EngineWire (Suite Wider Asker Asking Asks unparted calls_paddingParts paddingParts)
open MoulinUnaided.Joined (serve_calls via_calls)

theorem law_of_le {Q α : Type} {R : Q → Type} {o₁ o₂ : Q → Bool} (h : ∀ x, o₁ x → o₂ x) {p : Prog Q R α} {a : ℕ} (hp : Law.Calls o₂ p a) :
    Law.Calls o₁ p a := by
  rw [← via_self p]
  refine via_calls (c := o₂) (fun x => ?_) hp
  refine ⟨?_, fun _ => trivial⟩
  have := h x
  revert this
  cases o₁ x <;> cases o₂ x <;> simp
section
variable {G : Setup} {F : Face G} {Φ : Suite G} {α : Type} {Ψ : Wider Φ} (Ξ : Widest Ψ)
/-- The mark leaves out the naming of keys, and it reads neither the hidden cells of a reply nor the name of a pool. -/
structure Fair (o : MoulinUnaided.EngineWire.Move F Φ ⊕ MoulinUnaided.EngineWire.Small Φ → Bool) : Prop where
  key : ∀ n i j k, o (.inl (.key n i j k)) = false
  reply : ∀ c r h h' s t, o (.inl (.reply c r h s t)) = o (.inl (.reply c r h' s t))
  pass : ∀ c v v' t, o (.inl (.pass c v t)) = o (.inl (.pass c v' t))
variable {o : MoulinUnaided.EngineWire.Move F Φ ⊕ MoulinUnaided.EngineWire.Small Φ → Bool} (ho : Fair o)
include ho
theorem calls_layer (p) (x) (b : Notes F) :
    (layer Ξ p x b).Calls (Sum.elim o fun _ => false) (1 * (Sum.elim o (fun _ => false) x).toNat) := by
  let o₁ : (MoulinUnaided.EngineWire.Move F Φ ⊕ MoulinUnaided.EngineWire.Small Φ) ⊕ Ora₆ G ⊕ Peers G × VeilInput G → Bool := Sum.elim o fun _ => false
  have ps (y : MoulinUnaided.EngineWire.Move F Φ) : (pass y).Calls o₁ (o (.inl y)).toNat := ⟨le_rfl, fun _ => trivial⟩
  have os (z : Ora₆ G) : (ora (F := F) (Φ := Φ) z).Calls o₁ 0 := ⟨le_rfl, fun _ => trivial⟩
  rw [one_mul]
  rcases x with (x | x) | x
  · cases x with
    | key => trivial
    | base x => exact (ps _).map
    | G x => exact (ps _).map
    | start j t =>
      simp only [layer]
      split
      · refine Prog.Calls.bind_le (a := 0) (MoulinUnaided.EngineWire.Join.calls_mapM (fun c => ?_) _) (fun _ => (ps (.start j t)).map) (zero_add _).le
        exact (os _).bind_le (b := 0) (fun k => ⟨(congrArg Bool.toNat (ho.key ..)).le, fun _ => trivial⟩) le_rfl
      · trivial
    | begin c ns => exact (ps _).map
    | reply c r held sum tags =>
      simp only [layer]
      split
      swap; · trivial
      refine (ps _).bind_le (b := 0) (fun m => ?_) le_rfl
      cases m with
      | none => trivial
      | some m =>
        refine Prog.Calls.bind_le (a := 0) (b := 0) (Prog.Calls.map (MoulinUnaided.EngineWire.Join.calls_mapM (fun j => Prog.Calls.map ?_) _))
          (fun _ => trivial) le_rfl
        exact .ite (os _).map ⟨le_rfl, fun _ => trivial⟩
    | pass c v tags =>
      simp only [layer]
      split
      swap; · trivial
      exact (os _).bind_le (fun id => (ho.pass c v id tags ▸ ps (.pass c id tags)).map) (zero_add _).le
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact (os _).map
omit ho in
theorem calls_keeps {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z') → PMF (V' z)) (c : Z → Bool) (y : Z ⊕ Z') (T) :
    (keeps (V := V) ν y T).Calls c (1 * (Sum.elim c (fun _ => false) y).toNat) := by
  rcases y with y | y
  · exact Prog.Calls.map ⟨(one_mul _).ge, fun _ => trivial⟩
  · simp only [keeps]; split
    exacts [trivial, fun _ => trivial]
variable [Fintype F.W] [Nonempty F.W] {A : Caller F Φ α} {pk T known} {n : ℕ}
theorem calls_tracked (hA : ∀ x, (A x).Calls (Sum.elim o fun _ => false) n) (x) : (tracked Ξ A pk T known x).Calls o n := fun T' => by
  have a := Prog.Calls.serve (calls_layer Ξ ho (known x.1)) (hA x) ⟨[], fun _ _ => .inr 0, [], False⟩
  have b := Prog.Calls.serve (calls_keeps (V := Asking F Φ) (V' := Two (Ora₆.Ans F Φ) fun _ => Veil)
    (fun | .inl z => z.law | .inr _ => Common.unif _) o) (a.map (f := fun r => (r.1, r.2.twice))) fun | .inl z => T' z | .inr _ => none
  have c := Prog.Calls.serve (calls_paddingParts Ψ ho.reply) (b.map (f := Prod.fst)) .init
  have d := Prog.Calls.via (o' := Sum.elim o fun _ => false) (k := 1) (R' := Two (Asking F Φ) fun _ : Peers G × MoulinUnaided.EngineWire.PadInput G => MoulinUnaided.EngineWire.Pad)
    (g := fun | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (y.1.2, y.2)) .ret)
    (fun y => by rcases y with y | y <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩) (c.map (f := Prod.fst))
  have e := Prog.Calls.serve (calls_keeps (fun _ => Common.unif _) o) d fun _ => none
  simp only [one_mul] at e
  exact e.map
theorem law_tracked (hA : ∀ x, Law.Calls (Sum.elim o fun _ => false) (A x) n) (x) : Law.Calls o (tracked Ξ A pk T known x) n := fun T' _ => by
  refine Law.calls_map.2 (serve_calls (fun y t => (one_mul (Bool.toNat _) ▸ calls_keeps _ o y t).law) (via_calls (c := Sum.elim o fun _ => false)
    (fun y => by rcases y with y | y <;> exact ⟨le_rfl, fun _ => trivial⟩) (Law.calls_map.2 (serve_calls
      (fun y b => (one_mul (o y).toNat ▸ calls_paddingParts Ψ ho.reply y b).law) (Law.calls_map.2 (serve_calls
        (fun y t => (one_mul (Bool.toNat _) ▸ calls_keeps _ o y t).law) (Law.calls_map.2 (serve_calls
          (fun y b => (one_mul (Bool.toNat _) ▸ calls_layer Ξ ho (known x.1) y b).law) (hA x) _)) _)) _))) _)
omit ho in
theorem asks_of {m q : ℕ} (messages : ∀ x, (A x).Calls (· matches .inl (.inl (.begin ..)) | .inl (.inl (.reply ..)) | .inl (.inl (.pass ..))) m)
    (hashes : ∀ x, (A x).Calls (· matches .inl (.inl (.G _)) | .inl (.inr _)) q) (tosses : m ≤ G.R) : Asks (tracked Ξ A pk T known) m q :=
  ⟨calls_tracked Ξ ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩ fun x => (messages x).of_le (by
      rintro (((_ | _ | _ | _ | _ | _ | _) | _) | _) <;> exact id),
    calls_tracked Ξ ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩ fun x => (hashes x).of_le (by
      rintro (((_ | _ | _ | _ | _ | _ | _) | _) | _) <;> exact id), tosses⟩
end

variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R : ℕ} {Φ : Suite (setup Γ C R)} {Ψ : Wider Φ} (Ξ : Widest Ψ)
  (pair : P.S.State → Party Γ.ρ → B32) (r : ℕ) {T : Early M Φ} {A : Attacker M Φ} {m q h k l : ℕ} (c : Counts T A m q h k l)
include c
theorem asks_tracked (pk T' known) : Asks (tracked Ξ A pk T' known) m q :=
  asks_of Ξ (fun x => (c.messages x).of_le (by rintro (((_ | _ | _ | _ | _ | _ | _) | _) | _) <;> exact id))
    (fun x => (c.hashes x).of_le (by rintro (((_ | _ | _ | _ | _ | _ | _) | _) | _) <;> exact id)) c.tosses
theorem asks_inner : Asks (inner Ξ pair T A) m q :=
  have a := asks_tracked Ξ c (·.1.1.pk) (T ·.1.1.1) (known pair ·.2)
  ⟨fun x => (a.messages x).map, fun x => (a.hashes x).map, a.tosses⟩
attribute [local irreducible] OnWire.reduce OnParts.reduce Law.Calls OnWire.compile tracked in
theorem moves_reduce : Moves k l (reduce Ξ pair r T A) := fun i => by
  let mv : MoulinUnaided.EngineWire.Move (rest C R M).face Φ → Bool | .key .. => false | x => OnWire.isMove x
  have inn {o : MoulinUnaided.EngineWire.Move (rest C R M).face Φ → Bool} {n} (ho : Fair (Sum.elim o fun _ => false)) (hG : ∀ x, o (.G x) = false)
      (hA : ∀ x, Law.Calls (Sum.elim (Sum.elim o fun _ => false) fun _ => false) (A x) n) (x) : Law.Calls o (unparted (inner Ξ pair T A) x) n :=
    via_calls (c := Sum.elim o fun _ => false) (by
      rintro (_ | ⟨_ | _, _⟩)
      all_goals refine Prog.Calls.law ?_
      exacts [⟨le_rfl, fun _ => trivial⟩, ⟨(congrArg Bool.toNat (hG _)).le, fun _ => trivial⟩,
        ⟨(congrArg Bool.toNat (hG _)).le, fun _ => trivial⟩])
      (Law.calls_map.2 (law_tracked Ξ ho hA x))
  have same := OnParts.reduce_same (r := r) (inner Ξ pair T A) i
  have a := inn (o := OnWire.isOracle) ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (fun _ => rfl) fun x =>
    law_of_le (by rintro ((_ | _) | _) <;> exact id) (c.oracles x)
  have b := inn (o := mv) ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (fun _ => rfl) fun x =>
    law_of_le (by rintro (((_ | _ | _ | _ | _ | _ | _) | _) | _) <;> first | exact id | exact nofun) (c.moves x)
  exact ⟨OnParts.calls_same (OnParts.replies P.ν) same (OnWire.reduce_calls (t := false) (fun _ => rfl) (fun i => one_mul k ▸
      OnWire.calls_compile (k := 1) (fun x => by rcases x with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> exact le_rfl) a i) i),
    OnParts.calls_same (OnParts.replies P.ν) same (Law.calls_mono (OnWire.reduce_calls (c := (!Move.isOracle ·)) (t := true) (fun _ => rfl)
      (fun i => OnWire.calls_compile (k := 2) (fun x => by
        rcases x with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> first | exact le_rfl | exact one_le_two | exact Nat.zero_le _) b i) i)
      (Nat.mul_div_le _ _))⟩

end Glaze.Game.OnKeys
