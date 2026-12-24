import MoulinUnaided.Witness.EngineWireTools
import MoulinUnaided.Proof.EngineWire.Real
import Common.Channels.Proof.Twin
import Common.Threshold.Proof.Simulate
/-! # A run on real messages begins, and the inputs of the hash have codes -/
noncomputable section
namespace MoulinUnaided.EngineWire.Witness
open Common Common.Channels Moulin.Engine Classical Function Finset
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {F : Face G} {Γ : Suite G}

/-- The 512 binary digits of a piece, in the group of exclusive or. -/
def digits (x : Piece) (i : Fin 512) : ZMod 2 := (x.val.testBit i).toNat
/-- The adversary starts a key generation at party `j` and lists the nonces. It wins if both moves give a message. -/
def opener (j : Party G) (ρ : ℕ) : Attacker F Γ Bool := fun _ => .ask (.start j ⟨.make ρ⟩) fun b =>
  .ask (.begin 0 fun i => if i = j then .inl 0 else .inr 0) fun m => .ret (b && m.isSome)
/-- The inputs of the hash have an injective encoding in bytes, so the term for collisions can be small. -/
def Encodes : Prop := ∀ G : Setup, ∃ code : (Name G ⊕ Piece × Common G) ⊕ Common G → Bytes, Injective code
/-- **A run begins.** In the real game an honest party starts and sends its first message. -/
def Begins : Prop := ∀ (G : Setup) (F : Face G) (K : After F Bool) (ρ : Rules G) (Γ : Suite G) (L : Limits) j,
  (∀ a w, K.last a w = pure a) → (⟨.make L.first⟩ : Task G).Ok → j ∈ G.on L.first \ G.C → 0 < ρ.nb → 0 < G.R → 0 < L.tries →
  chance ρ L K (opener (Γ := Γ) j L.first) = 1

theorem digits_bijective : Bijective digits := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ZMod.val_injective _ (Nat.eq_of_testBit_eq fun b => ?_), ?_⟩
  · by_cases h : b < 512
    · have := congrFun e ⟨b, h⟩
      simp only [digits] at this
      revert this
      cases x.val.testBit b <;> cases y.val.testBit b <;> decide
    · have small (z : Piece) : z.val.testBit b = false := Nat.testBit_lt_two_pow
        (((ZMod.val_lt z).trans_eq (by unfold pieces; rfl)).trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 h)))
      rw [small, small]
  · rw [card_piece, Fintype.card_fun, ZMod.card, Fintype.card_fin]
instance : Countable O := (AdjoinRoot.powerBasis' (cyc_monic (n := 16384) (by omega))).basis.equivFun.injective.countable
deriving instance Countable for Moulin.Engine.Kind
deriving instance Countable for Moulin.Engine.Task
instance : Countable (Body G) := Injective.countable (f := fun b : Body G => (b.ring, b.pr, b.cells, b.vals, b.y)) fun a b e => by
  cases a; cases b; cases e; rfl
instance : Countable (Common G) := Injective.countable (f := fun b : Common G => (b.body, b.nonces, b.aux, b.handle)) fun a b e => by
  cases a; cases b; cases e; rfl
theorem encodes : Encodes := fun G => by
  obtain ⟨n, hn⟩ := Countable.exists_injective_nat ((Name G ⊕ Piece × Common G) ⊕ Common G)
  exact ⟨fun x => List.replicate (n x) 0, fun x y e => hn (by simpa using congrArg List.length e)⟩

theorem leaves_via {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} {P : β → Prop} {p : Prog Q R β} (hp : Leaves P p)
    (h : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw d k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) (h x)) fun r _ => ih r (hp r)
theorem ofCoins_seq {Q β γ : Type} {R : Q → Type} (p : Coin.Prog Q R β) (f : β → Coin.Prog Q R γ) :
    ofCoins (p >>= f) = ofCoins p >>= fun a => ofCoins (f a) := by
  induction p with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.draw _) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
/-- The program sends nothing. -/
def Quiet {β : Type} : PartyProg G β → Prop
  | .ret _ => True | .coin _ k => ∀ i, Quiet (k i) | .ask (.draw _) k => ∀ z, Quiet (k z) | .ask (.send _) _ => False
section
variable {β γ : Type}
theorem Quiet.bind {p : PartyProg G β} {f : β → PartyProg G γ} (h : Quiet p) (h' : ∀ b, Quiet (f b)) : Quiet (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | coin n k ih => exact fun i => ih i (h i)
  | ask x k ih => cases x; exacts [fun z => ih z (h z), h]
theorem Quiet.each {n : ℕ} {p : Fin n → PartyProg G β} (h : ∀ i, Quiet (p i)) : Quiet (each n p) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem Quiet.family {ι : Type} [Fintype ι] {p : ι → PartyProg G β} (h : ∀ i, Quiet (p i)) : Quiet (family p) :=
  (Quiet.each fun _ => h _).bind fun _ => trivial
theorem Quiet.elt {d : ℕ} {p : PartyProg G ℤ} (h : Quiet p) : Quiet (elt d p) := (Quiet.each fun _ => h).bind fun _ => trivial
theorem Quiet.ite {c : Prop} {i : Decidable c} {p p' : PartyProg G β} (h : Quiet p) (h' : Quiet p') : Quiet (if c then p else p') := by
  split <;> assumption
theorem unif_quiet (β : Type) [Fintype β] [Nonempty β] : Quiet (Coin.unif β : PartyProg G β) := fun _ => trivial
theorem advance_left (e : Bool) {p : PartyProg G β} (h : Quiet p) : Leaves (·.isLeft) (ofCoins (advance (F := F) e p)) := by
  induction p with
  | ret a => rfl
  | coin n k ih => exact fun i => ih i (h i)
  | ask x k ih => cases x; exacts [fun z => ih z (h z), h.elim]
end
theorem quiet_pure {β : Type} (b : β) : Quiet (pure b : PartyProg G β) := trivial
theorem quiet_draw (l) : Quiet (draw (G := G) l) := fun _ => trivial
theorem quiet_below (n) : Quiet (Moulin.Engine.below n : PartyProg G ℤ) := fun _ => trivial
theorem quiet_interval (n) : Quiet (interval (G := G) n) := fun _ => trivial
attribute [local irreducible] Quiet family elt draw Moulin.Engine.below Moulin.Engine.interval Coin.unif in
theorem drawn_quiet (j : Party G) : Quiet (drawn j) := by
  have s : Quiet (secrets j .small) := Quiet.bind (.family fun _ => .ite (.elt (quiet_draw _)) (quiet_pure _)) fun _ =>
    Quiet.bind (.family fun _ => .ite (.elt (quiet_draw _)) (quiet_pure _)) fun _ => quiet_pure _
  have l : Quiet (drawLoose (G := G)) := by
    unfold drawLoose
    exact Quiet.bind (@unif_quiet G _ (_) (_)) fun _ => Quiet.bind (.family fun _ => quiet_draw _) fun _ => quiet_pure _
  unfold drawn
  refine s.bind fun ⟨_, _⟩ => ?_
  exact .bind (.family fun _ => .elt (quiet_draw _)) fun _ => .bind (.family fun _ => .elt (quiet_draw _)) fun _ =>
    .bind (.family fun _ => .elt (quiet_draw _)) fun _ => .bind (.family fun _ => .family fun _ => quiet_draw _) fun _ =>
    .bind (.family fun _ => .family fun _ => quiet_interval _) fun _ => .bind (.family fun _ => .family fun _ => quiet_draw _) fun _ =>
    .bind (.family fun _ => .elt (quiet_below _)) fun _ => l.bind fun _ => quiet_pure _
theorem started (ρ : Rules G) (s : Crs G) {c : ℕ} {j : Party G} (W) (ht : (⟨.make c⟩ : Task G).Ok) (hj : j ∈ G.on c \ G.C)
    (hn : 0 < ρ.nb) (hR : 0 < G.R) : Leaves (fun r => r.1.isSome ∧ ∃ a, r.2.runs = [a] ∧ a.party = j)
      (ofCoins (parties (F := F) ρ s (.start j ⟨.make c⟩ W) ⟨[], [], 0⟩)) := by
  have o : j ∈ Task.old (G := G) ⟨.make c⟩ := (mem_sdiff.1 hj).1
  rw [parties, Parties.run, answer, if_pos ⟨ht, mem_sdiff.2 ⟨mem_union_left _ o, (mem_sdiff.1 hj).2⟩, hn, fun _ => hR⟩]
  erw [ofCoins_seq, ofCoins_seq]
  refine Leaves.bind (Leaves.bind (advance_left _ (drawn_quiet j)) fun x hx => ?_) fun r hr => hr
  rcases x with x | _
  swap; · cases hx
  dsimp only
  rw [if_pos o, show (real ρ s : Mode F).code = fun _ D => D.party from rfl, ite_self]
  exact ⟨rfl, _, rfl, rfl⟩
attribute [local irreducible] crs drawn in
set_option maxRecDepth 4000 in
theorem begins : Begins := fun G F K ρ Γ L j hK ht hj hn hR hL => by
  have one {Q : Type} {R : Q → Type} (E : Env Q R) {p : Prog Q R Prop} (h : Leaves id p) : E.Pr p = 1 := by
    rw [Env.pr_eq_mean, show mean E.start (fun s => mean (lawWith E.answer p s) fun r => ind r.1) = 1 from (mean_congr _ fun s _ =>
      (mean_congr _ fun r hr => ind_pos (lawWith_leaves h s r hr)).trans (mean_const ..)).trans (mean_const ..)]
    rfl
  have any {Q β : Type} {R : Q → Type} (p : Prog Q R β) : Leaves (fun _ => True) p := Leaves.of_forall (fun _ => trivial) p
  unfold chance toPrf openGame
  refine one _ (Leaves.map _ (leaves_served (leaves_via (Leaves.bind (any _) fun s _ => Leaves.bind (any _) fun y _ =>
    Leaves.bind (P := fun r => r.1 = true) ?_ fun r hr => ?_) _) _ _))
  swap
  · dsimp only; rw [hK]; exact hr
  have look {β} {P} (f : List (Party G × Digest G × Option Echo) → Code F Γ β) (z : (Parties G × K.σ) × Named Γ × Tosses.State Γ.plan) (h : Leaves P ((f (z.1.1.runs.map fun a : Run G => (a.party, a.dg, a.wait.bind (·.1)))).serve
      (below ρ s K) z)) : Leaves P ((op .look >>= f).serve (below ρ s K) z) := h
  rw [wired, serve_map]
  refine Leaves.map _ ?_
  erw [Prog.serve_bind]
  refine Leaves.bind (P := fun r => r.1.1 = true ∧ r.1.2.nonces 0 = none ∧ ∃ a, r.2.1.1.runs = [a] ∧ a.party = j) (look _ _ ?_)
    fun r ⟨h1, h2, a, h3, h4⟩ => ?_
  · beta_reduce
    rw [show Desk.matrices L s.W _ ⟨.make L.first⟩ = some s.W from if_pos rfl]
    dsimp only
    rw [if_pos (by exact fun _ => hL)]
    erw [Prog.serve_bind]
    refine Leaves.bind (P := fun r => r.1.isSome ∧ ∃ a, r.2.1.1.runs = [a] ∧ a.party = j) (Leaves.bind (Leaves.map _
      (leaves_via (leaves_served (started ρ s s.W ht hj hn hR) _ _) _)) fun _ h => h) fun r hr => ?_
    obtain ⟨_ | m, z⟩ := r
    · cases hr.1
    · exact ⟨rfl, rfl, hr.2⟩
  · erw [Prog.serve_bind]
    refine Leaves.bind (P := fun u => u.1.1.isSome) (look _ _ ?_) fun u hu => by
      show (r.1.1 && u.1.1.isSome) = true
      rw [h1, hu]; rfl
    beta_reduce
    rw [h3]
    dsimp only [List.map, List.getElem?_cons_zero]
    rw [if_pos (by exact ⟨h2, if_pos h4, fun i k e => by split_ifs at e <;> cases e; exact Nat.one_pos⟩)]
    erw [Prog.serve_bind]
    exact Leaves.bind (any _) fun _ _ => rfl
end MoulinUnaided.EngineWire.Witness
