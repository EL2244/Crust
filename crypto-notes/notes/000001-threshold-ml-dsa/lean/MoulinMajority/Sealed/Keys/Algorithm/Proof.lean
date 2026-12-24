import MoulinMajority.Sealed.Keys.Algorithm.Statement
import MoulinMajority.Sealed.Keys.Proof.CountsGains
import MoulinMajority.Sealed.Algorithm.Proof
import MoulinMajority.LateNames.Light.Proof
/-! # The shape of the reduction for key runs -/
noncomputable section
namespace MoulinMajority.Sealed.Keys.Shape
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sealed.Shape (source Single single_source pay_serve)
variable {G : Setup} {α : Type} {W : Wire G}

abbrev Kept (G : Setup) := List ((Label × Mark × Dig × Party G) × Stream) × List (Dig × Party G × Party G × Mark) × List ((Party G × Ct) × Short) × Shelf G
def lifted (p : Cells G α) : Under G α := p.via fun c => .ask (.inr (.inl c)) .ret
/-- The private point that a call at a further point meets. -/
def met (l : List ((Party G × Ct) × Short)) : (x : More G) → {c : Extra G // c.Ans = x.Ans}
  | .half k i j h => if ((j, h.from i j), k) ∈ l then ⟨.half i j h, rfl⟩ else ⟨.base (.half k i j h), rfl⟩
  | x => ⟨.base x, rfl⟩
def asked {β : Type} (c : {c : Extra G // c.Ans = β}) : Under G β := .ask (Sum.inr (Sum.inr c.1)) fun r => .ret (cast c.2 r)
def routine (t : Kept G) : (x : Threshold.Move (layered W)) → Under G x.Reply
  | .oracle (.inl (.inl z)) => .ask (Sum.inl (Move.online (.ora z))) .ret
  | .oracle (.inl (.inr x)) => lifted (source (t.1, t.2.1, t.2.2.2) x)
  | .oracle (.inr x) => asked (met t.2.2.1 x)
  | .step .. | .corrupt _ | .ideal .. => .ret none
theorem host_eq (s : (Books W × Dict G) × Shelf G) (x) (u : Threshold.Move.isOracle x) :
    (unlayer W).host x s = (·, s) <$> routine (s.1.1.pads, s.1.1.left, s.1.1.learnt, s.2) x := by
  have aided (x : Point G) : (fun r : (_ × Books W × Dict G) × Shelf G => (r.1.1, r.1.2, r.2)) <$> (((fun r : (_ × Books W) × Dict G => (r.1.1, r.1.2, r.2)) <$>
      ((·, s.1.1) <$> aid (.ask x)).serve (translate false) s.1.2).serve route s.2) = (·, s) <$> lifted (s.2.ask x) := by
    show _ <$> ((((·, s.2) <$> s.2.ask x).via _) >>= _) = _
    unfold lifted
    generalize s.2.ask x = p
    induction p with
    | ret => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask y k ih => exact congrArg (Prog.ask _) (funext ih)
  rcases x with ((z | x) | x) | _ | _ | _ <;> try cases u
  · rfl
  · cases x with
    | cover l y v i => simp only [unlayer, front, inFront, Books.ask, routine, source]; cases s.1.1.pads.lookup (l, y, v, i) <;> rfl
    | markHash v j i y => simp only [unlayer, front, inFront, Books.ask, routine, source]; split_ifs <;> rfl
    | _ => exact aided _
  · cases x with
    | half k i j h => simp only [unlayer, front, inFront, Books.more, routine, met]; split_ifs <;> rfl
    | _ => rfl
/-- The calls of oracles, below or private, that a call of the books causes. -/
def cost : Call G → ℕ
  | .inl x => x.1.isOra.toNat
  | .inr (.inl x) => Sealed.Shape.cost (G := G) (.inr x)
  | .inr (.inr _) => 2
theorem pay_all {p : Calls G α} {n P} (h : Pay cost p n P) (s) :
    Pay (fun x => (Sum.elim Move.isOra (fun _ : Cell G ⊕ Extra G => true) x).toNat) (p.serve route s) n fun y => P y.1 := h.serve (fun x s => by
  rcases x with x | x | x
  exacts [.ask (Sum.inl x.1) _ le_rfl fun _ => trivial, (pay_serve x s).via fun y => .ask (Sum.inr (Sum.inl y)) id le_rfl fun _ => trivial,
    .ask (Sum.inr (Sum.inr x)) _ one_le_two fun _ => trivial]) s
theorem reads (pick : Pick G α) : (unlayerBy W pick).Reads Threshold.Move.isOracle Move.isOra (fun s => (s.1.1.pads, s.1.1.left, s.1.1.learnt, s.2)) routine (max · 1) := by
  refine ⟨host_eq, fun t x k u => ?_⟩
  rcases x with ((z | x) | x) | _ | _ | _ <;> try cases u
  · exact And.intro rfl ⟨le_max_left .., fun _ => trivial⟩
  · rw [routine]
    obtain ⟨_, e⟩ | ⟨c, _, e⟩ := single_source (t.1, t.2.1, t.2.2.2) x <;> rw [e]
    exacts [trivial, And.intro (le_max_right ..) fun _ => trivial]
  · exact And.intro (le_max_right ..) fun _ => trivial
theorem paced (pick : Pick G α) (ok : G.Ok) :
    Paced (unlayerBy W pick) Threshold.Move.isOracle (Sum.elim Move.isOra fun _ => true) (fun _ s => s.1.1.Fit fun _ => True) 0 (1564 * G.n + 435598) (fun _ => 0) ∧
    Paced (unlayerBy W pick) Threshold.Move.isOracle (onBelow (!Move.isOra ·)) (fun _ s => s.1.1.Fit fun _ => True) 0 1926 fun _ => 1 := by
  have z (x : Move G) (o) (n : ¬ x.isOra) : cost (.inl (x, o)) ≤ 0 := by simp only [cost]; simpa using n
  have h : Dues (G := G) cost (fun _ => True) 1 0 2 := ⟨fun x => z x _, fun _ _ _ _ _ => z _ _ nofun, fun _ => le_rfl,
    fun x n => by cases x <;> first | exact le_rfl | exact n.elim, fun _ _ => le_rfl, fun _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl,
    fun _ _ _ => le_rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => le_rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have h' := dues_of (G := G) (Sum.elim (fun y => !y.1.isOra) fun _ => false) (o := 0) (m := 1) (e := 0) (fun _ => le_rfl) (fun _ _ _ => Bool.toNat_le _)
    (fun _ => le_rfl) (fun _ => le_rfl) fun _ _ => rfl
  have f₁ : fee G 1 (3 * 0) 2 = 1564 * G.n + 435598 := by unfold fee; omega
  have f₂ : fee G 0 (3 * 1) 0 = 1926 := by simp [fee]
  exact ⟨⟨fun _ => (Pay.map _ (pay_all (pay_first h) _)).spends (by omega) fun _ _ v _ => v,
      fun x s _ u v => (Pay.map _ (pay_all (pay_front h ok x u v) _)).spends (by omega) fun _ _ v _ => v,
      fun f s _ _ => (Pay.map (T := fun _ => True) _ (pay_all (pay_last (pick := pick) h f s.1.2) s.2)).calls, fun _ _ v => v⟩,
    ⟨fun _ => (Pay.map _ (pay_route (!Move.isOra ·) (pay_first h') _)).spends (by omega) fun _ _ v _ => v,
      fun x s _ u v => (Pay.map _ (pay_route (!Move.isOra ·) (pay_front h' ok x u v) _)).spends (by omega) fun _ _ v _ => v,
      fun f s _ _ => (Pay.map (T := fun _ => True) _ (pay_route (!Move.isOra ·) (pay_last (pick := pick) h' f s.1.2) s.2)).calls, fun _ _ v => v⟩⟩
theorem more_kind (x : More G) : x.Ans ∈ kinds := by cases x <;> simp [kinds, Sealed.kinds]
theorem extra_kind (c : Extra G) : c.Ans ∈ kinds := by
  cases c with
  | base x => exact more_kind x
  | _ => simp [kinds, Sealed.kinds]
theorem flat_extra : Flat (Extra.law (G := G)) := fun c => by
  cases c with
  | base x => cases x <;> exact ⟨_, inferInstance, rfl⟩
  | _ => exact ⟨_, inferInstance, rfl⟩
theorem behind (pick : Pick G α) (ok : G.Ok) {I' Q' β T : Type} {R' : Q' → Type}
    {L : Common.Layer Unit (Move.Reply (G := G)) Win I' R' β} {o' F} {data : L.σ → T} {fits} (h : KeyOnly.Shape L o' F data fits) (sm' : Small o' R') :
    ∃ ans, Growing ((unlayerBy W pick).comp L) Threshold.Move.isOracle o' (fun A => F ((unlayerBy W pick).run A))
      (fun s => ((s.1.1.1.pads, s.1.1.1.left, s.1.1.1.learnt, s.1.2), data s.2)) (fun _ d => fits d.2) ans kinds 1 (calls G) 1 := by
  have sm := (KeyOnly.shapes G 0).1
  have up {β : Type} (m : β ∈ Sealed.kinds) : β ∈ kinds := List.mem_append_left _ m
  obtain ⟨run, ⟨ans, Inv, r, st, ft, -⟩, u, fw⟩ := h
  have low : Paced L Move.isOra (Sum.elim o' fun _ => true) (fun _ => Inv) 4522 4522 fun _ => 4522 :=
    ⟨st.first, fun x s _ => st.host x s, fun a s _ => st.last a s, fun _ _ v => v⟩
  have all := Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ L _ _ _ _ _ r).1 (paced (W := W) pick ok).1 (paced pick ok).2 low
  have e : (fun A => F ((unlayerBy W pick).run A)) = ((unlayerBy W pick).comp L).run := funext fun A => (run _).trans (Hop.composes ..).symm
  rw [e]
  refine ⟨_, grows_layer _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ d => fits d.2) _ kinds _ _ 1 (Made.reads_comp (reads pick) r)
    ((paced_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (calls G) fun N => ?_).1 _ _ _ all fun _ s v => ft _ v.2)
    ⟨fun | .inl (.inl z) => Sealed.Shape.flat_cell z | .inl (.inr z) => flat_extra z | .inr z => u.1 z,
      fun | .inl (.inl z) => up (Sealed.Shape.cell_kind z) | .inl (.inr z) => extra_kind z | .inr z => up (List.mem_append_left _ (u.2 z))⟩
    (Hop.small_of_kinds kinds (fun β m => (List.mem_append.1 m).elim (fun m => (List.mem_append.1 m).elim (sm.1 β) fun m => ?_) fun m => ?_) fun x h => ?_) sm'
    (.inr (.inr ⟨KeyOnly.Forwards.comp (fun x s h => ?_) fw, le_rfl⟩))⟩
  · simp only [calls, max_self, Nat.mul_one, Nat.mul_comm 1926]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> infer_instance
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> infer_instance
  · rcases x with ((z | z) | z) | _ | _ | _ <;> try cases h
    exacts [up (List.mem_append_left _ (sm.2 (.online (.ora z)) rfl)), up (Sealed.Shape.point_kind z), more_kind z]
  · rw [show (unlayerBy W pick).host x s = _ from host_eq s x h]
    rcases x with ((z | z) | z) | _ | _ | _ <;> try cases h
    · exact .inr ⟨.inl (.online (.ora z)), rfl, rfl, rfl⟩
    · rw [routine]
      obtain ⟨_, e⟩ | ⟨c, e', e⟩ := single_source (s.1.1.pads, s.1.1.left, s.2) z <;> rw [e]
      exacts [.inl ⟨_, rfl⟩, .inr ⟨.inr (.inl c), e', rfl, rfl⟩]
    · exact .inr ⟨.inr (.inr (met s.1.1.learnt z).1), (met s.1.1.learnt z).2, rfl, rfl⟩
theorem algorithm : ForgerIsAlgorithm := fun G W κ ok => by
  have a := behind (W := W) (passedOn G) ok (KeyOnly.shapesL G κ false).1 (Hop.small_const Common.Out)
  exact a
theorem light : LightForgerIsAlgorithm := fun G W κ ok => by
  have a := behind (W := W) (passedOn G) ok ((LightSimulator.servesLate G ok).2 κ false).1.2 (Hop.small_const Common.Out)
  exact a
theorem finders : FindersAreAlgorithms := fun G W κ ok => by
  have a := behind (W := W) (fun same (a : Guess G) d l => a.win (d.place same l)) ok (KeyOnly.shapesL G κ true).2 (Hop.small_const _)
  have b := behind (W := W) (fun same (a : Guess G) d l => a.win (d.place same l)) ok ((LightSimulator.servesLate G ok).2 κ true).2.2 (Hop.small_const _)
  exact ⟨a, b⟩
open Sealed.Shape (circuit_of nma_tables sign_tables)
theorem forgerIn : ForgerInBound := fun G W κ A _ _ _ _ ok s c =>
  ⟨circuit_of (algorithm G W κ ok) s c fun _ => nma_tables,
    circuit_of (light G W κ ok) s c fun _ e => (LightSimulator.sameAdvantage G κ _ ok).symm.trans (nma_tables e)⟩
theorem recover_tables {B B' : Mat × Vec 6 Fq → Prog Bytes (fun _ => Out) Pair} (h : ∀ k, Quantum.SameOnTables (fun _ => true) (B k) (B' k)) :
    KeyOnly.recover B = KeyOnly.recover B' := by
  have key (p p' : Common.P Prop) (u : Quantum.SameOnTables (fun _ => true) p p') : Common.Pr p = Common.Pr p' := by
    rw [← Common.Ladder.rom_pr, ← Common.Ladder.rom_pr]
    exact Quantum.Lifting.pr_same (Quantum.Lifting.tabled_random (fun _ : Bytes => unif Out) fun _ => true) u
  exact key _ _ (Quantum.Lifting.same_bind (Quantum.Lifting.same_refl _) fun a => Quantum.Lifting.same_bind (Quantum.Lifting.same_refl _) fun _ =>
    Quantum.Lifting.same_bind (h _) fun _ => Quantum.Lifting.same_refl _)
theorem finderIn : FinderInBound := fun G W κ pre A _ _ _ _ ok s c =>
  have same (B) : ∀ k, Quantum.SameOnTables (fun _ => true) ((LightSimulator.findingLate G true κ).run B k) (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B) k) :=
    fun k σ h s _ => ((LightSimulator.servesLate G ok).2 κ true).2.1 B k σ h s
  ⟨circuit_of (finders G W κ ok).1 s c fun _ e => ⟨congrArg (· + _) (sign_tables e), recover_tables e⟩,
    circuit_of (finders G W κ ok).2 s c fun _ e => ⟨congrArg (· + _) ((sign_tables (same _)).symm.trans (sign_tables e)),
      (recover_tables (same _)).symm.trans (recover_tables e)⟩⟩
end MoulinMajority.Sealed.Keys.Shape
