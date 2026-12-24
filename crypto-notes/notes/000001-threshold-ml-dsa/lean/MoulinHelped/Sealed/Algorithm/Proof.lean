import MoulinHelped.Sealed.Algorithm.Statement
import MoulinHelped.Sealed.Proof.Secret
import MoulinHelped.Proof.KeyOnly.RowTop
import MoulinHelped.Probed.Proof.Light
import Common.Hops.Proof.Reduction
import Common.Hops.Proof.Paced
import Quantum.Lift.Proof.Ladder
import Quantum.Lift.Proof.Mixture
import Common.Ladder.Proof.Law
/-! # The shape of the reduction -/
noncomputable section
namespace MoulinHelped.Sealed.Shape
open MoulinMajority
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinHelped.Sessions (types Room Mac)
variable {G : Setup} {V α : Type} {D : Form G V} {n₀ M₀ S₀ M : ℕ}

abbrev Kept (G : Setup) := List ((Label × Mark × Dig × Party G) × Stream) × List (Dig × Party G × Party G × Mark) × Shelf G
abbrev Under (G : Setup) := Prog (Move G ⊕ Cell G) (Two Move.Reply Cell.Ans)
def lifted (p : Cells G α) : Under G α := p.via fun c => .ask (.inr c) .ret
def source (t : Kept G) : (x : Point G) → Cells G x.Ans
  | .cover l y v i => (t.1.lookup (l, y, v, i)).elim (read (.base (.cover l y v i))) pure
  | .markHash v j i y => if (v, j, i, y) ∈ t.2.1 then read (.markHash v j i) else read (.base (.markHash v j i y))
  | x => t.2.2.ask x
def routine (t : Kept G) : (x : Threshold.Move (layered D)) → Under G x.Reply
  | .oracle (.inl z) => .ask (Sum.inl (Move.online (.ora z))) .ret
  | .oracle (.inr x) => lifted (source t x)
  | .step .. | .corrupt _ => .ret none
  | .ideal _ x => x.elim
/-- A value, or the answer of one cell. -/
def Single (p : Cells G α) : Prop := (∃ r, p = .ret r) ∨ ∃ (c : Cell G) (e : c.Ans = α), p = .ask c fun r => .ret (cast e r)
theorem single_read (c : Cell G) : Single (read c) := .inr ⟨c, rfl, rfl⟩
theorem single_source (t : Kept G) (x : Point G) : Single (source t x) := by
  cases x with
  | cover l y v i => rw [source]; cases t.1.lookup (l, y, v, i); exacts [single_read _, .inl ⟨_, rfl⟩]
  | markHash v j i y => rw [source]; split_ifs <;> exact single_read _
  | streams rk a b =>
    show Single (t.2.2.ask _)
    rw [Shelf.ask]; cases List.find? _ t.2.2.keys with
    | none => exact single_read _
    | some z => dsimp only [Option.elim]; cases t.2.2.streams.lookup (z.1, a, b); exacts [single_read _, .inl ⟨_, rfl⟩]
  | bindKey => show Single (t.2.2.ask _); rw [Shelf.ask]; cases List.find? _ t.2.2.keys <;> exact single_read _
  | bindSeed y n i c => show Single (t.2.2.ask _); rw [Shelf.ask]; cases t.2.2.seed y i c <;> exact single_read _
  | dither y rid salt i c =>
    show Single (t.2.2.ask _)
    rw [Shelf.ask]; cases t.2.2.seed y i c with
    | none => exact single_read _
    | some z =>
      dsimp only [Option.elim]; split_ifs
      · rw [Shelf.dither]; cases t.2.2.dithers.lookup (z, salt, c); exacts [single_read _, .inl ⟨_, rfl⟩]
      · exact single_read _
  | _ => exact single_read _
theorem host_eq (s : Books D × Shelf G) (x) (u : Threshold.Move.isOracle x) :
    (unlayer D).host x s = (·, s) <$> routine (s.1.pads, s.1.left, s.2) x := by
  have aided (x : Point G) : (fun r : (_ × Books D) × Shelf G => (r.1.1, r.1.2, r.2)) <$> (((·, s.1) <$> aid (.ask x)).serve route s.2) =
      (·, s) <$> lifted (s.2.ask x) := by
    show _ <$> ((((·, s.2) <$> s.2.ask x).via _) >>= _) = _
    unfold lifted
    generalize s.2.ask x = p
    induction p with
    | ret => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask y k ih => exact congrArg (Prog.ask _) (funext ih)
  rcases x with (z | x) | _ | _ | _ <;> try cases u
  · rfl
  cases x with
  | cover l y v i => simp only [unlayer, front, Books.ask, routine, source]; cases s.1.pads.lookup (l, y, v, i) <;> rfl
  | markHash v j i y => simp only [unlayer, front, Books.ask, routine, source]; split_ifs <;> rfl
  | _ => exact aided _
/-- The calls of oracles, below or private, that a call of the books causes. -/
def cost : Call G → ℕ
  | .inl x => x.1.isOra.toNat
  | .inr (.cell _) | .inr (.ask _) | .inr (.bindKey ..) | .inr (.showKey ..) | .inr (.bindSeed ..) | .inr (.dither ..) => 2
  | .inr (.setStreams _ a b _) => if a < b then 2 else 0
  | .inr _ => 0
theorem pay_read (c : Cell G) {n} (h : 1 ≤ n) : Pay (fun _ => 1) (read c) n fun _ => True := .ask c id h fun _ => trivial
theorem Single.pay {p : Cells G α} (h : Single p) : Pay (fun _ => 1) p 2 fun _ => True := by
  obtain ⟨_, rfl⟩ | ⟨c, e, rfl⟩ := h
  exacts [.ret trivial, .ask c _ one_le_two fun _ => trivial]
theorem pay_serve (x : Aid G) (u : Shelf G) : Pay (fun _ => 1) (x.serve u) (cost (.inr x)) fun _ => True := by
  cases x with
  | cell c => exact .map _ (pay_read c one_le_two)
  | ask x =>
    refine .map _ ?_
    have := (single_source ([], [], u) x).pay
    cases x <;> first | exact pay_read _ one_le_two | exact this
  | bindKey => rw [Aid.serve]; split_ifs; exacts [.map _ (pay_read _ one_le_two), .ret trivial]
  | showKey => rw [Aid.serve]; split_ifs; exacts [.map _ (pay_read _ one_le_two), .ret trivial]
  | bindSeed =>
    rw [Aid.serve]; split_ifs
    exacts [Pay.bind (n := 1) (m := 1 + 0) (pay_read _ le_rfl) fun _ _ => Pay.bind (pay_read _ le_rfl) fun _ _ => .ret trivial, .ret trivial]
  | dither x salt c =>
    rw [Aid.serve]; split_ifs
    swap; · exact .ret trivial
    refine .map _ ?_
    rw [Shelf.dither]; cases u.dithers.lookup (x, salt, c); exacts [pay_read _ one_le_two, .ret trivial]
  | setStreams => rw [Aid.serve, cost]; refine .map _ ?_; split_ifs; exacts [.map _ (pay_read _ one_le_two), .ret trivial]
  | setDither => rw [Aid.serve]; split_ifs; exacts [.ret trivial, .map _ fun _ _ => trivial]
  | _ => exact .ret trivial
theorem pay_all {p : Calls G α} {n P} (h : Pay cost p n P) (s) :
    Pay (fun x => (Sum.elim Move.isOra (fun _ : Cell G => true) x).toNat) (p.serve route s) n fun y => P y.1 := h.serve (fun x s => by
  rcases x with x | x
  exacts [.ask (Sum.inl x.1) _ le_rfl fun _ => trivial, (pay_serve x s).via fun y => .ask (Sum.inr y) id le_rfl fun _ => trivial]) s
theorem reads (pick : Pick D α Win) : (unlayerBy D pick).Reads Threshold.Move.isOracle Move.isOra (fun s => (s.1.pads, s.1.left, s.2)) routine (max · 1) := by
  refine ⟨host_eq, fun t x k u => ?_⟩
  rcases x with (z | x) | _ | _ | _ <;> try cases u
  · exact And.intro rfl ⟨le_max_left .., fun _ => trivial⟩
  · rw [routine]
    obtain ⟨_, e⟩ | ⟨c, _, e⟩ := single_source t x <;> rw [e]
    exacts [trivial, And.intro (le_max_right ..) fun _ => trivial]
theorem paced (pick : Pick D α Win) (ok : G.Ok) (room : Room D.driver n₀ M₀ S₀ M) :
    Paced (unlayerBy D pick) Threshold.Move.isOracle (Sum.elim Move.isOra fun _ => true) (fun _ s => s.1.Fit fun _ => True) n₀ (260 * G.n + 68878) (fun _ => 0) ∧
    Paced (unlayerBy D pick) Threshold.Move.isOracle (onBelow (!Move.isOra ·)) (fun _ s => s.1.Fit fun _ => True) (M₀ + 1) 388 fun _ => 1 := by
  have h : Fees (G := G) cost (fun _ => True) 1 0 2 := by
    constructor <;> intros <;> first | exact le_rfl | rfl | (simp only [cost]; simp_all [apart])
  have h' := fees_of (G := G) (Sum.elim (fun y => !y.1.isOra) fun _ => false) (o := 0) (m := 1) (e := 0) (fun _ => le_rfl) (fun _ _ _ => Bool.toNat_le _)
    (fun _ => le_rfl) fun _ _ => rfl
  have f₁ : fee G 1 0 2 = 260 * G.n + 68878 := by unfold fee; omega
  have f₂ : fee G 0 1 0 = 388 := by simp [fee]
  exact ⟨⟨fun _ => (Pay.map _ (pay_all (pay_first h (pay_driver room.2.1)) _)).spends (by omega) fun _ _ v _ => v,
      fun x s _ u v => (Pay.map _ (pay_all (pay_front h ok x u v) _)).spends (by omega) fun _ _ v _ => v,
      fun f s _ _ => (Pay.map (T := fun _ => True) _ (pay_all (pay_last (pick := pick) h f s.1) s.2)).calls, fun _ _ v => v⟩,
    ⟨fun _ => (Pay.map _ (pay_route (!Move.isOra ·) (pay_first h' (pay_driver room.2.2.1)) _)).spends (by omega) fun _ _ v _ => v,
      fun x s _ u v => (Pay.map _ (pay_route (!Move.isOra ·) (pay_front h' ok x u v) _)).spends (by omega) fun _ _ v _ => v,
      fun f s _ _ => (Pay.map (T := fun _ => True) _ (pay_route (!Move.isOra ·) (pay_last (pick := pick) h' f s.1) s.2)).calls, fun _ _ v => v⟩⟩
theorem point_kind (x : Point G) : x.Ans ∈ kinds := by
  cases x with
  | keyed _ u => cases u <;> simp [kinds]
  | _ => simp [kinds]
theorem cell_kind (c : Cell G) : c.Ans ∈ kinds := by
  cases c with
  | base x => exact point_kind x
  | _ => simp [kinds]
theorem flat_cell : Flat (Cell.law (G := G)) := fun c => by
  cases c with
  | base x =>
    cases x with
    | keyed _ u => cases u <;> exact ⟨_, inferInstance, rfl⟩
    | _ => exact ⟨_, inferInstance, rfl⟩
  | _ => exact ⟨_, inferInstance, rfl⟩
theorem behind (pick : Pick D α Win) (ok : G.Ok) (room : Room D.driver n₀ M₀ S₀ M) {I' Q' β T : Type} {R' : Q' → Type}
    {L : Common.Layer Unit (Move.Reply (G := G)) Win I' R' β} {o' F} {data : L.σ → T} {fits} (h : KeyOnly.Shape L o' F data fits) (sm' : Small o' R') :
    ∃ ans, Growing ((unlayerBy D pick).comp L) Threshold.Move.isOracle o' (fun A => F ((unlayerBy D pick).run A))
      (fun s => ((s.1.1.pads, s.1.1.left, s.1.2), data s.2)) (fun _ d => fits d.2) ans kinds 1 (calls G n₀ M₀) 1 := by
  have sm := (KeyOnly.shapes G 0).1
  obtain ⟨run, ⟨ans, Inv, r, st, ft, -⟩, u, fw⟩ := h
  have low : Paced L Move.isOra (Sum.elim o' fun _ => true) (fun _ => Inv) 4522 4522 fun _ => 4522 :=
    ⟨st.first, fun x s _ => st.host x s, fun a s _ => st.last a s, fun _ _ v => v⟩
  have all := Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ L _ _ _ _ _ r).1 (paced pick ok room).1 (paced pick ok room).2 low
  have e : (fun A => F ((unlayerBy D pick).run A)) = ((unlayerBy D pick).comp L).run := funext fun A => (run _).trans (Hop.composes ..).symm
  rw [e]
  refine ⟨_, grows_layer _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ d => fits d.2) _ kinds _ _ 1 (Made.reads_comp (reads pick) r)
    ((paced_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (calls G n₀ M₀) fun N => ?_).1 _ _ _ all fun _ s v => ft _ v.2)
    ⟨fun | .inl z => flat_cell z | .inr z => u.1 z, fun | .inl z => cell_kind z | .inr z => List.mem_append_left _ (u.2 z)⟩ (Hop.small_of_kinds kinds
      (fun β m => (List.mem_append.1 m).elim (sm.1 β) fun m => ?_) fun x h => ?_) sm'
    (.inr (.inr ⟨KeyOnly.Forwards.comp (fun x s h => ?_) fw, le_rfl⟩))⟩
  · simp only [calls, max_self, Nat.mul_one, Nat.mul_comm 388]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> infer_instance
  · rcases x with (z | z) | _ | _ | _ <;> try cases h
    exacts [List.mem_append_left _ (sm.2 (.online (.ora z)) rfl), point_kind z]
  · rw [show (unlayerBy D pick).host x s = _ from host_eq s x h]
    rcases x with (z | z) | _ | _ | _ <;> try cases h
    · exact .inr ⟨.inl (.online (.ora z)), rfl, rfl, rfl⟩
    rw [routine]
    obtain ⟨_, e⟩ | ⟨c, e', e⟩ := single_source (s.1.pads, s.1.left, s.2) z <;> rw [e]
    exacts [.inl ⟨_, rfl⟩, .inr ⟨.inr c, e', rfl, rfl⟩]
section
open MoulinMajority MoulinMajority.Reduction KeyOnly Moulin.Proof Moulin.Proof.Box
theorem shape_forger (κ : ℕ) : KeyOnly.Shape (forgingProbed G false κ) (fun _ => true) (fun A => KeyOnly.forger G.caps (innerProbed G false κ A))
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Chain.Written G.caps ·.2.2.2) := by
  refine ⟨fun A => ?_, KeyOnly.joined κ (leadsProbed false) (leads_for _) (made_solver (I' := (Shared.Gauss.Key × Mat) × Vec 6 Fq) _ _ (·.1) (·.1.2) (·.2))
    (fun _ => le_max_left ..) le_rfl, kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind)), ?_⟩
  · simp only [forgingProbed, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmedProbed]
    exact funext fun i => (forger_eq ..).symm
  · exact Forwards.comp (L := trimmedProbed G false) (passesProbed false)
      (.comp (passes_one _ κ) (.comp (L := coreFor _) (L' := solverFor _ _) (passes_core _) (passes_sis _)))
theorem shape_finder (κ : ℕ) : KeyOnly.Shape (Probed.finding G true κ) (fun _ => true) (fun A => KeyOnly.finder G.caps (innerProbed G true κ A))
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Chain.Written G.caps ·.2.2.2) := by
  refine ⟨fun A => ?_, KeyOnly.joined κ (leadsProbed true) (leads_low _) (made_solver (I' := Mat × Vec 6 Fq) _ _ (·.1) (·.1) (·.2))
    (fun _ => le_max_left ..) le_rfl, kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind)), ?_⟩
  · simp only [Probed.finding, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmedProbed]; rfl
  · exact Forwards.comp (L := trimmedProbed G true) (passesProbed true) (.comp (passes_one _ κ) (.comp (L' := solver _ _) (passes_core _) (passes_sis _)))
end
theorem algorithm : ForgerIsAlgorithm := fun G V D n₀ M₀ S₀ M κ ok room => by
  have a := behind (forged D) ok room (shape_forger κ) (Hop.small_const Common.Out)
  exact a
theorem light : LightForgerIsAlgorithm := fun G V D n₀ M₀ S₀ M κ ok room => by
  have a := behind (forged D) ok room (Probed.light G false κ ok).1.2 (Hop.small_const Common.Out)
  exact a
theorem solvers : SolversAreAlgorithms := fun G V D n₀ M₀ S₀ M κ ok room => by
  have a := behind (D := D) (fun (a : Guess) l b => a.win (placeIn b.log.pub.1 l.2.2)) ok room (shape_finder κ) (Hop.small_const _)
  have b := behind (D := D) (fun (a : Guess) l b => a.win (placeIn b.log.pub.1 l.2.2)) ok room (Probed.light G true κ ok).2.2 (Hop.small_const _)
  exact ⟨a, b⟩
theorem circuit_of {I Q α I' α' T : Type} {R : Q → Type} {L : Common.Layer I R α I' (fun _ : Bytes => Out) α'} {o F} {data : L.σ → T} {fits kinds own}
    (g : ∃ ans, Growing L o (fun _ => true) F data fits ans kinds 1 own 1) {A : Quantum.Attacker I Q R α} {q d h N} (s : Common.Sends o A.shadow N) (c : A.Caps o 1 q d h)
    {P} (hP : ∀ C, (∀ i, Quantum.SameOnTables (fun _ => true) (F A.shadow i) (C i)) → P C) : Circuit L A q d (own N + 1 * h) (F A.shadow) P := by
  obtain ⟨ans, -, -, -, -, -, -, all⟩ := g
  obtain ⟨W, f, g, code, side, alg⟩ := ((all A q d h N s).1 c).2
  exact ⟨W, f, g, code, side, fun b => ⟨alg b, let ⟨_, _, _, _, same⟩ := alg b; hP _ same⟩⟩
theorem nma_tables {B B' : Ladder.KeyOnly .rom} (h : ∀ k, Quantum.SameOnTables (fun _ => true) (B k) (B' k)) : World.rom.nma65 true B = World.rom.nma65 true B' :=
  (Quantum.Lifting.advantages.2.2.2 World.rom (fun _ => true) (Quantum.Lifting.advantages.1 _)).2.2.2.1 true _ 55 _ _ h
theorem forgerIn : ForgerInBound := fun G V D n₀ M₀ S₀ M κ A _ _ _ _ ok room s c =>
  ⟨circuit_of (algorithm G V D n₀ M₀ S₀ M κ ok room) s c fun _ => nma_tables,
    circuit_of (light G V D n₀ M₀ S₀ M κ ok room) s c fun _ e => (Sealed.light G V D κ A.shadow ok).symm.trans (nma_tables e)⟩
theorem sign_tables {pre} {B B' : Mat × Vec 6 Fq → Prog Bytes (fun _ => Out) Pair} (h : ∀ k, Quantum.SameOnTables (fun _ => true) (B k) (B' k)) :
    World.rom.nma65 true (Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => B (k.1.2, k.2)) =
      World.rom.nma65 true (Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => B' (k.1.2, k.2)) :=
  nma_tables fun k => Quantum.Lifting.same_bind (h (k.1.2, k.2)) fun _ => Quantum.Lifting.same_refl _
theorem finderIn : FinderInBound := fun G V D n₀ M₀ S₀ M κ pre _ _ _ _ _ ok room s c =>
  ⟨circuit_of (solvers G V D n₀ M₀ S₀ M κ ok room).1 s c fun _ e => ⟨congrArg (· + _) (sign_tables e), recover_tables e⟩,
    circuit_of (solvers G V D n₀ M₀ S₀ M κ ok room).2 s c fun _ e => ⟨(secretLight G κ _ pre ok).1.trans (congrArg (· + _) (sign_tables e)),
      (secretLight G κ _ pre ok).2.trans (recover_tables e)⟩⟩
end MoulinHelped.Sealed.Shape
