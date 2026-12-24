import MoulinUnaided.Statement.JoinedWhole
import MoulinUnaided.Proof.EngineWire.Whole
import MoulinUnaided.Proof.EngineWire.JoinTop
/-! # The whole network as one host, and the calls of the reduction -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.JoinedWhole
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Top Face Rules After Mid crs)
open EngineWire hiding Move Net Suite
open EngineWire.Join (netMark mark weight serve_weight)
section
variable {G : Engine.Setup} {F : Face G} {Γ : EngineWire.Suite G} {α β : Type} (Φ : Wider Γ) (L : Limits) (ρ : Rules G) (s : Crs G)
  (K : After F α)
theorem keys_inl {O H X Y κ : Type} {RO : O → Type} [Fintype κ] [Nonempty κ] (f : κ → X → Y) (p : Prog O RO β) (T : H → Option κ) :
    (p.via fun y => .ask (.inl y) .ret).serve (underKeys f) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem keys_atop (q : Lines F Γ β) (k : K.σ) (T) : (q.serve (atop K) k).serve (underKeys Φ.F) T =
    (fun r => ((r.1.1, r.2), r.1.2)) <$> (q.serve (underKeys Φ.F) T).serve K.around k := by
  induction q using Prog.induction_do generalizing k T with
  | hp a => rfl
  | hs γ l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih =>
    simp only [serve_seq, serve_call, _root_.map_bind]
    rcases x with x | x
    · simp only [atop, underKeys, keys_inl, serve_map, serve_call, bind_map_left, ih]
    · show Prog.serve _ (call (Sum.inr x) >>= fun r => pure (r, k)) _ >>= _ = _
      simp only [serve_seq, serve_call, serve_pure, underKeys, Suite.lookup, LawfulMonad.bind_assoc, pure_bind]
      cases T x.1 <;> simp only [serve_map, serve_sample, serve_pure, bind_map_left, pure_bind, map_pure, ih]
/-- One move of the real game. -/
def host (y : EngineWire.Move F Γ ⊕ EngineWire.Small Γ) (t : Net Γ × K.σ) : Prog K.Z K.V (Asking F Γ y × Net Γ × K.σ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (network Φ L ρ s y t.1).serve K.around t.2
theorem host_serve (p : Prog _ (Asking F Γ) β) (t : Net Γ × K.σ) :
    (p.serve (fun x (t : Whole Γ × K.σ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (lines Φ ρ L s x t.1).serve (atop K) t.2) (t.1.1, t.2)).serve
      (underKeys Φ.F) t.1.2 = (fun r => ((r.1, r.2.1.1, r.2.2), r.2.1.2)) <$> p.serve (host Φ L ρ s K) t := by
  induction p using Prog.induction_do generalizing t with
  | hp a => rfl
  | hs γ l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih =>
    simp only [serve_seq, serve_call, serve_map, keys_atop, host, network, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1.1.1 ((r.1.1.2, r.1.2), r.2))
attribute [local irreducible] Engine.crs in
theorem chance_eq (A : Asker F Γ α) : wholeChance Φ ρ L K A = (Env.random K.ν).Pr (constants >>= fun s =>
    K.init >>= fun y => (A (y.1, s)).serve (host Φ L ρ s K) (fresh Γ, y.2) >>= fun r => (· = true) <$> K.last r.1 r.2.2) := by
  have dr (p : Engine.M (Crs G)) (T) : (Engine.draws p : EngineWire.Wide K Γ _).serve (underKeys Φ.F) T = (·, T) <$> Engine.draws p := by
    rw [← keys_inl Φ.F, Engine.draws, Engine.draws, via_via]
    congr 2; funext x; cases x <;> rfl
  have dc (T) : (constants : EngineWire.Wide K Γ (Crs G)).serve (underKeys Φ.F) T = (·, T) <$> constants := by
    simp only [constants, serve_seq, dr, serve_sample, serve_pure, bind_map_left, _root_.map_bind, map_pure]
  rw [wholeChance, wholeGame]
  congr 1
  simp only [serve_seq, serve_map, dc, keys_inl, bind_map_left, _root_.map_bind, Functor.map_map]
  refine congrArg _ (funext fun s => congrArg _ (funext fun y => ?_))
  refine (congrArg (· >>= _) (host_serve Φ L ρ s K _ (fresh Γ, y.2))).trans ?_
  simp only [bind_map_left]
theorem host_base {x : F.Q} (hx : F.outer x) (t) :
    host Φ L ρ s K (.inl (.base x)) t = (fun r => (some r.1, t.1, r.2)) <$> K.answer x t.2 := by
  have g (h : EngineWire.Held Γ) : ground ρ s (.inl (.inl (.base x))) h = .ask (.inl (Top.base x)) fun r => .ret (some r, h) := by
    rw [ground, parties, Engine.answer, if_pos hx]; rfl
  have e : network Φ L ρ s (.inl (.base x)) t.1 = (fun r => (some r, t.1)) <$> call (Top.base x) := by
    show _ <$> Prog.serve _ (_ <$> ((_ <$> ((ground ρ s (.inl (.inl (.base x))) _).bind _)).bind _)) _ = _
    rw [g]; rfl
  rw [host, e, serve_map, serve_call, Functor.map_map]
  rfl
theorem cnt_parties {e : Top F → Bool} (hd : ∀ x l, e (.draw x l) = false) (he : ∀ v x, e (.enter v x) = false) (x : Op F) (z) :
    Cnt e (parties ρ s x z) (mark (Γ := Γ) (fun _ => true) false (.inl x)).toNat := by
  cases x with
  | base x => exact Cnt.map _ (.ite (.map _ (.call (Bool.toNat_le _))) trivial)
  | look => trivial
  | start j t W =>
    refine Cnt.map _ (.ite ((cnt_advance hd _ _).bind (m := 0) fun r => ?_) trivial)
    cases r
    exacts [cnt_settle hd _ _ _ _ _, trivial]
  | step c r held v y =>
    show Cnt e _ 0
    simp only [parties]
    split
    · split
      exacts [.map _ (cnt_settle hd _ _ _ _ _), trivial]
    · trivial
  | pass c v =>
    show Cnt e _ 0
    simp only [parties]
    split
    exacts [.ite (.map _ (cnt_real he ρ s _ _ _ _)) trivial, trivial]
theorem calls_wiring {b : F.Q → Bool} {t : Bool} (W) (x : EngineWire.Move F Γ ⊕ EngineWire.Small Γ) (w) :
    (wiring L W x w).Calls (Sum.elim (mark b t) fun _ => false) (x.elim (weight b t) 0) := by
  rcases x with x | x
  · exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (Join.calls_wire L W x w)).mono (one_mul _).le
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem calls_network {e : Top F → Bool} (hd : ∀ x l, e (.draw x l) = false) (he : ∀ v x, e (.enter v x) = false)
    {y : EngineWire.Move F Γ ⊕ EngineWire.Small Γ} (hy : ∀ x, y ≠ .inl (.base x)) (w) : Law.Calls e (network Φ L ρ s y w) 0 := by
  let o : EngineWire.Move F Γ ⊕ EngineWire.Small Γ → Bool | .inl (.base _) => true | _ => false
  have := (calls_paddingParts Φ (o := o) (fun _ _ _ _ _ _ => rfl) y w.1.1).law
  rw [show 1 * (o y).toNat = 0 by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd rfl (hy _)] at this
  have none {Q γ : Type} {R : Q → Type} {g : (x : Q) → Prog _ (Two (Top.Reply F) fun _ : Handle G × (Input G Engine.Piece Engine.Piece ⊕ PadInput G) =>
      (Γ.Tag × Engine.Dealt) × Pad) (R x)} (hg : ∀ x, Law.Calls (Sum.elim e fun _ => false) (g x) 0) (p : Prog Q R γ) :
      Law.Calls (Sum.elim e fun _ => false) (p.via g) 0 := via_calls (c := fun _ => false) hg (Prog.Calls.none _ 0).law
  refine Law.calls_map.2 (serve_calls (c := Sum.elim e fun _ => false) (fun x T => ?_) (Law.calls_map.2 (serve_calls (fun x z => ?_) this _)) _)
  · rcases x with x | x <;> refine Law.calls_map.2 ?_
    · exact ⟨le_rfl, fun _ => trivial⟩
    · unfold Suite.lookup
      cases T x.1
      exacts [fun _ _ => trivial, trivial]
  rcases x with x | x
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  refine Law.calls_map.2 (serve_calls (fun x h => ?_) ((calls_wiring L (b := fun _ => true) (t := false) s.W x z.1).mono ?_).law _)
  · rcases x with (x | x) | x
    · rw [ground]
      exact Law.calls_map.2 (via_calls (c := e) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (cnt_parties ρ s hd he x h.1))
    · refine Law.calls_mono ?_ (Nat.zero_le _)
      cases x with
      | toss x => exact Law.calls_map.2 (serve_calls (c := fun _ => false) (fun _ _ => by exact fun _ _ => trivial) (Prog.Calls.none _ 0).law _)
      | _ => exact Law.calls_map.2 (none (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _)
    · exact fun _ _ => trivial
  · rcases x with (_ | _ | _ | _ | _ | _ | _) | _ <;> exact le_rfl
theorem calls_compileParts {b : F.Q → Bool} {t : Bool} {A : Asker F Γ α} {o : EngineWire.Move F Γ ⊕ EngineWire.Small Γ → Bool} {k n : ℕ}
    (ho : ∀ x, weight b t x ≤ k * (o (.inl x)).toNat) (hA : ∀ i, Law.Calls o (A i) n) (x) :
    Law.Calls (netMark b t) (compileParts L A x) (k * n) := by
  have base {γ : Type} {p : EngineWire.Net F γ} {m} (h : p.Calls (netMark b t) m) :
      (toBase (Γ := Γ) p).Calls (Sum.elim (netMark b t) fun _ => false) m :=
    by unfold toBase; exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) h).mono (one_mul _).le
  have tabs {γ : Type} (p : Prog (Parts.Call Γ.tables) (Parts.Call.Ans _) γ) (m) :
      (toTables (R := Engine.Move.Reply (F := F)) p).Calls (Sum.elim (netMark b t) fun _ => false) m :=
    by unfold toTables; exact (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (Prog.Calls.none p 0)).mono (Nat.zero_le _)
  refine Law.calls_map.2 (serve_calls (c := Sum.elim (netMark b t) fun _ => false) (fun y T => ?_) (Law.calls_map.2
    (serve_calls (c := Sum.elim (mark b t) fun _ => false) (fun y z => Prog.Calls.law ?_) (Law.calls_map.2
      (serve_weight (fun y w => ((calls_wiring L _ y w).mono ?_).law) (hA _) _)) _)) _)
  · rcases y with y | y
    exacts [⟨le_rfl, fun _ => trivial⟩, fun _ _ => trivial]
  · have away (y : Op F ⊕ Prim Γ) := base ((Join.calls_compiling (b := b) (t := t) L x.2 y z).mono (one_mul _).le)
    rcases y with (y | y) | y
    · exact away (.inl y)
    · cases y with
      | toss y =>
        refine Prog.Calls.map ?_
        rcases y with y | _ | ⟨⟨s, e⟩, i, d⟩ | _ <;> try exact tabs _ _
        rw [tossingParts]
        split
        · exact (base (Join.calls_move _ (n := t.toNat) le_rfl)).bind_le (b := 0) (fun _ => (base (Join.calls_move .look le_rfl)).bind_le
            (b := 0) (fun _ _ _ => tabs _ _) le_rfl) le_rfl
        · exact tabs _ _
      | _ => exact away (.inr _)
    · exact ⟨le_rfl, fun _ => trivial⟩
  · rcases y with y | y
    exacts [ho y, Nat.zero_le _]
end
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {Γ : EngineWire.Suite (Z.setup C R)} {Φ : Wider Γ} {L : Limits} {n : ℕ}
attribute [local irreducible] crs Engine.Shared.trapdoors Engine.Shared.answer layout Joined.names in
theorem translate_calls {c : Move (scheme Q) → Bool} {t : Bool} (h2 : ∀ sid u N, c (.ideal none (.inl (.name sid u N))) = t)
    {ν : Engine.Shared.Naming (Z.setup C R)} {B : (rest Q Z C R).face.I × Crs ν.N → EngineWire.Net (rest Q Z C R).face (Forgery τ)} {k}
    (hA : ∀ i, Law.Calls (netMark (F := (rest Q Z C R).face) (Sum.elim c fun _ => t) t) (B i) k) (i) :
    Law.Calls c (translate Q (Z := Z) (C := C) (R := R) ((Engine.Shared.simulator (F := (rest Q Z C R).face) ν (rules n)).run B) i) k := by
  let d : (rest Q Z C R).Call → Bool := Sum.elim c fun _ => t
  let e : Top (rest Q Z C R).face → Bool | .base y => d y | _ => false
  have ideal {β : Type} {p : Mid (rest Q Z C R).face β} {m} (h : Cnt e p m) : Law.Calls (onBelow d) (Engine.inIdeal p) m :=
    via_calls (fun | .base _ => ⟨le_rfl, fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h
  unfold Joined.translate Layer.run aside
  refine Law.calls_map.2 (serve_calls (c := d) (fun x w => ?_) (Law.calls_map.2 (serve_calls (c := onBelow d) (fun x T => ?_) ?_ _)) _)
  · rcases x with x | ⟨_ | v, _ | _⟩
    · have : Law.Calls c ((patch Q w.1 x ·, w) <$> (call x : Prog (Move (scheme Q)) Move.Reply _)) (c x).toNat := ⟨le_rfl, fun _ => trivial⟩
      cases x <;> simp only [translator, gate] <;> (try split_ifs) <;> first | exact this | trivial
    · simp only [translator]; split_ifs; exacts [fun _ _ => trivial, trivial]
    · trivial
    · trivial
    · simp only [translator]; split_ifs; exacts [⟨(h2 ..).symm ▸ le_rfl, fun _ => trivial⟩, trivial, trivial]
  · rcases x with x | x
    exacts [⟨le_rfl, fun _ => trivial⟩, x.elim]
  · refine Hop.calls_le (n := 0) (m := k) (ideal ((cnt_crs.bind (m := 0) fun _ => (JoinedReal.cnt_trapdoors (fun _ _ => rfl) _).bind (m := 0)
      fun _ => trivial))) (fun y => Hop.calls_le (m := 0) (serve_calls (fun x u => ideal (.map _ ?_)) (hA y.1) _)
        (fun _ => trivial) le_rfl) (by omega)
    exact JoinedReal.cnt_shared (F := (rest Q Z C R).face) (e := e) (b := d) (t := t) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun v y => ⟨le_rfl, fun _ => trivial⟩) _ _ _ _ _ _ x _
attribute [local irreducible] Law.Calls compileParts in
theorem counted : Counted := fun Q Z C R Γ Φ L n A k M h1 h2 =>
  ⟨fun i => translate_calls (t := false) (fun _ _ _ => rfl) (fun i => one_mul k ▸ calls_compileParts L (k := 1) (fun x => by
      rcases x with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> exact le_rfl)
      (fun i => (calls_drawingParts Φ (fun _ _ _ _ _ _ => rfl) h1 i).law) i) i,
    fun i => translate_calls (c := (!Move.isOracle ·)) (t := true) (fun _ _ _ => rfl) (fun i => calls_compileParts L (o := (!isOracle ·)) (fun x => by
      rcases x with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> first | exact le_rfl | exact one_le_two | exact Nat.zero_le _)
      (fun i => (calls_drawingParts Φ (fun _ _ _ _ _ _ => rfl) h2 i).law) i) i⟩
theorem total_mono {A : Attacker Q Γ} {m q} {x y : ℝ} (h : x ≤ y) : total Φ L n A m q x ≤ total Φ L n A m q y :=
  add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _) _
theorem toScheme (h : JoinedReal.ToSchemeByParts) : ToScheme := fun Q Z C R Γ Φ L n A m q ok hA => by
  have a := whole_pads Φ (rules n) L (after Q Z C R) A
  have b := h Q Z C R Γ L n _ m q ok (hA.drawing Φ)
  simp only [JoinedReal.totalParts, costParts, total, wholeCost, forgery, reduce] at b ⊢
  linarith
end MoulinUnaided.JoinedWhole
