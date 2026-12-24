import Graupel.Keygen.Program.Proof.Committee
import MoulinUnaided.EngineWire.Main
import MoulinUnaided.Engine.Main
import Graupel.Keygen.Program.Proof.Passes
/-! # The join with the engine's theorems -/
noncomputable section
namespace Graupel.Keygen.Program
open Classical Finset Common Whole
open Moulin.Engine (Top Mid Tossed)
open MoulinUnaided.Engine (Consistent honestPart)
open MoulinUnaided.Joined (Cnt serve_calls via_calls cnt_crs)
variable {α : Type} {H : Host α} {T N R : ℕ} {C : Finset Party}
attribute [local irreducible] Prog.Same layout names

/-! ## The written draw -/
/-- On a consistent account the step of the ideal engine acts as the new draw followed by the entry of the outputs. -/
theorem draw_same (hG : Gives) (hN : N ≤ 128) {v a u out coins} (old : a.t.old = univ) (hc : Consistent layout coins a u out) (w) :
    (draw H T N C R v a u out w).Same (sample (given Moulin.Engine.prior (a.Agrees u)) >>= fun u' =>
      (rest H T N C R).enter v (honestPart (a.entry u' out)) w) := by
  simp only [draw, every, handed_names hN a out old hc.2.2.1, bind_pure_comp]
  refine (Prog.Same.sample_map _ _ fun f => _ <$> H.enter (fun j => Moulin.Engine.nth f j) w).symm.trans ?_
  rw [← hG _ coins a u out hc]
  exact Prog.Same.sample_map ..
theorem draw_right (hG : Gives) (hN : N ≤ 128) : (draw H T N C R).Right layout := fun v a u out coins w S old hc => by
  have := draw_same (H := H) (v := v) hG hN old hc w
  unfold Prog.Same at this
  simp only [MoulinUnaided.Joined.lazyT_eq]
  exact this _ _ S
theorem answer_same (hG : Gives) (hN : N ≤ 128) (x w) :
    ((draw H T N C R).functionality layout x w).Same ((rest H T N C R).functionality layout x w) := by
  rcases x with x | ⟨_ | v, _ | ⟨a, u, out⟩⟩ <;> first | exact .refl _ | skip
  simp only [MoulinUnaided.Engine.Draw.functionality, MoulinUnaided.Engine.Rest.functionality]
  split_ifs with h
  · refine ((draw_same hG hN h.1 h.2 w.1).map _).trans (.of_eq ?_)
    rw [_root_.map_bind]
    exact congrArg _ (funext fun u' => (if_pos h.1).symm)
  · exact .refl _

/-! ## The translator -/
/-- The translator over the ideal engine answers as the functionality with the written draw. -/
theorem translator_ideal (x) (u : Tossed (setup T N C R) × H.S) :
    (fun r => (r.1, r.2.swap)) <$> (fun r => (r.1.1, r.1.2, r.2)) <$> (translator H T N C R x u.1).serve (every H N C) u.2 =
      (draw H T N C R).functionality layout x u.swap := by
  rw [Functor.map_map]
  rcases x with x | ⟨_ | v, _ | ⟨a, u, out⟩⟩ <;>
    simp only [MoulinUnaided.Engine.Draw.functionality, MoulinUnaided.Engine.Rest.functionality, translator, Prod.snd_swap] <;> (try split_ifs) <;> first
    | rfl | exact Prog.bind_assoc ..
theorem translates (B) : ((draw H T N C R).after layout).ideal.chance B = everyChance H N C (translate H T N C R B) := by
  have e : Hop.play ((draw H T N C R).after layout).init ((draw H T N C R).functionality layout) ((draw H T N C R).after layout).last B =
      (decide ·) <$> (H.init >>= fun y => (translate H T N C R B y.1).serve (every H N C) y.2 >>= fun r => H.last r.1 r.2) := by
    simp only [Hop.play, translate, serve_map, serve_serve_pair, bind_map_left, _root_.map_bind, MoulinUnaided.Engine.Draw.after,
      MoulinUnaided.Engine.Rest.after]
    refine (bind_map_left ..).trans (congrArg _ (funext fun y => ?_))
    erw [← serve_abs Prod.swap translator_ideal (B y.1) ([], y.2), bind_map_left]
    rfl
  rw [Moulin.Engine.After.ideal, (Hop.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1, everyChance, Env.Pr]
  refine congrArg ENNReal.toReal ((congrArg (lazy H.ν · (fun _ => none) true) e).trans ?_)
  rw [← Env.law_random, Env.law_map, PMF.map_apply, tsum_eq_single True fun P hP => by simpa using fun h => absurd (eq_true h) hP]
  simp

theorem first : First := fun α H N C A => by
  have e (x) (s : Bool × H.S) : (every (single H) N C x s).Same (H.ideal N C x s) := by
    rcases x with x | σ
    · exact .refl _
    simp only [every, Host.ideal]
    split_ifs
    · exact Prog.Same.sample_const ..
    · exact .of_eq (by simp only [bind_map_left])
  rw [everyChance, Host.chance]
  erw [bind_map_left]
  exact (Prog.Same.right _ fun y => (Prog.Same.serve_host _ e _).left _).pr _

/-! ## The bounds -/
theorem onNetwork (hF : Fits) (hG : Gives) : OnNetwork := fun α H T N C R n A h => by
  have := MoulinUnaided.engine_realizes_drawn _ _ _ (draw H T N C R) (rules T N C R n) A (setup_ok h) (fun t _ => hF _ t) (draw_right hG h.2.2.1)
  exact ((MoulinUnaided.Joined.real_eq _ _ (answer_same hG h.2.2.1) ..).symm.trans_le this).trans_eq (by rw [reduce, ← translates]; rfl)
theorem onWire (hF : Fits) (hG : Gives) : OnWire := fun α H T N C R n Γ Φ L A m q h hA => by
  have := (MoulinUnaided.whole_realizes _ _ _ (draw H T N C R) (rules T N C R n) Γ Φ L A m q (setup_ok h) (fun t _ => hF _ t)
    (fun _ _ _ _ => rfl) hA (draw_right hG h.2.2.1)).2
  exact this.trans_eq (by rw [reduceWire, ← translates]; rfl)

/-! ## The calls of the reductions -/
variable {c : H.Q → Bool} {b : Bool} {k : ℕ}
/-- The mark c on the later protocol and b on final calls, among the calls of the ideal game and of a simulator's code. -/
def finals (c : H.Q → Bool) (b : Bool) : (rest H T N C R).Call → Bool | .inl x => c x | .inr (some _, .final ..) => b | _ => false
def mark (c : H.Q → Bool) (b : Bool) : Top (rest H T N C R).face → Bool | .base y => finals c b y | _ => false
theorem calls_ideal {β : Type} {p : Mid (rest H T N C R).face β} (h : Cnt (mark c b) p k) :
    Law.Calls (onBelow (finals c b)) (Moulin.Engine.inIdeal p) k :=
  via_calls (fun | .base _ => ⟨le_rfl, fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h
/-- A layer with no private oracle, whose steps call no more than the moves weigh, under the translator. -/
theorem calls_translate {I Q : Type} {RQ : Q → Type} {o : Q → Bool} {σ : Type} {first host} {A : I → Prog Q RQ α}
    (h1 : ∀ i, Law.Calls (onBelow (finals c b)) (first i) 0)
    (h2 : ∀ x t, Law.Calls (onBelow (finals c b)) (host x t) (o x).toNat) (hA : ∀ i, Law.Calls o (A i) k) (i) :
    Law.Calls (Sum.elim c fun _ => b)
      (translate H T N C R (Layer.run ⟨σ, Empty, Nothing, fun _ => pure (), first, host, fun a _ => pure a⟩ A) i) k := by
  refine Law.calls_map.2 (serve_calls (c := finals c b) (fun x w => ?_) (Law.calls_map.2
    (serve_calls (c := onBelow (finals c b)) (fun x _ => ?_) (Hop.calls_le (h1 i) (fun y => Hop.calls_le (m := 0)
      (serve_calls h2 (hA y.1) _) (fun _ => by trivial) le_rfl) (Nat.zero_add k).le) _)) _)
  · rcases x with x | ⟨_ | v, _ | _⟩ <;> simp only [translator] <;> (try split_ifs) <;> first
      | trivial | exact ⟨le_rfl, fun _ => trivial⟩ | exact fun _ _ => trivial
  · rcases x with x | x
    exacts [⟨le_rfl, fun _ => trivial⟩, x.elim]
/-- The engine makes a final call only to answer a move that asks for a pass. -/
theorem cnt_move {ρ s w} {μ : Moulin.Engine.Mode (rest H T N C R).face} (four : ∀ j v, Cnt (mark c b) (Moulin.Engine.inTop _
    ((rest H T N C R).face.box none (.toss j v))) 0) (pass : ∀ w i a v, Cnt (mark c b) (μ.pass w i a v) b.toNat) (x) :
    Cnt (mark c b) (Moulin.Engine.answer ρ s μ x w) (netMark c b x).toNat := by
  have other (x) (hx : ∀ y, x ≠ Moulin.Engine.Move.base y) := MoulinUnaided.Joined.cnt_mode (e := mark c b) (n := 0) (fun _ _ => rfl) four ρ s
    (μ := { μ with pass := fun _ _ _ _ => pure none }) (fun _ _ _ _ => trivial) x (fun y e => absurd e (hx y)) w
  rcases x with (z | y) | ⟨j, τ⟩ | i | ⟨e, d⟩ | ⟨i, v⟩ | ⟨i, r, hd, off⟩ | _
  · exact .ite (.map _ (.call le_rfl)) trivial
  · simp only [Moulin.Engine.answer]
    rw [if_neg (by simp)]; trivial
  · exact other (.start j τ) nofun
  · exact other (.audit i) nofun
  · exact other (.coin e d) nofun
  · exact MoulinUnaided.Joined.cnt_mode (fun _ _ => rfl) (fun j v => Law.calls_mono (four j v) (Nat.zero_le _)) ρ s pass (.pass i v) nofun w
  · exact other (.reply i r hd off) nofun
  · exact other .look nofun
theorem cnt_final {ρ s a v} (w : Moulin.Engine.World (setup T N C R)) :
    Cnt (mark c b) (w.finalCall (F := (rest H T N C R).face) ρ s a v) b.toNat := by
  unfold Moulin.Engine.World.finalCall
  split
  · split
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · trivial
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.trapdoor Moulin.Engine.answer in
theorem counted : Counted := fun α H T N C R n A c b k hA => by
  refine calls_translate (fun i => calls_ideal (cnt_crs.bind (m := 0) fun _ =>
    (MoulinUnaided.Joined.cnt_trapdoor fun _ _ => rfl).bind (m := 0) fun _ => trivial)) (fun x t => calls_ideal (.map _
      (cnt_move (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun w i a v => ?_) x))) hA
  show Cnt _ ((if _ then _ else _ : Unit → _) v) _
  split
  exacts [cnt_final w, MoulinUnaided.Joined.cnt_real (fun _ _ => rfl) ..]
attribute [local irreducible] Moulin.Engine.crs MoulinUnaided.Engine.Shared.trapdoors Moulin.Engine.answer in
/-- The same with shared matrices. -/
theorem calls_shared {ν : MoulinUnaided.Engine.Shared.Naming (setup T N C R)} {ρ B}
    (hB : ∀ i, Law.Calls (Passes.netMark (F := (rest H T N C R).face) (Sum.elim c fun _ => false) b) (B i) k) (i) :
    Law.Calls (Sum.elim c fun _ => b) (translate H T N C R ((MoulinUnaided.Engine.Shared.simulator ν ρ).run B) i) k := by
  refine calls_translate (fun i => calls_ideal (cnt_crs.bind (m := 0) fun _ => (MoulinUnaided.JoinedReal.cnt_trapdoors (fun _ _ => rfl) _).bind
    (m := 0) fun _ => by exact trivial)) (fun x t => calls_ideal (.map _ ?_)) hB i
  have go (s) : Cnt (mark c b) (Moulin.Engine.answer ρ s (MoulinUnaided.Engine.Shared.hybrid ρ (ν.str t.1.1) (ν.keys t.1.2) ρ.nb) x t.2)
      (netMark c b x).toNat := cnt_move (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun w i a v => by
    show Cnt _ ((if _ then _ else _ : Unit → _) v) _
    split
    exacts [cnt_final w, MoulinUnaided.Joined.cnt_real (fun _ _ => rfl) ..]) x
  rcases x with (z | y) | _ | _ | _ | _ | _ | _ <;> first | exact go _ | exact .ite trivial (go _)
open MoulinUnaided.EngineWire in
/-- Drawing the streams of pads adds no move. -/
theorem calls_drawing {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {Γ : Suite G} (Φ : Wider Γ) {o : Move F Γ ⊕ Small Γ → Bool}
    (ho : ∀ c r h h' s t, o (.inl (.reply c r h s t)) = o (.inl (.reply c r h' s t))) {A : Asker F Γ α}
    (hA : ∀ i, Law.Calls o (A i) k) (i) : Law.Calls o (drawingParts Φ A i) k := by
  refine Law.calls_map.2 (serve_calls (c := Sum.elim o fun _ => false) (fun y S => ?_) (Law.calls_map.2
    (serve_calls (fun y w => ((calls_paddingParts Φ ho y w).mono (one_mul _).le).law) (hA i) _)) _)
  rcases y with y | y
  · exact ⟨le_rfl, fun _ => trivial⟩
  · simp only [keeps]; split
    exacts [trivial, fun _ _ => trivial]
open MoulinUnaided.EngineWire in
theorem wireMark_eq {Γ : Suite (setup T N C R)} : wireMark (Γ := Γ) c b =
    Sum.elim (Passes.wire' (F := (rest H T N C R).face) (Sum.elim c fun _ => false) b) fun _ => false :=
  funext fun x => by rcases x with ((_ | _) | _ | _ | _ | _ | _ | _) | _ <;> rfl
attribute [local irreducible] Law.Calls MoulinUnaided.EngineWire.parted MoulinUnaided.EngineWire.drawingParts in
theorem countedWire : CountedWire := fun α H T N C R n Γ Φ L A c b k hA => by
  rw [wireMark_eq] at hA
  exact calls_shared fun x => Passes.calls_parts L _ _ _ _ (calls_drawing Φ (fun _ _ _ _ _ _ => rfl) hA _)
end Graupel.Keygen.Program
