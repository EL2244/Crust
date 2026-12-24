import Graupel.Keygen.Program.Proof.Quantum.Engine
import Graupel.Keygen.Program.Proof.Joined
/-! # The game, the reduction and the solvers around a quantum adversary, on ideal channels -/
noncomputable section
namespace Graupel.Keygen.Program.Quantum
open Classical Common Whole _root_.Quantum _root_.Quantum.Lifting
open Moulin.Engine (Crs Mode Top Mid Move World After simulator)
open MoulinUnaided.Joined (Cnt serve_calls via_calls cnt_crs cnt_trapdoor cnt_answer)
variable {α : Type} {H : Host α} {o : H.Q → Bool} {T N R n w q d h M : ℕ} {C : Finset Party}
attribute [local irreducible] layout names Moulin.Engine.crs Moulin.Engine.trapdoor

/-! ## The later protocol -/
theorem singles : Single := fun α H o w s => by
  refine ⟨fun x t hx => ?_, Law.calls_map.2 s.init, fun x t hx => Law.calls_map.2 (s.other x _ hx), fun rows t => ?_, fun a t => s.last a _⟩
  · obtain ⟨f, u, e⟩ := s.marked x t.2 hx
    exact ⟨f, u, by simp only [e, Functor.map_map]⟩
  · exact calls_if trivial (Law.calls_map.2 (s.enter _ _))
/-- The marked calls among the calls of the ideal game. -/
abbrev onCalls (o : H.Q → Bool) : (rest H T N C R).Call → Bool := Sum.elim o fun _ => false
theorem mark_eq : mark o = MoulinUnaided.EngineWire.Join.netMark (F := (rest H T N C R).face) (onCalls o) false := funext fun x => by
  rcases x with (_ | _) | _ | _ | _ | _ | _ | _ <;> rfl
theorem functionality_pointwise (a : Answers H o) :
    Law.Pointwise (onCalls o) (fun _ => true) 1 ((rest H T N C R).functionality layout) := by
  rintro (x | x) s hx
  · obtain ⟨f, u, e⟩ := a x s.1 hx
    exact ⟨f, u, by simp only [MoulinUnaided.Engine.Rest.functionality, e, Functor.map_map]⟩
  · cases hx
theorem calls_handOver (s : Suits H o w) (v e t) : Law.Calls (fun _ => true) ((rest H T N C R).handOver v e t) w :=
  calls_if (Law.calls_map.2 (Law.calls_map.2 (s.enter _ _))) trivial
theorem cheap_rest (s : Suits H o w) : Cheap ((rest H T N C R).after layout) (onCalls o) w := by
  refine ⟨functionality_pointwise s.marked, ?_, fun _ _ => ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩,
    Law.calls_map.2 s.init, ?_, calls_handOver s, fun a t => Law.calls_map.2 (s.last a _)⟩
  · rintro (x | x) hx
    exacts [rfl, by cases hx]
  · rintro (x | ⟨_ | v, _ | _⟩) t hx
    · exact Law.calls_map.2 (s.other x _ hx)
    · exact calls_if (fun _ _ => trivial) trivial
    · trivial
    · trivial
    · exact calls_if (fun _ _ => calls_handOver s ..) trivial
theorem cheap_draw (s : Suits H o w) : Cheap ((draw H T N C R).after layout) (onCalls o) w := by
  have k := cheap_rest (T := T) (N := N) (C := C) (R := R) s
  refine ⟨?_, k.outer, k.box, k.init, ?_, k.enter, k.last⟩
  · rintro (x | x) t hx
    exacts [k.marked (.inl x) t hx, by cases hx]
  · rintro (x | ⟨_ | v, y | _⟩) t hx
    exacts [k.other (.inl x) t hx, k.other _ t hx, trivial, trivial,
      calls_if (Law.calls_map.2 fun _ _ => Law.calls_map.2 (s.enter _ _)) trivial]
theorem answer_base {G} {F : Moulin.Engine.Face G} (ρ s μ) {y : F.Q} (hy : F.outer y) (z) :
    Moulin.Engine.answer ρ s μ (.base y) z = (fun r => (some r, z)) <$> Coin.call (Top.base y) := if_pos hy
theorem outer_of {y : (rest H T N C R).Call} (hy : onCalls o y) : (rest H T N C R).face.outer y := by
  rcases y with y | y
  exacts [rfl, by cases hy]

/-! ## The games -/
theorem every_pointwise (a : Answers H o) : Law.Pointwise (idealMark H o) (fun _ => true) 1 (every H N C) := by
  rintro (x | x) s hx
  exacts [a x s hx, by cases hx]
theorem played : Played := fun α H o a => by
  refine ⟨fun T N C R n 𝒜 q d h u => ?_, fun N C ℬ q d h u => byBorn _ u.1 (.after (calls_none _) fun y =>
    Plays.loose ⟨.refl _, u.2 y.1⟩ (every_pointwise a) _ _)⟩
  have pw : Law.Pointwise (mark o) (fun _ => true) 1 fun x s => Hop.raise ((real H T N C R n).host x s) := fun x s hx => by
    obtain ⟨f, v, e⟩ := shape_pointwise (K := (rest H T N C R).after layout) (str := Prod.fst) (pre := fun _ : Unit => Moulin.Engine.crs)
      (post := fun s => pure (s, Moulin.Engine.real (rules T N C R n) s)) (accept := fun _ => True)
      (ans := fun p => Moulin.Engine.answer (rules T N C R n) p.1 p.2) (functionality_pointwise a)
      (fun _ _ _ hy => answer_base _ _ _ (outer_of hy) _) x s (mark_eq (o := o) ▸ hx)
    exact ⟨Hop.raise f, plain_raise v, (congrArg Hop.raise e).trans (via_map ..)⟩
  rw [chance_eq, Game.play, Hop.play, _root_.map_bind]
  refine byBorn (q := q) (d := d) _ u.1 (.after (calls_none _) fun y => ?_)
  rw [_root_.map_bind]
  exact Plays.loose (p := 𝒜.shadow y.1) ⟨.refl _, u.2 y.1⟩ pw (fun a s => (· = true) <$> Hop.raise ((real H T N C R n).last a s)) _
theorem covers : Covers := fun _ _ _ _ _ _ _ A _ _ c s => let ⟨𝒜, e, u⟩ := covered A c; ⟨𝒜, e, u, e ▸ s⟩

/-! ## The reduction -/
section
variable {V : Type} [Zero V] (e : (x : H.Q) → Option (H.R x) → V)
/-- The codes of answers on the calls of the ideal game, and on the calls of the simulator. -/
def callCode : (x : (rest H T N C R).Call) → (rest H T N C R).Reply x → V | .inl x, r => e x (some r) | .inr _, _ => 0
def simCode : (x : (rest H T N C R).Call ⊕ Empty) → Two (rest H T N C R).Reply Nothing x → V | .inl x, r => callCode e x r | .inr _, _ => 0
theorem relays_translator : Relays (onCalls o) (idealMark H o) (callCode e) (idealCode H e) (translator H T N C R) := by
  refine ⟨?_, ?_⟩
  · rintro (x | x) s hx
    exacts [⟨.inl x, id, hx, rfl, fun _ => rfl⟩, by cases hx]
  · rintro (x | ⟨_ | v, _ | _⟩) s hx <;> simp only [translator] <;> (try split_ifs) <;> first
      | trivial | exact ⟨le_rfl, fun _ => trivial⟩ | exact fun _ _ => trivial | exact ⟨by simpa using hx, fun _ => trivial⟩
end
theorem calls_quiet {β : Type} {p : Moulin.Engine.Mid (rest H T N C R).face β} {k} (h : MoulinUnaided.Joined.Cnt (Program.mark o false) p k) :
    Law.Calls (onBelow (onCalls o)) (Moulin.Engine.inIdeal p) k :=
  calls_of_le (by rintro ((_ | ⟨_ | _, _ | _⟩) | _) <;> exact id) (calls_ideal h)
theorem relays_simulator {V : Type} [Zero V] (enc : (x : Move (rest H T N C R).face) → x.Reply → V) :
    Relays (mark o) (onBelow (onCalls o)) enc (simCode fun x => enc (.base (.inl x)))
      (simulator (F := (rest H T N C R).face) (α := α) (rules T N C R n)).host := by
  refine ⟨fun x t hx => ?_, fun x t hx => calls_quiet (.map _ (cnt_answer (e := Program.mark o false)
    (fun _ _ => rfl) (fun | none, .toss .. | none, .final .. | some _, .toss .. | some _, .final .. => ⟨le_rfl, fun _ => trivial⟩)
    (fun _ _ => rfl) _ _ _ _ _ _ x (fun y e => ?_) _))⟩
  · rcases x with (z | _) | _ | _ | _ | _ | _ | _ <;> first | cases hx | skip
    exact ⟨.inl (.inl z), some, hx, by simp only [simulator]; erw [answer_base _ _ _ rfl]; rfl, fun _ => rfl⟩
  · subst e
    rcases y with y | ⟨_ | _, _ | _⟩ <;> first | exact le_rfl | simpa [Program.mark, finals, mark] using hx
variable {𝒜 : Adversary H T N C R}
theorem plays_lifted {b : Prop} {enc} (u : ∀ i, Plays (mark o) (Fit b (mark o) enc) 𝒜.start q d h (𝒜.shadow i) (𝒜.tree i)) (i) :
    Plays (idealMark H o) (Fit b (idealMark H o) (idealCode H fun x => enc (.base (.inl x)))) 𝒜.start q d h
      (reduce H T N C R n 𝒜.shadow i) ((lifted n 𝒜).tree i) :=
  (Plays.layer (code := callCode fun x => enc (.base (.inl x))) _ u (relays_simulator enc) (fun _ _ => rfl)
    (fun _ => calls_quiet (cnt_crs.bind (m := 0) fun _ => (cnt_trapdoor fun _ _ => rfl).bind (m := 0) fun _ => .pure _))
    (fun _ _ => by trivial) i).under (relays_translator _) _
theorem liftedClaim : Lifted := fun α H o T N C R n 𝒜 q d h M u => by
  have p := plays_lifted (n := n) (plays_caps u.1 fun _ _ => 0)
  refine ⟨fun i => (p i).alike, ⟨⟨u.1.1, fun i => (p i).plain.caps⟩, fun i => ((p i).alike.calls_iff _).1 ?_⟩, fun enc v =>
    ⟨v.1, fun i => (plays_lifted (plays_usual v) i).caps.mono (fun _ e => e.2 trivial) le_rfl le_rfl le_rfl⟩⟩
  refine calls_of_le ?_ (counted α H T N C R n _ (!o ·) true M (fun i => calls_of_le (fun x => ?_) (u.2 i)) i)
  · rintro (_ | _) <;> exact id
  · rcases x with (_ | _) | _ | _ | _ | _ | _ | _ <;> first | exact id | nofun
attribute [local irreducible] Prog.Same in
theorem everyChance_alike {A B : H.Adversary} (e : ∀ i, Alike (A i) (B i)) : everyChance H N C A = everyChance H N C B := by
  rw [everyChance, everyChance]
  refine Prog.Same.pr (Prog.Same.right _ fun y => ?_) _
  exact (Prog.Same.serve (.of_alike (e y.1)) _ _).left _
theorem bound (hN : OnNetwork) : Bound := fun α H o T N C R n 𝒜 q d h M z _ u => by
  have := hN α H T N C R n 𝒜.shadow z
  rwa [everyChance_alike fun i => (plays_lifted (n := n) (plays_caps u.1 fun _ _ => 0) i).alike] at this

/-! ## The engine's solvers -/
theorem lean_hybrid {G} {F : Moulin.Engine.Face G} {K : After F α} {c} (k : Cheap K c w) (ρ s π i own back) :
    Lean c (Moulin.Engine.hybrid (F := F) ρ s π i own back) := fun z j a v => by
  show Few c ((if _ then _ else _ : F.W → _) v) 1
  split
  exacts [few_final k .., few_real ..]
theorem runs (s : Suits H o w) (u : Counts 𝒜 (mark o) q d h M) {ι β : Type} (pre : ι → Moulin.Engine.M β)
    {f : β → _ → Crs _ × Mode _} (accept) (hf : ∀ b π, Lean (onCalls o) (f b π).2) : Runs 𝒜 (((draw H T N C R).after layout).under
      (rules T N C R n) pre (fun b => Moulin.Engine.trapdoor >>= fun π => pure (f b π)) accept) q d (h + w * (M + 2)) :=
  runs_shape (str := Prod.fst) (ans := fun p => Moulin.Engine.answer (rules T N C R n) p.1 p.2) (B := fun p => Lean (onCalls o) p.2)
    (cheap_draw s) (mark_eq (o := o) ▸ u.1)
    (fun i => calls_of_le (fun x => by rcases x with (_ | _) | _ | _ | _ | _ | _ | _ <;> first | exact id | exact fun _ => rfl) (u.2 i))
    (fun _ _ _ hy => answer_base _ _ _ (outer_of hy) _) (fun p x z hp hx => few_answer (cheap_draw s) _ _ hp x hx z)
    fun b => spends_post (cnt_trapdoor fun _ _ => rfl) (hf b)
attribute [local irreducible] Runs Lean
theorem solvers : Solvers := fun α H o w T N C R n 𝒜 q d h M s u => by
  have solving {ι : Type} (i back) (pre : ι → _) : Runs 𝒜 (((draw H T N C R).after layout).solving (rules T N C R n) i back pre) q d
      (h + w * (M + 2)) := runs s u pre _ fun _ _ => lean_hybrid (cheap_draw s) ..
  exact ⟨fun r => runs s u _ _ fun _ _ => by unfold Lean; exact few_real _ _,
    fun i back => ⟨solving i back _, fun _ => solving i back _, solving i back _, solving i back _⟩⟩
end Graupel.Keygen.Program.Quantum
