import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Moves
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Tally
import Glaze.Game.Quantum.Databases.Proof.Follows
/-! # The environment as a quantum program, the two fronts, and the counts -/
namespace Glaze.Game.At228.Argument.Host
export Glaze.Game.Argument.Host (Won answers₂ first joins₂)
end Glaze.Game.At228.Argument.Host
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Quantal)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Argument.Reduce
export Glaze.Game.Quantum.Argument.Reduce (isQuery rightAt)
end Glaze.Game.At228.Quantum.Argument.Reduce
namespace Glaze.Game.At228.Quantum.Databases
export Glaze.Game.Quantum.Databases (Linked)
end Glaze.Game.At228.Quantum.Databases
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Reduce
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest At228.Argument.Host Hybrid Hybrid.Count
open _root_.Quantum.Extract (Call lift Slot simulated)
open _root_.Quantum (Attacker caps_of_skel caps_serve skel_served plain_served stays_plain shadow_serve)
variable {Γ : Setting} {Z : Type} {V : Z → Type} (g : Argument.Host.Fixed Γ) (gz : (z : Z) → V z) (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ)
  (𝒜 : Quantal (scheme₃ Γ) V) {q d h M a b : ℕ}

/-! ## The environment -/
def hostAt : (y : Move (scheme₃ Γ) ⊕ Z) → Argument.Host.Run Γ → Argument.Host.User Γ (Two Move.Reply V y × Argument.Host.Run Γ)
  | .inl x, w => hosting g C Qa Qs Qr x w
  | .inr z, w => pure (gz z, w)
/-- The adversary inside the set-up, the coins and the steps of the honest parties. -/
def environment : Quantum.User Γ := ⟨𝒜.S, 𝒜.start, fun _ => .draw (first Γ) fun u => (𝒜.tree (Argument.Host.handed C u)).serve (hostAt g gz C Qa Qs Qr)
  (fun f w => pure (Won g (model₃ Γ Qa Qs Qr) f w.log)) (.start C u)⟩
theorem hostAt_pointwise : Law.Pointwise isQuery Sum.isLeft 1 (hostAt g gz C Qa Qs Qr) := by
  rintro (x | z) w hx
  swap; · exact ⟨.ret _, trivial, rfl⟩
  cases x <;> try cases hx
  rename_i y
  rcases y with y | y | y
  exacts [⟨.ret _, trivial, rfl⟩, ⟨.ret _, trivial, rfl⟩, ⟨call (R := Uses Γ) (.inl y), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩]
variable {𝒜}
theorem environment_counts (hN : Γ.ρ.N ≤ 20) (hK : Γ.ρ.K ≤ 375) (cnt : 𝒜.Counts q d h M) :
    (environment g gz C Qa Qs Qr 𝒜).Caps Sum.isLeft 1 q d h ∧
      Law.Calls (!·.isLeft) ((environment g gz C Qa Qs Qr 𝒜).tree ()).skel (2 ^ 5 * M) := by
  have paid (a b x s) (fin : _ → _ → Prop) : Paid (userCost a b) ((𝒜.tree x).serve (hostAt g gz C Qa Qs Qr) (fun f w => pure (fin f w)) s).skel
      (a * h + 2 ^ 5 * b * M) := by
    rw [skel_served]
    refine Count.rest (f := fun r => pure (fin r.1 r.2 : Prop)) (serve (fun y w => ?_) (two _ _ (cnt.1.2 x).skel (cnt.2 x)) _) fun _ => trivial
    rcases y with y | z
    exacts [hosting_paid g C hN hK _ _ _ y w, trivial]
  refine ⟨⟨cnt.1.1, fun _ u _ => caps_of_skel (caps_serve _ (cnt.1.2 _) (fun f s => (plain_served (hostAt_pointwise g gz C Qa Qs Qr) · s)) _) ?_⟩,
    fun u _ => ?_⟩
  · exact calls (c := userCost 1 0) (fun y => by cases y <;> rfl) ((paid 1 0 ..).mono (by simp))
  · exact calls (c := userCost 0 1) (fun y => by cases y <;> rfl) ((paid 0 1 ..).mono (by simp))
theorem environment_shadow (cnt : 𝒜.Counts q d h M) :
    Alike (around g C Qa Qs Qr fun x => (𝒜.shadow x).via (rightAt gz)) ((environment g gz C Qa Qs Qr 𝒜).shadow ()) := by
  refine Alike.draw _ fun u _ => ?_
  have e : (fun y w => (rightAt gz y).serve (hosting g C Qa Qs Qr) w) = hostAt g gz C Qa Qs Qr := by
    funext y w; rcases y with x | z; exacts [serve_call .., rfl]
  show Alike (_ <$> _) _
  rw [serve_via, e]
  exact shadow_serve (fun f w => pure (Won g (model₃ Γ Qa Qs Qr) f w.log)) (cnt.1.2 _) (fun _ => stays_plain (hostAt_pointwise g gz C Qa Qs Qr)) _ _

/-! ## The fronts -/
theorem slot_read (s : Bench Γ) (z : Ora₃ Γ) : Slot (fun _ => true) 1 (s.read z) := by
  obtain ⟨c, e, h⟩ | ⟨v, h⟩ | ⟨-, y, e, h⟩ := read_form s z <;> rw [h]
  exacts [.inl ⟨c, e, rfl⟩, .inr ⟨.ret v, trivial, rfl⟩, .inr ⟨.ask y fun r => .ret (e r), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩]
theorem slot_bench (s : Bench Γ) (z : Ora₃ Γ) : Slot isQuery 1 (bench (V := V) (s.read z)) := by
  obtain ⟨c, e, h⟩ | ⟨v, h⟩ | ⟨-, y, e, h⟩ := read_form s z <;> rw [h]
  exacts [.inl ⟨c, e, rfl⟩, .inr ⟨.ret v, trivial, rfl⟩, .inr ⟨.ask (.inr (.inr y)) fun r => .ret (e r), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩]
variable (u : (types Γ).Pub × (Party Γ.ρ → State₂ Γ))
/-- The environment above the board and the simulator. -/
def upperFront : _root_.Quantum.Extract.Front (Two (Move.Reply (S := scheme₃ Γ)) V) (Forgery (types Γ)) (Cell Γ) (Tag Γ) Dig (Apart.Ans (Γ := Γ)) Prop :=
  ⟨Argument.Host.Run Γ × Noted Γ × Bench Γ × Ideal Γ, (.start C u, {}, {}, {}),
    Law.nest (hostAt g gz C Qa Qs Qr) (serving C (Γ.ρ.N * Qa) (fun z s => (·, s) <$> s.1.read z) (benching C)),
    fun f s => pure (Won g (model₃ Γ Qa Qs Qr) f s.1.log)⟩
/-- The reduction, and the reduction above the game over the board. -/
def middleFront : _root_.Quantum.Extract.Front (Two (Move.Reply (S := scheme₃ Γ)) V) (Forgery (types Γ)) (Cell Γ) (Tag Γ) Dig (Under₂ (Γ := Γ) V)
    (Forgery (types Γ)) :=
  ⟨Kept' Γ, (⟨u.1, []⟩, fun _ => ((u.1.1, {}, { key := ⟨0, 0⟩, pair := 0 }), fun _ => none), {}), measurer C Qa Qs Qr u.1.1, fun f _ => pure f⟩
def lowerFront := (middleFront C Qa Qs Qr u).above (ground g gz Qa Qs Qr) ⟨⟨u.1, C.toList.map .corrupt⟩, u.2, {}⟩
  fun f c => pure (Won g (model₂ Γ Qa Qs Qr) f c.log)
theorem upper_answers : (upperFront g gz C Qa Qs Qr u).Answers isQuery (fun _ => true) 1 := by
  rintro (x | z) s hx
  swap; · exact ⟨.ret _, .inr ⟨.ret _, trivial, rfl⟩, rfl⟩
  cases x <;> try cases hx
  rename_i y
  rcases y with y | y | y
  · exact ⟨.ret _, .inr ⟨.ret _, trivial, rfl⟩, rfl⟩
  · exact ⟨.ret _, .inr ⟨.ret _, trivial, rfl⟩, rfl⟩
  · refine ⟨_, slot_read s.2.2.1 y, ?_⟩
    simp only [upperFront, Law.nest, hostAt, hosting, serve_map, serve_call, serving, Functor.map_map]; rfl
theorem measurer_answers (k) (x : Move (scheme₃ Γ) ⊕ Z) (s) (hx : isQuery x) :
    ∃ f, Slot isQuery 1 f ∧ measurer (V := V) C Qa Qs Qr k x s = (·, s) <$> f := by
  rcases x with x | z
  swap; · exact ⟨_, .inr ⟨call (R := Under₂ V) (.inr (.inl z)), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, rfl⟩
  cases x <;> try cases hx
  rename_i y
  rcases y with y | y | y
  · exact ⟨_, .inr ⟨call (R := Under₂ V) (.inl (.oracle (.inl y))), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, rfl⟩
  · exact ⟨_, .inr ⟨call (R := Under₂ V) (.inl (.oracle (.inr y))), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, rfl⟩
  · exact ⟨_, slot_bench s.2.2 y, rfl⟩
theorem ground_pointwise : Law.Pointwise isQuery (fun _ => true) 1 (ground g gz Qa Qs Qr) := by
  rintro (x | z | z) c hx
  · cases x <;> try cases hx
    exact ⟨.ret _, trivial, rfl⟩
  · exact ⟨.ret _, trivial, rfl⟩
  · exact ⟨call z, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
theorem same_reads (x s s') (hx : isQuery x) (rel : Matched C u.1.1 s s') :
    Prod.fst <$> (upperFront g gz C Qa Qs Qr u).host x s = Prod.fst <$> (lowerFront g gz C Qa Qs Qr u).host x s' := by
  rcases x with x | z
  swap; · rfl
  cases x <;> try cases hx
  rename_i y
  rcases y with y | y | y
  · rfl
  · rfl
  · simp only [upperFront, Law.nest, hostAt, hosting, serve_map, serve_call, serving, Functor.map_map, lowerFront, middleFront,
      _root_.Quantum.Extract.Front.above, measurer, bench_ground, rel.2.1]
theorem linked_move (tame : g.Tame) (hK : 0 < Γ.ρ.K) (x s s') (hx : ¬ isQuery x) (rel : Matched C u.1.1 s s') :
    Databases.Linked (fun _ _ => False ∨ False) (fun r r' => r.1 = r'.1 ∧ Matched C u.1.1 r.2 r'.2) 0
      ((upperFront g gz C Qa Qs Qr u).host x s) ((lowerFront g gz C Qa Qs Qr u).host x s') := by
  intro τ H t
  rcases x with x | z
  swap; · exact (hx rfl).elim
  have := (matched_move H g gz C _ Qa Qs Qr tame hK x hx s s' t rel).of_map
  simp only [upperFront, Law.nest, lowerFront, middleFront, _root_.Quantum.Extract.Front.above, lawWith_map, lawWith_serve, PMF.map_comp]
  exact Coupled.map (this.mono (fun _ _ e => .inr e) le_rfl le_rfl)
theorem matched_start (hu : u ∈ (first Γ).support) :
    Matched C u.1.1 (upperFront g gz C Qa Qs Qr u).start (lowerFront g gz C Qa Qs Qr u).start := by
  refine ⟨Good.start hu, rfl, rfl, rfl, ?_, fun l hl => ⟨?_, nofun⟩⟩
  · have j : joins₂ (plainLog (Argument.Host.Run.start C u).log) = [] ∧ answers₂ (plainLog (Argument.Host.Run.start C u).log) = [] ∧
        joins₂ (Γ := Γ) ⟨u.1, C.toList.map .corrupt⟩ = [] ∧ answers₂ (Γ := Γ) ⟨u.1, C.toList.map .corrupt⟩ = [] := by
      simp [joins₂, answers₂, plainLog, Argument.Host.Run.start]
    show Logs C (Argument.Host.Run.start C u).log ⟨u.1, []⟩ ⟨u.1, C.toList.map .corrupt⟩
    exact ⟨rfl, by funext l; simp [Log.Corrupt], by simp [Log.Started, Argument.Host.Run.start], by simp [Log.Noted, Argument.Host.Run.start],
      ⟨by rw [j.1]; rfl, by rw [j.1]; exact fun _ _ => .rfl, j.2.1⟩, ⟨by rw [j.1, j.2.2.1], by rw [j.1, j.2.2.1]; exact fun _ _ => .rfl,
        by rw [j.2.1, j.2.2.2]⟩⟩
  · obtain ⟨a, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
    obtain ⟨d, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
    obtain ⟨K, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hu
    exact ⟨rfl, rfl, fun _ => rfl, nofun⟩

/-! ## The counts of the reduction -/
theorem measuring_counts (hN : Γ.ρ.N ≤ 20) (hK : Γ.ρ.K ≤ 375) (hK' : 8 ≤ Γ.ρ.K) (cnt : 𝒜.Counts q d h M) :
    (measuring C Qa Qs Qr 𝒜).Counts q d (h + 2 ^ 21 * M) (2 ^ 5 * M) := by
  have paid (a b x k s) : Paid (benchCost a b) ((𝒜.tree x).serve (measurer C Qa Qs Qr k) (fun f _ => pure f) s).skel
      (a * h + (2 ^ 21 * a + 2 ^ 5 * b) * M) := by
    rw [skel_served]
    exact Count.rest (f := fun r => pure r.1) (serve (measurer_cost C hN hK hK' _ _ _ _) (two _ _ (cnt.1.2 x).skel (cnt.2 x)) _) fun _ => trivial
  have caps (x k s) := caps_serve (h := measurer C Qa Qs Qr k) (ok' := Slot isQuery 1) (fun f _ => pure f) (cnt.1.2 x) (fun f s' hf =>
    _root_.Quantum.Extract.slot_front (α := Unit) (F := ⟨_, s, measurer C Qa Qs Qr k, fun f _ => pure f⟩) (fun x s => measurer_answers C Qa Qs Qr k x s) hf s') s
  refine ⟨⟨(_root_.Quantum.Extract.mass_empty _).trans cnt.1.1, fun x => _root_.Quantum.Extract.caps_compress mark ∅ (caps_of_skel (caps ..) ?_)⟩,
    fun x => (_root_.Quantum.Extract.caps_compress mark (o := isQuery) (j := 1) (q := q) (d := d) ∅ (caps_of_skel (caps ..) ?_)).skel⟩
  · exact calls (c := benchCost 1 0) (fun y => by rcases y with _ | _ | y | _ <;> first | rfl | (cases y <;> rfl)) ((paid 1 0 ..).mono (by simp))
  · exact calls (c := benchCost 0 1) (fun y => by rcases y with _ | _ | y | _ <;> first | rfl | (cases y <;> rfl)) ((paid 0 1 ..).mono (by simp))

end Glaze.Game.At228.Quantum.Argument.Reduce
