import Graupel.Keygen.Quantum.Proof.Committees.Toward
import Graupel.Keygen.Quantum.Proof.Committees.Seated
import Graupel.Keygen.Quantum.Proof.Game.Code
import Graupel.Keygen.Quantum.Proof.Game.KeySolversTools
import Graupel.Keygen.Quantum.Proof.Claim.Lowers
import Graupel.Keygen.Links.Proof.CommitteesTop
/-! # The claims for many committees, from those for one committee -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Quantum.Committees
open Classical Function Common Common.Threshold Common.Channels Whole Links MoulinUnaided MoulinUnaided.EngineWire
open MoulinUnaided.Joined (serve_calls via_calls)
open Counts (weighs_keying direct low_open)

section
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Links.Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}
  {Q : ℕ} {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] {party : Fin σ.U → Fin N}
  {G : K₀ → Written.Input (OnKem.format J) κ → Key} {Φ : Rooted J.late}
/-- The keys add no call of an oracle. -/
theorem calls_keyed (y) (u : Links.Below J (κ := κ) (σ := σ)) : Law.Calls (fun _ => true) (keyed J loads F Q party G Φ y u) (Game.inner y).toNat := by
  have quiet (x) (e : Graupel.Proof.Whole.sided (Many.low 1 1) 0 x ≤ 0) :
      Law.Calls (fun _ => true) (onPublic J (keying J loads F Q party G Φ (.ask x .ret) u)) 0 :=
    via_calls (c := fun _ => true) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩)
      ((weighs_keying (a := 1) (b := 1) (p := .ask x .ret) (m := 0) ⟨e, fun _ => trivial⟩ u).calls (by rintro (_ | _) <;> exact le_rfl))
  rcases y with (z | y) | (z | y | ⟨y | y, i⟩) | y
  exacts [⟨le_rfl, fun _ => trivial⟩, quiet _ le_rfl, quiet _ le_rfl, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩,
    ⟨le_rfl, fun _ => trivial⟩, quiet _ le_rfl]
theorem plain_keyed {β : Type} {f : Netted J loads F Q κ σ β} (a : Law.Plain Game.inner f 1) (u) :
    ∃ f', Law.Plain (fun _ => true) f' 1 ∧ f.serve (keyed J loads F Q party G Φ) u = (·, u) <$> f' := by
  rcases plain_one a with ⟨b, rfl⟩ | ⟨x, hx, e, rfl⟩
  · exact ⟨.ret b, trivial, rfl⟩
  · rcases x with (z | y) | (z | y | ⟨y | y, i⟩) | y <;> try cases hx
    exacts [⟨.ask (.inl z) fun r => .ret (e r), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩,
      ⟨.ask (.inr y) fun r => .ret (e (Game.Raw.value y r)), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩,
      ⟨.ask (.inr (.toss y.1 y.2)) fun r => .ret (e ((EngineWire.entries _).e r i)), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩,
      ⟨.ask (.inr (.crs y)) fun r => .ret (e (elements.e (Early.Grid.matrices r) i)), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩]
end
attribute [local irreducible] Game.host in
theorem suits (c : Committee) : (system c).Suits 8960 := fun x => by
  let _ := c.add
  refine ⟨fun y s hy => ?_, fun y s _ => Law.calls_map.2 (serve_calls calls_keyed
    (Game.calls_host c.L c.n (c := 0) (Game.net_inner c.L c.n) (fun _ _ => le_rfl) _ _ _).law _)⟩
  obtain ⟨f, a, e⟩ := Game.host_marked c.L c.n (x.at _) y s.1 hy
  obtain ⟨f', a', e'⟩ := plain_keyed (party := c.party) (G := c.G) (Φ := c.Φ) a s.2
  exact ⟨f', a', by simp only [e, serve_map, e', Functor.map_map]⟩
theorem suits_all (l : List Committee) : (all l).Suits 8960 :=
  System.suits_all fun _ m => let ⟨c, _, e⟩ := List.mem_map.1 m; e ▸ suits c
theorem allClaim : All := fun _ => System.all_le
theorem seatedClaim (ties : Game.Ties) : Seated := fun c A l => by
  let _ := c.add; let _ := c.fin; let _ := c.ne
  exact ⟨chance_system l A, (chance_system l A).trans ((ties ..).trans (chance_committee l A).symm)⟩
theorem played : Played := ⟨suits, suits_all, fun _ _ _ u 𝒜 _ _ _ a => System.byBorn u 𝒜 a⟩

theorem _root_.Graupel.Keygen.Quantum.Is.run {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {F o o' k w m}
    (u : Is L F o o' k w m) (A) : L.run A = F A := u.1 A

/-! ## The adversary of one committee -/
variable {c : Committee}
/-- The code of seat. -/
def seatCode (c : Committee) := letI := c.add
  (⟨Unit, fun y => (fun m => (filled y.2 m, ())) <$> sample (each 128 fun _ => matrix), fun y s => (·, s) <$> asMove (loads := c.loads) (F := c.F)
    (Q := c.Q) (L := c.L) (n := c.n) (party := c.party) (G := c.G) (Φ := c.Φ) y, fun a _ => pure a⟩ :
    _root_.Quantum.Code Strings (Two Links.Public.Ans (system c).R) (Forgery types) (Unit × Moulin.Engine.Crs (Program.setup c.T c.N c.C c.R)) _ _)
attribute [local irreducible] each matrix in
theorem run_seating (A : (system c).Adversary) : (seatCode c).run A = seat c A := funext fun y => by
  let _ := c.add
  rw [seat]
  refine .trans (congrArg (Prog.draw _) (funext fun m => ?_)) (seated_apply _ y.2).symm
  exact (congrArg (· >>= _) (serve_still ..)).trans ((bind_map_left ..).trans (bind_pure _))
theorem seating_marked : Law.Pointwise (system c).marks Claim.mark 1 (seatCode c).host := by
  rintro (z | y) s hy
  all_goals refine ⟨_, ?_, rfl⟩
  exacts [⟨rfl, one_pos, fun _ => trivial⟩, ⟨hy, one_pos, fun _ => trivial⟩]
theorem seating_other (y s) (hy : ¬ (system c).marks y) : Law.Calls Claim.mark ((seatCode c).host y s) 0 := by
  cases y; exacts [absurd rfl hy, ⟨(Bool.toNat_eq_zero.2 (Bool.eq_false_iff.2 hy)).le, fun _ => trivial⟩]
theorem is_seating (c : Committee) : letI := c.add; Is (seating c) (seat c) (system c).marks Claim.mark 0 0 1 := by
  let _ := c.add
  refine (Is.relayed (by exact fun _ _ _ _ => trivial) ?_ ?_ ?_).congr fun A y => congrArg (Prog.draw _) (funext fun m => Keys.via_congr ?_ rfl)
  iterate 3 rintro _ (z | y) hy <;> first
    | exact Keys.one hy | exact Keys.one rfl | exact absurd rfl hy | exact Keys.few (Keys.off hy) | exact Keys.few (Bool.toNat_le _)
  rintro (_ | _) <;> rfl
theorem plainly_toward (c : Committee) (l p : List Committee) : Plainly (toward c l p) (all (p ++ c :: l)).marks (system c).marks 8960 := by
  induction p with
  | nil => exact System.plainly_left (suits_all l)
  | cons c' p ih => exact (System.plainly_right (suits c')).comp ih
theorem run_toward (c : Committee) (l p : List Committee) (A) : (toward c l p).run A = reach p A := by
  induction p with
  | nil => rfl
  | cons c' p ih => exact (Hop.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ A).trans (ih _)
theorem is_toward (c : Committee) (l p : List Committee) : Is (toward c l p) (reach p) (all (p ++ c :: l)).marks (system c).marks 1 8960 1 :=
  ⟨run_toward c l p, (plainly_toward c l p).passes⟩
theorem named : Named :=
  ⟨fun _ _ _ _ => ⟨fun u => ⟨(System.passes_left u).1, (System.plainly_left u).profile⟩,
    fun u => ⟨(System.passes_right u).1, (System.plainly_right u).profile⟩⟩,
    fun c => ⟨is_seating c, fun l p => ⟨is_toward c l p, (plainly_toward c l p).profile⟩⟩⟩
theorem some_reply (c : Committee) (y : (system c).Q) : Nonempty ((system c).R y) :=
  Claim.some_two (fun x => Claim.some_asking x) (fun x => Claim.some_asks x) y
theorem some_both {S : System (Forgery types)} (u : ∀ y, Nonempty (S.R y)) (y) : Nonempty (Two Links.Public.Ans S.R y) :=
  Claim.some_two (fun z => ⟨z.dist.support_nonempty.some⟩) u y
theorem some_all (l : List Committee) (y : (all l).Q) : Nonempty ((all l).R y) := by
  induction l with
  | nil => exact y.elim
  | cons c l ih => exact Claim.some_two (some_reply c) ih y
variable {q d h M : ℕ}
theorem acts_seat {A : (system c).Adversary} (u : Acts (system c).marks q d h A) : Acts Claim.mark q d h (seat c A) :=
  have := some_both (some_reply c); have := Claim.some_forgery
  run_seating A ▸ u.code (c := fun _ => false) (M := 0) (w₁ := 0) (w := 0) (w₃ := 0) (seatCode c) (B := fun _ => True) seating_marked
    (fun _ => calls_none _) (fun _ _ _ => trivial) (fun y s hy _ => Law.calls_iff.1 (seating_other y s hy)) fun _ _ _ => trivial
theorem sends_seat {A : (system c).Adversary} (u : Sends (system c).marks A M) : Sends Claim.mark (seat c A) M := fun y => by
  let _ := c.add
  rw [seat]
  erw [seated_apply]
  refine fun m _ => via_calls ?_ (u _)
  rintro (z | y) <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem sends_reach {l p : List Committee} {A : (all (p ++ c :: l)).Adversary} (u : Sends (all (p ++ c :: l)).marks A M) :
    Sends (system c).marks (reach p A) M := by
  induction p with
  | nil => exact System.sends_left u
  | cons c' p ih => exact ih (System.sends_right u)
theorem caps : Caps := by
  refine ⟨fun c l p A q d h M a s => ⟨acts_seat ?_, sends_seat (sends_reach s)⟩, fun _ _ _ u => Acts.of_calls u⟩
  have := Claim.some_forgery
  have := some_both (some_all (p ++ c :: l))
  exact run_toward c l p A ▸ (plainly_toward c l p).thin.acts a s
attribute [local irreducible] Layer.Profile Layer.comp Solvers.lowered Ideal.Rows Common.Layer.run seating toward reach seat atRun Claim.lowered
  OnKem.alone Own.passed Late.simulate Is Acts in
theorem solvers (h : Early.Named) (hN : Ideal.Named) (hB : Ideal.Behind) : Solvers := fun c l p => by
  let _ := c.add; let _ := c.fin; let _ := c.ne
  have a : Is (down c l p) (fun A => seat c (reach p A)) _ Claim.mark 1 8960 2 :=
    ((is_toward c l p).comp (is_seating c)).mono le_rfl (by norm_num) (by norm_num)
  refine ⟨fun I Q α R S F o' k w m u => a.comp u, fun g 𝒜 q d j M u => ?_⟩
  obtain ⟨b, pr⟩ := Claim.lowers h _ _ _ _ c.J c.loads _ c.F c.Q c.L c.n _ c.κ c.σ c.party c.G c.Φ g
  have e := (a.comp b).mono (k' := 5) (w' := 2 ^ 24) (m' := 1021) le_rfl (by norm_num) (by norm_num)
  obtain ⟨x, y⟩ := caps.1 c l p 𝒜.shadow q d j M (.of_caps u.1) u.2
  obtain ⟨x', y'⟩ := Late.acts_atRun (g := g) (Claim.acts_lowered c.L c.n h (Claim.acts_left c.party c.G x))
    (Claim.moves_lowered c.L c.n (Join.lower_kem c.party c.G _) y)
  have run := Is.run e 𝒜.shadow
  have := hB c.T c.N c.C c.loads _ c.F _ _ _ _ _ _ 5 _ _ 𝒜 q d j M M e.passes
    (Hop.profile_mono (Hop.Pass.profile_comp (Hop.Pass.profile_comp (plainly_toward c l p).profile (is_seating c).passes.profile) pr)
      fun k => show max (0 + max k 2) 1 ≤ max k 2 by omega) u (run ▸ (Late.acts_simulate x' y').2)
  rw [show 4 * 2 ^ 24 + 2 ^ 25 * (1021 + 1) = 2 ^ 35 by norm_num] at this
  exact ⟨(Hop.composes ..).trans (((hN _ _ _ c.loads _ c.F).1 _).trans (congrArg _ run)), this⟩

/-! ## The sum -/
/-- A property of each reduction. -/
def Each (p : (c : Committee) → (system c).Adversary → Prop) : (l : List Committee) → (all l).Adversary → Prop
  | [], _ => True | c :: l, A => p c (((system c).left (all l)).run A) ∧ Each p l (((system c).right (all l)).run A)
theorem each_sends {l : List Committee} {A : (all l).Adversary} (u : Sends (all l).marks A M) : Each (fun c B => Sends (system c).marks B M) l A := by
  induction l with
  | nil => trivial
  | cons c l ih => exact ⟨System.sends_left u, ih (System.sends_right u)⟩
theorem each_thin {I Q : Type} {R : Q → Type} [∀ x, Nonempty (R x)] {o : Q → Bool} {A : I → Prog Q R (Forgery types)} (a : Acts o q d h A)
    (s : Sends o A M) (l : List Committee) (L : Layer I R _ Strings (Two Links.Public.Ans (all l).R) _) (u : Thin L o (all l).marks 8960) :
    Each (fun c B => Acts (system c).marks q d (h + 8960 * M) B) l (L.run A) := by
  have := Claim.some_forgery
  induction l with
  | nil => trivial
  | cons c l ih =>
    have left := System.passes_left (S := system c) (suits_all l); have right := System.passes_right (S' := all l) (suits c)
    refine ⟨?_, ?_⟩ <;> erw [← Hop.composes]
    exacts [(u.comp left.2 left.1).acts a s, ih _ (u.comp right.2 right.1)]
theorem each_acts {l : List Committee} {A : (all l).Adversary} (a : Acts (all l).marks q d h A) (s : Sends (all l).marks A M) :
    Each (fun c B => Acts (system c).marks q d (h + 8960 * M) B) l A := by
  cases l with
  | nil => trivial
  | cons c l =>
    have := Claim.some_forgery
    have := some_both (some_all (c :: l))
    have : ∀ x, Nonempty (Two Links.Public.Ans ((system c).both (all l)).R x) := this
    exact ⟨(System.passes_left (suits_all l)).2.acts a s, each_thin a s l _ (System.passes_right (suits c)).2⟩
theorem holds {b} (one : Claim.Holds b) : Holds b := fun l A q d h M ε a s pos ok => by
  refine (System.all_le _ A).trans ?_
  have x := each_acts a s; have y := each_sends s
  clear a s
  induction l with
  | nil => exact le_rfl
  | cons c l ih =>
    have ⟨sized, inj, blind, correct, few⟩ := ok c (.head _)
    refine add_le_add ((chance_system sized.2.2.1 _).trans_le ?_) (ih _ (fun c m => ok c (.tail _ m)) x.2 y.2)
    exact @one _ _ _ _ _ _ _ _ _ c.L c.n _ _ _ c.add c.fin c.ne _ c.G c.Φ _ _ _ _ _ ε sized inj (acts_seat x.1) (sends_seat y.1) few pos blind correct
theorem secure (one : Claim.Secure) : Secure := holds one
theorem fromStandard (one : Claim.FromStandard) : FromStandard := fun x hx y hy => holds (one x hx y hy)
theorem sum_le (f : (c : Committee) → (system c).Adversary → ℝ) (x : ℝ) : ∀ (l : List Committee) (A : (all l).Adversary),
    (∀ c p l' (e : l = p ++ c :: l'), f c (reach p (e ▸ A)) ≤ x) → sum f l A ≤ l.length * x
  | [], _, _ => by simp [sum]
  | c :: l, A, h => by
    have h0 : f c (((system c).left (all l)).run A) ≤ x := h c [] l rfl
    have h1 := sum_le f x l (((system c).right (all l)).run A) (fun c' p l' e => by subst e; exact h c' (c :: p) l' rfl)
    simp only [sum, List.length_cons]; push_cast
    linarith
end Graupel.Keygen.Quantum.Committees
