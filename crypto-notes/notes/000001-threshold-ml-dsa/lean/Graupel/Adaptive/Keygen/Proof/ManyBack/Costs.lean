import Graupel.Adaptive.Keygen.Statement.ManyBackCosts
import Graupel.Adaptive.Keygen.Proof.NetBack.Costs
import Graupel.Adaptive.Keygen.Proof.Many.Join
/-! # Part (b) for many key generations: the calls of the layers and of the solvers -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyBack
open Classical Finset Function Common Common.Threshold Common.Hop Graupel.Falls Graupel.Proof
open Graupel.Keygen.Whole (Names)
open Graupel.Keygen.Whole.Counting (serve_one calls_aside)
open Graupel.Keygen.Program (netMark reduce)
open Graupel.Falls.Signer (costs_run)
open Net (Seat rivals)
open Counting After.Exact
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N} {m : ℕ}

/-! ## All sessions but one -/
/-- The mark a on the moves of Network and b on the looks at pads. -/
abbrev mark (a : Net.Move T N F → Bool) (b : Bool) : Focus T N F → Bool := Sum.elim (Sum.elim a fun _ => b) fun _ => false
theorem none_mapM {Q α β : Type} {R : Q → Type} {o : Q → Bool} {f : α → Prog Q R β} (u : ∀ a, Law.Calls o (f a) 0) :
    ∀ l : List α, Law.Calls o (l.mapM f) 0
  | [] => by rw [List.mapM_nil]; trivial
  | a :: l => by rw [List.mapM_cons]; exact calls_add (n := 0) (m := 0) (u a) fun _ => calls_add (n := 0) (m := 0) (none_mapM u l) fun _ => trivial
section
variable {a : Net.Move T N F → Bool} {b : Bool} {k k' : ℕ}
  (move' : ∀ x, (a x).toNat ≤ k * (Net.isOracle T N F x).toNat + k' * (Net.isLate T N F x).toNat) (look : b.toNat ≤ k) (step : k * 16387 ≤ k')
include move'
theorem down_calls {α : Type} {p : Keygen.Code α} {j} (u : Law.Calls (fun _ => true) p j) :
    Law.Calls (onBelow (mark a b)) (down T N D F p) (k * j) := calls_via u fun z => by
  rcases z with z | z <;> exact calls_call _ ((move' _).trans (by simp [Net.isOracle, Net.isLate, Keygen.isOracle, Move.isOracle]))
include step in
theorem inside_calls (j : ℕ) (y : Pads.Call T N F) (u : Many.Later T N loads D F c × Pads.Cover) : Law.Calls (onBelow (mark a b))
    ((Pads.answer T N D F Pads.Cover.fell y u.2).serve (fun
      | .inl (.inl y), a => down T N D F ((host T N loads D F c).answer y a) | .inl (.inr _), a => pure ((), a)
      | .inr z, a => (·, a) <$> call (Sum.inr (j, z))) u.1 : Outer T N D F _)
    (Sum.elim (fun y => if isOracle T N F y then k else k') (fun _ => 0) y) := by
  have one := Pads.answer_calls (D := D) (c := isOracle T N F) (a := 1)
    (n := Sum.elim (fun y => if isOracle T N F y then 1 else 3) fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun x => by show _ ≤ ite _ _ _; split_ifs; exacts [Bool.toNat_le _, (Bool.toNat_le _).trans (by omega)])
    (fun _ _ _ _ _ => le_rfl) Pads.Cover.fell y u.2
  have two := Pads.answer_calls (D := D) (c := (!isOracle T N F ·)) (a := 0)
    (n := Sum.elim (fun y => (!isOracle T N F y).toNat) fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun _ _ _ _ _ => le_rfl) Pads.Cover.fell y u.2
  refine Law.calls_mono (serve_pair (k := k) (k' := k * 16384) (fun y s => ?_) one two _) ?_
  · rcases y with (y | σ) | z
    · refine Law.calls_mono (down_calls move' (Many.real_calls y s)) ?_
      simp only [onBelow, Sum.elim_inl]
      cases isOracle T N F (.inl y) <;> simp
    · trivial
    · exact Law.calls_map.2 ⟨Nat.zero_le _, fun _ => trivial⟩
  · rcases y with y | z
    · simp only [Sum.elim_inl]
      cases isOracle T N F y <;> simp
      omega
    · simp
include look step
theorem sorting_calls (x u) : Law.Calls (onBelow (mark a b)) (sorting T N loads D F c x u)
    (k * (Sum.elim (Many.isOracle T N F) (fun _ => true) x).toNat + k' * (Sum.elim (Many.isLate T N F) (fun _ => false) x).toNat) := by
  have go (x) : Law.Calls (onBelow (mark a b)) (move T N D F x) (k * (Net.isOracle T N F x).toNat + k' * (Net.isLate T N F x).toNat) :=
    calls_call _ (move' x)
  obtain ⟨L, S, l⟩ := u
  rcases x with (z | i | ⟨j, y⟩ | j | ⟨j, i, r, held⟩ | ⟨e, d⟩ | d | j) | ⟨j, z⟩ <;> simp only [sorting]
  · exact Law.calls_map.2 (Law.calls_mono (down_calls move' (calls_one _)) (by simp [Many.isOracle]))
  · refine calls_ite (calls_add (m := 0) (go _) fun z => Law.calls_map.2 (none_mapM (fun ⟨_, a⟩ => ?_) _)) trivial
    rcases a with _ | a
    · trivial
    · exact Law.calls_map.2 (down_calls (j := 0) move' ((congrArg (Law.Calls _ · 0) (Many.real_fall i a.1)).mpr trivial))
  · rcases S[j]?.filter _ with _ | ⟨d, _ | a⟩
    · trivial
    · exact Law.calls_map.2 (go _)
    · refine Law.calls_map.2 (Law.calls_mono (inside_calls move' step j (.inl (.inl y)) a) ?_)
      simp only [Sum.elim_inl, Many.isOracle, Many.isLate]
      cases isOracle T N F (.inl y) <;> simp
  iterate 3 exact Law.calls_map.2 (go _)
  · refine calls_ite trivial ⟨Nat.zero_le _, ?_⟩
    rintro (_ | _ | x)
    exacts [trivial, Law.calls_map.2 (go _), Law.calls_map.2 (Law.calls_mono (down_calls move' (Many.opening_calls _ _)) (Nat.zero_le _))]
  · exact Law.calls_map.2 (go _)
  · rcases S[j]? with _ | ⟨d, _ | a⟩
    · trivial
    · exact Law.calls_map.2 (calls_call _ (by simpa [onBelow] using look))
    · exact Law.calls_map.2 (Law.calls_mono (inside_calls move' step j (.inr z) a) (Nat.zero_le _))
end
variable {A : Adversary T N D F} {qH M : ℕ}
theorem focused_calls (u : Counted T N D F A qH M) (s) :
    Law.Calls (mark (Net.isOracle T N F) true) (focused T N loads D F c A s) (qH + 16387 * M) ∧
      Law.Calls (mark (Net.isLate T N F) false) (focused T N loads D F c A s) M := by
  have one := serve_pair (sorting_calls (loads := loads) (D := D) (c := c) (a := Net.isOracle T N F) (b := true) (k := 1) (k' := 16387)
    (fun _ => le_add_right (one_mul _).ge) le_rfl le_rfl) (u s).1 (u s).2 ([], [], [])
  have two := serve_pair (sorting_calls (loads := loads) (D := D) (c := c) (a := Net.isLate T N F) (b := false) (k := 0) (k' := 1)
    (fun _ => le_add_left (one_mul _).ge) le_rfl (Nat.zero_le _)) (u s).1 (u s).2 ([], [], [])
  rw [one_mul] at one
  rw [zero_mul, zero_add, one_mul] at two
  exact ⟨calls_aside _ (calls_add (m := 0) one fun _ => trivial), calls_aside _ (calls_add (m := 0) two fun _ => trivial)⟩

/-! ## One cell -/
abbrev bare (a : Net.Move T N F → Bool) : Bare T N F → Bool := Sum.elim a fun _ => false
theorem covering_calls {X : Player T N D F} {s q} (u : Law.Calls (mark (Net.isOracle T N F) true) (X s) q)
    (v : Law.Calls (mark (Net.isLate T N F) false) (X s) M) :
    Law.Calls (bare (Net.isOracle T N F)) (covering T N D F X s) (q + 3 * M) ∧ Law.Calls (bare (Net.isLate T N F)) (covering T N D F X s) M := by
  have lift {a : Net.Move T N F → Bool} {α : Type} {p : Net.Padded.Under T N D F α} {j} (e : Law.Calls (onBelow a) p j) :
      Law.Calls (onBelow (bare a)) (p.via (fun | .inl y => call (Sum.inl (Sum.inl y)) | .inr z => call (Sum.inr z)) :
        Prog (Bare T N F ⊕ Pads.Edge) (Two (Bare.Ans T N D F) fun _ => Keygen.Whole.Padded) α) j :=
    (one_mul j) ▸ calls_via (k := 1) e fun z => by rcases z with z | z <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩
  refine ⟨calls_aside _ (Law.calls_map.2 (Law.calls_mono (serve_pair (k := 1) (k' := 3) (fun x k => ?_) u v _) (by omega))),
    calls_aside _ (Law.calls_map.2 (serve_one (fun x k => ?_) v _))⟩
  · rcases x with x | x
    · exact lift (Net.Padded.answer_calls (a := 1) (n := fun x => 1 * (mark (Net.isOracle T N F) true (.inl x)).toNat +
        3 * (mark (Net.isLate T N F) false (.inl x)).toNat) (fun _ => le_rfl) (fun _ => le_rfl)
        (fun x => le_add_right (one_mul _).ge) (fun _ _ _ _ _ => le_rfl) x k)
    · exact Law.calls_map.2 ⟨Nat.zero_le _, fun _ => trivial⟩
  · rcases x with x | x
    · exact lift (Net.Padded.answer_calls (a := 0) (n := fun x => (mark (Net.isLate T N F) false (.inl x)).toNat) (fun _ => le_rfl)
        (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) x k)
    · exact Law.calls_map.2 ⟨Nat.zero_le _, fun _ => trivial⟩
section
variable {a : Solo.Call T N F → Bool} {b : Bool} {k k' : ℕ} (play : ∀ x s, Law.Calls (Sum.elim a fun _ => b)
  (playing T N h.party F loads D x s) (if Keygen.isOracle T N F (.inl x) then k else k')) (pass : b.toNat ≤ k')
include play pass
theorem serving_calls (s x u) : Law.Calls (Many.mark c h a b) (serving T N loads D F c n h m s x u)
    (k * (bare (Net.isOracle T N F) x).toNat + k' * (bare (Net.isLate T N F) x).toNat) := by
  have toss (e d) : Law.Calls (Many.mark c h a b) (Many.toss T N F c h m e d) 0 :=
    calls_ite (Many.up_calls (Net.toss_calls ..)) ⟨le_rfl, fun _ => trivial⟩
  have watch (d w y) : Law.Calls (netMark (H := Net.alone T N F c h) a b) (Many.watch T N F c h m d w y) 0 :=
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  obtain ⟨lost, w, u⟩ := u
  rcases x with (x | j | ⟨j, i, r, held⟩ | ⟨e, d⟩ | d | j) | x
  case inl.start | inl.reply =>
    refine Law.calls_map.2 (Law.calls_mono (Net.engine_calls toss (fun _ _ _ => ?_) (fun _ _ _ _ _ _ => ?_) _ _) (Nat.zero_le _)) <;>
      exact calls_ite (Many.up_calls ⟨le_rfl, fun _ => watch ..⟩) fun _ _ => trivial
  · refine Law.calls_map.2 (Law.calls_mono (Many.solo_calls (play ..)) ?_)
    simp only [Sum.elim_inl, Net.isOracle, Net.isLate]
    cases Keygen.isOracle T N F (.inl x) <;> simp
  · refine calls_ite (Law.calls_map.2 (Law.calls_mono (n := 0) ?_ (Nat.zero_le _))) trivial
    unfold Many.look
    cases List.find? _ w.tags
    exacts [⟨le_rfl, fun _ => trivial⟩, toss ..]
  · exact calls_ite (Law.calls_map.2 (Many.up_calls ⟨by simpa [netMark, Net.isOracle, Net.isLate] using pass, fun _ => trivial⟩)) trivial
  · trivial
  · trivial
theorem cell_calls (u : Counted T N D F A qH M) (y) :
    Law.Calls (netMark (H := Net.alone T N F c h) a b) (cell T N loads D F c n h m A y) (k * (qH + 16387 * M + 3 * M) + k' * M) :=
  have v (s) := covering_calls (focused_calls (loads := loads) (c := c) u s).1 (focused_calls u s).2
  Back.calls_draw fun _ => Back.calls_draw fun _ =>
    calls_add (m := 0) (calls_aside _ (serve_pair (serving_calls play pass _) (v _).1 (v _).2 _)) fun _ => trivial
end
variable (T N loads D F c n h m A) in
/-- The adversary in the game with one party. -/
def soloist : (solo T N h.party F c).Adversary := reduce (Net.alone T N F c h) N N (rivals N h) 0 1 (cell T N loads D F c n h m A)
attribute [local irreducible] Law.Calls reduce cell in
theorem soloist_calls {o : Solo.Call T N F ⊕ Names → Bool} {b : Bool} {k k' : ℕ} (e : ∀ σ, o (.inr σ) = b) (play : ∀ x s, Law.Calls o
      (playing T N h.party F loads D x s) (if Keygen.isOracle T N F (.inl x) then k else k')) (pass : b.toNat ≤ k')
    (u : Counted T N D F A qH M) : Law.Calls o (soloist T N loads D F c n h m A ()) (k * (qH + 16387 * M + 3 * M) + k' * M) := by
  obtain ⟨a, rfl⟩ : ∃ a, o = Sum.elim a fun _ => b := ⟨o ∘ .inl, funext fun | .inl _ => rfl | .inr σ => e σ⟩
  exact Keygen.Program.Main.network_counts _ (Net.alone T N F c h) N N _ 0 1 _ a b _ (cell_calls play pass u) ()
theorem forger_eq : forger T N loads D F c n h m A = Solo.forger T N F c h.party (soloist T N loads D F c n h m A) := rfl
theorem bounded_mono {B : After.Adversary After.ideal F T N} {q q' j : ℕ} (u : After.Bounded F T N B q j) (l : q ≤ q') :
    After.Bounded F T N B q' j := fun y => ⟨Law.calls_mono (u y).1 l, (u y).2⟩
attribute [local irreducible] soloist Law.Calls in
theorem forger_bounded (u : Counted T N D F A qH M) : After.Bounded F T N (forger T N loads D F c n h m A) (qH + 16400 * M) (M + 1) := by
  have := forger_calls (B := soloist T N loads D F c n h m A) (soloist_calls (fun _ => rfl) playing_asks (Nat.zero_le _) u)
    (soloist_calls (fun _ => rfl) playing_steps (Nat.zero_le _) u) (soloist_calls (fun _ => rfl) playing_moves (Nat.zero_le _) u)
  rw [show 0 * (qH + 16387 * M + 3 * M) + 1 * M + 1 = M + 1 by ring, ← forger_eq] at this
  exact bounded_mono this (by omega)
attribute [local irreducible] soloist in
theorem within (u : Counted T N D F A qH M) : Law.Calls (fun _ => true) (soloist T N loads D F c n h m A ()) (qH + 16400 * M) :=
  Law.calls_mono (soloist_calls (b := true) (fun _ => rfl) playing_all (by simp) u) (by omega)

/-! ## The run on dummy secrets -/
section
variable {o' : After.Call After.ideal F T N → Bool} {k k' : ℕ} (act : ∀ P d b x s,
  Law.Calls (onBelow o') (Back.acting T N loads D F P d b x s) (if isOracle T N F x then k else k'))
include act
theorem answer_calls (P d b o s π who pick x u) : Law.Calls (onBelow (onBelow o')) (answer T N loads D F n P d b o s π who pick x u)
    (k * (mark (Net.isOracle T N F) true x).toNat + (3 * k + k') * (mark (Net.isLate T N F) false x).toNat) := by
  have old := NetBack.answer_calls (n := n) act P d b o s π who
  rcases x with ((x | j | ⟨j, i, r, held⟩ | ⟨e, y⟩ | y | j) | z) | x
  case inl.inl.pass => exact calls_ite (Law.calls_map.2 (old _ _)) trivial
  case inr => trivial
  all_goals exact Law.calls_map.2 (old _ _)
theorem dummy_calls {j : ℕ} (choice : ∀ x, (o' (.inr x)).toNat ≤ j) (u : Counted T N D F A qH M) (s π who pick keep κ y) :
    Law.Calls o' (dummy T N loads D F c n s π who pick keep κ A y) (j + (k * (qH + 16387 * M) + (3 * k + k') * M)) := by
  refine calls_aside _ (calls_aside _ (Back.calls_draw fun P => Back.calls_draw fun _ => Back.calls_draw fun _ => Back.calls_draw fun _ =>
    Hop.calls_add ?_ fun b => Back.calls_draw fun _ => Back.calls_draw fun _ => Hop.calls_add (m := 0)
      (serve_pair (answer_calls act _ _ _ _ _ _ _ _) (focused_calls u s).1 (focused_calls u s).2 _) fun _ => trivial))
  cases Back.rounding κ.s
  exacts [trivial, ⟨choice _, fun _ => trivial⟩]
end
theorem dummy_bounded (u : Counted T N D F A qH M) (s π who pick keep κ) :
    After.Bounded F T N (dummy T N loads D F c n s π who pick keep κ A) (qH + 16400 * M) (M + 1) := fun y =>
  ⟨Law.calls_mono (dummy_calls (k := 1) (k' := 3) (j := 0) (Back.acting_calls (j := 0) (fun _ => le_rfl)
      (fun x => by cases x <;> simp [After.isOracle, onBelow, Move.isOracle]) (fun _ => le_rfl) le_rfl) (fun _ => le_rfl) u s π who pick keep κ y) (by omega),
    Law.calls_mono (dummy_calls (k := 0) (k' := 1) (j := 1) (Back.acting_calls (j := 1) (fun _ => le_rfl)
      (fun x => by cases x <;> simp [After.isOracle, onBelow, Move.isOracle]) (fun _ => le_rfl) le_rfl) (fun _ => le_rfl) u s π who pick keep κ y) (by omega)⟩
attribute [local irreducible] Law.Calls Whole.Costs firstSome forger dummy in
theorem costs : Costs := fun T N loads D E F c n A qH M t l l' u => by
  refine ⟨fun h m => ⟨forger_bounded u, Back.asks_solving .., Back.asks_solving .., fun i => ?_⟩, dummy_bounded u, fun k i => ?_⟩
  · have low := After.central_costs After.fronted After.imitated After.paid t l l'
      (forger_bounded (loads := loads) (c := c) (n := n) (h := h) (m := m) u) 1 0 35
    refine calls_le (Back.asks_tries _ _ _) (fun o => ?_) (Nat.zero_add _).le
    cases o
    · unfold Law.Calls; trivial
    refine Back.calls_draw fun _ => Back.calls_draw fun _ => Back.calls_draw fun _ => Back.calls_draw fun a =>
      Law.calls_mono (Back.asks_forger _ (costs_run (pays_rows _ a _ 1 0 35 0 zero_le_one) low) i) ?_
    rw [Nat.max_zero]; omega
  · refine Back.calls_draw fun κ => NetBack.calls_draws _ fun s => NetBack.calls_draws _ fun π => Law.calls_mono (Back.asks_forger _
      (costs_run (After.pays_toCore Back.exactly 1 0 35 0 zero_le_one)
        (Back.central_costs t l l' (Back.reseeded_bounded (dummy_bounded u _ _ _ _ _ κ)) _ 1 0 35)) i) ?_
    rw [Nat.max_zero]; omega
end Graupel.Adaptive.Keygen.ManyBack
