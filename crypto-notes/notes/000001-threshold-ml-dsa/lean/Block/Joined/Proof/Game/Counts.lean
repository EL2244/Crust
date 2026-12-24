import Block.Joined.Statement.Joined
import MoulinUnaided.Proof.Joined.Counts
/-! # The calls of the reduction -/
noncomputable section
namespace Block.Joined
open Common Common.Threshold Moulin Classical Function
open MoulinUnaided.Joined (serve_calls via_calls Cnt)
open Moulin.Engine (family below)
open MoulinBlock.Engine (Rules Crs Face Mid Top Mode World advance inTop trapdoor crs hybrid simulator inIdeal)
section
variable {Q β : Type} {R : Q → Type} {c : Q → Bool} {n : ℕ}
theorem calls_ite {q q' : Prog Q R β} {b : Prop} {i : Decidable b} (h : Law.Calls c q n) (h' : Law.Calls c q' n) :
    Law.Calls c (@ite _ b i q q') n := by cases i <;> assumption
attribute [local irreducible] family Engine.elt below
variable {E : Engine.Setup} {F : Face E} {e : Top F → Bool} (hd : ∀ x l, e (.draw x l) = false)
theorem cnt_crs : Cnt c (crs : Coin.Prog Q R (Crs E)) 0 := by
  unfold crs
  repeat' first
    | exact .pure _ | refine Cnt.bind (n := 0) (m := 0) ?_ fun _ => ?_ | refine .family fun _ => ?_ | exact .elt (.below _)
include hd
theorem cnt_trapdoor : Cnt e (trapdoor : Mid F _) 0 := by
  unfold trapdoor
  repeat' first
    | exact .pure _ | refine Cnt.bind (n := 0) (m := 0) ?_ fun _ => ?_ | refine .family fun _ => ?_
    | exact .elt (.call (by rw [hd]; rfl))
theorem cnt_advance (x : Bool) (p : MoulinBlock.Engine.PartyProg E β) : Cnt e (advance (F := F) x p) 0 := by
  induction p with
  | ret b => trivial
  | coin j f ih => exact fun i _ => ih i
  | ask y f ih =>
    cases y with
    | draw l => exact ⟨by rw [hd]; rfl, fun r => by rw [hd]; exact ih r⟩
    | send _ => trivial
theorem cnt_settle (μ : Mode F) (w : World E) (i a p) : Cnt e (w.settle μ i a p) 0 :=
  (cnt_advance hd _ _).bind (m := 0) fun | .inl none | .inl (some _) | .inr _ => trivial
omit hd in
theorem cnt_four (hb : ∀ j v, Cnt e (inTop F (F.box none (.toss j v))) 0) (μ : Mode F) (w : World E) (d) : Cnt e (w.four μ d) 0 := by
  unfold World.four
  cases w.fours.lookup d.near
  exacts [.map _ (hb _ _), trivial]
/-- A move of the engine calls the later game if it is a call of that game or a pass. -/
theorem cnt_mode (hb : ∀ j v, Cnt e (inTop F (F.box none (.toss j v))) 0) (ρ : Rules E) (s : Crs E) {μ : Mode F}
    (x : MoulinBlock.Engine.Move F) (hg : ∀ i v, x = .pass i v → ∀ w a, Cnt e (μ.pass w i a v) n)
    (hx : ∀ y, x = .base y → F.outer y → (e (.base y)).toNat ≤ n) (w : World E) :
    Cnt e (MoulinBlock.Engine.answer ρ s μ x w) n := by
  cases x <;> simp only [MoulinBlock.Engine.answer]
  · split_ifs with h
    exacts [.map _ (.call (hx _ rfl h)), trivial]
  · refine .ite (Law.calls_mono ((cnt_advance hd _ _).bind (m := 0) fun r => ?_) (Nat.zero_le _)) trivial
    cases r
    exacts [cnt_settle hd _ _ _ _ _, trivial]
  · trivial
  · exact .ite (.ite (.map _ (Law.calls_mono (cnt_four hb _ _ _) (Nat.zero_le _))) trivial) trivial
  · split
    exacts [.ite (.map _ (hg _ _ rfl _ _)) trivial, trivial]
  · split
    · split
      · exact .ite (Law.calls_mono (Cnt.ite ((cnt_four hb _ _ _).bind (m := 0) fun _ => cnt_settle hd _ _ _ _ _)
          (cnt_settle hd _ _ _ _ _)) (Nat.zero_le _)) trivial
      · trivial
    · trivial
  · trivial
theorem cnt_answer (hb : ∀ j v, Cnt e (inTop F (F.box none (.toss j v))) 0) (he : ∀ v x, e (.enter v x) = false) (ρ : Rules E)
    (s : Crs E) (π j own back) (x : MoulinBlock.Engine.Move F)
    (hg : ∀ i v, x = .pass i v → ∀ a u out, Cnt e (inTop F (F.box (some v) (.final a u out))) n)
    (hx : ∀ y, x = .base y → F.outer y → (e (.base y)).toNat ≤ n) (w : World E) :
    Cnt e (MoulinBlock.Engine.answer ρ s (hybrid ρ s π j own back) x w) n := by
  refine cnt_mode hd hb ρ s x (fun i v h w a => ?_) hx w
  show Cnt e ((if _ then _ else _ : F.W → _) v) n
  split
  · unfold World.finalCall
    split
    · split
      exacts [hg _ _ h _ _ _, trivial]
    · trivial
  · simp only [MoulinBlock.Engine.real]
    cases w.entry ρ s a
    exacts [trivial, .call (by rw [he]; exact Nat.zero_le _)]
end
variable [p : Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} (a b : Bool)
/-- Calls of oracles get the mark `a` and other moves of the scheme the mark `b`. -/
def onScheme (x : Move (scheme Q)) : Bool := bif x.isOracle then a else b
/-- The calls of the ideal game that may lead to such a move. -/
def onIdeal : (face Q Z C R).Q → Bool | .inl x => onScheme a b x | .inr (_, .toss ..) => false | .inr (_, .final ..) => b
/-- The moves past the rules around the engine that may lead to such a call. -/
def onPlay : Play Q Z C R → Bool | .base (.inl x) => onScheme a b x | .reply .. | .pass .. => b | _ => false
attribute [local irreducible] crs trapdoor MoulinBlock.Engine.answer layout names
theorem admit_calls (x : Play Q Z C R) (n : ℕ) :
    Law.Calls (onPlay a b) (admit Q x n) (bif isOracle Q x then a else b).toNat := by
  have one (y : Play Q Z C R) {γ : Type} (f : y.Reply → γ) {k : ℕ} (h : (onPlay a b y).toNat ≤ k) :
      Law.Calls (onPlay a b) (f <$> (call y : Prog (Play Q Z C R) MoulinBlock.Engine.Move.Reply _)) k := ⟨h, fun _ => trivial⟩
  rcases x with (x | x) | ⟨j, ⟨_ | _ | _⟩⟩ | _ | _ | _ | _ | _
  · rcases x with _ | _ | _ | ⟨_, (_ | _ | _ | _) | _⟩ <;> first | exact one _ _ le_rfl | trivial
  · exact one _ _ (Nat.zero_le _)
  · exact one _ _ (Nat.zero_le _)
  · refine ⟨Nat.zero_le _, fun l => ⟨le_rfl, fun r => ?_⟩⟩
    show Law.Calls _ (ite _ _ _) _
    split_ifs
    exacts [one _ _ (Nat.zero_le _), trivial]
  · exact one _ _ (Nat.zero_le _)
  · exact one _ _ (Nat.zero_le _)
  · exact one _ _ (Nat.zero_le _)
  · exact ⟨Nat.zero_le _, fun l => one _ _ le_rfl⟩
  · refine ⟨Nat.zero_le _, fun l => ?_⟩
    show Law.Calls _ (ite _ _ _) _
    split_ifs
    exacts [one _ _ le_rfl, trivial, one _ _ le_rfl]
  · exact one _ _ (Nat.zero_le _)
theorem ideal_calls {β : Type} {q : Mid (face Q Z C R) β} {m}
    (h : Cnt (fun | .base y => onIdeal a b y | _ => false) q m) : Law.Calls (onBelow (onIdeal a b)) (inIdeal q) m :=
  via_calls (fun | .base _ => ⟨le_rfl, fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h
theorem simulator_calls (n : ℕ) (x : Play Q Z C R) (t) {k : ℕ} (hk : (∀ c r h o, x ≠ .reply c r h o) → (onPlay a b x).toNat ≤ k) :
    Law.Calls (onBelow (onIdeal a b)) ((simulator (α := Forgery τ) (rules n)).host x t) k :=
  ideal_calls a b (.map _ (cnt_answer (F := face Q Z C R) (e := fun | .base y => onIdeal a b y | _ => false) (fun _ _ => rfl) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => rfl) _ _ _ _ _ _ x
    (fun _ _ h _ _ _ => by subst h; exact ⟨hk nofun, fun _ => trivial⟩)
    (fun y h o => by subst h; cases y; exacts [hk nofun, nomatch o]) _))
theorem tossing_calls (n : ℕ) (x : Play Q Z C R) (t) :
    Law.Calls (onBelow (onIdeal a b)) ((tossing Q n).host x t) (onPlay a b x).toNat := by
  cases x with
  | reply c r h o =>
    refine Hop.calls_le (n := 0) (m := b.toNat) (simulator_calls a b n _ t fun h => absurd rfl (h _ _ _ _)) (fun y => ?_) (by simp [onPlay])
    exact calls_ite ⟨le_rfl, fun _ => trivial⟩ trivial
  | _ => exact simulator_calls a b n _ t fun _ => le_rfl
theorem translator_calls (x : (face Q Z C R).Q) (w) : Law.Calls (onScheme a b) (translator Q Z C R x w) (onIdeal a b x).toNat := by
  rcases x with x | ⟨_ | v, _ | _⟩
  · have : Law.Calls (onScheme a b) ((fun r => (patch Q w.1 x r, w.1, w.2.1, heard Q w.2.2 x r)) <$>
      (call x : Prog (Move (scheme Q)) Move.Reply _)) (onScheme a b x).toNat := ⟨le_rfl, fun _ => trivial⟩
    cases x <;> simp only [translator, gate] <;> (try split_ifs) <;> first | exact this | trivial
  · simp only [translator]; split_ifs; exacts [fun _ _ => trivial, trivial]
  · trivial
  · trivial
  · simp only [translator]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial, trivial]
theorem reduce_calls {A : Attacker Q Z C R} {k} (hA : ∀ i, Law.Calls (fun x => bif isOracle Q x then a else b) (A i) k) (n i) :
    Law.Calls (onScheme a b) (reduce Q n A i) k := by
  unfold reduce translate Layer.run aside
  refine Law.calls_map.2 (serve_calls (translator_calls a b) (Law.calls_map.2
    (serve_calls (c := onBelow (onIdeal a b)) (fun x T => ?_) ?_ _)) _)
  · rcases x with x | x
    exacts [⟨le_rfl, fun _ => trivial⟩, x.elim]
  · exact Hop.calls_le (n := 0) (m := k) (ideal_calls a b ((cnt_crs.bind (m := 0) fun _ => (cnt_trapdoor fun _ _ => rfl).bind (m := 0)
      fun _ => trivial))) (fun y => Hop.calls_le (m := 0) (serve_calls (tossing_calls a b n)
        (Law.calls_map.2 (serve_calls (admit_calls a b) (hA y.1) 0)) _) (fun _ => trivial) le_rfl) (by omega)
attribute [local irreducible] reduce Law.Calls
theorem counted : Counted := fun Q Z C R n A k M h1 h2 => by
  have e1 {X : Type} (f : X → Bool) : (fun x => bif f x then true else false) = f := funext fun x => by cases f x <;> rfl
  have e2 {X : Type} (f : X → Bool) : (fun x => bif f x then false else true) = (!f ·) := funext fun x => by cases f x <;> rfl
  exact ⟨fun i => e1 Move.isOracle ▸ reduce_calls true false (by rw [e1]; exact h1) n i,
    fun i => e2 Move.isOracle ▸ reduce_calls false true (by rw [e2]; exact h2) n i⟩
end Block.Joined
