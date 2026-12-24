import RobustTables.Statement.Batches.Translator
import MoulinTables.Proof.Engine.Rules
import Common.Tools.Calls
import Common.Tools.StatDist

/-! # From batches on messages to the functionality

The game with late leaves makes at most one call of the batches for each move of its adversary. So the counts of the adversary bound those of the
environment of the batches, and the statistical distance bounds the gap on the event of a forgery. -/
noncomputable section
namespace RobustTables.Batch
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open RobustTools (Extra)
open Firm Common.Prog

namespace Leaves
section General
variable {Q Q' Z α β γ : Type} {A : Q → Type} {A' : Q' → Type} {V : Z → Type} {o : Q → Bool}
theorem calls_aside (ν : (z : Z) → PMF (V z)) {x : Prog (Q ⊕ Z) (Two A V) α} {n} (h : x.Calls (Sum.elim o fun _ => false) n) :
    (aside ν x).Calls o n := by
  refine Calls.map ((Calls.serve (k := 1) ?_ h _).mono (by omega))
  rintro (z | z) T
  · simpa [keeps] using (Calls.call z).map
  · simp only [keeps]; split
    · trivial
    · exact (Calls.sample _ _).map
theorem calls_lift {x : Prog Q A α} {n} (h : x.Calls o n) : (lift (V := V) x).Calls (Sum.elim o fun _ => false) n := by
  simpa [lift] using Calls.via (k := 1) (o' := Sum.elim o fun _ : Z => false)
    (fun z => by simpa using Calls.call (o := Sum.elim o fun _ : Z => false) (R := Two A V) (.inl z)) h
theorem calls_own (z : Z) (n) : (own (A := A) (V := V) z).Calls (Sum.elim o fun _ => false) n := Calls.call_zero rfl n
/-- A program whose calls are all answered with no marked call makes none. -/
theorem calls_via {g : (c : Q') → Prog Q A (A' c)} (h : ∀ c, (g c).Calls o 0) (x : Prog Q' A' α) (n) : (x.via g).Calls o n :=
  (Calls.via (k := 0) (o := fun _ => false) (m := 0) (by simpa using h) (Calls.none x 0)).mono (Nat.zero_le _)
theorem zero_bind {x : Prog Q A α} {f : α → Prog Q A β} {n} (a : x.Calls o 0) (b : ∀ y, (f y).Calls o n) : (x >>= f).Calls o n :=
  Calls.bind_le a b (by omega)
theorem bind_zero {x : Prog Q A α} {f : α → Prog Q A β} {n} (a : x.Calls o n) (b : ∀ y, (f y).Calls o 0) : (x >>= f).Calls o n :=
  Calls.bind_le a b (by omega)
theorem calls_mapM {f : α → Prog Q A β} (h : ∀ a, (f a).Calls o 0) (l : List α) : (l.mapM f).Calls o 0 := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact zero_bind (h a) fun _ => zero_bind ih fun _ => trivial
theorem calls_foldlM {f : β → α → Prog Q A β} (h : ∀ b a, (f b a).Calls o 0) (l : List α) (b : β) : (l.foldlM f b).Calls o 0 := by
  induction l generalizing b with
  | nil => trivial
  | cons a l ih => rw [List.foldlM_cons]; exact zero_bind (h b a) ih
/-- Values that only marked calls give number no more than these calls. -/
theorem few_of_calls {f : (c : Q) → A c → Option β} (hf : ∀ c r, o c = false → f c r = none) {x : Prog Q A α} {m : ℕ} (h : x.Calls o m) :
    Few f m x ∅ := by
  suffices ∀ n S, x.Calls o n → #S + n ≤ m → Few f m x S from this m ∅ h (by simp)
  clear h
  induction x with
  | ret a => exact fun n S _ h => (Nat.le_add_right ..).trans h
  | draw l k ih => exact fun n S h e b => ih b n S (h b) e
  | ask c k ih =>
    refine fun n S h e r => ih r _ _ (h.2 r) ?_
    have a := h.1
    have b : #(S ∪ (f c r).toFinset) ≤ #S + (o c).toNat := (card_union_le ..).trans (Nat.add_le_add_left (by
      cases e : o c
      · simp [hf c r e]
      · cases f c r <;> simp) _)
    omega
end General

variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')}
  {Q α : Type} {A : Q → Type} {o : Q → Bool} (X : Rules F C C') (N : ℕ) (late : Bool) (W : Ports E Q A) (key : Key)
/-- The mark, on the calls of honest code. -/
abbrev inCode (o : Q → Bool) : Q ⊕ Inner Y → Bool := Sum.elim o fun _ => false
theorem calls_party (x : Y.firm.Whole α) (n) : (party (A := A) x).Calls (inCode o) n :=
  calls_via (g := fun z => own (V := Inner.Val) (.inl z)) (fun _ => Calls.call_zero rfl 0) x n
theorem calls_hashed (z : Bytes) (n) : (hashed (Y := Y) (A := A) z).Calls (inCode o) n := calls_own _ n
theorem calls_covered (s : Home Y) (a) : (covered (C' := C') (A := A) key s a).Calls (inCode o) 0 := zero_bind (calls_own _ 0) fun _ => trivial
theorem calls_stepped (x) (s : Home Y) : (stepped (C := C) (A := A) N key x s).Calls (inCode o) 0 := (calls_party ..).map
theorem calls_rooted (peek : ∀ j n, (W.peek j n).Calls o 0) (s : Home Y) (j n rid r) : (rooted late W key s j n rid r).Calls (inCode o) 0 := by
  unfold rooted
  dsimp only
  split
  · exact zero_bind (calls_mapM (fun _ => (Calls.sample _ 0).map) _).map fun _ => zero_bind (calls_party ..) fun _ => trivial
  · exact zero_bind (calls_lift (peek ..)) fun _ => zero_bind (calls_party ..) fun _ => zero_bind (calls_party ..).map fun _ =>
      zero_bind (calls_party ..) fun _ => trivial
theorem calls_moved (x) (s : Home Y) : (moved (C := C) (C' := C') (A := A) N late key x s).Calls (inCode o) 0 := by
  cases x <;> simp only [moved]
  case ask z => exact Calls.map (by cases s.set z; exacts [calls_party .., trivial])
  case keys => exact (calls_party ..).map
  case pass =>
    refine Calls.ite (zero_bind (calls_foldlM (fun _ _ => ?_) ..) fun _ => trivial) trivial
    exact zero_bind (calls_covered ..) fun _ => trivial
  case hold => exact Calls.ite (calls_stepped ..).map trivial
  case audit => exact Calls.ite (calls_party ..).map trivial
  case sums => exact Calls.ite (zero_bind (calls_party ..) fun _ => zero_bind (calls_party ..) fun _ => trivial) trivial
  case single => exact Calls.ite (calls_party ..).map trivial
  case late => exact (calls_stepped ..).map
  all_goals trivial

/-- The ports make a marked call only for a move that `c` marks, and then one. -/
structure Passes (o : Q → Bool) (c : Bytes ⊕ Turn Y E → Bool) : Prop where
  hash : ∀ z, (W.ask (.inl z)).Calls o (c (.inr (.hash z))).toNat
  fix : ∀ k m, (W.ask (.inr (.fix k m))).Calls o 0
  draw : ∀ j, (W.ask (.inr (.draw j))).Calls o (c (.inr (.draw j))).toNat
  start : ∀ j t, (W.ask (.inr (.start j (.inr t) ()))).Calls o (c (.inr (.start j t))).toNat
  post : ∀ j n (z : Post E), (W.ask (.inr (z.ask j n))).Calls o (c (.inr (.post j n z))).toNat
  result : ∀ j n, (W.ask (.inr (.result j n))).Calls o 0
  peek : ∀ j n, (W.peek j n).Calls o 0

variable {W} {c : Bytes ⊕ Turn Y E → Bool}
theorem calls_turn (h : Passes W o c) (υ) (x : Turn Y E) (s : Home Y) : (turn X N late W key υ x s).Calls (inCode o) (c (.inr x)).toNat := by
  cases x <;> simp only [turn]
  case hash => exact (calls_lift (h.hash _)).map
  case key => trivial
  case fix => exact Calls.ite trivial ((calls_lift (h.fix ..)).map.mono (Nat.zero_le _))
  case read => trivial
  case draw => exact Calls.ite trivial (calls_lift (h.draw _)).map
  case start => exact Calls.ite (calls_lift (h.start ..)).map trivial
  case post =>
    refine bind_zero (calls_lift (h.post ..)) fun g => ?_
    split
    · exact Calls.ite (calls_rooted late W key h.peek ..).map trivial
    · trivial
  case collect j n =>
    cases s.runs j n with
    | none => trivial
    | some r =>
      refine Calls.mono (a := 0) (Calls.ite (zero_bind (calls_lift (h.result ..)) fun g => ?_) trivial) (Nat.zero_le _)
      split
      · split
        · exact zero_bind (calls_party ..).map fun _ => trivial
        · trivial
      · trivial
  case cover => exact Calls.ite ((calls_covered ..).map.mono (Nat.zero_le _)) trivial
  case move => exact Calls.ite ((calls_moved ..).mono (Nat.zero_le _)) trivial
theorem calls_play (h : Passes W o c) (ν) {P : KeyShown → Player Y E (Bytes × Sig)} {n} (hP : ∀ w, Prog.Calls c (P w) n) :
    (play X N ν late W P).Calls o n := by
  refine calls_aside _ (Calls.sample_bind fun key => Calls.sample_bind fun w => Calls.sample_bind fun υ =>
    bind_zero ((Calls.serve (k := 1) ?_ (hP w) _).mono (by omega)) fun r => calls_via (fun z => calls_hashed z 0) _ 0)
  rintro (z | x) s
  · exact (calls_hashed ..).map
  · simpa using calls_turn X N late key h υ x s

/-- The call is a start. -/
def isStart : E.Call → Bool | .inr (.start ..) => true | _ => false
/-- The counts of the game with late leaves, as an environment of the batches. -/
theorem counts (ν) {P : KeyShown → Player Y E (Bytes × Sig)} {h h' h'' m b a} (hP : ∀ w, (P w).Calls h h' h'' m b a) :
    (⟨h'', h'', h'', h'', m, m, m, m, m, m, m⟩ : Extra.Counts).Bound (lately X N ν P) := by
  have hashes {o : E.Call → Bool} (e : ∀ z, o (.inr z) = false) : (lately X N ν P).Calls o h'' :=
    calls_play X N true ⟨fun _ => Calls.call_one _, fun _ _ => Calls.call_zero (e _) _, fun _ => Calls.call_zero (e _) _, fun _ _ => Calls.call_zero (e _) _,
      fun _ _ _ => Calls.call_zero (e _) _, fun _ _ => Calls.call_zero (e _) _, fun _ _ => Calls.pure _ _⟩ ν fun w => (hP w).2.2.1
  have moves {o : E.Call → Bool} (e : ∀ z, o (.inl z) = false) (fix : ∀ k m, o (.inr (.fix k m)) = false) (result : ∀ j n, o (.inr (.result j n)) = false) :
      (lately X N ν P).Calls o m :=
    calls_play X N true ⟨fun _ => Calls.call_zero (e _) _, fun _ _ => Calls.call_zero (fix ..) _, fun _ => Calls.call_one _, fun _ _ => Calls.call_one _,
      fun _ _ _ => Calls.call_one _, fun _ _ => Calls.call_zero (result ..) _, fun _ _ => Calls.pure _ _⟩ ν fun w => (hP w).2.2.2.1
  have starts := moves (o := isStart) (fun _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  have taken : ∀ (c : E.Call) (r : Extra.Call.Ans E c), isStart c = false → c.taken r = none := by
    rintro (z | z) r e
    · rfl
    · cases z <;> first | rfl | cases e
  refine ⟨hashes fun _ => rfl, hashes fun _ => rfl, hashes fun _ => rfl, hashes fun _ => rfl, moves ?_ ?_ ?_, moves ?_ ?_ ?_, moves ?_ ?_ ?_, moves ?_ ?_ ?_,
    moves ?_ ?_ ?_, moves ?_ ?_ ?_, few_of_calls taken starts⟩
  all_goals first | exact fun _ => rfl | exact fun _ _ => rfl
end Leaves

theorem fromTools_of (good : ProgramGood) : FromTools := fun batches p F Y C C' E X ε J => by
  have g := good p F C C' X J.frame J.rules J.fine.ok.holders.2.1.ge
  haveI : Subsingleton (F.setting C C').Entry := inferInstanceAs (Subsingleton Unit)
  haveI : Subsingleton (F.setting C C').Read := inferInstanceAs (Subsingleton Unit)
  exact batches _ E (Run.setting_ok F J.one J.fine.sub) X.profile matching g.1 (fun x y h => (g.2 x y h).1) J.fields.1 J.fields.2 0
    (.inr fun x y h => (g.2 x y h).2)
theorem toRuns : ToRuns := fun p F Y C C' E X N ν P h h' h'' m b a ε _ real hP => by
  rw [← sub_le_iff_le_add']
  exact ((le_abs_self _).trans (abs_apply_sub_le _ _ True)).trans (real Prop _ _ (Leaves.counts X N ν hP))

end RobustTables.Batch
