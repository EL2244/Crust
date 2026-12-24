import Rime.Proof.OpenSessions.Pad.Host
import Rime.Proof.OpenSessions.Shape
import Rime.Proof.Oracle.Lifted.PadGame
open Common Common.Hop Common.PadGame
noncomputable section
namespace Rime.Sess.Pair
open Classical Function Shared.Games Shared.GamesRime Common Rime.Open Rime.Tool.Hyb
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {Q Z τ α : Type} {R : Q → Type} {V : Z → Type}

section Counts
variable {Z₀ : Type} {V₀ : Z₀ → Type} (C' : PieceSet (setting ℓ W)) (ν₀ : (z : Z₀) → PMF (V₀ z)) {m : Sim ℓ W (Common.Two R V₀)} (c E)
theorem sim_profile {o : Q → Bool} {n : ℕ → ℕ} (h : ∀ x K k, Weigh o k (m.h x K) (n k)) (f : ∀ y k, Weigh o k (m.f y) (n k)) :
    (simLayer C' ν₀ m c E).Profile isOra o n := fun x s i => by
  cases x <;> first | exact ⟨_, rfl, h _ _⟩ | exact ⟨_, rfl, f _⟩ | cases i
theorem sim_own (T : Tools) {o : Q ⊕ Z₀ → Bool} {a N : ℕ} (hm : m.Costs o a 0) {B : Player ℓ W} (hB : Sends isOra B N) :
    (simLayer C' ν₀ m c E).Own isOra o B (work ℓ * a * (N + 2)) := by
  refine (T.owns _ _ _ _ _ _ _ _ (simLayer C' ν₀ m c E) isOra o B N hB).1 (fun _ => True) _ ⟨fun _ => spends_true (first_calls _),
    fun x s i _ => spends_true (answer_calls hm C' x i s), fun y s _ => ?_⟩
  show Law.Calls o (s.group.elim _ _) _
  cases s.group with
  | none => trivial
  | some g =>
    refine calls_le (n := 7 * a + 7 * a) (m := a + a) (calls_add (pointOf_calls hm.f ..) fun _ =>
      calls_add (m := 0) (pointOf_calls hm.f ..) fun _ => trivial)
      (fun _ => calls_add (m := 0) (muOf_costs hm.f _ _ _) fun _ => trivial) ?_
    have : 16 * a ≤ work ℓ * a := Nat.mul_le_mul_right _ (by unfold work; omega)
    omega
theorem shaped_costs {Q : Type} {R : Q → Type} {m : Sim ℓ W R} (hm : Shaped m) {o : Q → Bool} {a : ℕ} (h : ∀ x K, Law.Calls o (m.h x K) a)
    (f : ∀ y, Law.Calls o (m.f y) a) (c : ∀ st x n, Costs o (m.close st x n) a) (s : ∀ st n v, Costs o (m.show st n v) 0) :
    m.Costs o a 0 := by
  rw [hm]
  exact ⟨h, f, c, fun _ _ _ _ => trivial, fun _ _ => .up (calls_sample _), fun _ _ => calls_sample _, s,
    calls_sample _, fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => eager_calls f ..⟩
theorem shaped_tame {Q : Type} {R : Q → Type} {m : Sim ℓ W R} (hm : Shaped m) (c : ∀ st x n K, Leaves (·.2.next = K.next) (m.close st x n K))
    (s : ∀ st n v K, Leaves (·.2.next = K.next) (m.show st n v K)) : m.Tame := by
  rw [hm]
  exact ⟨fun _ _ _ => leaves_map _ fun _ => rfl, c, s, fun _ _ _ _ _ => ⟨rfl, fun _ e => by
    cases e; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
end Counts

abbrev Rest (skip : Pt ℓ W → Bool) := Bytes ⊕ {x : Pt ℓ W // skip x = false}
abbrev Rest.Ans (skip : Pt ℓ W → Bool) : Rest skip → Type := Common.Two (fun _ => Out) fun x => x.1.Ans
abbrev restLaw (skip : Pt ℓ W → Bool) : (z : Rest skip) → PMF (Rest.Ans skip z) := laws fipsLaw fun x => x.1.law
theorem fixed_route {Z' : Type} {V' : Z' → Type} (g : (z : Z') → V' z) (e : Z → Z') (b : (z : Z) → V' (e z) → V z) (p : Prog Z V α) :
    fixed g (p.via fun z => b z <$> call (e z)) = fixed (fun z => b z (g (e z))) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem fixed_second {Z₀ : Type} {V₀ : Z₀ → Type} (g : (z : Z₀ ⊕ Z) → Common.Two V₀ V z) (p : Prog Z V α) :
    fixed g (second p) = fixed (fun z => g (.inr z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem val_call (w : (x : Q) → τ → PMF (R x × τ)) (x : Q) (F : R x → τ → ℝ≥0∞) (t : τ) : val w F (call x) t = avg (w x t) fun r => F r.1 r.2 := by
  simp only [call, Tool.Hyb.val_ask, Tool.Hyb.val_ret]
abbrev Tables (ℓ : Line) (W : World ℓ.n) := (z : Bytes ⊕ Own ℓ W) → Low ℓ W z
abbrev plain (g : Tables ℓ W) := fun (z : Bytes ⊕ Own ℓ W) (t : Unit) => fixed g (bare z t)
theorem val_plain (g : Tables ℓ W) (z) (F : Low ℓ W z → Unit → ℝ≥0∞) : val (plain g) F (call z) () = F (g z) () := (val_call ..).trans (avg_pure ..)

def seeded : Pt ℓ W → Bool | .ns .. | .cs .. | .cm .. => true | _ => false
abbrev PadCall (ℓ : Line) (W : World ℓ.n) := Hide.Call (Msg (Stem ℓ W)) (Stem ℓ W × Seed)
abbrev PadReply : PadCall ℓ W → Type := Hide.Call.Reply (Msg.Reply Seed Stem.Ans) (Ans Seed Stem.Ans)
abbrev PadBox (ℓ : Line) (W : World ℓ.n) := PadGame.Box Seed (Stem.Ans (ℓ := ℓ) (W := W))
abbrev Under (ℓ : Line) (W : World ℓ.n) : PadCall ℓ W ⊕ Rest (seeded (W := W)) → Type := Common.Two PadReply (Rest.Ans seeded)
def padAsk (st : Stem ℓ W) (x : Seed) : Prog _ (Under ℓ W) st.Ans := above (R := PadReply) (.ask (st, x))
def aside' {skip : Pt ℓ W → Bool} (x : Pt ℓ W) (h : skip x = false) : Prog _ (Common.Two R (Rest.Ans skip)) x.Ans :=
  call (R := Common.Two R (Rest.Ans skip)) (Sum.inr (Sum.inr ⟨x, h⟩))
def padH : (x : Pt ℓ W) → Prog _ (Under ℓ W) x.Ans
  | .ns g i k x => padAsk (.ns g i k) x | .cs g i k x => padAsk (.cs g i k) x | .cm g i S x => padAsk (.cm g i S) x
  | .offer a b c => aside' (.offer a b c) rfl | .handle a => aside' (.handle a) rfl
  | .tau a b c d e => aside' (.tau a b c d e) rfl | .nonce a b => aside' (.nonce a b) rfl
  | .ct a b c d e f => aside' (.ct a b c d e f) rfl | .floor a b c => aside' (.floor a b c) rfl
def zero : (st : Stem ℓ W) → st.Ans | .ns .. => 0 | .cs .. => 0 | .cm .. => 0
def padding : Sim ℓ W (Under ℓ W) := { drawn (fun x _ => padH x) fun y => call (Sum.inr (Sum.inl y)) with
  close := fun st _ n => up ((fun r : Option st.Ans => r.getD (zero st)) <$> above (R := PadReply) (.send (.close st n)))
  «show» := fun st n v K => (fun r : Option Seed => (r.getD 0, K.show st (r.getD 0) v)) <$> above (R := PadReply) (.send (.reveal n)) }
def place : Rest (seeded (W := W)) ⊕ Stem ℓ W × Seed → Bytes ⊕ Own ℓ W
  | .inl (.inl y) => .inl y | .inl (.inr x) => .inr (.h x.1) | .inr p => .inr (.h (p.1.pt p.2))
def back : (z : Rest seeded ⊕ Stem ℓ W × Seed) → Low ℓ W (place z) → Common.Two (Rest.Ans seeded) (Ans Seed Stem.Ans) z
  | .inl (.inl _), v => v | .inl (.inr _), v => v
  | .inr (.ns .., _), v => v | .inr (.cs .., _), v => v | .inr (.cm .., _), v => v
theorem place_injective : Injective (place (ℓ := ℓ) (W := W)) := by
  rintro ((_ | ⟨x, h⟩) | ⟨_ | _ | _, _⟩) ((_ | ⟨x', h'⟩) | ⟨_ | _ | _, _⟩) e <;> simp only [place, Stem.pt] at e <;> cases e <;>
    first | rfl | cases h | cases h'
def route (z : Rest (seeded (W := W)) ⊕ Stem ℓ W × Seed) : Prog _ (Low ℓ W) (Common.Two (Rest.Ans seeded) (Ans Seed Stem.Ans) z) :=
  back z <$> call (place z)
variable (g : Tables ℓ W) (late : Bool)
def cellAt (p : Stem ℓ W × Seed) : p.1.Ans := back (.inr p) (g (place (.inr p)))
def world := PadGame.world (Sd := Seed) (Stem.law (ℓ := ℓ) (W := W)) (seedCount W) late
abbrev boxed := fun (y : PadCall ℓ W ⊕ Rest seeded) (B : PadBox ℓ W) =>
  fixed g ((Hop.under (Rest.Ans seeded) (world late) y B).via route)
theorem val_above (c : PadCall ℓ W) (F : PadReply c → _ → ℝ≥0∞) (B) : val (boxed g late) F (above (R := PadReply) c) B =
    avg (fixed (cellAt g) (world late c B)) fun r => F r.1 r.2 :=
  (val_call ..).trans (congrArg (avg · _) ((fixed_route g place back _).trans (fixed_second ..)))
theorem val_side (z) (F : Rest.Ans seeded z → _ → ℝ≥0∞) (B) : val (boxed g late) F (call (Sum.inr z)) B = F (back (.inl z) (g (place (.inl z)))) B :=
  (val_call ..).trans (avg_pure ..)
theorem val_ask' (st : Stem ℓ W) (F : st.Ans → _ → ℝ≥0∞) (x B) : val (boxed g late) F (padAsk st x) B = F ((B.cells (st, x)).getD (cellAt g (st, x))) B := by
  refine (val_above ..).trans ?_
  simp only [world, PadGame.world]
  cases B.cells (st, x) <;> exact avg_pure ..
theorem val_read (st : Stem ℓ W) (F : st.Ans → _ → ℝ≥0∞) (x) : val (plain g) F (st.read (base false) x) () = F (cellAt g (st, x)) () := by
  cases st <;> exact val_plain ..
theorem val_cell (st : Stem ℓ W) (F : st.Ans → _ → ℝ≥0∞) (x) (o : Option st.Ans) :
    val (plain g) F (o.elim (st.read (base false) x) pure) () = F (o.getD (cellAt g (st, x))) () := by
  cases o with
  | none => exact val_read ..
  | some v => exact val_pure ..
theorem values (x : Pt ℓ W) (K : Kept ℓ W) (B : PadBox ℓ W) (e : K.cells = B.cells) : ∃ a,
    (∀ F, val (boxed g late) F (padH x) B = F a B) ∧ ∀ F, val (plain g) F (overlaid (base false) x K) () = F a () := by
  have one (st : Stem ℓ W) (x) : ∃ a, (∀ F, val (boxed g late) F (padAsk st x) B = F a B) ∧
      ∀ F, val (plain g) F ((K.cells (st, x)).elim (st.read (base false) x) pure) () = F a () :=
    ⟨_, fun F => val_ask' g late st F x B, fun F => by rw [← e]; exact val_cell g st F x _⟩
  have two (x : Pt ℓ W) (h) : ∃ a : x.Ans, (∀ F, val (boxed g late) F (aside' x h) B = F a B) ∧
      ∀ F, val (plain g) F (own (.h x)) () = F a () :=
    ⟨g (.inr (.h x)), fun F => val_side g late (.inr ⟨x, h⟩) F B, fun F => val_plain g (.inr (.h x)) F⟩
  cases x with
  | ns a b c x => exact one (.ns a b c) x
  | cs a b c x => exact one (.cs a b c) x
  | cm a b c x => exact one (.cm a b c) x
  | _ => exact two _ rfl
theorem base_over (x : Pt ℓ W) : (base false x : Prog _ (Low ℓ W) _) = overlaid (base false) x .empty := by cases x <;> rfl
variable {late} {st : Stem ℓ W} {j : ℕ} {B : PadBox ℓ W}
theorem val_close (late) (F : st.Ans × Kept ℓ W → _ → ℝ≥0∞) (x K) (h : B.next ≤ j ∧ j < seedCount W) : val (boxed g late) F (padding.close st x j K) B =
    avg (unif Seed) fun sd => avg (if late then st.law else .pure (cellAt g (st, sd))) fun v =>
      F (v, K) { B with next := j + 1, made := update B.made j (some ⟨st, sd, v⟩) } := by
  refine (val_map ..).trans ((val_map ..).trans ((val_above g late (.send (.close st j)) _ B).trans ?_))
  have e {γ : Type} (p : PMF γ) : fixed (cellAt g) (sample p) = p := PMF.bind_pure p
  simp only [world, PadGame.world, if_pos h, fixed_bind, e, avg_bind']
  refine congrArg _ (funext fun sd => ?_)
  cases late
  · simp only [Bool.false_eq_true, if_false, avg_pure]; exact (avg_pure _ _).trans rfl
  · rw [if_pos rfl, if_pos rfl, fixed_bind, e, avg_bind']; exact congrArg (avg _) (funext fun v => (avg_pure _ _).trans rfl)
theorem val_show (late) (F : Seed × Kept ℓ W → _ → ℝ≥0∞) (v K) {sd v'} (h : B.made j = some ⟨st, sd, v'⟩) : val (boxed g late) F (padding.show st j v K) B =
    avg (if late then unif Seed else .pure sd) fun x => F (x, K.show st x v) { B with
      made := update B.made j none, shown := (st, x) :: B.shown
      cells := if late then update B.cells (st, x) (some v') else B.cells } := by
  refine (val_map ..).trans ((val_above g late (.send (.reveal j)) _ B).trans ?_)
  have e {γ : Type} (p : PMF γ) : fixed (cellAt g) (sample p) = p := PMF.bind_pure p
  simp only [world, PadGame.world, h, Option.elim]
  cases late
  · simp only [Bool.false_eq_true, if_false, avg_pure]; exact (avg_pure _ _).trans rfl
  · rw [if_pos rfl, if_pos rfl, fixed_bind, e, avg_bind']; exact congrArg (avg _) (funext fun v => (avg_pure _ _).trans (by congr!))
end Rime.Sess.Pair
