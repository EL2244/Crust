import Rime.Estimates.Repair.Proof.Game.Byte
import Rime.Estimates.Repair.Statement.Forgery
import Rime.Proof.Game.Relay
open Rime.Encoding Rime.Estimates.Bound Rime.Model
noncomputable section
namespace Rime.Estimates.Repair.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Model.Small
open Rime.Estimates.Bound (Choice Fit)
open Rime.Estimates.Keygen (Pos)
variable {ρ : Row} {W : World ρ.n}

section
variable {I Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {e : Q → Q'} {back : (x : Q) → R' (e x) → R x} {o : Q → Bool}
  {o' : Q' → Bool} (eo : ∀ y, o' (e y) = o y) {A : I → Prog Q R α}
include eo
theorem rename_bounds {v : Gains} (h : v.Bounds o A) : v.Bounds o' ((Model.rename R' e back).run A) := by
  refine bounds_run (Model.rename R' e back) () _ _ (fun x s hx => ⟨.ask (.inl (e x)) fun r => .ret (back x r), rfl, fun _ =>
    ⟨(eo x).trans hx, le_rfl, fun _ => trivial⟩⟩) (fun _ => trivial) (fun x s hx => ⟨?_, fun _ => trivial⟩) (fun _ _ => trivial) h
  show (o' (e x)).toNat ≤ 0
  simp [eo, hx]
theorem rename_calls {n : ℕ} (h : ∀ i, Law.Calls o (A i) n) (i) : Law.Calls o' ((Model.rename R' e back).run A i) n := by
  rw [← one_mul n]
  refine calls_run (Model.rename R' e back) _ _ 1 (fun _ => trivial) (fun x s => ⟨?_, fun _ => trivial⟩) (fun _ _ => trivial) h i
  show (o' (e x)).toNat ≤ 1 * (o x).toNat
  simp [eo]
theorem rename_sends {n : ℕ} (h : Sends o A n) : Sends o' ((Model.rename R' e back).run A) n :=
  rename_calls (o := (!o ·)) (o' := (!o' ·)) (fun y => by rw [eo]) h
end
def Passes {I Q I' Q' α α' : Type} {R : Q → Type} {R' : Q' → Type} (o : Q → Bool) (o' : Q' → Bool) (A : I → Prog Q R α)
    (B : I' → Prog Q' R' α') : Prop := (∀ v : Gains, v.Bounds o A → v.Bounds o' B) ∧ (∀ N, Sends o A N → Sends o' B (2 * N)) ∧
  ∀ q, (∀ i, Law.Calls o (A i) q) → ∀ i, Law.Calls o' (B i) q
theorem pass_typed (rel : Relayed) (A : Player (typed (signer ρ W))) : Passes Sum.isLeft Call.isOra A (inTyped A) := by
  have e : ∀ y : Ora (signer ρ W) ⊕ Send ρ W, Call.isOra (T := signer ρ W) (match y with | .inl z => .ora z | .inr y => y.call) = y.isLeft := by
    rintro (z | y); rfl; cases y <;> rfl
  exact ⟨fun v b => rename_bounds e ((rel ρ W _ _ A v 0).1 b), fun N n => rename_sends e ((rel ρ W _ _ A (Gains.counted 0) N).2.1 n),
    fun q c => rename_calls e ((rel ρ W _ _ A (Gains.counted 0) 0).2.2 q c)⟩
theorem pass_bytes (rel : Relayed) {C : Whole.Coding (signer ρ W)} {whole} (A : Player (bytes C whole)) :
    Passes Sum.isLeft Whole.Ask.isOra A (inBytes A) := by
  unfold inBytes toBytes
  refine ⟨fun v b => rename_bounds ?_ ((rel ρ W _ _ A v 0).1 b), fun N n => rename_sends ?_ ((rel ρ W _ _ A (Gains.counted 0) N).2.1 n),
    fun q c => rename_calls ?_ ((rel ρ W _ _ A (Gains.counted 0) 0).2.2 q c)⟩ <;> rintro (z | y) <;> rfl
theorem pass_both (rel : Relayed) {C : Whole.Coding (signer ρ W)} (A : Player (both C)) :
    Passes Sum.isLeft (Wide.Ask.isOra Whole.Ask.isOra) A (inBoth A) := by
  unfold inBoth toBoth
  refine ⟨fun v b => rename_bounds ?_ ((rel ρ W _ _ A v 0).1 b), fun N n => rename_sends ?_ ((rel ρ W _ _ A (Gains.counted 0) N).2.1 n),
    fun q c => rename_calls ?_ ((rel ρ W _ _ A (Gains.counted 0) 0).2.2 q c)⟩ <;> rintro ((z | z) | y) <;> rfl

section
variable (T : Ties) {k : Counts} (u : k.Under W) (c : Win)
include T u
theorem below_typed (A) : chance (typed _) k False c A ≤ (Plain.game (M := k.caps) (signer ρ W) c).chance (inTyped A) :=
  (T.1 ρ W _ k c A (T.2.1 ρ W).1 u).trans_eq ((@T.2.2.1 k.caps ρ W c).1 _)
theorem below_bytes {w : Wire (setting ρ W)} (hw : Wired w) (whole A) :
    chance (bytes (code w) whole) k False c A ≤ (@Plain.bytes k.caps _ _ (code w) whole c).chance (inBytes A) :=
  (T.1 ρ W _ k c A (((T.2.1 ρ W).2 w hw).1 whole) u).trans_eq (((@T.2.2.1 k.caps ρ W c).2 _).1 whole _)
theorem below_both {w : Wire (setting ρ W)} (hw : Wired w) (A) :
    chance (both (code w)) k False c A ≤ (@Plain.both k.caps _ _ (code w) c).chance (inBoth A) :=
  (T.1 ρ W _ k c A ((T.2.1 ρ W).2 w hw).2 u).trans_eq (((@T.2.2.1 k.caps ρ W c).2 _).2 _)
end
theorem fit_counting {C' : PieceSet (setting ρ W)} {ld} (f : Fit C' ld) {h : Fin ρ.n} (hh : h ∉ W.C) : Fit (G := setting ρ (counting W h)) C' ld :=
  ⟨hh, f.sub, f.lead, f.small, f.sound⟩

theorem bound_of {p : ∀ [Caps], Wide.Route} (T : Ties) (H : ∀ [Caps], Plain.Bound p.toRoute) (R : ∀ [Caps], Plain.Bytes.Rare)
    (H' : ∀ [Caps], Whole.Bound p.toRoute) (H'' : ∀ [Caps], Plain.Bytes.Bound p) : Bound p := by
  intro ρ hρ W C' ld y f oy k c v N u
  let _ := k.caps
  have both' {W : World ρ.n} {C' : PieceSet (setting ρ W)} (f : Fit C' ld) (u : k.Under W) {w : Wire (setting ρ W)} (hw : Wired w)
      (A : Player (both (code w))) (b : Pos v ∧ v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
      chance (both (code w)) k False c A ≤ onBoth p C' ld y c A v N :=
    have s := pass_both T.2.2.2.1 A
    (below_both T u c hw A).trans (H'' ρ hρ W C' ld y f oy w _ v _ hw ⟨b.1, s.1 v b.2⟩ (s.2.1 N n) c)
  refine ⟨fun A b n => ?_, fun w hw => ⟨fun whole A b n => ?_, fun A b n => ⟨both' f u hw A b n, ?_⟩⟩⟩
  · have s := pass_typed T.2.2.2.1 A
    exact (below_typed T u c A).trans ((H ρ hρ W C' ld y f oy _ v _ b.1 (s.1 v b.2) (s.2.1 N n)).1 c)
  · have s := pass_bytes T.2.2.2.1 A
    exact (below_bytes T u c hw whole A).trans (((R ρ hρ W C' ld y f oy w hw c v _).1 whole _ (s.1 v b.2) (s.2.1 N n)).trans
      (add_le_add ((H' ρ hρ W C' ld y f oy w whole _ v _ hw ⟨b.1, s.1 v b.2⟩ (s.2.1 N n)).1 c).1 le_rfl))
  · obtain ⟨l, m⟩ := T.2.2.2.2 ρ hρ W w A hw
    exact (l k c).trans (sum_le_sum fun h hh => both' (W := counting W h) (fit_counting f (mem_sdiff.1 hh).2) u (m h).1 _
      ⟨b.1, (m h).2.1 v b.2⟩ ((m h).2.2.1 N n))
theorem each_mono {p : ∀ [Caps], Wide.Route}
    {P P' : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop}
    (h : ∀ (I Q α : Type) (R : Q → Type) o (A : I → Prog Q R α) v, P' o A v → P o A v) (H : Each p P) : Each p P' :=
  fun ρ hρ W C' ld y f oy k c v N u => have b := H ρ hρ W C' ld y f oy k c v N u
    ⟨fun A p => b.1 A (h _ _ _ _ _ _ _ p), fun w hw => ⟨fun whole A p => (b.2 w hw).1 whole A (h _ _ _ _ _ _ _ p),
      fun A p => (b.2 w hw).2 A (h _ _ _ _ _ _ _ p)⟩⟩
theorem through_of {p : ∀ [Caps], Wide.Route} (H : Bound p) : Through p :=
  ⟨H, each_mono (by rintro I Q α R o A _ ⟨q, rfl, c⟩; exact ⟨pos_counted q, (tools.meets _ _ _ _ _).1 A q c⟩) H,
    each_mono (by
      rintro I Q α R o _ _ ⟨F, q, d, h, rfl, rfl, c⟩; exact ⟨pos_quantum q d h, (tools.meets _ _ _ _ _).2 F q d h c⟩) H⟩
theorem throughs (T : Ties) : Through Wide.tested ∧ Through Wide.digested :=
  ⟨through_of (bound_of T Plain.claims.2.2.1.1 Plain.Bytes.rare Whole.claims.1 Plain.Bytes.claims.2.2.1.1),
    through_of (bound_of T Plain.claims.2.2.2.1.1 Plain.Bytes.rare Whole.digest_claims.1 Plain.Bytes.claims.2.2.2.1.1)⟩
end Rime.Estimates.Repair.Model
