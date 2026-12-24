import Rime.BoundSessions.Statement.Claims
import Rime.Proof.Bound.Fit
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit Pos)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Model
export Rime.Model (Counts Tests setting Output Sound Wired claim counting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Bound
export Rime.Bound (Choice Fit pos_counted pos_quantum)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Whole
export Rime.Whole (Wired)
end Rime.BoundSessions.Whole
namespace Rime.BoundSessions.Wide
export Rime.Wide (Ask Ask.isOra zero)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Bound Rime.BoundSessions.Keygen
variable {ρ : Row} {W : World ρ.n}

theorem chance_congr {x x' : Tests} (e : answer (W := W) x = answer x') (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)) (k least weak A) :
    chance x Φ k least weak A = chance x' Φ k least weak A := by
  have h : host x Φ = host x' Φ := by
    funext y s
    cases y with
    | inl o => rfl
    | inr y => simp only [host, e]
  simp only [chance, game, h]
theorem le_below (T : Ties) (hρ : ρ ∈ allowed) {Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)} (st : Φ.Steady) {x : Tests} {k : Counts} {weak A} {v : Gains} {N}
    (rare : ∀ e, chance ⟨false, e⟩ Φ k False weak A ≤ chance ⟨true, e⟩ Φ k False weak A + zero W v N)
    (ok : x.Ok ρ) (sd : Sound W) (u : k.Under W) :
    chance x Φ k False weak A ≤ zero W v N + (below Φ (claim weak)).chance ((down ρ W Φ.Rep).run A) := by
  obtain ⟨r, e⟩ := x
  have z : 0 ≤ zero W v N := le_max_left _ _
  have a : chance ⟨r, e⟩ Φ k False weak A ≤ chance ⟨true, e⟩ Φ k False weak A + zero W v N := by
    cases r
    · exact rare e
    · exact le_add_of_nonneg_right z
  have b : chance ⟨true, e⟩ Φ k False weak A = chance ⟨true, true⟩ Φ k False weak A := by
    cases e
    · exact chance_congr (T.2.2.1 ρ hρ (ok.resolve_left (by simp)) W true) ..
    · rfl
  rw [b, add_comm] at a
  exact a.trans (add_le_add le_rfl (T.1 ρ hρ W Φ k weak A st sd u))

theorem pass_bytes (rel : Relayed) (C : Whole.Coding (signer ρ W)) (whole) (A : Player (_root_.Rime.BoundSessions.Model.bytes C whole) (Output ρ W)) {v : Gains} {N}
    (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    v.Bounds Whole.Ask.isOra ((toBytes C whole).run ((down ρ W _).run A)) ∧
      Sends Whole.Ask.isOra ((toBytes C whole).run ((down ρ W _).run A)) N := by
  obtain ⟨b', n', -⟩ := (rel ρ W).1 _ _ A v N
  unfold toBytes
  refine ((rel ρ W).2 _ _ _ _ _ _ _ _ Sum.isLeft Whole.Ask.isOra ?_ _ v N).imp (· (b' b)) (· (n' n))
  rintro (z | y) <;> rfl
theorem pass_both (rel : Relayed) (C : Whole.Coding (signer ρ W)) (A : Player (_root_.Rime.BoundSessions.Model.both C) (Output ρ W)) {v : Gains} {N}
    (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    v.Bounds (Wide.Ask.isOra Whole.Ask.isOra) ((toBoth C).run ((down ρ W _).run A)) ∧
      Sends (Wide.Ask.isOra Whole.Ask.isOra) ((toBoth C).run ((down ρ W _).run A)) N := by
  obtain ⟨b', n', -⟩ := (rel ρ W).1 _ _ A v N
  unfold toBoth
  refine ((rel ρ W).2 _ _ _ _ _ _ _ _ Sum.isLeft (Wide.Ask.isOra Whole.Ask.isOra) ?_ _ v N).imp (· (b' b)) (· (n' n))
  rintro ((z | z) | y) <;> rfl

section
variable (T : Ties) (hρ : ρ ∈ allowed) {C' : PieceSet (setting ρ W)} {ld : Fin ρ.n} {y : Choice} (f : Bound.Fit C' ld) (oy : y.Ok)
  {x : Tests} {k : Counts} {weak : Bool} {v : Gains} {N : ℕ} (ok : x.Ok ρ) (u : k.Under W) (p : Pos v)
include T hρ f oy ok u p
theorem le_typed (H : Bound.Bound) (A) (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    chance x (_root_.Rime.BoundSessions.Model.typed _) k False weak A ≤ onTyped C' ld y weak A v N := by
  obtain ⟨-, rare, -, st, ren, rel, -⟩ := id T
  refine (le_below T hρ (st ρ W).1 (fun e => (rare ρ hρ W).1 e k _ weak A v N b n) ok f.sound u).trans (add_le_add le_rfl ?_)
  obtain ⟨b', n', -⟩ := (rel ρ W).1 _ _ A v N
  have r := (rel ρ W).2 _ _ _ _ _ (Call.Reply (T := signer ρ W)) (fun | .inl z => .ora z | .inr y => y.call)
    (fun | .inl _, r => r | .inr _, r => r) Sum.isLeft Call.isOra (by rintro (z | y); rfl; cases y <;> rfl)
    ((down ρ W (_root_.Rime.BoundSessions.Model.typed (signer ρ W)).Rep).run A) v N
  rw [(ren ρ W _).1]
  exact (H ρ hρ W C' ld y f oy _ v _ p (r.1 (b' b)) (r.2 (n' n))).1 _
theorem le_bytes (H : Whole.Bound) {w} (hw : Wired w) (whole A) (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    chance x (_root_.Rime.BoundSessions.Model.bytes (code w) whole) k False weak A ≤ onBytes C' ld y weak A v N := by
  obtain ⟨-, rare, -, st, ren, rel, -⟩ := id T
  refine (le_below T hρ (((st ρ W).2 w hw).1 whole) (fun e => ((rare ρ hρ W).2 w hw).1 whole e k _ weak A v N b n) ok f.sound u).trans
    (add_le_add le_rfl ?_)
  obtain ⟨b', n'⟩ := pass_bytes rel (code w) whole A b n
  have e := ((H ρ hρ W C' ld y f oy w whole _ v _ hw ⟨p, b'⟩ n').1 (claim weak)).1
  exact (((ren ρ W _).2 _).1 whole _).le.trans e
theorem le_both (H : Wide.Bound) {w} (hw : Wired w) (A) (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    chance x (_root_.Rime.BoundSessions.Model.both (code w)) k False weak A ≤ onBoth C' ld y weak A v N := by
  obtain ⟨-, rare, -, st, ren, rel, -⟩ := id T
  refine (le_below T hρ ((st ρ W).2 w hw).2 (fun e => ((rare ρ hρ W).2 w hw).2 e k _ weak A v N b n) ok f.sound u).trans
    (add_le_add le_rfl ?_)
  obtain ⟨b', n'⟩ := pass_both rel (code w) A b n
  have e := ((H ρ hρ W C' ld y f oy).2 w _ v _ hw ⟨p, b'⟩ n').1 (claim weak)
  exact (((ren ρ W _).2 _).2 _).le.trans e
theorem le_fewest (H : Wide.Bound) {w} (hw : Wired w) (A) (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    chance x (_root_.Rime.BoundSessions.Model.both (code w)) k True weak A ≤ onFewest C' ld y weak A v N := by
  obtain ⟨l, m⟩ := T.2.2.2.2.2.2 ρ hρ W w A hw
  refine (l x k weak).trans (sum_le_sum fun h hh => ?_)
  exact le_both (W := counting W h) T hρ ⟨(mem_sdiff.1 hh).2, f.sub, f.lead, f.small, f.sound⟩ oy ok u p H (m h).1 _
    ((m h).2.1 v b) ((m h).2.2 N n)
end

theorem bound_of (T : Ties) (H : Bound.Bound) (H' : Whole.Bound) (H'' : Wide.Bound) : Bound :=
  fun _ hρ _ _ _ _ f oy _ _ _ _ _ ok u => ⟨fun A b n => le_typed T hρ f oy ok u b.1 H A b.2 n, fun _ hw =>
    ⟨fun whole A b n => le_bytes T hρ f oy ok u b.1 H' hw whole A b.2 n,
      fun A b n => ⟨le_both T hρ f oy ok u b.1 H'' hw A b.2 n, le_fewest T hρ f oy ok u b.1 H'' hw A b.2 n⟩⟩⟩
theorem each_mono {P P' : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop}
    (h : ∀ (I Q α : Type) (R : Q → Type) o (A : I → Prog Q R α) v, P' o A v → P o A v) (H : Each P) : Each P' :=
  fun ρ hρ W C' ld y f oy x k weak v N ok u => have b := H ρ hρ W C' ld y f oy x k weak v N ok u
    ⟨fun A p => b.1 A (h _ _ _ _ _ _ _ p), fun w hw => ⟨fun whole A p => (b.2 w hw).1 whole A (h _ _ _ _ _ _ _ p),
      fun A p => (b.2 w hw).2 A (h _ _ _ _ _ _ _ p)⟩⟩
theorem counted_of (t : Tools) (H : Bound) : Counted := each_mono (by
  rintro I Q α R o A _ ⟨q, rfl, c⟩; exact ⟨pos_counted q, (t.meets _ _ _ _ _).1 A q c⟩) H
theorem quantum_of (t : Tools) (H : Bound) : Quantum := each_mono (by
  rintro I Q α R o _ _ ⟨F, q, d, h, rfl, rfl, c⟩; exact ⟨pos_quantum q d h, (t.meets _ _ _ _ _).2 F q d h c⟩) H
end Rime.BoundSessions.Model
