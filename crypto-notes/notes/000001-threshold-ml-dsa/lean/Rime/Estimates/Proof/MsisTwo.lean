import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Model.Protocol
import Shared.Games.Ring.CodeRime
import Shared.Games.Signatures.BytesOneRime
import Shared.Games.Signatures.TwoCore
open Common.Hop
noncomputable section
namespace Rime.Estimates.Sess
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {Q Z α σ : Type} {R : Q → Type} {V : Z → Type}

theorem leaves_serve {Inv : σ → Prop} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    (keep : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    Leaves (fun r => Inv r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw q k ih => exact fun b => ih b hs
  | ask x k ih => exact leaves_bind (p := h x s) (keep x s hs) fun r hr => ih r.1 hr
theorem lazy_sample {β : Type} (ν : (z : Z) → PMF (V z)) (p : PMF α) (k : α → Prog Z V β) (t : Tab V) (b : β) :
    lazy ν (sample p >>= k) t b = avg p fun a => lazy ν (k a) t b := PMF.bind_apply ..
theorem avg_sample {β : Type} (ν : (z : Z) → PMF (V z)) (p : PMF α) (k : α → Prog Z V β) (t : Tab V) (φ) :
    avg (lazy ν (sample p >>= k) t) φ = avg p fun a => avg (lazy ν (k a) t) φ := avg_bind ..
theorem pair_map {β γ : Type} (E : α × β → γ) (p : Prog Z V α) (q : Prog Z V β) :
    E <$> (p >>= fun a => (a, ·) <$> q) = p >>= fun a => q >>= fun b => pure (E (a, b)) :=
  (Law.bind_assoc ..).trans (congrArg _ (funext fun _ => Law.bind_assoc ..))
theorem eval_pointOf (g : (z : Z) → V z) (f : Bytes → Prog Z V Out) (k : PK) (msg y : Bytes) :
    Hop.eval g (pointOf f k msg y) = (Strong.sigDecode y).bind fun s =>
      let H := fun b => Hop.eval g (f b); let x := take 64 (H (take 64 (H k.encode) ++ msg)) ++ w1Encode (w1At k s (H s.ct))
      if size (centred s.z) < 524288 - 196 ∧ s.ct = take 48 (H x) then some x else none := by
  unfold pointOf
  cases Strong.sigDecode y with
  | none => rfl
  | some s => simp only [Option.elim, verify, recompute, digest, eval_bind, eval_pure, Option.bind]; rfl
theorem noDraw_pointOf {f : Bytes → Prog Z V Out} (hf : ∀ y, NoDraw (f y)) (k : PK) (msg y : Bytes) :
    NoDraw (pointOf f k msg y) := by
  unfold pointOf
  cases Strong.sigDecode y with
  | none => trivial
  | some s =>
    simp only [Option.elim, verify, recompute, digest]
    repeat first | exact hf _ | exact noDraw_pure _ | refine noDraw_bind ?_ fun _ => ?_
def zOf (y : Bytes) : Vec 5 Fq := (Strong.sigDecode y).elim 0 (·.z)
def Solves (A : Mat) (x : Vec 5 Fq × Vec 6 Fq) : Prop :=
  x ≠ 0 ∧ A.app x.1 + x.2 = 0 ∧ size (centred x.1) ≤ 1048182 ∧ size (centred x.2) ≤ 1047554
theorem solves_of_points {g : (z : Z) → V z} {f : Bytes → Prog Z V Out} {k : PK} {msg y y' x : Bytes} (ne : y ≠ y')
    (h : Hop.eval g (pointOf f k msg y) = some x) (h' : Hop.eval g (pointOf f k msg y') = some x) :
    Solves k.A (zOf y - zOf y', -k.A.app (zOf y - zOf y')) := by
  rw [eval_pointOf, Option.bind_eq_some_iff] at h h'
  obtain ⟨s, hs, h⟩ := h; obtain ⟨s', hs', h'⟩ := h'
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h h'
  obtain ⟨⟨n, c⟩, e⟩ := h; obtain ⟨⟨n', c'⟩, e'⟩ := h'
  have ct : s.ct = s'.ct := by rw [c, c', e, e']
  have w := encodings.2.1 (List.append_cancel_left (e.trans e'.symm))
  rw [← ct] at w
  simp only [zOf, hs, hs', Option.elim]
  refine Strong.Two.solution rfl w n n' fun hz => ne (Strong.oneString y y' s hs (hs'.trans ?_))
  obtain ⟨a, b, c⟩ := s; obtain ⟨a', b', c'⟩ := s'
  have := hints_eq hz w
  simp only at ct hz this; subst ct hz this; rfl

end Rime.Estimates.Sess
