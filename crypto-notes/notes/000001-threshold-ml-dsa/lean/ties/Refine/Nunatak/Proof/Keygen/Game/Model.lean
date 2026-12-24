import Refine.Nunatak.Proof.Keygen.Game.Link
/-! # The model's side of a delivery, on a fixed table -/
noncomputable section
namespace Refine.Nunatak.Keygen.Game
open Classical Function Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open Wire (world)

variable {B : Hashes} {Yb : Type} [Fintype Yb] [Nonempty Yb] {h : Coded} {T : Tables B} {F : Str32 → Name → Rec Yb × KRec field}
  {c : Party} {rs : Runs B Yb} {k : ℕ} {R : Run field (kem B) (Rec Yb)} {i : Party}
variable (T F c) in
/-- The step of party i on the input that the broadcast m or the bytes xs give. -/
def stepOf (R : Run field (kem B) (Rec Yb)) (i : Party) (m : Option (Msg field (kem B))) (honest : Bool) (xs : Party → Option Bytes) :
    Option (Outbox field (kem B) × State B) :=
  (if (R.party i).stage ≤ 2 then some (inboxOf c R i m honest) else (arriveAt T F R i c (xs c)).bind fun a =>
    (arriveAt T F R i (third i c) (xs (third i c))).map fun b => Engine.Keygen.Wire.pairUp c i a b).bind fun box =>
    ev (ans T F (R.coins i)) ((R.party i).step noExt expandA box)
theorem stepOf_some {m honest xs o} (e : stepOf T F c R i m honest xs = some o) :
    ∃ box, ev (ans T F (R.coins i)) ((R.party i).step noExt expandA box) = some o :=
  (Option.bind_eq_some_iff.1 e).imp fun _ x => x.2
theorem host_deliver (E : Expands B F) (e : rs[k]? = some R) (z : i ≠ c) (me : (R.party i).me = i) (live : ¬ (R.party i).done)
    (fit : Fit (R.party i)) (m honest xs) :
    modelHost h T F c (.inr (.deliver k i m honest xs)) rs = pure ((stepOf T F c R i m honest xs).map fun o j =>
      (o.1 j).map (travelled o.2 (R.party i).stage j), rs.set k (R.after i (R.party i).stage (stepOf T F c R i m honest xs))) := by
  have l : (R.party i).stage ≤ 9 := by unfold PState.done at live; omega
  unfold stepOf
  unfold modelHost Engine.Keygen.Wire.host
  simp only [e, z, live, or_self, if_false, Engine.Keygen.Wire.deliver, via_bind, via_map, receive_eq E me l, pure_bind]
  generalize (if (R.party i).stage ≤ 2 then some (inboxOf c R i m honest) else _) = ib
  rcases ib with _ | box
  · rfl
  simp only [Option.elim, runStep, via_map, Option.bind_some]
  rw [serve_answer R i (only_step (ext := noExt) (expand := expandA) fit _).noDraw]
  simp only [map_pure, pure_bind]
  unfold ev
  rcases o : answered (ans T F (R.coins i)) ((R.party i).step noExt expandA box).run with _ | ⟨out, st'⟩
  · rfl
  have S := stepped expandA o
  have p : (R.after i (R.party i).stage (some (out, st'))).party i = st' := update_self ..
  simp only [via_map]
  rw [send_eq (R := R.after i (R.party i).stage (some (out, st'))) E ((congrArg PState.me p).trans (S.same.1.trans me)) z
    ((Nat.lt_or_ge (R.party i).stage 9).imp Nat.le_of_lt_succ fun k => S.own.2.1 (by omega)) (me ▸ S.own.1), p]
  rfl
theorem host_done (e : rs[k]? = some R) (d : i = c ∨ (R.party i).done) (m honest xs) :
    modelHost h T F c (.inr (.deliver k i m honest xs)) rs = pure (none, rs) := by
  unfold modelHost Engine.Keygen.Wire.host
  simp only [e, d, if_true]
  rfl

end Refine.Nunatak.Keygen.Game
