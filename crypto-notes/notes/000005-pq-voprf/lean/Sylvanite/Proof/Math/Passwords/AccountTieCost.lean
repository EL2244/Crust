import Sylvanite.Proof.Math.Passwords.AccountDefs
import Sylvanite.Proof.Math.Passwords.LimitKit
/-! A step of the layer makes at most two calls. -/
namespace Sylvanite.Pw.Account
open Final Harden Web Ind
open Sylvanite.Comp hiding pure
variable {α β : Type}

def Asks (x : Lay α) (n : ℕ) : Prop := ∀ s, (x.run s).Cost (fun _ => 1) n

namespace Asks
variable {x : Lay α} {n m : ℕ}
theorem mono (h : Asks x n) (e : n ≤ m) : Asks x m := fun s => (h s).mono e
theorem pure (a : α) : Asks (pure a) n := fun _ => .pure ..
theorem throw (e : Why) : Asks (throw e : Lay α) n := fun _ => .pure ..
theorem bind {f : α → Lay β} (h : Asks x n) (k : ∀ a, Asks (f a) m) : Asks (x >>= f) (n + m) := fun s =>
  (h s).bind (by rintro ⟨_ | a, s⟩; exacts [.pure .., k a s])
theorem skip {f : α → Lay β} (h : Asks x 0) (k : ∀ a, Asks (f a) m) : Asks (x >>= f) m := (h.bind k).mono (by omega)
theorem last {f : α → Lay β} (h : Asks x n) (k : ∀ a, Asks (f a) 0) : Asks (x >>= f) n := h.bind k
theorem map (h : Asks x n) (f : α → β) : Asks (f <$> x) n := fun s =>
  Cost.bind (m := 0) (h s) (by rintro ⟨_ | a, s⟩ <;> exact .pure ..)
theorem lift (h : Asks x n) : Asks (ExceptT.lift x.run : Lay _) n := fun s =>
  Cost.bind (m := 0) (h s) fun _ => .pure ..
theorem mk (r : Except Why α) : Asks (ExceptT.mk (Pure.pure r)) n := fun _ => .pure ..
theorem get : Asks (get : Lay _) n := fun _ => .pure ..
theorem desk (p : ∀ {K St SK}, Act K St SK α) : Asks (onDesk p) n := fun s => by
  show Cost _ (onDesk p s) _
  unfold onDesk; split <;> exact .pure ..
theorem luck : Asks luck n := fun _ => .pure ..
theorem asks (q) : Asks (asks q) 1 := fun _ => (Cost.ask (w := fun _ => 1) q).map _
theorem ite {c} [Decidable c] {y : Lay α} (h : Asks x n) (k : Asks y n) : Asks (if c then x else y) n := by
  split <;> assumption

theorem opens (q h) : Asks (opens q h) 1 :=
  (asks _).last fun _ => skip (fun _ => .pure ..) fun _ => (mk _).map _

theorem lucks (l : List Unit) : Asks (l.mapM fun _ => Account.luck) 0 := by
  induction l with
  | nil => exact pure _
  | cons _ _ ih => rw [List.mapM_cons]; exact luck.skip fun _ => ih.skip fun _ => pure _

theorem closes (j r n f) : Asks (closes j r n f) 1 := by
  have k (a : Except Err Unit) : Asks (do
      discard ((List.replicate n ()).mapM fun _ => Account.luck)
      ExceptT.mk (Pure.pure (a.mapError some)) : Lay Unit) 0 := skip ((lucks _).map _) fun _ => mk _
  refine (asks _).last fun a => ?_
  dsimp only
  split
  · refine skip (fun _ => .pure ..) fun _ => ?_
    split
    · split; exacts [(throw _).skip fun _ => k _, k _]
    · split; exacts [(throw _).skip fun _ => k _, k _]
  · split
    · split; exacts [(throw _).skip fun _ => k _, k _]
    · split; exacts [(throw _).skip fun _ => k _, k _]

theorem guarded (h : Asks x n) : Asks (guardedL x) n := by
  refine (desk _).skip fun _ => (desk _).skip ?_
  rintro (_ | _)
  · exact (desk _).skip fun _ => throw _
  · refine (desk _).skip fun _ => h.lift.last fun _ => ?_
    dsimp only
    split <;> split <;> first | exact mk _ | exact skip ((desk _).lift.map _) fun _ => mk _

theorem fresh : Asks fresh n := fun _ => ((Cost.coin _ 0).map _).mono (Nat.zero_le _)
theorem set (x c refs g r rn) : Asks (setL x c refs g r rn) 1 := by
  refine fresh.skip fun _ => ?_
  have k (a b) : Asks (do
      Account.luck
      let (m, j) ← Account.opens (.call (.enrol c (two x.name (len64 g)) (two (x.read r) [1]) (a, b)))
      Pure.pure (.send m (.set j ⟨refs.headD [], c.stretch, r, a⟩ rn)) : Lay Move) 1 :=
    luck.skip fun _ => (opens _ _).last fun _ => pure _
  cases rn
  · exact (luck.skip fun _ => fresh).skip fun _ => k _ _
  · exact (pure _).skip fun _ => k _ _

theorem move (x l c refs r) : Asks (moveL x l c refs r) 1 := get.skip fun _ => (opens _ _).last fun _ => pure _

theorem test (x l c refs g r r' door ch v) : Asks (testL x l c refs g r r' door ch v) 1 := by
  have o {q h} {f : Bytes × ℕ → Move} : Asks (Account.opens q h >>= fun a => Pure.pure (f a)) 1 := (opens _ _).last fun _ => pure _
  refine get.skip fun s => ?_
  dsimp only
  repeat' first | exact o | exact throw _ | refine (throw _).skip fun _ => ?_ | split

theorem resume (l g r w) : Asks (resumeL l g r w) 1 := by
  cases w
  · refine (desk _).skip fun _ => (closes _ _ _ _).guarded.last fun _ => ?_
    split
    swap; · exact throw _
    refine get.skip fun s => ?_
    dsimp only
    repeat' first | exact pure _ | exact throw _ | refine (throw _).skip fun _ => ?_ | split
  · refine (desk _).skip fun _ => (closes _ _ _ _).guarded.last fun _ => get.skip fun s => ?_
    dsimp only
    repeat' first | exact pure _ | exact throw _ | refine (throw _).skip fun _ => ?_ | split | refine skip (fun _ => .pure ..) fun _ => ?_

theorem sized (l rs) : Asks (sized l rs) 0 := ite (throw _) (pure _)
end Asks

theorem stepL_cost (x l i t) : (stepL x l i t).Cost (fun _ => 1) 2 := by
  obtain ⟨c, d, k, e⟩ := i
  refine Cost.bind (n := 1) (m := 1) (Cost.ask (w := fun _ => 1) _) fun _ => ?_
  have q {γ δ} {o : Option δ} {y : Comp More More.Ans γ} {f : δ → Comp More More.Ans γ} (g : y.Cost (fun _ => 1) 1)
      (h : ∀ k, (f k).Cost (fun _ => 1) 1) : (o.elim y f).Cost (fun _ => 1) 1 := by cases o; exacts [g, h _]
  have u {g r r' door ch v refs} : Asks (do sized l [r, r']; onDesk ready; testL x l c refs g r r' door ch v) 1 :=
    (Asks.sized _ _).skip fun _ => (Asks.desk _).skip fun _ => .test _ _ _ _ _ _ _ _ _ _
  dsimp only
  split
  · exact .pure ..
  split
  · split
    · split <;> exact .pure ..
    · exact .pure ..
  cases e <;> dsimp only
  case enrol =>
    split
    · exact .pure ..
    refine q (.pure ..) fun _ => Cost.map (((Asks.sized _ _).skip fun _ => (Asks.desk _).skip fun _ => Asks.get.skip fun _ => ?_) _) _
    repeat' first | exact .set _ _ _ _ _ _ | refine (Asks.throw _).skip fun _ => ?_ | split
  case check | change =>
    split
    · exact .pure ..
    split <;> exact q (.pure ..) fun _ => Cost.map (u _) _
  case renew => exact q (.pure ..) fun _ => q (.pure ..) fun _ => Cost.map (((Asks.desk _).skip fun _ => .ite (.move _ _ _ _ _) (.set _ _ _ _ _ _)) _) _
  case answer => exact q (.pure ..) fun w => by cases w <;> exact q (.pure ..) fun _ => Cost.map (Asks.resume _ _ _ _ _) _
  all_goals exact .pure ..

theorem layer_light : layer.Light More.weights weights := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun q s => ?_⟩
  suffices h : (layer.step q s).Cost (fun _ => 1) (weights.call q) from ⟨.zero _, .zero _, h, h⟩
  obtain ⟨s, t⟩ := s
  cases q
  case ask x => exact (((Cost.ask (w := fun _ => 1) _).map _).map _).mono (Nat.le_succ 1)
  case step =>
    simp only [layer]
    split
    · exact (stepL_cost ..).map _
    · exact .pure ..
  all_goals exact .pure ..

theorem layer_bounds {Leak α} {M : Model Bytes H} {A : Adv M Leak _ _ α} {b} (h : weights.Bounds A b) :
    More.weights.Bounds (layer.adv A) b := (Front.bounds layer_light h).1

end Sylvanite.Pw.Account
