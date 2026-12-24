import Gyre.Records.Quantum.Proof.FollowBase
/-! # Late code that reads tables and draws nothing, on fixed tables -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β : Type}
variable [Inhabited π.kem.EK] (T : Table p π) (z : Seeds p.N π) (mat : Rho → Vec 6 Fq → List Fq)

/-- Late code with the result `v` on the tables, whatever it lists. -/
def LQuiet (c : Late.Act (kinds p π) Empty (fun _ => Unit) α) (v : α) : Prop := ∀ lg, ∃ lg', act T z mat c lg = pure (v, lg')
variable {T z mat}
theorem LQuiet.pure (v : α) : LQuiet T z mat (pure v) v := fun lg => ⟨lg, rfl⟩
theorem LQuiet.bind {c : Late.Act (kinds p π) Empty (fun _ => Unit) α} {f : α → Late.Act (kinds p π) Empty (fun _ => Unit) β} {v v'} (h : LQuiet T z mat c v) (h' : LQuiet T z mat (f v) v') :
    LQuiet T z mat (c >>= f) v' := fun lg => by
  obtain ⟨l₁, e₁⟩ := h lg; obtain ⟨l₂, e₂⟩ := h' l₁
  exact ⟨l₂, by rw [act_bind, e₁, pure_bind, e₂]⟩
theorem LQuiet.map {c : Late.Act (kinds p π) Empty (fun _ => Unit) α} (f : α → β) {v} (h : LQuiet T z mat c v) : LQuiet T z mat (f <$> c) (f v) := fun lg => by
  obtain ⟨l₁, e₁⟩ := h lg; exact ⟨l₁, by rw [act_map, e₁]; rfl⟩
theorem LQuiet.congr {c : Late.Act (kinds p π) Empty (fun _ => Unit) α} {v v'} (h : LQuiet T z mat c v) (e : v = v') : LQuiet T z mat c v' := e ▸ h
theorem LQuiet.hash (a) : LQuiet T z mat (Late.hash a) (dig T z mat a) := fun lg => ⟨.datum a (dig T z mat a) :: lg, act_hash T z mat a lg⟩
theorem LQuiet.look (x : Late.In (kinds p π)) : LQuiet T z mat (Late.look x) (T (.inl x)) := fun lg => ⟨if x matches .pad .. then lg else .read x (T (.inl x)) :: lg, act_look T z mat x lg⟩
theorem LQuiet.each {n : ℕ} {f : Fin n → Late.Act (kinds p π) Empty (fun _ => Unit) α} {v : Fin n → α} (h : ∀ i, LQuiet T z mat (f i) (v i)) :
    LQuiet T z mat (Common.each n f) v := by
  induction n with
  | zero => exact (LQuiet.pure _).congr (funext fun i => i.elim0)
  | succ n ih =>
    rw [each_succ]
    exact ((h 0).bind ((ih fun i => h i.succ).bind (f := fun u => Pure.pure (Fin.cons (v 0) u : Fin (n + 1) → α)) (.pure _))).congr
      (Fin.cons_self_tail v)
theorem LQuiet.elim {γ : Type} (o : Option γ) {f : γ → Late.Act (kinds p π) Empty (fun _ => Unit) (Option α)} {v : γ → Option α}
    (h : ∀ a, LQuiet T z mat (f a) (v a)) : LQuiet T z mat (o.elim (Pure.pure none) f) (o.elim none v) := by
  cases o
  exacts [.pure _, h _]
variable (T z mat)
/-- What `Late.points` gives on the tables. -/
def ptsL (ω : Coins p) (s : Late.State (kinds p π)) (y : Late.Proc (kinds p π)) (sid : Digest) (M : Late.Hellos (kinds p π)) (i : Party p)
    (k : Late.Head (kinds p π)) (wk : Option (Parcel π × Key)) : Option (Rows p Fq) :=
  let com := y.job.com
  if i ∈ p.C then wk.elim none fun w =>
    let v : Rows p Fq := spread (Late.rows y.job M) (T (.inl (.stream w.2 sid (Late.num com i) (Late.num com y.party)))) +
      embed (Late.rows y.job M) w.1.item
    if (kinds p π).pick com (Late.listed M) y.party k.digests = some (dig T z mat (.parcel w.1)) ∧
      T (.inl (.kappa w.2 sid (Late.num com i) (Late.num com y.party))) = w.1.kappa ∧ (kinds p π).sized (Late.count M) k.digests ∧
      (∀ e, com.f < e.val → k.sums e = 0) ∧ ∑ e, com.point y.party ^ e.val • k.sigma com M i e =
        total (T (.inl (.challenge (dig T z mat (.dealt sid (Late.num com i) k.digests))))) v then some v else none
  else ((s.member sid i).filter (·.1.own = some k)).map fun a t => com.at (trim (Late.rows y.job M) (dealt ω com a.2) t) y.party
variable {T z mat}
theorem lq_points (ω : Coins p) (s y sid M i k wk) : LQuiet T z mat (Late.points ω s y sid M i k wk) (ptsL T z mat ω s y sid M i k wk) := by
  unfold Late.points ptsL
  split
  · cases wk with
    | none => exact .pure _
    | some w =>
      refine (LQuiet.hash _).bind ((LQuiet.look _).bind ((LQuiet.look _).bind ((LQuiet.hash _).bind ((LQuiet.look _).bind ((LQuiet.pure _).congr ?_)))))
      dsimp only [Option.elim]; congr 1
  · exact .pure _
variable (T z mat)
def vL (ω : Coins p) (s : Late.State (kinds p π)) (y : Late.Proc (kinds p π)) (sid : Digest) (M : Late.Hellos (kinds p π))
    (h : Party p → Option (Late.Head (kinds p π))) (w : Party p → Option (Parcel π × Key)) (i : Party p) : Option (Rows p Fq) :=
  ((h i).filter fun k => (M i).isSome ∧ (kinds p π).sized (Late.count M) k.digests ∧ ∀ e, y.job.com.f < e.val → k.sums e = 0).elim none
    fun kk => ptsL T z mat ω s y sid M i kk (w i)
def seenL (ω : Coins p) (s : Late.State (kinds p π)) (y : Late.Proc (kinds p π)) (sid : Digest) (M : Late.Hellos (kinds p π))
    (D : Finset (Party p)) (h : Party p → Option (Late.Head (kinds p π))) (w : Party p → Option (Parcel π × Key)) (k : Party p → Key) :
    Late.Proc (kinds p π) :=
  let V := dig T z mat (.first sid y.job.com (Late.count M) D h ((format mat z.public).aux y.named))
  { y with points := fun i => (vL T z mat ω s y sid M h w i).getD 0, pads := k, seen := some (⟨D, V, [], V⟩ : Late.Seen (kinds p π)) }
/-- What a test of the late game gives on the tables. -/
def testL (ω : Coins p) (s : Late.State (kinds p π)) (n : ℕ) (y : Late.Proc (kinds p π)) (sid : Digest) (M : Late.Hellos (kinds p π))
    (D : Finset (Party p)) (h : Party p → Option (Late.Head (kinds p π))) (w : Party p → Option (Parcel π × Key)) (k : Party p → Key) :
    Late.State (kinds p π) :=
  let v := vL T z mat ω s y sid M h w
  if y.halted ∨ y.seen.isSome then s
  else if y.party ∈ D ∧ y.job.com.T ≤ #D ∧ ∀ i, if i ∈ D then (M i).isSome ∧ (v i).isSome else h i = none then
    { s with procs := s.procs.set n (seenL T z mat ω s y sid M D h w k) }
  else { s with procs := s.procs.set n { y with halted := true } }
variable {T z mat}
theorem lq_test (Γ H E) (ω : Late.Draws (kinds p π)) {s : Late.State (kinds p π)} {n y sid M} (hy : s.procs[n]? = some y) (hb : y.batch = some (sid, M))
    (D h w k) : LQuiet T z mat (Late.drive (format mat z.public) Γ H E plainHook ω (.test n D h w k) s ())
      ([], testL T z mat ω.1 s n y sid M D h w k, ()) := by
  unfold Late.drive
  simp only [Late.Move.proc, hy, hb, Option.elim]
  unfold Late.step testL
  dsimp only
  split
  · exact .pure _
  refine (LQuiet.each (v := vL T z mat ω.1 s y sid M h w) fun i => ?_).bind ?_
  · unfold vL
    refine (LQuiet.elim _ fun kk => lq_points (T := T) (z := z) (mat := mat) ω.1 s y sid M i kk (w i)).congr ?_
    congr 2
    exact funext fun _ => decide_eq_decide.2 Iff.rfl
  dsimp only
  split
  · exact (LQuiet.hash _).map _
  · exact (LQuiet.pure _).congr rfl
end Gyre.Records.Typed.Lifted
