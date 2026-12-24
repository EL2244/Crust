import Refine.Glaze.Statement.Pairs
import Refine.Glaze.Proof.Bytes.Masks
import Refine.Glaze.Proof.Carried.RoundA
/-! # Steps under other keys of pairs -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Common.Ladder (calls_mono)
variable {Y : Setup} {α β : Type}

/-! ## Points under a key of a pair -/
def keyAt : Y.Point → Option B32
  | .inl (.inr (.inl (.inl (.mask k ..)))) | .inl (.inr (.inl (.inr (.pads k ..)))) | .inl (.inr (.inl (.inr (.checkPad k ..)))) => some k
  | _ => none
def keyed (z : Y.Point) : Bool := (keyAt z).isSome
def key₂ : (Bytes ⊕ Ora Y.G ⊕ Ora₂ Y.G) ⊕ Ask₂ Y.G → Bool | .inl (.inr z) => keyed (Y := Y) (.inl (.inr (.inl z))) | _ => false
def key₅ : Y.Point ⊕ Ask₃ Y.G → Bool | .inl z => keyed z | _ => false
theorem fixed_same {Z : Type} {V : Z → Type} {g g' : (z : Z) → V z} {o : Z → Bool} (h : ∀ z, o z = false → g' z = g z) (p : Prog Z V α)
    (c : p.Calls o 0) : fixed g' p = fixed g p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b (c b))
  | ask z k ih =>
    have : o z = false := by have := c.1; revert this; cases o z <;> simp
    rw [Common.fixed, Common.fixed, h z this]
    exact ih _ (by simpa using c.2 _)
theorem argue_keyed (u : Streams.Supply (Γ := Y.G) Y.N) (i os y s) : (Streams.argue u i os y s).Calls key₅ (1 * (key₂ y).toNat) := by
  have up {γ : Type} (p : Calls₃ Y.G γ) (n) (h : p.Calls (fun | .inl z => keyed (Y := Y) (.inl z) | _ => false) n) :
      (Streams.raised Y.N p).Calls key₅ n := c_via (fun y => by rcases y with _ | _ <;> exact c_call le_rfl) _ _ h
  have pr {γ : Type} (p : Code₃ Y.G γ) : (proving p).Calls (fun | .inl z => keyed (Y := Y) (.inl z) | _ => false) 0 :=
    c_via (o := fun _ => false) (fun _ => c_call le_rfl) _ _ (c_none p)
  rcases y with (_ | z) | y
  · exact up _ _ (c_feed _ _ _ _ (c_map (c_call le_rfl)))
  · exact up _ _ (c_feed _ _ _ _ (c_map (c_call (Nat.one_mul _).ge)))
  cases y
  case commit => exact c_bind (c_each₀ fun _ => c_call le_rfl) fun _ => up _ _ (c_feed _ _ _ _ (c_feed _ _ _ _ (c_map (pr _))))
  all_goals
    refine up _ _ (c_feed _ _ _ _ ?_)
    simp only [Glaze.Game.argue, Option.elim, key₂]
    repeat' first | exact pr _ | exact c_ret _ _ | exact c_call le_rfl | (refine c_map ?_) | split
/-- The tables agree off the keyed points, and on pads under the keys p and p'. -/
structure Twin (g g' : Y.Tables) (p p' : Party Y.ρ → B32) : Prop where
  plain : ∀ z, keyed z = false → g' z = g z
  pads : ∀ l id a b n, g' (.inl (.inr (.inl (.inr (.pads (p' l) id a b n))))) = g (.inl (.inr (.inl (.inr (.pads (p l) id a b n)))))
  check : ∀ l id v a b, g' (.inl (.inr (.inl (.inr (.checkPad (p' l) id v a b))))) = g (.inl (.inr (.inl (.inr (.checkPad (p l) id v a b)))))
variable {g g' : Y.Tables} {p p' : Party Y.ρ → B32} (h : Twin g g' p p') (i : Party Y.ρ) (u : Streams.Supply (Γ := Y.G) Y.N) (os : Party Y.ρ → Option Opening)
include h
theorem ev_same (x : Streams.Calls₅ (Γ := Y.G) Y.N α) (c : x.Calls key₅ 0) (z) : ev g' i x z = ev g i x z :=
  fixed_same h.plain _ (c_serve (c := 1) (o := key₅) (fun y z => by
    rcases y with y | y
    exacts [c_map (c_call (Nat.one_mul _).ge), c_sample _ _]) x 0 z c)
theorem ev₂_same (x : Calls₂ Y.G α) (c : x.Calls key₂ 0) (k z) : ev₂ g' i u os x k z = ev₂ g i u os x k z :=
  ev_same h i _ (c_serve (c := 1) (argue_keyed u i os) x 0 k c) z
omit h in
theorem fed_bind {v : ℕ → B32} {a a' : Calls₂ Y.G α} {f f' : α → Calls₂ Y.G β} (n : Common.NoDraw a) (n' : Common.NoDraw a') {k z}
    (e : ev₂ g' i u os a' k z = ev₂ g i u os a k z)
    (e' : ∀ r k z, ev₂ g' i u os (feed v (f' r) 0) k z = ev₂ g i u os (feed v (f r) 0) k z) :
    ev₂ g' i u os (feed v (a' >>= f') 0) k z = ev₂ g i u os (feed v (a >>= f) 0) k z := by
  rw [feed_after _ _ n, feed_after _ _ n', ev₂_bind, ev₂_bind, e]
  exact congrArg _ (funext fun r => e' ..)
theorem fed_same {v : ℕ → B32} (x : Calls₂ Y.G α) (c : x.Calls key₂ 0) (k z) :
    ev₂ g' i u os (feed v x 0) k z = ev₂ g i u os (feed v x 0) k z := ev₂_same h i u os _ (c_feed _ _ _ _ c) k z
theorem next_twin (tr) (r : Round Y.G) (x) (k z) : ev₂ g' i u os (feed u.secrets (r.next tr p' i x) 0) k z =
    ev₂ g i u os (feed u.secrets (r.next tr p i x) 0) k z := by
  have one (y : Ora₂ Y.G) : Common.NoDraw (ora₂ y) := fun _ => trivial
  cases x
  case pool5 id f =>
    rw [Round.next, Round.next]
    refine fed_bind i u os (noDraw_members _ _ _ (by exact fun _ _ => trivial)) (noDraw_members _ _ _ (by exact fun _ _ => trivial)) (ev₂_same h i u os _ ?_ ..) fun cms k z => ?_
    · exact c_members fun _ => c_call le_rfl
    split
    swap; · rfl
    refine fed_bind i u os (one _) (one _) (ev₂_same h i u os _ ?_ ..) fun s k z => ?_
    · exact c_call le_rfl
    refine fed_bind i u os (noDraw_each _ _ (by exact fun _ _ => trivial)) (noDraw_each _ _ (by exact fun _ _ => trivial)) (ev₂_same h i u os _ ?_ ..) fun w k z => ?_
    · exact c_each₀ fun _ => c_call le_rfl
    refine fed_bind i u os (one _) (one _) (ev₂_same h i u os _ ?_ ..) fun v k z => ?_
    · exact c_call le_rfl
    refine fed_bind i u os (noDraw_members _ _ _ (by exact fun _ _ => trivial)) (noDraw_members _ _ _ (by exact fun _ _ => trivial)) ?_ fun pads k z => fed_same h i u os _ ?_ ..
    swap; · exact c_bind (c_sample _ _) fun _ => c_bind (c_call le_rfl) fun _ => trivial
    have e (g : Y.Tables) (q : Party Y.ρ → B32) := ev₂_members g i u os (r.set.erase i) 0 (fun l => ora₂ (Γ := Y.G) (.checkPad (q l) id v (min i l) (max i l)))
      (fun l => g (.inl (.inr (.inl (.inr (.checkPad (q l) id v (min i l) (max i l))))))) k z fun j _ => ev₂_ora₂ ..
    rw [e, e]
    simp only [h.check]
  all_goals
    refine fed_same h i u os _ ?_ k z
    simp only [Round.next, ora₂, ask₂]
    spare_walk
theorem adapt_twin (sent y) (n : at₁ y = false) (r k z) : ev₂ g' i u os (feed u.secrets (adapt i p' sent y r) 0) k z =
    ev₂ g i u os (feed u.secrets (adapt i p sent y r) 0) k z := by
  rcases y with (_ | y) | x
  · exact fed_same h i u os _ (c_map (c_call le_rfl)) ..
  · refine fed_same h i u os _ (c_map (c_call ?_)) ..
    cases y <;> first | exact le_rfl | cases n
  by_cases j : ∃ id S B, x = .join id S B
  · obtain ⟨id, S, B, rfl⟩ := j
    have nd (q : Party Y.ρ → B32) : Common.NoDraw (Common.each (B * Y.ρ.K) fun n => forMembers (Γ := Y.G) (S.erase i) 0 fun l =>
        ora₂ (Γ := Y.G) (.pads (q l) id (min i l) (max i l) n)) := noDraw_each _ _ fun _ => noDraw_members _ _ _ fun _ _ => trivial
    refine fed_bind i u os (by exact fun _ => trivial) (by exact fun _ => trivial) (ev₂_same h i u os _ (c_call le_rfl) ..) fun w k z => ?_
    cases w
    · rfl
    refine fed_bind i u os (nd p) (nd p') ?_ fun _ _ _ => rfl
    have e (g : Y.Tables) (q : Party Y.ρ → B32) := ev₂_each g i u os k z (B * Y.ρ.K) (fun n => forMembers (Γ := Y.G) (S.erase i) 0 fun l =>
        ora₂ (Γ := Y.G) (.pads (q l) id (min i l) (max i l) n)) _ fun n => ev₂_members g i u os (S.erase i) 0 _
        (fun l => g (.inl (.inr (.inl (.inr (.pads (q l) id (min i l) (max i l) n)))))) k z fun j _ => ev₂_ora₂ ..
    rw [e, e]
    simp only [h.pads]
  have : adapt i p' sent (.inr x) r = adapt i p sent (.inr x) r := by cases x <;> first | rfl | exact (j ⟨_, _, _, rfl⟩).elim
  rw [this]
  refine fed_same h i u os _ ?_ k z
  rcases hp : r x.pool with _ | r' <;> cases x <;> first | exact (j ⟨_, _, _, rfl⟩).elim | skip
  all_goals simp only [Ask.pool] at hp; simp only [adapt, Ask.pool, hp, ask₂, ora₂, Option.elim]; spare_walk
theorem ev₁_twin (sent) (x : Glaze.Game.Calls Y.G α) (c : x.Calls at₁ 0) : ∀ r k z,
    ev₁ g' i u os p' sent x r k z = ev₁ g i u os p sent x r k z := by
  induction x with
  | ret a => exact fun _ _ _ => rfl
  | draw q f ih => exact fun r k z => congrArg q.bind (funext fun b => ih b (c b) r k z)
  | ask y f ih =>
    intro r k z
    have n : at₁ y = false := by have := c.1; revert this; cases at₁ y <;> simp
    have e (g : Y.Tables) (p) : ev₁ g i u os p sent (.ask y f) r k z = (ev₂ g i u os (feed u.secrets (adapt i p sent y r) 0) k z).bind fun a =>
        ev₁ g i u os p sent (f a.1.1.1) a.1.1.2 a.1.2 a.2 := by
      rw [show Prog.ask y f = call y >>= f from rfl, ev₁_bind, ev₁, Common.serve_call]
    rw [e, e, adapt_twin h i u os sent y n]
    exact congrArg _ (funext fun a => ih _ (by simpa using c.2 _) ..)
/-- The secrets w with other keys of pairs. -/
def rekeyed (q : Party Y.ρ → B32) (w : (Vault Y.G × Draws.Store (Γ := Y.G) (routine Y.ρ Y.shape).draws) × ℕ) :
    (Vault Y.G × Draws.Store (Γ := Y.G) (routine Y.ρ Y.shape).draws) × ℕ := (({ w.1.1 with pair := q }, w.1.2), w.2)
omit h in
theorem operate_rekeyed (pk x) (n : atOp x = false) (w) :
    Streams.operate u pk i x (rekeyed p' w) = (fun r => (r.1, rekeyed p' r.2)) <$> Streams.operate u pk i x w := by
  obtain ⟨⟨s, t⟩, m⟩ := w
  cases x
  case respond => cases n
  case join id S B =>
    have : (routine Y.ρ Y.shape).draws.operate (Γ := Y.G) pk i (.join id S B) ({ s with pair := p' }, t) =
        (fun r => (r.1, { r.2.1 with pair := p' }, r.2.2)) <$> (routine Y.ρ Y.shape).draws.operate (Γ := Y.G) pk i (.join id S B) (s, t) := by
      simp only [Draws.operate, map_bind]
      refine congrArg _ (funext fun b => ?_)
      split
      · simp only [map_bind]
        refine congrArg _ (funext fun d => ?_)
        split <;> simp only [map_bind, map_pure]
      · rfl
    simp only [Streams.operate, rekeyed, this, feed_map, Functor.map_map]
  case score =>
    simp only [Streams.operate, rekeyed, map_bind]
    refine congrArg _ (funext fun b => ?_)
    split <;> rfl
  all_goals simp only [Streams.operate, Draws.operate, Glaze.Game.operate, rekeyed, map_bind, map_pure, Functor.map_map]
theorem ev₀_twin (hN : Y.ρ.N ≤ 20) (sent pk) (x : Code Y.G α) (c : x.Calls atOp 0) : ∀ w r k z,
    ev₀ g' i u os p' sent pk x (rekeyed p' w) r k z =
      (ev₀ g i u os p sent pk x w r k z).map fun a => ((((a.1.1.1.1, rekeyed p' a.1.1.1.2), a.1.1.2), a.1.2), a.2) := by
  induction x with
  | ret a =>
    intro w r k z
    show PMF.pure ((((a, rekeyed p' w), r), k), z) = PMF.map _ (PMF.pure ((((a, w), r), k), z))
    rw [PMF.pure_map]
  | draw q f ih => exact fun w r k z => (congrArg q.bind (funext fun b => ih b (c b) w r k z)).trans (PMF.map_bind _ _ _).symm
  | ask y f ih =>
    intro w r k z
    have n : atOp y = false := by have := c.1; revert this; cases atOp y <;> simp
    have e (g : Y.Tables) (p w) : ev₀ g i u os p sent pk (.ask y f) w r k z = (ev₁ g i u os p sent (Streams.operate u pk i y w) r k z).bind fun a =>
        ev₀ g i u os p sent pk (f a.1.1.1.1) a.1.1.1.2 a.1.1.2 a.1.2 a.2 := ev₁_bind g i u os p sent r k z (Streams.operate u pk i y w) _
    rw [e, e, operate_rekeyed i u pk y n, ev₁_map, ev₁_twin h i u os sent _ (by simpa [n] using operate_calls hN u pk i y w), PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun a => ih _ (by simpa using c.2 _) ..)

end Refine.Glaze.Play
