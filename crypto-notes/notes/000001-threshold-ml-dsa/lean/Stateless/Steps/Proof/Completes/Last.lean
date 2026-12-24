import Stateless.Steps.Proof.Completes.Rounds
import Stateless.Steps.Statement.Completes
/-! # Reply `E + 4` of an honest session, and the coordinator's run -/
noncomputable section
namespace Stateless.Steps.Honest
open Classical Finset Function Common
open Nunatak (index)
open Nunatak.Adder (Bit)
open Stateless.Sessions (Item)

theorem κ_le_opens (k : Kind) (plan : Bool) : (circuitOf k plan).κ ≤ (circuitOf k plan).opens.length := by
  cases k <;> cases plan <;> decide +kernel

theorem output_congr (C : Circuit) (r : ℕ) {e η₁ η₂ e' η₁' η₂' : ℕ → Bit}
    (h : ∀ t < C.κ, e (C.topAt t) + η₁ t + η₂ t = e' (C.topAt t) + η₁' t + η₂' t) : C.output r e η₁ η₂ = C.output r e' η₁' η₂' := by
  unfold Circuit.output
  rw [List.map_congr_left fun t ht => by rw [h t (List.mem_range.1 ht)]]

namespace Scene
variable {P : Setup} {Q : Type} {R : Q → Type} (w : Scene P Q R)

/-- The rounding of each coordinate of each listed item is that of the adder's inputs. -/
def Right (o : Rounded) : Prop := ∀ x ∈ w.s.list, ∀ i : Fin 1536, (i : ℕ) < w.s.width →
  let k := Fin.ofNat 64 (w.s.list.idxOf x)
  o x i = (w.iA k i + w.iB k i + w.r k i) / 2 ^ w.s.C.b % 2 ^ w.s.C.κ
/-- What an evaluator knows after step 4. -/
def ctx (y : Place) : Ctx := ⟨y, w.s, w.l, w.g, fun i => w.tagsFor y (Fin.ofNat 64 (w.s.list.idxOf i))⟩
/-- Reply `E + 4` of an evaluator, on the right rounding `o`. -/
structure Ends (y : Place) (said : Said P) (o : Rounded) : Prop where
  right : w.Right o
  facts : w.s.kind = .nonces → said.facts = w.s.list.map fun x => .rounded x.1 (o.g x.1)
  out : w.s.kind = .attempts → said.out = fun x => if y = 2 ∧ x = 1 then some (.six (w.six (w.ctx 2) o)) else none

variable {w} {y : Place} {z : Run P Unit}
theorem right (hc : Computes) (hy : y ≠ 0) (hd : w.Drawn y (w.s.C.E + 5) z) (hh : w.Holds y (w.s.C.E + 4) z) :
    w.Right fun x i => let k := Fin.ofNat 64 (w.s.list.idxOf x)
      w.s.C.output (w.r k i) ((z.mine + z.theirs).at k i) (w.s.C.eta (w.halfOf y z k i)) ((w.planes (across y)).at k i) := by
  intro x hx i hi k
  have hu : w.s.Uses k i := ⟨(w.valid.place hx).1, hi⟩
  refine Eq.trans (output_congr _ _ fun t ht => ?_)
    (hc w.s.kind w.s.plan (w.iA k i) (w.iB k i) (w.r k i) (fun n => (w.a n).at k i) fun n => (w.b n).at k i)
  have h4 := w.s.order.κ_le
  have hl : w.s.C.topAt t < w.s.C.opens.length := by
    have : w.s.C.κ ≤ w.s.C.opens.length := κ_le_opens _ _
    unfold Circuit.topAt; omega
  have e := List.getElem?_eq_getElem hl
  have hr := (w.s.order.opens e).2.1
  have hp : (w.planes (across y)).at k i t = w.s.C.eta (w.half (across y) k i) t := by
    rw [at_lt _ _ _ (by omega : t < 256), planes, dif_pos (by omega : t < 4), tops, topsOf, if_pos ⟨hu, ht⟩]
  rw [hh.mine, hh.theirs, seen_at hu hy e (by omega) (by omega), hd.halfOf_eq (by omega) hy (by omega) hh.got hu, hp]
  obtain rfl | rfl := evaluator_cases hy
  · rfl
  · exact add_right_comm _ _ _

theorem evaluator_last (hc : Computes) (hy : y ≠ 0) (hd : w.Drawn y (w.s.C.E + 5) z) (hh : w.Holds y (w.s.C.E + 4) z) :
    ∃ said o, ev w.o (evaluatorRound w.h w.A w.s w.l w.g y (w.s.C.E + 4) (w.inbox (w.s.C.E + 3) y) z) =
      some (said, { z with out := o }) ∧ w.Ends y said o := by
  have ho := across_ne hy
  have hr := right hc hy hd hh
  have tags := (hh.checks (by omega)).2.2.2.2.2
  unfold halfOf Scene.r at hr
  dsimp only at hr
  have memo : ev w.o (some' z.memo) = some () := by rw [hh.memo le_rfl]; rfl
  unfold evaluatorRound
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), ev_bind, memo,
    Option.bind_some, if_pos rfl, ev_bind, w.ev_bodyFrom ((due_three _ _).2 ⟨ho.1, ho.2.2.symm⟩), Option.bind_some, ev_bind, ev_lift,
    w.dr_eq, Option.bind_some, w.read_planes ho.1 hy, read_mac, hd.views (w.s.C.E + 1) (by omega), ev_bind, ev_need,
    Option.bind_some, w.settle_eq]
  · by_cases h₁ : w.s.kind = .nonces
    · rw [if_pos h₁]
      refine ⟨_, _, rfl, hr, fun _ => ?_, fun h => absurd (h₁.symm.trans h) (by decide)⟩
      dsimp only
    · rw [if_neg h₁]
      by_cases h₂ : y = 2
      · rw [if_pos h₂, w.six_eq, ev_map, ev_pure]
        subst h₂
        refine ⟨_, _, rfl, hr, fun h => absurd h h₁, fun _ => funext fun x => ?_⟩
        simp only [Said.only, across_two, true_and, tags, ctx]
      · rw [if_neg h₂]
        exact ⟨_, _, rfl, hr, fun h => absurd h h₁, fun _ => funext fun x => (if_neg fun c => h₂ c.1).symm⟩
  · refine congrArg _ (funext fun k => funext fun i => funext fun t => ?_)
    rw [planes, dif_pos (show ((Fin.castLE _ t : Fin 256) : ℕ) < 4 from t.isLt)]
    rfl

/-- The replay up to reply `E + 4` of an evaluator. -/
theorem replay_last (hc : Computes) (hy : y ≠ 0) : ∃ said o z, w.replay y (w.dels (w.s.C.E + 4) y) = some (said, z) ∧
    w.Ends y said o ∧ w.Drawn y (w.s.C.E + 5) z ∧ z.out = o ∧ z.memo = some () ∧ z.tags = (w.ctx y).tags ∧
    z.sent = fun x => (said.out x).map (w.wireOf (w.s.C.E + 4) (w.V (w.s.C.E + 4)) y x) := by
  obtain ⟨z, hd, hh, e⟩ := (at_le (w := w) _ le_rfl).next le_rfl (le_last hy)
  have hh := hh hy
  have hd := hd.succ
  obtain ⟨said, o, e', he⟩ := evaluator_last hc hy hd ⟨hh.1, hh.2, hh.3, hh.4, hh.5⟩
  exact ⟨said, o, _, e.trans (ev_round ((if_neg hy).trans e')), he, ⟨hd.1, hd.2, hd.3⟩, rfl, hh.memo le_rfl,
    (hh.checks (by omega)).2.2.2.2.2, rfl⟩

/-- Reply `E + 4` of an evaluator. -/
theorem reply_last (hc : Computes) (hy : y ≠ 0) : ∃ said o, w.Ends y said o ∧ w.reply (w.dels (w.s.C.E + 4)) y =
    some ⟨fun x => (said.out x).map (w.wireOf (w.s.C.E + 4) (w.V (w.s.C.E + 4)) y x), said.facts.map (w.report (w.s.party y)),
      said.sig⟩ := by
  obtain ⟨said, o, z, e, he, -, -, -, -, hs⟩ := replay_last (w := w) hc hy
  exact ⟨said, o, he, hs ▸ w.reply_eq (ds := w.dels _) (by rw [length_dels]; exact le_last hy) e⟩

theorem res_reply (hc : Computes) {n : ℕ} (hn : n ≤ w.s.C.E + 4) (y : Place) :
    res w.o (rounds w.h w.A w.l ⟨w.s.party y, w.s, [], w.dels n y⟩ y w.g).run = some (w.reply (w.dels n) y) := by
  by_cases hl : n ≤ w.s.last y
  · have : ∃ m, w.reply (w.dels n) y = some m := by
      obtain h | rfl : n ≤ w.s.C.E + 3 ∨ n = w.s.C.E + 4 := by omega
      · obtain ⟨said, z, e, -⟩ := at_le n h y hl
        obtain ⟨m, e', -⟩ := w.reply_of (ds := w.dels n) (by rwa [length_dels]) e
        exact ⟨m, e'⟩
      · obtain ⟨_, -, -, e⟩ := reply_last (w := w) hc (y := y) (by rintro rfl; rw [last_zero] at hl; omega)
        exact ⟨_, e⟩
    obtain ⟨m, e⟩ := this
    rw [e]; exact res_of_ev _ e
  · have e := w.res_late (ds := w.dels n) (y := y) (by rw [length_dels]; omega)
    rw [reply, ev, e]; rfl

/-- The coordinator's run gives the replies of the session. -/
theorem res_carry (hc : Computes) :
    res w.o (carry w.h w.A w.l w.s w.g (w.s.C.E + 4)) = some (w.reply (w.dels (w.s.C.E + 4))) := by
  have ask {n : ℕ} (hn : n ≤ w.s.C.E + 4) := res_each w.o _ _ (res_reply (w := w) hc hn)
  have fold (n : ℕ) (hn : n ≤ w.s.C.E + 4) : res w.o ((List.range n).foldlM (fun (ds : Place → List (Delivery P)) _ => do
      let r ← each 3 fun y => (rounds w.h w.A w.l ⟨w.s.party y, w.s, [], ds y⟩ y w.g).run
      let slots ← each 3 fun x => each 3 fun y => slotOf w.h ((r x).bind fun m => m.out y)
      pure fun y => ds y ++ [⟨fun x => (r x).bind fun m => m.out y, slots⟩]) fun _ => []) = some (w.dels n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldlM_append, res_bind, ih (by omega), Option.bind_some, List.foldlM_cons, res_bind, res_bind,
        ask (by omega), Option.bind_some, res_bind, res_each _ _ _ fun x => res_each _ _ _ fun y => w.res_slotOf _]
      rfl
  rw [carry, coordinate, res_bind]
  erw [fold _ le_rfl]
  exact ask le_rfl

theorem ctx_tags (w : Scene P Q R) (hk : w.s.kind = .attempts) (y : Place) {x : Item} (hx : x ∈ w.s.list) :
    (w.ctx y).tags x = w.tags w.l (w.s.party y) (w.s.party (across y)) x := by
  have hp := w.valid.place hx
  refine (if_pos ⟨hk, hp.1⟩).trans ?_
  rw [hp.2]

/-! ## The true roundings -/

theorem sum_pieces (k : Fin 64) (i : Fin 1536) (c : ℕ) :
    w.iA k i + w.iB k i + (∑ j ∈ univ \ {w.s.S.E₁, w.s.S.E₂}, pieceIndex w.A w.s w.l w.h.pieces j k i + c) =
      ∑ j, pieceIndex w.A w.s w.l w.h.pieces j k i + c := by
  rw [← sum_sdiff (subset_univ {w.s.S.E₁, w.s.S.E₂}), sum_pair w.valid.1.2.2, iA, iB]
  omega

theorem Right.g {o : Rounded} (h : w.Right o) (hk : w.s.kind = .nonces) {x : Item} (hx : x ∈ w.s.list) :
    o.g x.1 = gOf (w.h.pieces w.l x.1).1 := by
  have hv := w.valid.2.2
  rw [hk] at hv
  obtain ⟨r, hr, -, h2⟩ := Sess.mem_list.1 hx
  have e : (x.1, 0) = x := Prod.ext rfl (Fin.ext (by rw [hv.1 _ r hr] at h2; exact (Nat.lt_one_iff.1 h2).symm))
  funext i
  have := h x hx (Fin.castLE (by norm_num) i) (by simp only [Sess.width, hk]; exact i.isLt)
  simp only [Rounded.g, e, this, Scene.r, publicPart, sum_pieces]
  simp only [hk, pieceIndex, (w.valid.place hx).2, Sess.C]
  rw [show (circuitOf .nonces w.s.plan).b = 17 by cases w.s.plan <;> rfl,
    show 2 ^ (circuitOf .nonces w.s.plan).κ = 8 by cases w.s.plan <;> rfl, ZMod.natCast_mod]
  simp only [Fin.val_castLE, i.isLt, dite_true]
  rfl

theorem Right.w1 {o : Rounded} (h : w.Right o) (hk : w.s.kind = .attempts) {x : Item} (hx : x ∈ w.s.list) :
    o.w1 x = fun k => roundW (shiftOf w.A (w.g x.1) k) fun j => x'Of w.A ((w.h.pieces w.l x.1).1 j)
      (maskImage w.A ((w.h.pieces w.l x.1).2 x.2 j)) ((w.h.pieces w.l x.1).2 x.2 j).2.2 k := by
  funext i
  have := h x hx i (by simp only [Sess.width, hk]; exact i.isLt)
  simp only [Rounded.w1, this, Scene.r, publicPart, sum_pieces]
  simp only [hk, pieceIndex, (w.valid.place hx).2, Sess.C]
  rw [show (circuitOf .attempts w.s.plan).b = 15 by cases w.s.plan <;> rfl,
    show 2 ^ (circuitOf .attempts w.s.plan).κ = 16 by cases w.s.plan <;> rfl, ZMod.natCast_mod]
  exact congrArg (fun n : ℕ => ((n / 2 ^ 15 : ℕ) : ZMod 16)) (by ring)
end Scene
end Stateless.Steps.Honest
