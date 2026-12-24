import Rime.Estimates.Repair.Proof.KeyGeneration.ShellCorr
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvStep
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellRunList
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellRunOps
open Common.Hop
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Still.Keygen.Shell.On
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G}
theorem op_take {s : Box' T} {ms : Party G → ℕ} {i j : Party G} {σ rs V V₁ : Dig} (o : Open s) (h : Has g s (ms i) σ rs)
    (hs : s.star = some ms) (hi : Honest i) (hk : s.kem (ms i) = some V₁) (hj : ¬ Honest j)
    {ct} (same : ∀ a y, Honest a → s.sent a i = some y → y.1 = ct → y.2.1 = G.W.kem.dec (G.W.kem.gen (at' g (.draw σ V₁ .kem))).2 ct) :
    wr g C' ld (OptionT.mk (call (Op.take i j V ct))) s = some (takeAt (reads g i) i σ V₁ V j ct, { s with taken := i :: s.taken }) := by
  refine wr_op o (.take i j V ct) ?_ rfl
  simp only [act, eo_bind, eo_starOf h hs hi, eo_kemOf h hk, Option.bind_some, eo_must g hj, eo_map]
  split
  · rename_i a e
    have := List.find?_some e; simp only [decide_eq_true_eq, Option.map_eq_some_iff] at this
    clear e; obtain ⟨ha, y, e, rfl⟩ := this
    simp only [pairOf, eo_bind, eo_got, e, Option.bind_some, Nat.reduceLeDiff, if_false, eo_pure, eo_up]
    rw [same a y ha e rfl]; rfl
  · rw [eo_up]; rfl
structure AtTwo (g : (z : Ora T ⊕ Cell G) → Below T z) (C' : PieceSet G) (ld : Party G) (s : Box' T) (R : Run G) (p : Description G) (i : Party G)
    (σs rss : Party G → Dig) (V₁ : Dig) (e₁ : Party G → FirstEntry) (mine : SecondEntry G × G.W.identity.Sig) (e : Party G → SecondEntry G × G.W.identity.Sig) : Prop where
  o : Open s
  lead : dealer C' = some ld
  self : C' ∈ cover C'
  sub : ∀ C ∈ cover C', ∀ j, ¬ Honest j → j ∈ C.1
  star : s.star = some R.ms
  hi : Honest i
  inj : ∀ a b, Honest a → Honest b → R.ms a = R.ms b → a = b
  has : ∀ j, Honest j → Has g s (R.ms j) (σs j) (rss j)
  kem : ∀ j, Honest j → s.kem (R.ms j) = some V₁
  ek : ∀ j, Honest j → (G.W.kem.gen (at' g (.draw (σs j) V₁ .kem))).1 = (e j).1.ek
  test : Test₂ ((fun z => g (.inl z))) p i V₁ e₁ mine e
  keep : (∀ j, Honest j → R.two j = some (e j).1) ∧ ∀ e' ∈ R.e₂, e' = fun j => (e j).1
  pid : s.pid = some (at' g (.description p))
  toss : ∃ cs, s.toss = some ((e G.W.h).1.coin, V₁, cs, fun j => (e₁ j).coin) ∧ ∀ j, Honest j → j ≠ G.W.h → cs j = (e j).1.coin
  seen : ∀ x ∈ s.seen, x.1 = fun j => (e j).1.coin
  first : R.e₂ = none → (∀ a j, s.sent a j = none) ∧ s.taken = [] ∧ s.piece = none ∧ s.image = none
variable {s : Box' T} {R : Run G} {p : Description G} {i : Party G} {σs rss : Party G → Dig} {V₁ : Dig} {e₁ : Party G → FirstEntry}
  {mine : SecondEntry G × G.W.identity.Sig} {e : Party G → SecondEntry G × G.W.identity.Sig}
def v₂' (g : (z : Ora T ⊕ Cell G) → Below T z) (V₁ : Dig) (e : Party G → SecondEntry G × G.W.identity.Sig) : Dig := view₂ ((fun z => g (.inl z))) V₁ fun j => (e j).1
def toss' (g : (z : Ora T ⊕ Cell G) → Below T z) (V₁ : Dig) (e : Party G → SecondEntry G × G.W.identity.Sig) : Key × Dig := at' g (.rho V₁ fun j => (e j).1.coin)
theorem two_view (h : AtTwo g C' ld s R p i σs rss V₁ e₁ mine e) :
    wr g C' ld (text i (R.ms i) do
      let pid ← H (.description p); test (e i = mine)
      all (others i) fun j => do test (G.W.identity.verify (p.keys j) (context "round")
        (← H (.round V₁ 2 (number j) (← H (.entry (.two (e j).1))))).bytes (e j).2)
      test (∀ j, G.W.kem.valid (e j).1.ek)
      all (parties G) fun j => do test ((← H (.coin pid j (e j).1.coin)) = (e₁ j).coin)
      view V₁ 2 fun j => .two (e j).1) s = some (v₂' g V₁ e, s) := by
  rw [text_pub (by
    refine pub_obind (pub_H trivial) fun _ => pub_obind (pub_test _) fun _ => pub_obind (pub_all fun _ => ?_) fun _ =>
      pub_obind (pub_test _) fun _ => pub_obind (pub_all fun _ => ?_) fun _ => pub_view ..
    · exact pub_obind (pub_H trivial) fun _ => pub_obind (pub_H trivial) fun _ => pub_test _
    · exact pub_obind (pub_H trivial) fun _ => pub_test _) i]
  obtain ⟨t₁, t₂, t₃, t₄⟩ := h.test
  have t₂' : ∀ j ∈ others i, G.W.identity.verify (p.keys j) (context "round")
      (B.bytes (reads g i (Ora.h (Point.round V₁ 2 (number j) (reads g i (Ora.h (Point.entry (Entry.two (e j).1)))))))) (e j).2 = true :=
    fun j hj => t₂ j (by simpa using (List.mem_filter.1 hj).2)
  have t₄' : ∀ j, reads g i (Ora.h (Point.coin (reads g i (Ora.h (Point.description p))) j (e j).1.coin)) = (e₁ j).coin := t₄
  simp (config := { contextual := true }) only [eval_optionBind, eval_H, Option.bind_some, eval_test, t₁, if_true, eval_all, eval_view, t₃,
    some_unit, t₂', t₄', implies_true]
  rfl
theorem rest_pay (rs : Dig) (a j : Party G) :
    (sent a j).map (fun C => if C ∈ cover C' then at' g (.dealDraw rs (.seed C)) else fill (sent a j) (restAt g C' rs a j) C) =
    payloadOf (reads g a) rs a j := by
  refine List.map_congr_left fun C hC => ?_
  split_ifs with c
  · rfl
  · simp only [fill, restAt, List.getD_eq_getElem?_getD, map_idx, hC, if_true, Option.getD_some, if_neg c]; rfl
def outV (g : (z : Ora T ⊕ Cell G) → Below T z) (i : Party G) (σ rs V₂ : Dig) (e : Party G → SecondEntry G) (j : Party G) :
    Parcel G × Dig × Dig :=
  let y := outOf (reads g i) i σ rs V₂ j (e j).ek; if Honest j then (y.1, y.2.1, 0) else y
theorem wr_rest {s₀ : Box' T} {m σ rs} (o : Open s₀) (h : Has g s₀ m σ rs) (j : Party G) :
    wr g C' ld (restOf C' i m j) s₀ = some (restAt g C' rs i j, s₀) := by
  refine wr_mapM fun C _ => ?_
  by_cases c : C ∈ cover C'
  · rw [if_pos c, if_pos c]; rfl
  · rw [if_neg c, if_neg c]; exact text_seed o h 0 c
theorem eval_made3 (o : (z : Ora T) → z.Ans) (sigma rs V₂ : Dig) (rho : Key) (sid : Dig) (e : Party G → SecondEntry G) (a : Party G) :
    Hop.eval o (made3 (T := T) sigma rs V₂ sid (o (.a rho)) e a).run = (piecesOf o a rs sid).map fun E =>
      let out := (above a).map fun j => outOf o a sigma rs V₂ j (e j).ek
      (thirdOf o a sigma rs V₂ rho sid e E, out.map (·.1), E.map (·.1), fun j => (out[(above a).idxOf j]?.map (·.2.2)).getD 0) := by
  simp only [made3, eval_optionBind, eval_H, eval_optionPure, eval_optionMapM, mapM_some, Option.bind_some, eval_payload, eval_seedId,
    piecesOf, thirdOf, outOf, pairAt, encOf]
  rcases (dealtBy a).mapM fun C => Hop.eval o (piece (T := T) (o (.h (.dealDraw rs (.seed C)))) sid C).run with _ | E
  · rfl
  · by_cases h : dealtBy a = [] <;> simp [h] <;> rfl
end Rime.Estimates.Repair.Still.Keygen.Shell.On
