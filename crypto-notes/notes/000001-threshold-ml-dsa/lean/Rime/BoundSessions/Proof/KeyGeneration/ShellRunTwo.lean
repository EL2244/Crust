import Rime.BoundSessions.Proof.KeyGeneration.ShellInvLeft
import Rime.BoundSessions.Proof.KeyGeneration.ShellRunList
import Rime.Proof.KeyGeneration.ShellRunList
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' slot)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell
export Rime.Keygen.Shell (some_unit)
end Rime.BoundSessions.Keygen.Shell
namespace Rime.BoundSessions.Keygen.Shell.On
export Rime.Keygen.Shell.On (Open Placed map_set nodup_sent)
end Rime.BoundSessions.Keygen.Shell.On
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.BoundSessions.Keygen.Shell.On
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G}
structure AtTwo (g : (z : Ora T ⊕ Cell G) → Below T z) (C' : PieceSet G) (ld : Party G) (s : Box' T) (R : Run G) (p : Description G) (i : Party G)
    (σs rss : Party G → Dig) (V₁ : Dig) (e₁ : Party G → FirstEntry) (mine : SecondEntry G × G.W.identity.Sig) (e : Party G → SecondEntry G × G.W.identity.Sig) : Prop where
  o : Open s
  lead : dealer C' = some ld
  sub : ∀ j, ¬ Honest j → j ∈ C'.1
  seated : Placed s R.ms i (R.ms i)
  has : ∀ j, Honest j → Has g s (R.ms j) (σs j) (rss j)
  kem : ∀ j, Honest j → s.kem (R.ms j) = some V₁
  ek : ∀ j, Honest j → (G.W.kem.gen (at' g (.draw (σs j) V₁ .kem))).1 = (e j).1.ek
  test : Test₂ (plainly g) p i V₁ e₁ mine e
  keep : (∀ j, Honest j → R.two j = some (e j).1) ∧ ∀ e' ∈ R.e₂, e' = fun j => (e j).1
  pid : s.pid = some (at' g (.description p))
  toss : ∃ cs, s.toss = some ((e G.W.h).1.coin, V₁, cs, fun j => (e₁ j).coin) ∧ ∀ j, Honest j → j ≠ G.W.h → cs j = (e j).1.coin
  seen : ∀ x ∈ s.seen, x.1 = fun j => (e j).1.coin
  sent : ∀ j, s.sent i j = none
  taken : s.taken = []
  ld : i = ld → s.piece = none ∧ s.image = none
variable {s : Box' T} {R : Run G} {p : Description G} {i : Party G} {σs rss : Party G → Dig} {V₁ : Dig} {e₁ : Party G → FirstEntry}
  {mine : SecondEntry G × G.W.identity.Sig} {e : Party G → SecondEntry G × G.W.identity.Sig}
def v₂' (g : (z : Ora T ⊕ Cell G) → Below T z) (V₁ : Dig) (e : Party G → SecondEntry G × G.W.identity.Sig) : Dig := view₂ (plainly g) V₁ fun j => (e j).1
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
  simp (config := { contextual := true }) only [Hop.eval_optionBind, eval_H, Option.bind_some, eval_test, t₁, if_true, eval_all, eval_view, t₃,
    some_unit, t₂', t₄', implies_true]
  rfl
theorem rest_pay (h : AtTwo g C' ld s R p i σs rss V₁ e₁ mine e) (j : Party G) :
    (if i = ld ∧ C' ∈ sent ld j then (restAt g C' (rss i) i j).set (slot C' ld j) (at' g (.dealDraw (rss i) (.seed C'))) else restAt g C' (rss i) i j) =
    payloadOf (reads g i) (rss i) i j := by
  split_ifs with c
  · obtain ⟨rfl, c⟩ := c; exact map_set (nodup_sent _ _) fun C _ n => if_neg n
  · refine List.map_congr_left fun C hC => if_neg fun (e : C = C') => c ⟨?_, ?_⟩
    · subst e; have := (List.mem_filter.1 (List.mem_filter.1 hC).1).2; rw [h.lead] at this; exact (by simpa using this : ld = i).symm
    · subst e; have := (List.mem_filter.1 (List.mem_filter.1 hC).1).2; rw [h.lead] at this
      obtain rfl : ld = i := by simpa using this
      exact hC
def outV (g : (z : Ora T ⊕ Cell G) → Below T z) (i : Party G) (σ rs V₂ : Dig) (e : Party G → SecondEntry G × G.W.identity.Sig) (j : Party G) :
    Parcel G × Dig × Dig × Dig :=
  let y := outOf (reads g i) i σ rs V₂ j (e j).1.ek; if Honest j then (y.1, y.2.1, 0) else y
theorem wr_rest {s₀ : Box' T} {m σ rs} (o : Open s₀) (h : Has g s₀ m σ rs) (j : Party G) :
    wr g C' ld (restOf C' i m j) s₀ = some (restAt g C' rs i j, s₀) := by
  refine wr_mapM fun C _ => ?_
  by_cases c : C = C'
  · rw [if_pos c, if_pos c]; rfl
  · rw [if_neg c, if_neg c]; exact text_seed o h 0 c
end Rime.BoundSessions.Keygen.Shell.On
