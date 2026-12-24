import Stateless.Steps.Proof.Completes.Halves
/-! # The honest dealer's rounds -/
noncomputable section
namespace Stateless.Steps.Honest
open Classical Finset Function Common
open Nunatak.Adder (Bit)
open Nunatak.Engine (B32 B64 encodeTag)

namespace Scene
variable {P : Setup} {Q : Type} {R : Q → Type} (w : Scene P Q R)

/-- The plain messages of reply `n` of place `y` are due, and are read as those of the session. -/
def Says (n : ℕ) (y : Place) (said : Said P) : Prop := ∀ x, (¬ w.s.Due n y x ∧ said.out x = none) ∨
  (w.s.Due n y x ∧ ∃ b, said.out x = some (.sealed b) ∧ shape w.s n y x b = w.read n y x)

variable {w} {n : ℕ} {z : Run P Unit}

theorem dealer_low (hn : n ≤ w.s.C.E) (hd : w.Drawn 0 (n + 1) z) (inbox : Place → Option (Payload P)) :
    ∃ said, ev w.o (dealerRound w.h w.A w.s w.l n inbox z) = some said ∧ w.Says n 0 said := by
  unfold dealerRound
  dsimp only
  rw [if_pos hn]
  refine ⟨_, rfl, fun x => ?_⟩
  rw [due_low hn]
  by_cases hx : x = 2
  · subst hx
    refine .inr ⟨by simp, _, rfl, ?_⟩
    simp only [read, body, if_pos hn, shape, Body.bits, Body.levels, Body.coins, Body.hash, Body.pair, Body.mac, Body.tags,
      if_true, Prod.mk.injEq, and_true]
    funext k i j
    split_ifs with h h'
    · exact absurd h' (by decide)
    · rw [dealtAt, if_pos h]
      obtain ⟨_, _, _, e⟩ := Circuit.dealtIn_iff.1 h.2
      exact hd.dealt₂_near k i j (Circuit.round_of e).le
    · rfl
  · exact .inl ⟨by simp [hx], if_neg hx⟩

theorem dealer_prove (hd : w.Drawn 0 (w.s.C.E + 2) z) (inbox : Place → Option (Payload P)) :
    ∃ said, ev w.o (dealerRound w.h w.A w.s w.l (w.s.C.E + 1) inbox z) = some said ∧ w.Says (w.s.C.E + 1) 0 said := by
  have tags (y : Place) := res_each w.o (fun k : Fin 64 => if w.s.kind = .attempts ∧ (k : ℕ) < w.s.list.length then
    w.h.dealTags w.l (w.s.party y) (w.s.party (across y)) (w.s.item k) else pure 0) (w.tagsFor y) fun k => by
      rw [tagsFor, w.tags_eq]; split_ifs <;> rfl
  refine ⟨.only ![none, some (.sealed (w.body (w.s.C.E + 1) 0 1)), some (.sealed (w.body (w.s.C.E + 1) 0 2))], ?_, fun x => ?_⟩
  · unfold dealerRound
    dsimp only
    rw [if_neg (by omega), if_pos rfl, hd.half₁_eq le_rfl (by decide), hd.dealt₂_eq le_rfl, hd.views _ (by omega),
      hd.views 0 (by omega), ev_lift]
    simp only [res_bind, w.ro_eq, w.dr_eq, res_prove, tags, Option.bind_some, res_pure]
    simp only [body, show ¬ w.s.C.E + 1 ≤ w.s.C.E by omega, if_false, if_true]
    rfl
  · rw [due_one]
    obtain rfl | rfl | rfl := place_cases x
    exacts [.inl ⟨by simp, rfl⟩, .inr ⟨by decide, _, rfl, rfl⟩, .inr ⟨by decide, _, rfl, rfl⟩]

theorem dealer_verdict (hd : w.Drawn 0 (w.s.C.E + 3) z) :
    ∃ said, ev w.o (dealerRound w.h w.A w.s w.l (w.s.C.E + 2) (w.inbox (w.s.C.E + 1) 0) z) = some said ∧
      w.Says (w.s.C.E + 2) 0 said := by
  have one {y : Place} (hy : y ≠ 0) : ev w.o (verifyOne w.h (.seed (w.s.party (across y))) (w.VP y) (w.cn y)
      (tables w.s fun k i => w.s.C.openerRel₁ (w.half y k i))) = some (w.p₁ y) := by
    rw [T₁_eq hy fun _ _ _ => rfl, show KeyName.seed (w.s.party (across y)) = w.k₁ y by rw [k₁, if_neg hy]]
    exact w.ev_verifyOne ..
  refine ⟨.only ![none, some (.sealed (w.body (w.s.C.E + 2) 0 1)), some (.sealed (w.body (w.s.C.E + 2) 0 2))], ?_, fun x => ?_⟩
  · unfold dealerRound
    dsimp only
    rw [if_neg (by omega), if_neg (by omega), hd.half₁_eq (by omega) (by decide), hd.dealt₂_eq (by omega)]
    simp only [ev_bind, w.ev_bodyFrom ((due_one 1 0).2 (by decide)), w.ev_bodyFrom ((due_one 2 0).2 (by decide)), Option.bind_some]
    rw [(w.read_coins (y := 1) (by decide)).1, (w.read_coins (y := 1) (by decide)).2, (w.read_coins (y := 2) (by decide)).1,
      (w.read_coins (y := 2) (by decide)).2]
    have o₁ := one (y := 1) (by decide)
    have o₂ := one (y := 2) (by decide)
    simp only [half, if_true, show (2 : Place) ≠ 1 by decide, if_false] at o₁ o₂ ⊢
    simp only [o₁, o₂, ev_lift, w.ro_eq, Option.bind_some, ev_pure]
    simp only [body, show ¬ w.s.C.E + 2 ≤ w.s.C.E by omega, Nat.add_left_cancel_iff, Nat.reduceEqDiff, if_false, if_true]
    rfl
  · rw [due_two]
    obtain rfl | rfl | rfl := place_cases x
    exacts [.inl ⟨by simp, rfl⟩, .inr ⟨by decide, _, rfl, rfl⟩, .inr ⟨by decide, _, rfl, rfl⟩]
end Scene
end Stateless.Steps.Honest
