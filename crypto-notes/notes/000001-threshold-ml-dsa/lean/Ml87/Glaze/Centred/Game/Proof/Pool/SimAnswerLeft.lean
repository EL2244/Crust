import Ml87.Glaze.Centred.Game.Proof.Pool.SimFrameOwn
import Ml87.Glaze.Centred.Game.Proof.Pool.SimFrameLoops
import Ml87.Glaze.Centred.Game.Proof.Pool.SimAnswerSums
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimAnswerLeft` at the constants of ML-DSA-87.
/-! # Answer: the calls in the last hybrid -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {Qa Qs Qr : ℕ} {k : Public} {i : Party Γ.ρ} {id : B32} {p : Seat Γ} {n : ℕ}

/-- The twists of an attempt: those that were drawn, or new ones. -/
abbrev twistLaw (o : Option (Party Γ.ρ → Twist Γ.R)) : PMF (Party Γ.ρ → Twist Γ.R) := peek o (tossed Γ.ρ Γ.R)
theorem law_mid (x : Mid Γ) (u : Below Γ) : lawWith (topHost C Qa Qr) (mid x) u =
    (lawWith (lower C true true true) (upper C Qa Qr x u.2.1) u.2.2).map fun r => (r.1.1, u.1, r.1.2, r.2) :=
  (lawWith_call ..).trans (top_mid ..)
/-- The verdict of a check on the board `z`. -/
def verdict (z : Ideal Γ) (id : B32) (p : Round Γ) (n : ℕ) (ct : Dig) (c : Chal) (l : Party Γ.ρ) (w : Twist Γ.R) (o : Score) :
    Option Four → Bool
  | none => false
  | some ℓ => z.proved ((id, l, (p.lines l).1), (⟨n, ct, c, w, p.lam, o, ℓ, p.order.row⟩ : FullClaim Γ).shown) ≠ none
theorem opL_check (hi : i ∉ C) {u : Below Γ} (hp : u.2.1.seats i id = some p) (seven : p.step = 7)
    (a : u.2.2.2.2.2.tossed p.seed = some id) (hn : n < u.2.2.2.2.2.size id) (sent l ct c o v) :
    opL C Qa Qr k i sent (.check id (n, l, ct, c, o)) (v, u) = if sent l = none then .pure (false, v, u) else
      (twistLaw (u.2.2.2.2.2.twists (id, n))).map fun ω => (verdict u.2.1.board id p.toRound n ct c l (ω l) o (sent l), v,
        u.setTwists (update u.2.2.2.2.2.twists (id, n) (some ω))) := by
  simp only [opL, under, operating, operate, ask, via_map, via_call, lawWith_map]
  erw [law_mid]
  simp only [upper, hi, not_false_eq_true, if_true, asking, Ask.pool, hp, seven]
  rcases sent l with _ | ℓ
  · simp only [Option.elim_none, lawWith_pure, PMF.pure_map, if_true]
  · simp only [Option.elim_some, lawWith_seq]
    erw [lower_tossOut C l a hn]
    simp only [PMF.map_comp, PMF.bind_map, PMF.map_bind, lawWith_pure, PMF.pure_map, reduceCtorEq, if_false, Function.comp]
    rfl
theorem top_mask {l} (ne : i ≠ l) (ct) (u : Below Γ) : lawWith (topHost C Qa Qr) (mid (.mask i l ct n)) u =
    let z : Ora Γ := .mask (u.2.2.2.1.pair i l) ct n
    (peek (u.2.2.2.1.ora z) z.law).map fun v => (v, u.setOra (update u.2.2.2.1.ora z (some v))) := by
  rw [law_mid, upper, lawWith_map]
  erw [lowL_keyed]
  simp only [keyHost, if_neg ne, KeySt.readOra, ro_eq, PMF.map_comp]; rfl
theorem opL_respond (sent S ct c os) (v : Vault Γ) (u : Below Γ) : opL C Qa Qr k i sent (.respond id S n ct c os) (v, u) =
    (lawWith (topHost C Qa Qr) (masks (fun l => mid (.mask i l ct n)) S i) u).map fun r =>
      (modq ((v.drawn (id, n)).elim 0 (·.2.1)) + timesShare (Γ := Γ) c (v.key.share S i) + r.1, v, r.2) := by
  simp only [opL, under, operating, lawWith_map, PMF.map_comp]; rfl
/-- Both sides take the same links from the replies. -/
theorem Rel.receiving {s : Left Γ} {t : Right Γ} (h : Rel C k s t) (hi : i ∉ C) (b replies) :
    lawWith (topHost C Qa Qr) (receiving i (s.1.2 i) id b replies) s.2 = .pure (received i (t.st i) id b replies, s.2) := by
  rw [Hybrid.receiving, lawWith_seq]
  erw [law_mid]
  simp only [upper, lawWith_pure, PMF.pure_map, PMF.pure_bind]
  have st := h.parties.stand i hi
  have none' (e : ∀ H ∈ (s.ledger i).pools id, ∀ ct n c os, H.stage b ≠ .proved ct n c os) :
      received i (t.st i) id b replies = fun _ => none := by
    funext l
    simp only [received, st]
    rcases s.up.seats i id with _ | p
    · rfl
    rcases e' : (s.ledger i).pools id with _ | H
    · rfl
    have := e H e'
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
  rcases e : (s.ledger i).pools id with _ | H
  · rw [none' (by simp [e])]; cases s.2.2.1.seats i id <;> rfl
  obtain ⟨p, hp, -, -, -, tag, fresh⟩ := h.seats.ledger i hi id H e
  rw [Option.mem_def] at hp
  rcases e' : H.stage b with _ | _ | _ | _ | ⟨ct, n, c, os⟩ | _
  case proved =>
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (fresh b (by simp [e'])).1
    have seven := (tag x hx).1
    simp only [hp, Option.map_some, e', lawWith_seq]
    erw [law_mid]
    simp only [upper, lawWith_pure, PMF.pure_map, PMF.pure_bind, hp, Option.elim_some, seven, true_and, decide_eq_true_eq]
    refine congrArg (fun x => PMF.pure (x, s.2)) (funext fun l => ?_)
    simp only [received, st, hp, e, Option.map_some, Option.bind_eq_bind, Option.bind_some, e', roundOf,
      ((h.seats.lam id i).2 p hp (by omega)).2.2, triple]
  all_goals rw [none' (by simp [e, e'])]; simp only [hp, Option.map_some, e', lawWith_pure]

end Glaze.Game.Hybrid
