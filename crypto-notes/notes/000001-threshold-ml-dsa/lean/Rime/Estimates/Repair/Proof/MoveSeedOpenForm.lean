import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvEval
import Rime.Estimates.Repair.Proof.MoveSeedOpenRel
open Common.Hop
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves.Seed.Open
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Still.Keygen (Cell Low priv answer₁ base)
open Rime.Estimates.Repair.Still.Keygen.Shell (eval_H eval_test eval_need bind_test eval_all eval_discard mapM_some eval_seedId seedIdOf eval_unbox)
variable {G : Setting} {T : Signer G} {α β ι : Type} (g : Tab3 T) (u : Still.State T) (o : Over G)
theorem idF : ∀ z : Ora T, Free z → Free z := fun _ h => h
theorem idN : ∀ z : Ora T, NoMend z → NoMend z := fun _ h => h
theorem text_free (h : Home G) {p : Y T α} (c : CalmY False Free p) : Hop.eval (atText g h) p.run = Hop.eval (ora g) p.run := c.eval (atText_free g h)
theorem seat_free (i : Party G) {p : X T α} (c : Calm False Free p) : Hop.eval (atSeat g i) p = Hop.eval (ora g) p := c.eval (atSeat_free g i)
theorem seat_check (i : Party G) (p : Description G) (r : RecoveryData G) : Hop.eval (atSeat g i) (check p r).run = Hop.eval (ora g) (check p r).run :=
  seat_free g i (y_check idF ..)
section
variable [Caps] (h : Home G)
theorem home_free {p : Y T α} (c : CalmY False Free p) : Hop.eval (atHome g h) p.run = Hop.eval (ora g) p.run := c.eval (atHome_free g h)
theorem home_check (p : Description G) (r : RecoveryData G) : Hop.eval (atHome g h) (check p r).run = Hop.eval (ora g) (check p r).run :=
  home_free g h (y_check idF ..)
theorem home_load (P : Public G) (i : Party G) (x : List Key) : Hop.eval (atHome g h) (load P i x).run = Hop.eval (ora g) (load P i x).run :=
  home_free g h (y_load idF ..)
theorem home_seat (i : Party G) {p : Y T α} (c : CalmY False NoMend p) : Hop.eval (atHome g (.inl i)) p.run = Hop.eval (atSeat g i) p.run :=
  c.eval (atHome_seat g i)
end
variable {r : RecoveryData G} {no : β} {f : Dig → Over G → Mid T (β × Over G)}
theorem checked_none (hp : o.params = none) : go g (checked 0 o r no f) u = ((no, o), u) := by
  unfold checked; rw [hp]; rfl
theorem checked_fail {p : Description G} (hp : o.params = some p) (e : Hop.eval (ora g) (check p r).run = none) :
    go g (checked 0 o r no f) u = ((no, o), u) := by
  unfold checked; rw [hp, go_bind, Option.elim_some, go_text, text_free g _ (y_check idF ..), e]; rfl
theorem checked_pass {p : Description G} {c : Group G} (hp : o.params = some p) (e : Hop.eval (ora g) (check p r).run = some c) :
    go g (checked 0 o r no f) u = go g (f c.gid { o with near := (c.gid, r.publicValues) :: o.near }) u := by
  unfold checked; rw [hp, go_bind, Option.elim_some, go_text, text_free g _ (y_check idF ..), e]
  dsimp only; rw [if_neg (by simp)]
def padOf (key : Key) (gid : Dig) (j q : Party G) (ct : G.W.kem.CT) : Fin G.width → Key :=
  ora g (.h (.pad (ora g (.h (.wrap key gid (number j) (number q) ct)))))
theorem eval_stream (key : Key) (gid : Dig) (j q : Party G) (ct : G.W.kem.CT) :
    Hop.eval (ora g) (stream gid q key j ct).run = some (padOf g key gid j q ct) := rfl
theorem go_plain (key : Key) (gid : Dig) (j q : Party G) (ct : G.W.kem.CT) : go g (plain key gid j q ct) u = (padOf g key gid j q ct, u) := rfl
def macOf (k : ℕ) (gid : Dig) (j : ℕ) (x : Bytes) : Dig := g (.inl (.fresh k (.mac gid j x)))
def boxOf (k : ℕ) (m : Dig) : B (32 * G.width) := g (.inl (.fresh k (.box m)))
theorem go_shut (k : ℕ) (gid : Dig) (j : ℕ) (x : Bytes) : go g (shut 0 o k gid j x) u =
    (((macOf g k gid j x, boxOf g k (macOf g k gid j x)), { o with made := (k, gid, j, x, macOf g k gid j x) :: o.made }), u) := by
  simp only [shut, go_bind, go_side, go_pure, show ¬ (0 = 6) by decide, false_and, decide_false, Bool.or_false]; rfl
theorem go_unshut (k : ℕ) (gid : Dig) (j : ℕ) (b : Box) (tail : Bytes) : go g (unshut 0 o k gid j b tail) u =
    (if macOf g k gid j (xorBytes b.1 (boxOf g k b.2).bytes ++ tail) = b.2 then some (xorBytes b.1 (boxOf g k b.2).bytes ++ tail) else none, u) := by
  unfold unshut; rw [if_neg (by simp), go_bind, go_side]; dsimp only; rw [if_neg (by simp), go_map, go_side]; rfl
theorem go_offers (k : ℕ) (gid : Dig) (q : Party G) (dk : G.W.kem.DK) (b : Party G × Parcel G) : go g (offers 0 o k gid q dk b) u =
    ((common b.1 q).zip ((hide b.2.2 (padOf g (G.W.kem.dec dk b.2.1) gid b.1 q b.2.1)).map .inl), u) := rfl
theorem go_adopt {p : Description G} {c : Group G} {q : Party G} {l : List (Still.Offer G)} (hp : u.description = some p) (hq : Honest q)
    (len : l.length ≤ G.n * G.width) (e : Hop.eval (ora g) (check p r).run = some c) :
    let x := Hop.eval (ora g) (Still.install q r.publicValues (l.filterMap (u.value c.gid)))
    @go _ _ (no_index _) g (below (.adopt r q l)) u = ((x.1.isSome, x.2), { u with signers := u.signers ++ x.1.toList.map (c, ·) }) := by
  rw [go_still g u (by rintro _ _ _ ⟨⟩) rfl]
  dsimp only [Still.answer]; rw [hp]; dsimp only
  rw [if_pos ⟨hq, len⟩, eval_bind, seat_check, e]; dsimp only
  rw [eval_map, seat_free g _ (calm_install idF ..)]
end Rime.Estimates.Repair.Moves.Seed.Open
