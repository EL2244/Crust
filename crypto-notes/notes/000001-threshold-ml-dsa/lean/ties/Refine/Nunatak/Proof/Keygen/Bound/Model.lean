import Refine.Nunatak.Proof.Keygen.Bound.Defs
import Refine.Nunatak.Proof.Keygen.Game.Model
/-! # The model's side of a delivery, on a fixed table -/
noncomputable section
namespace Refine.Nunatak.Keygen.Bound
open Classical Function Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open Wire (world)
open Game (Tables Coded code padName linkMac Rec tabled ev ans travelled)
open Linked (Identity)
open Engine.Keygen.Bind (Note byFunction given Checks helloOf Sent)

variable {B : Hashes} {Yb : Type} [Fintype Yb] [Nonempty Yb] {h : Coded} {T : Tables B} {F : Str32 → Name → Rec Yb × KRec field}
  {c : Party} {keys : Identity} {rs : Runs B Yb} {k : ℕ} {r : Engine.Keygen.Bind.Run field (kem B) (Rec Yb)} {i : Party}
variable (T F c) in
/-- The step of party i of the run r on a delivery. -/
def stepAt (rs : Runs B Yb) (r : Engine.Keygen.Bind.Run field (kem B) (Rec Yb)) (i : Party) (bad : Option (Msg field (kem B)))
    (peer : Option (Hello (kem B))) (d : Str64) (src : Option ℕ) (xs : Party → Option Bytes) : Option (Outbox field (kem B) × State B) :=
  if (r.run.party i).stage = 1 ∨ (r.run.party i).stage = 2 then (given c rs r i bad peer d src).bind fun box =>
    ev (ans T F (r.run.coins i)) ((r.run.party i).step noExt expandA box)
  else Game.stepOf T F c r.run i bad false xs
theorem stepAt_some {bad peer d src xs o} (e : stepAt T F c rs r i bad peer d src xs = some o) :
    ∃ box, ev (ans T F (r.run.coins i)) ((r.run.party i).step noExt expandA box) = some o := by
  unfold stepAt at e
  split at e
  · exact (Option.bind_eq_some_iff.1 e).imp fun _ x => x.2
  · exact Game.stepOf_some e
variable (c keys) in
/-- The reply and the note after a delivery in which party i sent o. -/
def marked (rs : Runs B Yb) (r : Engine.Keygen.Bind.Run field (kem B) (Rec Yb)) (i : Party) (bad : Option (Msg field (kem B)))
    (peer : Option (Hello (kem B))) (d : Str64) (src : Option ℕ) (o : Option (Sent field (kem B))) :
    Option (Sent field (kem B) × Option Str64) × Note (kem B) :=
  let n := r.note
  let round := (r.run.party i).stage
  if round = 1 then
    let hs (j : Party) := (if j = i then n.own i else if j = c then helloOf bad else peer).getD default
    let g := if o.isSome then some (digest B keys n.roles hs) else none
    (o.map (·, g), { n with peer := update n.peer i peer, heard := update n.heard i hs, digest := update n.digest i g })
  else (o.map (·, none),
    if round = 0 then { n with own := update n.own i (helloOf ((o.bind (· c)).bind Sum.getLeft?)) }
    else if round = 2 ∧ Checks c rs r i d src then { n with passed := update n.passed i src } else n)
theorem mark_eq (bad peer d src o u) : Engine.Keygen.Bind.mark c (byFunction (digest B keys)) rs r i bad peer d src o u =
    pure ((marked c keys rs r i bad peer d src o).1, ⟨u, (marked c keys rs r i bad peer d src o).2⟩) := by
  unfold Engine.Keygen.Bind.mark marked
  dsimp only
  split
  · cases o <;> rfl
  · rfl
/-- A party takes an input, or refuses it, and sends. -/
theorem take_eq (E : Game.Expands B F) {R : Run field (kem B) (Rec Yb)} (z : i ≠ c) (me : (R.party i).me = i) (fit : Fit (R.party i))
    (ib : Option (Outbox field (kem B))) :
    let o := ib.bind fun box => ev (ans T F (R.coins i)) ((R.party i).step noExt expandA box)
    (Engine.Keygen.Bind.take (X := Empty) (RX := fun e => e.elim) c (code h) (padName B) (linkMac B) F expandA R i ib).via (tabled T) =
      pure (o.map fun o j => (o.1 j).map (travelled o.2 (R.party i).stage j), R.after i (R.party i).stage o) := by
  intro o
  unfold Engine.Keygen.Bind.take
  rcases ib with _ | box
  · rfl
  simp only [o, Option.elim, runStep, via_map, via_bind, Option.bind_some]
  rw [Game.serve_answer R i (only_step (ext := noExt) (expand := expandA) fit _).noDraw]
  simp only [map_pure, pure_bind]
  unfold ev
  rcases o : answered (ans T F (R.coins i)) ((R.party i).step noExt expandA box).run with _ | ⟨out, st'⟩
  · rfl
  have S := Game.stepped expandA o
  have p : (R.after i (R.party i).stage (some (out, st'))).party i = st' := update_self ..
  simp only [via_map]
  rw [Game.send_eq (R := R.after i (R.party i).stage (some (out, st'))) E ((congrArg PState.me p).trans (S.same.1.trans me)) z
    ((Nat.lt_or_ge (R.party i).stage 9).imp Nat.le_of_lt_succ fun k => S.own.2.1 (by have := S.stage.2; omega)) (me ▸ S.own.1), p]
  rfl
theorem host_deliver (E : Game.Expands B F) (e : rs[k]? = some r) (z : i ≠ c) (me : (r.run.party i).me = i)
    (live : ¬ (r.run.party i).done) (fit : Fit (r.run.party i)) (bad peer d src xs) :
    let s := (r.run.party i).stage
    let o := stepAt T F c rs r i bad peer d src xs
    let m := marked c keys rs r i bad peer d src (o.map fun o j => (o.1 j).map (travelled o.2 s j))
    modelHost h T F c keys (.inr (.deliver k i bad peer d src xs)) rs = pure (m.1, rs.set k ⟨r.run.after i s o, m.2⟩) := by
  intro s o m
  have l : (r.run.party i).stage ≤ 9 := by unfold PState.done at live; omega
  have first : (if (r.run.party i).stage = 1 ∨ (r.run.party i).stage = 2 then
      Engine.Keygen.Bind.take (X := Empty) (RX := fun e => e.elim) c (code h) (padName B) (linkMac B) F expandA r.run i
        (given c rs r i bad peer d src)
      else Engine.Keygen.Wire.deliver (code h) (padName B) (linkMac B) F c expandA .real .byRecord r.run i bad false xs).via (tabled T) =
      pure (o.map fun o j => (o.1 j).map (travelled o.2 s j), r.run.after i s o) := by
    simp only [o, stepAt]
    split
    · exact take_eq E z me fit _
    · unfold Engine.Keygen.Wire.deliver Game.stepOf
      rw [via_bind, Game.receive_eq E me l, pure_bind]
      exact take_eq E z me fit _
  unfold modelHost Engine.Keygen.Bind.host
  simp only [e, z, live, or_self, if_false, Engine.Keygen.Bind.deliver, via_map]
  have last (p : GProg field (kem B) Empty (fun e => e.elim) _) (hp : p.via (tabled T) =
      pure (o.map fun o j => (o.1 j).map (travelled o.2 s j), r.run.after i s o)) :
      (p >>= fun x => (Engine.Keygen.Bind.mark c (byFunction (digest B keys)) rs r i bad peer d src x.1 x.2).via Engine.Keygen.oracle).via (tabled T) =
        pure (m.1, ⟨r.run.after i s o, m.2⟩) := by
    rw [via_bind, hp, pure_bind, mark_eq]
    rfl
  split <;> rename_i g
  · rw [if_pos g] at first
    exact (congrArg _ (last _ first)).trans (map_pure ..)
  · rw [if_neg g] at first
    exact (congrArg _ (last _ first)).trans (map_pure ..)
theorem host_done (e : rs[k]? = some r) (d : i = c ∨ (r.run.party i).done) (bad peer g src xs) :
    modelHost h T F c keys (.inr (.deliver k i bad peer g src xs)) rs = pure (none, rs) := by
  unfold modelHost Engine.Keygen.Bind.host
  simp only [e, d, if_true]
  rfl

end Refine.Nunatak.Keygen.Bound
