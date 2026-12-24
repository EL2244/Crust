import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreGameNext
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreGameKey
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
  Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinMajority.Approvals.Core (μ₀)
open MoulinMajority.Sealed.OnBytes.Core (Plain Heard' Loaded Flows entries)
variable {g : Fix G} {K : Keys G} {o : Origin G} {H : Path G} {i : Party G} {d d' : Dict G} {z z' : GameState G} {u : Shelf G} {used : Used G}
variable (hG : G.Ok) (sd : Sound g) (td : Tidy d z) {root : Root G} {p : Base G}
include hG td
variable (st : Seated o)
include st
/-- A later reply of a batch that leads to a message: before the commit point, at it, or in the load. -/
theorem game_feed {r h v} (bt : isBatch o.t) (mi : Mirror z (firstOf root o.x.rid) (fun _ => False) p (runAt W g K o H).2)
    (s : Sent W g K o ((r, h, v) :: H)) (q : r.request.1 = []) (hd : Heard' z (firstOf root o.x.rid) (runAt W g K o H).2 o.x.i r h)
    (tb : Both.Tabled g z o.t root o.x.rid) (known : o.x.i ∈ o.t.rounders → u.sown.lookup o.x = some (seeds g o.x))
    (sh : z.2.share o.t o.x.i = some o.share) :
    let y := runAt W g K o ((r, h, v) :: H); let salt := ((r :: H.map (·.1)).getLastD {}).sid
    ∃ d' z', (match p.load with
      | some c => rights g (deed (.next c r h)) (d, z, u, used) = .pure (y.1.1, d', z', u, used) ∧ Moved none (some c) z z' ∧
          z'.2.runs.length = z.2.runs.length ∧ Mirror z' (firstOf root o.x.rid) (fun _ => False) p y.2
      | none => ∃ n, rights g (deed (.reply p.no r ⟨fun _ => none, h, ∅⟩ (some (o.x, salt, false)))) (d, z, u, used) = .pure ((y.1.1, n), d', z', u, used) ∧
          Moved (some p.no) none z z' ∧ (n = none ∧ z'.2.runs.length = z.2.runs.length ∨ n = some z.2.runs.length ∧ z'.2.runs.length = z.2.runs.length + 1) ∧
          ∀ dr, Mirror z' (firstOf root o.x.rid) (fun _ => False) { p with load := n, drawn := dr } y.2) ∧
      Tidy d' z' ∧ d'.sids = d.sids ∧ z'.2.stored = z.2.stored ∧ Plain z z' ∧ z'.1.tables = z.1.tables ∧
      (o.x.i ∈ echoOf y.2 → tagAt z' (firstOf root o.x.rid) y.2 o.x.i (bodyOf y.1.1)) := by
  intro y salt
  rcases ld : p.load with _ | c
  · exact feed_early td st bt ld mi s q hd known sh
  · obtain ⟨z', m, mv, td', e₁, pl, ln, sto, mi', tg⟩ := feed_late (u := u) (used := used) (v := v) td st bt ld mi (s.tail st.ok st.mem) q hd
    obtain ⟨bd, sn⟩ := s
    exact ⟨d, z', ⟨m, mv, ln, mi'⟩, td', rfl, sto, pl, by rw [e₁], fun mem => by rw [show y.1.1 = _ from sn]; exact tg bd sn mem⟩
/-- A later reply of a key run that leads to a message and stores nothing. The reply to round 2 names the streams with corrupt parties. -/
theorem game_key {r h v} (bt : ¬ isBatch o.t)
    (mi : if H = [] then Dealt g o z root p ∧ ∀ j ∉ G.corrupt, o.sure j = true else Mirror z (firstOf root o.x.rid) (fun _ => False) p (runAt W g K o H).2)
    (s : Sent W g K o ((r, h, v) :: H)) (dry : wrote g K o ((r, h, v) :: H) = none) (hd : Heard' z (firstOf root o.x.rid) (runAt W g K o H).2 o.x.i r h)
    (tb : Both.Tabled g z o.t root o.x.rid) (sh : o.x.i ∈ o.t.parties → ¬ o.t matches .keygen _ → z.2.share o.t o.x.i = some o.share)
    (new : (o.x.i, o.x.s, v) ∉ used) {named : Names G} (nm : named = fun k => if k ∈ G.corrupt then some (shift g K o k) else none) :
    let y := runAt W g K o ((r, h, v) :: H)
    ∃ d' z', (match p.load with
      | some c => rights g (deed (.next c r h)) (d, z, u, used) = .pure (y.1.1, d', z', u, used) ∧ Moved none (some c) z z' ∧
          z'.2.runs.length = z.2.runs.length ∧ Mirror z' (firstOf root o.x.rid) (fun _ => False) p y.2
      | none => ∃ n, rights g (deed (.reply p.no r ⟨named, h, ∅⟩ (some (o.x, v, true)))) (d, z, u, used) =
            .pure ((y.1.1, n), d', z', u, (o.x.i, o.x.s, v) :: used) ∧
          Moved (some p.no) none z z' ∧ (n = none ∧ z'.2.runs.length = z.2.runs.length ∨ n = some z.2.runs.length ∧ z'.2.runs.length = z.2.runs.length + 1) ∧
          Mirror z' (firstOf root o.x.rid) (fun _ => False) { p with load := n } y.2) ∧
      Tidy d' z' ∧ d'.sids = d.sids ∧ z'.2.stored = z.2.stored ∧ Plain z z' ∧ z'.1.tables = z.1.tables ∧
      (o.x.i ∈ echoOf y.2 → tagAt z' (firstOf root o.x.rid) y.2 o.x.i (bodyOf y.1.1)) := by
  intro y
  rcases ld : p.load with _ | c
  · exact key_early td st bt ld mi s dry hd sh new nm
  · have ne : H ≠ [] := fun e => by
      rw [if_pos e] at mi
      have := mi.1.1
      simp only [keyRun, eval_dealt, Mirror, OnBytes.Core.Mirror, ld] at this
      cases this.1
    rw [if_neg ne] at mi
    obtain ⟨d', z', m, mv, td', sd, -, e₁, pl, ln, sto, mi', tg⟩ := key_late (u := u) (used := used) (v := v) td st bt ld mi (s.tail st.ok st.mem) hd
    obtain ⟨bd, sn⟩ := s
    exact ⟨d', z', ⟨m, mv, ln, mi'⟩, td', sd, by rw [sto, dry]; rfl, pl, by rw [e₁], fun mem => by rw [show y.1.1 = _ from sn]; exact tg bd sn mem⟩
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Core
