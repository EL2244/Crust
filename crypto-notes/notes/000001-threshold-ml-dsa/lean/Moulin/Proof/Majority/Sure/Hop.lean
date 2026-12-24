import Moulin.Proof.Majority.Roster.FirmScribeIdeal
import Moulin.Proof.Majority.Sure.Mid
open Moulin.Proof Moulin.Proof.Real.Firm.Scribe MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.StrongWin
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open MoulinUnaided.Join hiding serve_call
open Moulin.Engine (M)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap)
open Moulin.Proof.FirmUp (Book Plea Entry noting)
open MoulinUnaided.Whole.CheckLayer (up Reading)
open Moulin.Proof.Real.Firm.Scribe (Sure Only serve_call serve_map low mid bare Left on_le play_layer draws_only)
open Moulin.Proof.Taken.Firm.Scribe (viewAt view_at top first late play_ideal naming_cases)
open Moulin.Proof.Box (X)
variable {G : Setup} {ι Y α : Type} {D : Owed} {sets : List (Finset (Party G))} {z z' : PadLayer.Kept G × Box.State G × Book} {c : ℕ}
  {ring : Y → ι → ComKeys (eng G) × Trap (eng G)} {k : M Y}

def PlainLow (D : Owed) : CheckLayer.Low G → Prop | .pass x => Plain D x | _ => True
theorem via_plain (p : X α) : Real.Firm.Scribe.Only (Left (Plain D)) (p.via fun z => Prod.fst <$> Half.pass (G := G) (.up ⟨.ora z, trivial⟩)) := by
  induction p with
  | ret b => trivial
  | draw μ k ih => exact ih
  | ask x k ih => exact .bind (.map (.call ⟨trivial, nofun⟩)) ih
theorem opens_plain (K) (x : CheckLayer.Low G) (m) (hx : PlainLow D x) : Real.Firm.Scribe.Only (Left (Plain D)) (Half.opensLate K x m) := by
  cases x with
  | pass x => exact .bind (.call hx) fun _ => (via_plain _).map
  | commit => exact .map .sample
  | opening => exact .map (by split_ifs; exacts [.sample, trivial])
  | _ => trivial
theorem takes_plain (β K r j) (y : Item G) (L P log) : Real.Firm.Scribe.Only (PlainLow D) (takes β K r j y L P log) := by
  have go : Real.Firm.Scribe.Only (PlainLow D) (call (Low.pass (net r j (up β y))) : Prog (CheckLayer.Low G) Low.Reply _) := .call ⟨trivial, nofun⟩
  unfold takes
  dsimp only
  split
  · exact go.bind fun _ => by split_ifs; exacts [.map (.call trivial), trivial]
  · exact go.bind fun _ => by split_ifs; exacts [.map (.call trivial), trivial]
  · split_ifs
    · exact go.bind fun _ => by split; exacts [.map (.call trivial), trivial]
    · trivial
  · split_ifs
    · exact .bind (.call trivial) fun _ => go.map
    · trivial
  · exact go.map
theorem Mid.state (h : Mid sets D z z') : z.2.1 = patch D z'.2.1 := let ⟨_, _, _, _, e, _⟩ := h; e
theorem layer_sim (β K) {x : Ask G} (hx : Plain D x) (log m) (h : Mid sets D z z') : Sim (Both (Mid sets D))
    (((CheckKeys.layer β K x log).serve (Half.opensLate K) m).serve (bare mid) z)
    (((CheckKeys.layer β K x log).serve (Half.opensLate K) m).serve (bare mid) z') := by
  have go {γ} {p : Prog (CheckLayer.Low G) Low.Reply γ} (hp : Real.Firm.Scribe.Only (PlainLow D) p) :=
    Sim.serve mid_sim (hp.serve (opens_plain K) m) z z' h
  unfold CheckKeys.layer
  split
  · next r j y _ =>
    split_ifs
    · exact .pure ⟨rfl, h⟩
    let P (L : Seen G) := call (R := Low.Reply) (Low.seats r) >>= fun P => takes (β r) (K r) r j y L P log
    show Sim _ (((P (z.2.1.place r j).seen).serve (Half.opensLate K) m).serve (bare mid) z)
      (((P (z'.2.1.place r j).seen).serve (Half.opensLate K) m).serve (bare mid) z')
    rw [h.state, patch_member]
    exact go (.bind (.call trivial) fun _ => takes_plain ..)
  · exact go (.map (.call ⟨trivial, nofun⟩))
  · exact (hx.2 rfl).elim
  · exact go (.map (.call hx))
def Tops (sets : List (Finset (Party G))) (D : Owed) (t t' : (Taken.Firm.Scribe.late ring k).σ × PadLayer.Kept G × Box.State G × Book) : Prop :=
  t.1 = t'.1 ∧ Mid sets D t.2 t'.2
theorem top_sim {x : Ask G} (hx : Plain D x) (n) {t t'} (h : Tops sets D t t') :
    Sim (Both (Tops sets D)) (top ring k (x, n) t) (top ring k (x, n) t') := by
  obtain ⟨⟨y, w⟩, z⟩ := t
  obtain ⟨_, z'⟩ := t'
  obtain ⟨rfl, h⟩ := h
  rcases Taken.Firm.Scribe.naming_cases (fun l x w => let K := l.keys (ring y · |>.1); (fun r => (r.1.1, r.1.2, r.2)) <$>
    (CheckKeys.layer (l.values ring y) K x w.1).serve (Half.opensLate K) w.2) (fun _ i => i) (x, n) w with ⟨_, _, _, _, e⟩ | ⟨φ, e⟩
  · cases e; exact hx.elim
  · refine .map ?_
    simp only [Taken.Firm.Scribe.late, Half.late, e, Real.Firm.Scribe.serve_map]
    exact .map (.map (.map ((layer_sim _ _ hx _ _ h).mono fun a b e => ⟨by rw [e.1], by rw [e.1], e.2⟩)))
theorem top_gate (rid a u out n) {t t'} (h : Tops sets D t t') :
    Sim (fun r r' => r.1 = r'.1 ∧ Tops (if r'.1.1.isSome then sets ++ [a.t.old] else sets) D r.2 r'.2)
      (top ring k (.gate rid a u out, n) t) (top ring k (.gate rid a u out, n) t') := by
  obtain ⟨⟨y, w⟩, z⟩ := t
  obtain ⟨_, z'⟩ := t'
  obtain ⟨rfl, h⟩ := h
  cases n with
  | none => exact .pure ⟨rfl, rfl, h⟩
  | some i =>
    refine .map ?_
    simp only [Taken.Firm.Scribe.late, Half.late, naming, CheckKeys.layer, Real.Firm.Scribe.serve_map, Real.Firm.Scribe.serve_call, Half.opensLate, Box.serve_bind, Half.pass]
    refine .map (.map (.map (.map ((mid_gate rid a u out h).bind ?_))))
    rintro ⟨f, z⟩ ⟨_, z'⟩ ⟨rfl, h⟩
    cases f <;> exact .pure ⟨rfl, rfl, h⟩
theorem top_turn (y n) (t : (Taken.Firm.Scribe.late ring k).σ × PadLayer.Kept G × Box.State G × Book) :
    top ring k (turn c y, n) t = (fun r => ((r.1, []), t.1, r.2)) <$> mid (turn c y) t.2 := by
  cases n <;> simp only [Taken.Firm.Scribe.top, Law.nest, Taken.Firm.Scribe.late, Half.late, naming, CheckKeys.layer, Real.Firm.Scribe.serve_map, Real.Firm.Scribe.serve_call, Half.opensLate, Box.serve_bind,
    Half.pass, Functor.map_map, _root_.map_bind, bare] <;> rw [map_eq_pure_bind] <;>
    exact bind_congr fun r => by rcases r with ⟨⟨_ | _, _⟩, _⟩ <;> rfl
theorem top_look (n) (t : (Taken.Firm.Scribe.late ring k).σ × PadLayer.Kept G × Box.State G × Book) :
    top ring k (CheckLayer.look, n) t = pure (((viewAt (t.1.2.1.values ring t.1.1) t.2.2.1, none), []), t) := by cases n <;> rfl

variable (β : ℕ → Reading G) {s : Box.State G}
theorem view_patch : (viewAt β (patch D s)).2.1 = ahead D (viewAt β s).2.1 := List.ext_getElem? fun c => by
  rw [view_at, patch_at, ahead_at, view_at, Option.map_map, Option.map_map]
  exact congrArg (Option.map · _) (funext fun a => by dsimp only [comp]; cases D c <;> rfl)
theorem view_inj (r) {L L' : Seen G} (h : L.map (up (-β r)) = L'.map (up (-β r))) : L = L' :=
  ups_inj _ h
theorem view_senders {u : Run G} {r} (hu : s.runs[r]? = some u) (L : Seen G) :
    (univ.filter fun i => (i, r, L.map (up (-β r))) ∈ (viewAt β s).2.1) = senders s (u.parties, r, L) := by
  refine filter_congr fun j _ => ?_
  simp only [viewAt, State.look, List.map_map, List.mem_map, comp, Prod.mk.injEq, hu, Option.map_some, true_and]
  exact exists_congr fun a => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun e =>
    ⟨fun h => view_inj β r (e ▸ h), fun h => by rw [e, h]⟩
end MoulinUnaided.Whole.StrongWin
