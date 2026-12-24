import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreStopFrame
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreGame
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreMark
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreInner
import MoulinMajority.Sealed.OnBytes.Proof.CoreStopRun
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
open MoulinMajority.Sealed.OnBytes.Core (places_round shut_pair_stop lockAt)
variable {g : Fix G} {K : Keys G} {o : Origin G} {x x₀ : Sown G} {i : Party G} {d : Dict G} {z : GameState G} {u : Shelf G} {used : Used G} {b : Books W} {rid : Dig}

theorem stop_show {y} (h : u.sown.lookup x = some y) (c) : rights g (aid (.showSeed x c)) (d, z, u, used) =
    .pure (y c, d, z, { u with released := (x.i, x.rid, c) :: u.released }, used) := by
  refine (rights_aid _).trans ?_
  show PMF.map _ (fixed g (up ((Aid.showSeed x c).serve u))) = _
  simp only [Aid.serve, h]; exact PMF.pure_map ..
theorem stop_add {y y₀} (h : u.sown.lookup x = some y) (h₀ : u.sown.lookup x₀ = some y₀) (e : (x.i, x.rid) = (x₀.i, x₀.rid)) (c) :
    rights g (aid (.addSeeds x x₀ c)) (d, z, u, used) = .pure (fun n => y c n ^^^ y₀ c n, d, z, u, used) := by
  refine (rights_aid _).trans ?_
  show PMF.map _ (fixed g (up ((Aid.addSeeds x x₀ c).serve u))) = _
  simp only [Aid.serve, h, h₀, if_pos e]; exact PMF.pure_map ..
section
variable (shown : Shows b K)
include shown
theorem stop_runKey (hi : i ∉ G.corrupt) (f : (b.failed.lookup (rid, i)).isSome) (κ : Ring G) (nw : κ.new = ∅) (j) : ∃ u', u'.sown = u.sown ∧
    rights g (b.runKey i κ j rid) (d, z, u, used) = .pure (OnBytes.Core.runKey (narrow g) (keysOf g K i κ) i j rid, d, z, u', used) := by
  unfold Books.runKey OnBytes.Core.runKey
  by_cases c : j ∈ G.corrupt
  · rw [if_pos c, if_pos (.inr c), keysOf_pair]; rw [nw, rising_empty (h' := none)]; exact ⟨u, rfl, (rights_then _ (rights_key shown c ..)).trans (rights_cell ..)⟩
  have n : ¬ (i ∈ G.corrupt ∨ j ∈ G.corrupt) := not_or.2 ⟨hi, c⟩
  rw [if_neg c, if_pos f, if_neg n]
  refine ⟨{ u with keys := u.keys ++ [(rid, pairOf i j, cellAt g (.key rid (pairOf i j)))] }, rfl, (rights_aid _).trans ?_⟩
  show PMF.map _ (fixed g (up ((Aid.showKey rid (pairOf i j)).serve u))) = _
  simp only [Aid.serve, if_pos (shut_pair_stop.2 n)]; exact PMF.pure_map ..
end
theorem Both.At.plain {w : Both W} {j o v H} (a : w.At j o v H) (b : isBatch o.t) : o.ring.new = ∅ := by
  rw [a.new]; generalize o.t = t at b; cases t <;> first | rfl | cases b
/-- Calls that change the shelf but for its seeds. -/
theorem acts_shelf {f : α → Deeds G β} {v : α → β} (b : Books W) (l : List α) (y)
    (h : ∀ a ∈ l, ∀ u : Shelf G, u.sown = y → ∃ u', u'.sown = y ∧ rights g (f a) (d, z, u, used) = .pure (v a, d, z, u', used)) (u : Shelf G) (e : u.sown = y) :
    ∃ u', u'.sown = y ∧ acts g (l.mapM fun a => (liftM (f a) : Act W β)) b (d, z, u, used) = .pure ((l.map v, b), d, z, u', used) := by
  induction l generalizing u with
  | nil => exact ⟨u, e, acts_pure ..⟩
  | cons a l ih =>
    obtain ⟨u₁, e₁, r₁⟩ := h a (.head _) u e
    obtain ⟨u₂, e₂, r₂⟩ := ih (fun c m => h c (.tail _ m)) u₁ e₁
    rw [List.mapM_cons]
    exact ⟨u₂, e₂, (acts_then _ (acts_lift _ r₁)).trans ((acts_then _ r₂).trans (acts_pure ..))⟩
/-- The disclosure of a seat. -/
def shownOf (g : Fix G) (K : Keys G) (j : Party G) (a : Seat G) : Bytes := disclosed g K ⟨a.proc.t, a.proc.sown j, a.ring, 0, fun _ => true, []⟩
theorem shownOf_eq {j a} (h : Both.Follows j o a) : shownOf g K j a = disclosed g K o := by
  obtain ⟨e₁, e₂, e₃⟩ := h
  simp only [shownOf, disclosed, e₁, e₂, e₃]
theorem acts_shownBy (shown : Shows b K) (hi : i ∉ G.corrupt) {a : Seat G} (nw : a.ring.new = ∅) (f : (b.failed.lookup (a.proc.rid, i)).isSome)
    (known : i ∈ a.proc.t.rounders → u.sown.lookup (a.proc.sown i) = some (seeds g (a.proc.sown i))) :
    ∃ u', u'.sown = u.sown ∧ acts g (shownBy i a) b (d, z, u, used) = .pure ((shownOf g K i a, b), d, z, u', used) := by
  obtain ⟨u₁, e₁, r₁⟩ := acts_shelf (g := g) (d := d) (z := z) (used := used) (v := seeds g (a.proc.sown i)) b (places a.proc.t i) u.sown
    (f := fun c => if (b.failed.lookup (a.proc.rid, i)).isSome then aid (.showSeed (a.proc.sown i) c) else pure 0)
    (fun c m u' e => ⟨{ u' with released := (i, a.proc.rid, c) :: u'.released }, e, by rw [if_pos f]; exact stop_show (e ▸ known (places_round m)) c⟩) u rfl
  obtain ⟨u₂, e₂, r₂⟩ := acts_shelf (g := g) (d := d) (z := z) (used := used) (v := fun j => OnBytes.Core.runKey (narrow g) (keysOf g K i a.ring) i j a.proc.rid) b
    (partners a.proc.t i) u.sown (f := fun j => b.runKey i a.ring j a.proc.rid)
    (fun j _ u' e => let ⟨u'', e', r⟩ := stop_runKey (g := g) (d := d) (z := z) (u := u') (used := used) shown hi f a.ring nw j; ⟨u'', e'.trans e, r⟩) u₁ e₁
  exact ⟨u₂, e₂, (acts_then _ (acts_get ..)).trans ((acts_then _ r₁).trans ((acts_then _ r₂).trans (acts_pure ..)))⟩

/-! ## The two loops -/
theorem acts_ending (hG : G.Ok) (td : Tidy d z) {root H p} (st : Seated o) (bt : isBatch o.t) (e : b.base.lookup (o.x.rid, o.x.i) = some p)
    (mi : Mirror z (firstOf root o.x.rid) (fun _ => False) p (runAt W g K o H).2) (s : Sent W g K o H) (early : H.length + 1 < lockAt o.t) :
    ∃ z', acts g (ending o.x.rid o.x.i) b (d, z, u, used) = .pure ((⟨⟩, { b with failed := ((o.x.rid, o.x.i), streams g K o) :: b.failed }), d, z', u, used) ∧
      Moved (some p.no) none z z' ∧ Tidy d z' ∧ z'.2 = z.2 ∧ z'.1.tables = z.1.tables := by
  obtain ⟨dith, z', r, mv⟩ := game_abort (u := u) (used := used) hG td st bt mi s early
  refine ⟨z', ?_, mv⟩
  unfold ending
  refine (acts_then _ (acts_get ..)).trans ?_
  simp only [e]
  refine (acts_then _ (acts_lift _ r)).trans ((acts_then _ (acts_lift (a := fun _ => ()) _ (rights_each fun k =>
    (rights_then (a := ()) _ ((rights_aid _).trans (PMF.pure_map ..))).trans ((rights_aid _).trans (PMF.pure_map ..))))).trans ?_)
  refine (acts_then (σ' := (d, z', u, used)) _ (acts_lift (a := fun _ => ()) _ ?_)).trans (acts_modify ..)
  cases p.drawn.filter fun _ => p.rounds
  · exact rights_pure ..
  · exact rights_each fun k => (rights_aid _).trans (PMF.pure_map ..)
theorem acts_endings (hG : G.Ok) {root} (L : List (Party G)) (nd : L.Nodup) (no : Party G → ℕ) (inj : ∀ j ∈ L, ∀ k ∈ L, no j = no k → j = k)
    (td : Tidy d z) (σ : Party G → Streams G)
    (h : ∀ j ∈ L, ∃ o H p, o.x.i = j ∧ o.x.rid = rid ∧ Seated o ∧ isBatch o.t ∧ σ j = streams g K o ∧ b.base.lookup (rid, j) = some p ∧ p.no = no j ∧
      Mirror z (firstOf root rid) (fun _ => False) p (runAt W g K o H).2 ∧ Sent W g K o H ∧ H.length + 1 < lockAt o.t) :
    ∃ E, acts g (forIn L PUnit.unit fun j _ => do ending rid j; pure (ForInStep.yield PUnit.unit)) b (d, z, u, used) =
      .pure ((⟨⟩, { b with failed := (L.map fun j => ((rid, j), σ j)).reverse ++ b.failed }), d, (E, z.2), u, used) ∧
      Tidy d (E, z.2) ∧ E.runs.length = z.1.runs.length ∧ (∀ k, leaders E k ≤ leaders z.1 k) ∧ z.1.tags ⊆ E.tags ∧ E.tables = z.1.tables ∧
      ∀ e, E.runs[e]? = z.1.runs[e]? ∨ ∃ j ∈ L, no j = e := by
  induction L generalizing z b with
  | nil => exact ⟨z.1, acts_pure .., td, rfl, fun _ => le_rfl, List.Subset.refl _, rfl, fun _ => .inl rfl⟩
  | cons j L ih =>
    obtain ⟨o, H, p, rfl, rfl, st, bt, es, e, n, mi, s, early⟩ := h j (.head _)
    obtain ⟨⟨W₁, Z₁⟩, r₁, mv, td₁, rfl, tb⟩ := acts_ending (u := u) (used := used) hG td st bt e mi s early
    obtain ⟨E, r, q₁, q₂, q₃, q₄, q₅, q₆⟩ := ih (z := (W₁, z.2)) (b := { b with failed := ((o.x.rid, o.x.i), streams g K o) :: b.failed })
      (List.nodup_cons.1 nd).2 (fun j m k m' => inj j (.tail _ m) k (.tail _ m')) td₁ fun k m => by
        obtain ⟨x', H', p', e₁, e₂, e₃, e₄, e₀, e₅, e₆, e₇, e₈⟩ := h k (.tail _ m)
        refine ⟨x', H', p', e₁, e₂, e₃, e₄, e₀, e₅, e₆, e₇.moved mv (fun _ c => ?_) nofun, e₈⟩
        exact (List.nodup_cons.1 nd).1 (inj k (.tail _ m) _ (.head _) (e₆.symm.trans ((Option.some.inj c).trans n)) ▸ m)
    refine ⟨E, ?_, q₁, q₂.trans mv.len, fun k => (q₃ k).trans (mv.leads k), List.Subset.trans mv.tags q₄, q₅.trans tb, fun e => ?_⟩
    · rw [List.forIn_cons]
      refine (acts_then (a := ForInStep.yield PUnit.unit) _ ((acts_then _ r₁).trans (acts_pure ..))).trans (Eq.trans r ?_)
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append, es]
    · rcases q₆ e with v | ⟨k, m, v⟩
      · by_cases c : e = p.no
        exacts [.inr ⟨_, .head _, n.symm.trans c.symm⟩, .inl (v.trans (mv.early e fun v => c (Option.some.inj v)))]
      · exact .inr ⟨k, .tail _ m, v⟩
theorem acts_openings (S : Finset (Party G)) (L : List (Party G)) (f : Party G → Seat G) (shown : Shows b K)
    (h : ∀ j ∈ L, j ∉ G.corrupt ∧ (f j).ring.new = ∅ ∧ (b.failed.lookup ((f j).proc.rid, j)).isSome ∧
      (j ∈ (f j).proc.t.rounders → u.sown.lookup ((f j).proc.sown j) = some (seeds g ((f j).proc.sown j)))) :
    ∃ u', u'.sown = u.sown ∧ acts g (forIn L PUnit.unit fun j _ => do
        let m ← shownBy j (f j); opening .failed rid S j (f j).ring m; pure (ForInStep.yield PUnit.unit)) b (d, z, u, used) =
      .pure ((⟨⟩, { b with pads := (L.map fun j => ((Label.failed, sum g K j (f j).ring .failed rid S, rid, j),
        shifted (cellAt g (.cover .failed rid j)) (List.replicate 48 0 ++ shownOf g K j (f j)))).reverse ++ b.pads }), d, z, u', used) := by
  induction L generalizing b u with
  | nil => exact ⟨u, rfl, acts_pure ..⟩
  | cons j L ih =>
    obtain ⟨h₁, h₀, h₂, h₃⟩ := h j (.head _)
    obtain ⟨u₁, e₁, r₁⟩ := acts_shownBy (d := d) (z := z) (used := used) shown h₁ h₀ h₂ h₃
    obtain ⟨u₂, e₂, r₂⟩ := ih (u := u₁) (b := { b with pads := ((Label.failed, sum g K j (f j).ring .failed rid S, rid, j),
      shifted (cellAt g (.cover .failed rid j)) (List.replicate 48 0 ++ shownOf g K j (f j))) :: b.pads }) shown
      fun k m => by rw [e₁]; exact h k (.tail _ m)
    refine ⟨u₂, e₂.trans e₁, ?_⟩
    rw [List.forIn_cons]
    have op := acts_opening (g := g) shown .failed rid S j (f j).ring (shownOf g K j (f j)) (d, z, u₁, used)
    have one := (acts_then (fun m => do opening .failed rid S j (f j).ring m; pure (ForInStep.yield PUnit.unit)) r₁).trans
      ((acts_then (fun _ => pure (ForInStep.yield PUnit.unit)) op).trans (acts_pure ..))
    refine (acts_then _ one).trans (Eq.trans r₂ ?_)
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Core
