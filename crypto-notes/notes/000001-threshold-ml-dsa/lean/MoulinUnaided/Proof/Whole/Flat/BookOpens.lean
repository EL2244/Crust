import Moulin.Proof.Majority.Roster.FlatBookOpens
import MoulinUnaided.Proof.Whole.Flat.BookAims
open Moulin.Engine MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (honest)
open Moulin.Engine (Task Act Move Digest Echo Common)
open MoulinUnaided.Whole.LatticeCommit (Reply ComKeys Bits Pledge number opening piece)
open MoulinUnaided.Engine.Shared (noStr)
open MoulinUnaided.Whole.CrsLayer (Book Tell Telling pledges opens look)
open MoulinUnaided.Engine.Shared.Sides (heads act retask Wider Starts Replies Audits)
open Moulin.Engine.Maj.Sides (Aim Renames renum mid)
open MoulinUnaided.Whole.KeyStore (Source)
open MoulinUnaided.Whole.Parts (rules)
variable {G : Box.Setup} {l : Places} {g : Table G} {nb : ℕ} {x : Fin 128} {m : Marks G} {z : St G} {t : Bool → St G}
abbrev Notebook (G : Box.Setup) := Book (eng G) (ComKeys (eng G))
abbrev Told (G : Box.Setup) := CrsLayer.Telling (ProtocolLayer.face G) (ComKeys (eng G)) Unit
abbrev Shown (G : Box.Setup) := Box.Party G × Digest (eng G) × Option Echo
def opensAt (c : ℕ) (u : Notebook G) : Option (Shown G) → Option ((Box.Party G × Echo × Digest (eng G)) × Piece × Bits)
  | some (j, d, some e) => if j ∉ e.pieces (d.under e).1 ∨ (u.notes.opened.lookup (j, e, d.under e)).isSome then none else
    (u.notes.kept.lookup (c, number e)).map ((j, e, d.under e), ·)
  | _ => none
def opened (c : ℕ) (u : Notebook G) (o : List ℕ) (k : (Box.Party G × Echo × Digest (eng G)) × Piece × Bits) : Notebook G := { u with
  notes := { u.notes with kept := u.notes.kept.filter (·.1 ≠ (c, number k.1.2.1)), sent := (k.1, LatticeCommit.opening k.2) :: u.notes.sent }
  moments := o }
theorem law_tail {β : Type} (b : β) (P : Prop) [Decidable P] (d o) (w : Under G) :
    lawWith (cell g nb) ((fun _ => b) <$> if P then call (CrsLayer.Tell.last d o) else pure () : Told G β) w = .pure (b, w) := by
  rw [law_map, law_ite, law_call, cell_last, law_pure, ite_self, PMF.pure_map]
theorem law_opens (c : ℕ) (u : Notebook G) (w : Under G) : ∃ o, lawWith (cell g nb) (CrsLayer.opens c u : Told G _) w =
    .pure ((opensAt c u (shown w.1)[c]?).elim ([], u) (fun k => (LatticeCommit.opening k.2, opened c u o k)), w) := by
  unfold CrsLayer.opens
  rw [law_bind, law_look, PMF.pure_bind]
  dsimp only
  rcases (shown w.1)[c]? with _ | ⟨j, d, _ | e⟩
  · exact ⟨[], rfl⟩
  · exact ⟨[], rfl⟩
  simp only [opensAt]
  split_ifs with h1
  · exact ⟨[], rfl⟩
  all_goals
    rcases u.notes.kept.lookup (c, number e) with _ | y
    · exact ⟨[], rfl⟩
    rcases u.rings.lookup c with _ | k <;> rcases u.drawn.lookup c with _ | v <;>
      simp only [law_bind, law_call, cell_lead, law_pure, PMF.pure_bind] <;> exact ⟨_, (law_tail ..).trans rfl⟩
theorem shown_run {w : World (eng G)} {c : ℕ} {a} (e : w.runs[c]? = some a) :
    (shown w)[c]? = some (a.party, a.dg, a.wait.bind (·.1)) := by simp [shown, e]
theorem shown_none {w : World (eng G)} {c : ℕ} (e : w.runs[c]? = none) : (shown w)[c]? = none := by
  simp [shown, e]
variable {gs : Gates G} {f : Moulin.Engine.Task (eng G) → Option (Moulin.Engine.Task (eng G))} {s : Bool} {u' : Notebook G}
theorem Booked.lookup (h : Booked gs f s z u') (hf : ∀ a b c, f a = some c → f b = some c → a = b) (i e) {d : Digest (eng G)} {y}
    (hy : f d.1 = some y) : u'.notes.sent.lookup (i, e, (y, d.2)) = z.1.notes.sent.lookup (i, e, d) ∧
      u'.notes.opened.lookup (i, e, (y, d.2)) = z.1.notes.opened.lookup (i, e, d) := by
  let φ (k : Box.Party G × Echo × Digest (eng G)) : Option (Box.Party G × Echo × Digest (eng G)) := (f k.2.2.1).map fun t => (k.1, k.2.1, (t, k.2.2.2))
  have inj : ∀ a b c, φ a = some c → φ b = some c → a = b := by
    rintro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ c ha hb
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.1 hb
    cases e; cases hf _ _ _ hp hq; rfl
  have at' : φ (i, e, d) = some (i, e, (y, d.2)) := by simp only [φ, hy, Option.map_some]
  constructor
  · rw [← lookup_filterMap φ inj _ at', h.sent]; simp only [φ, Option.map_map, Function.comp_def]
  · rw [← lookup_filterMap φ inj _ at', Notes.opened, Notes.opened, h.sent]
    simp only [φ, Option.map_map, Function.comp_def, List.map_filterMap, List.filterMap_map]
theorem opens_sim (h : Rel l x z (m, t)) {c : ℕ} {a s y'} (e : z.2.1.runs[c]? = some a) (h2 : aimsAt l x z (m, t) a.dg.1 = some (s, y')) :
    ∃ o u₁ u₂, lawWith (cell g nb) (CrsLayer.opens c z.1 : Told G _) z.2 = .pure ((o, u₁), z.2) ∧
      lawWith (cell g nb) (CrsLayer.opens c (t s).1 : Told G _) (t s).2 = .pure ((o, u₂), (t s).2) ∧ Rel l x (u₁, z.2) (m, update t s (u₂, (t s).2)) := by
  have h4 := h.side_run e h2
  obtain ⟨n, hn⟩ : ∃ n, y' = renum a.dg.1 n := renames.1 _ _ h2
  obtain ⟨l₁, e₁⟩ := law_opens (g := g) (nb := nb) c z.1 z.2
  obtain ⟨l₂, e₂⟩ := law_opens (g := g) (nb := nb) c (t s).1 (t s).2
  have ho : (aimsAt l x z (m, t)).on s a.dg.1 = some y' := on_iff.2 h2
  have hoff : (aimsAt l x z (m, t)).on (!s) a.dg.1 = none := on_other h2
  have B : Booked m.gates ((aimsAt l x z (m, t)).on s) s z (t s).1 := h.book s
  have R := B.runs c fun b hb => by cases e.symm.trans hb; rw [ho]; rfl
  have same : opensAt c (t s).1 (shown (t s).2.1)[c]? =
      (opensAt c z.1 (shown z.2.1)[c]?).map fun k => ((k.1.1, k.1.2.1, (y', k.1.2.2.2)), k.2) := by
    rw [shown_run e, shown_run h4]
    show opensAt _ _ (some (a.party, (y', a.dg.2), a.wait.bind (·.1))) = _
    rcases a.wait.bind (·.1) with _ | k
    · rfl
    have q := (B.lookup (on_inj renames s) a.party k (d := a.dg.under k) (by rw [under_task]; exact ho)).2
    simp only [opensAt, R.2.1, under_task]
    rw [hn] at q ⊢
    simp only [renum_under, renum_pieces, Prod.mk.eta, q]
    split_ifs <;> simp [Option.map_map, Function.comp_def]
  have task : ∀ k ∈ opensAt c z.1 (shown z.2.1)[c]?, k.1.2.2.1 = a.dg.1 := by
    rw [shown_run e]
    rcases a.wait.bind (·.1) with _ | k
    · nofun
    intro y hy
    simp only [opensAt, Option.mem_def] at hy
    split_ifs at hy
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact under_task ..
  rw [same] at e₂
  cases q : opensAt c z.1 (shown z.2.1)[c]? with
  | none => rw [q] at e₁ e₂; exact ⟨_, _, _, e₁, e₂, by rwa [show ((t s).1, (t s).2) = t s from rfl, update_eq_self]⟩
  | some k =>
    rw [q] at e₁ e₂
    have tk := task k q
    refine ⟨_, _, _, e₁, e₂, h.one s rfl rfl (by rw [update_eq_self]; exact h.later) (by rw [update_eq_self]; exact h.world) rfl rfl
      (fun y hy => ?_) rfl rfl ⟨B.count, B.leads, ?_, B.gates, fun c' hc => ?_⟩ ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      exacts [by rw [tk, h2]; rfl, h.sent y hy]
    · simp only [opened, List.filterMap_cons, tk, ho, Option.map_some, B.sent]
    · obtain ⟨r1, r2, r3⟩ := B.runs c' hc
      exact ⟨r1, fun e => by simp only [opened, lookup_drop, r2]; congr, r3⟩
    · have B' : Booked m.gates ((aimsAt l x z (m, t)).on (!s)) (!s) z (t (!s)).1 := h.book (!s)
      refine ⟨B'.count, B'.leads, ?_, B'.gates, fun c' hc => ?_⟩
      · simp only [opened, List.filterMap_cons, tk, hoff, Option.map_none, B'.sent]
      · obtain ⟨r1, r2, r3⟩ := B'.runs c' hc
        have ne : c' ≠ c := by rintro rfl; simpa [hoff] using hc a e
        exact ⟨r1, fun e => by simp only [opened, lookup_drop, r2]; rw [if_neg fun q => ne (congrArg Prod.fst q)], r3⟩
end MoulinUnaided.Whole.Marking.Spot
