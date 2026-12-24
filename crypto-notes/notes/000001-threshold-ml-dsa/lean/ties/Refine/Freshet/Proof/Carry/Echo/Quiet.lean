import Refine.Freshet.Proof.Carry.Frame
import Refine.Freshet.Proof.Carry.Marks
/-! # Both echoes and the opening: what the three calls share -/
noncomputable section
namespace Refine.Freshet.Whole.Echo
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
open _root_.Refine.Freshet.Whole.Frame
variable [Lock] {Y : Setting} {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y} {c : Ask} {g : Group}
  {grp : prepare.shape.Group} {s : State Y} {t : Kept Y} {m : Dealing.State Y.G} {R : Fresh Y} {p p' : Proc} {r : Told} {x z : Local}

/-- The three calls, and the states that offer them. -/
def Mine : Ask → Prop | .echoDeal _ | .echoPlan _ | .open _ => True | _ => False
def Offers : Local → Ask → Prop | .checked _, .echoDeal _ | .spared _, .echoPlan _ | .planned _, .open _ => True | _, _ => False
omit [Lock] in
theorem Mine.later (hc : Mine c) : Calm c := by cases c <;> trivial
omit [Lock] in
theorem Mine.plain (hc : Mine c) : Plain c := by cases c <;> trivial
theorem under_off (hc : Mine c) (h : ¬ Offers x c) (O : Oracles) : under g κ l R O x c = (x, none) := by
  cases c <;> first | exact hc.elim | (cases x <;> first | rfl | exact (h trivial).elim)
theorem serves_off (hc : Mine c) (h : ¬ Offers x c) : serves g κ l R t x c = pure (plainly (x, none) t) := by
  cases c <;> first | exact hc.elim | (cases x <;> first | exact (h trivial).elim | rfl)
theorem offers_of (L : Lifts T a g κ l t m z x) (h : Offers z c) : Offers x c := by
  cases c <;> cases z <;> first | exact h.elim | (cases x <;> trivial)
theorem under_fixed (hc : Mine c) {O : Oracles} (h : Oracle.Agree O Y.O Oracle.fixedLabels) : under g κ l R O x c = under g κ l R Y.O x c := by
  by_cases o : Offers x c
  · cases c <;> cases x <;> first | exact o.elim | simp only [under, step, h.echoDeal, h.echoPlan, h.opens]
  · rw [under_off hc o, under_off hc o]
theorem after_same (hc : Mine c) (n : Notes Y) (got) (y : Local) (hy : y = x ∨ y = .gone) (reply) : n.after g l R got x c y reply = n := by
  rcases hy with rfl | rfl <;> cases c <;> first | exact hc.elim | (cases ‹Local› <;> rfl)
theorem closed_plain (hc : Mine c) (h : Offers p.read c ∨ p'.read = p.read) :
    closed g T a s κ l c R p p' r = (none, moved g T a s κ l c R p p' r) := by
  have no (c : Ask) : (∀ x, ¬ Offers (.echoed x) c) ∧ ∀ x, ¬ Offers (.opened x) c := by cases c <;> exact ⟨fun _ => id, fun _ => id⟩
  unfold closed
  split
  · exact hc.elim
  · exact hc.elim
  · rename_i e1 e2; rw [e1, e2] at h; exact h.elim (fun h => ((no _).1 _ h).elim) nofun
  · rename_i e1 e2; rw [e1, e2] at h; exact h.elim (fun h => ((no _).2 _ h).elim) nofun
  · exact hc.elim
  · exact hc.elim
  · exact hc.elim
  · rfl

variable (T a k κ l c grp s t R p' r) in
/-- The reduction's result v gives the reply r and keeps the relation. -/
abbrev Matches (v : Served Y × Dealing.State Y.G) : Prop := let g := groupOf Y a grp; let p := s.hall.proc κ l
  v.1.2.1 = r ∧ v.1.2.2.1 = (closed g T a s κ l c R p p' r).1 ∧
    Rel T a k (closed g T a s κ l c R p p' r).2 (relayed g κ l R t (t.hall.proc κ l) c v.1) v.2
section Step
variable (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) (hc : Mine c) (good : p'.Good (groupOf Y a grp))
  (o : Offers (s.hall.proc κ l).read c ∨ p'.read = (s.hall.proc κ l).read) (sig : signedOf r = none)
include h hg hl hc good o sig
/-- A call that leaves the notes and the model as they were. -/
theorem quiet (n1 : ∀ (n : Notes Y) got, n.after (groupOf Y a grp) l R got (s.hall.proc κ l).read c p'.read (replyOf r) = n)
    (n2 : ∀ (n : Notes Y) got, n.after (groupOf Y a grp) l R got (t.hall.proc κ l) c z (replyOf r) = n)
    (L : Lifts T a (groupOf Y a grp) κ l t m z p'.read) : Matches T a k κ l c grp s t R p' r (plainly (z, r) t, m) := by
  refine ⟨rfl, by rw [closed_plain hc o]; rfl, rel_quiet h hg hl hc.later good rfl (n1 ..) ((relayed_notes ..).trans (n2 ..)) ?_ L ?_⟩
  · rw [closed_plain hc o]; exact ⟨rfl, rfl, rfl⟩
  · intro b hb; exact absurd (sig ▸ hb : b ∈ (none : Option Bytes)) nofun
/-- A call that notes a decision, which the model's party makes too. -/
theorem decides (sound : (closed (groupOf Y a grp) T a s κ l c R (s.hall.proc κ l) p' r).2.sound) {d π} {n : Notes Y}
    (hd : ∀ u, (m.proc κ l).deal = some u → d = some u) (hπ : ∀ u, (m.proc κ l).plan = some u → π = some u)
    (n1 : ∀ got, (t.notes κ l).after (groupOf Y a grp) l R got (s.hall.proc κ l).read c p'.read (replyOf r) = n)
    (n2 : ∀ got, (t.notes κ l).after (groupOf Y a grp) l R got (t.hall.proc κ l) c z (replyOf r) = n)
    (same : n.sid = (t.notes κ l).sid ∧ n.seeds = (t.notes κ l).seeds ∧ n.links = (t.notes κ l).links ∧ n.columns = (t.notes κ l).columns)
    (core : ∀ (t' : Kept Y) (m' : Dealing.State Y.G), t'.notes κ l = n → (∀ i, (t'.notes κ i).links = (t.notes κ i).links) → t'.filled = t.filled →
      m'.proc κ l = { m.proc κ l with deal := d, plan := π } → ModelAt κ l m m' →
      Lifts T a (groupOf Y a grp) κ l t' m' z p'.read ∧ EchoedAt κ t' m' l ∧ DecidedAt T a (groupOf Y a grp) κ t' m' l) :
    Matches T a k κ l c grp s t R p' r (plainly (z, r) t, m.put κ l { m.proc κ l with deal := d, plan := π }) := by
  have model : ModelAt κ l m (m.put κ l { m.proc κ l with deal := d, plan := π }) := .put rfl hd hπ fun _ _ => id
  have kept : KeptAt κ l t (plainly (z, r) t : Served Y).2.2.2.2 := .refl h.running
  have S := stays_after (p' := p') (r := r) (R := R) (R' := R) h hg hl hc.later kept model
  have hn := (relayed_notes (g := groupOf Y a grp) (κ := κ) (l := l) (R := R) (t := t) (c := c) (t.hall.proc κ l) (plainly (z, r) t)).trans (n2 _)
  have hm : (m.put κ l { m.proc κ l with deal := d, plan := π }).proc κ l = { m.proc κ l with deal := d, plan := π } := by
    simp only [Dealing.State.put, update_self]
  obtain ⟨c1, c2, c3⟩ := core _ _ hn (fun i => by
    by_cases e : i = l
    · rw [e, hn, same.2.2.1]
    · rw [relayed_notes_ne _ _ e]) rfl hm model
  have plain := closed_plain (g := groupOf Y a grp) (T := T) (a := a) (s := s) (κ := κ) (l := l) (R := R) (r := r) hc o
  refine ⟨rfl, by rw [plain]; rfl, rel_after h hg hl hc.plain good sound kept model (hn.trans ?_) c1
    ⟨S.named (hn ▸ same.1) (hn ▸ same.2.1), S.links (hn ▸ same.1) (hn ▸ same.2.2.1) rfl, S.out rfl, S.passes (hn ▸ same.2.2.1) (by rw [plain]; rfl), c2, c3,
      S.columns (hn ▸ same.2.2.2) (by rw [plain]; rfl) rfl rfl (.inl (by rw [hm])) fun j => ?_, S.finals (by rw [hm]) (.inl (by rw [hm])),
      S.unvoted (by rw [hm]) (by rw [hm]) (by rw [hm]) rfl⟩ ?_ (S.vouched (by rw [plain]; rfl) rfl rfl (by rw [hm]))⟩
  · rw [noted, h.notes, n1]
  · by_cases e : j = l
    · rw [e, hm]
    · simp only [Dealing.State.put, update_self, update_of_ne e]
  · intro b hb; exact absurd (sig ▸ hb : b ∈ (none : Option Bytes)) nofun
end Step

/-- It is enough to look at the states that offer the call, under the fixed functions. -/
theorem follows_mine (hc : Mine c) (h : ∀ s t m grp, Rel T a k s t m → s.group = some grp → l ∉ Y.C →
    let g := groupOf Y a grp; let p := s.hall.proc κ l
    Offers p.read c → ∀ R p' r, p'.Good g → (p'.read, r) = under g κ l R Y.O p.read c → (closed g T a s κ l c R p p' r).2.sound →
      ∃ v, below T a k (serves g κ l R t (t.hall.proc κ l) c) m = PMF.pure v ∧ Matches T a k κ l c grp s t R p' r v) :
    Follows T a k (.ask κ l c) := by
  refine follows_ask hc.later.later fun s t m grp hr hg hl _ => ⟨id, PMF.map_id _, fun R p' r good e sound v hv => .inr ?_⟩
  rw [under_fixed hc (Oracle.for_fixed ..)] at e
  by_cases o : Offers (s.hall.proc κ l).read c
  · obtain ⟨w, hw, a⟩ := h s t m grp hr hg hl o R p' r good e sound
    rw [id, hw, PMF.mem_support_pure_iff] at hv
    exact hv ▸ a
  · have L := lifts hr hg κ hl
    rw [id, serves_off hc fun o' => o (offers_of L o'), below_pure, PMF.mem_support_pure_iff] at hv
    rw [under_off hc o] at e
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    exact hv ▸ quiet hr hg hl hc good (.inr e1) rfl (fun _ _ => after_same hc _ _ _ (.inl e1) _) (fun _ _ => after_same hc _ _ _ (.inl rfl) _) (e1 ▸ L)

end Refine.Freshet.Whole.Echo
