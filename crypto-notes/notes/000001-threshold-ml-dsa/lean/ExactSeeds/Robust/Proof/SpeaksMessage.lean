import ExactSeeds.Robust.Proof.SpeaksTiedCore
import ExactSeeds.Robust.Proof.SpeaksWords
/-! The two games send one message, and neither the host of words nor that of masks sees a foul. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
open Shares (Rg Seat Place Product Wire)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st : X.St} {y : X.Party} {L : X.BoxLog} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {z : X.G.Spot} {k : Check} {c : Rg} {q : X.G.Test} {r : Request X.Γ}
  {tr : X.G.H → List X.G.Said} {s : X.G.tallies.State} {τ : X.G.Msg} {d : X.G.Packet}
open RobustTools (room extend)

section Forms
variable (m : X.Mem) (x : X.G.Log) (v : X.G.Sight) (i : X.G.H) (τ : X.G.Msg) (d : X.G.Packet)
/-- The new record, by the position of the attempt. -/
def actRecord (a : ℕ) : X.G.One := (x.forms X.A X.t m v i τ d).2.record (v.seen a).name
/-- The total of an element that is not packed, from the new record. -/
def actTotal {c : Rg} : (e : X.G.Elem c) → e.P
  | .level n k => (x.forms X.A X.t m v i τ d).2.record ((v.folding X.t).seen 0).name (.level v.au c n k)
  | .opened s => (x.forms X.A X.t m v i τ d).2.record ((v.folding X.t).seen 0).name (.opened v.au c s)
  | e => carried v (actRecord m x v i τ d) e 0
variable {v}
theorem act_forms_silent {e : X.G.Elem c} (h : ¬ v.Sends X.t e) : (x.forms X.A X.t m v i τ d).1 c e = 0 := if_neg h
theorem act_forms_packed {b} (h : v.Sends X.t (.packed b : X.G.Elem c)) : (x.forms X.A X.t m v i τ d).1 c (.packed b) =
    if #(x.earlier v) < room v.O (v.zone X.t (.packed b : X.G.Elem c)) X.C then d c (.packed b) else
      extend (X.G.slots c) (v.zone X.t (.packed b : X.G.Elem c)) (carried v (actRecord m x v i τ d) (.packed b)) (X.C ∩ v.O ∪ x.earlier v)
        (fun l => if l ∈ X.C then v.message X.A X.t l (m.store l) c (.packed b) else (x.sent v.g l).getD 0 c (.packed b)) i := if_pos h
theorem act_forms_bare {w} (h : v.Sends X.t (.bare w : X.G.Elem c)) : (x.forms X.A X.t m v i τ d).1 c (.bare w) =
    ∑ b ∈ v.places X.t (.bare w), (X.G.pts c).fill ((X.G.slots c).a (v.home c b)) X.G.plus.1
      (v.factor X.t b (.bare w) * X.G.up c (actRecord m x v i τ d b.1 (.plain c b.2)))
      (fun l => v.message X.A X.t l (m.store l) c (.bare w)) i := if_pos h
theorem act_forms_summed {e : X.G.Elem c} (h : v.Sends X.t e) (k : ¬ IsBare e) (k' : ∀ b, e ≠ .packed b) : (x.forms X.A X.t m v i τ d).1 c e =
    if x.Last v i then actTotal m x v i τ d e - ∑ l ∈ X.C ∩ v.O, v.message X.A X.t l (m.store l) c e -
      ∑ l ∈ x.earlier v, (x.sent v.g l).getD 0 c e else d c e := by
  cases e
  · exact (k' _ rfl).elim
  · exact if_pos h
  · exact (k ⟨_, rfl⟩).elim
  · exact if_pos h
  · exact if_pos h
end Forms

theorem act_frame_off {e : X.G.Elem c} (h : ¬ (v.Sends X.t e ∧ ¬ IsBare e)) : (X.frame v ⟨c, e⟩).P = ∅ := by
  unfold Setup.frame
  rw [if_neg h]
theorem act_frame_packed {b} (h : v.Sends X.t (.packed b : X.G.Elem c)) :
    X.frame v ⟨c, .packed b⟩ = ⟨v.O, .inl (v.zone X.t (.packed b : X.G.Elem c))⟩ := if_pos ⟨h, fun ⟨_, k⟩ => nomatch k⟩
theorem act_frame_summed {e : X.G.Elem c} (h : v.Sends X.t e) (k : ¬ IsBare e) (k' : ∀ b, e ≠ .packed b) :
    X.frame v ⟨c, e⟩ = ⟨v.O, .inr 0⟩ := by
  cases e
  · exact (k' _ rfl).elim
  all_goals exact if_pos ⟨h, k⟩
theorem act_frame_on {e : X.G.Elem c} (h : v.Sends X.t e) (k : ¬ IsBare e) :
    (X.frame v ⟨c, e⟩).P = v.O ∧ (X.frame v ⟨c, e⟩).σ = v.zone X.t e := by
  by_cases k' : ∃ b, e = .packed b
  · obtain ⟨b, rfl⟩ := k'
    rw [act_frame_packed h]
    exact ⟨rfl, rfl⟩
  · rw [act_frame_summed h k fun b q => k' ⟨b, q⟩]
    refine ⟨rfl, ?_⟩
    cases e
    · exact (k' ⟨_, rfl⟩).elim
    all_goals rfl
theorem act_place_holds {e : X.G.Elem c} {w} (h : w ∈ v.places X.t e) : v.Holds X.t w.1 (.plain c w.2) := by
  cases e
  · exact (mem_filter.1 (mem_filter.1 h).1).2.1
  · exact (mem_filter.1 (mem_filter.1 h).1).2.1
  · simp only [Sight.places] at h
    split_ifs at h
    · exact (mem_filter.1 h).2.1
    · exact (notMem_empty _ h).elim
  all_goals exact (notMem_empty _ h).elim
/-- The test that folds in a round lies on the masks of the attempt whose level or Open the round holds. -/
theorem act_lead (g : X.Grown v) (h : v.Holds X.t a z) (w : ∀ c x, z ≠ .plain c x) : (v.folding X.t).seen 0 = v.seen a := by
  rw [folding_eq h w]
  have k := (g.holds_lt h).2.2.2
  unfold Sight.test
  cases e : v.task with
  | run => rfl
  | audit l =>
    rw [(k (au_iff.2 ⟨l, by simp [Sight.key, e]⟩)).1]
    rfl
theorem act_clock {au b k} (h : v.Holds X.t a (.level au c b k)) : ((v.clock X.t).map (·.1)).getD 0 = a := by
  have e := h.2.1
  unfold Sight.level at e
  cases q : v.clock X.t with
  | none => simp [q] at e
  | some w =>
    simp only [q, Option.bind_some] at e
    split_ifs at e
    exact congrArg Prod.fst (Option.some.inj e)

section Ready
variable (R : Ready μ p y L x W i n v)
include R
theorem Ready.words_said : L.1.sent (X.label v) j ≠ none ↔ p.said v.g j := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, l, e, s⟩ := R.tied.stray _ _ h
    have g : v.g = u.g := congrArg Prod.snd e
    exact g ▸ s
  · obtain ⟨w, -, e, -⟩ := R.tied.sent v j R.order.leads h
    simp [e]
theorem Ready.earlier_words {e : X.words.Pos} (h : (X.frame v e).P = v.O) : L.1.earlier (sendCall μ p.m p.st i v) e = x.earlier v := by
  ext l
  simp only [RobustTools.Wording.Log.earlier, Log.earlier, mem_filter, sendCall, h, mem_sdiff, R.words_said, R.said]
theorem Ready.gap_said {e : X.G.Elem c} (k : ¬ IsBare e) : ∀ l ∈ x.earlier v,
    L.1.gap (sendCall μ p.m p.st i v) ⟨c, e⟩ l = (x.sent v.g l).getD 0 c e - X.own μ p.m p.st v l c e := by
  intro l h
  obtain ⟨w, b, e₁, e₂, -, e₃, e₄⟩ := R.tied.sent v l R.order.leads ((R.said _ _).2 (mem_filter.1 h).2)
  simp only [RobustTools.Wording.Log.gap, sendCall, e₁, e₂, e₃, e₄ c e k, Option.map_some, Option.getD_some]
theorem Ready.gap_corrupt (e : X.words.Pos) : ∀ l ∈ X.C, L.1.gap (sendCall μ p.m p.st i v) e l = 0 := by
  intro l h
  have : L.1.sent (X.label v) l = none := by
    by_contra k
    exact (mem_sdiff.1 (R.order.of_said R.order.leads (R.words_said.1 k)).1).2 h
  simp only [RobustTools.Wording.Log.gap, sendCall, this, Option.map_none, Option.getD_none]
theorem Ready.earlier_honest : ∀ l ∈ x.earlier v, l ∈ v.O ∧ l ∉ X.C := fun _ h => mem_sdiff.1 (mem_filter.1 h).1
omit R in
theorem act_own_corrupt {m : X.Mem} (e : X.G.Elem c) : ∀ l ∈ X.C, v.message X.A X.t l (m.store l) c e = X.own μ m st v l c e := by
  intro l h
  rw [Setup.own, own_corrupt X.fits.corrupt h]
variable (h : TrueAt μ p x i v τ) (d : X.G.Packet)
include h
/-- With the last honest message, the new record gives the true total of an element that is not packed. -/
theorem Ready.carried_total {e : X.G.Elem c} (s : v.Sends X.t e) (k' : ∀ b, e ≠ .packed b) (l : x.Last v i) :
    actTotal p.m x v i τ d e = carried v ((X.vals μ p.m p.st).truth v) e 0 := by
  have rec' {a z} (q : v.Holds X.t a z) := R.record_after (d := d) h ((R.whole.1 l).done q)
  cases e
  · exact (k' _ rfl).elim
  · exact sum_congr rfl fun w q => by rw [actRecord, rec' (act_place_holds q)]
  · exact sum_congr rfl fun w q => by rw [actRecord, rec' (act_place_holds q)]
  · obtain ⟨a, q⟩ := s
    simp only [actTotal, carried]
    rw [act_lead R.order.grown q (fun _ _ => nofun), rec' q, act_clock q]
  · obtain ⟨a, q⟩ := s
    simp only [actTotal, carried]
    rw [act_lead R.order.grown q (fun _ _ => nofun), rec' q, q.2.1]
    rfl
theorem Ready.message : boxPacket μ p.m p.st L.1 i v (flat d) = (x.forms X.A X.t p.m v i τ d).1 := by
  funext c e
  have o := R.order
  have mem := mem_sdiff.1 o.mem
  unfold boxPacket
  by_cases s : v.Sends X.t e
  swap
  · rw [act_forms_silent _ _ _ _ _ s]
    split_ifs
    · exact if_neg s
    · exact act_unused _ _ _ _ (act_frame_off fun k => s k.1)
  by_cases k : IsBare e
  · rw [if_pos k]
    obtain ⟨w, rfl⟩ := k
    rw [act_forms_bare _ _ _ _ _ s, bare_point o.grown s]
    refine sum_congr rfl fun b q => ?_
    have en : x.Ends X.t v i b.1 (.plain c b.2) := ⟨.bare w, q, trivial⟩
    rw [actRecord, R.record_after h (R.done en)]
  rw [if_neg k]
  have er := R.earlier_words (act_frame_on s k).1
  by_cases k' : ∃ b, e = .packed b
  · obtain ⟨b, rfl⟩ := k'
    rw [act_forms_packed _ _ _ _ _ s]
    refine act_packed (G := X.words) L.1 (sendCall μ p.m p.st i v) (flat d) ⟨c, .packed b⟩ (fun l => X.own μ p.m p.st v l c (.packed b))
      (fun l => (x.sent v.g l).getD 0 c (.packed b)) mem.1 er R.earlier_honest rfl (R.gap_said k) (act_frame_packed s) (R.gap_corrupt _)
      (fun l => by simp) (fun big t ht => ?_) (fun l q => (if_pos q).trans (act_own_corrupt _ l q)) fun l q => if_neg (R.earlier_honest l q).2
    refine Eq.trans ?_ (packed_terms o.grown o.fits s t ht).symm
    refine sum_congr rfl fun w q => ?_
    rw [actRecord, R.record_after h (R.done_packed (mem_filter.1 q).1 big)]
  · have k' : ∀ b, e ≠ .packed b := fun b q => k' ⟨b, q⟩
    rw [act_forms_summed _ _ _ _ _ s k k']
    refine act_summed (G := X.words) L.1 (sendCall μ p.m p.st i v) (flat d) ⟨c, e⟩ (fun l => X.own μ p.m p.st v l c e)
      (fun l => (x.sent v.g l).getD 0 c e) mem.1 mem.2 er R.earlier_honest rfl (R.gap_said k) (act_frame_summed s k k') X.few o.fits
      (fun q => ne_of_mem_erase (R.earlier_sub q) rfl) ?_ (fun l => by simp)
      (fun l => (R.carried_total h d s k' l).trans (sum_terms o.grown o.fits s k k').symm) (act_own_corrupt e)
    exact ⟨fun q l a b ne => R.last_iff.1 q ▸ mem_erase.2 ⟨ne, mem_sdiff.2 ⟨a, b⟩⟩, fun q l a =>
      (mem_filter.1 (q l (mem_sdiff.1 (mem_of_mem_erase a)).1 (mem_sdiff.1 (mem_of_mem_erase a)).2 (ne_of_mem_erase a))).2⟩
end Ready

theorem Ready.fair_words (R : Ready μ p y L x W i n v) : ¬ L.1.Fouls (sendCall μ p.m p.st i v) := by
  have o := R.order
  rintro (k | k | ⟨l, w, e, k⟩ | ⟨⟨c, e⟩, mem, k⟩)
  · exact (mem_sdiff.1 o.mem).2 k
  · exact o.silent (R.words_said.1 k)
  · have e : L.1.sent (X.label v) l = some w := e
    obtain ⟨w', -, e', -, f, -⟩ := R.tied.sent v l o.leads (R.words_said.1 (by simp [e]))
    obtain rfl : w = w' := Option.some.inj (e.symm.trans e')
    exact k f
  · by_cases s : v.Sends X.t e ∧ ¬ IsBare e
    · have f := act_frame_on s.1 s.2
      have := (zone_card o.fits s.1).2
      simp only [sendCall] at k
      rw [f.1, f.2] at k
      omega
    · simp only [sendCall] at mem
      rw [act_frame_off s] at mem
      exact notMem_empty _ mem
theorem Ready.fair_vault (R : Ready μ p y L x W i n v) (st : X.St) : ¬ (W.note (X.showing ⟨p.m, v, opens x v i⟩ st)).foul := by
  have o := R.order
  have gv := o.grown
  rintro (k | ⟨a, z, s, k | k | ⟨a', ne, e, s'⟩⟩)
  · exact R.tied.fair.2 k
  · obtain ⟨u, b, du, e⟩ := R.tied.vault _ _ k
    have dv : (p.sent i n v).Done v a z := R.done s.1
    have nm := tag_inj o.tidy du.1 o.leads ((Leads.grown du.1).holds_lt du.2.1).1 (gv.holds_lt dv.2.1).1 e
    obtain ⟨rfl, rfl⟩ := o.after'.done_once du.after dv nm
    exact R.not_done s.1 s.2 du
  · exact k (vault_hides p.m _ st gv (holds_of_ends s.1) s.2)
  · have l := (gv.holds_lt (holds_of_ends s.1)).1
    have l' := (gv.holds_lt (holds_of_ends s'.1)).1
    exact ne (Fin.ext (gv.name_inj l' l (tag_inj o.tidy o.leads o.leads l' l e)))
end ExactSeeds.Robust.Proof.Setup
