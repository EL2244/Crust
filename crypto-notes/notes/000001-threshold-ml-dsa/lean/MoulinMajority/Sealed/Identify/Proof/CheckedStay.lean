import MoulinMajority.Sealed.Identify.Proof.CheckedPlan
import MoulinMajority.Sealed.Identify.Proof.BatchShape
/-! # Over ideal channels, each session that has passed stays sound -/
open Moulin Moulin.Proof MoulinMajority.Packed MoulinMajority.Correct
noncomputable section
namespace MoulinMajority.Sealed.Identify.Check
open Classical Finset Shared.Games Common
open Moulin.Proof.Box (Ora X)
open Common.Hop
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {a b : PrepRun G} {κ : PrepResult G} {c : ℕ} {β : Type}

theorem walk_snoc {r r' : Broadcast G} : ∀ (L : List (Broadcast G)) (p : Program Affine β) n u y, walk p n u (L ++ [r]) = some y → y.2.2 ≠ [] →
    ∃ γ, walk p n u (L ++ [r']) = some (y.1, y.2.1, γ)
  | _, .done _, _, _, _, h, _ => by simp only [walk, Option.some.injEq] at h; subst h; exact ⟨_, by simp only [walk]; rfl⟩
  | _, .fail, _, _, _, h, _ => by simp [walk] at h
  | [], .step l k, n, u, y, h, ne => by
    simp only [List.nil_append, walk] at h
    generalize k _ = p at h
    cases p <;> simp only [walk, Option.some.injEq, reduceCtorEq] at h
    subst h; exact (ne rfl).elim
  | x :: L, .step l k, n, u, y, h, ne => by
    simp only [List.cons_append, walk] at h ⊢
    exact walk_snoc L _ _ _ y h ne
theorem trace_left {P : Plan} {d : Transcript G} (h : P.stage d.task d.gots = some (.inr κ)) (hn : d.task.receivers = ∅) : ∀ y ∈ P.trace d, y.2.2 ≠ [] := by
  have hg : d.gots = d.past.reverse.map fun r => (r, r.list) := rfl
  rcases hr : d.past.reverse with _ | ⟨r₁, _ | ⟨r₂, _ | ⟨r₃, rest⟩⟩⟩ <;> rw [hg, hr] at h
  · simp [Plan.stage] at h
  · simp [Plan.stage] at h
  · simp [Plan.stage, hn, Plan.engineStage] at h
  simp only [List.map_cons, Plan.stage, if_pos hn, Plan.engineStage] at h
  split_ifs at h with hs
  rcases e' : reach (P.program (signsOf r₃.sum) (candidateOf d.task r₃)) P.start (squares P r₃) (rest.map fun r => (r, r.list))
    with _ | ⟨⟨out, seen, γ'⟩⟩ | ⟨⟨c, cur, s⟩⟩ <;> rw [e'] at h
  · simp at h
  swap; · simp at h
  obtain ⟨_, _, _, _, _, _, _, eγ, -⟩ := checkStage_inr h
  have hrep : d.reply 3 = r₃ := by simp [Transcript.reply, hr]
  have hw := walk_reach' (P.program (signsOf r₃.sum) (candidateOf d.task r₃)) P.start (squares P r₃) (rest.map fun r => (r, r.list))
  rw [e'] at hw
  simp only [List.map_map, Function.comp_def, List.map_id', Option.bind_some, Sum.getLeft?_inl, Option.map_some] at hw
  intro y hy
  rw [Option.mem_def, Plan.trace] at hy
  split_ifs at hy
  rw [hrep, hr] at hy
  cases hw.symm.trans hy
  simp [eγ]
/-- Soundness passes from one run of a session that has passed to each other. -/
theorem sound_across (hG : G.Ok) (hw : w.Sane Task.plan) (ha : a ∈ w.runs) (hb : b ∈ w.runs) (ka : a.result.isSome) (kb : b.result.isSome)
    (e : a.transcript.sid = b.transcript.sid) (hn : b.transcript.task.receivers = ∅) (h : w.Sound Task.plan a.transcript) : w.Sound Task.plan b.transcript := by
  obtain ⟨κa, hκa⟩ := Option.isSome_iff_exists.1 ka
  obtain ⟨κb, hκb⟩ := Option.isSome_iff_exists.1 kb
  obtain ⟨ca, hca⟩ := List.getElem?_of_mem ha
  obtain ⟨cb, hcb⟩ := List.getElem?_of_mem hb
  have three := (Glob.kept_spec hw.toTidy ha ka).2
  have is : a.transcript.sid.isSome := Transcript.rid_isSome.2 fun z => by simp [z] at three
  have et := Transcript.t_of_rid is e
  obtain ⟨x, hx, -, l₁, u₁, -⟩ := passed G _ w hG (planned G hG) hw b hb κb hκb a.party (et ▸ (hw.runs ca a hca).task.2)
  cases (mate_eq hw.toTidy ha rfl is e).symm.trans hx
  obtain ⟨x, hx, -, l₂, -⟩ := passed G _ w hG (planned G hG) hw a ha κa hκa a.party (hw.runs ca a hca).task.2
  cases (mate_eq hw.toTidy ha rfl is rfl).symm.trans hx
  have hold : w.holds b.transcript = w.holds a.transcript := funext fun j => by simp only [World.holds, World.peerRun, e]
  have long (h0 : b.transcript.task.slots ≠ 0) := Glob.kept_long hG hw.toTidy hb kb h0
  have stage (h0 : b.transcript.task.slots = 0) := (member_done h0).1 (((hw.runs cb b hcb).kept κb).1 hκb)
  generalize a.transcript = d at *
  generalize b.transcript = d' at *
  obtain ⟨t, _ | ⟨r, T⟩⟩ := d
  · simp at three
  obtain ⟨t', _ | ⟨r', T'⟩⟩ := d'
  · rw [l₂] at l₁; simp at l₁
  obtain rfl : t = t' := et
  have len : T.length = T'.length := by rw [l₂] at l₁; simpa using l₁
  obtain rfl : T = T' := by simpa [Transcript.upto, len] using u₁
  have rep (n : ℕ) (lt : n - 1 < T.length) : Transcript.reply ⟨t, r' :: T⟩ n = Transcript.reply ⟨t, r :: T⟩ n := by
    simp only [Transcript.reply, List.reverse_cons]
    rw [List.getD_append _ _ _ _ (by simpa using lt), List.getD_append _ _ _ _ (by simpa using lt)]
  have pts : w.points Task.plan ⟨t, r' :: T⟩ = w.points Task.plan ⟨t, r :: T⟩ := by funext b j; simp only [World.points, hold]
  refine ⟨fun h0 hn => ⟨by rw [pts]; exact (h.1 h0 hn).1, fun y hy => ?_⟩, fun h0 => ?_⟩
  · have four := (Later.stage_length (stage h0)).2 hn
    rw [Transcript.length_gots, List.length_cons] at four
    have ne := trace_left (stage h0) hn y hy
    rw [Option.mem_def, Plan.trace, if_pos (by simp; omega), rep 3 (by omega), List.reverse_cons, List.drop_append_of_le_length (by simp; omega)] at hy
    obtain ⟨γ, hγ⟩ := walk_snoc (r' := r) _ _ _ _ y hy ne
    have := (h.1 h0 hn).2 (y.1, y.2.1, γ) (by
      rw [Option.mem_def, Plan.trace, if_pos (by simp; omega), List.reverse_cons, List.drop_append_of_le_length (by simp; omega)]; exact hγ)
    simpa only [World.dealt, pts] using this
  · have big := long h0
    rw [List.length_cons] at big
    have pk : w.pointsK ⟨t, r' :: T⟩ = w.pointsK ⟨t, r :: T⟩ := by funext b j; simp only [World.pointsK, hold]
    obtain ⟨f, m⟩ := h.2 h0
    rw [pk]
    exact ⟨f, by rw [checked_congr (rep 3 (by omega)) (rep 11 (by omega)), spent_congr (rep 3 (by omega)) (rep 7 (by omega))]; exact m⟩
theorem holder_in {t : Task G} (hn : t.receivers = ∅) {b j} (h : j ∈ t.holders b) : j ∈ t.parties := by
  unfold Task.holders at h
  rw [if_pos hn] at h
  split_ifs at h
  · exact (mem_sort _).1 h
  · cases t
    exacts [(mem_sort _).1 (List.mem_of_mem_take h), (mem_sort _).1 (List.mem_of_mem_take h), (mem_sort _).1 h]
theorem holder_in' {t : Task G} {b j} (h : j ∈ holders t b) : j ∈ t.parties := by
  have := (mem_sort _).1 h
  split_ifs at this
  exacts [Task.keepers_subset _ this, this]
theorem in_core {l : List (Party G)} {n j} (h : j ∈ ((l.filter (· ∉ G.corrupt)).take n).toFinset) : j ∈ l ∧ j ∉ G.corrupt := by
  have := List.mem_filter.1 (List.mem_of_mem_take (List.mem_toFinset.1 h))
  exact ⟨this.1, by simpa using this.2⟩
section
variable {t : Task G} {h h' : Party G → PartyState G} (e : ∀ j ∈ t.parties \ G.corrupt, h' j = h j)
include e
theorem dealt_congr (hn : t.receivers = ∅) (b x) : through G.point (t.core b) (fun j => t.plan.points t j (h' j) b) x = through G.point (t.core b) (fun j => t.plan.points t j (h j) b) x :=
  sum_congr rfl fun j hj => by beta_reduce; rw [e j (mem_sdiff.2 ⟨holder_in hn (in_core hj).1, (in_core hj).2⟩)]
theorem values_congr : values t (fun b j => Packed.points t j (h' j) b) = values t fun b j => Packed.points t j (h j) b := by
  have this (b x) : through G.point (Packed.core t b) (fun j => Packed.points t j (h' j) b) x = through G.point (Packed.core t b) (fun j => Packed.points t j (h j) b) x :=
    sum_congr rfl fun j hj => by beta_reduce; rw [e j (mem_sdiff.2 ⟨holder_in' (in_core hj).1, (in_core hj).2⟩)]
  funext b n; simp only [values, this]
end
theorem packed_congr {d : Transcript G} {h h' : Party G → PartyState G} (e : ∀ j ∈ d.task.parties \ G.corrupt, h' j = h j)
    (u : Packed.Sound d fun b j => Packed.points d.task j (h j) b) : Packed.Sound d fun b j => Packed.points d.task j (h' j) b :=
  ⟨fun b => (u.1 b).imp fun _ v j hj hc => by rw [← v j hj hc]; beta_reduce; rw [e j (mem_sdiff.2 ⟨holder_in' hj, hc⟩)], by rw [values_congr e]; exact u.2⟩
theorem checked_own {d : Transcript G} {h h' : Party G → PartyState G} {x} (hn : d.task.receivers = ∅) (e : ∀ j ∈ d.task.parties \ G.corrupt, h' j = h j)
    (u : CheckedOn d h x) : CheckedOn d h' x := by
  unfold CheckedOn at u ⊢
  dsimp only at u ⊢
  split_ifs at u ⊢
  · simp only [dealt_congr e hn]
    exact ⟨fun b => (u.1 b).imp fun _ v j hj hc => by rw [← v j hj hc, e j (mem_sdiff.2 ⟨holder_in hn hj, hc⟩)], u.2⟩
  · exact ⟨packed_congr e u.1, by rw [values_congr e]; exact u.2⟩
theorem sound_holds {w' : World G} {d : Transcript G} (hn : d.task.receivers = ∅) (e : ∀ j ∈ d.task.parties \ G.corrupt, w'.holds d j = w.holds d j)
    (h : w.Sound Task.plan d) : w'.Sound Task.plan d :=
  ⟨fun h0 hn => ⟨fun b => ((h.1 h0 hn).1 b).imp fun _ v j hj hc => by rw [← v j hj hc, World.points, World.points, e j (mem_sdiff.2 ⟨holder_in hn hj, hc⟩)],
    fun y hy => by
      have := (h.1 h0 hn).2 y hy
      rwa [show w'.dealt Task.plan d = w.dealt Task.plan d from funext fun b => dealt_congr e hn b 0]⟩, fun h0 => packed_congr e (h.2 h0)⟩
def Stays (z : St (later G g)) : Prop := z.1.Sane Task.plan ∧ (z.2.2 = false → ∀ a ∈ z.1.runs, a.result.isSome → a.transcript.task.receivers = ∅ → z.1.Sound Task.plan a.transcript)
theorem stays_steady (hG : G.Ok) : Steady (strict G g) (Stays (g := g)) := fun x z ⟨hz, hs⟩ r hr => by
  have hρ := planned G hG
  have sane := sane_steady hG hρ x z hz r hr
  have grows := grows_step hG hρ hz hr
  obtain ⟨-, lost⟩ := Glob.step_above hr
  have old (e : r.2.2.2 = false) {a : PrepRun G} (ha : a ∈ z.1.runs) (hk : a.result.isSome) (hn : a.transcript.task.receivers = ∅) : r.2.1.Sound Task.plan a.transcript :=
    sound_holds hn (fun j hj => Glob.holds_stay hG hρ hz sane grows ha hk hj) (hs (lost e) a ha hk hn)
  refine ⟨sane, fun e b hb hk hn => ?_⟩
  rcases strict_step hr with h | ⟨e', -⟩ | ⟨c, r', p, a, b₀, κ, I, x', h⟩
  · obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hb
    rcases h.runs c b hc with ⟨a, ha, -, -, h3⟩ | h'
    · cases hc.symm.trans (Glob.kept_stays hz.toTidy grows ha (h3 ▸ hk))
      exact old e (List.mem_of_getElem? ha) hk hn
    · rw [h'.1] at hk; cases hk
  · exact old e (e' ▸ hb) hk hn
  · have hb' := hb
    rw [h.runs] at hb'
    rcases List.mem_or_eq_of_mem_set hb' with hb' | rfl
    · exact old e hb' hk hn
    rcases h.first with h' | h'
    · obtain ⟨a₀, m0, h1, h2⟩ := (hz.passed.2 I).1 (by
        obtain ⟨y, hy, e⟩ := List.lookup_isSome_iff.1 h'.1
        exact List.mem_map.2 ⟨y, hy, (beq_iff_eq.1 e).symm⟩)
      have e' : a₀.transcript.sid = b.transcript.sid := h1.trans h.rid.symm
      obtain ⟨c₀, hc₀⟩ := List.getElem?_of_mem m0
      exact sound_across hG sane (List.mem_of_getElem? (Glob.kept_stays hz.toTidy grows hc₀ h2)) hb h2 hk e' hn
        (old e m0 h2 (by rw [Transcript.t_of_rid (by rw [h1]; rfl) e']; exact hn))
    · exact (h'.2.2.1 e).2
theorem stays_of (hG : G.Ok) {z : St (later G g)} (h : Reached g z) : Stays z :=
  (stays_steady hG).free h ⟨(keeps G _ hG (planned G hG)).1, fun _ => nofun⟩
end MoulinMajority.Sealed.Identify.Check
