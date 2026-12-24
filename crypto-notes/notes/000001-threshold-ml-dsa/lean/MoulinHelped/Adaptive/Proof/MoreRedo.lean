import MoulinHelped.Adaptive.Proof.MoreBox
import MoulinHelped.Adaptive.Static.Proof.PostBack
/-! # New streams and dithers in all sessions, and the growth of the state -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {Sx : ℕ → ℕ → Prop} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {a : PrepRun G} {d : Transcript G} {i : Party G} {c k : ℕ}

theorem shorn_parts {c c' : Coins G} (e : shorn c' = shorn c) :
    c'.T = c.T ∧ c'.dith = c.dith ∧ c'.wide = c.wide ∧ c'.π = c.π ∧ c'.u = c.u ∧ c'.R = c.R :=
  ⟨congrArg (·.T) e, congrArg (·.dith) e, congrArg (·.wide) e, congrArg (·.π) e, congrArg (·.u) e, congrArg (·.R) e⟩
@[simp] theorem redo_tags : (redo w ω).tags = w.tags := rfl
@[simp] theorem redo_committed : (redo w ω).committed = w.committed := rfl
theorem redo_runs : (redo w ω).runs = w.runs.map (redoRun w ω) := rfl
theorem redoRun_eq (a : PrepRun G) : redoRun w ω a = { a with own := (a.own.1, (redoRun w ω a).own.2) } := by
  unfold redoRun; split_ifs <;> rfl
@[simp] theorem redoRun_party (a : PrepRun G) : (redoRun w ω a).party = a.party := by rw [redoRun_eq]
@[simp] theorem redoRun_transcript (a : PrepRun G) : (redoRun w ω a).transcript = a.transcript := by rw [redoRun_eq]
@[simp] theorem redoRun_own1 (a : PrepRun G) : (redoRun w ω a).own.1 = a.own.1 := by rw [redoRun_eq]
@[simp] theorem redoRun_log (a : PrepRun G) : (redoRun w ω a).log = a.log := by rw [redoRun_eq]
@[simp] theorem redoRun_wait (a : PrepRun G) : (redoRun w ω a).wait = a.wait := by rw [redoRun_eq]
@[simp] theorem redoRun_result (a : PrepRun G) : (redoRun w ω a).result = a.result := by rw [redoRun_eq]
/-- The run has drawn its dithers. -/
abbrev Dithered (a : PrepRun G) : Prop := a.party ∈ a.transcript.task.rounders ∧ 2 ≤ a.transcript.past.length ∧ a.transcript.task.attempts ≠ 0
theorem redoRun_own2 (a : PrepRun G) : (redoRun w ω a).own.2 =
    if Dithered a then (w.index a.transcript).elim a.own.2 fun k => nth ((ω k).dith a.party) else a.own.2 := by
  unfold redoRun; split_ifs <;> rfl
@[simp] theorem steps_redoRun {ρ : Task G → Plan} (a : PrepRun G) : steps ρ (redoRun w ω a) = steps ρ a := by
  simp only [steps, redoRun_party, redoRun_transcript]
@[simp] theorem redo_length : (redo w ω).runs.length = w.runs.length := by simp [redo_runs]
theorem redo_get (c : ℕ) : (redo w ω).runs[c]? = w.runs[c]?.map (redoRun w ω) := by simp [redo_runs]
@[simp] theorem redo_keys : (redo w ω).tables.map (·.1) = w.tables.map (·.1) := by
  refine List.ext_getElem (by simp [redo]) fun i h h' => ?_
  simp only [redo, List.getElem_map, List.getElem_zipIdx]
@[simp] theorem redo_tables_length : (redo w ω).tables.length = w.tables.length := by simp [redo]
@[simp] theorem redo_index : (redo w ω).index d = w.index d := by simp only [World.index, List.map_reverse, redo_keys]
theorem redo_mate : (redo w ω).peerRun d i = (w.peerRun d i).map (redoRun w ω) := by
  simp only [World.peerRun, redo_runs, List.find?_map]
  congr 2; funext b; simp
/-- The dithers depend on the state through the numbers of sessions alone. -/
theorem redoRun_congr {w' : World G} (e : w'.index a.transcript = w.index a.transcript) : redoRun w' ω a = redoRun w ω a := by
  simp only [redoRun, e]
theorem redoRun_redoRun (a : PrepRun G) : redoRun w ω' (redoRun w ω a) = redoRun w ω' a := by
  rw [redoRun_eq, redoRun_eq (ω := ω') a, redoRun_own2, redoRun_own2 (ω := ω') a]
  simp only [Dithered, redoRun_party, redoRun_transcript, redoRun_own1, redoRun_log, redoRun_wait, redoRun_result, redoRun_own2]
  split_ifs
  · cases w.index a.transcript <;> rfl
  · rfl
theorem redo_redo : redo (redo w ω) ω' = redo w ω' := by
  have e : (redo (redo w ω) ω').runs = (redo w ω').runs := by
    rw [redo_runs, redo_runs, redo_runs, List.map_map]
    exact List.map_congr_left fun a _ => (redoRun_congr redo_index).trans (redoRun_redoRun a)
  have e' : (redo (redo w ω) ω').tables = (redo w ω').tables := by
    refine List.ext_getElem (by simp) fun i h h' => ?_
    simp only [redo, List.getElem_map, List.getElem_zipIdx, List.length_map, List.length_zipIdx]
  show World.mk _ _ _ _ = World.mk _ _ _ _
  congr 1
theorem lookup_anew {K V : Type} [BEq K] [LawfulBEq K] (f : ℕ → V) (l : List (K × V)) (hn : (l.map (·.1)).Nodup) (R : K) :
    (l.zipIdx.map fun y => (y.1.1, f (l.length - 1 - y.2))).lookup R = (MoulinMajority.Check.back l R).map f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e : ((x :: l).zipIdx.map fun y => (y.1.1, f ((x :: l).length - 1 - y.2))) =
        (x.1, f l.length) :: l.zipIdx.map fun y => (y.1.1, f (l.length - 1 - y.2)) := by
      refine List.ext_getElem (by simp) fun i h h' => ?_
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_cons_succ, List.length_cons, zero_add]
        congr 2; omega
    rw [List.map_cons, List.nodup_cons] at hn
    rw [e, MoulinMajority.Check.back_cons, List.lookup_cons]
    by_cases q : x.1 = R
    · rw [MoulinMajority.Check.back_none.2 (q ▸ hn.1)]; simp [q]
    · have q' : (R == x.1) = false := by simpa using fun t => q t.symm
      simp [q, q', ih hn.2]
theorem redo_lookup (hn : (w.tables.map (·.1)).Nodup) (h : w.index d = some k) : d.sid.bind ((redo w ω).tables.lookup ·) = some (ω k).T := by
  unfold World.index at h
  cases e : d.sid with
  | none => rw [e] at h; cases h
  | some I =>
    rw [e] at h
    exact (lookup_anew (fun k => (ω k).T) w.tables hn I).trans (congrArg (Option.map _) h)
theorem redo_apart : (redo w ω).KeysDiffer a i ↔ w.KeysDiffer a i := by
  simp only [World.KeysDiffer, redo_mate, Option.mem_def, Option.map_eq_some_iff]
  refine or_congr_right ⟨fun ⟨_, ⟨b, e, rfl⟩, t⟩ => ⟨b, e, by simpa using t⟩, fun ⟨b, e, t⟩ => ⟨_, ⟨b, e, rfl⟩, by simpa using t⟩⟩
theorem redo_apart' : (redo w ω).KeysDiffer (redoRun w ω a) i ↔ w.KeysDiffer a i := by
  rw [redo_apart]; simp only [World.KeysDiffer, redoRun_own1, redoRun_transcript, redoRun_party]
/-- A state that holds its draws keeps each run. -/
theorem redoRun_fed (fed : redo w ω = w) (ha : a ∈ w.runs) : redoRun w ω a = a := by
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
  have := redo_get (w := w) (ω := ω) c
  rw [fed, hc] at this
  exact (Option.some.inj this).symm
section
variable [Bad] {ρ : Task G → Plan}
theorem own_redo (hn : (w.tables.map (·.1)).Nodup) (h : w.index a.transcript = some k) : (redo w ω).own (redoRun w ω a) =
    ⟨fun i => (a.own.1.named i).getD (if i ∈ G.corrupt then 0 else ((ω k).T a.party i, (ω k).T i a.party)), a.own.1.received,
      if Dithered a then nth ((ω k).dith a.party) else a.own.2⟩ := by
  simp only [World.own, redoRun_transcript, redoRun_own1, redoRun_party, redo_lookup hn h, redoRun_own2, h, Option.getD_some, Option.elim]
theorem own_redo_new (h : a.transcript.past = []) : (redo w ω).own (redoRun w ω a) = w.own a := by
  have : a.transcript.sid = none := by simp [Transcript.sid, h]
  have nd : ¬ Dithered a := fun d => by have := d.2.1; simp [h] at this
  simp only [World.own, redoRun_transcript, redoRun_own1, redoRun_party, this, redoRun_own2, if_neg nd, Option.bind_none]
theorem fine_redo (hf : w.FineF ρ c a) : (redo w ω).FineF ρ c (redoRun w ω a) := by
  obtain ⟨task, gone, nonce, mate, sent, wait, kept, length, tested, early⟩ := hf
  refine ⟨by simpa using task, by simpa using gone, by simpa using nonce, fun h => ?_, by simpa using sent, by simpa using wait,
    by simpa using kept, by simpa using length, fun n r y hr hy => ?_, ?_⟩
  · obtain ⟨m, i⟩ := mate (by simpa using h)
    exact ⟨by simp [redo_mate, m], by simpa using i⟩
  · obtain ⟨t1, t2⟩ := tested n r y (by simpa using hr) (by simpa using hy)
    exact ⟨by simpa using t1, fun j hj => by simpa [redo_apart'] using t2 j (by simpa using hj)⟩
  · obtain ⟨e1, e2, e3, e4⟩ := early
    refine ⟨by simpa using e1, by simpa using e2, fun h => ?_, by simpa using e4⟩
    simp only [redoRun_transcript, redoRun_party] at h
    rw [redoRun_own2, if_neg fun d : Dithered a => h ⟨d.2.1, d.1, d.2.2⟩]
    exact e3 h
theorem tidyF_redo (hw : w.TidyF ρ) : (redo w ω).TidyF ρ := by
  obtain ⟨runs, count, tables, drawn, tags, passed⟩ := hw
  refine ⟨fun c a' h => ?_, ?_, by simpa using tables, fun I hI => ?_, fun τ => ?_, ?_⟩
  · rw [redo_get, Option.map_eq_some_iff] at h
    obtain ⟨a, h, rfl⟩ := h
    exact fine_redo (runs c a h)
  · simp only [redo_runs, List.countP_map, List.length_map, redo_tables_length]
    exact ⟨count.1, by simpa [Function.comp_def] using count.2⟩
  · obtain ⟨a, ha, e⟩ := drawn I (by rwa [redo_keys] at hI)
    exact ⟨_, List.mem_map_of_mem ha, by simpa using e⟩
  · simp only [redo_tags, redo_runs, List.mem_map]
    rw [tags τ]
    exact ⟨fun ⟨a, h, e⟩ => ⟨_, ⟨a, h, rfl⟩, by simpa using e⟩, fun ⟨_, ⟨a, h, rfl⟩, e⟩ => ⟨a, h, by simpa using e⟩⟩
  · refine ⟨by simpa using passed.1, fun I => (passed.2 I).trans ?_⟩
    simp only [redo_runs, List.mem_map]
    exact ⟨fun ⟨a, h, e⟩ => ⟨_, ⟨a, h, rfl⟩, by simpa using e⟩, fun ⟨_, ⟨a, h, rfl⟩, e⟩ => ⟨a, h, by simpa using e⟩⟩
/-- A run that has had a reply has the number of a session. -/
theorem index_of (hw : w.TidyF ρ) (ha : a ∈ w.runs) (hp : a.transcript.past ≠ []) : ∃ k, w.index a.transcript = some k :=
  let ⟨c, hc⟩ := List.getElem?_of_mem ha; Option.isSome_iff_exists.1 ((hw.runs c a hc).mate hp).2
end
/-- New draws keep the invariant. -/
theorem tidy_redo (h : z.Tidy) (e : z'.falls = z.falls) (e' : z'.w = redo z.w ω') : z'.Tidy := by
  have f : z'.fallen = z.fallen := congrArg List.toFinset e
  refine ⟨e ▸ h.nodup, f ▸ h.bears, ?_, fun a' ha' hc => ?_⟩
  · rw [f, e']; exact @tidyF_redo G _ _ (Bad.of z.fallen) _ h.tidy
  · rw [e', redo_runs] at ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    rw [f, redoRun_party] at hc
    simpa using h.idle a ha hc
/-- A stream with a party of P is the same on both sides. -/
theorem streams_fixed (h : z.Tidy) (fed : redo z.w ω = z.w) (rows : ∀ k a b, a ∈ P ∨ b ∈ P → (ω' k).T a b = (ω k).T a b) (ha : a ∈ z.w.runs)
    (hi : i ∈ P ∨ a.party ∈ P) :
    (@World.own (Bad.of z.fallen) G (redo z.w ω') (redoRun z.w ω' a)).streams i = (@World.own (Bad.of z.fallen) G z.w a).streams i := by
  let _ := Bad.of z.fallen
  by_cases hp : a.transcript.past = []
  · rw [own_redo_new hp]
  obtain ⟨k, hk⟩ := index_of h.tidy ha hp
  have e := own_redo (ω := ω) h.tidy.tables hk
  rw [fed, redoRun_fed fed ha] at e
  rw [own_redo h.tidy.tables hk, e]
  simp only [rows k _ _ hi.symm, rows k _ _ hi]
/-- Where the rows of P stay, naming them and changing the draws commute. -/
theorem frozen_redo (h : z.Tidy) (fed : redo z.w ω = z.w) (rows : ∀ k a b, a ∈ P ∨ b ∈ P → (ω' k).T a b = (ω k).T a b) :
    (redo z.w ω').frozen z.fallen P = redo (cold P z) ω' := by
  have e : ((redo z.w ω').frozen z.fallen P).runs = (redo (cold P z) ω').runs := by
    rw [frozen_runs, redo_runs, redo_runs, frozen_runs, List.map_map, List.map_map]
    refine List.map_congr_left fun a ha => ?_
    simp only [Function.comp]
    rw [redoRun_eq (z.w.freeze z.fallen P a), redoRun_own2]
    simp only [World.freeze, redoRun_transcript, redoRun_party, redoRun_own1, redoRun_log, redoRun_wait, redoRun_result, redoRun_own2]
    congr 3
    funext i
    exact if_ctx_congr Iff.rfl (fun q => congrArg some (streams_fixed h fed rows ha q.2)) fun _ => rfl
  show World.mk _ _ _ _ = World.mk _ _ _ _
  congr 1
theorem sid_of_suffix {b : PrepRun G} (e : b.transcript.task = a.transcript.task) (s : a.transcript.past <:+ b.transcript.past)
    (hp : a.transcript.past ≠ []) : b.transcript.sid = a.transcript.sid := by
  obtain ⟨l, e'⟩ := s
  simp only [Transcript.sid, ← e', e, List.getLast?_append_of_ne_nil _ hp]
theorem mem_keys_of_index {I : SessionId G} (sid : d.sid = some I) (h : w.index d = some k) : I ∈ w.tables.map (·.1) := by
  by_contra e
  rw [World.index, sid, Option.bind_some] at h
  cases h.symm.trans (MoulinMajority.Check.back_none.2 e)
theorem sid_of_index {d' : Transcript G} (h : w.index d = some k) (h' : w.index d' = some k) : d'.sid = d.sid := by
  unfold World.index at h h'
  obtain ⟨I, e, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨I', e', h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain ⟨_, q, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  obtain ⟨_, q', -⟩ := List.findIdx?_eq_some_iff_getElem.1 h'
  rw [e, e', ← beq_iff_eq.1 q, ← beq_iff_eq.1 q']
/-- Growth stays when the streams of P are named. -/
theorem grows_frozen {w' : World G} {ρ : Task G → Plan} (hw : @World.TidyF G (Bad.of F) ρ w) (hn : (w'.tables.map (·.1)).Nodup) (gr : w.Grows w') :
    (w.frozen F P).Grows (w'.frozen F P) := by
  let _ := Bad.of F
  obtain ⟨tb, tg, ps, rn, hd⟩ := gr
  refine ⟨tb, tg, ps, fun c a h => ?_, fun c a b ha hb => ?_⟩
  swap
  · rw [frozen_runs, List.getElem?_map, Option.map_eq_some_iff] at ha hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    exact hd c a b ha hb
  rw [frozen_runs, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨a, h, rfl⟩ := h
  obtain ⟨b, hb, s1, s2, s3, s4, s5, s6, s7, s8⟩ := rn c a h
  have named (hp : a.transcript.past ≠ []) : (w'.freeze F P b).own.1.named = (w.freeze F P a).own.1.named := by
    have hp' : b.transcript.past ≠ [] := fun e => hp (List.eq_nil_of_suffix_nil (e ▸ s3))
    obtain ⟨k, hk⟩ := index_of hw (List.mem_of_getElem? h) hp
    obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 hp)
    funext i
    simp only [World.freeze, World.own, s1, s5 hp, sid_of_suffix s2 s3 hp, hI, Option.bind_some,
      post_lookup_suffix hn tb (mem_keys_of_index hI hk), hp, hp', ne_eq, not_false_eq_true]
  refine ⟨w'.freeze F P b, by rw [frozen_runs, List.getElem?_map, hb]; rfl, s1, s2, s3, s4, named, s6, s7, fun e => ?_⟩
  obtain rfl := s8 e
  by_cases hp : b.transcript.past = []
  · simp only [World.freeze, hp, ne_eq, not_true_eq_false, false_and, if_false]
  · have := named hp
    simp only [World.freeze] at this ⊢
    rw [this]
theorem grows_step (_fit : G.Fit) (h : z.Tidy) (_sub : z.fallen ⊆ P) (st : z.Steps z₁) : (cold P z).Grows (cold P z₁) := by
  have f : z₁.fallen = z.fallen := congrArg List.toFinset st.1
  have := @World.TidyF.tables G (Bad.of _) _ _ (h.step st).tidy
  simp only [cold, f]
  exact grows_frozen h.tidy this (h.grows st)
theorem grows_fall (_h : z.Tidy) (_sub : z.fallen ⊆ P) (hi : i ∈ P) : (cold P z).Grows (cold P (z.without i)) := by
  refine ⟨List.suffix_refl _, List.suffix_refl _, List.prefix_refl _, fun c a h => ?_, fun c a b ha hb => ?_⟩
  swap
  · rw [frozen_runs, List.getElem?_map, Option.map_eq_some_iff] at ha hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    rw [without_runs, List.getElem?_map, ha] at hb
    cases hb
    exact fun _ _ _ _ _ => rfl
  rw [frozen_runs, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨a, h, rfl⟩ := h
  have e := freeze_leave (z := z) (a := a) hi
  refine ⟨(z.without i).w.freeze (z.without i).fallen P (z.leave i a), by rw [frozen_runs, List.getElem?_map, without_runs, List.getElem?_map, h]; rfl, rfl, rfl, List.suffix_refl _, List.suffix_refl _,
    fun _ => by rw [e], fun _ => ⟨fun _ => rfl, rfl⟩, fun _ => rfl, fun q => ?_⟩
  have q' : (z.leave i a).wait = a.wait := by
    show (if a.party = i then none else a.wait) = a.wait
    split_ifs
    · exact q.symm
    · rfl
  show Run.mk _ _ _ _ _ _ = Run.mk _ _ _ _ _ _
  congr 1
/-- What explains a later state explains an earlier one. -/
theorem seen_redo_back [Bad] {ρ : Task G → Plan} {w' : World G} (hG : G.Ok) (hw : w.TidyF ρ) (hn : (w'.tables.map (·.1)).Nodup) (gr : w.Grows w')
    (h : (redo w' ω).Seen) : (redo w ω).Seen := by
  intro a' ha' y hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
  rw [redoRun_log] at hy
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨b, hb, s1, s2, s3, s4, s5, s6, s7, s8⟩ := gr.runs c a hc
  rw [h (redoRun w' ω b) (List.mem_map_of_mem (List.mem_of_getElem? hb)) y (by rw [redoRun_log]; exact s4.subset hy)]
  obtain ⟨n, hn'⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.2 hy)
  have lp := (Fallen.log_flight hw hc hn').1
  rcases Nat.eq_zero_or_pos n with n0 | n1
  · subst n0
    exact Fallen.body_sight hG hw hc hn' (fun h => absurd h (by omega)) (fun h => absurd h (by omega)) fun _ d x hx => absurd hx (by simp)
  have hp : a.transcript.past ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨k, hk⟩ := index_of hw ha hp
  have hk' : w'.index b.transcript = some k := (index_rid (sid_of_suffix s2 s3 hp)).trans (index_suffix gr.tables hk)
  rw [own_redo hn hk', own_redo hw.tables hk]
  refine Fallen.body_sight hG hw hc hn' (fun _ => ?_) (fun n2 => ⟨?_, fun h0 => (s6 (by omega)).1 h0⟩) fun h0 d x hx => ?_
  · simp only [s1, s5 hp]
  · have two : 2 ≤ a.transcript.past.length := by omega
    simp only [Dithered, s1, s2, two, two.trans s3.length_le, (s6 two).2]
  · exact gr.held c a b hc hb h0 d _ x (.inl (hx.trans_le (Packed.place_le_of (by omega))))
/-- The right draws explain each earlier state. -/
theorem seen_back (goal : Goal g P j Sx ω ω' tot zf nf lf) (h : z.Tidy) (sub : z.fallen ⊆ P) (fed : redo z.w ω = z.w) (gr : (cold P z).Grows (cold P zf)) :
    @World.Seen (Bad.of z.fallen) G (redo z.w ω') := by
  have e := @seen_redo_back G ω' _ (Bad.of P) _ (cold P zf) (goal.fit.ok (goal.bears.mono (subset_insert _ _))) (World.TidyF.frozen sub h.tidy)
    (@World.TidyF.tables G (Bad.of _) _ zf.w goal.inv.sane.tidy) gr goal.pact.seen
  rw [← frozen_redo h fed goal.pact.rows] at e
  intro a ha y hy
  rw [← frozen_own sub]
  exact e _ (List.mem_map_of_mem ha) y hy
/-- A party of P holds the same on both sides. -/
theorem own_fixed (pact : Pact g P j Sx ω ω' tot zf nf) (h : z.Tidy) (fed : redo z.w ω = z.w) (ha : a ∈ z.w.runs) (hp : a.party ∈ P) :
    @World.own (Bad.of z.fallen) G (redo z.w ω') (redoRun z.w ω' a) = @World.own (Bad.of z.fallen) G z.w a := by
  let _ := Bad.of z.fallen
  by_cases hq : a.transcript.past = []
  · exact own_redo_new hq
  obtain ⟨k, hk⟩ := index_of h.tidy ha hq
  have e := own_redo (ω := ω) h.tidy.tables hk
  rw [fed, redoRun_fed fed ha] at e
  rw [own_redo h.tidy.tables hk, e]
  simp only [pact.rows k _ _ (.inl hp), fun i => pact.rows k i _ (.inr hp), (pact.own k _ hp).1]
/-- A run that has ended before its commit echo holds the same on both sides. -/
theorem own_ended (goal : Goal g P j Sx ω ω' tot zf nf lf) (h : z.Tidy) (_sub : z.fallen ⊆ P) (fed : redo z.w ω = z.w) (gr : (cold P z).Grows (cold P zf))
    (ha : a ∈ z.w.runs) (idle : a.wait = none) (early : ¬ a.Locked) :
    @World.own (Bad.of z.fallen) G (redo z.w ω') (redoRun z.w ω' a) = @World.own (Bad.of z.fallen) G z.w a := by
  by_cases hp : a.party ∈ P
  · exact own_fixed goal.pact h fed ha hp
  by_cases hq : a.transcript.past = []
  · exact @own_redo_new G _ _ _ (Bad.of z.fallen) hq
  obtain ⟨k, hk⟩ := @index_of G _ _ (Bad.of z.fallen) _ h.tidy ha hq
  by_cases same : shorn (ω' k) = shorn (ω k)
  · let _ := Bad.of z.fallen
    have e := own_redo (ω := ω) h.tidy.tables hk
    rw [fed, redoRun_fed fed ha] at e
    rw [own_redo h.tidy.tables hk, e, (shorn_parts same).1, (shorn_parts same).2.1]
  obtain ⟨a₀, h₀, i₀, r₀, -⟩ := goal.pact.passed k same
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 r₀
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
  obtain ⟨b, hb, -, -, -, -, -, -, -, s8⟩ := gr.runs c (z.w.freeze z.fallen P a) (by rw [frozen_runs, List.getElem?_map, hc]; rfl)
  obtain rfl := s8 idle
  let _ := Bad.of P
  have m := Fallen.mate_under (goal.fit.ok (goal.bears.mono (subset_insert _ _))) (World.TidyF.frozen goal.inv.sub goal.inv.sane.tidy)
    (a := zf.w.freeze zf.fallen P a₀) (List.mem_map_of_mem h₀) hκ (List.mem_of_getElem? hb) (by rwa [corrupt_of])
    (Transcript.rid_isSome.2 hq) (sid_of_index (w := zf.w) i₀ (index_suffix (w := cold P z) (w' := cold P zf) gr.tables hk))
  exact absurd m.2.locked early
end MoulinHelped.Adaptive.More
