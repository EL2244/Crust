import MoulinMajority.Sealed.Adaptive.Late.Proof.MoreSwell
/-! # A passed session on both sides, with late names -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.More.Late
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Adaptive.Late
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {ω ω' : ℕ → Coins G} {tot : ℕ → OutputShares}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {a b : PrepRun G} {κ : PrepResult G} {k no : ℕ} {I : SessionId G} {y : Moved G} {i : Party G} {d : Transcript G}

section
variable (fit : G.Fit) (bears : G.Bears P) (h : z.Tidy) (sub : z.fallen ⊆ P) (hf : zf.Tidy) (subf : zf.fallen ⊆ P) (gr : Swells P (cold P z) (cold P zf))
  (hb : b ∈ z.w.runs) (kept : b.result = some κ) (index : z.w.index b.transcript = some k)
include h gr hb kept in
theorem passed_later : ∃ a ∈ zf.w.runs, a.result = some κ ∧ a.transcript = b.transcript := by
  let _ := Bad.of z.fallen
  obtain ⟨c, hc⟩ := List.getElem?_of_mem hb
  have f := h.tidy.runs c b hc
  have idle : b.wait = none := by
    rcases t : b.wait with _ | y
    · rfl
    · obtain ⟨s, e'⟩ := f.wait y t
      cases e'.symm.trans ((f.kept κ).1 kept)
  obtain ⟨a', ha', -, -, -, -, -, -, -, same⟩ := gr.runs c (z.w.freeze z.fallen P b) (by rw [frozen_runs, List.getElem?_map, hc]; rfl)
  rw [same idle, frozen_runs, List.getElem?_map, Option.map_eq_some_iff] at ha'
  obtain ⟨a, ha, e⟩ := ha'
  exact ⟨a, List.mem_of_getElem? ha, (congrArg (·.result) e).trans kept, congrArg (·.transcript) e⟩
include fit bears h sub hf subf gr hb kept index in
/-- What a party outside P holds is read from the last state of the left run. -/
theorem holds_scene (sid : a.transcript.sid = b.transcript.sid) (ϑ : ℕ → Coins G) {κ' h'} (hi : i ∈ b.transcript.task.parties \ P) :
    let X := Later.scene Task.plan (cold P zf) a κ' h'
    @World.holds (Bad.of P) G (redo (cold P z) ϑ) b.transcript i = Patch.holds P X.crew X.d (ϑ k).T (ϑ k).dith i := by
  intro X
  let _ := Bad.of P
  have hw := World.TidyF.frozen sub h.tidy
  have hw' := World.TidyF.frozen subf hf.tidy
  have hi' : i ∈ (z.w.freeze z.fallen P b).transcript.task.honest := Later.honest_old (by rwa [corrupt_of])
  obtain ⟨m, M⟩ := hw.locked (fit.ok bears) (List.mem_map_of_mem hb) (show (z.w.freeze z.fallen P b).result = some κ from kept) hi'
  have mate : (cold P z).peerRun b.transcript i = some m := M.mate
  obtain ⟨mem, seat, some, rid⟩ := mate_spec mate
  obtain ⟨c, hc⟩ := List.getElem?_of_mem mem
  have task : m.transcript.task = b.transcript.task := Transcript.t_of_rid some rid
  have set : Later.Settled m := by
    have l := M.long; have p := M.past
    change 3 ≤ b.transcript.past.length ∧ _ ∧ (b.transcript.task.slots ≠ 0 → 18 ≤ b.transcript.past.length) at l
    change b.transcript.past.length - 1 ≤ _ at p
    unfold Later.Settled; rw [task]
    split_ifs with e
    · omega
    · have := l.2.2 e; omega
  obtain ⟨m', hm', seat', task', past, -, -, firm, -⟩ := gr.runs c m hc
  have named := (firm (.inl set.two)).2
  have r := Later.rid_suffix task' past (Later.past_of_rid some)
  have mate' : (cold P zf).peerRun a.transcript i = Option.some m' :=
    (mate_iff hw'.named).2 ⟨List.mem_of_getElem? hm', seat'.trans seat, r ▸ some, (r.trans rid).trans sid.symm⟩
  have own : X.own i = m'.own := Later.scene_own mate'
  have ta : a.transcript.task = b.transcript.task := (Transcript.t_of_rid (rid ▸ some) sid.symm).symm
  rw [redo_holds hw.tables (show (cold P z).index b.transcript = Option.some k from index) mate]
  simp only [Patch.holds, SessionView.holds, Scene.crew, own, named (Later.past_of_rid some), gr.handed hc hm' set, set.two, true_and]
  congr 1
  show _ = if i ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0 then _ else _
  rw [ta]
  split_ifs with e
  · rfl
  · exact (hw.runs c m hc).early.2.2.1 fun t => e (by rw [task, seat] at t; exact t.2)
end

section
variable (goal : Goal g P j ω ω' tot zf nf lf) (h : z.Tidy) (sub : z.fallen ⊆ P) (fed : redo z.w ω = z.w) (gr : Swells P (cold P z) (cold P zf))
  (hb : b ∈ z.w.runs) (kept : b.result = some κ) (index : z.w.index b.transcript = some k)
include goal gr index in
theorem unpatched (hn : ¬ Patched j b.transcript.task) : ω' k = ω k := by
  by_contra ne
  obtain ⟨a, -, ia, -, p⟩ := goal.pact.passed k ne
  let _ := Bad.of P
  have ib : zf.w.index b.transcript = some k := index_suffix (w := cold P z) (w' := cold P zf) gr.tables index
  exact hn (Later.task_of_rid (Later.rid_eq_of_index ia ib) (Later.rid_of_index ia) ▸ p)
include goal h gr hb kept in
theorem record : ∃ no : ℕ, ∃ I ∈ zf.w.committed[no]?, b.transcript.sid = some I.1 := by
  let _ := Bad.of zf.fallen
  obtain ⟨a, ha, ka, ta⟩ := passed_later h gr hb kept
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
  have hf := goal.inv.sane.toTidy
  have long := (Fallen.kept_long (hf.ok goal.fit) (hf.tidy.runs c a hc) ka).1
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (Later.rid_of_past (d := a.transcript) (List.ne_nil_of_length_pos (by omega)))
  obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 ((hf.tidy.passed.2 I).2 ⟨a, ha, hI, by simp [ka]⟩)
  obtain ⟨no, hno⟩ := List.getElem?_of_mem hJ
  exact ⟨no, J, hno, ta ▸ hI⟩
include goal h sub fed gr hb kept index in
theorem side (hp : Patched j b.transcript.task) {v} (at' : zf.w.committed[no]? = some (I, v)) (sid : b.transcript.sid = some I) :
    ∃ y ∈ nf.moved[no]?, ∃ X, Side P j X y (ω k) (ω' k) b.transcript κ (held z z.w b.transcript) (held z (redo z.w ω') b.transcript) := by
  let _ := Bad.of P
  have hf := goal.inv.sane.toTidy
  have bears : G.Bears P := goal.bears.mono (subset_insert _ _)
  have lt : no < nf.moved.length := goal.inv.fed.length ▸ (List.getElem?_eq_some_iff.1 at').1
  have hy := List.getElem?_eq_getElem lt
  set y := nf.moved[no]
  have ib : zf.w.index b.transcript = some k := index_suffix (w := cold P z) (w' := cold P zf) gr.tables index
  have yk : y.k = k := by
    have := (goal.inv.fed.moved no _ at' y hy).1
    rw [World.index, sid, Option.bind_some, this] at ib
    exact Option.some.inj ib
  have tI : I.1 = b.transcript.task := by
    simp only [Transcript.sid, Option.map_eq_some_iff] at sid
    obtain ⟨_, -, rfl⟩ := sid; rfl
  obtain ⟨a, ha, κ', h', sa, ka, due, kp, bent, -⟩ := goal.pact.kept no _ at' y hy (tI ▸ hp)
  obtain ⟨a', ha', ka', ta'⟩ := passed_later h gr hb kept
  have last := goal.last
  have tf : @World.TidyF G (Bad.of P) Task.plan zf.w := last ▸ hf.tidy
  have sid' : a.transcript.sid = b.transcript.sid := sa.trans sid.symm
  obtain ⟨rfl, task, tail⟩ := tf.same_pass (goal.fit.ok bears) ha' ka' ha ka (ta' ▸ sid')
  rw [ta'] at task tail
  rw [yk] at kp bent
  have L (ϑ) (i) (hi : i ∈ b.transcript.task.parties \ P) := holds_scene goal.fit bears h sub hf last.subset gr hb kept index sid' ϑ (κ' := κ') (h' := h') hi
  have eL : held z z.w b.transcript = World.holds (redo (cold P z) ω) b.transcript := by
    rw [← held_cold h sub fed fun _ _ _ _ => rfl, fed]
  refine ⟨y, hy, _, task, ?_, rfl, due, kp, bent, fun i hi => (congrFun eL i).trans (L ω i hi),
    fun i hi => (congrFun (held_cold h sub fed goal.pact.rows) i).trans (L ω' i hi), fun i hi => held_fixed goal.pact h fed hi, ?_⟩
  · obtain ⟨c', hc'⟩ := List.getElem?_of_mem ha'
    have long := (Fallen.kept_long (goal.fit.ok bears) (tf.runs c' a' hc') ka').2.1 (ta' ▸ hp.2)
    rw [ta'] at long
    exact reply_tail (d := a.transcript) tail long (by have := congrArg List.length tail; simp only [List.length_tail] at this; omega)
  · have sound : @World.Sound (Bad.of P) G Task.plan zf.w a'.transcript := by
      have := goal.inv.clean a' ha' (by simp [ka'])
      rwa [last] at this
    obtain ⟨v, hv⟩ := World.TidyF.outs_curve (goal.fit.ok bears) goal.fit.fitting tf ha' ka' (ta' ▸ hp.2) sound
    rw [ta', corrupt_of] at hv
    refine ⟨v, fun i hi => ?_⟩
    have hi' : i ∈ b.transcript.task.parties \ P := sdiff_subset_sdiff (Task.keepers_subset _) subset_rfl hi
    have e := holds_scene goal.fit bears hf last.subset hf last.subset (Swells.refl _) ha' ka' (ta' ▸ ib) (ta' ▸ sid') ω (κ' := κ') (h' := h') (ta' ▸ hi')
    have e' := held_cold (d := a'.transcript) (P := P) hf last.subset goal.inv.fed.redo fun _ _ _ _ => rfl
    rw [goal.inv.fed.redo] at e'
    rw [← hv i hi, eL, L ω i hi', ← e, ← e', ta']
    rw [held, last]
end
section
variable (goal : Goal g P j ω ω' tot zf nf lf) (h : z.Tidy) (sub : z.fallen ⊆ P) (fed : redo z.w ω = z.w) (gr : Swells P (cold P z) (cold P zf))
  (hb : b ∈ z.w.runs) (kept : b.result = some κ) (index : z.w.index b.transcript = some k)
include goal h sub fed gr hb kept index
theorem sound_twin' (sound : @World.Sound (Bad.of z.fallen) G Task.plan z.w b.transcript) :
    @World.Sound (Bad.of z.fallen) G Task.plan (redo z.w ω') b.transcript := by
  let _ := Bad.of z.fallen
  by_cases hp : Patched j b.transcript.task
  swap
  · exact (World.sound_congr fun i _ => congrFun (held_same h fed index (unpatched goal gr index hp)) i).2 sound
  obtain ⟨no, ⟨I, v⟩, at', sid⟩ := record goal h gr hb kept
  obtain ⟨y, -, X, S⟩ := side goal h sub fed gr hb kept index hp at' sid
  have ok : b.transcript.task.Ok := S.task ▸ S.due.ok
  choose u zero e using S.bends
  refine ⟨fun h0 hn => ?_, fun hk => ?_⟩
  · simp only [if_pos h0] at zero e
    exact soundOn_bend (h.ok goal.fit) ok hn (fun x => zero x 0 (.inl rfl)) (fun x i hi _ => e x i hi) (sound.1 h0 hn)
  · simp only [if_neg hk] at zero e
    exact packed_bend ⟨h.ok goal.fit, ok, hk⟩ zero (fun x i hi _ => e x i hi) (sound.2 hk)
end
section
variable (goal : Goal g P j ω ω' tot zf nf lf) (h : z.Tidy) (sub : z.fallen ⊆ P) (fed : redo z.w ω = z.w) (gr : Swells P (cold P z) (cold P zf))
  (hb : b ∈ z.w.runs) (kept : b.result = some κ) (index : z.w.index b.transcript = some k)
include goal h sub fed gr hb kept index
/-- The calls at the first commit and the record are the same. The list of commits counts by its length alone. -/
theorem opening_eq (cm : List (SessionId G × (Party G → OutputShares))) :
    @Sim.opening G (Bad.of P) (World.frozen { redo z.w ω' with committed := cm } z.fallen P) (redoRun z.w ω' b) κ k (ω' k) =
      @Sim.opening G (Bad.of (insert j P)) (World.frozen { z.w with committed := cm } z.fallen (insert j P)) b κ k (ω k) := by
  let _ := Bad.of z.fallen
  obtain ⟨m, hm⟩ := List.getElem?_of_mem hb
  have ok := (h.tidy.runs m b hm).task.1
  have okE := goal.fit.ok goal.bears
  have okD := goal.fit.ok (goal.bears.mono (subset_insert j P))
  have subE : z.fallen ⊆ insert j P := sub.trans (subset_insert _ _)
  obtain ⟨h₁, hh⟩ := @leads_exists (Bad.of (insert j P)) G _ okE ok
  obtain ⟨h₂, hh'⟩ := @leads_exists (Bad.of P) G _ okD ok
  obtain ⟨h₀, hl⟩ := leads_exists (h.ok goal.fit) ok
  have e₂ : (redoRun z.w ω' b).transcript = b.transcript := by rw [redoRun_eq]
  have told (old : b.transcript.task.receivers = ∅) := (scene_live (h.ok goal.fit) (h.tidy.scene (h.ok goal.fit) hb kept goal.fit.fitting hl) old).1
  refine opening_congr e₂ rfl hh hh' (goal.pact.late k).2.1 (goal.pact.late k).2.2 (fun old => ?_) told fun τ hτ => ?_
  · by_cases pj : Patched j b.transcript.task
    · obtain ⟨no, I, at', sid⟩ := record goal h gr hb kept
      obtain ⟨y, -, X, S⟩ := side goal h sub fed gr hb kept index pj (v := I.2) at' sid
      obtain ⟨v, v', zero, hv⟩ := side_out S
      have hz : Stand.Tidy { z with w := redo z.w ω' } := tidy_redo h rfl rfl
      have k' : (redoRun z.w ω' b).result = some κ := by rw [redoRun_eq]; exact kept
      have r := @World.TidyF.secrets_curve G _ _ ((redo z.w ω').freeze z.fallen P (redoRun z.w ω' b)) _ (Bad.of P) okD (World.TidyF.frozen sub hz.tidy)
        (List.mem_map_of_mem (List.mem_map_of_mem hb)) k' (e₂ ▸ old) v' fun i hi => by
          change i ∈ (redoRun z.w ω' b).transcript.task.signers \ _ at hi
          change κ.out i (@World.holds (Bad.of P) G _ (redoRun z.w ω' b).transcript i) = curve (redoRun z.w ω' b).transcript.task.f _ _
          rw [corrupt_of, e₂] at hi
          rw [e₂, frozen_holds sub]; exact (hv i hi).2
      have l := @World.TidyF.secrets_curve G _ _ (z.w.freeze z.fallen (insert j P) b) _ (Bad.of (insert j P)) okE (World.TidyF.frozen subE h.tidy)
        (List.mem_map_of_mem hb) kept old v fun i hi => by
          rw [corrupt_of] at hi
          exact (congrArg (κ.out i) (congrFun (frozen_holds subE) i)).trans (hv i (sdiff_subset_sdiff subset_rfl (subset_insert _ _) hi)).1
      change _ = curve (redoRun z.w ω' b).transcript.task.f _ _ at r
      rw [e₂] at r
      exact r.trans (zero.trans l.symm)
    · have out : j ∉ b.transcript.task.parties := fun e => pj ⟨home_eq ok e, old⟩
      have same := held_same h fed index (unpatched goal gr index pj)
      rw [secrets_form sub cm (e₂ ▸ old), secrets_form subE cm old, e₂]
      simp only [secretOf, corrupt_of, sdiff_insert_of_notMem out, redo_mate, Option.isSome_map]
      unfold held at same
      rw [same]
  · simp only [holds_form sub, holds_form subE, others_form sub, others_form subE]
    have old : b.transcript.task.receivers = ∅ := by
      generalize b.transcript.task = t at hτ; cases t <;> first | rfl | cases hτ
    by_cases pj : Patched j b.transcript.task
    · obtain ⟨no, I, at', sid⟩ := record goal h gr hb kept
      obtain ⟨y, -, X, S⟩ := side goal h sub fed gr hb kept index pj (v := I.2) at' sid
      exact S.live (leader_iff.1 hh) (leader_iff.1 hh') hτ
    · have out : j ∉ b.transcript.task.parties := fun e => pj ⟨home_eq ok e, old⟩
      have same := held_same h fed index (unpatched goal gr index pj)
      have e := leader_iff.1 hh
      rw [sdiff_insert_of_notMem out] at e
      obtain rfl : h₂ = h₁ := WithTop.coe_inj.1 ((leader_iff.1 hh').symm.trans e)
      unfold held at same
      simp only [same, Patch.firsts, sdiff_insert_of_notMem out, implies_true, and_self]
/-- What is sound on the left is sound on the right. -/
theorem sound_twin (sound : @World.Sound (Bad.of z.fallen) G Task.plan z.w b.transcript) :
    @World.Sound (Bad.of z.fallen) G Task.plan (redo z.w ω') b.transcript :=
  sound_twin' goal h sub fed gr hb kept index sound
/-- The outputs of an entry differ by the gap. -/
theorem entry_eq (sid : b.transcript.sid = some I) (at' : ∃ v, z.w.committed[no]? = some (I, v)) (crew : y.crew = I.1.parties)
    (own : ∀ yf ∈ nf.moved[no]?, yf.own = y.own) (flat : I.1.receivers ≠ ∅ → y.total = 0) : let t := b.transcript.afterCommit.task
    (@World.entryAt (Bad.of z.fallen) G z.w I b κ).out + @Moved.added G (Bad.of (insert j P)) y (ω k) t b.party =
      (@World.entryAt (Bad.of z.fallen) G (redo z.w ω') I (redoRun z.w ω' b) κ).out + @Moved.added G (Bad.of P) y (ω' k) t b.party +
        ((zeroOn P I.1.committee b.party - zeroOn (insert j P) I.1.committee b.party) • (tot no - y.total) + role P j I.1 y.own (ω' k) b.party) := by
  let _ := Bad.of z.fallen
  obtain ⟨m, hm⟩ := List.getElem?_of_mem hb
  have ok := (h.tidy.runs m b hm).task.1
  have tI := sid_task sid
  obtain ⟨v, at'⟩ := at'
  have atf : zf.w.committed[no]? = some (I, v) := by
    obtain ⟨u, e⟩ := gr.passed
    change z.w.committed ++ u = zf.w.committed at e
    rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 at').1, at']
  have hp := Later.past_of_rid (d := b.transcript) (by simp [sid])
  have own' := held_own (ω' := ω') h hb hp
  have e₁ : (redoRun z.w ω' b).party = b.party := by rw [redoRun_eq]
  have e₂ : (redoRun z.w ω' b).transcript = b.transcript := by rw [redoRun_eq]
  simp only [entry_out, e₁, e₂, redo_committed, Transcript.after_t, tI, ← own'.1, ← own'.2] at crew flat ⊢
  by_cases pj : Patched j b.transcript.task
  · obtain ⟨yf, hy, X, S⟩ := side goal h sub fed gr hb kept index pj atf sid
    have keeper := h.tidy.keeper (h.ok goal.fit) hb kept
    rw [pj.2, union_empty] at keeper
    rw [goal.pact.total no yf hy]
    linear_combination (norm := module) S.entry crew (own yf hy) keeper
  · have same := unpatched goal gr index pj
    rw [held_same h fed index same, same, add_assoc _ (@Moved.added G (Bad.of P) _ _ _ _)]
    congr 1
    have lt : no < nf.moved.length := goal.inv.fed.length ▸ (List.getElem?_eq_some_iff.1 atf).1
    have hy := List.getElem?_eq_getElem lt
    by_cases old : b.transcript.task.receivers = ∅
    · have far : G.committee j ≠ b.transcript.task.committee := fun e => pj ⟨e, old⟩
      have out : j ∉ b.transcript.task.parties := fun e => far (home_eq ok e)
      have cut : b.transcript.task.parties \ insert j P = b.transcript.task.parties \ P := sdiff_insert_of_notMem out _
      have nr : role P j b.transcript.task y.own (ω k) b.party = 0 :=
        if_neg fun e => out (mem_sdiff.1 (mem_of_min (leader_iff.1 e.2.2))).1
      rw [added_eq ok old, added_eq ok old, crew, cut, zeroOn_other far, nr, sub_self, zero_smul, add_zero, add_zero]
    · have := (goal.inv.fed.moved no _ atf _ hy).2.2.1 (tI ▸ old)
      rw [added_hand old, added_hand old, goal.pact.total no _ hy, this, flat old, role, if_neg fun e => old e.1]
      simp
end
end MoulinMajority.Adaptive.More.Late
