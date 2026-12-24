import MoulinHelped.Adaptive.Proof.MoreRedo
import MoulinHelped.Adaptive.Proof.PatchSource
/-! # What the parties of a passed session hold on both sides -/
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
variable {a b : PrepRun G} {κ : PrepResult G} {k no : ℕ} {I : SessionId G} {y : Moved G} {i : Party G} {d : Transcript G}

/-- What the parties hold in the session of d. -/
abbrev held (z : Stand G) (w : World G) (d : Transcript G) : Party G → PartyState G := @World.holds (Bad.of z.fallen) G w d
theorem held_cold (h : z.Tidy) (sub : z.fallen ⊆ P) (fed : redo z.w ω = z.w) (rows : ∀ k a b, a ∈ P ∨ b ∈ P → (ω' k).T a b = (ω k).T a b) :
    held z (redo z.w ω') d = @World.holds (Bad.of P) G (redo (cold P z) ω') d := by
  rw [← frozen_redo h fed rows, frozen_holds sub]
theorem held_own (h : z.Tidy) (hb : b ∈ z.w.runs) (hp : b.transcript.past ≠ []) :
    held z z.w b.transcript b.party = @World.own (Bad.of z.fallen) G z.w b ∧
    held z (redo z.w ω') b.transcript b.party = @World.own (Bad.of z.fallen) G (redo z.w ω') (redoRun z.w ω' b) := by
  letI := Bad.of z.fallen
  obtain ⟨c, hc⟩ := List.getElem?_of_mem hb
  have m := ((h.tidy.runs c b hc).mate hp).1
  simp only [held, World.holds, redo_mate, m, Option.map_some, Option.elim_some, and_self]
theorem held_fixed (pact : Pact g P j Sx ω ω' tot zf nf) (h : z.Tidy) (fed : redo z.w ω = z.w) (hi : i ∈ P) :
    held z (redo z.w ω') d i = held z z.w d i := by
  letI := Bad.of z.fallen
  simp only [held, World.holds, redo_mate]
  rcases e : z.w.peerRun d i with _ | m
  · rfl
  · obtain ⟨mem, seat, -⟩ := mate_spec e
    exact own_fixed pact h fed mem (seat ▸ hi)
theorem redo_holds [Bad] {ϑ : ℕ → Coins G} (hn : (w.tables.map (·.1)).Nodup) (index : w.index d = some k) {m : PrepRun G} (e : w.peerRun d i = some m) :
    (redo w ϑ).holds d i = ⟨fun x => (m.own.1.named x).getD (if x ∈ G.corrupt then 0 else ((ϑ k).T i x, (ϑ k).T x i)), m.own.1.received,
      if i ∈ d.task.rounders ∧ 2 ≤ m.transcript.past.length ∧ d.task.attempts ≠ 0 then nth ((ϑ k).dith i) else m.own.2⟩ := by
  obtain ⟨mem, seat, has, rid⟩ := mate_spec e
  have im : w.index m.transcript = some k := by rw [index_rid rid, index]
  have task := Transcript.t_of_rid has rid
  have own2 : (redoRun w ϑ m).own.2 = if i ∈ d.task.rounders ∧ 2 ≤ m.transcript.past.length ∧ d.task.attempts ≠ 0 then nth ((ϑ k).dith i) else m.own.2 := by
    unfold redoRun
    rw [task, seat]
    split_ifs
    · simp only [im, Option.elim_some]
    · rfl
  rw [World.holds, redo_mate, e, Option.map_some, Option.elim_some, World.own, own2, redoRun_eq]
  simp only [redo_lookup hn im, Option.getD_some, seat]
theorem held_same (h : z.Tidy) (fed : redo z.w ω = z.w) (index : z.w.index d = some k) (e : shorn (ω' k) = shorn (ω k)) :
    held z (redo z.w ω') d = held z z.w d := by
  letI := Bad.of z.fallen
  funext i
  conv_rhs => rw [← fed]
  rcases m : z.w.peerRun d i with _ | m'
  · simp only [held, World.holds, redo_mate, m, Option.map_none, Option.elim_none]
  · rw [held, held, redo_holds h.tidy.tables index m, redo_holds h.tidy.tables index m, (shorn_parts e).1, (shorn_parts e).2.1]

section
variable (fit : G.Fit) (bears : G.Bears P) (h : z.Tidy) (sub : z.fallen ⊆ P) (hf : zf.Tidy) (subf : zf.fallen ⊆ P) (gr : (cold P z).Grows (cold P zf))
  (hb : b ∈ z.w.runs) (kept : b.result = some κ) (index : z.w.index b.transcript = some k)
include h gr hb kept in
theorem passed_later : ∃ a ∈ zf.w.runs, a.result = some κ ∧ a.transcript = b.transcript := by
  letI := Bad.of z.fallen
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
  letI := Bad.of P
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
  obtain ⟨m', hm', seat', task', past, -, named, -⟩ := gr.runs c m hc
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

theorem reply_tail {d d' : Transcript G} (tail : d.past.tail = d'.past.tail) (l' : 4 ≤ d'.past.length) (l : 4 ≤ d.past.length) : d.reply 3 = d'.reply 3 := by
  obtain ⟨t, _ | ⟨r, p⟩⟩ := d
  · simp at l
  obtain ⟨t', _ | ⟨r', p'⟩⟩ := d'
  · simp at l'
  obtain rfl : p = p' := tail
  have : 2 < p.reverse.length := by simp at l ⊢; omega
  simp only [Transcript.reply, List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_left this]
/-- What the patch says of the two sides in a passed session with the transcript d, for the record y and the draws c and c'. -/
structure Side (P : Finset (Party G)) (j : Party G) (X : Scene G) (y : Moved G) (dep mac : Party G → Vals) (c c' : Coins G) (d : Transcript G) (κ : PrepResult G)
    (L R : Party G → PartyState G) : Prop where
  task : X.d.task = d.task
  third : X.d.reply 3 = d.reply 3
  out : X.κ = κ
  due : Patch.Due P j X
  kept : Kept P j X y dep mac c' c
  bent : Patch.Bent P X c' c
  left : ∀ i ∈ d.task.parties \ P, L i = Patch.holds P X.crew X.d c.T c.dith i
  right : ∀ i ∈ d.task.parties \ P, R i = Patch.holds P X.crew X.d c'.T c'.dith i
  fixed : ∀ i ∈ P, R i = L i
  curve : ∃ v : ℕ → OutputShares, ∀ i ∈ d.task.holders \ P, κ.out i (L i) = curve d.task.f v (G.point i)
section
variable (goal : Goal g P j Sx ω ω' tot zf nf lf) (h : z.Tidy) (sub : z.fallen ⊆ P) (fed : redo z.w ω = z.w) (gr : (cold P z).Grows (cold P zf))
  (hb : b ∈ z.w.runs) (kept : b.result = some κ) (index : z.w.index b.transcript = some k)
include goal gr index in
theorem unpatched (hn : ¬ Patched j b.transcript.task) : shorn (ω' k) = shorn (ω k) := by
  by_contra ne
  obtain ⟨a, -, ia, -, p⟩ := goal.pact.passed k ne
  letI := Bad.of P
  have ib : zf.w.index b.transcript = some k := Later.index_grow (w' := cold P zf) gr index
  exact hn (Later.task_of_rid (Later.rid_eq_of_index ia ib) (Later.rid_of_index ia) ▸ p)
include goal h gr hb kept in
theorem record : ∃ no : ℕ, ∃ I ∈ zf.w.committed[no]?, b.transcript.sid = some I.1 := by
  letI := Bad.of zf.fallen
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
    ∃ y ∈ nf.moved[no]?, ∃ X, Side P j X { y with total := tot no } (tot.dep no) (tot.mac no) (ω k) (ω' k) b.transcript κ (held z z.w b.transcript) (held z (redo z.w ω') b.transcript) := by
  letI := Bad.of P
  have hf := goal.inv.sane.toTidy
  have bears : G.Bears P := goal.bears.mono (subset_insert _ _)
  have lt : no < nf.moved.length := goal.inv.fed.length ▸ (List.getElem?_eq_some_iff.1 at').1
  have hy := List.getElem?_eq_getElem lt
  set y := nf.moved[no]
  have ib : zf.w.index b.transcript = some k := Later.index_grow (w' := cold P zf) gr index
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
  subst yk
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
    have hi' : i ∈ b.transcript.task.parties \ P := sdiff_subset_sdiff (Task.holders_subset _) subset_rfl hi
    have e := holds_scene goal.fit bears hf last.subset hf last.subset (World.Grows.refl _) ha' ka' (ta' ▸ ib) (ta' ▸ sid') ω (κ' := κ') (h' := h') (ta' ▸ hi')
    have e' := held_cold (d := a'.transcript) (P := P) hf last.subset goal.inv.fed.redo fun _ _ _ _ => rfl
    rw [goal.inv.fed.redo] at e'
    rw [← hv i hi, eL, L ω i hi', ← e, ← e', ta']
    rw [held, last]
end
end MoulinHelped.Adaptive.More
