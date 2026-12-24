import MoulinHelped.Adaptive.Proof.SplitFillHand
/-! # One new party passes the commit point -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift.Fill
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Apart
variable {G : Setup} {g : Oracles} {z z' : Stand G} {c no : ℕ} {I : SessionId G} {i j : Party G}

abbrev blank : Private G := ⟨fun _ => none, 0, ∅⟩
def laid (M : Vals) : OutputShares := Pi.single .keyMask (cut (5912, 2608) M) + Pi.single .tagTest (skip (5912, 2608) M)
/-- Run number c, which is b, passes, and its party gets a run after the commit point. -/
structure Joins (z z' : Stand G) (no c : ℕ) (b b₁ : PrepRun G) (run : OnlineRun G) : Prop where
  falls : z'.falls = z.falls ∧ z'.opened = z.opened
  w : z'.w = { z.w with runs := z.w.runs.set c b₁ }
  same : b₁.party = b.party ∧ b₁.transcript.task = b.transcript.task
  s : z'.s.runs = z.s.runs ++ [run] ∧ z'.s.tags = z.s.tags
  new : run.party = b.party ∧ run.own.1 = no ∧ strip run.own.2 = laid (masks z no b.party)
  mute : ∀ k of x sm, ¬ Sent run k of x sm
theorem masks_eq (T : z.Tidy) (h : (ids z)[no]? = some I) {b : PrepRun G} (hb : b ∈ z.w.runs) (s : b.transcript.sid = some I) :
    masks z no b.party = I.1.plan.points I.1 b.party (@World.own (Bad.of z.fallen) G z.w b) true := by
  let _ := Bad.of z.fallen
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans h)
  have f : (z.w.runs.find? fun x => x.party = b.party ∧ x.transcript.sid = some y.1) = some b := by
    rcases e : z.w.runs.find? fun x => x.party = b.party ∧ x.transcript.sid = some y.1 with _ | x
    · exact absurd (decide_eq_true ⟨rfl, s⟩) (List.find?_eq_none.1 e b hb)
    · have := List.find?_some e
      simp only [decide_eq_true_eq] at this
      exact e.trans <| congrArg some (named_unique T.tidy.named (List.mem_of_find?_eq_some e) hb this.1 (by rw [this.2]; rfl) (this.2.trans s.symm))
  simp only [masks, hy, Option.elim, f]
theorem enter_hand (e : Entry G) (s : State G) {S key ρ} (ht : e.transcript.task = .reshare S key ρ) (hj : e.party ∉ S) :
    wideLaw g e = pure 0 ∧ ∃ run, (enterOf g e s 0).2.runs = s.runs ++ [run] ∧ (enterOf g e s 0).2.tags = s.tags ∧ run.party = e.party ∧
      run.own.1 = e.runNo ∧ strip run.own.2 = laid (e.out .keyMask) ∧ ∀ k of x sm, ¬ Sent run k of x sm := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  obtain rfl : t = .reshare S key ρ := ht
  refine ⟨rfl, _, (enter_form ..).1, rfl, rfl, rfl, ?_, ?_⟩
  · funext x
    have hj : j ∉ S := hj
    show strip (fill (.reshare S key ρ) j _ out + Pi.single .wideMask 0) x = _
    cases x <;> simp [strip, fill, laid, hj]
  · rintro k of x sm ⟨y, hy, e⟩
    obtain rfl := List.mem_singleton.1 hy
    cases e
theorem step_pass (fit : G.Fit) (re : Reach g z) (h : (ids z)[no]? = some I) (hj : j ∈ I.1.receivers \ z.fallen) :
    ∃ c b, I.2.1 j = some (.inl c) ∧ z.w.runs[c]? = some b ∧ b.party = j ∧ b.transcript.sid = some I ∧
      ∀ y ∈ (plays g z (.move (.reply c {} blank))).support, b.wait = none ∧ y.2 = z ∨ ∃ b₁ run, Joins z y.2 no c b b₁ run := by
  let _ := Bad.of z.fallen
  have hz := re.sane fit
  have B := re.book
  have hG := hz.toTidy.ok fit
  have T := hz.tidy
  have mem : I ∈ z.w.committed.map (·.1) := List.mem_of_getElem? h
  obtain ⟨a, ha, sa, kept⟩ := (T.passed.2 I).1 mem
  obtain ⟨κ, kept⟩ := Option.isSome_iff_exists.1 kept
  have ta := sid_task sa
  have hn : a.transcript.task.receivers ≠ ∅ := ta ▸ ne_empty_of_mem (mem_sdiff.1 hj).1
  obtain ⟨b, M⟩ := T.locked hG ha kept (j := j) (Later.honest_new (by rwa [corrupt_of, ← ta]))
  obtain ⟨hb, rfl, s, e⟩ := mate_spec M.mate
  obtain ⟨c, hc, f⟩ := Fallen.fine_of_mem T hb
  have sb := e.trans sa
  have tb := sid_task sb
  refine ⟨c, b, ?_, hc, rfl, sb, fun y hy => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 sb
    exact (if_pos f.task.2).trans (congrArg some (f.nonce r hr).1)
  rcases hw : b.wait with _ | k
  · have : z.w.hears c {} (z.names c blank) = none := by simp [World.hears, hc, Run.take, hw]
    simp only [plays, hc, this] at hy
    exact .inl ⟨rfl, congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 hy)⟩
  obtain ⟨len, hh⟩ := hears_empty fit hz ha kept hn hc (mem_sdiff.1 hj).2 s e (by rw [hw]; rfl) (z.names c blank) (names_spoiled c _)
  have long := sid_long sb
  have sd : (⟨b.transcript.task, {} :: b.transcript.past⟩ : Transcript G).sid = some I := (Later.rid_cons _ long).trans sb
  have dr : z.w.draw ⟨b.transcript.task, {} :: b.transcript.past⟩ = pure z.w := by
    obtain ⟨J, e1, e2⟩ := World.index_isSome_iff.1 (f.mate long).2
    obtain rfl := Option.some.inj (e1.symm.trans sb)
    simp only [World.draw, sd, if_pos e2]
  have di : dithers b = pure b.own.2 := if_neg fun d => by have := d.1; omega
  simp only [plays, hc, hh, dr, di] at hy
  obtain ⟨_, h1, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h1
  obtain ⟨_, h2, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h2
  set b₀ := heard b {} (z.names c blank) b.own.2
  set b₁ : PrepRun G := { b₀ with result := some (handed b.transcript.task) }
  set w₁ : World G := { z.w with runs := z.w.runs.set c b₁ }
  have ps : Apart.passed w₁ I = w₁ := if_pos (lookup_isSome_iff.2 mem)
  have own : w₁.own b₁ = z.w.own b := by
    have h0 := Task.plain_of_new (tb ▸ ta.symm ▸ hn : b.transcript.task.receivers ≠ ∅)
    have s1 : b₁.transcript.sid = b.transcript.sid := sd.trans sb.symm
    simp only [World.own, s1]
    simp only [b₁, b₀, heard, len, Task.receives, h0, if_true, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false]
    rfl
  unfold landed at hy
  simp only [show b₀.transcript.sid = some I from sd, Option.elim] at hy
  erw [ps] at hy
  obtain ⟨S, key, ρ, ht⟩ : ∃ S key ρ, b.transcript.task = .reshare S key ρ := by
    have := tb ▸ ta.symm ▸ hn
    revert this
    cases b.transcript.task <;> simp [Task.receivers]
  have out : b.party ∉ S := fun m => disjoint_left.1 (disjoint_old_new f.task.1) (by rw [ht]; exact m) (tb ▸ (mem_sdiff.1 hj).1)
  obtain ⟨law, run, r1, r2, r3, r4, r5, r6⟩ := enter_hand (g := g) (w₁.entryAt I b₁ (handed b.transcript.task)) z.s (S := S) (key := key) (ρ := ρ)
    (by show b₁.transcript.afterCommit.task = _; rw [Transcript.after_t]; show b.transcript.task.afterCommit = _; rw [ht]; rfl) out
  erw [law] at hy
  obtain ⟨_, h3, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h3
  obtain ⟨v, hv, lk⟩ := lookup_idxOf mem
  have idx : (z.w.committed.map (·.1)).idxOf I = no := by
    obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.1 h
    exact e1 ▸ T.passed.1.idxOf_getElem no l1
  refine .inr ⟨b₁, run, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, ⟨r1, r2⟩, ⟨r3, r4.trans idx, r5.trans (congrArg laid ?_)⟩, r6⟩
  have v0 : v = 0 := B.zero _ (List.mem_of_getElem? hv)
  rw [masks_eq hz.toTidy h hb sb, tb, ← own]
  show (handed b.transcript.task).out b.party (w₁.own b₁) .keyMask + Pi.single (M := fun _ : Output => Vals) .pad _ .keyMask +
    (z.w.committed.lookup I).getD 0 b.party .keyMask = _
  rw [lk, v0, Pi.single_eq_of_ne (by nofun), add_zero]
  exact add_zero _
end MoulinHelped.Adaptive.Rift.Fill
