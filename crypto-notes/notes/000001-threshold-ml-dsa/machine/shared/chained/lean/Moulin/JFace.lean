import Moulin.JFaceC
import Moulin.JFaceE
/-! Invariants of a process, and its face. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {U : Setup} {o : Ops} {P : SP}
theorem stuck_call (hI : SInv U P) (h : Stuck P) (e : Entry) (inp msg : Bytes) : call o U P e inp msg = still P := by
  unfold call
  dsimp only
  split
  · rfl
  next hd =>
  obtain ⟨hc, ht⟩ := h.resolve_left hd
  cases hr : P.rid with
  | none => rw [(hI.fresh hr).1] at ht; cases ht
  | some rid =>
    cases e <;> dsimp only <;> try rfl
    case step => unfold stepPlan; simp only [hr, hc, ht, true_or, if_true]; rfl
    case begin => rw [hc]
    case phase => rw [hc]
    case free => rw [(hI.idle fun ⟨_, a, _⟩ => by rw [hc] at a; cases a).2]; rfl
    case close => rw [hc]; dsimp only; split; exact if_pos fun z => z.2.1 ht; rfl
    case handed => split; exact if_pos fun z => z.2.2.1 ht; rfl
/-- A call on a living process changes nothing, ends it, or gives its public successor. -/
theorem three (hI : SInv U P) (hS : ¬ Stuck P) (e : Entry) (inp msg : Bytes) :
    next o U (pub P) e inp msg = none ∧ call o U P e inp msg = Spec.still P ∨ ∃ x, next o U (pub P) e inp msg = some x ∧
      Nx U (pub P) inp msg e x ∧ (Dies P (call o U P e inp msg) ∨ Goes U P e (call o U P e inp msg) x) := by
  have h := call_cases (o := o) hI hS e inp msg
  cases c : next o U (pub P) e inp msg with
  | none => rw [c] at h; exact .inl ⟨rfl, h⟩
  | some x => rw [c] at h; exact .inr ⟨x, rfl, next_cases (pinv hI) c, h⟩
theorem Dies.stuck {r : Res} (d : Dies P r) : Stuck r.2.1 := by
  rcases d.2.2 with e | ⟨t, e, a, -, b, -⟩ <;> rw [e]
  · exact .inl rfl
  · exact .inr ⟨a, b⟩
theorem goes_keeps {e inp msg r x} (hI : SInv U P) (n : Nx U (pub P) inp msg e x) (g : Goes U P e r x) :
    (r.2.1.p = P.p ∧ r.2.1.hd = P.hd ∧ r.2.1.name = P.name ∧ r.2.1.i = P.i ∧ r.2.1.nonce = P.nonce ∧ r.2.1.cts.map (·.1) = P.cts.map (·.1)) ∧
      r.2.1.rid.isSome ∧ (e ≠ .first → r.2.1.rid = P.rid) ∧ (P.rid.isSome → e ≠ .first) ∧ (P.cs.isSome → r.2.1.cs.isSome) := by
  have k := n.keeps (pinv hI)
  rw [← g.pub] at k
  exact ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1⟩
theorem sinv_call (hI : SInv U P) (e : Entry) (inp msg : Bytes) : SInv U (call o U P e inp msg).2.1 := by
  by_cases hS : Stuck P
  · rw [stuck_call hI hS]; exact hI
  rcases three (o := o) hI hS e inp msg with ⟨-, h⟩ | ⟨x, -, n, d | g⟩
  · rw [h]; exact hI
  · rcases d.2.2 with h | ⟨t, h, a, b, -, c1, c2⟩ <;> rw [h]
    · exact ⟨hI.ok, hI.me, hI.keyed, hI.task, hI.fresh, hI.run, hI.seeds, hI.post, hI.idle, hI.spent, hI.sums⟩
    · exact ⟨hI.ok, hI.me, hI.keyed, hI.task, fun z => (by rw [show P.rid = none from z] at b; cases b),
        fun z => (by dsimp only; rw [c1, c2]; exact hI.run z), hI.seeds, hI.post, hI.idle, hI.spent, hI.sums⟩
  · obtain ⟨⟨h1, h2, h3, h4, -, h5⟩, hr, -⟩ := goes_keeps hI n g
    have p := n.pinv (pinv hI)
    rw [← g.pub] at p
    have j := g.join; have s := g.seeds; have u := g.sums
    generalize (call o U P e inp msg).2.1 = Q at *
    exact ⟨by rw [h2]; exact hI.ok, by rw [h1, h2, h4]; exact hI.me, by rw [h2, h4, h5]; exact hI.keyed, by rw [h2, h3]; exact hI.task,
      fun z => (by rw [z] at hr; cases hr),
      fun a => ⟨by rw [h4]; exact j, fun b => by have := p.run a b; simpa only [pub, List.length_map] using this⟩,
      fun _ => by rw [h2, h4]; exact s, p.post, fun a => ⟨(p.idle a).1, List.map_eq_nil_iff.1 (p.idle a).2⟩,
      fun φ m => p.spent (blankPh φ) (List.mem_map_of_mem m), u⟩
/-- What no call changes. -/
theorem call_keeps (hI : SInv U P) (e : Entry) (inp msg : Bytes) : let Q := (call o U P e inp msg).2.1
    Q.p = P.p ∧ Q.hd = P.hd ∧ Q.name = P.name ∧ Q.i = P.i ∧ Q.nonce = P.nonce ∧ (P.rid.isSome → Q.rid = P.rid) ∧ (P.cs.isSome → Q.cs.isSome) ∧
      (e ≠ .first → Q.rid = P.rid) ∧ (e = .first → Q.rid = none → Q.dead = true) := by
  dsimp only
  by_cases hS : Stuck P
  · rw [stuck_call hI hS]
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, id, fun _ => rfl, fun _ z => hS.resolve_right fun a => ?_⟩
    rw [(hI.fresh z).1] at a; cases a.2
  rcases three (o := o) hI hS e inp msg with ⟨c, h⟩ | ⟨x, -, n, d | g⟩
  · rw [h]
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, id, fun _ => rfl, fun a z => ?_⟩
    subst a
    unfold next at c
    dsimp only at c
    rw [if_neg (by rw [show (pub P).rid = none from z]; decide)] at c
    cases c
  · rcases d.2.2 with h | ⟨t, h, -, b, -⟩ <;> rw [h]
    · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, id, fun _ => rfl, fun _ _ => rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, id, fun _ => rfl, fun _ z => by rw [show P.rid = none from z] at b; cases b⟩
  · obtain ⟨⟨h1, h2, h3, h4, h5, -⟩, hr, a, b, c⟩ := goes_keeps hI n g
    exact ⟨h1, h2, h3, h4, h5, fun z => a (b z), c, a, fun _ z => by rw [z] at hr; cases hr⟩

theorem plan_face (π : Pub) : stepPlan U π.face.sp = stepPlan U π.sp := by
  obtain ⟨p, hd, i, name, nonce, keyed, rid, rc, th, round, tr, cs, key, st, un, ph, wh⟩ := π
  unfold stepPlan
  cases rid <;> cases cs <;> simp only [Pub.face, Face.sp, Pub.sp, RunSt.init, List.length_map, List.length_replicate, Option.isSome,
    Option.map, if_true, Bool.false_eq_true, if_false] <;> rfl
theorem cmds_next {π : Pub} (hI : PInv U π) (p : Party) (n : Nat) {e : Entry} (h : e = .step ∨ e = .phase ∨ e = .free) (inp msg : Bytes) :
    cmds U π.face p n e inp msg = [] ↔ next o U π e inp msg = none := by
  have e : π.face.sp.phases[inp.headD 255]? = π.ph[inp.headD 255]?.map fun φ =>
      { I := φ.I, M := [], μ := default, th := default, r := φ.r, picks := List.replicate φ.picks.length 0, over := φ.over } := by
    simp only [Face.sp, Pub.face, List.map_map, List.getElem?_map]; rfl
  rcases h with rfl | rfl | rfl <;> unfold cmds next <;> dsimp only
  · rw [plan_face]
    cases (stepPlan U π.sp).bind (·.read inp) <;> simp
  · rw [e]
    cases hφ : π.ph[inp.headD 255]? with
    | none => cases π.cs <;> cases π.hd.kh <;> cases π.name <;> simp
    | some φ =>
      obtain ⟨⟨cs, hc, hk, -⟩, -⟩ := ready_of_phase hI hφ
      obtain ⟨a, b⟩ := hI.task (by rw [hk]; decide)
      obtain ⟨k, a⟩ := Option.isSome_iff_exists.1 a
      obtain ⟨nm, b⟩ := Option.isSome_iff_exists.1 b
      rw [hc, a, b]
      dsimp only [Option.map]
      rw [show phasePlan U π.face.sp _ = phasePlan U π.sp φ by unfold phasePlan; simp only [List.length_replicate]; rfl]
      split
      · simp
      · cases (phasePlan U π.sp φ).read inp.tail <;> simp
  · rw [e]
    cases π.ph[inp.headD 255]? with
    | none => simp
    | some φ =>
      cases keyRead (inp.drop 2) with
      | none => simp
      | some x =>
        dsimp only [Option.map]
        generalize inp.getD 1 0 = j
        by_cases a : φ.over = true <;> by_cases b : 2 * (nonces φ.I).length ≤ j <;> by_cases c : φ.r = 3 <;> simp [a, b, c, -Nat.not_le]
theorem face_call (hI : SInv U P) (h : ¬ Stuck P) (p : Party) (n : Nat) (e : Entry) (inp msg : Bytes) : let r := call o U P e inp msg
    (face r.2.1 = advance U (face P) e inp (cmds U (face P) p n e inp msg ≠ []) r.1 ∨
      Stuck r.2.1 ∧ ((advance U (face P) e inp (cmds U (face P) p n e inp msg ≠ []) r.1).up = false → r.2.1.dead = true)) ∧
    writes (face P) e r.1 = r.2.2.isSome := by
  dsimp only
  have w := fun he => cmds_next (o := o) (pinv hI) p n (e := e) he inp msg
  rw [← face_pub] at w
  rcases three (o := o) hI h e inp msg with ⟨c, z⟩ | ⟨x, c, nx, d | g⟩
  · rw [z]
    refine ⟨.inl ?_, rfl⟩
    cases e <;> try rfl
    · rw [(w (.inl rfl)).2 c]; simp [advance, Spec.still]
    · rw [(w (.inr (.inl rfl))).2 c]; simp [advance, Spec.still]
    · rw [(w (.inr (.inr rfl))).2 c]; simp [advance, Spec.still]
  · have u : ∀ b, (advance U (face P) e inp b (call o U P e inp msg).1).up = (face P).up := fun b => by
      rcases d.1 with a | ⟨j, a⟩ <;> rw [a] <;> cases e <;> first | rfl | (unfold advance; dsimp only; split <;> rfl)
    refine ⟨.inr ⟨d.stuck, fun z => ?_⟩, by rw [d.2.1]; rcases d.1 with a | ⟨j, a⟩ <;> rw [a] <;> rfl⟩
    rw [u] at z
    rcases d.2.2 with a | ⟨t, -, -, b, -⟩
    · rw [a]
    · rw [show (face P).up = P.rid.isSome from rfl, b] at z; cases z
  · have f := nx.face (pinv hI) g.ans (went := decide (cmds U (face P) p n e inp msg ≠ []))
      fun he => decide_eq_true fun z => by rw [(w he).1 z] at c; cases c
    rw [← face_pub, ← g.pub, ← face_pub, ← g.file, Option.isSome_map] at f
    refine ⟨f.1.symm.imp id fun a => ⟨.inl (g.dead.trans (decide_eq_true a.1)), fun z => ?_⟩, f.2⟩
    rw [a.2] at z; cases z
theorem Nx.key {π : Pub} {e inp msg x} (h : Nx U π inp msg e x) {k : Key} (hk : x.1.key = some k) :
    π.key = some k ∨ .wrote π.hd π.p k ∈ logP o π e inp msg x := by
  cases h <;> first | exact .inl hk | (refine .inr ?_; dsimp only at hk; simp [logP, hk])
/-- A key is held only after its stored share is written, and a report names it. -/
theorem key_call (hI : SInv U P) (e : Entry) (inp msg : Bytes) : let r := call o U P e inp msg
    (∀ k, r.2.1.key = some k → P.key = some k ∨ .wrote P.hd P.p k ∈ logOf o P e inp msg r) ∧
    ∀ d nm k x, r.1 = .report d nm k x → P.key = some k := by
  dsimp only
  by_cases hS : Stuck P
  · rw [stuck_call hI hS]; exact ⟨fun _ => .inl, nofun⟩
  rcases three (o := o) hI hS e inp msg with ⟨-, h⟩ | ⟨x, -, n, d | g⟩
  · rw [h]; exact ⟨fun _ => .inl, nofun⟩
  · refine ⟨fun k z => .inl ?_, fun _ _ _ _ z => by rcases d.1 with a | ⟨j, a⟩ <;> rw [a] at z <;> cases z⟩
    rcases d.2.2 with a | ⟨t, a, -⟩ <;> rw [a] at z <;> exact z
  · refine ⟨fun k z => by rw [logOf_goes g]; exact n.key (by rw [← g.pub]; exact z), fun _ _ _ _ z => ?_⟩
    have a := g.ans
    rw [z] at a
    cases c : x.2.1 <;> rw [c] at a
    · cases a
    · obtain ⟨_, _, _, a, -⟩ := a; cases a
    · obtain ⟨_, _, _, a, -⟩ := a; cases a
    · obtain ⟨_, b, a⟩ := a; cases a; exact b
/-- A call with an entry in the log gives the public successor. -/
theorem goes_of_log (hI : SInv U P) {e : Entry} {inp msg : Bytes} {v : REv} (h : v ∈ logOf o P e inp msg (call o U P e inp msg)) :
    ∃ x, Nx U (pub P) inp msg e x ∧ Goes U P e (call o U P e inp msg) x ∧ v ∈ logP o (pub P) e inp msg x := by
  by_cases hS : Stuck P
  · rw [stuck_call hI hS] at h; cases h
  rcases three (o := o) hI hS e inp msg with ⟨-, z⟩ | ⟨x, -, n, d | g⟩
  · rw [z] at h; cases h
  · rw [logOf_dies d] at h; cases h
  · exact ⟨x, n, g, logOf_goes g ▸ h⟩
theorem in_begun {π : Pub} {e inp msg x hd rid i th I M} (m : .begun hd rid i th I M ∈ logP o π e inp msg x) :
    e = .begin ∧ M = msg ∧ hd = π.hd ∧ i = π.i := by
  unfold logP at m
  dsimp only at m
  split at m
  · split at m
    · simp at m
    split at m
    · simp at m; exact ⟨‹_›, m.2.2.2.2.2, m.1, m.2.2.1⟩
    · simp at m
  · cases m
/-- Entries of the log arise at replies that hold a byte. -/
theorem log_loud (hI : SInv U P) {e : Entry} {inp msg : Bytes} {v : REv} (h : v ∈ logOf o P e inp msg (call o U P e inp msg)) :
    outOf (call o U P e inp msg).1 ≠ [] := by
  obtain ⟨⟨π, d, k⟩, -, g, m⟩ := goes_of_log hI h
  have a := g.ans
  cases d with
  | quiet | report | msg => cases m
  | sealed => obtain ⟨_, _, _, z, n⟩ := a; rw [z]; exact fun y => n (List.append_eq_nil_iff.1 y).2
/-- A request that is answered. -/
theorem begun_call (e : Entry) (inp msg : Bytes) {hd rid i th I M} (h : .begun hd rid i th I M ∈ logOf o P e inp msg (call o U P e inp msg))
    (hI : SInv U P) : e = .begin ∧ M = msg ∧ hd = P.hd ∧ i = P.i ∧ P.hd.kind = .batch ∧ outOf (call o U P e inp msg).1 ≠ [] := by
  have l := log_loud hI h
  obtain ⟨x, n, g, m⟩ := goes_of_log hI h
  obtain ⟨rfl, b⟩ := in_begun m
  cases n with
  | begin φ _ r =>
    obtain ⟨_, -, k, -⟩ := r
    exact ⟨rfl, b.1, b.2.1, b.2.2, k, l⟩
/-- A process has an identifier only after a reply to round 1. -/
theorem rid_first (l : List Call) (hI : SInv U P) (h : P.rid = none) (n : l.find? (·.e = .first) = none) : (after U o P l).rid = none := by
  induction l generalizing P with
  | nil => exact h
  | cons c l ih =>
    rw [List.find?_cons] at n
    split at n
    · cases n
    · next z => exact ih (sinv_call hI c.e c.inp c.msg) (((call_keeps hI c.e c.inp c.msg).2.2.2.2.2.2.2.1 (by simpa using z)).trans h) n
theorem after_keeps (l : List Call) (hI : SInv U P) : SInv U (after U o P l) ∧ ∀ rid, P.rid = some rid → (after U o P l).rid = some rid := by
  induction l generalizing P with
  | nil => exact ⟨hI, fun _ => id⟩
  | cons c l ih =>
    have a := ih (sinv_call (o := o) hI c.e c.inp c.msg)
    exact ⟨a.1, fun rid z => a.2 rid (((call_keeps hI c.e c.inp c.msg).2.2.2.2.2.1 (by rw [z]; rfl)).trans z)⟩
/-- The task, the run and the place in an entry of the log. -/
def Names (hd : E2E.Head) (rid : Option Y) (i : Place) : REv → Prop
  | .tagged hd' rid' i' _ _ | .failed hd' rid' i' | .begun hd' rid' i' _ _ _ => hd' = hd ∧ rid = some rid' ∧ i' = i
  | .started rid' i' _ _ => rid = some rid' ∧ i' = i
  | _ => True
theorem Nx.names {π : Pub} {e inp msg x} (hI : PInv U π) (h : Nx U π inp msg e x) {v : REv} (m : v ∈ logP o π e inp msg x) :
    π.rid.isSome ∧ Names π.hd π.rid π.i v := by
  have k := h.keeps hI
  have r : π.rid.isSome := by
    by_cases c : e = .first
    · subst c; cases h; simp [logP] at m
    · rw [← k.2.2.1 c]; exact k.2.1
  obtain ⟨rid, hr⟩ := Option.isSome_iff_exists.1 r
  refine ⟨r, ?_⟩
  unfold logP at m
  rw [hr] at m ⊢
  dsimp only [Option.getD] at m
  split at m
  · split at m
    · cases List.mem_singleton.1 m; exact ⟨rfl, rfl, rfl⟩
    split at m
    · rcases List.mem_cons.1 m with rfl | m
      · exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact ⟨rfl, rfl⟩
    · rcases List.mem_cons.1 m with rfl | m
      · exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 m); trivial
  · cases m
theorem logged_names' (l : List Call) (hI : SInv U P) : ∀ v ∈ logged U o P l, Names P.hd (after U o P l).rid P.i v := by
  induction l generalizing P with
  | nil => nofun
  | cons c l ih =>
    intro v m
    have k := call_keeps (o := o) hI c.e c.inp c.msg
    rcases List.mem_append.1 m with m | m
    · obtain ⟨x, n, -, m⟩ := goes_of_log hI m
      obtain ⟨r, a⟩ := n.names (pinv hI) m
      obtain ⟨rid, hr⟩ := Option.isSome_iff_exists.1 r
      rw [(after_keeps (c :: l) hI).2 rid hr, ← hr]
      exact a
    · have a := ih (sinv_call hI c.e c.inp c.msg) v m
      rw [k.2.1, k.2.2.2.1] at a
      exact a
/-- The entries of the log name the task, the run and the place of the process. -/
theorem logged_names (l : List Call) (hI : SInv U P) : ∀ v ∈ logged U o P l, match v with
    | .tagged hd rid i _ _ | .failed hd rid i | .begun hd rid i _ _ _ => hd = P.hd ∧ (after U o P l).rid = some rid ∧ i = P.i
    | .started rid i _ _ => (after U o P l).rid = some rid ∧ i = P.i
    | _ => True := fun v m => by have := logged_names' (o := o) l hI v m; cases v <;> exact this
theorem logged_append (l : List Call) (c : Call) :
    logged U o P (l ++ [c]) = logged U o P l ++ logOf o (after U o P l) c.e c.inp c.msg (call o U (after U o P l) c.e c.inp c.msg) := by
  induction l generalizing P with
  | nil => exact List.append_nil _
  | cons d l ih => rw [List.cons_append, logged, logged, ih, List.append_assoc]; rfl
end Threshold.Moulin
