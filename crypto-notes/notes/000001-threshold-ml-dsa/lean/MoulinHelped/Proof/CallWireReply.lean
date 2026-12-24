import MoulinHelped.Proof.ByteAudit
import MoulinHelped.Proof.CallWireParts
import MoulinHelped.Proof.CallWirePut
import MoulinHelped.Proof.LinkKeepReply
import MoulinHelped.Proof.LinkPureLog
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ σ' : Mach G} {l : Link G} {x : Cut G} {common own : Bytes} {z : St G}

theorem made_of (h : Good k g z) (m : l ∈ z.1.links) : Made k z.1 (view z.2) (stat (back l)) :=
  (h.1.1.made _ (List.mem_map_of_mem (f := fun l => stat (back l)) m)).1
theorem here_of (h : Good k g z) (m : l ∈ z.1.links) : l.task.Ok ∧ l.party ∈ (l.task.parties ∪ l.task.receivers) \ G.corrupt := (h.1.2 l m).here h.1.1 m
theorem seeds_lt (h : Good k g z) (m : l ∈ z.1.links) : ∀ c ∈ l.seeds, c < (sh z.2).names.length :=
  fun _ u => h.1.1.names.2 _ ((made_of h m).seeds.2.1 u)
theorem armed_of (h : Good k g z) (m : l ∈ z.1.links) (u : Snap (view z.2) l) : Armed (sh z.2) l := by
  refine ⟨seeds_lt h m, fun _ => ⟨fun j mj => ?_, fun j mj c => u.hidden h.1.1 mj c⟩⟩
  obtain ⟨y, my, -, e, -, -, e', -, tn⟩ := u
  obtain ⟨-, -, ⟨r, -, d⟩, -⟩ := h.1.1.firsts.1 y my
  have e2 : y.2.2.party = l.party := congrArg (·.party) e
  have p : j ∈ y.2.2.task.partners y.2.2.party := by
    rw [e2]; rcases tn with e1 | ⟨-, e1, ok, -⟩
    exacts [e1 ▸ mj, after_partners (e1 ▸ ok) (e1 ▸ mj)]
  have := d.keys.2 j (partners_sub (h.1.1.made _ d.origin).1.ok p)
  have o : ∃ v, runOf (sh (view z.2)) y.2.2 j = some v := by
    split_ifs at this
    exacts [(this.2 p).elim fun _ v => ⟨_, v⟩, this.elim fun _ v => (v.2.2.2 p).elim fun _ w => ⟨_, w.1⟩]
  obtain ⟨v, o⟩ := o
  rw [runOf, if_pos p, e'] at o
  exact (List.getElem?_eq_some_iff.1 o).1
theorem snap_of (h : Good k g z) (m : l ∈ z.1.links) (o : l.isOpen) (n : 1 ≤ l.n) : Snap (view z.2) l := by
  have R := (h.1.2 l m).2
  rcases e : l.runBelow with e' | e' <;> rw [e] at R
  exacts [let ⟨_, _, _, _, _, u, _⟩ := R.2.2 o; (u n).1, let ⟨_, _, _, u, _⟩ := R; u]
theorem at_first (h : Good k g z) (m : l ∈ z.1.links) (o : l.isOpen) (n : l.n = 0) (b : Batch l.task) :
    l.attempts = 0 ∧ ∀ j ∈ others l, j ∉ G.corrupt → ∃ c, pairOf (sh z.2) l j = some (.inl c) := by
  have R := (h.1.2 l m).2
  rcases e : l.runBelow with e' | e' <;> rw [e] at R
  · obtain ⟨_, _, w, _, u, _⟩ := R.2.2 o
    refine ⟨w.2.2.2.1, fun j mj c => ?_⟩
    have := Pure.inherited h.1.1 h.2.1 (made_early h m e).1 (u n).1 mj fun v => (Pure.target_mem b.1 v).2.2.2 b.2
    rw [if_neg c] at this; exact this.imp fun _ v => v.1
  · obtain ⟨_, _, _, _, u, _⟩ := R; have := u.2.1; omega
theorem listed_entry (h : l.cut common own = some x) {y} (e : x.listed l.party = some y) : l.entry l.last y.1 = pure (ownEntry l y.1) := by
  have m := List.mem_map_of_mem (f := (·.1)) (listed_mem e)
  rw [cs_keys (cut_parts h).1] at m
  obtain ⟨f, -, m⟩ := List.mem_flatMap.1 m
  obtain ⟨⟨a, v⟩, m, u⟩ := List.mem_map.1 m
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj u
  obtain ⟨w, e', e''⟩ := Option.map_eq_some_iff.1 e
  have p := List.find?_some e'; simp only [decide_eq_true_eq] at p
  have := Pure.lists_of (by rw [← e'']; exact p.2) m
  revert this; cases y.1 <;> first | exact fun _ => rfl | exact False.elim
theorem lookup_of {ι : Type} [DecidableEq ι] {P : ℕ → Prop} {L : List ι} {out : List (ι × ℕ)}
    (h : List.Forall₂ (fun j o => o.1 = j ∧ P o.2) L out) {j} (m : j ∈ L) : P ((out.lookup j).getD 0) := by
  induction h with
  | nil => cases m
  | @cons a o L out u _ ih =>
    obtain ⟨a', v⟩ := o; obtain rfl : a' = a := u.1
    by_cases c : j = a'
    · subst c; simpa using u.2
    · rw [List.lookup_cons, show (j == a') = false by simpa using c]; exact ih ((List.mem_cons.1 m).resolve_left c)
theorem audited_of {w a} (n : (primed x w common l a).n = 3) : #(primed x w common l a).audited = l.task.audits ∧
    (primed x w common l a).audited ⊆ range l.task.candidates := by
  rw [show (primed x w common l a).audited = _ from if_pos n]
  exact (Byte.audit_count' a (Nat.le_add_left ..) 0).symm
theorem arcs_congr {a : HiddenStore G} {l' : Link G} {named} (h : Arcs g a l named) (t : l'.task = l.task) (s : l'.party = l.party) (r : l'.runs = l.runs) :
    Arcs g a l' named := by simpa only [Arcs, Arced, Link.streamId, t, s, r] using h
theorem diths_congr {a : HiddenStore G} {l' : Link G} {d} (h : Diths g a l d) (t : l'.task = l.task) (s : l'.party = l.party) (r : l'.seeds = l.seeds)
    (e : l'.sid = l.sid) (n : l'.ditherSalt = l.ditherSalt) : Diths g a l' d := by simpa only [Diths, Link.dither, t, s, r, e, n] using h
theorem Able.after {a : HiddenStore G} {r before now} (hG : G.Ok) (n : 1 ≤ l.n) (u : Able a l) : Able a (after' l.task l r before now) := by
  suffices v : Able a (if before.length < now.length ∧ l.task.slots ≠ 0 then { l with task := l.task.afterCommit, n := 17 } else l) from
    ⟨v.1, v.2, v.3, v.4, v.5, v.6⟩
  split_ifs
  swap; · exact u
  · obtain ⟨S, key, K, e⟩ := u.1.form
    obtain ⟨K', e', -⟩ := Task.after_batch e
    have ok := u.1.1.after hG
    refine ⟨⟨ok, by rw [e']⟩, ⟨u.2.1, fun _ => ⟨fun j m => (u.2.2 n).1 j (after_partners ok m), fun j m => (u.2.2 n).2 j ?_⟩⟩,
      u.3, nofun, nofun, nofun⟩
    have := (mem_others_iff ok).1 m
    exact (mem_others_iff u.1.1).2 ⟨this.1, this.2.imp (fun v => l.task.holders_subset (Task.after_old l.task ▸ v)) (Task.after_new l.task ▸ ·)⟩
variable (B : Base k g)
include B
theorem sure_spoiled (c : Clean (sh σ)) : Sure k g (l.spoiled x) s σ fun bad σ' => On g σ σ' ∧
    ∀ j ∈ bad, ∃ e ∈ x.ps, e.1.2 = j ∧ Field.Tags e.1.1 ∧ ¬ Passes g (sh σ) l x e := by
  refine sure_map ((sure_filterM (fun e => Field.Tags e.1.1 ∧ ¬ Passes g (sh σ) l x e) _ c fun ⟨⟨f, j⟩, y⟩ _ σ₁ o => ?_).mono
    fun out _ v => ⟨v.1, fun j m => by
      obtain ⟨e, me, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 m); exact ⟨e, (v.2 e me).1, rfl, (v.2 e me).2⟩⟩)
  have test (name e τ) : Sure k g ((!·) <$> down (.sec (.check (l.keys j) (l.tagged name j l.party e) τ))) s σ₁ fun b σ₂ =>
      On g σ₁ σ₂ ∧ (b = true → ¬ Sealed g (sh σ) l j (l.tagged name j l.party e) τ) :=
    sure_map ((sure_sec B o.clean).mono fun r _ v => ⟨v.1, fun n u => by
      obtain ⟨c, a1, a2, a3⟩ := u.later o.later
      rw [v.2.1 c a1 a2 a3] at n; cases n⟩)
  cases f with
  | echo name => exact (test name _ _).mono fun _ _ v => ⟨v.1, fun n => ⟨rfl, v.2 n⟩⟩
  | batched name => exact (test name _ _).mono fun _ _ v => ⟨v.1, fun n => ⟨rfl, v.2 n⟩⟩
  | _ => exact sure_pure ⟨.refl o.clean, nofun⟩
theorem sure_keyed {cs w} (c : Clean (sh σ)) (b : Batch l.task) : Sure k g (l.keyed k ⟨cs, []⟩ w) s σ fun l' σ' => On g σ σ' ∧
    ∃ runs, l' = { l with runs := runs, apart := [] } ∧ ∀ j ∈ l.task.partners l.party, runs j < (sh σ').names.length := by
  unfold Link.keyed
  dsimp only
  rw [if_pos (batch_new b)]
  refine sure_then (P := fun _ σ' => σ = σ') (sure_pure rfl) ?_
  rintro _ _ rfl
  refine sure_then (P := fun y σ' => σ = σ' ∧ y = []) (sure_pure ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine sure_then (sure_mapM (fun s j (o : Party G × ℕ) => o.1 = j ∧ o.2 < s.names.length)
    (fun _ _ _ _ h u => ⟨u.1, u.2.trans_le h.names.length_le⟩) _ c fun j _ σ₁ o => sure_map ((sure_sec B o.clean).mono fun r σ₂ v => ⟨v.1, rfl, ?_⟩))
    fun out _ v => sure_pure ⟨v.1, _, rfl, fun j m => lookup_of (P := (· < _)) v.2 m⟩
  obtain ⟨e, u⟩ := v.2.2
  have : (sh (view σ₂)).names.length = (sh (view σ₁)).names.length + 1 := by
    split at u
    exacts [by obtain ⟨_, u⟩ := u; rw [u]; simp, by rw [u]; simp]
  exact e ▸ this ▸ Nat.lt_succ_self _
theorem sure_facts {w} (c : Clean (sh σ)) (b : l.picks.length ≤ 8192) : Sure k g (l.facts x w common) s σ fun m σ' => On g σ σ' ∧ Marks l m := by
  unfold Link.facts
  split_ifs with u v
  · exact sure_map (sure_down fun _ _ h => ⟨step_on B c h (congrArg (·.1) (h.does B.ok).1), by
      rintro _ ⟨⟩; exact ⟨u.1, u.2, facts_short ..⟩⟩)
  · exact sure_pure ⟨.refl c, by rintro _ ⟨⟩; exact ⟨u.1, u.2, later_short _ _ _ b⟩⟩
  · exact sure_pure ⟨.refl c, nofun⟩
theorem sure_owing {r} (c : Clean (sh σ)) : Sure k g (l.owing r) s σ fun l' σ' =>
    On g σ σ' ∧ ∃ a b c, l' = { l with ctx := a, owed := b, extra := c } := by
  unfold Link.owing
  split_ifs
  · exact sure_then (sure_hash B c) fun _ _ u => sure_map (sure_down fun _ _ h =>
      ⟨u.1.trans (step_on B u.1.clean h (congrArg (·.1) (h.does B.ok).1)), _, _, _, rfl⟩)
  · exact sure_pure ⟨.refl c, _, _, _, rfl⟩
  · exact sure_map (sure_down fun _ _ h => ⟨step_on B c h (congrArg (·.1) (h.does B.ok).1), _, _, _, rfl⟩)
  · exact sure_pure ⟨.refl c, _, _, _, rfl⟩
theorem tr_stepped {c bad m r₀} (cl : Clean (sh σ)) (lt' : c < s.links.length) (ab : Able (sh σ) l)
    (n : 1 ≤ l.n) (hi : l.party ∈ l.task.parties ∪ l.task.receivers) : Tr k g (stepped l.task c x bad m l r₀) s σ fun y s' σ' =>
      let r := marked m r₀; let p : Private G := ⟨fun _ => none, l.received x, bad⟩
      ∃ said, l.runBelow.elim (fun e => ∃ named d v, Keep.Moves g (.reply e r { p with named := named } d v) σ.1.1 said σ'.1.1 ∧
        (l.n = 1 → Arcs g (sh σ') l named) ∧ (l.n = 2 → Diths g (sh σ') l d)) (fun e => if l.fast then ∃ v, Keep.Moves g (.fastNext e r v) σ.1.1 said σ'.1.1 else
          Keep.Moves g (.next e r p) σ.1.1 said σ'.1.1) ∧
      Put g (after' l.task l r₀ ((lt σ).runs.map (·.log.head?.elim .other (·.1.step))) ((lt σ').runs.map (·.log.head?.elim .other (·.1.step))))
        c (l.deposits said) y (s', σ') := by
  refine tr_then (sure_look B cl) ?_
  rintro _ σ₁ ⟨o₁, rfl⟩
  refine tr_then (P := fun said σ₂ => Clean (sh σ₂) ∧ Later g (sh σ) (sh σ₂) ∧ l.runBelow.elim (fun e => ∃ named d v,
    Keep.Moves g (.reply e (marked m r₀) ⟨named, l.received x, bad⟩ d v) σ.1.1 said σ₂.1.1 ∧
      (l.n = 1 → Arcs g (sh σ₂) l named) ∧ (l.n = 2 → Diths g (sh σ₂) l d))
    fun e => if l.fast then ∃ v, Keep.Moves g (.fastNext e (marked m r₀) v) σ.1.1 said σ₂.1.1 else
      Keep.Moves g (.next e (marked m r₀) ⟨fun _ => none, l.received x, bad⟩) σ.1.1 said σ₂.1.1) (sure_down fun said σ₂ h => ?_) ?_
  · have u := B.shut G k g B.ok B.law _ _ _ _ h o₁.clean
    refine ⟨u.1, o₁.later.trans u.2, ?_⟩
    rw [← o₁.z]
    rcases e : l.runBelow with e' | e'
    · exact B.vault G k g B.ok B.law _ _ _ _ h o₁.clean e' e ab.batch.1 hi n (ab.armed.later o₁.later)
    · have := (h.does B.ok).1.2
      rw [e] at this; exact this
  rintro said σ₂ ⟨c₂, l₂, mv⟩
  refine tr_then (sure_look B c₂) ?_
  rintro _ σ₃ ⟨o₃, rfl⟩
  have fin (s₁ : Wires G) (e : s₁.links = s.links) := (tr_put (s := s₁) (c := c) (x := l.deposits said) B o₃.clean
    (l := after' l.task l r₀ ((lt σ).runs.map (·.log.head?.elim .other (·.1.step))) ((lt σ₂).runs.map (·.log.head?.elim .other (·.1.step))))
    (Able.after B.ok.1 n (ab.later (l₂.trans o₃.later))) (e ▸ lt'))
  have out (σ₄) (o : On g σ₃ σ₄) := And.intro (o₃.trans o) (show lt σ₄ = lt σ₂ from congrArg (·.2) (o₃.trans o).z)
  split_ifs <;> refine Tr.mono (fin _ rfl) fun y s' σ₄ v => ⟨said, ?_, (out σ₄ v.1).2 ▸ v.2.1⟩
  all_goals
    have o := (out σ₄ v.1).1
    rw [o.z]
    rcases e : l.runBelow with e' | e' <;> rw [e] at mv
    · exact let ⟨a, b, c, m1, m2, m3⟩ := mv; ⟨a, b, c, m1, fun n => (m2 n).later o.later, fun n => (m3 n).later o.later⟩
    · dsimp only [Sum.elim] at mv ⊢
      split_ifs at mv
      exact mv
theorem tr_stepping {c w bad a m} (cl : Clean (sh σ)) (lt' : c < s.links.length) (ab : Able (sh σ) (primed x w common l a))
    (n : 1 ≤ l.n) (hi : l.party ∈ l.task.parties ∪ l.task.receivers) : Tr k g (stepping l.task c x w common bad m l a) s σ fun y s' σ' => ∃ u₁ u₂ u₃,
      let r₀ := l.common x w a common; let r := marked m r₀; let p : Private G := ⟨fun _ => none, l.received x, bad⟩
      let l₁ : Link G := { primed x w common l a with ctx := u₁, owed := u₂, extra := u₃ }
      ∃ said, l.runBelow.elim (fun e => ∃ named d v, Keep.Moves g (.reply e r { p with named := named } d v) σ.1.1 said σ'.1.1 ∧
        (l.n = 1 → Arcs g (sh σ') l₁ named) ∧ (l.n = 2 → Diths g (sh σ') l₁ d)) (fun e => if l.fast then ∃ v, Keep.Moves g (.fastNext e r v) σ.1.1 said σ'.1.1 else
          Keep.Moves g (.next e r p) σ.1.1 said σ'.1.1) ∧
      Put g (after' l.task l₁ r₀ ((lt σ).runs.map (·.log.head?.elim .other (·.1.step))) ((lt σ').runs.map (·.log.head?.elim .other (·.1.step))))
        c (l₁.deposits said) y (s', σ') := by
  refine tr_then (sure_owing B cl) ?_
  rintro _ σ₀ ⟨o, u₁, u₂, u₃, rfl⟩
  have ab := ab.later o.later
  refine (tr_stepped B o.clean lt' (l := { primed x w common l a with ctx := u₁, owed := u₂, extra := u₃ })
    ⟨ab.1, ab.2, ab.3, ab.4, ab.5, ab.6⟩ n hi).mono fun y s' σ' v => ⟨u₁, u₂, u₃, ?_⟩
  rw [← show lt σ₀ = lt σ from congrArg (·.2) o.z, ← o.z]
  exact v
omit B in
theorem moved_eq {r} {z z' : GameState G} : let steps (z : GameState G) := z.2.runs.map (·.log.head?.elim Step.other (·.1.step))
    let l' := after' l.task l r (steps z) (steps z')
    l'.runBelow = (Keep.moved l z z').runBelow ∧ (l'.live = (Keep.moved l z z').live ∧ l'.picks = pickedAt l' z'.2) ∧ Like (Keep.moved l z z') l' ∧ l'.party = l.party ∧ l'.first = l.first ∧
      l'.keys = l.keys ∧ l'.nonce = l.nonce ∧ l'.seeds = l.seeds ∧ l'.runs = l.runs ∧ l'.ditherSalt = l.ditherSalt := by
  simp only [after', Keep.moved, List.length_map]
  refine ⟨trivial, ⟨?_, ?_⟩, ?_⟩
  · generalize Option.bind _ _ = o
    rcases o with _ | o
    · rfl
    cases o <;> rfl
  · simp only [pickedAt]
    generalize Sum.getRight? _ = o
    rcases o with _ | e
    · rfl
    simp only [Option.bind, List.getElem?_map]
    rcases z'.2.runs[e]? with _ | a
    · rfl
    simp only [Option.map_some, Option.elim_some]
    generalize a.log.head?.elim Step.other (·.1.step) = o
    cases o <;> rfl
  · split_ifs <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
omit B in
theorem deposits_after (l : Link G) (r a b) (y : Response G) : l.deposits y = Link.deposits { after' l.task l r a b with n := l.n, task := l.task } y := by
  cases y <;> simp only [Link.deposits, after']
  split_ifs <;> rfl
variable (g) in
def Answered (c : ℕ) (common : Bytes) (z : St G) (l : Link G) (x : Cut G) (y : Option Bytes) (z' : St G) : Prop :=
  ∃ m, Marks l m ∧ ∃ bad l' said, (∀ j ∈ bad, ∃ e ∈ x.ps, e.1.2 = j ∧ Field.Tags e.1.1 ∧ ¬ Passes g (sh z.2) l x e) ∧
    Like (Keep.moved (sealedAt g l x common m (next g l x common)) z.2.1.1 z'.2.1.1) l' ∧ Kin l l' ∧ let r := marked m (heardAs g l x common z.1); let p : Private G := ⟨fun _ => none, l.received x, bad⟩
    l.runBelow.elim (fun e => ∃ named d v, Keep.Moves g (.reply e r { p with named := named } d v) z.2.1.1 said z'.2.1.1 ∧
      (l.n = 0 → Arcs g (sh z'.2) { l' with task := l.task } named) ∧ (l.n = 1 → Diths g (sh z'.2) { l' with task := l.task } d)) (fun e => if l.fast then ∃ x, Keep.Moves g (.fastNext e r x) z.2.1.1 said z'.2.1.1 else
      Keep.Moves g (.next e r p) z.2.1.1 said z'.2.1.1) ∧
    l'.runBelow = (Keep.moved l z.2.1.1 z'.2.1.1).runBelow ∧ (l'.live = (Keep.moved l z.2.1.1 z'.2.1.1).live ∧ l'.picks = pickedAt l' (lt z'.2)) ∧
    l'.taken = (MoulinMajority.fit G.point l.task.parties l.task.f r.list).elim 0 (fun y => (List.range l'.live).countP fun n => (y 0 n).1 = 1) ∧
    Put g l' c (Link.deposits { l' with n := l.n + 1, task := l.task } said) y z'
omit B in
theorem replies_of (shut : ShutStep) (vault : Vaulted) : Replies := fun G k g ok law c common own z y z' l x h e o b hx t2 m => by
  have B : Base k g := ⟨shut, vault, ok, law⟩
  have ml := List.mem_of_getElem? e
  have M := made_of h ml
  have e₀ : z.1.answer k (.reply c common own) = l.reply k c common own z.1 := by
    show (match z.1.links[c]? with | some l => l.reply k c common own | _ => failure : W G Bytes) z.1 = _
    rw [e]
  rw [Makes, e₀] at m
  refine (?_ : Tr k g (l.reply k c common own) z.1 z.2 fun y s' σ' => Answered g c common z l x y (s', σ')) y z'.1 z'.2 m
  rw [reply_eq]
  refine tr_get (tr_need (fun n => (n o).elim) fun _ => tr_modify ?_)
  rw [hx]; dsimp only [Option.elim]
  generalize hs : ({ z.1 with links := z.1.links.set c { l with isOpen := false } } : Wires G) = s
  have lt' : c < s.links.length := by rw [← hs]; simpa using (List.getElem?_eq_some_iff.1 e).1
  suffices u : Tr k g (testing k c x z.1 common l) s z.2 _ by
    rcases e' : x.listed l.party with _ | w
    · exact u
    · dsimp only; rw [listed_entry hx e']; exact tr_need (fun n => (n (t2 w e')).elim) fun _ => u
  refine tr_then (sure_spoiled B h.2.2) fun bad σ₁ ⟨o₁, hb⟩ => tr_ite (P := fun rid σ => On g σ₁ σ ∧ rid = (took g l x common).sid) ?_ ?_
  · unfold took; split_ifs
    exacts [sure_hash B o₁.clean, sure_pure ⟨.refl o₁.clean, rfl⟩]
  rintro _ σ₀ ⟨o₀, rfl⟩
  refine tr_then (sure_facts B o₀.clean (h.1.1.brief l ml)) ?_
  rintro fm σ₂ ⟨of, hm⟩
  have o₂ := o₀.trans of
  refine tr_then (sure_hash B o₂.clean) ?_
  rintro _ σ₃ ⟨o₃, rfl⟩
  have o₃ := (o₁.trans o₂).trans o₃
  show Tr k g (if l.n + 1 = 1 then (sealedAt g l x common fm (took g l x common)).keyed k x z.1 >>= auditing l.task c x z.1 common bad fm (took g l x common).sid
    else pure (sealedAt g l x common fm (took g l x common)) >>= auditing l.task c x z.1 common bad fm (took g l x common).sid) s σ₃ _
  refine tr_ite (P := fun l' σ => On g σ₃ σ ∧ ∃ runs apart, l' = { sealedAt g l x common fm (took g l x common) with runs := runs, apart := apart } ∧
    (l.n ≠ 0 → runs = l.runs) ∧ Armed (sh σ) l') ?_ ?_
  · by_cases n : l.n = 0
    · rw [if_pos (congrArg (· + 1) n)]
      obtain ⟨n1, n2⟩ := at_first h ml o n b
      obtain ⟨cs, ps⟩ := x
      obtain rfl : ps = [] := by simpa [first_fields b n n1, Field.sources, Field.targets] using (cut_parts hx).2.1
      refine (sure_keyed B o₃.clean (l := sealedAt g l ⟨cs, []⟩ common fm (took g l ⟨cs, []⟩ common)) b).mono ?_
      rintro _ σ ⟨o₄, runs, rfl, v⟩
      have L := (o₃.trans o₄).later
      exact ⟨o₄, runs, [], rfl, fun u => (u n).elim, fun c u => (seeds_lt h ml c u).trans_le L.names.length_le,
        fun _ => ⟨v, fun j mj c => (n2 j mj c).imp fun _ => get_of_prefix L.pairs⟩⟩
    · rw [if_neg (by omega)]
      have n : 1 ≤ l.n := Nat.pos_of_ne_zero n
      have := (armed_of h ml (snap_of h ml o n)).later o₃.later
      exact sure_pure ⟨.refl o₃.clean, l.runs, l.apart, rfl, fun _ => rfl, this.1, fun _ => this.2 n⟩
  rintro _ σ₄ ⟨o₄, runs, apart, rfl, hr, ar⟩
  refine tr_ite (P := fun a σ => On g σ₄ σ ∧ a = if l.n + 1 = 3 ∧ l.task.attempts ≠ 0 then audits g (encode [(took g l x common).sid, x.word]) else 0) ?_ ?_
  · show Sure k g (if l.n + 1 = 3 ∧ l.task.attempts ≠ 0 then _ else _) _ _ _
    by_cases n : l.n + 1 = 3 ∧ l.task.attempts ≠ 0
    · simp only [if_pos n]; exact (sure_sec B o₄.clean).mono fun _ _ v => ⟨v.1, eq_of_heq (v.2.2.2 _ rfl)⟩
    · simp only [if_neg n]; exact sure_pure ⟨.refl o₄.clean, rfl⟩
  rintro _ σ₅ ⟨o₅, rfl⟩
  have ar := ar.later o₅.later
  have o₅ := (o₃.trans o₄).trans o₅
  refine (tr_stepping B o₅.clean lt' (l := { sealedAt g l x common fm (took g l x common) with runs := runs, apart := apart })
    ⟨b, ar, M.nonce.1, fun n => ?_, fun n _ => ?_, nofun⟩ (Nat.succ_pos _) (mem_sdiff.1 (here_of h ml).2).1).mono ?_
  · rcases e' : l.runBelow with e'' | e''
    · exact (made_early h ml e').2.seeds.2.2
    · have R := (h.1.2 l ml).2; rw [e'] at R
      obtain ⟨_, -, -, -, -, -, u, -⟩ := R
      have := Pure.passAt_pos (t := l.task); have : l.n + 1 ≤ 3 := n; omega
  · exact audited_of n
  rintro y s' σ₆ ⟨u₁, u₂, u₃, said, mv, pt⟩
  rw [show lt σ₅ = lt z.2 from congrArg (·.2) o₅.z] at pt
  rw [o₅.z] at mv
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := moved_eq (z := z.2.1.1) (z' := σ₆.1.1) (l := { primed x z.1 common
    { sealedAt g l x common fm (took g l x common) with runs := runs, apart := apart } (if l.n + 1 = 3 ∧ l.task.attempts ≠ 0 then audits g (encode [(took g l x common).sid, x.word]) else 0)
    with ctx := u₁, owed := u₂, extra := u₃ })
    (r := Link.common { sealedAt g l x common fm (took g l x common) with runs := runs, apart := apart } x z.1
      (if l.n + 1 = 3 ∧ l.task.attempts ≠ 0 then audits g (encode [(took g l x common).sid, x.word]) else 0) common)
  refine ⟨fm, hm, bad, _, said, hb, Like.trans (moved_like (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)) m3, ⟨m4, m5, m6, m7, m8, fun n => m9.trans (hr n)⟩,
    ?_, m1, m2, by rw [marked_list]; rfl, deposits_after _ _ _ _ _ ▸ pt⟩
  rcases e' : l.runBelow with e'' | e'' <;> rw [show (sealedAt g l x common fm (took g l x common)).runBelow = _ from e'] at mv
  swap; · exact mv
  obtain ⟨a, b, c, v1, v2, v3⟩ := mv
  refine ⟨a, b, c, v1, fun n => ?_, fun n => ?_⟩
  · exact arcs_congr (v2 (congrArg (· + 1) n)) rfl m4 m9
  · exact diths_congr (v3 (congrArg (· + 1) n)) rfl m4 m8 m3.rid m10
end MoulinHelped.ByteBlame.Road
