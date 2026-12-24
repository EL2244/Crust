import MoulinMajority.Sealed.Adaptive.Witness.Acting
/-! # What each step keeps -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Witness
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions
variable {G : Setup} {V α β : Type} {D : Form G V}

/-- Each result at a fixed table meets P. -/
structure Ends {Q : Type} {R : Q → Type} (P : α → Prop) (p : Prog Q R α) : Prop where out : ∀ g, P (eval g p)
section
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {T : β → Prop}
theorem Ends.ret {a} (h : P a) : Ends P (pure a : Prog Q R α) := ⟨fun _ => h⟩
theorem Ends.bind {p : Prog Q R β} {f : β → Prog Q R α} (hp : Ends T p) (h : ∀ a, T a → Ends P (f a)) : Ends P (p >>= f) :=
  ⟨fun g => by rw [eval_bind]; exact (h _ (hp.1 g)).1 g⟩
theorem Ends.then {p : Prog Q R β} {f : β → Prog Q R α} (h : ∀ a, Ends P (f a)) : Ends P (p >>= f) := Ends.bind (T := fun _ => True) ⟨fun _ => trivial⟩ fun a _ => h a
theorem Ends.ite {c : Prop} {_ : Decidable c} {p q : Prog Q R α} (h : c → Ends P p) (h' : ¬ c → Ends P q) : Ends P (if c then p else q) := by
  split_ifs with u
  exacts [h u, h' u]
theorem Ends.via {p : Prog Q R α} {f : (x : Q) → Prog Q' R' (R x)} (h : Ends P p) : Ends P (p.via f) := ⟨fun g => by rw [eval_via]; exact h.1 _⟩
end
theorem step_batch (level i l c) {m : Memory G} (h : m.batch.isSome) (k) (x : Command (types G V) ⊕ In G) :
    Ends (·.2.batch.isSome) (Sessions.step level i l c m k x) := by
  have idle' : Ends (·.2.batch.isSome) (idle m) := .ret h
  have late (t k b r handed tags) : Ends (·.2.batch.isSome) (replyAfter t m k b r handed tags) := .then fun y => by
    cases y
    exacts [idle', .then fun _ => .ret h]
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 h
  unfold Sessions.step
  rw [e]
  rcases x with (_ | _ | ⟨_, _, _, t | ts⟩ | _ | (t | ts)) | (⟨r, handed, tags⟩ | _) <;> cases k <;> try exact idle'
  · dsimp only
    cases m.phases 0
    · exact idle'
    rw [Option.elim_some]; unfold Sessions.sign
    split
    exacts [.ite (fun _ => .then fun _ => .ret h) fun _ => idle', idle']
  · exact .ite (fun u => by simp [e] at u) fun _ => idle'
  · refine .ite (fun _ => idle') fun _ => ?_
    cases m.phases 0
    swap
    · exact late ..
    refine .ite (fun _ => .then fun y => ?_) fun _ => idle'
    rcases y with _ | y | p
    · exact idle'
    · exact .ret rfl
    cases p with
    | done κ => dsimp only; unfold commit; dsimp only; split; exacts [.then fun _ => .ret rfl, idle']
    | _ => exact .then fun _ => .ret rfl
  · refine .ite (fun _ => idle') fun _ => ?_
    cases m.phases _
    exacts [.ite nofun fun _ => idle', late ..]
  · exact .ret rfl
/-- The task and the source stay, and after the first reply also the identifier and the first hash. -/
structure Stays (a b : Proc G) : Prop where
  (t : b.t = a.t) (source : b.source = a.source) (deep : a.depth ≠ 0 → b.depth ≠ 0 ∧ b.rid = a.rid ∧ b.first = a.first)
theorem Stays.refl (a : Proc G) : Stays a a := ⟨rfl, rfl, fun h => ⟨h, rfl, rfl⟩⟩
theorem Stays.trans {a b c : Proc G} (h : Stays a b) (h' : Stays b c) : Stays a c := ⟨h'.t.trans h.t, h'.source.trans h.source, fun u =>
  ⟨(h'.deep (h.deep u).1).1, (h'.deep (h.deep u).1).2.1.trans (h.deep u).2.1, (h'.deep (h.deep u).1).2.2.trans (h.deep u).2.2⟩⟩
theorem depth_ne {a : Proc G} : a.depth ≠ 0 ↔ a.memory.batch.isSome := by unfold Proc.depth; split_ifs with h <;> simp [h]
theorem take_stays (a : Proc G) (i l armed) (x : Input G V) : Ends (fun y => ∀ z ∈ y, Stays a z.2) (a.take i D l armed x) := by
  have inner (c old new k z) : Ends (fun y => a.depth ≠ 0 → y.2.batch.isSome) (a.inner i D l c old new k z) :=
    ⟨fun g h => ((step_batch _ _ _ _ (depth_ne.1 h) ..).via).1 g⟩
  have yes {b : Proc G} {w} (h : Stays a b) : Ends (fun y => ∀ z ∈ y, Stays a z.2) (pure (some (w, b)) : Steps G (Option (Word G × Proc G))) :=
    .ret (by rintro _ ⟨⟩; exact h)
  have drop {b : Proc G} {w} (h : Stays a b) : Ends (fun y => ∀ z ∈ y, Stays a z.2) (b.drop w) := yes ⟨h.t, h.source, h.deep⟩
  have no : Ends (fun y => ∀ z ∈ y, Stays a z.2) (pure none : Steps G (Option (Word G × Proc G))) := .ret nofun
  refine .ite (fun _ => no) fun _ => ?_
  cases x with
  | first u v =>
    refine .ite (fun h => .then fun _ => .ite (fun _ => drop (.refl a)) fun _ => ?_) fun _ => no
    exact .then fun _ => .then fun _ => .then fun _ => .then fun _ => .then fun _ => .then fun _ => yes ⟨rfl, rfl, fun u => absurd h u⟩
  | reply r handed tags sum list =>
    refine .ite (fun h => .then fun _ => .ite (fun _ => drop (.refl a)) fun _ => ?_) fun _ => no
    have rest (ok : Bool) : Ends (fun y => ∀ z ∈ y, Stays a z.2) (if ¬ ok ∨ r.request.1 ≠ [] then a.drop .nothing else do
        let th ← want (.hash (.view a.th r (only (taggers a.t a.depth) list)))
        let y ← a.inner i D l (← a.coins i r.sid) a.th th 0 (.inr (.reply r handed tags))
        let a := { a with th := th, past := r :: a.past, memory := y.2 }
        match y.1.1 with
        | .sent b => do
          let last := i ∉ a.t.signers ∧ commits a.memory
          let z ← want (.close .view th (taggers a.t a.depth) last (a.bytes i D b (← want (.seeds a.source a.first)) y.1.2))
          pure (some (.sealed z, { a with live := ¬ last }))
        | .complaint j => a.drop (.complaint j)
        | _ => if ready a.memory then pure (some (.nothing, a)) else a.drop .nothing) := by
      refine .ite (fun _ => drop (.refl a)) fun _ => .then fun th => .then fun _ => (inner ..).bind fun y hy => ?_
      have st : Stays a { a with th := th, past := r :: a.past, memory := y.2 } := ⟨rfl, rfl, fun u => ⟨depth_ne.2 (hy u), rfl, rfl⟩⟩
      dsimp only; split
      exacts [.then fun _ => .then fun _ => yes ⟨rfl, rfl, st.deep⟩, drop st, .ite (fun _ => yes st) fun _ => drop st]
    exact .ite (fun _ => .then rest) fun _ => .then rest
  | handed marks => exact .ite (fun _ => .then fun _ => drop (.refl a)) fun _ => no
  | stop => exact .ite (fun _ => .ite (fun _ => no) fun _ => .then fun _ => .then fun _ => .then fun _ => drop (.refl a)) fun _ => no
  | sign k r =>
    refine .ite (fun _ => ?_) fun _ => no
    unfold Proc.sign; split
    swap
    · exact no
    refine .then fun _ => (inner ..).bind fun y hy => .ret fun z m => ?_
    split_ifs at m <;> cases m; exact ⟨rfl, rfl, fun u => ⟨depth_ne.2 (hy u), rfl, rfl⟩⟩
  | online k v tags =>
    dsimp only; unfold Proc.online; split
    swap
    · exact no
    split
    swap
    · exact no
    exact .then fun _ => (inner ..).bind fun y hy => yes ⟨rfl, rfl, fun u => ⟨depth_ne.2 (hy u), rfl, rfl⟩⟩
variable {o : Tables G} {s : Store G × Desk G V} {i j : Party G} {p : ℕ} {t : Task G}
/-- An input is refused, or one process steps. -/
theorem give_cases (x : Input G V) : stepAt D o s i (.inr (.give p x)) = ((.nothing, none), s.2) ∨ ∃ a w b, s.2.procs p = some a ∧ Stays a b ∧
    eval (fun y => eval o (Want.real i s.1.2.1 s.1.2.2 y)) (a.take i D s.1.1 s.2.armed x) = some (w, b) ∧
    stepAt D o s i (.inr (.give p x)) = ((w, if b.depth = 0 then none else some (b.t, b.rid, a.age)),
      { s.2 with procs := update s.2.procs p (some { b with age := if b.depth = 0 then 0 else a.age + 1 }) }) := by
  rw [stepAt, eval_via, Desk.step]
  cases e : s.2.procs p with
  | none => exact .inl rfl
  | some a =>
    dsimp only; rw [eval_bind]
    have := (take_stays (D := D) a i s.1.1 s.2.armed x).1 fun y => eval o (Want.real i s.1.2.1 s.1.2.2 y)
    cases e' : eval _ (a.take i D s.1.1 s.2.armed x) with
    | none => exact .inl rfl
    | some y => exact .inr ⟨a, y.1, y.2, rfl, this y e', e', rfl⟩
theorem start_cases (u) : stepAt D o s i (.inr (.start p t u)) = ((.nothing, none), s.2) ∨ s.2.procs p = none ∧ ∃ y,
    stepAt D o s i (.inr (.start p t u)) = ((.nonce y, none), { s.2 with procs := update s.2.procs p (some { t := t, source := u, nonce := y }) }) := by
  rw [stepAt, eval_via, Desk.step]
  split_ifs with h
  · exact .inr ⟨h.1, _, eval_map ..⟩
  · exact .inl rfl
theorem copy_eq (p') : stepAt D o s i (.inr (.copy p p')) =
    ((.nothing, none), if s.2.procs p' = none then { s.2 with procs := update s.2.procs p' (s.2.procs p) } else s.2) := rfl
theorem sign_eq (r) : stepAt D o s i (.inl (.sign r)) = ((.nothing, none), { s.2 with armed := r :: s.2.armed }) := rfl
theorem ages_cons (w : Log (layered D)) (run x) (y : Said G) (rid) : ages (w.add (.step i run x y [])) j rid =
    ((y.2.filter fun z => i = j ∧ z.2.1 = rid).map (·.2.2)).toList ++ ages w j rid := by
  obtain ⟨u, _ | ⟨t, r, n⟩⟩ := y
  · rfl
  · by_cases h : i = j ∧ r = rid <;> simp [ages, Log.add, h, Option.filter]

variable (t) (E : Finset (Party G)) (r : Request (types G V)) (w₀ : Config (layered D)) in
/-- What holds between the moves of the network. E lists the machines that may be copied, r is the one request, and w₀ is the state at the start. -/
structure Kept (z : Both D) : Prop where
  fell : ∀ i, z.w.log.Corrupt i ↔ (z.d i).isSome
  pub : z.w.log.pub = w₀.log.pub
  store : ∀ i, (z.held i).1 = (w₀.state i).1 ∧ (z.w.state i).1 = (w₀.state i).1
  tasks : ∀ i p, ∀ a ∈ (z.held i).2.procs p, a.t = t
  marks : ∀ i run x y t' rid n l, .step i run x (y, some (t', rid, n)) l ∈ z.w.log.events → t' = t
  asked : ∀ i run x, z.w.log.Started i run x → x = .sign r ∧ (z.held i).2.armed ≠ []
  alone : ∀ i ∉ E, ∀ p ≠ 0, (z.held i).2.procs p = none
  line : ∀ g ∉ E, ¬ (z.d g).isSome → ∀ rid, (ages z.w.log g rid).Nodup ∧
    ∀ k ∈ ages z.w.log g rid, ∃ a ∈ (z.held g).2.procs 0, a.depth ≠ 0 ∧ k < a.age
variable {E : Finset (Party G)} {r : Request (types G V)} {w₀ : Config (layered D)} {z : Both D} {run : ℕ}
/-- The inputs that the network gives. -/
def Fair (t : Task G) (E : Finset (Party G)) (r : Request (types G V)) (i : Party G) : Command (types G V) ⊕ Order G V → Prop
  | .inl x => x = .sign r | .inr (.start p t' _) => p = 0 ∧ t' = t | .inr (.copy _ p') => i ∈ E ∧ p' ≠ 0 | .inr (.give ..) => True
theorem Kept.fall (h : Kept t E r w₀ z) (hi : ¬ (z.d i).isSome) : Kept t E r w₀ (z.fell i) := by
  have tk (j) : ((z.fell i).d j).isSome ↔ j = i ∨ (z.d j).isSome := by
    by_cases u : j = i
    · subst u; simp [Both.fell]
    · simp only [Both.fell, update_of_ne u, u, false_or]
  refine ⟨fun j => ?_, h.pub, fun j => ⟨held_fell hi ▸ (h.store j).1, (h.store j).2⟩, fun j => held_fell hi ▸ h.tasks j,
    fun _ _ _ _ _ _ _ _ m => (List.mem_cons.1 m).elim nofun (h.marks _ _ _ _ _ _ _ _),
    fun j run x ⟨_, _, m⟩ => held_fell hi ▸ h.asked j run x ⟨_, _, (List.mem_cons.1 m).resolve_left nofun⟩, fun j => held_fell hi ▸ h.alone j,
    fun g u v => held_fell hi ▸ h.line g u fun e => v ((tk g).2 (.inr e))⟩
  rw [tk, ← h.fell]
  exact List.mem_cons.trans (or_congr_left ⟨fun u => by injection u, fun u => u ▸ rfl⟩)
theorem Kept.after (h : Kept t E r w₀ z) {x} (hx : Fair t E r i x) : Kept t E r w₀ (z.after o i run x) := by
  have mem {e} (m : e ∈ (z.after o i run x).w.log.events) : e = .step i run x (stepAt D o (z.held i) i x).1 [] ∨ e ∈ z.w.log.events := by
    rw [events_after] at m; split_ifs at m
    exacts [.inr m, List.mem_cons.1 m]
  have key : (∀ p, ∀ a ∈ (stepAt D o (z.held i) i x).2.procs p, a.t = t) ∧ (∀ y ∈ (stepAt D o (z.held i) i x).1.2, y.1 = t) ∧
      (((z.held i).2.armed ≠ [] ∨ x.isLeft) → (stepAt D o (z.held i) i x).2.armed ≠ []) ∧ (i ∉ E → (∀ p ≠ 0, (stepAt D o (z.held i) i x).2.procs p = none) ∧
      (∀ a ∈ (z.held i).2.procs 0, a.depth ≠ 0 → ∃ b ∈ (stepAt D o (z.held i) i x).2.procs 0, b.depth ≠ 0 ∧ a.age ≤ b.age) ∧
      ∀ y ∈ (stepAt D o (z.held i) i x).1.2, ∃ a ∈ (z.held i).2.procs 0, y.2.2 = a.age ∧ ∃ b ∈ (stepAt D o (z.held i) i x).2.procs 0, b.depth ≠ 0 ∧ a.age < b.age) := by
    have same {y : Said G × Desk G V} (e : y.1.2 = none) (e' : y.2.procs = (z.held i).2.procs) (e'' : ((z.held i).2.armed ≠ [] ∨ x.isLeft) → y.2.armed ≠ []) :
        (∀ p, ∀ a ∈ y.2.procs p, a.t = t) ∧ (∀ y' ∈ y.1.2, y'.1 = t) ∧ (((z.held i).2.armed ≠ [] ∨ x.isLeft) → y.2.armed ≠ []) ∧ (i ∉ E → (∀ p ≠ 0, y.2.procs p = none) ∧
        (∀ a ∈ (z.held i).2.procs 0, a.depth ≠ 0 → ∃ b ∈ y.2.procs 0, b.depth ≠ 0 ∧ a.age ≤ b.age) ∧
        ∀ y' ∈ y.1.2, ∃ a ∈ (z.held i).2.procs 0, y'.2.2 = a.age ∧ ∃ b ∈ y.2.procs 0, b.depth ≠ 0 ∧ a.age < b.age) := by
      rw [e, e']; exact ⟨h.tasks i, nofun, e'', fun u => ⟨h.alone i u, fun a m v => ⟨a, m, v, le_rfl⟩, nofun⟩⟩
    rcases x with x | ⟨p, t', u⟩ | ⟨p, p'⟩ | ⟨p, x⟩
    · obtain rfl : x = .sign r := hx
      exact same rfl rfl fun _ => List.cons_ne_nil _ _
    · obtain ⟨rfl, rfl⟩ := hx
      rcases start_cases (D := D) (o := o) (s := z.held i) (i := i) (p := 0) (t := t') u with e | ⟨n, y, e⟩ <;> rw [e]
      · exact same rfl rfl fun u => u.resolve_right nofun
      refine ⟨fun p a m => ?_, nofun, fun u => u.resolve_right nofun, fun u => ⟨fun p v => (update_of_ne v ..).trans (h.alone i u p v), fun a m => by simp [n] at m, nofun⟩⟩
      by_cases v : p = 0
      · subst v; simp only [update_self] at m; cases m; rfl
      · simp only [update_of_ne v] at m; exact h.tasks i p a m
    · rw [copy_eq]; split_ifs
      swap
      · exact same rfl rfl fun u => u.resolve_right nofun
      refine ⟨fun q a m => ?_, nofun, fun u => u.resolve_right nofun, fun u => absurd hx.1 u⟩
      by_cases v : q = p'
      · subst v; simp only [update_self] at m; exact h.tasks i p a m
      · simp only [update_of_ne v] at m; exact h.tasks i q a m
    · rcases give_cases (D := D) (o := o) (s := z.held i) (i := i) (p := p) x with e | ⟨a, w, b, ha, st, -, e⟩ <;> rw [e]
      · exact same rfl rfl fun u => u.resolve_right nofun
      have bt : b.t = t := st.t.trans (h.tasks i p a ha)
      refine ⟨fun q a' m => ?_, fun y m => ?_, fun u => u.resolve_right nofun, fun u => ?_⟩
      · by_cases v : q = p
        · subst v; simp only [update_self] at m; cases m; exact bt
        · simp only [update_of_ne v] at m; exact h.tasks i q a' m
      · dsimp only at m; split_ifs at m <;> cases m; exact bt
      obtain rfl : p = 0 := by_contra fun v => by rw [h.alone i u p v] at ha; cases ha
      refine ⟨fun p v => (update_of_ne v ..).trans (h.alone i u p v), fun a' m v => ?_, fun y m => ?_⟩
      · cases ha.symm.trans m
        exact ⟨{ b with age := if b.depth = 0 then 0 else a.age + 1 }, by simp, (st.deep v).1, by dsimp only; rw [if_neg (st.deep v).1]; omega⟩
      · dsimp only at m; split_ifs at m with v <;> cases m
        exact ⟨a, ha, rfl, { b with age := if b.depth = 0 then 0 else a.age + 1 }, by simp, v, by dsimp only; rw [if_neg v]; omega⟩
  obtain ⟨k₁, k₂, k₃, k₄⟩ := key
  refine ⟨fun j => ?_, ?_, fun j => ⟨?_, ?_⟩, fun j => ?_, fun _ _ _ _ _ _ _ _ m => (mem m).elim (fun e => ?_) (h.marks _ _ _ _ _ _ _ _),
    fun j run' y ⟨_, _, m⟩ => ?_, fun j u => ?_, fun g u v rid => ?_⟩
  · rw [taken_after, ← h.fell]
    exact ⟨fun m => (mem m).resolve_left nofun, fun m => later_after.events.subset m⟩
  · rw [← h.pub]; unfold Both.after; dsimp only; split_ifs <;> rfl
  · rw [held_after]; split_ifs with u
    exacts [u ▸ (h.store i).1, (h.store j).1]
  · unfold Both.after; dsimp only; split_ifs
    · exact (h.store j).2
    · by_cases u : j = i
      · subst u; simp only [update_self]; exact (h.store j).1
      · simp only [update_of_ne u]; exact (h.store j).2
  · rw [held_after]; split_ifs
    exacts [k₁, h.tasks j]
  · injection e with _ _ _ e; exact k₂ _ (congrArg Prod.snd e).symm
  · rw [held_after]
    rcases mem m with e | m
    · injection e with e₁ _ e₃; subst e₁ e₃
      exact ⟨hx, by rw [if_pos rfl]; exact k₃ (.inr rfl)⟩
    · refine ⟨(h.asked j run' y ⟨_, _, m⟩).1, ?_⟩
      split_ifs with u
      exacts [k₃ (.inl (u ▸ (h.asked j run' y ⟨_, _, m⟩).2)), (h.asked j run' y ⟨_, _, m⟩).2]
  · rw [held_after]; split_ifs with v
    exacts [(k₄ (v ▸ u)).1, h.alone j u]
  · rw [taken_after] at v
    obtain ⟨nd, lt⟩ := h.line g u v rid
    rw [held_after]
    by_cases e : g = i
    · subst e
      obtain ⟨-, k₅, k₆⟩ := k₄ u
      have old (k) (m : k ∈ ages z.w.log g rid) : ∃ b ∈ (stepAt D o (z.held g) g x).2.procs 0, b.depth ≠ 0 ∧ k < b.age :=
        let ⟨a, ma, d, l⟩ := lt k m; let ⟨b, mb, d', l'⟩ := k₅ a ma d; ⟨b, mb, d', l.trans_le l'⟩
      rw [if_pos rfl, show (z.after o g run x).w.log = z.w.log.add (.step g run x (stepAt D o (z.held g) g x).1 []) by rw [Both.after, if_neg v], ages_cons]
      cases hm : (stepAt D o (z.held g) g x).1.2.filter fun z => g = g ∧ z.2.1 = rid with
      | none => exact ⟨nd, old⟩
      | some y =>
        obtain ⟨a, ma, ea, b, mb, d, l⟩ := k₆ y (Option.filter_eq_some_iff.1 hm).1
        refine ⟨List.nodup_cons.2 ⟨fun m => ?_, nd⟩, fun k m => (List.mem_cons.1 m).elim (fun e => ⟨b, mb, d, (e.trans ea).trans_lt l⟩) (old k)⟩
        obtain ⟨a', ma', -, l'⟩ := lt _ m
        cases ma.symm.trans ma'; exact l'.ne ea
    · have : ages (z.after o i run x).w.log g rid = ages z.w.log g rid := by
        unfold Both.after; dsimp only; split_ifs
        · rfl
        · rw [ages_cons]; cases (stepAt D o (z.held i) i x).1.2 <;> simp [Option.filter, Ne.symm e]
      rw [this, if_neg e]; exact ⟨nd, lt⟩
/-- A standing machine that is not copied keeps the budget. -/
theorem Kept.budget (h : Kept t E r w₀ z) (b : G.Bears (fallen z.w.log)) {g} (m : g ∈ t.signers) (u : g ∉ E) (v : ¬ z.w.log.Corrupt g) : Budget z.w.log :=
  ⟨b, fun _ _ _ _ _ rid _ _ e => ⟨g, h.marks _ _ _ _ _ _ _ _ e ▸ m, v, (h.line g u (fun x => v ((h.fell g).2 x)) rid).1⟩⟩
/-- Two steps with one number fork. -/
theorem forks {w : Log (layered D)} {x x' y y' t t' rid k run'} (h : .step i run x (y, some (t, rid, k)) [] ∈ w.events) (h' : .step i run' x' (y', some (t', rid, k)) [] ∈ w.events)
    (ne : x ≠ x') : ¬ (ages w i rid).Nodup := fun nd => by
  have pw := List.pairwise_filterMap.1 nd
  obtain ⟨m, hm, e⟩ := List.getElem_of_mem h
  obtain ⟨n, hn, e'⟩ := List.getElem_of_mem h'
  rcases lt_trichotomy m n with u | rfl | u
  · exact List.pairwise_iff_getElem.1 pw m n hm hn u k (by rw [e]; exact if_pos ⟨rfl, rfl⟩) k (by rw [e']; exact if_pos ⟨rfl, rfl⟩) rfl
  · exact ne (by rw [e] at e'; injection e')
  · exact List.pairwise_iff_getElem.1 pw n m hn hm u k (by rw [e']; exact if_pos ⟨rfl, rfl⟩) k (by rw [e]; exact if_pos ⟨rfl, rfl⟩) rfl
end MoulinMajority.Adaptive.Sealed.Witness
