import Gyre.Engine.Proof.SchemeEffect
/-! # The log of the common game beside the state of the engine -/
noncomputable section
namespace Gyre.Engine.Scheme
open Common Common.Threshold Gyre.Circuit Classical Finset Function
variable {p : Setup} {H : Bytes → Out} {E : Rho → Mat}

def request (E : Rho → Mat) (name : Name p) (M : Members p) (m : Bytes) : Request (types p) :=
  ⟨⟨keyOf E name, committee p⟩, {j | (M j).isSome}, m, .inr M⟩
structure Logged' (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (g : Kept p E) (s : State p) : Prop where
  reached : Reached gyre H E ω s
  corrupt : ∀ i, g.1.Corrupt i ↔ i ∈ p.C
  once : ∀ i run t t', g.1.Started i run t → g.1.Started i run t' → t = t'
  mine : ∀ i run n, g.2 i run = some n → ∃ t, g.1.Started i run t ∧ ∀ c aux, t = .keygen c aux → c = committee p
  noted : ∀ i run k, g.1.Noted i run (.key k) → (∃ e ∈ s.disk, keyOf E e.2.1 = k) ∧ (g.2 i run).isSome
  heard : ∀ (n : ℕ) (x : Proc p) M name w B m, s.procs[n]? = some x → x.members = some M → x.task = .sign name w B →
    Event.message m ∈ x.view → ∃ run, g.1.Started x.party run (.sign (request E name M m))

/-- What a move of the resource does, with the reply that it gives. -/
def Did (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (x : Option (Move p)) (s : State p) (y : Seen p × State p × Unit) : Prop :=
  y.1.2 = blank y.2.1 ∧ Later gyre H E ω s y.2.1 ∧ x.elim (y.2.1 = s) fun mv => Effect mv s y.2.1
theorem leaves_and {Z α : Type} {V : Z → Type} {P P' : α → Prop} {c : Prog Z V α} (h : Leaves P c) (h' : Leaves P' c) :
    Leaves (fun a => P a ∧ P' a) c := by
  induction c with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun r => ih r (h r) (h' r)
theorem leaves_bind {Z α β : Type} {V : Z → Type} {P : α → Prop} {P' : β → Prop} {c : Prog Z V α} {f : α → Prog Z V β}
    (h : Leaves P c) (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (c >>= f) := by
  induction c with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem watch_did (ω : Coins p) (x : Option (Move p)) (s : State p) : Leaves (Did H E ω x s) (watch E H plainHook ω x (s, ())) := by
  refine leaves_mono (fun y h => ⟨h.1.1, h.2, h.1.2⟩) (leaves_and (P := fun y => y.1.2 = blank y.2.1 ∧
    x.elim (y.2.1 = s) fun mv => Effect mv s y.2.1) ?_ (watch_next ω x s))
  cases x with
  | none => exact ⟨rfl, rfl⟩
  | some mv => exact leaves_bind (answer_effect ω mv s) fun y h => ⟨rfl, h⟩
theorem Logged'.heard' (hp : p.Ok) {ω : Coins p} {g : Kept p E} {s : State p} (h : Logged' H E ω g s) {x y} (d : Did H E ω x s y)
    (n : ℕ) (x' : Proc p) (M name w B m) (a : y.2.1.procs[n]? = some x') (b : x'.members = some M) (c : x'.task = .sign name w B)
    (e : Event.message m ∈ x'.view) : (∃ run, g.1.Started x'.party run (.sign (request E name M m))) ∨ x = some (.message n m) := by
  have ext := Later.extends d.2.1
  cases x with
  | none => exact .inl (h.heard n x' M name w B m (d.2.2 ▸ a) b c e)
  | some mv =>
    rcases d.2.2.1 n x' a m e with ⟨x, hx', hm⟩ | rfl
    · obtain ⟨x'', a', g1, g2, g3, -⟩ := ext.procs n x hx'
      obtain rfl : x'' = x' := Option.some.inj (a'.symm.trans a)
      have B := (reaches p gyre gyreGood H E ω hp).2 s h.reached
      rcases hM : x.members with _ | M'
      · rw [(B.honest n x hx').2.2.1 hM] at hm; cases hm
      · obtain rfl : M' = M := Option.some.inj ((g3 M' hM).1.symm.trans b)
        exact .inl (g1 ▸ h.heard n x M' name w _ m hx' hM (g2.symm.trans c) hm)
    · exact .inr rfl
/-- A move that is no message keeps the invariant while the log stands still. -/
theorem Logged'.quiet (hp : p.Ok) {ω : Coins p} {g : Kept p E} {s : State p} (h : Logged' H E ω g s) {x y} (d : Did H E ω x s y)
    (hx : ∀ n m, x ≠ some (.message n m)) : Logged' H E ω g y.2.1 :=
  ⟨h.reached.trans d.2.1, h.corrupt, h.once, h.mine, fun i run k a =>
    ⟨(h.noted i run k a).1.imp fun _ b => ⟨(Later.extends d.2.1).disk.subset b.1, b.2⟩, (h.noted i run k a).2⟩,
    fun n x' M name w B m a b c e => (h.heard' hp d n x' M name w B m a b c e).resolve_right (hx n m)⟩
theorem started_add {w : Log (scheme p E)} {i run x o ns j r t} : (w.add (.step i run x o ns)).Started j r t ↔
    (j = i ∧ r = run ∧ .inl t = x) ∨ w.Started j r t := by
  simp only [Log.Started, Log.add, List.mem_cons, Event.step.injEq, exists_or]
  exact or_congr_left ⟨fun ⟨_, _, a, b, c, _⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨o, ns, a, b, c, rfl, rfl⟩⟩
theorem noted_add {w : Log (scheme p E)} {i run x o ns j r y} (h : (w.add (.step i run x o ns)).Noted j r y) :
    (j = i ∧ r = run ∧ y ∈ ns) ∨ w.Noted j r y := by
  obtain ⟨x', o', n, a, b⟩ := h
  rcases List.mem_cons.1 a with a | a
  · cases a; exact .inl ⟨rfl, rfl, b⟩
  · exact .inr ⟨x', o', n, a, b⟩
theorem move_start {i : Party p} {n s x j t} (h : move E i n s x = some (.start j t)) :
    ∃ c, x = .inl c ∧ ∀ k aux, c = .keygen k aux → k = committee p := by
  unfold move at h
  split at h
  · split at h
    · exact ⟨_, rfl, fun k aux e => by cases e; assumption⟩
    · cases h
  · exact ⟨_, rfl, fun _ _ e => by cases e⟩
  · exact ⟨_, rfl, fun _ _ e => by cases e⟩
  all_goals first | cases h | skip
  split at h
  · cases h; simp_all
  · cases h
theorem move_take {i : Party p} {n s x k P} (h : move E i n s x = some (.take k P)) : n.isSome := by
  unfold move at h
  split at h
  · split at h <;> cases h
  · cases h
  · obtain ⟨k, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h <;> cases h
  all_goals first | cases h | skip
  split at h
  · simp_all
  · cases h
theorem move_message {i : Party p} {n s x k m} (h : move E i n s x = some (.message k m)) : ∃ y name w B M, s.procs[k]? = some y ∧
    y.party = i ∧ y.task = .sign name w B ∧ y.members = some M ∧ x = .inl (.sign (request E name M m)) := by
  unfold move at h
  split at h
  · split at h <;> cases h
  · cases h
  · rename_i signers m' M
    obtain ⟨k, -, h'⟩ := Option.bind_eq_some_iff.1 h
    clear h
    split at h'
    · rename_i hc
      obtain ⟨y, hy, name, w, B, a, b, c, rfl, e⟩ := hc
      cases h'
      obtain rfl : signers = ({j | (M j).isSome} : Finset (Party p)) := Finset.coe_injective (by rw [e]; simp)
      exact ⟨y, name, w, B, _, hy, a, b, c, rfl⟩
    · cases h'
  all_goals first | cases h | skip
  split at h
  · cases h; simp_all
  · cases h
theorem relay_logged (hp : p.Ok) (ω : Coins p) (x : Threshold.Move (scheme p E)) (g : Kept p E) (s : State p)
    (h : Logged' H E ω g s) :
    Leaves (fun r => Logged' H E ω r.1.2 r.2.1) ((relay E H x g).serve (watch E H plainHook ω) (s, ())) := by
  cases x with
  | oracle y =>
    rcases y with y | y
    · exact h
    · simp only [relay, serve_map, serve_call]
      exact leaves_bind (watch_did ω _ s) fun y d => h.quiet hp d (by simp)
  | corrupt i => exact h
  | ideal c x =>
    simp only [relay]
    split
    · refine (congrArg _ ((serve_map ..).trans (congrArg _ (serve_call ..)))).mpr ?_
      refine leaves_bind (watch_did ω _ s) fun y d => h.quiet hp d fun n m e => ?_
      unfold guard at e
      split at e <;> cases e
    · exact h
  | step i run x =>
    simp only [relay]
    split
    swap
    · exact h
    rename_i hc
    simp only [act, serve_map, serve_seq, serve_call, serve_pure, watch, pure_bind]
    refine leaves_bind (leaves_bind (P' := fun r => ∃ y, Did H E ω (move E i (g.2 i run) (blank s) x) s y ∧ r = (((y.1.1,
      (y.1.2.disk.drop s.disk.length).map fun e => .key (keyOf E e.2.1)), if s.procs.length < y.1.2.procs.length then
        update (g.2 i) run (some s.procs.length) else g.2 i), y.2)) (watch_did ω _ s) fun y d => ⟨y, d, by simp only [blank, List.length_map]; rfl⟩) ?_
    rintro _ ⟨y, d, rfl⟩
    have ext := Later.extends d.2.1
    have keep : ∀ j r, (g.2 j r).isSome → ((update g.2 i (if s.procs.length < y.1.2.procs.length then
        update (g.2 i) run (some s.procs.length) else g.2 i)) j r).isSome := fun j r a => by
      by_cases e : j = i
      · subst e; rw [update_self]; split
        · by_cases e : r = run
          · subst e; simp
          · rwa [update_of_ne e]
        · exact a
      · rwa [update_of_ne e]
    refine ⟨h.reached.trans d.2.1, fun j => by rw [← h.corrupt]; simp [Log.Corrupt, Log.add], fun j r t t' a b => ?_,
      fun j r n a => ?_, fun j r k a => ?_, fun n x' M name w B m a b c e => ?_⟩
    · rcases started_add.1 a with ⟨rfl, rfl, rfl⟩ | a' <;> rcases started_add.1 b with ⟨b1, b2, b3⟩ | b'
      · cases b3; rfl
      · exact (hc.2 rfl _ b').elim
      · subst b1 b2 b3; exact (hc.2 rfl _ a').elim
      · exact h.once j r t t' a' b'
    · have old : ∀ {ns}, (g.2 j r).isSome → ∃ t, (g.1.add (.step i run x y.1.1 ns)).Started j r t ∧
          ∀ c aux, t = .keygen c aux → c = committee p := fun b => by
        obtain ⟨n, b⟩ := Option.isSome_iff_exists.1 b
        exact (h.mine j r n b).imp fun t c => ⟨started_add.2 (.inr c.1), c.2⟩
      dsimp only at a
      by_cases e : j = i
      swap
      · rw [update_of_ne e] at a; exact old (by simp [a])
      subst e
      rw [update_self] at a
      split at a
      swap
      · exact old (by simp [a])
      by_cases e : r = run
      swap
      · rw [update_of_ne e] at a; exact old (by simp [a])
      subst e
      rename_i grew
      rw [d.1] at grew
      have e := d.2.2
      rcases hm : move E j (g.2 j r) (blank s) x with _ | mv <;> rw [hm] at e
      · exact absurd grew (by rw [show y.2.1 = s from e]; exact lt_irrefl _)
      · rcases e.2.2 with e | ⟨j', t, rfl⟩
        · exact absurd grew (by rw [show (blank y.2.1).procs.length = _ from e]; exact lt_irrefl _)
        · obtain ⟨c, rfl, hc'⟩ := move_start hm
          exact ⟨c, started_add.2 (.inl ⟨rfl, rfl, rfl⟩), hc'⟩
    · rcases noted_add a with ⟨rfl, rfl, a⟩ | a
      swap
      · exact ⟨(h.noted j r k a).1.imp fun _ b => ⟨ext.disk.subset b.1, b.2⟩, keep j r (h.noted j r k a).2⟩
      obtain ⟨e, he, hk⟩ := List.mem_map.1 a
      rw [d.1] at he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop he)
      refine ⟨⟨e', he', by cases hk; rfl⟩, keep j r ?_⟩
      have e := d.2.2
      have ne : y.2.1.disk ≠ s.disk := fun b => by
        rw [blank, b, List.drop_of_length_le (by simp)] at he; cases he
      rcases hm : move E j (g.2 j r) (blank s) x with _ | mv <;> rw [hm] at e
      · exact absurd (congrArg State.disk e) ne
      · obtain ⟨n, P, rfl⟩ := e.2.1.resolve_left ne
        exact move_take hm
    · rcases h.heard' hp d n x' M name w B m a b c e with ⟨r, f⟩ | f
      · exact ⟨r, started_add.2 (.inr f)⟩
      · obtain ⟨z, name', w', B', M', hz, z1, z2, z3, rfl⟩ := move_message f
        obtain ⟨x'', a', g1, g2, g3, -⟩ := ext.procs n z hz
        obtain rfl : x'' = x' := Option.some.inj (a'.symm.trans a)
        obtain rfl : M' = M := Option.some.inj ((g3 M' z3).1.symm.trans b)
        have := (g2.trans z2).symm.trans c
        cases this
        exact ⟨run, started_add.2 (.inl ⟨g1.trans z1, rfl, rfl⟩)⟩
end Gyre.Engine.Scheme
