import Gyre.Adaptive.Proof.Change
import Gyre.Engine.Proof.Carry
import Gyre.Engine.Proof.OnPoly
import Gyre.Engine.Proof.Safe
/-! # In each run, a header with no points is that of a process which joined the batch -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {Q σ : Type} {R : Q → Type} {s s' : State p} {F : Finset (Party p)}

/-- Each process keeps its party, its task and its list. -/
def Keeps (s s' : State p) : Prop := ∀ (n : ℕ) (x : Proc p), s.procs[n]? = some x →
  ∃ y ∈ s'.procs[n]?, y.party = x.party ∧ y.task = x.task ∧ ∀ M, x.members = some M → y.members = some M
theorem Joined.keep {sid V} (k : Keeps s s') (h : Joined s sid V) : Joined s' sid V := fun D hd W e i hi hn => by
  obtain ⟨y, hy, a, b, c⟩ := h D hd W e i hi hn
  obtain ⟨z, hz, a', b', c'⟩ := k _ y hy
  exact ⟨z, hz, a'.trans a, b'.trans b, c' _ c⟩
theorem Joined.snoc {sid V} (e) (h₀ : V ≠ []) (h : Joined s sid V) : Joined s sid (V ++ [e]) := fun D hd W a => by
  obtain _ | ⟨x, V⟩ := V
  · exact absurd rfl h₀
  · cases (List.cons.inj a).1; exact h D hd V rfl
theorem keeps_set {n : ℕ} {x y : Proc p} (hx : s.procs[n]? = some x) (e : s'.procs = s.procs.set n y) (a : y.party = x.party) (b : y.task = x.task)
    (c : ∀ M, x.members = some M → y.members = some M) : Keeps s s' := fun m z hz => by
  by_cases h : n = m
  · subst h; cases hx.symm.trans hz
    exact ⟨y, by rw [e]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1, a, b, c⟩
  · exact ⟨z, by rw [e, List.getElem?_set_ne h]; exact hz, rfl, rfl, fun _ h => h⟩
/-- The key of the task was made by dealers that joined its key generation. -/
def KeyJoined (s : State p) (task : Task p) : Prop := ∀ name w B, task = .sign name w B → Joined s (.keygen, name.members) name.view
structure Sited (s : State p) (F : Finset (Party p)) : Prop where
  procs : ∀ x ∈ s.procs, (x.members = none → x.view = []) ∧ (∀ M, x.members = some M → Joined s (x.task, M) x.view) ∧ KeyJoined s x.task
  said : ∀ i sid V v, (i, sid, .shares V v) ∈ s.said → i ∉ F → Joined s sid V ∧ KeyJoined s sid.1
  disk : ∀ x ∈ s.disk, Joined s (.keygen, x.2.1.members) x.2.1.view
theorem Sited.change {F'} (I : Sited s F) (k : Keeps s s') (hF : F ⊆ F')
    (a : ∀ x ∈ s'.procs, x ∈ s.procs ∨
      (x.members = none → x.view = []) ∧ (∀ M, x.members = some M → Joined s (x.task, M) x.view) ∧ KeyJoined s x.task)
    (b : ∀ i sid V v, (i, sid, .shares V v) ∈ s'.said → i ∉ F' → (i, sid, .shares V v) ∈ s.said ∨ Joined s sid V ∧ KeyJoined s sid.1)
    (c : ∀ x ∈ s'.disk, Joined s (.keygen, x.2.1.members) x.2.1.view) : Sited s' F' := by
  refine ⟨fun x hx => ?_, fun i sid V v h hi => ?_, fun x hx => (c x hx).keep k⟩
  · obtain ⟨h1, h2, h3⟩ := (a x hx).elim (I.procs x) id
    exact ⟨h1, fun M e => (h2 M e).keep k, fun _ _ _ e => (h3 _ _ _ e).keep k⟩
  · obtain ⟨h1, h2⟩ := (b i sid V v h hi).elim (fun h => I.said i sid V v h fun a => hi (hF a)) id
    exact ⟨h1.keep k, fun _ _ _ e => (h2 _ _ _ e).keep k⟩
theorem keeps_same (e : s'.procs = s.procs) : Keeps s s' := fun _ x h => ⟨x, e ▸ h, rfl, rfl, fun _ h => h⟩
theorem Sited.set {n : ℕ} {x y : Proc p} (I : Sited s F) (hx : s.procs[n]? = some x) (e : s'.procs = s.procs.set n y) (a : y.party = x.party)
    (b : y.task = x.task) (c : ∀ M, x.members = some M → y.members = some M) (d : y.members = none → y.view = [])
    (f : ∀ M, y.members = some M → Joined s (x.task, M) y.view)
    (g : ∀ i sid V v, (i, sid, .shares V v) ∈ s'.said → (i, sid, .shares V v) ∈ s.said ∨ Joined s sid V ∧ KeyJoined s sid.1)
    (h : ∀ x ∈ s'.disk, Joined s (.keygen, x.2.1.members) x.2.1.view) : Sited s' F :=
  I.change (keeps_set hx e a b c) Subset.rfl (fun z hz => (List.mem_or_eq_of_mem_set (e ▸ hz)).imp id fun h => by
    subst h; exact ⟨d, b ▸ f, b ▸ (I.procs x (List.mem_of_getElem? hx)).2.2⟩) (fun i sid V v a _ => g i sid V v a) h

/-- What one step of a process can change, whatever it releases. -/
theorem step_edits {hook : Hook p Q R σ} {ω n x M mv z r z'} (hmv : ∀ n D h, mv ≠ .test n D h)
    (h : Returns (step Γ H E hook ω n x (x.task, M) mv s z) (r, s', z')) :
    (s'.procs = s.procs ∨ s'.procs = s.procs.set n { x with halted := true } ∨
      ∃ e, x.view ≠ [] ∧ s'.procs = s.procs.set n { x with view := x.view ++ [e] }) ∧
    (∀ i sid V v, (i, sid, .shares V v) ∈ s'.said → (i, sid, .shares V v) ∈ s.said ∨ sid = (x.task, M) ∧ V = x.view) ∧
    ∀ y ∈ s'.disk, y ∈ s.disk ∨ x.task = .keygen ∧ x.view ≠ [] ∧ y.2.1.members = M ∧ ∃ e, y.2.1.view = x.view ++ [e] := by
  unfold step at h
  have st := fun v note k o rho t s1 => @store_locked p Γ H E ω s (x.task, M) x.party x.view v note k o rho t s1
  rcases hn : node Γ H E ω s (x.task, M) x.party x.view with ⟨c, locked⟩
  have ne : c ≠ .stop → x.view ≠ [] := fun a e => by rw [e] at hn; cases hn; exact a rfl
  simp only [hn] at h st
  repeat' split at h
  all_goals first
    | exact absurd rfl (hmv _ _ _)
    | (first | cases returns_pure.1 h | (obtain ⟨a, e⟩ := returns_map h; cases e)
       refine ⟨?_, ?_, ?_⟩
       · first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr ⟨_, ne nofun, rfl⟩)
       · first | exact fun _ _ _ _ h => .inl h | exact fun _ _ _ _ h => (List.mem_cons.1 h).symm.imp id fun e => by cases e <;> exact ⟨rfl, rfl⟩
       · first
          | exact fun _ h => .inl h
          | (refine fun _ h => (List.mem_append.1 h).imp id fun e => ?_
             cases List.mem_singleton.1 e; exact ⟨(st _ _ _ _ _ _ _ rfl ‹_›).1, ne nofun, rfl, _, rfl⟩))
theorem Sited.step {hook : Hook p Q R σ} {ω n x M mv z r z'} (I : Sited s F) (A : Acts s n x M) (hmv : ∀ n D h, mv ≠ .test n D h)
    (h : Returns (step Γ H E hook ω n x (x.task, M) mv s z) (r, s', z')) : Sited s' F := by
  obtain ⟨a, b, c⟩ := step_edits hmv h
  obtain ⟨-, i2, i3⟩ := I.procs x (List.mem_of_getElem? A.proc)
  have i2 := i2 M A.joined
  replace b : ∀ i sid V v, (i, sid, .shares V v) ∈ s'.said → (i, sid, .shares V v) ∈ s.said ∨ Joined s sid V ∧ KeyJoined s sid.1 :=
    fun i sid V v h => (b i sid V v h).imp id fun ⟨e, e'⟩ => by rw [e, e']; exact ⟨i2, i3⟩
  replace c : ∀ y ∈ s'.disk, Joined s (.keygen, y.2.1.members) y.2.1.view := fun y hy => (c y hy).elim (I.disk y)
    fun ⟨c1, c2, c3, e, c4⟩ => by rw [c3, c4, ← c1]; exact i2.snoc e c2
  have no {y : Proc p} (e : y.members = x.members) : y.members = none → y.view = [] := fun h => by rw [e, A.joined] at h; cases h
  rcases a with a | a | ⟨e, h₀, a⟩
  · exact I.change (keeps_same a) Subset.rfl (fun _ h => .inl (a ▸ h)) (fun i sid V v a _ => b i sid V v a) c
  · exact I.set A.proc a rfl rfl (fun _ h => h) (no rfl) (fun _ h => by cases A.joined.symm.trans h; exact i2) b c
  · exact I.set A.proc a rfl rfl (fun _ h => h) (no rfl) (fun _ h => by cases A.joined.symm.trans h; exact i2.snoc e h₀) b c
theorem Sited.old {hook : Hook p Q R σ} {ω mv z r z'} (I : Sited s F) (h1 : ∀ n M, mv ≠ .deal n M) (h2 : ∀ n D h, mv ≠ .test n D h)
    (h : Returns (Engine.answer Γ H E hook ω mv (s, z)) (r, s', z')) : Sited s' F := by
  unfold Engine.answer at h
  split at h
  · rename_i he; cases he; obtain ⟨a, e⟩ := returns_map h; cases e; exact I
  · rename_i he; cases he
    dsimp only at h
    split at h
    · obtain ⟨a, e⟩ := returns_map h; cases e; exact I
    · cases returns_pure.1 h; exact I
  · rename_i he; cases he
    cases returns_pure.1 h
    refine ite_ind (P := (Sited · F)) (fun hc => I.change (fun n x hx => ⟨x, ?_, rfl, rfl, fun _ h => h⟩) Subset.rfl
      (fun y hy => (List.mem_append.1 hy).imp id fun e => ?_) (fun _ _ _ _ h _ => .inl h) I.disk) fun _ => I
    · exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1).trans hx
    · cases List.mem_singleton.1 e
      refine ⟨fun _ => rfl, nofun, ?_⟩
      rintro name w B rfl
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hc.2.2
      exact I.disk _ (stored_mem hv)
  · rename_i he; cases he
    split at h
    · cases returns_pure.1 h; exact I
    · exact absurd rfl (h1 _ _)
    · obtain ⟨hm, h⟩ | ⟨M, hm, h⟩ := elim_cases h
      · cases returns_pure.1 h; exact I
      · exact I.step ⟨by assumption, hm⟩ h2 h
theorem Sited.deal {u n x M r} (I : Sited s F) (hx : s.procs[n]? = some x) (h : Returns (deal (Q := Q) (R := R) u n x M s) (r, s')) :
    Sited s' F := by
  unfold Adaptive.deal at h
  split at h
  · rename_i hc
    obtain ⟨γ, h⟩ := returns_bind h
    cases returns_pure.1 h
    refine I.set hx rfl rfl rfl (fun _ h => by rw [hc.1] at h; cases h) nofun (fun _ _ _ _ _ e => ?_) (fun _ _ _ _ h => .inl h) I.disk
    rw [show _ = [] from (I.procs x (List.mem_of_getElem? hx)).1 hc.1] at e; cases e
  · cases returns_pure.1 h; exact I
theorem Sited.test {u n x D hd} (I : Sited s F) (hx : s.procs[n]? = some x) (h : Returns (test (Q := Q) (R := R) u n x D hd s) s') :
    Sited s' F := by
  unfold Adaptive.test at h
  obtain ⟨hm, h⟩ | ⟨M, hm, h⟩ := elim_cases h
  · cases returns_pure.1 h; exact I
  split at h
  · cases returns_pure.1 h; exact I
  obtain ⟨γ, h⟩ := returns_bind h
  cases returns_pure.1 h
  have no {y : Proc p} (e : y.members = x.members) : y.members = none → y.view = [] := fun h => by rw [e, hm] at h; cases h
  split
  · rename_i hk
    refine I.set hx rfl rfl rfl (fun _ h => h) (no rfl) (fun M' e D' h' W e' i hi hn => ?_) (fun _ _ _ _ h => .inl h) I.disk
    cases hm.symm.trans e; cases e'
    have := hk.2.2 i
    rw [if_pos hi] at this
    obtain ⟨-, k, hk1, ⟨-, a, -⟩ | ⟨m, hm, y, hy, y1, y2, y3, -⟩, -⟩ := this
    · rw [Option.mem_def.1 hk1, Option.bind_some] at hn; rw [hn] at a; cases a
    · exact ⟨y, by dsimp only; rw [Option.mem_def.1 hm]; exact hy, y1, y2, y3⟩
  · exact I.set hx rfl rfl rfl (fun _ h => h) (no rfl) ((I.procs x (List.mem_of_getElem? hx)).2.1) (fun _ _ _ _ h => .inl h) I.disk
/-- Any hook keeps the invariant, beside any rule for falls that keeps it. -/
theorem Sited.answer {hook : Inner p → Hook p Q R σ} {fix : Party p → State p → Inner p → σ → State p × Inner p}
    (hf : ∀ j s u z, Sited s u.fallen → Sited (fix j s u z).1 (fix j s u z).2.fallen) {mv u z r u' z'} (I : Sited s u.fallen)
    (h : Returns (answer Γ H E hook fix mv ((s, u), z)) (r, (s', u'), z')) : Sited s' u'.fallen := by
  have run {mv : Engine.Move p} (h1 : ∀ n M, mv ≠ .deal n M) (h2 : ∀ n D h, mv ≠ .test n D h)
      (h : Returns ((fun y => (y.1, (y.2.1, u), y.2.2)) <$> withExtra u.extra (Engine.answer Γ H E (hook u) u.coins mv (s, z)))
        (r, (s', u'), z')) : Sited s' u'.fallen := by
    obtain ⟨⟨a, b, c⟩, h', e⟩ := returns_map' h
    cases e
    exact I.old h1 h2 (returns_via h')
  have skip {r'} (h : Returns (pure (r', (s, u), z) : Act p Q R _) (r, (s', u'), z')) : Sited s' u'.fallen := by
    cases returns_pure.1 h; exact I
  cases mv with
  | fall j =>
    simp only [Adaptive.answer] at h
    split at h
    · cases returns_pure.1 h
      have J := hf j s u z I
      exact J.change (keeps_same rfl) (subset_insert _ _) (fun _ h => .inl h) (fun _ _ _ _ h _ => .inl h) J.disk
    · exact skip h
  | say j sid y =>
    simp only [Adaptive.answer] at h
    split at h
    · rename_i hc
      cases returns_pure.1 h
      exact I.change (keeps_same rfl) Subset.rfl (fun _ h => .inl h)
        (fun _ _ _ _ h hi => .inl ((List.mem_cons.1 h).resolve_left fun e => by cases e; exact hi hc.1)) I.disk
    · exact skip h
  | old mv =>
    simp only [Adaptive.answer] at h
    split at h
    · exact run (by simp) (by simp) h
    · split at h
      · obtain ⟨a, -, e⟩ := returns_map' h; exact skip (returns_pure.2 e)
      · exact run (by simp) (by simp) h
    · split at h
      · exact skip h
      · exact run (by simp) (by simp) h
    · split at h
      · exact skip h
      · rename_i x hx
        split at h
        · exact skip h
        split at h
        · obtain ⟨⟨a, b⟩, h', e⟩ := returns_map' h
          cases e; exact I.deal hx h'
        · obtain ⟨b, h', e⟩ := returns_map' h
          cases e; exact I.test hx h'
        · rename_i h1 h2
          exact run (fun _ _ e => h1 _ _ e) (fun _ _ _ e => h2 _ _ _ e) h
section
variable {Z Z' α β τ : Type} {V : Z → Type} {V' : Z' → Type}
theorem leaves_then {P : α → Prop} {P' : β → Prop} {c : Prog Z V α} {f : α → Prog Z V β} (a : Leaves P c)
    (b : ∀ x, P x → Leaves P' (f x)) : Leaves P' (c.bind f) := by
  induction c with
  | ret x => exact b x a
  | draw l k ih => exact fun x => ih x (a x)
  | ask l k ih => exact fun x => ih x (a x)
theorem leaves_host {I : τ → Prop} {k : (x : Z) → τ → Prog Z' V' (V x × τ)}
    (hk : ∀ x t, I t → Leaves (fun y => I y.2) (k x t)) (c : Prog Z V α) {t} (h : I t) : Leaves (fun y => I y.2) (c.serve k t) := by
  induction c generalizing t with
  | ret a => exact h
  | draw l c ih => exact fun b => ih b h
  | ask x c ih => exact leaves_then (hk x t h) fun y hy => ih y.1 hy
theorem leaves_aside {P : α → Prop} (ν : (z : Z') → PMF (V' z)) {c : Prog (Z ⊕ Z') (Two V V') α} (h : Leaves P c) :
    Leaves P (aside ν c) := by
  have key : ∀ T, Leaves (fun y => P y.1) (c.serve (keeps ν) T) := by
    induction c with
    | ret a => exact fun _ => h
    | draw l c ih => exact fun T b => ih b (h b) T
    | ask x c ih => exact fun T => leaves_bind_all _ fun y => ih y.1 (h y.1) y.2
  exact leaves_then (key _) fun _ h => h
end
theorem apart (Γ : Suite) : Apart Γ := fun p H E Q R g N rho t attempt 𝒜 => by
  refine leaves_bind_all _ fun ω => leaves_aside _ (leaves_mono (fun y I => Sited.said I)
    (leaves_host (I := fun y : (State p × Inner p) × Cache p × ℕ => Sited y.1.1 y.1.2.fallen)
      (fun mv ⟨⟨s, u⟩, z⟩ I => leaves_mono (fun ⟨r, ⟨s', u'⟩, z'⟩ h => Sited.answer (fun j s u z I => ?_) I h) (leaves_self _)) 𝒜
      ⟨by simp, by simp, by simp⟩))
  refine I.change (keeps_same rfl) Subset.rfl (fun _ h => .inl h) (fun _ _ _ _ h _ => .inl h) fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact I.disk y hy
end Gyre.Adaptive
