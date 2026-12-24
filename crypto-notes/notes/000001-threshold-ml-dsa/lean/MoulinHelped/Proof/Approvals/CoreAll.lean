import MoulinHelped.Proof.Approvals.CoreEarly
import MoulinHelped.Proof.Approvals.CoreShort
noncomputable section
namespace MoulinHelped.Approvals.Core
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Mch
open MoulinHelped.Linking (passAt)
variable {G : Setup} {o : Oracles}

abbrev Place (G : Setup) := Party G × Transcript G
def Later (a b : Place G) : Prop := b.1 = a.1 ∧ b.2.task = a.2.task ∧ a.2.past <:+ b.2.past
def Grows (E E' : List (Place G)) : Prop := ∀ a ∈ E, ∃ b ∈ E', Later a b
def Fit (P : List (Party G × KeyInfo)) (a : Place G) : Prop := a.2.task.Ok ∧ ∀ S key K, a.2.task = .batch S key K → (a.1, key) ∈ P
def Backed (E : List (Place G)) (d : Transcript G) : Prop := ∀ j ∈ honest d.task, ∃ b ∈ E, b.1 = j ∧ b.2.task = d.task ∧
  ∃ base ≠ [], base <:+ b.2.past ∧ base <:+ d.past
variable {E E' : List (Place G)} {P P' : List (Party G × KeyInfo)} {a : Place G} {d : Transcript G} {j : Party G} {r : Broadcast G} {e : ℕ}
theorem grows_refl (E : List (Place G)) : Grows E E := fun a m => ⟨a, m, rfl, rfl, List.suffix_refl _⟩
theorem mem_set_self (h : E[e]? = some (j, d)) : a ∈ E.set e a :=
  List.mem_of_getElem? (i := e) (by simp [(List.getElem?_eq_some_iff.1 h).1])
theorem grows_set (h : E[e]? = some (j, d)) : Grows E (E.set e (j, ⟨d.task, r :: d.past⟩)) := fun a m => by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 m
  by_cases c : e = n
  · subst c; rw [h] at hn; cases hn
    exact ⟨_, mem_set_self h, rfl, rfl, List.suffix_cons _ _⟩
  · exact ⟨a, List.mem_of_getElem? (i := n) (by rw [List.getElem?_set_ne c, hn]), rfl, rfl, List.suffix_refl _⟩
theorem Fit.mono (h : Fit P a) (u : P ⊆ P') : Fit P' a := ⟨h.1, fun S key K e => u (h.2 S key K e)⟩
theorem after_batch {t : Task G} {S key K} (e : t.afterCommit = .batch S key K) : ∃ S' K', t = .batch S' key K' := by
  by_cases k : t.slots = 0
  · rw [Task.after_plain k] at e; exact ⟨S, K, e⟩
  obtain ⟨S', key', K', k', w, T, rfl⟩ := Task.packed k
  simp only [Task.afterCommit, Task.batch.injEq] at e
  obtain ⟨-, rfl, -⟩ := e
  exact ⟨_, _, rfl⟩

theorem Fit.after (hG : G.Ok) (h : Fit P a) : Fit P (a.1, a.2.afterCommit) := by
  refine ⟨by rw [Transcript.after_t]; exact h.1.after hG, fun S key K e => ?_⟩
  rw [Transcript.after_t] at e
  obtain ⟨S', K', e'⟩ := after_batch e
  exact h.2 S' key K' e'
theorem Backed.mono (h : Backed E d) (u : Grows E E') : Backed E' d := fun j m => by
  obtain ⟨b, mb, e₁, e₂, base, n, s₁, s₂⟩ := h j m
  obtain ⟨b', mb', l⟩ := u b mb
  exact ⟨b', mb', l.1.trans e₁, l.2.1.trans e₂, base, n, s₁.trans l.2.2, s₂⟩
theorem Backed.cons (h : Backed E d) : Backed E ⟨d.task, r :: d.past⟩ := fun j m => by
  obtain ⟨b, mb, e₁, e₂, base, n, s₁, s₂⟩ := h j m
  exact ⟨b, mb, e₁, e₂, base, n, s₁, s₂.trans (List.suffix_cons _ _)⟩
theorem reply_one {base : List (Broadcast G)} (n : base ≠ []) (s : base <:+ d.past) : d.reply 1 = base.reverse.getD 0 {} := by
  obtain ⟨x, e⟩ := s
  obtain ⟨y, l, e'⟩ := List.exists_cons_of_ne_nil (mt List.reverse_eq_nil_iff.1 n)
  simp only [Transcript.reply, ← e, List.reverse_append, e']; rfl

structure Inv (z : GameState G) : Prop where
  (waits : ∀ a ∈ z.1.runs, EarlyOk a) (runs : ∀ a ∈ z.2.runs, RunOk a) (first : ∀ a ∈ early z, Fit (pubs z) a)
  tags : ∀ τ ∈ z.1.tags, ∃ b ∈ early z, Later (τ.1, τ.2.1) b
  second : ∀ a ∈ late z, Fit (pubs z) a ∧ (a.2.task.attempts = 0 → Backed (early z) a.2)
  waves : ∀ y ∈ z.2.sessions, ∃ S key K ts past b, y.2.1 = ⟨.batch S key K, { request := (ts, y.2.2.1), fast := b } :: past⟩ ∧ ts ≠ [] ∧
    key.keyNo = y.1 ∧ (Task.batch S key K).Ok
  held : ∀ τ ∈ z.2.tags, ∀ S key K, τ.2.1.task = .batch S key K → (τ.1, key) ∈ pubs z
  marked : ∀ x ∈ z.2.fast.marks, ∀ S key K, x.1.2.task = .batch S key K → (x.1.1, key) ∈ pubs z
  briefs : WaitsOk z.2
theorem Inv.facts {z : GameState G} (i : Inv z) : CoreFacts z := ⟨fun a m tz j u => by
  obtain ⟨b, mb, e₁, e₂, base, n, s₁, s₂⟩ := (i.second a m).2 tz j u
  exact ⟨b, mb, e₁, e₂, fun c => n (List.suffix_nil.1 (c ▸ s₁)), by rw [reply_one n s₁, reply_one n s₂]⟩, i.waves, i.held, i.marked⟩

theorem Inv.early {w w' : World G} {s : State G} (i : Inv (w, s)) (waits : ∀ a ∈ w'.runs, EarlyOk a) (g : Grows (seen w) (seen w'))
    (first : ∀ a ∈ seen w', a ∈ seen w ∨ Fit (keys s) a) (tags : ∀ τ ∈ w'.tags, τ ∈ w.tags ∨ (τ.1, τ.2.1) ∈ seen w') : Inv (w', s) := by
  refine ⟨waits, i.runs, fun a m => (first a m).elim (i.first a) id, fun τ m => (tags τ m).elim (fun m => ?_) fun m => grows_refl _ _ m,
    fun a m => (i.second a m).imp_right fun b tz => (b tz).mono g, i.waves, i.held, i.marked, i.briefs⟩
  obtain ⟨b, mb, l⟩ := i.tags τ m
  obtain ⟨b', mb', l'⟩ := g b mb
  exact ⟨b', mb', l'.1.trans l.1, l'.2.1.trans l.2.1, l.2.2.trans l'.2.2⟩
theorem Inv.late {w : World G} {s s' : State G} (i : Inv (w, s)) (runs : ∀ a ∈ s'.runs, RunOk a) (k : keys s ⊆ keys s')
    (v : ∀ b ∈ view s', b ∈ view s ∨ b = a) (f : Fit (keys s) a) (b : a.2.task.attempts = 0 → Backed (seen w) a.2)
    (tags : ∀ τ ∈ s'.tags, τ ∈ s.tags ∨ (τ.1, τ.2.1) = a) (waves : ∀ y ∈ s'.sessions, y ∈ s.sessions ∨ ∃ S key K ts past b,
      y.2.1 = ⟨.batch S key K, { request := (ts, y.2.2.1), fast := b } :: past⟩ ∧ ts ≠ [] ∧ key.keyNo = y.1 ∧ (Task.batch S key K).Ok)
    (marks : ∀ x ∈ s'.fast.marks, x ∈ s.fast.marks ∨ x.1 = a) (briefs : WaitsOk s') : Inv (w, s') :=
  ⟨i.waits, runs, fun a m => (i.first a m).mono k, i.tags,
    fun x m => (v x m).elim (fun m => (i.second x m).imp_left (·.mono k)) fun e => e ▸ ⟨f.mono k, b⟩,
    fun y m => (waves y m).elim (i.waves y) id,
    fun τ m S key K e => (tags τ m).elim (fun m => k (i.held τ m S key K e)) fun u => by subst u; exact k (f.2 S key K e),
    fun x m S key K e => (marks x m).elim (fun m => k (i.marked x m S key K e)) fun u => by rw [u] at e ⊢; exact k (f.2 S key K e),
    briefs⟩
theorem does_at {x : Move G} {z z' : GameState G} {y} {U : (x.Reply × World G) × State G → Prop} (d : Does o x z y z')
    (h : At o U (MoulinHelped.answer Task.plan μ₀ x z.1 z.2)) : U ((y, z'.1), z'.2) :=
  at_map (U := fun r : x.Reply × GameState G => U ((r.1, r.2.1), r.2.2)) h _ d
theorem does_after {x : OnlineMove G} {z z' : GameState G} {y} {U : x.Reply × State G → Prop} (d : Does o (.online x) z y z')
    (h : At o U (State.answer realHooks x z.2)) : z'.1 = z.1 ∧ U (y, z'.2) :=
  does_at (U := fun r => r.1.2 = z.1 ∧ U (r.1.1, r.2)) d (at_map (h.mono fun _ u => ⟨rfl, u⟩))
theorem share_mem {s : State G} {S key K} (m : j ∈ honest (.batch S key K : Task G)) (h : (s.share (.batch S key K) j).isSome) :
    (j, key) ∈ keys s := by
  have c : j ∈ (Task.batch S key K : Task G).parties := by simpa [honest, Task.receivers] using (mem_sdiff.1 m).1
  simp only [State.share, if_pos c, Option.isSome_map, List.find?_isSome, decide_eq_true_eq] at h
  obtain ⟨y, my, e₁, e₂⟩ := h
  exact List.mem_map.2 ⟨y, my, Prod.ext e₁ e₂⟩
theorem step (hG : G.Ok) (x : Move G) (z : GameState G) (y) (z' : GameState G) (i : Inv z) (d : Does o x z y z') : Inv z' ∧ Moved x z y z' := by
  obtain ⟨w, s⟩ := z; obtain ⟨w', s'⟩ := z'
  cases x with
  | look => have := does_at (U := fun r => r.1.2 = w ∧ r.2 = s) d (at_pure ⟨rfl, rfl⟩); obtain ⟨rfl, rfl⟩ := this; exact ⟨i, rfl⟩
  | abort e =>
    obtain ⟨u₁, rfl, u₃, u₄⟩ := does_at d (at_stop o i.waits e)
    exact ⟨i.early u₁ (u₄ ▸ grows_refl _) (fun _ m => .inl (u₄ ▸ m)) fun _ m => .inl (u₃ ▸ m), u₄, rfl⟩
  | start j t =>
    obtain ⟨u₁, rfl, u₃, u | u⟩ := does_at d (at_start o hG i.waits j t)
    · exact ⟨i.early u₁ (u.2 ▸ grows_refl _) (fun _ m => .inl (u.2 ▸ m)) fun _ m => .inl (u₃ ▸ m), rfl, .inl u⟩
    · refine ⟨i.early u₁ (fun a m => grows_refl _ a (u.2.1 ▸ List.mem_append_left _ m)) (fun a m => ?_) fun _ m => .inl (u₃ ▸ m),
        rfl, .inr ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.1⟩⟩
      refine (List.mem_append.1 (u.2.1 ▸ m)).imp_right fun m => ?_
      rw [List.mem_singleton.1 m]
      exact ⟨u.2.2.1, fun S key K e => by subst e; exact share_mem u.2.2.2.1 u.2.2.2.2⟩
  | reply e r p =>
    obtain ⟨u₁, ⟨n, u₂, rfl, u₃⟩ | ⟨j, dg, u₂, u₃, u₄, u₅⟩⟩ := does_at d (at_reply o i.waits i.runs e r p)
    · exact ⟨i.early u₁ (u₂ ▸ grows_refl _) (fun _ m => .inl (u₂ ▸ m)) fun _ m => .inl (u₃ ▸ m), .inl ⟨n, u₂, rfl⟩⟩
    have f : Fit (keys s) (j, ⟨dg.task, r :: dg.past⟩) := i.first (j, dg) (List.mem_of_getElem? u₂)
    have g : Grows (seen w) (seen w') := u₃ ▸ grows_set u₂
    have self : (j, (⟨dg.task, r :: dg.past⟩ : Transcript G)) ∈ seen w' := u₃ ▸ mem_set_self u₂
    have i' : Inv (w', s) := i.early u₁ g (fun a m => (List.mem_or_eq_of_mem_set (u₃ ▸ m)).imp_right fun e => by rw [e]; exact f)
      fun τ m => (u₄ τ m).imp_right fun e => by rw [e]; exact self
    rcases u₅ with ⟨rfl, u₅⟩ | ⟨n, nh, en, wv, t4⟩
    · exact ⟨i', .inr ⟨j, dg, u₂, u₃, .inl ⟨rfl, u₅⟩⟩⟩
    refine ⟨i'.late en.runs (en.keys ▸ List.Subset.refl _) (fun b m => (List.mem_append.1 (en.view ▸ m)).imp_right List.mem_singleton.1)
      (f.after hG) (fun tz j' m => ?_) en.tags (fun _ m => .inl (wv ▸ m)) (fun x m => .inl (en.side ▸ m)) (en.waits i.briefs),
      .inr ⟨j, dg, u₂, u₃, .inr ⟨n, nh, en.view, en.keys, en.tags, fun x m => .inl (en.side ▸ m)⟩⟩⟩
    have k0 : dg.task.slots = 0 := Task.plain_of_tries f.1 (by simpa using tz)
    simp only [Transcript.after_plain (show (⟨dg.task, r :: dg.past⟩ : Transcript G).task.slots = 0 from k0)] at m ⊢
    rcases t4 j' m with rfl | ⟨τ, mτ, e₁, e₂⟩
    · exact ⟨_, self, rfl, rfl, _, List.cons_ne_nil _ _, List.suffix_refl _, List.suffix_refl _⟩
    · obtain ⟨b, mb, l⟩ := i.tags τ mτ
      obtain ⟨b', mb', l'⟩ := g b mb
      refine ⟨b', mb', l'.1.trans (l.1.trans e₁), l'.2.1.trans (l.2.1.trans (congrArg Transcript.task e₂ :)), dg.past, fun c => ?_,
        (e₂ ▸ l.2.2).trans l'.2.2, List.suffix_cons _ _⟩
      have := Linking.Keep.Core.passAt_pos dg.task
      rw [c] at n; simp at n; omega
  | online x =>
    cases x with
    | ora z => have := does_at (U := fun r => r.1.2 = w ∧ r.2 = s) d (at_map (at_map (at_any fun _ => ⟨rfl, rfl⟩)))
               obtain ⟨rfl, rfl⟩ := this; exact ⟨i, rfl⟩
    | look => have := does_at (U := fun r => r.1.2 = w ∧ r.2 = s) d (at_map (at_pure ⟨rfl, rfl⟩))
              obtain ⟨rfl, rfl⟩ := this; exact ⟨i, rfl⟩
    | peek e r =>
      have := does_at (U := fun r => r.1.2 = w ∧ r.2 = s) d (at_map (by
        show At o _ (State.answer realHooks (.peek e r) s)
        unfold State.answer; dsimp only; split
        exacts [at_map (at_any fun _ => ⟨rfl, rfl⟩), at_pure ⟨rfl, rfl⟩]))
      obtain ⟨rfl, rfl⟩ := this; exact ⟨i, rfl⟩
    | next e r p =>
      obtain ⟨rfl, u⟩ := does_after d (at_next o i.runs e r p)
      rcases u with ⟨n, rfl⟩ | ⟨j, dg, u₁, u₂, u₃, u₄, u₅, u₆, u₇, u₈⟩
      · exact ⟨i, rfl, .inl ⟨n, rfl⟩⟩
      have f := i.second (j, dg) (List.mem_of_getElem? u₁)
      refine ⟨i.late (a := (j, ⟨dg.task, r :: dg.past⟩)) u₃ ?_ (fun b m => List.mem_or_eq_of_mem_set (u₂ ▸ m)) f.1 (fun tz => (f.2 tz).cons) u₅
        (fun _ m => .inl (u₄ ▸ m)) (fun x m => .inl (u₆ ▸ m)) (u₇ i.briefs), rfl, .inr ⟨j, dg, u₁, u₂, ⟨u₅, fun x m => .inl (u₆ ▸ m)⟩, u₈⟩⟩
      split_ifs at u₈
      · obtain ⟨key, e, -⟩ := u₈; exact e ▸ List.subset_cons_self _ _
      · exact u₈ ▸ List.Subset.refl _
    | sign e ts m =>
      obtain ⟨rfl, u⟩ := does_after d (at_wave o i.runs e ts m)
      rcases u with ⟨n, rfl⟩ | ⟨fl, j, S, key, K, past, mu, u₁, n, en, wv⟩
      · exact ⟨i, rfl, rfl, .inl ⟨n, rfl⟩⟩
      have f := i.second _ (List.mem_of_getElem? u₁)
      refine ⟨i.late (a := (j, ⟨.batch S key K, { request := (ts, m) } :: past⟩)) en.runs (en.keys ▸ List.Subset.refl _) (fun b m => (List.mem_append.1 (en.view ▸ m)).imp_right List.mem_singleton.1)
        f.1 (fun tz => (f.2 tz).cons) en.tags (fun y m => ?_) (fun x m => .inl (en.side ▸ m)) (en.waits i.briefs), rfl, en.keys,
        .inr ⟨fl, j, _, u₁, rfl, en.view, en.tags, fun x m => .inl (en.side ▸ m)⟩⟩
      rcases List.mem_cons.1 (wv ▸ m) with rfl | m
      exacts [.inr ⟨S, key, K, ts, past, false, rfl, n, rfl, f.1.1⟩, .inl m]
    | fastSign e ts m x =>
      obtain ⟨rfl, u⟩ := does_after d (at_brief o i.runs i.briefs e ts m x)
      rcases u with ⟨n, rfl⟩ | ⟨fl, j, S, key, K, past, mu, u₁, n, en, wv⟩
      · exact ⟨i, rfl, rfl, .inl ⟨n, rfl⟩⟩
      have f := i.second _ (List.mem_of_getElem? u₁)
      refine ⟨i.late (a := (j, ⟨.batch S key K, { request := (ts, m), fast := true } :: past⟩)) en.runs (en.keys ▸ List.Subset.refl _)
        (fun b m => (List.mem_append.1 (en.view ▸ m)).imp_right List.mem_singleton.1) f.1 (fun tz => (f.2 tz).cons)
        (fun τ m => .inl (en.tags ▸ m)) (fun y m => ?_) en.marks en.waits, rfl, en.keys,
        .inr ⟨fl, j, _, u₁, rfl, en.view, fun τ m => .inl (en.tags ▸ m), en.marks⟩⟩
      rcases List.mem_cons.1 (wv ▸ m) with rfl | m
      exacts [.inr ⟨S, key, K, ts, past, true, rfl, n, rfl, f.1.1⟩, .inl m]
    | fastNext e r x =>
      obtain ⟨rfl, u⟩ := does_after d (at_onward o i.runs i.briefs e r x)
      rcases u with ⟨n, rfl⟩ | ⟨j, dg, u₁, bt, u₂, u₃, u₄, u₅, u₆, u₇, u₈⟩
      · exact ⟨i, rfl, rfl, .inl ⟨n, rfl⟩⟩
      have f := i.second (j, dg) (List.mem_of_getElem? u₁)
      refine ⟨i.late (a := (j, ⟨dg.task, r :: dg.past⟩)) u₃ (u₆ ▸ List.Subset.refl _) (fun b m => List.mem_or_eq_of_mem_set (u₂ ▸ m)) f.1
        (fun tz => (f.2 tz).cons) (fun τ m => .inl (u₅ ▸ m)) (fun y m => .inl (u₄ ▸ m)) u₇ u₈, rfl, u₆,
        .inr ⟨j, dg, u₁, ?_, u₂, fun τ m => .inl (u₅ ▸ m), u₇⟩⟩
      obtain ⟨S, key, K, e⟩ := bt; rw [e]
end MoulinHelped.Approvals.Core
namespace MoulinHelped.Approvals
theorem cored : Cored := fun _ _ hG =>
  ⟨Core.Inv, ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩, fun _ i => i.facts, Core.step hG⟩
end MoulinHelped.Approvals
