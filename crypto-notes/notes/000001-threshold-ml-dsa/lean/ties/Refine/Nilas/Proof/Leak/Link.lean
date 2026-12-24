import Refine.Nilas.Proof.Leak.Model
/-! # Each move on the code follows the relay that reads its lots early -/
noncomputable section
namespace Refine.Nilas.Leaky
open Aeneas Aeneas.Std Common Rust nilas Classical Function
open Refine.Nilas.Code hiding Move State host Adversary game chance relay Below ask Moves Attacker relayed few forger mainTerms Cached
variable {Y : Setting}

/-! ## Draws stay -/
def Grows (s s' : Code.State) : Prop := ∀ ℓ x, s.runs ℓ = some x →
  ∃ x', s'.runs ℓ = some x' ∧ x'.share = x.share ∧ ∀ n d, x.nonces n = some d → x'.nonces n = some d
theorem grows_run (ℓ : ℕ) (s : Code.State) {f} (hf : ∀ r y, s.runs ℓ = some r → f r = some y →
    y.2.share = r.share ∧ ∀ n d, r.nonces n = some d → y.2.nonces n = some d) : Grows s (onRun ℓ s f).2 := by
  have same : Grows s s := fun _ x e => ⟨x, e, rfl, fun _ _ => id⟩
  unfold onRun
  split
  swap; · exact same
  next r e =>
  split_ifs
  · exact same
  split
  swap; · exact same
  next y ey =>
  intro j x e'
  by_cases c : j = ℓ
  · subst c; cases e.symm.trans e'; exact ⟨_, update_self .., hf _ _ e ey⟩
  · exact ⟨x, (update_of_ne c ..).trans e', rfl, fun _ _ => id⟩
theorem host_grows (X O) {x : Code.Move Y} {s : Code.State} (n : s.runs s.next = none)
    (hm : ∀ ℓ r w, s.runs ℓ = some r → ((∃ y, r.stage = .opened y ∧ y.share = w) ∨ ∃ y, r.stage = .signer y ∧ y.share = w) →
      r.nonces w.made.val = none) : Leaves (fun r => Grows s r.2) (Code.host X O x s) := by
  have same : Grows s s := fun _ x e => ⟨x, e, rfl, fun _ _ => id⟩
  have kept : ∀ {r : Run} {st k d v}, r.nonces k = none → (keep { r with stage := st } k d v).2.share = r.share ∧
      ∀ n e, r.nonces n = some e → (keep { r with stage := st } k d v).2.nonces n = some e := fun {r st k d v} h => by
    rcases v with ⟨_, _⟩ | _
    · exact ⟨rfl, fun n e c => (update_of_ne (by rintro rfl; cases h.symm.trans c) ..).trans c⟩
    · exact ⟨rfl, fun _ _ => id⟩
  cases x with
  | point x => exact fun _ => same
  | offer p l i =>
    simp only [Code.host]; split
    swap; · exact same
    split_ifs
    swap; · exact same
    refine fun _ _ => ?_
    show Grows s (Prod.snd _)
    split
    · exact fun j x e => ⟨x, (update_of_ne (by rintro rfl; cases n.symm.trans e) ..).trans e, rfl, fun _ _ => id⟩
    · exact same
    · exact same
  | «open» ℓ r τ =>
    show Grows s (Prod.snd _); split
    swap; · exact same
    refine grows_run _ _ fun r y _ e => ?_
    unfold «open» at e; split at e
    · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 e
      rcases v with ⟨_, _⟩ | _ <;> exact ⟨rfl, fun _ _ => id⟩
    · cases e; exact ⟨rfl, fun _ _ => id⟩
  | commit ℓ =>
    refine fun _ _ => grows_run _ _ fun r y er e => ?_
    unfold commit at e; split at e
    · next w ew => obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact kept (hm ℓ r _ er (.inl ⟨w, ew, rfl⟩))
    · next w ew => obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact kept (hm ℓ r _ er (.inr ⟨w, ew, rfl⟩))
    · cases e; exact ⟨rfl, fun _ _ => id⟩
  | finish ℓ r =>
    refine fun rnd => ?_
    have := grows_run ℓ s (f := @finish (X O) r rnd) fun r y _ e => by
      unfold finish at e; split at e
      · obtain ⟨v, -, e⟩ := Option.bind_eq_some_iff.1 e
        rcases v with ⟨_, _⟩ | _
        · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨rfl, fun _ _ => id⟩
        · cases e; exact ⟨rfl, fun _ _ => id⟩
      · cases e; exact ⟨rfl, fun _ _ => id⟩
    show Grows s (Prod.snd _)
    split
    · next e _ => rw [e] at this; exact this
    · exact this
  | reveal ℓ n r c M =>
    have := grows_run ℓ s (f := @reveal (X O) n r c M) fun r y _ e => by
      unfold reveal at e; split at e
      · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 e
        rcases v with ⟨⟨_, _⟩ | _, _⟩ <;> exact ⟨rfl, fun _ _ => id⟩
      · cases e; exact ⟨rfl, fun _ _ => id⟩
    show Grows s (Prod.snd _)
    split
    · next e _ => rw [e] at this; exact this
    · exact this
  | answer ℓ n r =>
    refine grows_run _ _ fun r y _ e => ?_
    unfold answer at e; split at e
    · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨rfl, fun _ _ => id⟩
    · cases e; exact ⟨rfl, fun _ _ => id⟩
  | other p c M =>
    simp only [Code.host]; split
    swap; · exact same
    split_ifs
    swap; · exact same
    refine fun _ => ?_
    show Grows s (Prod.snd _)
    split <;> exact same
  | corrupt p => show Grows s (Prod.snd _); split <;> exact same
/-- The bytes that were shown are those that the runs drew. -/
def Cached (s : Code.State) (c : Spot → Option Fresh) : Prop :=
  ∀ z D, c z = some D → ∃ x, s.runs z.1 = some x ∧ (z.2.elim (some x.share) x.nonces).map (·.2) = some D
theorem Cached.grows {s s' c} (h : Cached s c) (k : Grows s s') : Cached s' c := fun ⟨ℓ, i⟩ D e => by
  obtain ⟨x, e1, e2⟩ := h _ D e
  obtain ⟨x', k1, k2, k3⟩ := k ℓ x e1
  refine ⟨x', k1, ?_⟩
  rcases i with _ | n
  · simpa only [Option.elim_none, k2] using e2
  · obtain ⟨d, e3, rfl⟩ := Option.map_eq_some_iff.1 e2
    exact congrArg (Option.map _) (k3 n d e3)
theorem Cached.noting {s} {b : Book} (h : Cached s b.shown) {l : List (ℕ × Draws)}
    (hl : ∀ u ∈ l, ∃ x, s.runs u.1 = some x ∧ u.2 = (x.share, x.nonces)) : Cached s (b.noting l).shown := fun z D e => by
  rcases Option.or_eq_some_iff.1 e with c | ⟨-, c⟩
  · obtain ⟨w, c', rfl⟩ := Option.map_eq_some_iff.1 c
    obtain ⟨d, c1, c2⟩ := Option.bind_eq_some_iff.1 c'
    obtain ⟨x, k1, k2⟩ := hl _ (lookup_mem c1)
    cases k2
    exact ⟨x, k1, congrArg (Option.map _) c2⟩
  · exact h z D c

/-! ## A run with a key is a signer -/
def Gone (t : NotesE) (m : Nilas.State Y.P Y.I) : Prop := ∀ ℓ y, t.runs ℓ = some y → Keyed m ℓ → y.stage = 2
theorem leaves_fits {t : NotesE} {ℓ fits} {f : NoteE → Code.Below Y (Said × NotesE)} {P : Said × NotesE → Prop} (a : P (none, t))
    (b : ∀ y, t.runs ℓ = some y → fits y → Leaves P (f y)) : Leaves P (onNoteE ℓ t fits f) := by
  unfold onNoteE; split
  · next y e => split; exacts [b y e (‹_ ∧ _›).2, a]
  · exact a
theorem early_stage (x : Code.Move Y) (t : NotesE) : Leaves (fun r => ∀ j y, j ≠ t.next → t.runs j = some y → y.stage = 2 →
    ∃ y', r.2.runs j = some y' ∧ y'.stage = 2) (early x t) := by
  have same : ∀ j y, j ≠ t.next → t.runs j = some y → y.stage = 2 → ∃ y', t.runs j = some y' ∧ y'.stage = 2 :=
    fun _ y _ e k => ⟨y, e, k⟩
  have up : ∀ {ℓ y} (y' : NoteE), t.runs ℓ = some y → (y.stage = 2 → y'.stage = 2) → ∀ j z, j ≠ t.next → t.runs j = some z →
      z.stage = 2 → ∃ z', update t.runs ℓ (some y') j = some z' ∧ z'.stage = 2 := fun {ℓ y} y' e k j z _ e' c => by
    by_cases d : j = ℓ
    · subst d; cases e.symm.trans e'; exact ⟨y', update_self .., k c⟩
    · exact ⟨z, (update_of_ne d ..).trans e', c⟩
  cases x with
  | point x => exact fun _ => same
  | offer p l i =>
    simp only [early]; split
    · exact fun _ _ r => by cases r; exacts [same, fun j y c e k => ⟨y, (update_of_ne c ..).trans e, k⟩]
    · exact same
  | «open» ℓ r τ =>
    refine leaves_fits same fun y e f => ?_
    have no : ∀ {p : Prop}, y.stage = 2 → p := fun c => by have := f.2; omega
    dsimp only; split; · exact up _ e no
    split; · exact up _ e no
    split; · exact up _ e no
    exact fun r => by cases r <;> exact up _ e no
  | commit ℓ => exact leaves_fits same fun y e _ _ _ r => by cases r <;> exact up _ e id
  | finish ℓ r =>
    refine leaves_fits same fun y e f => ?_
    have no : ∀ {p : Prop}, y.stage = 2 → p := fun c => by have : y.stage = 1 := f; omega
    split; · exact up _ e no
    exact fun r => by cases r <;> exact up _ e no
  | reveal ℓ n r c M =>
    refine leaves_fits same fun y e _ => ?_
    dsimp only; split; · exact up _ e id
    split; · exact up _ e id
    exact fun r => by cases r <;> exact up _ e id
  | answer ℓ n r =>
    refine leaves_fits same fun y e _ => ?_
    dsimp only; split; · exact up _ e id
    exact fun r => by cases r; exacts [up _ e (by dsimp only; split <;> exact id), up _ e id]
  | other p c M => exact fun r => by cases r <;> exact same
  | corrupt p => exact fun r => by cases r <;> exact same
theorem early_quiet (o : Nilas.Move Y.P Y.I → Bool) (x : Code.Move Y) (h : ∀ y, o y = true →
    (∃ ℓ S ds salt sum τ, y = .open ℓ S ds salt sum τ ∧ ¬ τ.Short) ∨ (∃ ℓ ops, y = .finish ℓ ops) ∧ ∀ ℓ r, x ≠ .finish ℓ r)
    (t : NotesE) : (early x t).Calls o 0 := by
  have hn : ∀ ℓ fits (f : NoteE → Code.Below Y (Said × NotesE)), (∀ r, (f r).Calls o 0) → (onNoteE ℓ t fits f).Calls o 0 := by
    intro ℓ fits f h; unfold onNoteE; split
    · split; exacts [h _, trivial]
    · trivial
  have z : ∀ {y}, (∀ ℓ S ds salt sum τ, y = .open ℓ S ds salt sum τ → τ.Short) → ((∃ ℓ ops, y = .finish ℓ ops) →
      ∃ ℓ r, x = .finish ℓ r) → (o y).toNat ≤ 0 := fun {y} a b => by
    cases e : o y; · rfl
    rcases h y e with ⟨_, _, _, _, _, _, c, d⟩ | ⟨c, d⟩
    · exact absurd (a _ _ _ _ _ _ c) d
    · obtain ⟨_, _, k⟩ := b c; exact absurd k (d _ _)
  cases x with
  | point x => exact ⟨z nofun nofun, fun _ => trivial⟩
  | offer p l i =>
    simp only [early]; split
    · exact fun _ _ => ⟨z nofun nofun, fun r => by cases r <;> trivial⟩
    · trivial
  | «open» ℓ r τ =>
    refine hn _ _ _ fun _ => ?_
    dsimp only; split; · trivial
    split; · trivial
    split; · trivial
    exact ⟨z (fun _ _ _ _ _ _ e => by cases e; exact ⟨τ.not_before.hBounds, τ.not_after.hBounds⟩) nofun,
      fun r => by cases r <;> trivial⟩
  | commit ℓ => exact hn _ _ _ fun _ _ _ => ⟨z nofun nofun, fun r => by cases r <;> trivial⟩
  | finish ℓ r =>
    refine hn _ _ _ fun _ => ?_
    split; · trivial
    exact ⟨z nofun fun _ => ⟨_, _, rfl⟩, fun r => by cases r <;> trivial⟩
  | reveal ℓ n r c M =>
    refine hn _ _ _ fun _ => ?_
    dsimp only; split; · trivial
    split; · trivial
    exact ⟨z nofun nofun, fun r => by cases r <;> trivial⟩
  | answer ℓ n r =>
    refine hn _ _ _ fun _ => ?_
    dsimp only; split; · trivial
    exact ⟨z nofun nofun, fun r => by cases r <;> trivial⟩
  | other p c M => exact ⟨z nofun nofun, fun r => by cases r <;> trivial⟩
  | corrupt p => exact ⟨z nofun nofun, fun r => by cases r <;> trivial⟩
variable (C : Calls Y) (g : Y.Table) (a : Rho × Mat) (ps : List Party)
theorem keyed_law (κ) {α : Type} (q : Code.Below Y α) (hq : q.Calls isFinish 0) : ∀ m, ∀ r ∈ (lawWith (hostAt g a κ) q m).support,
    ∀ j, Keyed r.2 j → Keyed m j := by
  induction q with
  | ret x => intro m r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact fun _ => id
  | draw l k ih => intro m r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hq b) m r hb
  | ask y k ih =>
    intro m r hr j c
    obtain ⟨w, hw, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have hy : isFinish y = false := by have := hq.1; cases e : isFinish y; rfl; rw [e] at this; cases this
    exact fixed_leaves g (leaves_through (keyed_host a hy m) _) w hw j (ih w.1 (by simpa [hy] using hq.2 w.1) w.2 r hb j c)
theorem fit_law (κ) {α : Type} (q : Code.Below Y α) (hq : q.Calls isLong 0) : ∀ m, AllFit m →
    ∀ r ∈ (lawWith (hostAt g a κ) q m).support, AllFit r.2 := by
  induction q with
  | ret x => intro m h r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
  | draw l k ih => intro m h r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hq b) m h r hb
  | ask y k ih =>
    intro m h r hr
    obtain ⟨w, hw, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have hy : isLong y = false := by have := hq.1; cases e : isLong y; rfl; rw [e] at this; cases this
    exact ih w.1 (by simpa [hy] using hq.2 w.1) w.2 (fixed_leaves g (leaves_through (fit_host a hy h) _) w hw) r hb
theorem gone_step {O s t m} (r : Rel (Y := Y) O ps s t m) (d : Tidy t) (k : Gone t m) (κ) (x : Code.Move Y) :
    ∀ v ∈ (lawWith (hostAt g a κ) (early x t) m).support, Gone v.1.2 v.2 := by
  have old : ∀ v ∈ (lawWith (hostAt g a κ) (early x t) m).support, ∀ j y, v.1.2.runs j = some y → Keyed m j → y.stage = 2 := by
    intro v hv j y e ⟨z, e1, e2⟩
    have h := r.runs j
    rw [e1] at h
    rcases e3 : t.runs j with _ | y₀
    · rw [e3] at h; cases e4 : s.runs j <;> rw [e4] at h <;> exact h.elim
    obtain ⟨y', k1, k2⟩ := lawWith_leaves _ (early_stage x t) m v hv j y₀ (by rintro rfl; cases (d.1 _ le_rfl).symm.trans e3) e3
      (k j y₀ e3 ⟨z, e1, e2⟩)
    cases k1.symm.trans e; exact k2
  by_cases c : ∃ ℓ q, x = .finish ℓ q
  swap
  · exact fun v hv j y e h => old v hv j y e (keyed_law g a κ _ (early_quiet _ x (fun y e => by
      cases y <;> cases e; exact .inr ⟨⟨_, _, rfl⟩, fun ℓ q e => c ⟨ℓ, q, e⟩⟩) t) m v hv j h)
  obtain ⟨ℓ, q, rfl⟩ := c
  intro v hv j y e h
  refine Or.elim (?_ : Keyed m j ∨ y.stage = 2) (old v hv j y e) id
  revert hv
  simp only [early, onNoteE]
  have still : ∀ {u : Said × NotesE}, v ∈ (lawWith (hostAt g a κ) (pure u : Code.Below Y _) m).support → Keyed m j ∨ y.stage = 2 :=
    fun hv => by cases (PMF.mem_support_pure_iff ..).1 hv; exact .inl h
  split
  swap; · exact still
  split
  swap; · exact still
  split
  · exact still
  intro hv
  obtain ⟨⟨w, m'⟩, hw, hv⟩ := (PMF.mem_support_bind_iff ..).1 hv
  have f := fixed_leaves g (leaves_through (keyed_finish a ℓ _ m) _) _ hw j
  cases w <;> cases (PMF.mem_support_pure_iff ..).1 hv <;> refine (f h).imp_right fun ⟨c, b⟩ => ?_ <;> subst c <;>
    cases (update_self ..).symm.trans e
  · exact if_pos (b _ rfl)
  · rfl

/-! ## The relation -/
def RelL (O : Oracles) (s : State) (b : Book) (T : Tab) (u : Nilas.Leak.Seen Y.P Y.I) : Prop := ∃ t, Rel O ps s.1 t u.1 ∧
  b.notes = t.late (fun _ => none) ∧ T = t.tab ∧ Tidy t ∧ Cached s.1 b.shown ∧ s.2 = u.2 ∧ b.lasting = ps.map (·.lasting) ∧
  Gone t u.1 ∧ AllFit u.1
theorem reads_sure {t : NotesE} (d : Tidy t) {ℓ e} (he : t.runs ℓ = some e) {z : Nilas.Run Bytes Y.P.b} (k : Ranged z)
    {c : Option ℕ → Option Fresh} (hc : ∀ i D, c i = some D → (i.elim (some (e.drawn z).1) (e.drawn z).2).map (·.2) = some D) :
    lawWith (read (lotLaw Y)) (reads ℓ c (e.late none) z) t.tab = PMF.pure (e.drawn z, t.tab) := by
  have one {β : Type} {i f back} {v : β} {π} (hv : v ∈ Set.range f) (ez : t.tab (ℓ, i) = some π)
      (h : ∀ D, c i = some D → π (invFun f v) = D) :
      lawWith (read (lotLaw Y)) ((c i).elim (lot (ℓ, i) f back v) pure) t.tab = PMF.pure (π (invFun f v), t.tab) := by
    rcases ec : c i with _ | D
    · rw [Option.elim_none]; exact lot_sure hv ez
    · rw [Option.elim_some, h D ec]; rfl
  refine (Code.lawWith_bind ..).trans ?_
  rw [one (π := e.share.2) k.1 (by simp only [NotesE.tab, he]; rfl) fun D h => Option.some.inj (hc none D h), PMF.pure_bind]
  refine (Code.lawWith_bind ..).trans ?_
  rw [each_sure _ _ _ (fun n => (e.drawn z).2 n.val) fun n => ?_, PMF.pure_bind]
  · refine congrArg (fun v => PMF.pure (v, _)) (Prod.ext rfl (funext fun n => ?_))
    dsimp only
    split_ifs with c
    · rfl
    · simp only [NoteE.drawn, d.2 ℓ e n he (not_lt.1 c), Option.bind_none]
  have hn := hc (some n.val)
  simp only [NoteE.late, NoteE.drawn, Option.elim_some] at hn ⊢
  rcases e1 : e.nonces n.val with _ | w
  · rfl
  rcases e2 : (z.nonces n.val).or ((e.spent.zip z.spent).lookup n.val) with _ | u
  · rfl
  have : (u.y, u.op) ∈ Set.range Y.nonceFrom := by
    rcases Option.or_eq_some_iff.1 e2 with a | ⟨-, a⟩
    · exact k.2.1 n _ (by rw [a]; rfl)
    · exact k.2.2 u (List.of_mem_zip (lookup_mem a)).2
  rw [e1, e2] at hn
  refine (lawWith_map' ..).trans ?_
  rw [one (π := w.2) this (by simp only [NotesE.tab, he, Option.bind_some, Option.elim_some, e1]; rfl)
    fun D h => Option.some.inj (hn D h), PMF.pure_map]; rfl
theorem run_sure {O : Oracles} {s t} {c} (d : Tidy t) (k : Cached s c) {ℓ x y z} (e1 : s.runs ℓ = some x)
    (e2 : t.runs ℓ = some y) (h : RunRel (Y := Y) O ps x y z) :
    lawWith (read (lotLaw Y)) (reads ℓ (fun i => c (ℓ, i)) (y.late none) z) t.tab = PMF.pure ((x.share, x.nonces), t.tab) := by
  rw [h.2.2.2.1.2.2.2.1]
  refine reads_sure d e2 h.2.2.2.1.2.2.2.2 fun i D e => ?_
  obtain ⟨x', k1, k2⟩ := k _ D e
  cases e1.symm.trans k1
  rw [← h.2.2.2.1.2.2.2.1]; exact k2
theorem all_sure {O : Oracles} {s t} {m : Nilas.State Y.P Y.I} {b : Book} (r : Rel O ps s t m) (d : Tidy t) (k : Cached s b.shown)
    (p : ℕ) (l : List ℕ) :
    let mine := List.zip (l.filterMap fun ℓ => (((t.late fun _ => none).runs ℓ).filter (·.p = p)).map (ℓ, ·))
      (l.filterMap fun ℓ => (m.runs ℓ).filter (·.p = p))
    let ds := l.filterMap fun ℓ => ((s.runs ℓ).filter (·.p = p)).map fun r => (r.share, r.nonces)
    lawWith (read (lotLaw Y)) (readAll b mine) t.tab = PMF.pure (ds, t.tab) ∧
      ∀ u ∈ (mine.map (·.1.1)).zip ds, ∃ x, s.runs u.1 = some x ∧ u.2 = (x.share, x.nonces) := by
  induction l with
  | nil => exact ⟨rfl, nofun⟩
  | cons ℓ l ih =>
    have h := r.runs ℓ
    simp only [List.filterMap_cons, show (t.late fun _ => none).runs ℓ = (t.runs ℓ).map (·.late none) from rfl]
    rcases e1 : s.runs ℓ with _ | x <;> rcases e2 : t.runs ℓ with _ | y <;> rcases e3 : m.runs ℓ with _ | z <;>
      rw [e1, e2, e3] at h <;> try exact h.elim
    · exact ih
    have h' : RunRel O ps x y z := h
    have q : (y.late none).p = x.p := h'.1
    by_cases a : x.p = p
    swap; · simpa only [Option.map_some, Option.filter_some, q, h'.2.1, a, decide_false, Bool.false_eq_true, if_false,
      Option.map_none] using ih
    simp only [Option.map_some, Option.filter_some, q, h'.2.1, a, decide_true, if_true, List.zip_cons_cons, List.map_cons]
    refine ⟨?_, fun u hu => (List.mem_cons.1 hu).elim (fun e => e ▸ ⟨x, e1, rfl⟩) (ih.2 u)⟩
    have i1 := ih.1
    rw [readAll] at i1 ⊢
    rw [List.mapM_cons, Code.lawWith_bind, run_sure ps d k e1 e2 h', PMF.pure_bind, Code.lawWith_bind, i1, PMF.pure_bind]; rfl
theorem made_fresh {O : Oracles} {s t} {m : Nilas.State Y.P Y.I} (r : Rel O ps s t m) (d : Tidy t) (ℓ x w) (e : s.runs ℓ = some x)
    (k : (∃ y, x.stage = .opened y ∧ y.share = w) ∨ ∃ y, x.stage = .signer y ∧ y.share = w) : x.nonces w.made.val = none := by
  have h := r.runs ℓ
  rw [e] at h
  rcases e2 : t.runs ℓ with _ | y <;> rcases e3 : m.runs ℓ with _ | z <;> rw [e2, e3] at h <;> try exact h.elim
  obtain ⟨-, -, -, ⟨-, -, -, t1, -⟩, t2, t3, -⟩ : RunRel O ps x y z := h
  have : w.made.val = z.made := by
    rcases k with ⟨u, e', rfl⟩ | ⟨u, e', rfl⟩ <;> rw [e'] at t3
    · obtain ⟨-, o, -, -, hs, -⟩ := t3; exact hs.2.2.2.2.2.2.2.2.2.2.2.1
    · obtain ⟨-, ⟨o, -, t, -, hs, -⟩, -⟩ := t3; exact hs.2.2.2.2.2.2.2.2.2.2.2.1
  rw [show x.nonces = (y.drawn z).2 from congrArg Prod.snd t1]
  simp only [NoteE.drawn, d.2 ℓ y _ e2 (t2.trans this.symm).le, Option.bind_none]

theorem follows_leak (hf : ∀ x, Follows C g a ps x) (x : Move Y) (s b T u) (r : RelL ps (C.O g a) s b T u) :
    Coupled (fun v w => v.1 = w.1 ∧ RelL ps (C.O g a) v.2 w.2.1 w.2.2.1 w.2.2.2) 1 0 (Common.fixed g (host C.X (C.O g a) x s))
      (earlyL (hostL g a (keysOf ps)) x (b, T, u)) := by
  obtain ⟨s, lk⟩ := s
  obtain ⟨m, _⟩ := u
  obtain ⟨_, c, _⟩ := b
  obtain ⟨t, r, rfl, rfl, d, k, rfl, rfl, gone⟩ := r
  dsimp only at r k gone
  rcases x with x | ℓ
  swap
  · rw [show earlyL _ (.inr ℓ) _ = readL _ (.inr ℓ) _ from PMF.bind_pure _, readL, hostL_inr, PMF.pure_bind]
    have h := r.runs ℓ
    simp only [host, show (t.late fun _ => none).runs ℓ = (t.runs ℓ).map (·.late none) from rfl]
    rcases e1 : s.runs ℓ with _ | x <;> rcases e2 : t.runs ℓ with _ | y <;> rcases e3 : m.runs ℓ with _ | z <;>
      rw [e1, e2, e3] at h <;> try exact h.elim
    · exact Coupled.pure ⟨rfl, t, r, rfl, rfl, d, k, rfl, rfl, gone⟩
    have h' : RunRel (C.O g a) ps x y z := h
    simp only [Option.map_some]
    rw [run_sure ps d k e1 e2 h', PMF.pure_map]
    refine Coupled.pure ⟨by rw [r.parties, show (y.late none).p = x.p from h'.1], t, r, rfl, rfl, d,
      Cached.noting (b := ⟨_, c, _⟩) k fun u hu => ?_, rfl, rfl, gone⟩
    cases List.mem_singleton.1 hu; exact ⟨x, e1, rfl⟩
  have code : Common.fixed g (host C.X (C.O g a) (.inl x) (s, lk)) = (onCode C g a x s).map fun v => (v.1, v.2, lk) := Code.fixed_bind ..
  by_cases hx : ∃ p, x = .corrupt p
  swap
  · have hx := fun p e => hx ⟨p, e⟩
    have f := hf x s t m r
    rw [onModel, law_below, ← PMF.map_id (onCode ..)] at f
    rw [code, earlyL_other _ hx, earlyStep_frame (hostAt g a (keysOf ps)) (e := (·, lk)) (fun y m => hostL_inl g a _ y m lk),
      early_twin (fun _ => none) _ hx d rfl, PMF.map_comp, PMF.map_comp]
    refine Coupled.map ((coupled_supp f.of_map).mono (fun u v e => ?_) le_rfl le_rfl)
    obtain ⟨⟨e1, e2⟩, hu, hv⟩ := e
    have fresh : s.runs s.next = none := by
      have := r.runs t.next
      rw [d.1 _ le_rfl] at this
      rw [r.next, ← r.counted]
      cases e : s.runs t.next
      · rfl
      · rw [e] at this; exact this.elim
    exact ⟨e1, _, e2, rfl, rfl, (lawWith_leaves _ (early_tidy d x) m v hv).1,
      k.grows (fixed_leaves g (host_grows C.X (C.O g a) fresh (made_fresh ps r d)) u hu), rfl, rfl, gone_step g a ps r d gone.1 _ x v hv,
      fit_law g a _ _ (early_quiet _ x (fun y e => by
        cases y <;> first | cases e | exact .inl ⟨_, _, _, _, _, _, rfl, of_decide_eq_true e⟩) t) m gone.2 v hv⟩
  obtain ⟨p, rfl⟩ := hx
  rw [code, show earlyL _ (.inl (.corrupt p)) _ = readL _ (.inl (.corrupt p)) _ from PMF.bind_pure _, readL, hostL_inl]
  simp only [onCode, Code.host, hostAt, Nilas.host, r.keys, r.parties, keysOf_get]
  rcases ep : ps[p]? with _ | y
  · exact (PMF.pure_map ..).symm ▸ (PMF.pure_map ..).symm ▸ (PMF.pure_bind ..).symm ▸
      Coupled.pure ⟨rfl, t, r, rfl, rfl, d, k, rfl, rfl, gone⟩
  obtain ⟨s1, s2⟩ := all_sure ps (b := ⟨t.late fun _ => none, c, ps.map (·.lasting)⟩) r d k p (List.range t.next)
  refine (PMF.pure_map ..).symm ▸ (PMF.pure_map ..).symm ▸ (PMF.pure_bind ..).symm ▸ ?_
  dsimp only
  rw [← r.counted, r.next, ← r.counted, Notes.runsOf, show (t.late fun _ => none).next = t.next from rfl, s1, PMF.pure_map]
  refine Coupled.pure ⟨?_, { t with corrupt := p :: t.corrupt }, ⟨r.sound, rfl, congrArg _ r.corrupt, congrArg _ r.noted, rfl, rfl,
    r.log, r.runs, rfl, r.coins⟩, rfl, rfl, d, Cached.noting (b := ⟨_, c, _⟩) k s2, rfl, rfl, gone⟩
  dsimp only
  rw [r.coins, List.getD_eq_getElem?_getD, List.getElem?_map, ep]; rfl
end Refine.Nilas.Leaky
