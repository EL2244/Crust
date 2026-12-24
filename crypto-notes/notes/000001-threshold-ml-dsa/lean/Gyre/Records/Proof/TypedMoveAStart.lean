import Gyre.Records.Proof.TypedMoveAOuter
/-! # The move start -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.kem.EK]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Records.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Records.State p π.bare} {b₀ : Book p.N π.bare}

theorem meaning_nonce {pub} {c : Core p π} {γ x n i j e} (h : c.meaning pub mat Γ H E γ x = some (.nonce n i j e)) : x = .nonce n i j e := by
  unfold Core.meaning at h
  split at h
  case h_7 =>
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split_ifs at h <;> cases h
  case h_11 =>
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split_ifs at h <;> simp [Option.bind_eq_some_iff] at h
  case h_13 =>
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h
  case h_16 =>
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
      split at h <;> simp at h
    · cases h
  case h_17 =>
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h
    · cases h
    · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      split_ifs at h <;> simp [Option.bind_eq_some_iff] at h
  case h_18 => obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h; cases h; rfl
  all_goals simp [Option.bind_eq_some_iff] at h
/-- The nonce of a new process gets its meaning. -/
theorem nonce_get (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) (i task ek) (nb : ¬ (r.next z.public mat Γ H E g (.nonce s.procs.length i task ek)).2.bad) :
    (r.next z.public mat Γ H E g (.nonce s.procs.length i task ek)).1.get (g.2 (.nonce s.procs.length i task ek)) = some (.nonce s.procs.length i task ek) := by
  have W := h.good.wf
  have new (i task ek) : In.nonce s.procs.length i task ek ∉ r.1.seen := fun e => lt_irrefl _ (h.asked _ _ _ _ e)
  have free : ∀ y ∈ r.1.means, ∀ i task ek, y.2 ≠ .nonce s.procs.length i task ek := by
    intro y hy i task ek e
    obtain ⟨hg, x, k, hx⟩ := W.source y hy
    have seen := (W.seen x).2 ⟨_, _, hx⟩
    rcases W.spec _ _ _ hx with ⟨γ, hm⟩ | ⟨n, i', task', ek', rfl, hm⟩
    · rw [hg, e] at hm
      exact new _ _ _ (meaning_nonce hm.symm ▸ seen)
    · have := hm _ hg
      rw [e] at this; cases this; exact new _ _ _ seen
  rw [next_plain id] at nb ⊢
  have fresh : r.1.means.find? (·.1 = g.2 (.nonce s.procs.length i task ek)) = none := by
    refine List.find?_eq_none.2 fun y hy e => nb ?_
    obtain ⟨-, x, k, hx⟩ := W.source y hy
    have := (W.lt _ _ _ hx).2.1
    rw [of_decide_eq_true e] at this
    simp only [Rec.after, Ghost.step, In.digest, new, if_false]
    exact .inr (.inr (mem_union_left _ this))
  have hm (γ) : r.1.meaning z.public mat Γ H E γ (.nonce s.procs.length i task ek) = some (.nonce s.procs.length i task ek) := if_pos free
  simp only [Rec.after, Core.after, Core.before, In.digest, new, if_false, Core.get, hm, List.find?_append]
  erw [fresh]
  simp [val, Core.route]
/-- A new process on all sides. -/
theorem Rel.born (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) (L : Later r r') (good : Good z.public mat Γ H E g r') (nb : ¬ r'.2.bad)
    (hn : ∀ n i j e, In.nonce n i j e ∈ r'.1.seen → n ≤ s.procs.length) {a a' a₀} (B : Books g z enc enc₀ s.seeds s.approved r' a a' a₀)
    {x y f} (T : Twins g z s.seeds s.approved r' s.procs.length x y f) (q : shareOf t y = some x.s1) :
    Rel mat Γ H E g z enc enc₀ { s with procs := s.procs ++ [x] } (a, r') { d with core := r'.1, book := a', faces := d.faces ++ [f] }
      { t with procs := t.procs ++ [y] } a₀ :=
  ⟨rfl, good, B, by simpa using h.length, fun n u hu => by
    rcases lt_or_ge n s.procs.length with e | e
    · rw [List.getElem?_append_left e] at hu
      obtain ⟨v, w, hv, hw, U, k⟩ := h.procs n u hu
      exact ⟨v, w, by rw [List.getElem?_append_left (h.length.1 ▸ e), hv], by rw [List.getElem?_append_left (h.length.2 ▸ e), hw],
        U.mono L, k⟩
    · rw [List.getElem?_append_right e, List.getElem?_singleton] at hu
      split_ifs at hu with e'
      cases hu
      obtain rfl : n = s.procs.length := by omega
      exact ⟨y, f, by rw [← h.length.1]; exact List.getElem?_concat_length, by rw [← h.length.2]; exact List.getElem?_concat_length, T, q⟩,
    fun n i j e hm => by simpa [Nat.lt_succ_iff] using hn n i j e hm,
    h.seeds.imp fun a _ k => ⟨k.1, L.grows.purpose k.2.1, k.2.2.1, k.2.2.2.1, fun e he => L.named (k.2.2.2.2.1 e he),
      (Option.bind_congr fun e he => congrArg (Option.bind · _) (L.still nb e (k.2.2.2.2.1 e he))).trans k.2.2.2.2.2⟩,
    h.keys, h.once, h.disk.imp fun _ _ k => k.mono L.grows List.prefix_rfl,
    h.first.imp fun _ _ k => ⟨k.1.mono L.grows, L.grows.batch k.2.1, L.grows.script k.2.2.1, k.2.2.2.1, fun o R n q =>
      ⟨L.grows.label (k.2.2.2.2 o R n q).1, (k.2.2.2.2 o R n q).2⟩⟩, h.desk⟩
/-- The task on a stored name. -/
def onName (disk : List (Held p π)) (i : Party p) (job : Job) (c : Record p π) (name : Digest) (next : Option Digest) : Code p π (Option (Duty p π)) :=
  (find disk i name).elim (pure none) fun k => do
    let d ← hash (.key k.rho k.t)
    let task ← hash (.task job k.committee (some d) next)
    pure (some ⟨job, task, k.record, k.purpose, k.committee, c, (k.rho, k.t, d), k.root, k.fit⟩)
/-- The task of a new process, before its slot is found. -/
def assign (enc : Use × Digest → Bytes) (disk : List (Held p π)) (i : Party p) (c : Record p π) (links : Sigs p π) : Job → Code p π (Option (Duty p π))
  | .sign name w B => onName disk i (.sign name w B) c name none
  | .keygen n => do
    let x ← named c
    let ok ← sound enc x.1 c links
    if c.origin = 0 ∧ c.parent = 0 ∧ ok then
      (fun task => some ⟨.keygen n, task, c, x.1, x.2, c, (0, 0, 0), 0, c.com.Fit⟩) <$> hash (.task (.keygen n) x.2 none none) else pure none
  | .reshare name n => do
    let x ← named c
    let ok ← sound enc x.1 c links
    if c.origin = name ∧ (∃ k ∈ find disk i name, c.parent = k.committee) ∧ ok then onName disk i (.reshare name n) c name (some x.2) else pure none
theorem enlist_eq (σ : Drawn p π) (disk i job c links) : enlist enc σ disk i job c links =
    assign enc disk i c links job >>= fun d => pure (d.bind fun d => if d.who.com.Ok ∧ i ∈ d.who.com.members then
      (σ.slot fun x => x.1 = i ∧ x.2.1 = d.purpose ∧ x.2.2.2 = d.who.keys i).map (d, ·) else none) := by
  cases job
  · simp only [enlist, assign, LawfulMonad.bind_assoc]
    refine bind_congr fun x => bind_congr fun ok => ?_
    split_ifs <;> rfl
  · rfl
  · simp only [enlist, assign, LawfulMonad.bind_assoc]
    refine bind_congr fun x => bind_congr fun ok => ?_
    split_ifs <;> rfl
theorem calm_onName {o} (disk : List (Held p π)) (i job c name next) : Calm o (onName disk i job c name next) :=
  .elim trivial fun _ => (calm_hash _).bind fun _ => (calm_hash _).bind fun _ => trivial
theorem calm_assign {o} (disk : List (Held p π)) (i c links job) : Calm o (assign enc disk i c links job) := by
  cases job
  · exact (calm_named _).bind fun _ => (calm_sound ..).bind fun _ => .ite (.map _ (calm_hash _)) trivial
  · exact calm_onName ..
  · exact (calm_named _).bind fun _ => (calm_sound ..).bind fun _ => .ite (calm_onName ..) trivial
theorem onName_post (F : Fine Γ z z' enc enc₀) (good : Good z.public mat Γ H E g r) {i job c name next D}
    (he : ev mat Γ H E g z b (onName (s.disk.map (·.1)) i job c name next) r = (some D, r')) (nb : ¬ r'.2.bad) :
    ∃ k e task, s.stored i name = some k ∧ D = ⟨job, task, k.1.record, k.1.purpose, k.1.committee, c, (k.1.rho, k.1.t, e), k.1.root, k.1.fit⟩ ∧
      Logged r' (.key k.1.rho k.1.t) e ∧ Logged r' (.task job k.1.committee (some e) next) task := by
  rw [onName, find_stored] at he
  rcases hk : s.stored i name with _ | k <;> rw [hk] at he
  · cases he
  obtain ⟨e, r₁, e₁, n₁, g₁, -, L₁, he⟩ := ev_step F good he nb
  obtain ⟨task, r₂, e₂, n₂, -, -, -, he⟩ := ev_step F g₁ he nb
  cases he
  exact ⟨k, e, task, rfl, rfl, (hash_post F good e₁ n₁).2.mono L₁, (hash_post F g₁ e₂ n₂).2⟩
variable (g z enc₀) in
/-- What is known of the task of a new process, and of its meaning. -/
structure Assigned (s : State p π) (r : Rec p π) (t : Records.State p π.bare) (b₀ : Book p.N π.bare) (i : Party p) (job : Job) (D : Duty p π)
    (j₀ : Records.Job p π.bare) : Prop where
  does : Does r.1 D j₀
  sound : 1 ≤ D.who.com.f ∧ Set.InjOn D.who.keys D.who.com.members ∧
    ∀ l ∈ D.who.com.members, l ∉ p.C → ∃ o, (l, D.purpose, o, D.who.keys l) ∈ s.seeds
  seated : Seated z.public D.who
  check : evR g z b₀ (j₀.fresh.elim (pure True) fun x => checkRecord enc₀ x.1 x.2 fun _ => some ())
  share : j₀.name.elim (some 0) (t.stored i) =
    some (match job with | .keygen _ => 0 | .sign name .. | .reshare name _ => ((s.stored i name).map (·.2)).getD 0)
/-- The task of a new process means a job whose checks pass below. -/
theorem assign_post (F : Fine Γ z z' enc enc₀) (good : Good z.public mat Γ H E g r) (h : Rel mat Γ H E g z enc enc₀ s (b, r') d t b₀) {i} {c : Sheet π} {links job D}
    (he : ev mat Γ H E g z b (assign enc (s.disk.map (·.1)) i (c.seated z.public) links job) r = (some D, r')) (nb : ¬ r'.2.bad) :
    ∃ j₀, Assigned g z enc₀ s r' t b₀ i job D j₀ := by
  cases job with
  | keygen =>
    obtain ⟨⟨u, a⟩, r₁, e₁, n₁, g₁, -, L₁, he⟩ := ev_step F good he nb
    obtain ⟨ok, r₂, e₂, n₂, g₂, -, L₂, he⟩ := ev_step F g₁ he nb
    split_ifs at he with q
    swap
    · cases he
    obtain ⟨lu, la⟩ := named_post F good e₁ n₁
    have form := sound_form e₂ q.2.2
    have N := names_first h.good (lu.mono L₁) (la.mono L₁) q.1 q.2.1 form
    obtain ⟨k, check⟩ := sound_post F g₁ e₂ n₂ L₂ h.good h.books N q.2.2
    cases he
    exact ⟨_, ⟨⟨_, _, rfl⟩, task_keygen h.good N.2.1 rfl (even_two_mul _) (hash_logged F g₂ _ nb), N, congrArg Prod.fst (Nat.unpair_pair ..), nofun, nofun⟩,
      k.2, form.seated, check, rfl⟩
  | sign name w B =>
    obtain ⟨k, e, task, hk, rfl, le, lt⟩ := onName_post F good he nb
    obtain ⟨-, rfl, ⟨j, a, v⟩, -, k₂, k₃, -, k₅, k₆, k₇, -, -, k₈, k₉, k₁, k₀⟩ := stored_kept h hk
    have ge := get_key h.good le
    refine ⟨_, ⟨⟨a, _, k₂, rfl⟩, task_sign h.good (held_eq k₂ k₅.2.1 (k₃ ▸ ge)) lt, k₅, ?_, nofun, fun _ q => ?_⟩, ⟨k₈, k₁, k₉⟩, k₀, trivial, ?_⟩
    · exact (congrArg Prod.fst (Nat.unpair_pair ..)).trans (congrArg (setting (.sign k.1.name w B) · (c.seated z.public).com) k₅.2.2.1)
    · cases q; exact ⟨k₃, ge, k₆, k₇⟩
    · exact (stored_eq h k₂ i).trans (by dsimp only; rw [hk]; rfl)
  | reshare name n =>
    obtain ⟨⟨u, a⟩, r₁, e₁, n₁, g₁, -, L₁, he⟩ := ev_step F good he nb
    obtain ⟨ok, r₂, e₂, n₂, g₂, -, L₂, he⟩ := ev_step F g₁ he nb
    split_ifs at he with q
    swap
    · cases he
    obtain ⟨k, e, task, hk, rfl, le, lt⟩ := onName_post F g₂ he nb
    obtain ⟨-, rfl, ⟨j, old, v⟩, -, k₂, k₃, -, k₅, k₆, k₇, -, -, k₈, k₉, k₁, k₀⟩ := stored_kept h hk
    obtain ⟨q₁, ⟨_, q₂, q₃⟩, q₄⟩ := q
    rw [find_stored, hk] at q₂
    cases q₂
    obtain ⟨lu, la⟩ := named_post F good e₁ n₁
    have form := sound_form e₂ q₄
    have N := names_next h.good (lu.mono L₁) (la.mono L₁) (q₁ ▸ k₂) (q₃ ▸ k₅.2.1) form
    obtain ⟨-, check⟩ := sound_post F g₁ e₂ n₂ L₂ h.good h.books N q₄
    have ge := get_key h.good le
    refine ⟨_, ⟨⟨old, _, _, k₂, rfl⟩, task_reshare h.good (held_eq k₂ k₅.2.1 (k₃ ▸ ge)) N.2.1 rfl (even_two_mul _) lt, k₅, ?_,
      fun _ _ _ q => by cases q; exact ⟨rfl, rfl, form.1⟩, fun _ q => ?_⟩, ⟨k₈, k₁, k₉⟩, k₀, check, ?_⟩
    · exact (congrArg Prod.fst (Nat.unpair_pair ..)).trans (congrArg (setting (.reshare k.1.name n) · (c.seated z.public).com) k₅.2.2.1)
    · cases q; exact ⟨k₃, ge, k₆, k₇⟩
    · exact (stored_eq h k₂ i).trans (by dsimp only; rw [hk]; rfl)
theorem lawR_start {i j₀ a} (hs : t.seeds.slot (· = (i, j₀.purpose, j₀.record.keys i)) = some a)
    (check : evR g z b₀ (j₀.fresh.elim (pure True) fun x => checkRecord enc₀ x.1 x.2 fun _ => some ())) (hn : t.procs.length < p.procs)
    (ok : j₀.com.Ok ∧ i ∈ j₀.com.members) (hk : ∀ n ∈ j₀.name, (t.stored i n).isSome) (hi : i ∉ p.C) :
    lawR g z (Records.drive enc₀ Γ H E (.start i j₀ fun _ => some ()) t) b₀ = (fixed (fun _ => ()) π.kem.keygen).bind fun e =>
      .pure (({ ek := some e.1, sigs := fun _ => some () }, { t with procs := t.procs ++
        [⟨i, j₀, a, e, none, 0, 0, none, 0, ∅, fun _ => none, 0, none, false, []⟩] }),
        { b₀ with signed := (i, enc₀ (.hello t.procs.length j₀ e.1)) :: b₀.signed }) := by
  simp only [Records.drive, hs]
  rw [lawR_then, lawR_calm (o := false) (.elim (.pure _) fun _ => calm_checkRecord ..), PMF.pure_bind]
  dsimp only
  rw [if_pos ⟨hn, check, ok.1, ok.2, hk⟩, lawR_closed]
  refine congrArg _ (funext fun e => ?_)
  rw [lawR_then, lawR_sign hi, PMF.pure_bind]; rfl
theorem mirrors_start (F : Fine Γ z z' enc enc₀) (i job c links) : Mirrors mat Γ H E g z z' enc enc₀ (.start i job c links) := by
  rintro s ⟨b, r⟩ d t b₀ h
  unfold mimic
  rw [law2_bind, law2_get, PMF.pure_bind]
  simp only [drive, h.desk.1, h.desk.2, enlist_eq, own_bind, LawfulMonad.bind_assoc, F.pub]
  rw [h.length.2]
  refine public_bind F h (calm_assign ..) fun D r₂ d₂ he nb L₂ h₂ _ => ?_
  rw [pure_bind, law2_bind, law2_own F (.pure _) h₂.books h₂.core, PMF.pure_bind, ev_pure, h₂.same]
  rcases D with _ | D
  · exact alike_pure fun _ => ⟨rfl, h₂⟩
  obtain ⟨j₀, A⟩ := assign_post F h.good h₂ he nb
  rw [Option.bind_some]
  by_cases q : D.who.com.Ok ∧ i ∈ D.who.com.members
  swap
  · rw [if_neg q]; exact alike_pure fun _ => ⟨rfl, h₂⟩
  rw [if_pos q]
  rcases hs : s.seeds.slot (fun x => x.1 = i ∧ x.2.1 = D.purpose ∧ x.2.2.2 = D.who.keys i) with _ | a
  · exact alike_pure fun _ => ⟨rfl, h₂⟩
  simp only [Option.map_some]
  by_cases hn : s.procs.length < p.procs
  swap
  · rw [if_pos hn, if_pos hn]; exact alike_pure fun _ => ⟨rfl, h₂⟩
  obtain ⟨⟨i', u, o, ek⟩, ha, e₁, e₂, e₃⟩ := slot_spec hs
  dsimp only at e₁ e₂ e₃
  subst i' u ek
  have hi : i ∉ p.C := by
    obtain ⟨_, -, k⟩ := twin_left h₂.seeds.flip (List.mem_of_getElem? ha)
    exact k.2.2.2.1
  have ht := A.does.task
  rw [if_neg (not_not.2 hn), if_neg (not_not.2 hn), law2_bind, law2_get, PMF.pure_bind]
  simp only [show d₂.core = r₂.1 from h₂.core, ht]
  rw [law2_bind, law2_move, lawR_start (a := a) (by rw [h₂.slot_own A.does.who.1, A.does.keys]; exact hs) A.check (h.length.1 ▸ hn) (A.does.com ▸ q)
    (fun n e => by have := A.share; rw [e, Option.elim_some] at this; rw [this]; rfl) hi, law1_closed, PMF.map_bind, PMF.bind_bind]
  refine alike_bind _ fun e => ?_
  rw [PMF.pure_map, PMF.pure_bind]
  dsimp only
  rw [law2_bind, law2_ask F (r := r₂) h₂.core, PMF.pure_bind, law1_bind, law1_ask, PMF.pure_bind]
  dsimp only
  generalize hv : val g r₂.1 (.nonce s.procs.length i D.task e.1) = v
  generalize h₃ : r₂.next z.public mat Γ H E g (.nonce s.procs.length i D.task e.1) = r₃
  have L₃ : Later r₂ r₃ := h₃ ▸ next_later F.keeps _ _
  simp only [signOn, own_bind, LawfulMonad.bind_assoc]
  rw [law1_step (o := false) (calm_hash _), ev_hash, law2_bind,
    law2_hash F (r := r₃) (by exact h₂.books) rfl, PMF.pure_bind]
  dsimp only
  have L₄ := next_later (pub := z.public) (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) F.keeps r₃ (.hash (.hello D.task (num D.who.com i) v e.1))
  by_cases nb₄ : (r₃.next z.public mat Γ H E g (.hash (.hello D.task (num D.who.com i) v e.1))).2.bad
  · exact bad_alike F nb₄ _ _
  have nb₃ := fun q => nb₄ (L₄.bad q)
  have g₃ : Good z.public mat Γ H E g r₃ := h₃ ▸ next_good F.keeps h₂.good _ (h₃ ▸ nb₃)
  have gv : r₃.1.get v = some (.nonce s.procs.length i D.task e.1) := hv ▸ h₃ ▸ nonce_get h₂ i D.task e.1 (h₃ ▸ nb₃)
  have L := L₃.trans L₄
  refine sign_bind F hi fun σ => alike_pure fun _ => ⟨rfl, h₂.born L (next_good F.keeps g₃ _ nb₄) nb₄ (fun n i' j e' hm => ?_)
    ((h₂.books.grow L).sign (m := (.hello, _)) (fun _ => List.mem_cons_of_mem _)
      ⟨D.task, _, v, e.1, _, j₀, hash_logged F g₃ _ nb₄, L₄.grows.get _ _ gv, L.grows.task ht, h.length.1 ▸ List.mem_cons_self⟩)
    ⟨hi, ⟨rfl, rfl⟩, A.does.mono L.grows, ⟨q.2, q.1, A.sound.1, A.sound.2.1, ⟨o, ha⟩, A.sound.2.2⟩, L₄.grows.get _ _ gv,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp, nofun, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, nofun,
      A.seated, nofun⟩ A.share⟩
  have := seen_next (by simp) hm
  rw [← h₃, next_plain id] at this
  rcases seen_after this with q | q
  · cases q; rfl
  · exact (h₂.asked _ _ _ _ q).le
end Gyre.Records.Typed
