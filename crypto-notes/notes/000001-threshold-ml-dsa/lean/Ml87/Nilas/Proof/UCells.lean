import Ml87.Nilas.Proof.UCounts
import Ml87.Nilas.Proof.Steps.Cells
-- A copy of `Nilas.Proof.UCells` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Each written cell of Theorem B's box uses up a handle

A cell is written when a commitment is shown: by the box, which shows only a commitment that it holds, or by a target's
`showAs`. A target shows its share at its first Open and a nonce at its Reveal, while the box still holds them. So the cells
are at most the handles used up, at most `U (cap + 1)`. -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {α : Type}

/-! ## The box -/
/-- The handles used up: committed, and shown. -/
def spent (b : Box P U) : Finset (Handle P U) := Finset.univ.filter fun h => h ∈ b.used ∧ b.made h = none
/-- Only used handles hold commitments, and each written cell used up a handle. -/
def BoxTidy (b : Box P U) : Prop := (∀ h, b.made h ≠ none → h ∈ b.used) ∧ {p | b.cells p ≠ none}.encard ≤ (spent b).card
theorem BoxTidy.le {b : Box P U} (h : BoxTidy b) : {p | b.cells p ≠ none}.encard ≤ (U * (P.cap + 1) : ℕ) :=
  h.2.trans (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (by simp)))
theorem leaves_serve_inv {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (Inv : σ → Prop) (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (hh : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) (p : Prog Q R α) (s : σ) (hs : Inv s) :
    Leaves (fun r => Inv r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw q k ih => exact fun b => ih b s hs
  | ask x k ih => exact Hop.leaves_bind (hh x s hs) fun r hr => ih r.1 r.2 hr
theorem spent_commit {inst : DecidableEq (Handle P U)} {b : Box P U} {h : Handle P U} (hu : h ∉ b.used) (v) (k n c l) :
    spent (⟨h :: b.used, @update _ _ inst b.made h (some v), k, n, c, l⟩ : Box P U) = spent b := by
  ext h'
  simp only [spent, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons]
  by_cases e : h' = h
  · subst e; simp [hu]
  · simp [e]
theorem spent_show {inst : DecidableEq (Handle P U)} {b : Box P U} {h : Handle P U} (hu : h ∈ b.used) (hm : b.made h ≠ none)
    (k n c l) : (spent (⟨b.used, @update _ _ inst b.made h none, k, n, c, l⟩ : Box P U)).card = (spent b).card + 1 := by
  have : spent (⟨b.used, @update _ _ inst b.made h none, k, n, c, l⟩ : Box P U) = insert h (spent b) := by
    ext h'
    simp only [spent, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases e : h' = h
    · subst e; simp [hu]
    · simp [e]
  rw [this, Finset.card_insert_of_notMem (by simp [spent, hm])]
theorem encard_write {inst : DecidableEq (Label × Seed)} (c : (p : Label × Seed) → Option (Dig × p.1.Pd P.b)) (p : Label × Seed) (v) :
    {q | @update _ _ inst c p (some v) q ≠ none}.encard ≤ {q | c q ≠ none}.encard + 1 := by
  refine (Set.encard_le_encard (t := insert p {q | c q ≠ none}) fun q hq => ?_).trans (Set.encard_insert_le _ _)
  by_cases e : q = p
  · exact Or.inl e
  · exact Or.inr (by simpa [Function.update_apply, e] using hq)
theorem tidy_lateHost (J : Set (Handle P U)) (c : BoxCall P U) {b : Box P U} (hb : BoxTidy b) :
    Leaves (fun r => BoxTidy r.2) ((ShortLived.Veiled.lateHost J c b).via fun z => side P I (.inr z)) := by
  obtain ⟨h1, h2⟩ := hb
  cases c with
  | ask x n => exact leaves_via (leaves_map _ fun _ => ⟨h1, h2⟩) _
  | look x n => exact leaves_via (leaves_map _ fun _ => ⟨h1, h2⟩) _
  | note x d => exact ⟨h1, h2⟩
  | commit h x p f =>
    simp only [ShortLived.Veiled.lateHost]
    split_ifs with hu hJ
    · exact ⟨h1, h2⟩
    · refine leaves_via (leaves_bind (leaves_true _) fun v _ => ?_) _
      refine Nilas.leaves_pure ?_
      dsimp only
      refine ⟨fun h' hm => ?_, ?_⟩
      · by_cases c : h' = h
        · exact c ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (h1 h' (by simpa [Function.update_apply, c] using hm))
      · rw [spent_commit hu]; exact h2
    · refine leaves_via (leaves_bind (leaves_true _) fun w _ => leaves_bind (leaves_true _) fun v _ => ?_) _
      refine Nilas.leaves_pure ?_
      dsimp only
      refine ⟨fun h' hm => ?_, ?_⟩
      · by_cases c : h' = h
        · exact c ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (h1 h' (by simpa [Function.update_apply, c] using hm))
      · rw [spent_commit hu]; exact h2
  | «show» h =>
    simp only [ShortLived.Veiled.lateHost]
    split
    · rename_i x d body p f hm
      refine leaves_via (leaves_bind (leaves_true _) fun w _ => leaves_bind (leaves_true _) fun n _ => ?_) _
      have hmh : b.made h ≠ none := by rw [hm]; simp
      refine Nilas.leaves_pure ?_
      dsimp only
      refine ⟨fun h' hm' => ?_, ?_⟩
      · by_cases c : h' = h
        · subst c; simp at hm'
        · exact h1 h' (by simpa [Function.update_apply, c] using hm')
      · rw [spent_show (h1 h hmh) hmh]
        exact (encard_write _ _ _).trans (by push_cast; exact add_le_add h2 le_rfl)
    · exact ⟨h1, h2⟩
theorem tidy_boxed (J : Set (Handle P U)) (p : Boxed P I U α) {b : Box P U} (hb : BoxTidy b) :
    Leaves (fun r => BoxTidy r.2) (boxed P I U J p b) := by
  unfold boxed
  refine leaves_serve_inv BoxTidy _ (fun x b hb => ?_) p b hb
  rcases x with c | x
  · exact tidy_lateHost J c hb
  · exact leaves_map _ fun _ => hb
theorem tidy_showAs {b : Box P U} (hb : BoxTidy b) {ℓ k : ℕ} {h : Handle P U} (hh : handle P U ℓ k = some h) (hm : b.made h ≠ none)
    (x : Label) (d : Dig) (pad : x.Pd P.b) : Leaves (fun z => BoxTidy z.2) (showAs P I b ℓ k x d pad) := by
  obtain ⟨h1, h2⟩ := hb
  unfold showAs
  refine leaves_bind (leaves_true _) fun n _ => Nilas.leaves_pure ?_
  dsimp only
  rw [hh]
  dsimp only [Option.elim]
  refine ⟨fun h' hm' => ?_, ?_⟩
  · by_cases c : h' = h
    · subst c; simp at hm'
    · exact h1 h' (by simpa [Function.update_apply, c] using hm')
  · rw [spent_show (h1 h hm) hm]
    exact (encard_write _ _ _).trans (by push_cast; exact add_le_add h2 le_rfl)

/-! ## What the box keeps of commitments -/
/-- The box's calls that show a handle for which `A` fails. -/
def showsOut (A : Handle P U → Prop) : BoxCall P U ⊕ Point I.PK P.b → Bool
  | .inl (.show h) => decide (¬ A h)
  | _ => false
/-- The commitments held at handles outside `A` stay held. -/
def Unshown (A : Handle P U → Prop) (b b' : Box P U) : Prop := ∀ h, ¬ A h → b.made h ≠ none → b'.made h ≠ none
theorem Unshown.refl (A : Handle P U → Prop) (b : Box P U) : Unshown A b b := fun _ _ h => h
theorem Unshown.trans {A : Handle P U → Prop} {b b' b'' : Box P U} (h : Unshown A b b') (h' : Unshown A b' b'') : Unshown A b b'' :=
  fun x a m => h' x a (h x a m)
theorem holds_lateHost (J : Set (Handle P U)) (A : Handle P U → Prop) (c : BoxCall P U) (hc : showsOut (I := I) A (.inl c) = false)
    (b : Box P U) : Leaves (fun r => Unshown A b r.2) ((ShortLived.Veiled.lateHost J c b).via fun z => side P I (.inr z)) := by
  cases c with
  | ask x n => refine leaves_via ?_ _; exact leaves_map _ fun _ => Unshown.refl A b
  | look x n => refine leaves_via ?_ _; exact leaves_map _ fun _ => Unshown.refl A b
  | note x d => exact Unshown.refl A b
  | commit h x p f =>
    simp only [ShortLived.Veiled.lateHost]
    split_ifs
    · exact Unshown.refl A b
    · refine leaves_via (leaves_bind (leaves_true _) fun v _ => Nilas.leaves_pure fun h' _ m => ?_) _
      by_cases e : h' = h
      · subst e; simp
      · simpa [Function.update_apply, e] using m
    · refine leaves_via (leaves_bind (leaves_true _) fun w _ => leaves_bind (leaves_true _) fun v _ =>
        Nilas.leaves_pure fun h' _ m => ?_) _
      by_cases e : h' = h
      · subst e; simp
      · simpa [Function.update_apply, e] using m
  | «show» h =>
    have hA : A h := by simpa [showsOut] using hc
    simp only [ShortLived.Veiled.lateHost]
    split
    · refine leaves_via (leaves_bind (leaves_true _) fun w _ => leaves_bind (leaves_true _) fun n _ =>
        Nilas.leaves_pure fun h' a m => ?_) _
      by_cases e : h' = h
      · subst e; exact (a hA).elim
      · simpa [Function.update_apply, e] using m
    · exact Unshown.refl A b
theorem leaves_serve_rel {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (Rel : σ → σ → Prop)
    (trans : ∀ a b c, Rel a b → Rel b c → Rel a c) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (o : Q → Bool)
    (hh : ∀ x s, o x = false → Leaves (fun r => Rel s r.2) (h x s)) (p : Prog Q R α) (hp : p.Calls o 0) (s₀ s : σ)
    (hs : Rel s₀ s) : Leaves (fun r => Rel s₀ r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw q k ih => exact fun x => ih x (hp x) s hs
  | ask x k ih =>
    have hx : o x = false := by simpa using hp.1
    exact Hop.leaves_bind (hh x s hx) fun r hr => ih r.1 (by simpa [hx] using hp.2 r.1) r.2 (trans _ _ _ hs hr)
theorem holds_boxed (J : Set (Handle P U)) (A : Handle P U → Prop) (p : Boxed P I U α) (hp : p.Calls (showsOut A) 0)
    (b : Box P U) : Leaves (fun r => Unshown A b r.2) (boxed P I U J p b) := by
  unfold boxed
  refine leaves_serve_rel (Unshown A) (fun _ _ _ => Unshown.trans) _ (showsOut A) (fun x b hx => ?_) p hp b b (Unshown.refl A b)
  rcases x with c | x
  · exact holds_lateHost J A c hx b
  · exact leaves_map _ fun _ => Unshown.refl A b

/-! ## What a step keeps of a run -/
/-- A step of a run keeps its party and place, leaves an opened share opened, and makes or unbinds no nonce. -/
structure Shrinks (r r' : Run I.PK P.b) : Prop where
  p : r'.p = r.p
  i : r'.i = r.i
  L : r'.L = r.L
  opened : r'.opened = none → r.opened = none
  nonces : ∀ n e', r'.nonces n = some e' → ∃ e, r.nonces n = some e ∧ (e'.bound = none → e.bound = none)
theorem Shrinks.refl (r : Run I.PK P.b) : Shrinks r r := ⟨rfl, rfl, rfl, id, fun _ e h => ⟨e, h, id⟩⟩
theorem shrinks_same {β : Type} (r : Run I.PK P.b) (e : Except Abort β) : (fun y : Result I.PK P.b β => Shrinks r y.2) (e, r) :=
  Shrinks.refl r
theorem shrinks_open (S ds salt sum terms) (r : Run I.PK P.b) :
    Leaves (fun y => Shrinks r y.2) («open» P S ds salt sum terms r) := by
  unfold «open»
  refine leaves_ite (fun _ => shrinks_same ..) fun h1 => leaves_ite (fun _ => shrinks_same ..) fun _ =>
    leaves_ite (fun _ => shrinks_same ..) fun _ => leaves_ite (fun _ => shrinks_same ..) fun _ =>
    leaves_seq _ fun _ => leaves_seq _ fun _ => ?_
  exact ⟨rfl, rfl, rfl, fun h => by simp at h, fun _ e h => ⟨e, h, id⟩⟩
theorem shrinks_finish (a) (ops) (r : Run I.PK P.b) : Leaves (fun y => Shrinks r y.2) (finish P a ops r) := by
  unfold finish
  split
  · exact leaves_ite (fun _ => shrinks_same ..) fun _ => leaves_seq _ fun _ =>
      leaves_ite (fun _ => shrinks_same ..) fun _ => ⟨rfl, rfl, rfl, id, fun _ e h => ⟨e, h, id⟩⟩
  · exact shrinks_same ..
theorem shrinks_reveal (a) (n salt ds sum ctx M) (r : Run I.PK P.b) :
    Leaves (fun y => Shrinks r y.2) (reveal P a n salt ds sum ctx M r) := by
  unfold reveal
  split
  · rename_i o t e _ _ en
    refine leaves_ite (fun _ => shrinks_same ..) fun _ => leaves_ite (fun _ => shrinks_same ..) fun hb =>
      leaves_ite (fun _ => shrinks_same ..) fun _ => leaves_ite (fun _ => shrinks_same ..) fun _ =>
      leaves_seq _ fun mu => leaves_seq _ fun g => ?_
    refine ⟨rfl, rfl, rfl, id, fun k e' h => ?_⟩
    by_cases c : k = n
    · subst c
      simp only [Function.update_self, Option.some.injEq] at h
      subst h
      exact ⟨e, en, fun hb' => by simp at hb'⟩
    · exact ⟨e', by simpa [Function.update_apply, c] using h, id⟩
  · exact shrinks_same ..
theorem shrinks_answer (a) (n ops) (r : Run I.PK P.b) : Leaves (fun y => Shrinks r y.2) (answer P a n ops r) := by
  unfold answer
  split
  · rename_i o y op cm β eo en
    have keep (r' : Run I.PK P.b) (e1 : r'.p = r.p ∧ r'.i = r.i ∧ r'.L = r.L ∧ r'.opened = r.opened ∧
        r'.nonces = update r.nonces n none) : Shrinks r r' := by
      obtain ⟨ep, ei, eL, eo', en'⟩ := e1
      refine ⟨ep, ei, eL, fun h => eo' ▸ h, fun k e' h => ?_⟩
      rw [en'] at h
      by_cases c : k = n
      · subst c; simp at h
      · exact ⟨e', by simpa [Function.update_apply, c] using h, id⟩
    refine leaves_ite (fun _ => shrinks_same ..) fun _ => leaves_ite (fun _ => shrinks_same ..) fun _ =>
      leaves_seq _ fun got => leaves_ite (fun _ => keep _ ⟨rfl, rfl, rfl, rfl, rfl⟩) fun _ =>
      leaves_seq _ fun x => leaves_ite (fun _ => keep _ ⟨rfl, rfl, rfl, rfl, rfl⟩) fun _ => keep _ ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact shrinks_same ..
/-- A step of the game keeps the keys and the count, only adds corruptions, and each run shrinks. -/
structure SLess (g g' : State P I) : Prop where
  keys : g'.keys = g.keys
  next : g'.next = g.next
  corrupt : ∀ p, p ∈ g.corrupt → p ∈ g'.corrupt
  runs : ∀ ℓ r', g'.runs ℓ = some r' → ∃ r, g.runs ℓ = some r ∧ Shrinks r r'
theorem SLess.refl (g : State P I) : SLess g g := ⟨rfl, rfl, fun _ h => h, fun _ r' h => ⟨r', h, Shrinks.refl r'⟩⟩
theorem sless_onRun {β : Type} {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b β)} (hf : ∀ r, Leaves (fun y => Shrinks r y.2) (f r))
    (ℓ : ℕ) (g : State P I) : Leaves (fun y => SLess g y.2) (onRun P I ℓ g f) := by
  refine ShortLived.Layers.leaves_weaken (leaves_onRun (X := fun r y => Shrinks r y.2) ℓ g hf) fun y hy => ?_
  rcases hy with e | ⟨r, r', er, -, sr, e⟩
  · rw [e]; exact SLess.refl g
  · rw [e]
    refine ⟨rfl, rfl, fun _ h => h, fun k r'' h => ?_⟩
    by_cases c : k = ℓ
    · subst c; simp at h; subst h; exact ⟨r, er, sr⟩
    · exact ⟨r'', by simpa [Function.update_apply, c] using h, Shrinks.refl r''⟩
/-- The moves that `Nilas.Steps.boxHost` plays by the game's own step. -/
def ShowsNone : Move P I → Prop | .finish .. => True | .answer .. => True | .other .. => True | .corrupt _ => True | _ => False
theorem sless_host (a : Rho × Mat) {x : Move P I} (hx : ShowsNone x) (g : State P I) :
    Leaves (fun y => SLess g y.2) (Nilas.host P I a x g) := by
  cases x with
  | finish ℓ ops =>
    simp only [Nilas.host]
    refine Hop.leaves_bind (sless_onRun (shrinks_finish a ops) ℓ g) fun y hy => ?_
    split
    · exact leaves_bind (leaves_true _) fun _ _ => hy
    · exact hy
  | answer ℓ n ops => exact sless_onRun (shrinks_answer a n ops) ℓ g
  | other p ctx M =>
    simp only [Nilas.host]
    split
    · split_ifs
      · exact leaves_map _ fun _ => SLess.refl g
      · exact SLess.refl g
    · exact SLess.refl g
  | corrupt p =>
    simp only [Nilas.host]
    split
    · exact ⟨rfl, rfl, fun _ h => List.mem_cons_of_mem _ h, fun _ r' h => ⟨r', h, Shrinks.refl r'⟩⟩
    · exact SLess.refl g
  | _ => exact hx.elim
theorem sless_plain {x : Move P I} (hx : ShowsNone x) (s : Held P I) :
    Leaves (fun y => y.2.1 = s.1 ∧ SLess s.2 y.2.2) (Steps.plain P I U x s) :=
  leaves_via (ShortLived.Layers.leaves_fmap (ShortLived.Layers.leaves_weaken (leaves_via (sless_host s.1.1 hx s.2) _)
    fun _ h => ⟨rfl, h⟩)) _
theorem calls_viaOwnShows (A : Handle P U → Prop) (p : Code I.PK P.b α) :
    (p.via (routeOwn P I U)).Calls (showsOut (I := I) A) 0 := by
  have := Prog.Calls.via (o' := showsOut (I := I) A) (k := 0) (g := routeOwn P I U) (fun x => ?_)
    (calls_none (o := fun _ => false) (fun _ => rfl) p)
  · simpa using this
  · cases x <;> exact (Prog.Calls.call _).mono (by simp [showsOut])

/-! ## The invariant -/
/-- Run `ℓ` is a target of the layer. -/
def Target (start : ℕ) (d : Desk P I U) (ℓ : ℕ) (r : Run I.PK P.b) : Prop :=
  start ≤ ℓ ∧ d.grp = some (r.p, rank r.L r.i) ∧ r.p ∉ d.s.2.corrupt
/-- The box still holds the run's unshown share and unbound nonces. -/
def Kept (d : Desk P I U) (ℓ : ℕ) (r : Run I.PK P.b) : Prop :=
  (r.opened = none → ∃ h, handle P U ℓ 0 = some h ∧ d.b.made h ≠ none) ∧
  ∀ n e, r.nonces n = some e → e.bound = none → ∃ h, handle P U ℓ (n + 1) = some h ∧ d.b.made h ≠ none
/-- The invariant of the layer's desk. -/
structure Tidy (pick start : ℕ) (d : Desk P I U) : Prop where
  box : BoxTidy d.b
  late : ∀ ℓ, d.s.2.next ≤ ℓ → d.s.2.runs ℓ = none
  grp : d.grp = none → (∀ ℓ r, d.s.2.runs ℓ = some r → ℓ < start) ∨ pick < d.s.2.next
  closed : ∀ ℓ r, d.s.2.runs ℓ = some r → r.opened = none → ∀ n, r.nonces n = none
  keyed : ∀ ℓ r, d.s.2.runs ℓ = some r → ∃ k, d.s.2.keys[r.p]? = some k
  kept : ∀ ℓ r, d.s.2.runs ℓ = some r → Target start d ℓ r → Kept d ℓ r
theorem kept_shrinks {d d' : Desk P I U} {ℓ : ℕ} {r r' : Run I.PK P.b} (k : Kept d ℓ r) (s : Shrinks r r')
    (A : Handle P U → Prop) (hA : ∀ h, A h → h.1.val ≠ ℓ) (hb : Unshown A d.b d'.b) : Kept d' ℓ r' := by
  have held : ∀ j h, handle P U ℓ j = some h → d.b.made h ≠ none → d'.b.made h ≠ none := fun j h e m => by
    refine hb h (fun a => hA h a ?_) m
    unfold handle at e; split at e
    · cases e; rfl
    · cases e
  refine ⟨fun o => ?_, fun n e' he hb' => ?_⟩
  · obtain ⟨h, e, m⟩ := k.1 (s.opened o)
    exact ⟨h, e, held 0 h e m⟩
  · obtain ⟨e, he', eb⟩ := s.nonces n e' he
    obtain ⟨h, eh, m⟩ := k.2 n e he' (eb hb')
    exact ⟨h, eh, held _ h eh m⟩
/-- **The frame.** A step that keeps the game's state but for shrinking runs and added corruptions, and the group, and that
shows only handles of the runs in `Act`, keeps the invariant if it keeps it for targets in `Act`. -/
theorem Tidy.frame {pick start : ℕ} {d d' : Desk P I U} (T : Tidy pick start d) (bt : BoxTidy d'.b) (sl : SLess d.s.2 d'.s.2)
    (eg : d'.grp = d.grp) (Act : ℕ → Prop) (hb : Unshown (fun h => Act h.1.val) d.b d'.b)
    (act : ∀ ℓ r', Act ℓ → d'.s.2.runs ℓ = some r' → Target start d' ℓ r' → Kept d' ℓ r') : Tidy pick start d' where
  box := bt
  late ℓ h := by
    by_contra c
    obtain ⟨r', e'⟩ := Option.ne_none_iff_exists'.1 c
    obtain ⟨r, e, -⟩ := sl.runs ℓ r' e'
    rw [T.late ℓ (sl.next ▸ h)] at e; cases e
  grp h := by
    rcases T.grp (eg ▸ h) with a | a
    · exact .inl fun ℓ r' e' => let ⟨r, e, _⟩ := sl.runs ℓ r' e'; a ℓ r e
    · exact .inr (sl.next ▸ a)
  closed ℓ r' e' o' n := by
    obtain ⟨r, e, s⟩ := sl.runs ℓ r' e'
    by_contra c
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 c
    obtain ⟨w, hw, -⟩ := s.nonces n v hv
    rw [T.closed ℓ r e (s.opened o') n] at hw; cases hw
  keyed ℓ r' e' := by
    obtain ⟨r, e, s⟩ := sl.runs ℓ r' e'
    rw [sl.keys, s.p]; exact T.keyed ℓ r e
  kept ℓ r' e' t' := by
    by_cases a : Act ℓ
    · exact act ℓ r' a e' t'
    · obtain ⟨r, e, s⟩ := sl.runs ℓ r' e'
      have t : Target start d ℓ r := ⟨t'.1, by rw [← eg, ← s.p, ← s.L, ← s.i]; exact t'.2.1,
        fun c => t'.2.2 (s.p ▸ sl.corrupt _ c)⟩
      exact kept_shrinks (T.kept ℓ r e t) s (fun h => Act h.1.val) (fun h ah c => a (c ▸ ah)) hb

/-! ## The moves -/
theorem raised_s (d : Desk P I U) (c : Prop) (f : Flag) : (d.raise c f).s = d.s := by unfold Desk.raise; split <;> rfl
theorem raise_b (d : Desk P I U) (c : Prop) (f : Flag) : (d.raise c f).b = d.b := by unfold Desk.raise; split <;> rfl
theorem raised_grp (d : Desk P I U) (c : Prop) (f : Flag) : (d.raise c f).grp = d.grp := by unfold Desk.raise; split <;> rfl
theorem after_s (d : Desk P I U) (s b) : (d.after s b).s = s := raised_s ..
theorem after_b (d : Desk P I U) (s b) : (d.after s b).b = b := raise_b ..
theorem after_grp (d : Desk P I U) (s b) : (d.after s b).grp = d.grp := raised_grp ..
theorem Tidy.raise {pick start : ℕ} {d : Desk P I U} (T : Tidy pick start d) (c : Prop) (f : Flag) : Tidy pick start (d.raise c f) := by
  unfold Desk.raise; split
  · exact ⟨T.box, T.late, T.grp, T.closed, T.keyed, T.kept⟩
  · exact T
theorem Tidy.record {pick start : ℕ} {d : Desk P I U} (T : Tidy pick start d) (t : Prop) (ℓ n k : ℕ) :
    Tidy pick start (d.record t ℓ n k) := by
  unfold Desk.record
  dsimp only
  apply Tidy.raise
  exact ⟨T.box, T.late, T.grp, T.closed, T.keyed, T.kept⟩
/-- A move that the game plays by its own step keeps the invariant. -/
theorem tidy_steps {pick start : ℕ} (J : Set (Handle P U)) {x : Move P I} (hx : ShowsNone x)
    (hb : boxHost P I U x = Steps.plain P I U x) {d : Desk P I U} (T : Tidy pick start d) :
    Leaves (fun y => Tidy pick start y.2) (Nilas.U.plain P I J x d) := by
  unfold Nilas.U.plain
  rw [hb]
  refine ShortLived.Layers.leaves_fmap (ShortLived.Layers.leaves_weaken (leaves_and (leaves_and
    (tidy_boxed J _ T.box) (holds_boxed J (fun _ => False) _ (calls_viaOwnShows _ _) d.b))
    (leaves_out (sless_plain hx d.s) _ _)) fun r h => ?_)
  obtain ⟨⟨bt, hb'⟩, -, sl⟩ := h
  refine T.frame (d' := d.after r.1.2 r.2) (by rw [after_b]; exact bt) (by rw [after_s]; exact sl) (after_grp ..)
    (fun _ => False) (by rw [after_b]; exact hb') fun _ _ f => f.elim

theorem Shrinks.trans {r r' r'' : Run I.PK P.b} (h : Shrinks r r') (h' : Shrinks r' r'') : Shrinks r r'' :=
  ⟨h'.p.trans h.p, h'.i.trans h.i, h'.L.trans h.L, fun o => h.opened (h'.opened o), fun n e'' he => by
    obtain ⟨e', he', b'⟩ := h'.nonces n e'' he
    obtain ⟨e, he, b⟩ := h.nonces n e' he'
    exact ⟨e, he, fun x => b (b' x)⟩⟩
theorem SLess.trans {g g' g'' : State P I} (h : SLess g g') (h' : SLess g' g'') : SLess g g'' :=
  ⟨h'.keys.trans h.keys, h'.next.trans h.next, fun p c => h'.corrupt p (h.corrupt p c), fun ℓ r'' e => by
    obtain ⟨r', e', s'⟩ := h'.runs ℓ r'' e
    obtain ⟨r, e, s⟩ := h.runs ℓ r' e'
    exact ⟨r, e, s.trans s'⟩⟩
theorem sless_put {s : Held P I} {ℓ : ℕ} {r r' : Run I.PK P.b} (e : s.2.runs ℓ = some r) (sh : Shrinks r r') :
    SLess s.2 (s.put ℓ r').2 :=
  ⟨rfl, rfl, fun _ h => h, fun k r'' h => by
    by_cases c : k = ℓ
    · subst c; simp [Held.put] at h; subst h; exact ⟨r, e, sh⟩
    · exact ⟨r'', by simpa [Held.put, Function.update_apply, c] using h, Shrinks.refl r''⟩⟩
/-- Showing a run's commitments shrinks it. -/
theorem sless_showRunBox (s : Held P I) (ℓ : ℕ) :
    Leaves (fun s' => s'.1 = s.1 ∧ SLess s.2 s'.2) (showRunBox P I U s ℓ) := by
  unfold showRunBox
  split
  · exact ⟨rfl, SLess.refl _⟩
  · rename_i r er
    split
    · refine ShortLived.Layers.leaves_fmap (leaves_bind (leaves_true _) fun w _ => ?_)
      exact ⟨rfl, sless_put er ⟨rfl, rfl, rfl, id, fun _ e h => ⟨e, h, id⟩⟩⟩
    · refine leaves_foldlM _ (fun _ s' => s'.1 = s.1 ∧ SLess s.2 s'.2) (fun k _ s' h => ?_) _ s ⟨rfl, SLess.refl _⟩
      obtain ⟨e1, sl⟩ := h
      split
      · rename_i r' er'
        split
        · rename_i e en
          split
          · exact ⟨e1, sl⟩
          · refine ShortLived.Layers.leaves_fmap (leaves_bind (leaves_true _) fun w _ => ?_)
            refine ⟨e1, sl.trans (sless_put er' ⟨rfl, rfl, rfl, id, fun n e' h => ?_⟩)⟩
            by_cases c : n = k
            · subst c; simp at h; subst h; exact ⟨e, en, id⟩
            · exact ⟨e', by simpa [Function.update_apply, c] using h, id⟩
        · exact ⟨e1, sl⟩
      · exact ⟨e1, sl⟩
theorem calls_showAtShows (A : Handle P U → Prop) (ℓ k : ℕ) (hA : ∀ h : Handle P U, h.1.val = ℓ → A h) :
    (showAt P I U ℓ k).Calls (showsOut (I := I) A) 0 := by
  unfold showAt
  split
  · rename_i h e
    have hh : h.1.val = ℓ := by
      unfold handle at e; split at e
      · cases e; rfl
      · cases e
    exact (Prog.Calls.call _).mono (by simp [showsOut, hA h hh])
  · exact Prog.Calls.pure _ _
theorem calls_showRunBoxShows (A : Handle P U → Prop) (s : Held P I) (ℓ : ℕ) (hA : ∀ h : Handle P U, h.1.val = ℓ → A h) :
    (showRunBox P I U s ℓ).Calls (showsOut (I := I) A) 0 := by
  unfold showRunBox
  split
  · exact Prog.Calls.pure _ _
  · split
    · exact (Prog.Calls.bind (b := 0) (calls_showAtShows A ℓ 0 hA) fun _ => Prog.Calls.pure _ _).map
    · refine calls_foldl_box _ (fun s k => ?_) _ _
      split
      · split
        · split
          · exact Prog.Calls.pure _ _
          · exact (Prog.Calls.bind (b := 0) (calls_showAtShows A ℓ _ hA) fun _ => Prog.Calls.pure _ _).map
        · exact Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
theorem calls_foldShows (A : Handle P U → Prop) (l : List ℕ) (hl : ∀ ℓ ∈ l, ∀ h : Handle P U, h.1.val = ℓ → A h) (s : Held P I) :
    (l.foldlM (showRunBox P I U) s).Calls (showsOut (I := I) A) 0 := by
  induction l generalizing s with
  | nil => exact Prog.Calls.pure _ _
  | cons ℓ l ih =>
    show (showRunBox P I U s ℓ >>= fun s' => l.foldlM (showRunBox P I U) s').Calls _ _
    exact Prog.Calls.bind (a := 0) (b := 0) (calls_showRunBoxShows A s ℓ (hl ℓ (List.mem_cons_self ..)))
      fun s' => ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) s'
theorem sless_fold (l : List ℕ) (s : Held P I) :
    Leaves (fun s' => s'.1 = s.1 ∧ SLess s.2 s'.2) (l.foldlM (showRunBox P I U) s) := by
  induction l generalizing s with
  | nil => exact ⟨rfl, SLess.refl _⟩
  | cons ℓ l ih =>
    show Leaves _ (showRunBox P I U s ℓ >>= fun s' => l.foldlM (showRunBox P I U) s')
    exact Hop.leaves_bind (sless_showRunBox s ℓ) fun s' ⟨e1, sl⟩ =>
      ShortLived.Layers.leaves_weaken (ih s') fun s'' ⟨e2, sl'⟩ => ⟨e2.trans e1, sl.trans sl'⟩
theorem corrupt_plain (p : ℕ) (s : Held P I) : Leaves (fun y => y.2.1 = s.1 ∧ SLess s.2 y.2.2 ∧
    ((∃ k, s.2.keys[p]? = some k) → p ∈ y.2.2.corrupt)) (Steps.plain P I U (.corrupt p) s) := by
  refine leaves_via (ShortLived.Layers.leaves_fmap (leaves_via ?_ _)) _
  simp only [Nilas.host]
  split
  · rename_i k e
    exact ⟨trivial, ⟨rfl, rfl, fun _ h => List.mem_cons_of_mem _ h, fun _ r' h => ⟨r', h, Shrinks.refl r'⟩⟩,
      fun _ => List.mem_cons_self ..⟩
  · rename_i e
    exact ⟨trivial, SLess.refl _, fun ⟨k, hk⟩ => by rw [e] at hk; cases hk⟩
theorem tidy_corrupt {pick start : ℕ} (J : Set (Handle P U)) (p : ℕ) {d : Desk P I U} (T : Tidy pick start d) :
    Leaves (fun y => Tidy pick start y.2) (Nilas.U.plain P I J (.corrupt p) d) := by
  unfold Nilas.U.plain
  have prog : Leaves (fun y => y.2.1 = d.s.1 ∧ SLess d.s.2 y.2.2 ∧ ((∃ k, d.s.2.keys[p]? = some k) → p ∈ y.2.2.corrupt))
      (boxHost P I U (.corrupt p) d.s) := by
    simp only [boxHost]
    exact Hop.leaves_bind (sless_fold _ d.s) fun s' ⟨e1, sl⟩ => ShortLived.Layers.leaves_weaken (corrupt_plain p s')
      fun y ⟨e2, sl', hc⟩ => ⟨e2.trans e1, sl.trans sl', fun hk => hc (by rw [sl.keys]; exact hk)⟩
  let Act : ℕ → Prop := fun ℓ => ∃ r, d.s.2.runs ℓ = some r ∧ r.p = p
  have shows : (boxHost P I U (.corrupt p) d.s).Calls (showsOut (I := I) fun h => Act h.1.val) 0 := by
    simp only [boxHost]
    refine Prog.Calls.bind (a := 0) (b := 0) (calls_foldShows _ _ (fun ℓ hl h e => ?_) _) fun s' => calls_viaOwnShows _ _
    rw [e]
    simp only [List.mem_filter, decide_eq_true_eq] at hl
    exact hl.2.2
  refine ShortLived.Layers.leaves_fmap (ShortLived.Layers.leaves_weaken (leaves_and (leaves_and (tidy_boxed J _ T.box)
    (holds_boxed J _ _ shows d.b)) (leaves_out prog _ _)) fun y h => ?_)
  obtain ⟨⟨bt, hb⟩, -, sl, hc⟩ := h
  refine T.frame (d' := d.after y.1.2 y.2) (by rw [after_b]; exact bt) (by rw [after_s]; exact sl) (after_grp ..) Act
    (by rw [after_b]; exact hb) fun ℓ r' ⟨r, er, rp⟩ e' t' => ?_
  rw [after_s] at e'
  obtain ⟨r0, e0, s0⟩ := sl.runs ℓ r' e'
  rw [er] at e0; cases e0
  have : p ∈ y.1.2.2.corrupt := hc (by obtain ⟨k, hk⟩ := T.keyed ℓ r er; exact ⟨k, rp ▸ hk⟩)
  exact (t'.2.2 (by rw [after_s, s0.p, rp]; exact this)).elim

theorem boxed_seq {β : Type} (J : Set (Handle P U)) (p : Boxed P I U α) (f : α → Boxed P I U β) (b : Box P U) :
    boxed P I U J (p >>= f) b = boxed P I U J p b >>= fun r => boxed P I U J (f r.1) r.2 := Law.serve_bind ..
theorem boxed_pure (J : Set (Handle P U)) (a : α) (b : Box P U) : boxed P I U J (pure a) b = pure (a, b) := rfl
/-- A commitment that the box accepts is held at its handle. -/
theorem commitAt_held (J : Set (Handle P U)) (ℓ k : ℕ) (x : Label) (p : PMF Pair) (f : Pair → x.Pd P.b) (b : Box P U) :
    Leaves (fun r => (r.1 ≠ none → ∃ h, handle P U ℓ k = some h ∧ r.2.made h ≠ none) ∧ Unshown (fun _ => False) b r.2)
      (boxed P I U J (commitAt P I U ℓ k x p f) b) := by
  unfold commitAt
  split
  · rename_i h e
    show Leaves _ (boxed P I U J (call (.inl (.commit h x p f))) b)
    unfold boxed
    rw [Common.serve_call]
    simp only [ShortLived.Veiled.lateHost]
    split_ifs
    · exact ⟨fun c => (c rfl).elim, Unshown.refl _ _⟩
    · refine leaves_via (leaves_bind (leaves_true _) fun v _ => Nilas.leaves_pure ⟨fun _ => ⟨h, e, by simp⟩, fun h' _ m => ?_⟩) _
      by_cases c : h' = h
      · subst c; simp
      · simpa [Function.update_apply, c] using m
    · refine leaves_via (leaves_bind (leaves_true _) fun w _ => leaves_bind (leaves_true _) fun v _ =>
        Nilas.leaves_pure ⟨fun _ => ⟨h, e, by simp⟩, fun h' _ m => ?_⟩) _
      by_cases c : h' = h
      · subst c; simp
      · simpa [Function.update_apply, c] using m
  · exact ⟨fun c => (c rfl).elim, Unshown.refl _ _⟩
theorem Tidy.same {pick start : ℕ} {d : Desk P I U} (T : Tidy pick start d) {b : Box P U} (bt : BoxTidy b)
    (hb : Unshown (fun _ => False) d.b b) : Tidy pick start (d.after d.s b) :=
  T.frame (by rw [after_b]; exact bt) (by rw [after_s]; exact SLess.refl _) (after_grp ..) (fun _ => False)
    (by rw [after_b]; exact hb) fun _ _ f => f.elim
theorem lt_next {pick start : ℕ} {d : Desk P I U} (T : Tidy pick start d) {ℓ : ℕ} {r : Run I.PK P.b}
    (e : d.s.2.runs ℓ = some r) : ℓ < d.s.2.next := by
  by_contra c; rw [T.late ℓ (by omega)] at e; cases e
theorem tidy_commit {pick start : ℕ} (J : Set (Handle P U)) (ℓ : ℕ) {d : Desk P I U} (T : Tidy pick start d) :
    Leaves (fun y => Tidy pick start y.2) (Nilas.U.plain P I J (.commit ℓ) d) := by
  unfold Nilas.U.plain
  refine ShortLived.Layers.leaves_fmap ?_
  simp only [boxHost]
  split
  · rename_i r er
    split_ifs with hc hm
    · exact T.same T.box (Unshown.refl _ _)
    · split
      · rename_i o eo
        · rw [boxed_seq]
          refine Hop.leaves_bind (leaves_and (commitAt_held J _ _ _ _ _ d.b) (tidy_boxed J _ T.box)) fun y h => ?_
          obtain ⟨⟨held, hb⟩, bt⟩ := h
          split
          · rename_i v ev
            rw [boxed_pure]
            show Tidy pick start (d.after (d.s.put ℓ _) y.2)
            have hl := lt_next T er
            refine ⟨by rw [after_b]; exact bt, fun k hk => ?_, fun g => ?_, fun k r' e' o' n => ?_, fun k r' e' => ?_,
              fun k r' e' t' => ?_⟩
            · simp only [after_s, Held.put] at hk ⊢
              rw [Function.update_of_ne (by omega)]; exact T.late k hk
            · rw [after_grp] at g
              rcases T.grp g with a | a
              · refine .inl fun k r' e' => ?_
                simp only [after_s, Held.put] at e'
                by_cases c : k = ℓ
                · subst c; exact a k r er
                · exact a k r' (by simpa [Function.update_apply, c] using e')
              · exact .inr (by rw [after_s]; exact a)
            · simp only [after_s, Held.put] at e'
              by_cases c : k = ℓ
              · subst c; simp at e'; subst e'; simp [eo] at o'
              · exact T.closed k r' (by simpa [Function.update_apply, c] using e') o' n
            · simp only [after_s, Held.put] at e' ⊢
              by_cases c : k = ℓ
              · subst c; simp at e'; subst e'; exact T.keyed k r er
              · exact T.keyed k r' (by simpa [Function.update_apply, c] using e')
            · simp only [after_s, Held.put] at e'
              have t' : Target start (d.after (d.s.put ℓ _) y.2) k r' := t'
              by_cases c : k = ℓ
              · subst c
                simp at e'; subst e'
                have t : Target start d k r := ⟨t'.1, by rw [← after_grp d (d.s.put k _) y.2]; exact t'.2.1,
                  by have := t'.2.2; rw [after_s] at this; exact this⟩
                have K := T.kept k r er t
                refine ⟨fun o' => by simp [eo] at o', fun n e he hb' => ?_⟩
                by_cases cn : n = r.made
                · subst cn
                  obtain ⟨h, eh, m⟩ := held (by simp [ev])
                  exact ⟨h, eh, by rw [after_b]; exact m⟩
                · have he' : r.nonces n = some e := by simpa [Function.update_apply, cn] using he
                  obtain ⟨h, eh, m⟩ := K.2 n e he' hb'
                  exact ⟨h, eh, by rw [after_b]; exact hb h id m⟩
              · have e0 : d.s.2.runs k = some r' := by simpa [Function.update_apply, c] using e'
                have t : Target start d k r' := ⟨t'.1, by rw [← after_grp d (d.s.put ℓ _) y.2]; exact t'.2.1,
                  by have := t'.2.2; rw [after_s] at this; exact this⟩
                exact kept_shrinks (T.kept k r' e0 t) (Shrinks.refl r') (fun _ => False) (fun _ f => f.elim)
                  (by rw [after_b]; exact hb)
          · rw [boxed_pure]; exact T.same bt hb
      · exact T.same T.box (Unshown.refl _ _)
    · split <;> exact T.same T.box (Unshown.refl _ _)
  · exact T.same T.box (Unshown.refl _ _)
/-- What an Offer does to the game and the box. -/
def OfferDone (d : Desk P I U) (p : ℕ) (L : Committee I.PK) (i : ℕ) (y : ((Move.offer p L i : Move P I).Reply × Held P I) × Box P U) :
    Prop := BoxTidy y.2 ∧ Unshown (fun _ => False) d.b y.2 ∧
  ((y.1.2 = d.s ∧ y.1.1.isOk = false) ∨ (y.1.2 = (d.s.1, { d.s.2 with next := d.s.2.next + 1 }) ∧ y.1.1.isOk = false) ∨
   ∃ r0 : Run I.PK P.b, r0.p = p ∧ r0.L = L ∧ r0.i = i ∧ r0.opened = none ∧ (∀ n, r0.nonces n = none) ∧
     (∃ k, d.s.2.keys[p]? = some k) ∧
     y.1.2 = (d.s.1, { d.s.2 with runs := update d.s.2.runs d.s.2.next (some r0), next := d.s.2.next + 1 }) ∧
     (∃ h, handle P U d.s.2.next 0 = some h ∧ y.2.made h ≠ none) ∧ y.1.1.isOk = true)
theorem offer_box (J : Set (Handle P U)) (p : ℕ) (L : Committee I.PK) (i : ℕ) {pick start : ℕ} {d : Desk P I U}
    (T : Tidy pick start d) : Leaves (OfferDone d p L i) (boxed P I U J (boxHost P I U (.offer p L i) d.s) d.b) := by
  simp only [boxHost]
  split
  · rename_i k ek
    split_ifs with hc
    · rw [boxed_seq]
      have l0 : Leaves (fun y0 : Dig × Box P U => y0.2 = d.b) (boxed P I U J (routeOwn P I U (.list L)) d.b) := by
        unfold boxed routeOwn
        rw [Common.serve_call]
        exact leaves_map _ fun _ => rfl
      refine Hop.leaves_bind l0 fun y0 e0 => ?_
      rw [boxed_seq]
      refine Hop.leaves_bind (leaves_and (commitAt_held J _ _ _ _ _ y0.2) (tidy_boxed J _ (e0 ▸ T.box))) fun y h => ?_
      obtain ⟨⟨held, hb⟩, bt⟩ := h
      split
      · rename_i v ev
        rw [boxed_pure]
        exact ⟨bt, e0 ▸ hb, .inr (.inr ⟨_, rfl, rfl, rfl, rfl, fun _ => rfl, ⟨k, ek⟩, rfl, held (by simp [ev]), rfl⟩)⟩
      · rw [boxed_pure]
        exact ⟨bt, e0 ▸ hb, .inr (.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨T.box, Unshown.refl _ _, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨T.box, Unshown.refl _ _, .inl ⟨rfl, rfl⟩⟩
theorem Tidy.bump {pick start : ℕ} {d : Desk P I U} (T : Tidy pick start d) {b : Box P U} (bt : BoxTidy b)
    (hb : Unshown (fun _ => False) d.b b) : Tidy pick start (d.after (d.s.1, { d.s.2 with next := d.s.2.next + 1 }) b) := by
  refine ⟨by rw [after_b]; exact bt, fun k hk => ?_, fun g => ?_, fun k r e => ?_, fun k r e => ?_, fun k r e t => ?_⟩
  · simp only [after_s] at hk ⊢; exact T.late k (by omega)
  · rw [after_grp] at g
    rcases T.grp g with a | a
    · exact .inl fun k r e => a k r (by simpa [after_s] using e)
    · exact .inr (by simp only [after_s]; omega)
  · exact T.closed k r (by simpa [after_s] using e)
  · simpa [after_s] using T.keyed k r (by simpa [after_s] using e)
  · have e0 : d.s.2.runs k = some r := by simpa [after_s] using e
    have t0 : Target start d k r := ⟨t.1, by rw [← after_grp d _ b]; exact t.2.1, by have := t.2.2; simpa [after_s] using this⟩
    exact kept_shrinks (T.kept k r e0 t0) (Shrinks.refl r) (fun _ => False) (fun _ f => f.elim) (by rw [after_b]; exact hb)
theorem Tidy.offerOk {pick start : ℕ} (hp : pick = start) {d : Desk P I U} (T : Tidy pick start d) {b : Box P U}
    (bt : BoxTidy b) (hb : Unshown (fun _ => False) d.b b) (r0 : Run I.PK P.b) (e0 : r0.opened = none) (n0 : ∀ n, r0.nonces n = none)
    (k0 : ∃ k, d.s.2.keys[r0.p]? = some k) (h0 : ∃ h, handle P U d.s.2.next 0 = some h ∧ b.made h ≠ none) :
    Tidy pick start { d.after (d.s.1, { d.s.2 with runs := update d.s.2.runs d.s.2.next (some r0), next := d.s.2.next + 1 }) b with
      grp := if d.grp = none ∧ d.s.2.next = pick then some (r0.p, rank r0.L r0.i) else d.grp } := by
  set g' := if d.grp = none ∧ d.s.2.next = pick then some (r0.p, rank r0.L r0.i) else d.grp with eg'
  refine ⟨by simp only [after_b]; exact bt, fun k hk => ?_, fun g => ?_, fun k r e => ?_, fun k r e => ?_, fun k r e t => ?_⟩
  · simp only [after_s] at hk ⊢
    rw [Function.update_of_ne (by omega)]; exact T.late k (by omega)
  · simp only [after_s]
    have gn : d.grp = none := by by_contra c; simp [eg', c] at g
    have np : ¬ d.s.2.next = pick := by intro c; simp [eg', gn, c] at g
    rcases T.grp gn with a | a
    · by_cases lt : pick < d.s.2.next + 1
      · exact .inr lt
      · refine .inl fun k r e => ?_
        by_cases c : k = d.s.2.next
        · subst c; omega
        · exact a k r (by simpa [Function.update_apply, c] using e)
    · exact .inr (by omega)
  · simp only [after_s] at e
    by_cases c : k = d.s.2.next
    · subst c; simp at e; subst e; exact fun _ => n0
    · exact T.closed k r (by simpa [Function.update_apply, c] using e)
  · simp only [after_s] at e ⊢
    by_cases c : k = d.s.2.next
    · subst c; simp at e; subst e; exact k0
    · exact T.keyed k r (by simpa [Function.update_apply, c] using e)
  · simp only [after_s] at e
    by_cases c : k = d.s.2.next
    · subst c; simp at e; subst e
      refine ⟨fun _ => ?_, fun n e he => by rw [n0] at he; cases he⟩
      obtain ⟨h, eh, m⟩ := h0
      exact ⟨h, eh, by simp only [after_b]; exact m⟩
    · have ek : d.s.2.runs k = some r := by simpa [Function.update_apply, c] using e
      have t0 : Target start d k r := by
        refine ⟨t.1, ?_, by have := t.2.2; simpa [after_s] using this⟩
        have tg := t.2.1
        simp only [eg'] at tg
        split_ifs at tg with hg
        · exfalso
          rcases T.grp hg.1 with a | a
          · have h1 := a k r ek; have h2 := t.1; omega
          · have h1 := hg.2; omega
        · exact tg
      exact kept_shrinks (T.kept k r ek t0) (Shrinks.refl r) (fun _ => False) (fun _ f => f.elim)
        (by simp only [after_b]; exact hb)
theorem tidy_offer {pick start : ℕ} (hp : pick = start) (J : Set (Handle P U)) (p : ℕ) (L : Committee I.PK) (i : ℕ)
    {d : Desk P I U} (T : Tidy pick start d) :
    Leaves (fun y => Tidy pick start y.2) (host P I J pick start (.offer p L i) d) := by
  unfold host
  dsimp only
  refine ShortLived.Layers.leaves_fmap ?_
  unfold Nilas.U.plain
  refine ShortLived.Layers.leaves_fmap (ShortLived.Layers.leaves_weaken (offer_box _ p L i T) fun y hy => ?_)
  obtain ⟨bt, hb, c⟩ := hy
  rcases c with ⟨e, ok⟩ | ⟨e, ok⟩ | ⟨r0, ep, eL, ei, eo, en, ek, e, h0, ok⟩
  · simp only [ok, Bool.false_eq_true, if_false]
    rw [e]; exact T.same bt hb
  · simp only [ok, Bool.false_eq_true, if_false]
    rw [e]; exact T.bump bt hb
  · simp only [ok, if_true]
    rw [e]
    have := T.offerOk hp bt hb r0 eo en (ep ▸ ek) h0
    rw [ep, eL, ei] at this
    exact this

/-! ## Open and Reveal of a run that is no target -/
theorem sless_boxOpen (ℓ : ℕ) (S ds salt sum terms) (s : Held P I) :
    Leaves (fun y => y.2.1 = s.1 ∧ SLess s.2 y.2.2) (boxHost P I U (.open ℓ S ds salt sum terms) s) := by
  simp only [boxHost]
  split
  · rename_i r er
    split_ifs
    · exact ⟨rfl, SLess.refl _⟩
    · refine Hop.leaves_bind (leaves_via (shrinks_open S ds salt sum terms r) _) fun y sy => ?_
      split
      · refine leaves_seq _ fun _ => ShortLived.Layers.leaves_fmap (leaves_bind (leaves_true _) fun w _ => ?_)
        exact ⟨rfl, sless_put er (sy.trans ⟨rfl, rfl, rfl, id, fun _ e h => ⟨e, h, id⟩⟩)⟩
      · exact ⟨rfl, sless_put er sy⟩
  · exact ⟨rfl, SLess.refl _⟩
theorem sless_boxReveal (ℓ n salt ds sum ctx M) (s : Held P I) :
    Leaves (fun y => y.2.1 = s.1 ∧ SLess s.2 y.2.2) (boxHost P I U (.reveal ℓ n salt ds sum ctx M) s) := by
  simp only [boxHost]
  split
  · rename_i r er
    split_ifs
    · exact ⟨rfl, SLess.refl _⟩
    · refine Hop.leaves_bind (leaves_via (shrinks_reveal _ n salt ds sum ctx M r) _) fun y sy => ?_
      split
      · rename_i o e h1 h2 en
        refine leaves_seq _ fun _ => ShortLived.Layers.leaves_fmap (leaves_bind (leaves_true _) fun w _ => ?_)
        refine ⟨rfl, ⟨rfl, rfl, fun _ h => h, fun k r'' h => ?_⟩⟩
        simp only [Held.put] at h
        by_cases c : k = ℓ
        · subst c; simp at h; subst h
          refine ⟨r, er, sy.trans ⟨rfl, rfl, rfl, id, fun m e' h => ?_⟩⟩
          by_cases cm : m = n
          · subst cm; simp at h; subst h; exact ⟨e, en, id⟩
          · exact ⟨e', by simpa [Function.update_apply, cm] using h, id⟩
        · exact ⟨r'', by simpa [Function.update_apply, c] using h, Shrinks.refl r''⟩
      · exact ⟨rfl, sless_put er sy⟩
  · exact ⟨rfl, SLess.refl _⟩
theorem calls_boxRun (ℓ : ℕ) (x : Move P I) (hx : match x with | .open ℓ' .. => ℓ' = ℓ | .reveal ℓ' .. => ℓ' = ℓ | _ => False)
    (s : Held P I) : (boxHost P I U x s).Calls (showsOut (I := I) fun h => h.1.val = ℓ) 0 := by
  have sh : ∀ k, (showAt P I U ℓ k).Calls (showsOut (I := I) fun h => h.1.val = ℓ) 0 := fun k =>
    calls_showAtShows _ ℓ k fun _ e => e
  cases x with
  | «open» ℓ' S ds salt sum terms =>
    subst hx
    simp only [boxHost]
    split
    · split_ifs
      · exact Prog.Calls.pure _ _
      · refine Prog.Calls.bind (a := 0) (b := 0) (calls_viaOwnShows _ _) fun y => ?_
        split
        · refine Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ => (Prog.Calls.bind (a := 0) (b := 0) (sh 0) fun _ => Prog.Calls.pure _ _).map
          exact (calls_forM (k := 0) _ (fun _ => (Prog.Calls.call _).mono (by simp [showsOut])) _).mono (by simp)
        · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | reveal ℓ' n salt ds sum ctx M =>
    subst hx
    simp only [boxHost]
    split
    · split_ifs
      · exact Prog.Calls.pure _ _
      · refine Prog.Calls.bind (a := 0) (b := 0) (calls_viaOwnShows _ _) fun y => ?_
        split
        · refine Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ => (Prog.Calls.bind (a := 0) (b := 0) (sh _) fun _ => Prog.Calls.pure _ _).map
          exact (calls_forM (k := 0) _ (fun _ => (Prog.Calls.call _).mono (by simp [showsOut])) _).mono (by simp)
        · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | _ => exact hx.elim
theorem tidy_nonTarget {pick start : ℕ} (J : Set (Handle P U)) (ℓ : ℕ) (x : Move P I)
    (hx : match x with | .open ℓ' .. => ℓ' = ℓ | .reveal ℓ' .. => ℓ' = ℓ | _ => False) {d : Desk P I U}
    (hs : Leaves (fun y => y.2.1 = d.s.1 ∧ SLess d.s.2 y.2.2) (boxHost P I U x d.s))
    (hnt : ∀ r, d.s.2.runs ℓ = some r → ¬ Target start d ℓ r) (T : Tidy pick start d) :
    Leaves (fun y => Tidy pick start y.2) (Nilas.U.plain P I J x d) := by
  unfold Nilas.U.plain
  refine ShortLived.Layers.leaves_fmap (ShortLived.Layers.leaves_weaken (leaves_and (leaves_and (tidy_boxed J _ T.box)
    (holds_boxed J _ _ (calls_boxRun ℓ x hx d.s) d.b)) (leaves_out hs _ _)) fun y h => ?_)
  obtain ⟨⟨bt, hb⟩, -, sl⟩ := h
  refine T.frame (d' := d.after y.1.2 y.2) (by rw [after_b]; exact bt) (by rw [after_s]; exact sl) (after_grp ..)
    (· = ℓ) (by rw [after_b]; exact hb) fun k r' ek e' t' => ?_
  subst ek
  rw [after_s] at e'
  obtain ⟨r0, e0, s0⟩ := sl.runs k r' e'
  refine (hnt r0 e0 ⟨t'.1, ?_, ?_⟩).elim
  · have := t'.2.1; rw [after_grp, s0.p, s0.L, s0.i] at this; exact this
  · have := t'.2.2; rw [after_s, s0.p] at this; exact fun c => this (sl.corrupt _ c)

/-! ## The targets' Open and Reveal -/
theorem handle_fst {ℓ k : ℕ} {h : Handle P U} (e : handle P U ℓ k = some h) : h.1.val = ℓ := by
  unfold handle at e; split at e
  · cases e; rfl
  · cases e
theorem handle_snd {ℓ k : ℕ} {h : Handle P U} (e : handle P U ℓ k = some h) : h.2.val = k := by
  unfold handle at e; split at e
  · cases e; rfl
  · cases e
theorem holds_showAs_at (b : Box P U) (ℓ k : ℕ) (x : Label) (dg : Dig) (pad : x.Pd P.b) :
    Leaves (fun z => Unshown (fun h => h.1.val = ℓ ∧ h.2.val = k) b z.2) (showAs P I b ℓ k x dg pad) := by
  unfold showAs
  refine leaves_bind (leaves_true _) fun n _ => Nilas.leaves_pure fun h' a m => ?_
  dsimp only
  cases e : handle P U ℓ k with
  | none => simpa [e] using m
  | some h =>
    simp only [Option.elim]
    by_cases c : h' = h
    · subst c; exact (a ⟨handle_fst e, handle_snd e⟩).elim
    · simpa [Function.update_apply, c] using m
theorem tidy_openTarget {pick start : ℕ} (ℓ : ℕ) (S ds salt sum terms) {r : Run I.PK P.b} {d : Desk P I U}
    (er : d.s.2.runs ℓ = some r) (t : Target start d ℓ r) (T : Tidy pick start d) :
    Leaves (fun y => Tidy pick start y.2) (openTarget P I ℓ S ds salt sum terms r d) := by
  unfold openTarget
  have K := T.kept ℓ r er t
  refine Hop.leaves_bind (leaves_and (leaves_and (tidy_boxed ∅ _ T.box) (holds_boxed ∅ (fun _ => False) _
    (calls_viaOwnShows _ _) d.b)) (leaves_out (leaves_via (leaves_and (shrinks_open S ds salt sum terms r)
      (Nilas.Steps.open_ok S ds salt sum terms r)) _) _ _)) fun y h => ?_
  obtain ⟨⟨bt, hb⟩, sy, ok⟩ := h
  split
  · rename_i a o h1 h2
    have ro : r.opened = none := ok a h1
    obtain ⟨h, eh, m⟩ := K.1 ro
    have lb : Leaves (fun b : Box P U => BoxTidy b ∧ Unshown (fun _ => False) y.2 b)
        ((·.2) <$> boxed P I U ∅ (notes P I U (.share r.h) S ds) y.2) :=
      ShortLived.Layers.leaves_fmap (leaves_and (tidy_boxed ∅ _ bt) (holds_boxed ∅ _ _ (by
        unfold notes; exact (calls_forM (k := 0) _ (fun _ => (Prog.Calls.call _).mono (by simp [showsOut])) _).mono (by simp)) y.2))
    refine Hop.leaves_bind lb fun b ⟨bt2, hb2⟩ => leaves_seq _ fun _ => leaves_seq _ fun tk => ?_
    have mb : b.made h ≠ none := hb2 h id (hb h id m)
    refine Hop.leaves_bind (leaves_and (tidy_showAs bt2 eh mb _ _ _) (holds_showAs_at b ℓ 0 _ _ _)) fun z ⟨bt3, hb3⟩ => ?_
    refine T.frame (d' := Desk.after { d with keys := update d.keys ℓ tk } (d.s.put ℓ { y.1.2 with op := z.1 }) z.2)
      (by rw [after_b]; exact bt3) (by rw [after_s]; exact sless_put er ⟨sy.p, sy.i, sy.L, sy.opened, sy.nonces⟩)
      (after_grp ..) (· = ℓ) (by rw [after_b]; exact fun h' a m => hb3 h' (fun f => a f.1) (hb2 h' id (hb h' id m)))
      fun k r' ek e' _ => ?_
    subst ek
    rw [after_s] at e'
    simp [Held.put] at e'
    subst e'
    refine ⟨fun c => by simp [h2] at c, fun n e he _ => ?_⟩
    obtain ⟨e0, he0, -⟩ := sy.nonces n e he
    rw [T.closed k r er ro n] at he0; cases he0
  · refine T.frame (d' := d.after (d.s.put ℓ y.1.2) y.2) (by rw [after_b]; exact bt) (by rw [after_s]; exact sless_put er sy)
      (after_grp ..) (· = ℓ) (by rw [after_b]; exact fun h' _ m => hb h' id m) fun k r' ek e' _ => ?_
    subst ek
    rw [after_s] at e'
    simp [Held.put] at e'
    subst e'
    exact kept_shrinks K sy (fun _ => False) (fun _ f => f.elim) (by rw [after_b]; exact hb)
theorem tidy_revealTarget {pick start : ℕ} (ℓ n : ℕ) (salt ds sum ctx M) {r : Run I.PK P.b} {d : Desk P I U}
    (er : d.s.2.runs ℓ = some r) (t : Target start d ℓ r) (T : Tidy pick start d) :
    Leaves (fun y => Tidy pick start y.2) (revealTarget P I ℓ n salt ds sum ctx M r d) := by
  unfold revealTarget
  have K := T.kept ℓ r er t
  refine Hop.leaves_bind (leaves_and (leaves_and (tidy_boxed ∅ _ T.box) (holds_boxed ∅ (fun _ => False) _
    (calls_viaOwnShows _ _) d.b)) (leaves_out (leaves_via (leaves_and (shrinks_reveal _ n salt ds sum ctx M r)
      (Nilas.Steps.reveal_ok _ n salt ds sum ctx M r)) _) _ _)) fun y h => ?_
  obtain ⟨⟨bt, hb⟩, sy, ok⟩ := h
  split
  · rename_i a o w op cm β h1 h2 h3
    obtain ⟨e, β', en, eb, -⟩ := ok a h1
    obtain ⟨h, eh, m⟩ := K.2 n e en eb
    have lb : Leaves (fun b : Box P U => BoxTidy b ∧ Unshown (fun _ => False) y.2 b)
        ((·.2) <$> boxed P I U ∅ (notes P I U (.nonce o.kid) o.S ds) y.2) :=
      ShortLived.Layers.leaves_fmap (leaves_and (tidy_boxed ∅ _ bt) (holds_boxed ∅ _ _ (by
        unfold notes; exact (calls_forM (k := 0) _ (fun _ => (Prog.Calls.call _).mono (by simp [showsOut])) _).mono (by simp)) y.2))
    refine Hop.leaves_bind lb fun b ⟨bt2, hb2⟩ => leaves_seq _ fun _ => leaves_seq _ fun x => ?_
    have mb : b.made h ≠ none := hb2 h id (hb h id m)
    refine Hop.leaves_bind (leaves_and (tidy_showAs bt2 eh mb _ _ _) (holds_showAs_at b ℓ (n + 1) _ _ _)) fun z ⟨bt3, hb3⟩ => ?_
    refine Nilas.leaves_pure (Tidy.raise ?_ _ _)
    have sr : Shrinks r { y.1.2 with nonces := update y.1.2.nonces n (some ⟨w, z.1, cm, some β⟩) } :=
      sy.trans ⟨rfl, rfl, rfl, id, fun k e' he => by
        by_cases c : k = n
        · subst c; simp at he; subst he; exact ⟨_, h3, fun f => by simp at f⟩
        · exact ⟨e', by simpa [Function.update_apply, c] using he, id⟩⟩
    refine T.frame (by rw [after_b]; exact bt3) (by
        rw [after_s]
        refine ⟨rfl, rfl, fun _ h => h, fun k r'' he => ?_⟩
        simp only [Held.put] at he
        by_cases c : k = ℓ
        · subst c; simp at he; subst he; exact ⟨r, er, sr⟩
        · exact ⟨r'', by simpa [Function.update_apply, c] using he, Shrinks.refl r''⟩)
      (after_grp ..) (· = ℓ) (by rw [after_b]; exact fun h' a m => hb3 h' (fun f => a f.1) (hb2 h' id (hb h' id m)))
      fun k r' ek e' _ => ?_
    subst ek
    rw [after_s] at e'
    simp [Held.put] at e'
    subst e'
    refine ⟨fun c => by simp [h2] at c, fun j e1 he hb1 => ?_⟩
    have jn : j ≠ n := by rintro rfl; simp at he; subst he; simp at hb1
    obtain ⟨e0, he0, b0⟩ := sr.nonces j e1 he
    obtain ⟨h', eh', m'⟩ := K.2 j e0 he0 (b0 hb1)
    refine ⟨h', eh', ?_⟩
    rw [after_b]
    exact hb3 h' (fun f => jn (by have := handle_snd eh'; omega)) (hb2 h' id (hb h' id m'))
  · refine T.frame (d' := d.after (d.s.put ℓ y.1.2) y.2) (by rw [after_b]; exact bt) (by rw [after_s]; exact sless_put er sy)
      (after_grp ..) (· = ℓ) (by rw [after_b]; exact fun h' _ m => hb h' id m) fun k r' ek e' _ => ?_
    subst ek
    rw [after_s] at e'
    simp [Held.put] at e'
    subst e'
    exact kept_shrinks K sy (fun _ => False) (fun _ f => f.elim) (by rw [after_b]; exact hb)

/-! ## The host keeps the invariant -/
theorem target_of {start ℓ : ℕ} {d : Desk P I U} {r : Run I.PK P.b} (er : d.s.2.runs ℓ = some r) :
    (start ≤ ℓ ∧ d.InGroup ℓ ∧ r.p ∉ d.s.2.corrupt) ↔ Target start d ℓ r :=
  ⟨fun ⟨a, ⟨r', e', g⟩, c⟩ => ⟨a, by rw [er] at e'; cases e'; exact g, c⟩, fun ⟨a, g, c⟩ => ⟨a, ⟨r, er, g⟩, c⟩⟩
theorem tidy_host {u : ℕ} (J : Set (Handle P U)) (x : Move P I) {d : Desk P I U} (T : Tidy u u d) :
    Leaves (fun y => Tidy u u y.2) (host P I J u u x d) := by
  cases x with
  | point x => exact leaves_map _ fun _ => T
  | offer p L i => exact tidy_offer rfl J p L i T
  | «open» ℓ S ds salt sum terms =>
    simp only [host]
    split
    · rename_i r er
      split_ifs with c
      · exact tidy_openTarget ℓ S ds salt sum terms er ((target_of er).1 c) T
      · exact tidy_nonTarget J ℓ _ rfl (sless_boxOpen ..) (fun r' e' t => by
          rw [er] at e'; cases e'; exact c ((target_of er).2 t)) T
    · rename_i er
      exact tidy_nonTarget J ℓ _ rfl (sless_boxOpen ..) (fun r' e' => by rw [er] at e'; cases e') T
  | commit ℓ => exact tidy_commit _ ℓ T
  | finish ℓ ops =>
    exact ShortLived.Layers.leaves_fmap (ShortLived.Layers.leaves_weaken (tidy_steps J (x := .finish ℓ ops) trivial rfl T)
      fun _ h => h.raise _ _)
  | reveal ℓ n salt ds sum ctx M =>
    simp only [host]
    split
    · rename_i r er
      refine ShortLived.Layers.leaves_fmap (ShortLived.Layers.leaves_weaken (E := fun y => Tidy u u y.2) ?_ fun y h => ?_)
      · split_ifs with c
        · exact tidy_revealTarget ℓ n salt ds sum ctx M er ((target_of er).1 c) T
        · exact tidy_nonTarget J ℓ _ rfl (sless_boxReveal ..) (fun r' e' t => by
            rw [er] at e'; cases e'; exact c ((target_of er).2 t)) T
      · dsimp only
        split_ifs
        · exact h.record ..
        · exact h
    · rename_i er
      exact tidy_nonTarget J ℓ _ rfl (sless_boxReveal ..) (fun r' e' => by rw [er] at e'; cases e') T
  | answer ℓ n ops =>
    simp only [host]
    refine Hop.leaves_bind (tidy_steps J (x := .answer ℓ n ops) trivial rfl T) fun y h => ?_
    split_ifs
    · exact leaves_seq _ fun _ => h
    · exact h
  | corrupt p =>
    exact ShortLived.Layers.leaves_fmap (ShortLived.Layers.leaves_weaken (tidy_corrupt J p T) fun _ h => h.raise _ _)
  | other p ctx M => exact tidy_steps J (x := .other p ctx M) trivial rfl T
theorem tidy_first (u n : ℕ) (grp : Option (ℕ × ℕ)) (a : Rho × Mat) :
    Leaves (fun y => Tidy u u y.2) (first P I U n grp a) := by
  unfold first
  refine leaves_seq _ fun _ => leaves_seq _ fun _ => Nilas.leaves_pure ?_
  exact ⟨⟨fun _ h => (h rfl).elim, by simp⟩, fun _ _ => rfl, fun _ => .inl fun _ _ e => (nomatch e),
    fun _ _ e => (nomatch e), fun _ _ e => (nomatch e), fun _ _ e => (nomatch e)⟩
end Nilas.U
