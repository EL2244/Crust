import KeyMoves.Proof.LeadFrames

/-! # The code of a coordinator, step by step -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {X α β : Type} {ok : Pos T → Val T → Prop} {z z' z'' : X × State T × (ℕ → T.V)}
  {v : Invite T} {good : Role → Bool} {s s' s'' : State T} {num : Role → Option ℕ}

/-- The code can go from `z` to `z'` with the result `a`. -/
def Goes (ok : Pos T → Val T → Prop) (c : Led T X α) (z : X × State T × (ℕ → T.V)) (a : α) (z' : X × State T × (ℕ → T.V)) : Prop := Leads ok (c z) (a, z')
theorem Goes.bind {c : Led T X α} {f : α → Led T X β} {b} (h : Goes ok (c >>= f) z b z'') : ∃ a z', Goes ok c z a z' ∧ Goes ok (f a) z' b z'' :=
  let ⟨a, h⟩ := (leads_bind (c z) _ _).1 h; ⟨a.1, a.2, h⟩
theorem Goes.pure {a b : α} (h : Goes ok (pure a) z b z') : b = a ∧ z' = z := Prod.mk.inj (Eq.symm h)
theorem Goes.map {c : Led T X α} {f : α → β} {b} (h : Goes ok (f <$> c) z b z') : ∃ a, Goes ok c z a z' ∧ b = f a := by
  obtain ⟨a, h', e⟩ := (leads_bind (c z) _ _).1 h
  cases e; exact ⟨a.1, h', rfl⟩
theorem Goes.now {f : State T → Led T X β} {b} (h : Goes ok (now >>= f) z b z') : Goes ok (f z.2.1) z b z' := h
theorem Goes.memory {f : X → Led T X β} {b} (h : Goes ok (memory >>= f) z b z') : Goes ok (f z.1) z b z' := h
theorem Goes.mapM {ι : Type} {c : ι → Led T X α} {R : ι → ι → Prop} {I : X × State T × (ℕ → T.V) → Prop} {P : ι → X × State T × (ℕ → T.V) → Prop}
    {Q : ι → α → X × State T × (ℕ → T.V) → Prop} {l : List ι} (apart : l.Pairwise R)
    (one : ∀ i ∈ l, ∀ z a z', I z → P i z → Goes ok (c i) z a z' →
      I z' ∧ Q i a z' ∧ ∀ j ∈ l, (R i j → P j z → P j z') ∧ (R j i → ∀ b, Q j b z → Q j b z'))
    {r} (h : Goes ok (l.mapM c) z r z') (inv : I z) (pre : ∀ i ∈ l, P i z) : I z' ∧ List.Forall₂ (fun i a => Q i a z') l r := by
  suffices ∀ l', l' ⊆ l → l'.Pairwise R → ∀ z r, Goes ok (l'.mapM c) z r z' → I z → (∀ i ∈ l', P i z) → (I z' ∧ List.Forall₂ (fun i a => Q i a z') l' r) ∧
    ∀ j ∈ l, (∀ i ∈ l', R j i) → ∀ b, Q j b z → Q j b z' from (this l (List.Subset.refl _) apart z r h inv pre).1
  intro l' sub apart
  induction apart with
  | nil => intro z r h inv _; obtain ⟨rfl, rfl⟩ := h.pure; exact ⟨⟨inv, .nil⟩, fun _ _ _ _ h => h⟩
  | @cons i l' hi _ ih =>
    intro z r h inv pre
    rw [List.mapM_cons] at h
    obtain ⟨a, z₁, h₁, h⟩ := h.bind; obtain ⟨r', z₂, h₂, h⟩ := h.bind; obtain ⟨rfl, rfl⟩ := h.pure
    obtain ⟨mem, sub⟩ := List.cons_subset.1 sub
    obtain ⟨i₁, q, keep⟩ := one i mem z a z₁ inv (pre i (.head _)) h₁
    obtain ⟨⟨i₂, all⟩, back⟩ := ih sub z₁ r' h₂ i₁ fun j hj => (keep j (sub hj)).1 (hi j hj) (pre j (.tail _ hj))
    exact ⟨⟨i₂, .cons (back i mem hi a q) all⟩, fun j hj e b q => back j hj (fun i hi => e i (.tail _ hi)) b ((keep j hj).2 (e i (.head _)) b q)⟩

theorem Goes.doActOn {x : Act T} {o} (e : Goes ok (doAct D C x) z o z') (h : Reached D C z.2) (hx : x.bears = false) :
    Reached D C z'.2 ∧ z'.1 = z.1 ∧ z'.2.2 = z.2.2 ∧ ((o = none ∧ z' = z ∧ Leads ok (step D C z.2.2 x z.2.1).run none) ∨
      ∃ out, o = some out ∧ Leads ok (step D C z.2.2 x z.2.1).run (some (out, z'.2.1))) := by
  replace e := (leads_map ..).1 e
  obtain ⟨r, e, f⟩ := e
  cases f
  have hk := (handed_of (D := D) (k := z.2.2) hx).1
  rcases leads_keyed e with ⟨rfl, a⟩ | ⟨out, a, b, -, c⟩
  · exact ⟨h, rfl, rfl, .inl ⟨rfl, rfl, hk ▸ a⟩⟩
  · exact ⟨(h.keyed e).1, rfl, b.trans hk, .inr ⟨out, by rw [a]; rfl, by rwa [b, hk] at c⟩⟩
theorem Goes.doAct {x : Act T} {o} (e : Goes ok (doAct D C x) z o z') (h : Reached D C z.2) (hx : x.bears = false) :
    Reached D C z'.2 ∧ z'.1 = z.1 ∧ z'.2.2 = z.2.2 ∧ ((o = none ∧ z' = z ∧ ¬ Sure (step D C z.2.2 x z.2.1)) ∨
      ∃ out, o = some out ∧ Leads ok (step D C z.2.2 x z.2.1).run (some (out, z'.2.1))) :=
  (e.doActOn h hx).imp_right (.imp_right (.imp_right (.imp_left fun ⟨a, b, c⟩ => ⟨a, b, fun n => n c.can⟩)))

/-- The good places keep what they hold, and their runs with the numbers `num`. -/
structure Calm (v : Invite T) (good : Role → Bool) (num : Role → Option ℕ) (s s' : State T) : Prop extends Before s s' where
  kept : ∀ j ∈ v.invited, good j = true → Kept (v.owner j) (num j) s s'
theorem Calm.refl : Calm v good num s s := ⟨.refl _, fun _ _ _ => .refl⟩
theorem Calm.trans (a : Calm v good num s s') (b : Calm v good num s' s'') : Calm v good num s s'' :=
  ⟨a.toBefore.trans b.toBefore, fun j h g => (a.kept j h g).trans (b.kept j h g)⟩
theorem Calm.none (a : Calm v good num s s') : Calm v good (fun _ => none) s s' := ⟨a.toBefore, fun j h g => (a.kept j h g).none⟩
/-- The same if `S` holds. If it fails, runs may end. -/
structure Still (D : Design T) (S : Prop) (v : Invite T) (good : Role → Bool) (num : Role → Option ℕ) (s s' : State T) : Prop extends Before s s' where
  (calm : S → Calm v good num s s') (lasts : ∀ j ∈ v.invited, good j = true → Lasts D S (v.owner j) (num j) s s')
theorem Calm.still {S} (a : Calm v good num s s') : Still D S v good num s s' := ⟨a.toBefore, fun _ => a, fun j h g => (a.kept j h g).lasts⟩
theorem Still.trans {S} (a : Still D S v good num s s') (b : Still D S v good num s' s'') : Still D S v good num s s'' :=
  ⟨a.toBefore.trans b.toBefore, fun p => (a.calm p).trans (b.calm p), fun j h g => (a.lasts j h g).trans (b.lasts j h g)⟩
theorem Still.none {S} (a : Still D S v good num s s') : Still D S v good (fun _ => none) s s' :=
  ⟨a.toBefore, fun p => (a.calm p).none, fun _ _ _ => ⟨a.toBefore, nofun⟩⟩
theorem Goes.gapMay (hH : Injective D.H) {A : Cheats T X} {S : Prop} {r u} (e : Goes ok (gap D C A v good num r) z u z') (h : Reached D C z.2)
    (steady : S → A.faults = false) : Reached D C z'.2 ∧ Still D S v good num z.2.1 z'.2.1 := by
  replace e := (leads_map ..).1 e
  obtain ⟨y, e, f⟩ := e
  cases f
  refine leads_serve (P := fun s => Reached D C s ∧ Still D S v good num z.2.1 s.1) (fun x s r ⟨a, b⟩ e => ?_) ⟨h, Calm.refl.still⟩ e
  split at e
  · rename_i free
    obtain ⟨c, d | ⟨tr, t, d⟩⟩ := a.keyed e
    · exact ⟨c, d ▸ b⟩
    by_cases f : A.faults = false ∨ x.fault = false
    · exact ⟨c, b.trans (Calm.still ⟨d.before, fun j hj g => d.kept hH t (Free.spares free f hj g)⟩)⟩
    · have no (p : S) := f (.inl (steady p))
      exact ⟨c, b.trans ⟨d.before, fun p => (no p).elim, fun _ _ _ => d.lasts t (eq_true_of_ne_false fun e => f (.inr e)) no⟩⟩
  · cases e; exact ⟨a, b⟩
theorem Goes.gap (hH : Injective D.H) {A : Cheats T X} {r u} (e : Goes ok (gap D C A v good num r) z u z') (h : Reached D C z.2) (steady : A.faults = false) :
    Reached D C z'.2 ∧ Calm v good num z.2.1 z'.2.1 := (e.gapMay hH (S := True) h fun _ => steady).imp_right (·.calm trivial)

/-- The good roles in the list have runs of their own. -/
def Apart (v : Invite T) (good : Role → Bool) (cast : List Role) (n : Role → ℕ) : Prop :=
  ∀ i ∈ cast, ∀ j ∈ cast, good i = true → good j = true → (v.owner i, n i) = (v.owner j, n j) → i = j
/-- The act touches no run but run `n` of `p`, removes nothing and hands in no key. -/
def Aims (x : Act T) (p : Place) (n : ℕ) : Prop := x.bears = false ∧ x.stops = none ∧ ∀ q m, x.Touches q m → q = p ∧ m = n
theorem lookup_forall₂ {ι : Type} [BEq ι] [LawfulBEq ι] {l : List ι} {r : List (ι × α)} {Q : ι → α → Prop} (h : List.Forall₂ (fun i a => a.1 = i ∧ Q i a.2) l r) :
    (∀ j ∈ l, ∃ a, r.lookup j = some a ∧ Q j a) ∧ ∀ y ∈ r, y.1 ∈ l ∧ Q y.1 y.2 := by
  induction h with
  | nil => exact ⟨nofun, nofun⟩
  | @cons i a l r h _ ih =>
    obtain ⟨_, a⟩ := a; obtain ⟨rfl, q⟩ := h
    refine ⟨fun j hj => ?_, fun y hy => ?_⟩
    · rw [List.lookup_cons]; split
      · next e => cases eq_of_beq e; exact ⟨a, rfl, q⟩
      · next e => exact ih.1 j ((List.mem_cons.1 hj).resolve_left (by simpa using e))
    · rcases List.mem_cons.1 hy with rfl | hy
      exacts [⟨.head _, q⟩, (ih.2 y hy).imp_left (.tail _)]
/-- One act for each good role that is not late, on its own run. Under the tests `P` a refusal gives `E`, and all other roles keep their runs. -/
theorem Goes.doAllMay (hH : Injective D.H) {A : Cheats T X} {l : List Role} {x : Role → Act T} {r} (e : Goes ok (doAll D C A good l x) z r z') (h : Reached D C z.2)
    {n : Role → ℕ} {cast} (apart : Apart v good cast n) (nd : l.Nodup) (sub : ∀ j ∈ l, j ∈ cast) (acts : ∀ j, Aims (x j) (v.owner j) (n j)) {E : Prop}
    {P : Role → State T → Prop} {Q : Role → List (Val T) → State T → Prop} (pre : ∀ j ∈ l, good j = true → A.late z.1 j = false → P j z.2.1)
    (keepP : ∀ j s s', Kept (v.owner j) (some (n j)) s s' → P j s → P j s') (keepQ : ∀ j o s s', Kept (v.owner j) (some (n j)) s s' → Q j o s → Q j o s')
    (one : ∀ j ∈ l, good j = true → ∀ k s tr, Trace D C k (s :: tr) → P j s →
      (Leads ok (step D C k (x j) s).run none → E) ∧ ∀ o s', Leads ok (step D C k (x j) s).run (some (o, s')) → Q j o s') :
    Reached D C z'.2 ∧ z'.1 = z.1 ∧ Calm v good (fun j => if j ∈ cast ∧ ¬ (j ∈ l ∧ A.late z.1 j = false) then some (n j) else none) z.2.1 z'.2.1 ∧
      (∀ y, y ∈ refused r ↔ y.1 ∈ l ∧ good y.1 = true ∧ r.lookup y.1 = some none ∧ y.2 = false) ∧ ∀ j ∈ l, good j = true →
        if A.late z.1 j then r.lookup j = some none else (r.lookup j = some none ∧ E ∧ P j z'.2.1) ∨ ∃ o, r.lookup j = some (some o) ∧ Q j o z'.2.1 := by
  obtain ⟨⟨a, b, c⟩, all⟩ := Goes.mapM (R := (· ≠ ·)) (I := fun w => Reached D C w.2 ∧ w.1 = z.1 ∧
      Calm v good (fun j => if j ∈ cast ∧ ¬ (j ∈ l ∧ A.late z.1 j = false) then some (n j) else none) z.2.1 w.2.1)
    (P := fun j w => A.late z.1 j = false → P j w.2.1)
    (Q := fun j a w => a.1 = j ∧ if A.late z.1 j then a.2 = none else (a.2 = none ∧ E ∧ P j w.2.1) ∨ ∃ o, a.2 = some o ∧ Q j o w.2.1) (nd.filter _)
    (fun i hi w a w' ⟨i₁, i₂, i₃⟩ p e => by
      obtain ⟨hi, g⟩ := List.mem_filter.1 hi
      split at e
      · next late => obtain ⟨rfl, rfl⟩ := e.pure; exact ⟨⟨i₁, i₂, i₃⟩, ⟨rfl, by rw [if_pos late]⟩, fun _ _ => ⟨fun _ h => h, fun _ _ h => h⟩⟩
      rename_i late
      replace e := e.map
      obtain ⟨o, e, rfl⟩ := e
      obtain ⟨tr, t⟩ := id i₁
      replace p := p (by simpa using late)
      obtain ⟨sure, post⟩ := one i hi g _ _ _ t p
      replace e := e.doActOn i₁ (acts i).1
      obtain ⟨j₁, j₂, -, ⟨rfl, rfl, no⟩ | ⟨out, rfl, e⟩⟩ := e
      · exact ⟨⟨i₁, i₂, i₃⟩, ⟨rfl, by rw [if_neg late]; exact .inl ⟨rfl, sure no, p⟩⟩, fun _ _ => ⟨fun _ h => h, fun _ _ h => h⟩⟩
      have d := Can.did e.can
      have other {j} (hj : j ∈ cast) (gj : good j = true) (ne : i ≠ j) : Kept (v.owner j) (some (n j)) w.2.1 w'.2.1 :=
        d.kept hH t ⟨by rw [(acts i).2.1]; nofun, fun m e f => ne (apart i (sub i hi) j hj g gj (by
          cases e; obtain ⟨u, w⟩ := (acts i).2.2 _ _ f; rw [u, w]))⟩
      refine ⟨⟨j₁, j₂.trans i₂, i₃.trans ⟨d.before, fun j hj gj => ?_⟩⟩, ⟨rfl, by rw [if_neg late]; exact .inr ⟨out, rfl, post _ _ e⟩⟩, fun j hj => ?_⟩
      · split
        · next c => exact other c.1 gj (by rintro rfl; exact c.2 ⟨hi, by simpa using late⟩)
        · exact d.kept hH t ⟨by rw [(acts i).2.1]; nofun, nofun⟩
      · obtain ⟨hj, gj⟩ := List.mem_filter.1 hj
        refine ⟨fun ne p l => keepP j _ _ (other (sub j hj) gj ne) (p l), fun ne b ⟨u, q⟩ => ⟨u, ?_⟩⟩
        have k := other (sub j hj) gj ne.symm
        split at q <;> rename_i c
        exacts [by rwa [if_pos c], by rw [if_neg c]; exact q.imp (.imp_right (.imp_right (keepP j _ _ k))) fun ⟨o, w, q⟩ => ⟨o, w, keepQ j o _ _ k q⟩])
    e.memory ⟨h, rfl, .refl⟩ fun j hj => pre j (List.mem_filter.1 hj).1 (List.mem_filter.1 hj).2
  have keys : (r.map Prod.fst).Nodup := by
    rw [show r.map Prod.fst = l.filter good from
      List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 (List.Forall₂.flip (all.imp fun _ _ h => h.1))]; exact nd.filter _
  obtain ⟨u, w⟩ := lookup_forall₂ (Q := fun j a => if A.late z.1 j then a = none else (a = none ∧ E ∧ P j z'.2.1) ∨ ∃ o, a = some o ∧ Q j o z'.2.1) all
  refine ⟨a, b, c, fun y => ?_, fun j hj g => ?_⟩
  · simp only [refused, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨⟨j, o⟩, ⟨hy, no⟩, rfl⟩
      obtain ⟨m, -⟩ := w _ hy
      obtain ⟨_, e, -⟩ := u j m
      cases Option.isNone_iff_eq_none.1 no
      cases List.inj_on_of_nodup_map keys hy (mem_of_lookup e) rfl
      exact ⟨(List.mem_filter.1 m).1, (List.mem_filter.1 m).2, e, rfl⟩
    · exact fun ⟨_, _, e, f⟩ => ⟨_, ⟨mem_of_lookup e, rfl⟩, Prod.ext rfl f.symm⟩
  · obtain ⟨_, e, q⟩ := u j (List.mem_filter.2 ⟨hj, g⟩)
    split <;> rename_i c
    · rw [if_pos c] at q; rw [e, q]
    · rw [if_neg c] at q; exact q.imp (.imp_left fun q => by rw [e, q]) fun ⟨o, q, w⟩ => ⟨o, by rw [e, q], w⟩
/-- The same, where none is refused. -/
theorem Goes.doAllOn (hH : Injective D.H) {A : Cheats T X} {l : List Role} {x : Role → Act T} {r} (e : Goes ok (doAll D C A good l x) z r z') (h : Reached D C z.2)
    {n : Role → ℕ} {cast} (apart : Apart v good cast n) (nd : l.Nodup) (sub : ∀ j ∈ l, j ∈ cast) (acts : ∀ j, Aims (x j) (v.owner j) (n j))
    {P : Role → State T → Prop} {Q : Role → List (Val T) → State T → Prop} (pre : ∀ j ∈ l, good j = true → A.late z.1 j = false → P j z.2.1)
    (keepP : ∀ j s s', Kept (v.owner j) (some (n j)) s s' → P j s → P j s') (keepQ : ∀ j o s s', Kept (v.owner j) (some (n j)) s s' → Q j o s → Q j o s')
    (one : ∀ j ∈ l, good j = true → ∀ k s tr, Trace D C k (s :: tr) → P j s →
      ¬ Leads ok (step D C k (x j) s).run none ∧ ∀ o s', Leads ok (step D C k (x j) s).run (some (o, s')) → Q j o s') :
    Reached D C z'.2 ∧ z'.1 = z.1 ∧ Calm v good (fun j => if j ∈ cast ∧ ¬ (j ∈ l ∧ A.late z.1 j = false) then some (n j) else none) z.2.1 z'.2.1 ∧
      (∀ y, y ∈ refused r ↔ y.1 ∈ l ∧ good y.1 = true ∧ A.late z.1 y.1 = true ∧ y.2 = false) ∧
      ∀ j ∈ l, good j = true → if A.late z.1 j then r.lookup j = some none else ∃ o, r.lookup j = some (some o) ∧ Q j o z'.2.1 := by
  obtain ⟨a, b, c, d, f⟩ := e.doAllMay hH h apart nd sub acts (E := False) pre keepP keepQ one
  refine ⟨a, b, c, fun y => (d y).trans (and_congr_right fun m => and_congr_right fun g => and_congr_left' ?_), fun j hj g => ?_⟩
  · have := f _ m g
    split at this <;> rename_i c
    · exact iff_of_true this c
    · exact iff_of_false (fun e => this.elim (·.2.1) fun ⟨_, u, _⟩ => nomatch e.symm.trans u) c
  · have := f j hj g
    split at this <;> rename_i c
    exacts [by rwa [if_pos c], by rw [if_neg c]; exact this.resolve_left (·.2.1)]
/-- The same, with steps that pass on all answers of the table. -/
theorem Goes.doAll (hH : Injective D.H) {A : Cheats T X} {l : List Role} {x : Role → Act T} {r} (e : Goes ok (doAll D C A good l x) z r z') (h : Reached D C z.2)
    {n : Role → ℕ} {cast} (apart : Apart v good cast n) (nd : l.Nodup) (sub : ∀ j ∈ l, j ∈ cast) (acts : ∀ j, Aims (x j) (v.owner j) (n j))
    {P : Role → State T → Prop} {Q : Role → List (Val T) → State T → Prop} (pre : ∀ j ∈ l, good j = true → A.late z.1 j = false → P j z.2.1)
    (keepP : ∀ j s s', Kept (v.owner j) (some (n j)) s s' → P j s → P j s') (keepQ : ∀ j o s s', Kept (v.owner j) (some (n j)) s s' → Q j o s → Q j o s')
    (one : ∀ j ∈ l, good j = true → ∀ k s tr, Trace D C k (s :: tr) → P j s →
      Sure (step D C k (x j) s) ∧ ∀ o s', Leads ok (step D C k (x j) s).run (some (o, s')) → Q j o s') :
    Reached D C z'.2 ∧ z'.1 = z.1 ∧ Calm v good (fun j => if j ∈ cast ∧ ¬ (j ∈ l ∧ A.late z.1 j = false) then some (n j) else none) z.2.1 z'.2.1 ∧
      (∀ y, y ∈ refused r ↔ y.1 ∈ l ∧ good y.1 = true ∧ A.late z.1 y.1 = true ∧ y.2 = false) ∧
      ∀ j ∈ l, good j = true → if A.late z.1 j then r.lookup j = some none else ∃ o, r.lookup j = some (some o) ∧ Q j o z'.2.1 :=
  e.doAllOn hH h apart nd sub acts pre keepP keepQ fun j hj g k s tr t p => (one j hj g k s tr t p).imp_left fun n c => n c.can

/-- All findings lie in the list. No good role is identified, and a good role is silent only if the adversary can make roles late. -/
def Fair (A : Cheats T X) (good : Role → Bool) (l : List Role) (out : Found) : Prop :=
  ∀ y ∈ out, y.1 ∈ l ∧ (good y.1 = true → y.2 = false ∧ ∃ x j, A.late x j = true)
/-- The same, where a good role may also be silent if `S` fails. -/
def Just (S : Prop) (A : Cheats T X) (good : Role → Bool) (l : List Role) (out : Found) : Prop :=
  ∀ y ∈ out, y.1 ∈ l ∧ (good y.1 = true → y.2 = false ∧ (S → ∃ x j, A.late x j = true))
section
variable {A : Cheats T X} {S : Prop} {l l' : List Role} {out out' : Found} {M : Type} {m : Role → Option M} {test : Role → M → Bool} {j : Role}
theorem Fair.nil : Fair A good l [] := nofun
theorem Fair.append (a : Fair A good l out) (b : Fair A good l out') : Fair A good l (out ++ out') := fun y h => (List.mem_append.1 h).elim (a y) (b y)
theorem Fair.mono (a : Fair A good l out) (h : ∀ j ∈ l, j ∈ l') : Fair A good l' out := fun y e => (a y e).imp_left (h _)
theorem Fair.just (a : Fair A good l out) : Just S A good l out := fun y h => (a y h).imp_right fun b g => (b g).imp_right fun c _ => c
theorem Just.fair (a : Just S A good l out) (s : S) : Fair A good l out := fun y h => (a y h).imp_right fun b g => (b g).imp_right (· s)
theorem Just.append (a : Just S A good l out) (b : Just S A good l out') : Just S A good l (out ++ out') := fun y h => (List.mem_append.1 h).elim (a y) (b y)
theorem Just.mono (a : Just S A good l out) (h : ∀ j ∈ l, j ∈ l') : Just S A good l' out := fun y e => (a y e).imp_left (h _)
theorem Fair.refused {x} (h : ∀ y, y ∈ out ↔ y.1 ∈ l ∧ good y.1 = true ∧ A.late x y.1 = true ∧ y.2 = false) : Fair A good l out :=
  fun y e => let ⟨a, _, b, c⟩ := (h y).1 e; ⟨a, fun _ => ⟨c, _, _, b⟩⟩
/-- One act for each good role, which passes if `S` holds and the role is not late. -/
theorem Goes.doAllIf (hH : Injective D.H) {x : Role → Act T} {r} (e : Goes ok (KeyMoves.doAll D C A good l x) z r z') (h : Reached D C z.2)
    {n : Role → ℕ} {cast} (apart : Apart v good cast n) (nd : l.Nodup) (sub : ∀ j ∈ l, j ∈ cast) (acts : ∀ j, Aims (x j) (v.owner j) (n j))
    {P : Role → State T → Prop} {Q : Role → List (Val T) → State T → Prop} (pre : ∀ j ∈ l, good j = true → A.late z.1 j = false → P j z.2.1)
    (keepP : ∀ j s s', Kept (v.owner j) (some (n j)) s s' → P j s → P j s') (keepQ : ∀ j o s s', Kept (v.owner j) (some (n j)) s s' → Q j o s → Q j o s')
    (one : ∀ j ∈ l, good j = true → ∀ k s tr, Trace D C k (s :: tr) → P j s →
      (S → Sure (step D C k (x j) s)) ∧ ∀ o s', Leads ok (step D C k (x j) s).run (some (o, s')) → Q j o s') :
    Reached D C z'.2 ∧ z'.1 = z.1 ∧ Calm v good (fun j => if j ∈ cast ∧ ¬ (j ∈ l ∧ A.late z.1 j = false) then some (n j) else none) z.2.1 z'.2.1 ∧
      Just S A good l (refused r) ∧ ∀ j ∈ l, good j = true → (r.lookup j = some none ∧ (j, false) ∈ refused r ∧ (S → ∃ x j, A.late x j = true)) ∨
        ∃ o, r.lookup j = some (some o) ∧ Q j o z'.2.1 := by
  obtain ⟨a, b, c, d, f⟩ := e.doAllMay hH h apart nd sub acts (E := ¬ S) pre keepP keepQ fun j hj g k s tr t p =>
    (one j hj g k s tr t p).imp_left fun sure no s => sure s no.can
  have all (j) (hj : j ∈ l) (g : good j = true) : (r.lookup j = some none ∧ (j, false) ∈ refused r ∧ (S → ∃ x j, A.late x j = true)) ∨
      ∃ o, r.lookup j = some (some o) ∧ Q j o z'.2.1 := by
    have := f j hj g
    split at this
    · exact .inl ⟨this, (d _).2 ⟨hj, g, this, rfl⟩, fun _ => ⟨_, _, ‹_›⟩⟩
    · exact this.imp_left fun ⟨u, w, _⟩ => ⟨u, (d _).2 ⟨hj, g, u, rfl⟩, (absurd · w)⟩
  exact ⟨a, b, c, fun y hy => let ⟨u, g, w, p⟩ := (d y).1 hy
    ⟨u, fun _ => ⟨p, ((all _ u g).resolve_right fun ⟨_, e, _⟩ => nomatch w.symm.trans e).2.2⟩⟩, all⟩
theorem timely_of {x} (h : ∀ y, y ∈ out ↔ y.1 ∈ l ∧ good y.1 = true ∧ A.late x y.1 = true ∧ y.2 = false) (hj : j ∈ l) (g : good j = true)
    (e : j ∉ out.map (·.1)) : A.late x j = false := Bool.eq_false_iff.2 fun c => e (List.mem_map.2 ⟨(j, false), (h _).2 ⟨hj, g, c, rfl⟩, rfl⟩)
theorem mem_judge {y} : y ∈ judge l m test ↔ y.1 ∈ l ∧ ((m y.1 = none ∧ y.2 = false) ∨ ∃ a, m y.1 = some a ∧ test y.1 a = false ∧ y.2 = true) := by
  obtain ⟨j, b⟩ := y
  simp only [judge, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, e⟩
    split at e
    · cases e; exact ⟨hi, .inl ⟨‹_›, rfl⟩⟩
    · split at e <;> cases e; exact ⟨hi, .inr ⟨_, ‹_›, Bool.eq_false_iff.2 ‹_›, rfl⟩⟩
  · rintro ⟨hi, ⟨e, rfl⟩ | ⟨a, e, f, rfl⟩⟩ <;> exact ⟨j, hi, by simp [*]⟩
theorem passes_judge (hj : j ∈ l) : j ∉ (judge l m test).map (·.1) ↔ ∃ a, m j = some a ∧ test j a = true := by
  simp only [List.mem_map, mem_judge, Prod.exists, exists_and_right, exists_eq_right, hj, true_and]
  rcases m j with _ | a <;> simp
theorem Just.judge (h : ∀ j ∈ l, good j = true → (m j = none ∧ (S → ∃ x j, A.late x j = true)) ∨ ∃ a, m j = some a ∧ test j a = true) :
    Just S A good l (judge l m test) := fun y e => by
  obtain ⟨hy, e⟩ := mem_judge.1 e
  refine ⟨hy, fun g => ?_⟩
  rcases h _ hy g with ⟨a, b⟩ | ⟨a, b, c⟩ <;> rcases e with ⟨d, f⟩ | ⟨_, d, f, -⟩ <;> first | exact ⟨f, b⟩ | simp_all
theorem Fair.judge (h : ∀ j ∈ l, good j = true → (m j = none ∧ ∃ x j, A.late x j = true) ∨ ∃ a, m j = some a ∧ test j a = true) :
    Fair A good l (judge l m test) := fun y e => by
  obtain ⟨hy, e⟩ := mem_judge.1 e
  refine ⟨hy, fun g => ?_⟩
  rcases h _ hy g with ⟨a, b⟩ | ⟨a, b, c⟩ <;> rcases e with ⟨d, f⟩ | ⟨_, d, f, -⟩ <;> simp_all
end

end KeyMoves
