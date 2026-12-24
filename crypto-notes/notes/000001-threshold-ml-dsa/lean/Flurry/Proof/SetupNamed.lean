import Flurry.Proof.BaseVia
/-! # The parties' code reads pair keys only in the rows of parties that hold a state -/
noncomputable section
open Common
namespace Flurry.Setup
open Classical Finset Function
variable {G : Setting} {Q σ α β γ δ : Type} {R : Q → Type}

theorem bind_congr_leaves {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) {f f' : α → Prog Q R β} (e : ∀ a, P a → f a = f' a) :
    p >>= f = p >>= f' := by
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (h r))
abbrev Table (G : Setting) := Mem G → Party G → Party G → PairKey
variable {π π' : Table G}
def withPair (π : Table G) (s : Secrets G) : Secrets G := { s with pair := π }
/-- p' on the table π' is p on the table π, with its value read through f. -/
structure Sim (π π' : Table G) (f : α → β) (p : Act (Secrets G) (Low G) α) (p' : Act (Secrets G) (Low G) β) : Prop where
  out : ∀ s, s.pair = π → p'.run (withPair π' s) = (fun r => (r.1.map f, withPair π' r.2)) <$> p.run s ∧
    Leaves (fun r => r.2.pair = π) (p.run s)
namespace Sim
variable {f : γ → δ} {k : α → Act (Secrets G) (Low G) γ} {k' : α → Act (Secrets G) (Low G) δ}
theorem bind {p p' : Act (Secrets G) (Low G) α} (h : Sim π π' id p p') (hk : ∀ a, Sim π π' f (k a) (k' a)) :
    Sim π π' f (p >>= k) (p' >>= k') := ⟨fun s hs => by
  rw [act_run_bind, act_run_bind, (h.1 s hs).1, bind_map_left, _root_.map_bind]
  refine ⟨bind_congr_leaves (h.1 s hs).2 ?_, leaves_bind' (h.1 s hs).2 ?_⟩
  · rintro ⟨_ | a, s'⟩ e; exacts [rfl, ((hk a).1 s' e).1]
  · rintro ⟨_ | a, s'⟩ e; exacts [e, ((hk a).1 s' e).2]⟩
theorem pure {a : γ} {b : δ} (e : f a = b) : Sim π π' f (Pure.pure a) (Pure.pure b) := ⟨fun _ hs => ⟨e ▸ rfl, hs⟩⟩
theorem need (o : Option α) (hk : ∀ a, o = some a → Sim π π' f (k a) (k' a)) : Sim π π' f (need o >>= k) (need o >>= k') := by
  cases o with
  | none => exact ⟨fun _ hs => ⟨rfl, hs⟩⟩
  | some a => exact hk a rfl
theorem test {k : Unit → Act (Secrets G) (Low G) γ} {k' : Unit → Act (Secrets G) (Low G) δ} (p : Prop)
    (hk : Sim π π' f (k ()) (k' ())) : Sim π π' f (test p >>= k) (test p >>= k') := need _ fun _ _ => hk
theorem up (p : Prog _ (Low G) α) : Sim π π' id (up p) (up p) := ⟨fun s hs =>
  ⟨by rw [up_run, up_run, Functor.map_map]; rfl, leaves_map' _ fun _ => hs⟩⟩
theorem get {k : Secrets G → Act (Secrets G) (Low G) γ} {k' : Secrets G → Act (Secrets G) (Low G) δ}
    (hk : ∀ s, s.pair = π → Sim π π' f (k s) (k' (withPair π' s))) : Sim π π' f (get >>= k) (get >>= k') :=
  ⟨fun s hs => (hk s hs).1 s hs⟩
theorem modify {k : Unit → Act (Secrets G) (Low G) γ} {k' : Unit → Act (Secrets G) (Low G) δ} (e : Secrets G → Secrets G)
    (h : ∀ s, (e s).pair = s.pair) (h' : ∀ s, e (withPair π' s) = withPair π' (e s)) (hk : Sim π π' f (k ()) (k' ())) :
    Sim π π' f (modify e >>= k) (modify e >>= k') := ⟨fun s hs => by
  have := hk.1 (e s) ((h s).trans hs)
  rw [← h'] at this; exact this⟩
theorem ite (c : Prop) [Decidable c] {p q : Act (Secrets G) (Low G) γ} {p' q' : Act (Secrets G) (Low G) δ}
    (h : Sim π π' f p p') (h' : Sim π π' f q q') : Sim π π' f (if c then p else q) (if c then p' else q') := by
  split_ifs <;> assumption
theorem each {n : ℕ} {p p' : Fin n → Act (Secrets G) (Low G) α} (h : ∀ i, Sim π π' id (p i) (p' i)) :
    Sim π π' id (each n p) (each n p') := by
  induction n with
  | zero => exact pure rfl
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => pure rfl
theorem map {p p' : Act (Secrets G) (Low G) α} (e : α → β) (h : Sim π π' id p p') : Sim π π' id (e <$> p) (e <$> p') := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact h.bind fun _ => pure rfl
variable (A : Mat) {m m' : Mem G} {i : Party G}
theorem callG (x : GIn G) : Sim π π' id ((real A).callG x) ((real A).callG x) := ⟨fun s hs =>
  ⟨by
    show _ <$> _ = _ <$> _ <$> _
    rw [Functor.map_map]; congr 1; funext v; cases mark x v <;> rfl,
  leaves_map' _ fun v => by cases mark x v <;> exact hs⟩⟩
theorem callH (y : Bytes) : Sim π π' id (liftM ((real (G := G) A).callH y)) (liftM ((real (G := G) A).callH y)) := ⟨fun s hs =>
  ⟨by simp only [lift_run, Code.callH, Functor.map_map]; rfl,
    by rw [lift_run, Code.callH, Functor.map_map]; exact leaves_map' _ fun _ => hs⟩⟩
theorem pads (S st sd d) : Sim π π' id ((real A).pads S st sd d) ((real A).pads S st sd d) :=
  each fun _ => ite _ ((callG A _).bind fun _ => test _ (pure rfl)) (pure rfl)
theorem turns (k) : Sim π π' id ((real A).turns k) ((real A).turns k) := (callG A _).map _
theorem spins (k) : Sim π π' id ((real A).spins k) ((real A).spins k) := (callG A _).map _
theorem muOf (pk msg) : Sim π π' id (liftM (muOf (real (G := G) A).callH pk msg)) (liftM (muOf (real (G := G) A).callH pk msg)) := by
  rw [lift_muOf]; exact (callH A _).bind fun _ => (callH A _).bind fun _ => pure rfl
theorem close (e : m'.next = m.next) (st v) : Sim π π' id (close m st v) (close m' st v) := by
  unfold Flurry.close; rw [e]
  exact (up _).bind fun _ => (up _).bind fun _ => modify _ (fun _ => rfl) (fun _ => rfl) (pure rfl)
theorem commit (e : m'.next = m.next) (k) : Sim π π' id ((real A).commit m k) ((real A).commit m' k) := by
  dsimp only [real]; rw [e]
  exact (up _).bind fun _ => modify _ (fun _ => rfl) (fun _ => rfl) (close e _ _)
theorem opens (o k) : Sim π π' id ((real A).open m o k) ((real A).open m' o k) := get fun _ _ => pure rfl
theorem reveal (τ k a ct) : Sim π π' id ((real A).reveal m τ k a ct) ((real A).reveal m' τ k a ct) := get fun _ _ => pure rfl
variable (h : ∀ j, π' m' i j = π m i j)
include h
omit A in
theorem paired (j x) : Sim π π' id (paired m i j x) (paired m' i j x) := get fun s hs => by
  show Sim π π' id _ (Flurry.up (call (Sum.inr (GIn.pair (π' m' i j) x))))
  rw [h, hs]; exact up _
theorem offer (e : m'.next = m.next) (grp) : Sim π π' id ((real A).offer m grp i) ((real A).offer m' grp i) := by
  dsimp only [real]
  refine (up _).bind fun _ => (close e _ _).bind fun _ => bind (each fun j => ?_) fun _ => pure rfl
  exact paired h j (.deal ..)
variable {k : Key G} (e : k.i = i)
include e
omit A in
theorem share (κ r g x) : Sim π π' id (share m κ k r g x) (share m' κ k r g x) := by
  subst e; unfold Flurry.share
  refine bind (each fun j => ite _ ?_ (pure rfl)) fun _ => modify _ (fun _ => rfl) (fun _ => rfl) ?_
  exacts [paired h _ (.deal ..), paired h _ (.keep ..)]
theorem enter (κ r g x v) : Sim π π' id ((real A).enter m κ k r g x v) ((real A).enter m' κ k r g x v) :=
  (share h e κ r g x).bind fun _ => test _ (up _)
theorem give (j x) : Sim π π' id ((real A).give m k j x) ((real A).give m' k j x) := by subst e; exact paired h _ (.tag ..)
theorem take (j x tag) : Sim π π' id ((real A).take m k j x tag) ((real A).take m' k j x tag) := by
  subst e; exact (paired h _ (.tag ..)).bind fun _ => pure rfl
theorem answer (τ a ct g c β) : Sim π π' id ((real A).answer m τ k a ct g c β) ((real A).answer m' τ k a ct g c β) := by
  subst e; dsimp only [real]
  refine bind (each fun j => ite _ ?_ (pure rfl)) fun _ => get fun _ _ => pure rfl
  exact paired h _ (.mask ..)
end Sim

def withNamed (n : Party G → Party G → PairKey) (m : Mem G) : Mem G := { m with named := n }
/-- Each offer and each key belongs to a party of J. -/
def Within (J : Finset (Party G)) (m : Mem G) : Prop :=
  (∀ o a, m.offers o = some a → a.i ∈ J) ∧ ∀ κ k, m.keys κ = some k → k.i ∈ J
/-- The call names no key, shows no state, and makes states for parties of J alone. -/
def Allowed (J : Finset (Party G)) : Call G → Prop
  | .name .. | .peek => False | .offer _ i | .enter _ i .. => i ∈ J | _ => True
variable {J : Finset (Party G)} {m : Mem G} {n : Party G → Party G → PairKey} {rho : Rho} {A : Mat} {x : Call G}
theorem sim_inner (hm : Within J m) (hx : Allowed J x) (h : ∀ i ∈ J, ∀ j, π' (withNamed n m) i j = π m i j) :
    Sim π π' (fun v => (v.1, withNamed n v.2)) (inner (real A) rho A m x) (inner (real A) rho A (withNamed n m) x) := by
  cases x with
  | g x => exact ⟨fun s hs => ⟨by show _ <$> _ = _ <$> _ <$> _; rw [Functor.map_map]; rfl, leaves_map' _ fun _ => hs⟩⟩
  | h y => exact ⟨fun s hs => ⟨by show _ <$> _ = _ <$> _ <$> _; rw [Functor.map_map]; rfl, leaves_map' _ fun _ => hs⟩⟩
  | name => cases hx
  | peek => cases hx
  | offer grp i => exact .test _ (.bind (.offer A (h i hx) rfl _) fun _ => .pure rfl)
  | «open» o e sum => exact .need _ fun _ _ => .test _ (.bind (.callG A _) fun _ => .bind (.opens A _ _) fun _ => .pure rfl)
  | agree κ j => exact .need _ fun k hk => .test _ (.bind (.give A (h _ (hm.2 κ k hk)) rfl _ _) fun _ => .pure rfl)
  | finish κ sp sum =>
    refine .need _ fun k hk => ?_
    cases k.done with
    | some d => exact .pure rfl
    | none =>
      exact .bind (.pads A _ _ _ _) fun _ => .bind (.turns A _) fun _ => .bind (.share (h _ (hm.2 κ k hk)) rfl _ _ _ _)
        fun _ => .pure rfl
  | check κ tag =>
    exact .need _ fun k hk => .need _ fun _ _ => .test _ (.bind (.each fun _ => .ite _
      (.take A (h _ (hm.2 κ k hk)) rfl _ _ _) (.pure rfl)) fun _ => .test _ (.pure rfl))
  | vouch κ => exact .need _ fun _ _ => .need _ fun _ _ => .test _ (.pure rfl)
  | commit κ => exact .need _ fun _ _ => .bind (.commit A rfl _) fun _ => .pure rfl
  | reveal κ τ salt S L sum msg =>
    exact .need _ fun _ _ => .need _ fun _ _ => .need _ fun _ _ => .test _ (.bind (.muOf A _ _) fun _ =>
      .bind (.reveal A _ _ _ _) fun _ => .pure rfl)
  | answer τ sd =>
    exact .need _ fun a _ => .need _ fun _ _ => .need _ fun k hk => .bind (.pads A _ _ _ _) fun _ => .bind (.spins A _) fun _ =>
      .bind (.callH A _) fun _ => .bind (.callH A _) fun _ => .bind (.callG A _) fun _ =>
      .bind (.answer A (h _ (hm.2 _ k hk)) rfl _ _ _ _ _ _) fun _ => .pure rfl
  | enter grp i r ds sum v =>
    exact .test _ (.bind (.turns A _) fun _ => .bind (.enter A (h i hx) rfl _ _ _ _ _) fun _ => .pure rfl)
  | give κ j nu γ => exact .need _ fun k hk => .test _ (.bind (.give A (h _ (hm.2 κ k hk)) rfl _ _) fun _ => .pure rfl)
  | take κ J γ tag =>
    exact .need _ fun k hk => .need _ fun _ _ => .bind (.each fun _ => .ite _ (.take A (h _ (hm.2 κ k hk)) rfl _ _ _)
      (.pure rfl)) fun _ => .pure rfl

/-! ## The states stay with the parties of J -/
def Ends (P : α → Prop) (p : Act σ R α) : Prop := ALeaves (fun _ => True) p fun r _ => ∀ v ∈ r, P v
theorem Ends.any {P : β → Prop} (p : Act σ R α) {f : α → Act σ R β} (h : ∀ a, Ends P (f a)) : Ends P (p >>= f) :=
  (ALeaves.any p).bind h fun _ _ _ h => by cases h
theorem Ends.need {P : β → Prop} (o : Option α) {f : α → Act σ R β} (h : ∀ a, o = some a → Ends P (f a)) :
    Ends P (need o >>= f) := by
  cases o with
  | none => exact fun _ _ _ h => by cases h
  | some a => exact h a rfl
theorem Ends.pure {P : α → Prop} {a : α} (h : P a) : Ends (σ := σ) (R := R) P (pure a) := fun _ _ _ e => by cases e; exact h
theorem upd_in {ι : Type} {P : ι → Prop} {f : ℕ → Option ι} (h : ∀ o a, f o = some a → P a) (o : ℕ) {v : Option ι}
    (hv : ∀ a, v = some a → P a) : ∀ o' a, update f o v o' = some a → P a := fun o' a e => by
  by_cases c : o' = o
  · subst c; rw [update_self] at e; exact hv a e
  · rw [update_of_ne c] at e; exact h o' a e
theorem inner_within (c : Code G σ R) (hm : Within J m) (hx : Allowed J x) :
    Ends (fun v => Within J v.2 ∧ v.2.named = m.named) (inner c rho A m x) := by
  have key {κ κ' k} {k' : Key G} (hk : m.keys κ = some k) (e : k'.i = k.i) :=
    upd_in hm.2 κ' (v := some k') (by rintro _ ⟨⟩; exact e ▸ hm.2 κ k hk)
  cases x with
  | g x => rw [inner_h]; exact .any _ fun _ => .pure ⟨hm, rfl⟩
  | h y => rw [inner_f]; exact .any _ fun _ => .pure ⟨hm, rfl⟩
  | name => cases hx
  | peek => cases hx
  | offer grp i => exact .any _ fun _ => .any _ fun _ => .pure ⟨⟨upd_in hm.1 _ (by rintro _ ⟨⟩; exact hx), hm.2⟩, rfl⟩
  | «open» o e sum =>
    exact .need _ fun a ha => .any _ fun _ => .any _ fun _ => .any _ fun _ =>
      .pure ⟨⟨upd_in hm.1 _ (by simp), upd_in hm.2 _ (by rintro _ ⟨⟩; exact hm.1 o a ha)⟩, rfl⟩
  | agree κ j => exact .any _ fun _ => .any _ fun _ => .any _ fun _ => .pure ⟨hm, rfl⟩
  | finish κ sp sum =>
    refine .need _ fun k hk => ?_
    cases k.done with
    | some d => exact .pure ⟨hm, rfl⟩
    | none => exact .any _ fun _ => .any _ fun _ => .any _ fun _ => .pure ⟨⟨hm.1, key hk rfl⟩, rfl⟩
  | check κ tag =>
    exact .need _ fun k hk => .any _ fun _ => .any _ fun _ => .any _ fun _ => .any _ fun _ => .pure ⟨⟨hm.1, key hk rfl⟩, rfl⟩
  | vouch κ => exact .any _ fun _ => .any _ fun _ => .any _ fun _ => .pure ⟨hm, rfl⟩
  | commit κ => exact .any _ fun _ => .any _ fun _ => .pure ⟨hm, rfl⟩
  | reveal κ τ salt S L sum msg =>
    exact .need _ fun k hk => .any _ fun _ => .any _ fun _ => .any _ fun _ => .any _ fun _ => .any _ fun _ =>
      .pure ⟨⟨hm.1, key hk rfl⟩, rfl⟩
  | answer τ sd =>
    exact .any _ fun _ => .any _ fun _ => .need _ fun k hk => .any _ fun _ => .any _ fun _ => .any _ fun _ => .any _ fun _ =>
      .any _ fun _ => .any _ fun _ => .pure ⟨⟨hm.1, key hk rfl⟩, rfl⟩
  | enter grp i r ds sum v =>
    exact .any _ fun _ => .any _ fun _ => .any _ fun _ => .pure ⟨⟨hm.1, upd_in hm.2 _ (by rintro _ ⟨⟩; exact hx)⟩, rfl⟩
  | give κ j nu γ => exact .need _ fun k hk => .any _ fun _ => .any _ fun _ => .pure ⟨⟨hm.1, key hk rfl⟩, rfl⟩
  | take κ J γ tag => exact .need _ fun k hk => .any _ fun _ => .any _ fun _ => .pure ⟨⟨hm.1, key hk rfl⟩, rfl⟩
theorem refused_named (x : Call G) : (withNamed n m).refused x = withNamed n (m.refused x) ∧ (m.refused x).named = m.named ∧
    (m.refused x).offers = m.offers ∧ (m.refused x).keys = m.keys := by
  cases x <;> first | exact ⟨rfl, rfl, rfl, rfl⟩ | skip
  rename_i τ _
  by_cases c : ∃ a ct k, m.tokens τ = some a ∧ a.bound = some ct ∧ m.keys a.key = some k
  · simp only [Mem.refused]; rw [if_pos c, if_pos (by exact c)]; exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [Mem.refused]; rw [if_neg c, if_neg (by exact c)]; exact ⟨rfl, rfl, rfl, rfl⟩
/-- A step on other named rows and another table that agree on J. -/
theorem step_named {s : Secrets G} (hs : s.pair = π) (hm : Within J m) (hx : Allowed J x)
    (h : ∀ i ∈ J, ∀ j, π' (withNamed n m) i j = π m i j) :
    (step (real A) rho A x).run (withNamed n m, withPair π' s) =
      (fun r => (r.1, withNamed n r.2.1, withPair π' r.2.2)) <$> (step (real A) rho A x).run (m, s) ∧
    Leaves (fun r => r.2.2.pair = π ∧ Within J r.2.1 ∧ r.2.1.named = m.named) ((step (real A) rho A x).run (m, s)) := by
  obtain ⟨e, l⟩ := sim_inner (rho := rho) (A := A) hm hx h |>.1 s hs
  obtain ⟨r1, r2, r3, r4⟩ := refused_named (n := n) (m := m) x
  rw [step_run, step_run, e, Functor.map_map, Functor.map_map]
  refine ⟨congrArg (· <$> _) (funext fun r => ?_), ?_⟩
  · rcases r with ⟨_ | v, s'⟩; exacts [congrArg (fun t => (none, t, _)) r1, rfl]
  · have l' := inner_within (rho := rho) (A := A) (real A) hm hx s trivial
    generalize (inner (real A) rho A m x).run s = p at l l'
    induction p with
    | ret r =>
      rcases r with ⟨_ | v, s'⟩
      exacts [⟨l, ⟨r3 ▸ hm.1, r4 ▸ hm.2⟩, r2⟩, ⟨l, l' v rfl⟩]
    | draw q k ih => exact fun b => ih b (l b) (l' b)
    | ask z k ih => exact fun b => ih b (l b) (l' b)
end Flurry.Setup
