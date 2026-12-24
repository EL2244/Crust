import Sylvanite.Proof.Math.Uc.QMixUnpatchGen
/-! Which calls come before the two inputs that the simulator programs. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.Unp
open Quantum Nizk
open Sylvanite.Comp hiding pure
variable {Q Q' ε α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- What holds at the end, given the trace `l` of the calls seen through `v`. -/
inductive Tr (v : ∀ q, R q → Option ε) : Comp Q R α → List ε → (α → List ε → Prop) → Prop
  | pure (a) (l) (P : α → List ε → Prop) : P a l → Tr v (.pure a) l P
  | query (q k l P) : (∀ r, Tr v (k r) ((v q r).toList ++ l) P) → Tr v (.query q k) l P
  | sample {β : Type} (p : PMF β) (k l P) : (∀ b, Tr v (k b) l P) → Tr v (.sample p k) l P

namespace Tr
variable {v : ∀ q, R q → Option ε} {v' : ∀ q, R' q → Option ε} {c : Comp Q R α} {l : List ε}
  {P : α → List ε → Prop}

theorem bind {f : α → Comp Q R β} {P' : β → List ε → Prop} (h : Tr v c l P)
    (hf : ∀ a l', P a l' → Tr v (f a) l' P') : Tr v (c >>= f) l P' := by
  induction h with
  | pure a l P ha => exact hf a l ha
  | query x k l P _ ih => exact .query _ _ _ _ fun r => ih r hf
  | sample p k l P _ ih => exact .sample _ _ _ _ fun b => ih b hf

theorem map {f : α → β} {P' : β → List ε → Prop} (h : Tr v c l P)
    (hf : ∀ a l', P a l' → P' (f a) l') : Tr v (f <$> c) l P' :=
  h.bind fun a l' ha => .pure _ _ _ (hf a l' ha)

theorem mono {P' : α → List ε → Prop} (h : Tr v c l P) (hf : ∀ a l', P a l' → P' a l') :
    Tr v c l P' := by simpa using h.map (f := id) hf

theorem ask (q : Q) (l) : Tr v (Comp.ask q) l fun r l' => l' = (v q r).toList ++ l :=
  .query _ _ _ _ fun _ => .pure _ _ _ rfl

theorem coin (p : PMF α) (l) : Tr v (Comp.coin p) l fun _ l' => l' = l :=
  .sample _ _ _ _ fun _ => .pure _ _ _ rfl

theorem sub (c : Comp Q R α) (l) : Tr v c l fun _ l' => l ⊆ l' := by
  induction c generalizing l with
  | pure a => exact .pure _ _ _ (List.Subset.refl _)
  | sample p k ih => exact .sample _ _ _ _ fun b => ih b l
  | query q k ih => exact .query _ _ _ _ fun r => (ih r _).mono fun _ _ h _ hx => h (by simp [hx])

theorem subst {g : ∀ q, Comp Q' R' (R q)}
    (hg : ∀ q l, Tr v' (g q) l fun r l' => l' = (v q r).toList ++ l) (h : Tr v c l P) :
    Tr v' (c.subst g) l P := by
  induction h with
  | pure a l P ha => exact .pure _ _ _ ha
  | query x k l P _ ih => exact (hg x l).bind fun r _ e => e ▸ ih r
  | sample p k l P _ ih => exact .sample _ _ _ _ ih

theorem ends {L : Log Q R} (h : Tr v c (L.filterMap fun e => v e.1 e.2) P) :
    (c.sim note L).Ends fun o => P o.1 (o.2.filterMap fun e => v e.1 e.2) := by
  generalize e : (L.filterMap fun e => v e.1 e.2) = l at h
  induction h generalizing L with
  | pure a l P ha => exact .pure _ (e ▸ ha)
  | sample p k l P _ ih => exact .sample _ _ fun b => ih b e
  | query q k l P _ ih =>
    refine .query _ _ fun r => ih r ?_
    rw [List.filterMap_cons, e]; cases v q r <;> rfl
end Tr

variable {St Wit Coins Msg Part Leaf X D : Type}

/-- A hash call with its digest, or the input of a stream. -/
abbrev Ent (St Msg Leaf D : Type) := HQ St Msg Leaf D × D ⊕ XQ D

/-- The inputs that the simulator programs. -/
def Trig : Ent St Msg Leaf D → Bool
  | .inl (.absorb 0 _ _, _) | .inr (.chal 1 _) => true
  | _ => false

def vw : ∀ q : Nizk.Q St Msg Leaf D, Ans St Msg Leaf D X q → Option (Ent St Msg Leaf D)
  | .inl q, r => some (.inl (q, r))
  | .inr q, _ => some (.inr q)

/-- The view without those inputs. -/
def vw₀ (q : Nizk.Q St Msg Leaf D) (r : Ans St Msg Leaf D X q) : Option (Ent St Msg Leaf D) :=
  (vw q r).filter (!Trig ·)

/-- `a` is the first chain value of a statement in `ok`. -/
def Root (ok : St → Prop) (l : List (Ent St Msg Leaf D)) (a : D) : Prop :=
  ∃ st h₀ rt, ok st ∧ .inl (.init st, h₀) ∈ l ∧ .inl (.root h₀ rt, a) ∈ l

theorem Root.mono {ok l l'} {a : D} (h : Root (Msg := Msg) (Leaf := Leaf) (St := St) ok l a) (s : l ⊆ l') :
    Root ok l' a := let ⟨st, h₀, rt, a, b, c⟩ := h; ⟨st, h₀, rt, a, s b, s c⟩

def Needs (ok : St → Prop) (l : List (Ent St Msg Leaf D)) : Ent St Msg Leaf D → Prop
  | .inl (.absorb 0 a _, _) => Root ok l a
  | .inr (.chal 1 h) => ∃ a m, .inl (.absorb 0 a m, h) ∈ l
  | _ => True

theorem Needs.mono {ok} {l l' : List (Ent St Msg Leaf D)} {e} (h : Needs ok l e) (s : l ⊆ l') :
    Needs ok l' e := by
  unfold Needs at *; split
  · exact Root.mono h s
  · obtain ⟨a, m, h⟩ := h; exact ⟨a, m, s h⟩
  · trivial

def Chained (ok : St → Prop) (l : List (Ent St Msg Leaf D)) : Prop := ∀ e ∈ l, Needs ok l e

theorem Chained.cons {ok} {l : List (Ent St Msg Leaf D)} (h : Chained ok l) {e} (he : Needs ok l e) :
    Chained ok (e :: l) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  exacts [he.mono (List.subset_cons_self ..), (h x hx).mono (List.subset_cons_self ..)]

theorem needs_of_not {ok} {l : List (Ent St Msg Leaf D)} {e} (h : Trig e = false) : Needs ok l e := by
  unfold Needs; split <;> simp_all [Trig]

/-- Every call at such an input follows the chain of a statement in `ok`. -/
def Tame (v : ∀ q, R q → Option (Ent St Msg Leaf D)) (ok : St → Prop) (c : Comp Q R α) : Prop :=
  ∀ l, Chained ok l → Tr v c l fun _ l' => Chained ok l' ∧ l ⊆ l'

namespace Tame
variable {v : ∀ q, R q → Option (Ent St Msg Leaf D)} {ok : St → Prop} {c : Comp Q R α}

theorem pure (a : α) : Tame v ok (.pure a) := fun _ h => .pure _ _ _ ⟨h, List.Subset.refl _⟩
theorem bind {f : α → Comp Q R β} (h : Tame v ok c) (hf : ∀ a, Tame v ok (f a)) : Tame v ok (c >>= f) :=
  fun l hl => (h l hl).bind fun a l' h' => (hf a l' h'.1).mono fun _ _ h => ⟨h.1, List.Subset.trans h'.2 h.2⟩
theorem map (h : Tame v ok c) (f : α → β) : Tame v ok (f <$> c) := h.bind fun _ => .pure _
theorem coin (p : PMF α) : Tame v ok (Comp.coin p) :=
  fun l h => (Tr.coin p l).mono fun _ _ e => by subst e; exact ⟨h, List.Subset.refl _⟩
theorem ask {q : Q} (h : ∀ r e, v q r = some e → Trig e = false) : Tame v ok (Comp.ask q) :=
  fun l hl => (Tr.ask q l).mono fun r _ e => by
    subst e
    cases e : v q r with
    | none => exact ⟨hl, List.Subset.refl _⟩
    | some x => exact ⟨hl.cons (needs_of_not (h r x e)), List.subset_cons_self ..⟩
/-- A program all of whose calls are replaced by tame ones is tame. -/
theorem subst' {g : ∀ q, Comp Q R (R' q)} (hg : ∀ q, Tame v ok (g q)) (c : Comp Q' R' α) :
    Tame v ok (c.subst g) := by
  induction c with
  | pure a => exact .pure a
  | query q k ih => exact (hg q).bind ih
  | sample p k ih => exact fun l hl => .sample _ _ _ _ fun b => ih b l hl
theorem forFin : ∀ {n : ℕ} {c : Fin n → Comp Q R α}, (∀ i, Tame v ok (c i)) → Tame v ok (Suite.forFin c)
  | 0, _, _ => .pure _
  | _ + 1, _, h => (h 0).bind fun _ => (forFin fun i => h i.succ).bind fun _ => .pure _
theorem firstSome {T : Type} {c : T → Comp Q R (Option α)} (h : ∀ t, Tame v ok (c t)) (l : List T) :
    Tame v ok (Seeding.firstSome c l) ∧ Tame v ok (Seeding.firstSomeN c l) := by
  induction l with
  | nil => exact ⟨.pure _, .pure _⟩
  | cons t l ih =>
    constructor <;> refine (h t).bind fun o => ?_ <;> cases o
    exacts [ih.1, .pure _, ih.2.map _, .pure _]

def sim (v : ∀ q, R q → Option (Ent St Msg Leaf D)) (ok : St → Prop) : Merkle.Sim (Comp Q R) (Comp Q R) where
  rel x _ := Tame v ok x
  pure a := .pure a
  bind := .bind
end Tame

variable (P : Iop St Wit Coins Msg Part Leaf X) {ok : St → Prop}

theorem tame_hash {q : HQ St Msg Leaf D} (h : ∀ d, Trig (.inl (q, d)) = false) :
    Tame vw ok (romOracle (X := X).hash q) := .ask fun r _ e => by cases e; exact h r
theorem tame_query (h : D) (n) :
    Tame vw ok (romOracle (St := St) (Msg := Msg) (Leaf := Leaf) (X := X).xof (.query h n)) :=
  .ask fun r _ e => by cases e; rfl

theorem tame_findNonce (h : D) (r s) : Tame vw ok (P.findNonce romOracle h r s) := by
  induction r generalizing s with
  | zero => exact .pure _
  | succ r ih =>
    refine (tame_query _ _).bind fun x => ?_
    split
    exacts [.pure _, ih _]

/-- What a round needs of its chain value. -/
def At (ok : St → Prop) (l : List (Ent St Msg Leaf D)) (i : ℕ) (h : D) : Prop :=
  (i = 0 → Root ok l h) ∧ (i = 1 → ∃ a m, .inl (.absorb 0 a m, h) ∈ l)

theorem tr_round {l} (hl : Chained ok l) {i} {h : D} (ha : At ok l i h) {γ}
    {k : X → Comp (Nizk.Q St Msg Leaf D) (Ans St Msg Leaf D X) γ} {Post}
    (hk : ∀ x l', Chained ok l' → At ok l' i h → Tr vw (k x) l' Post) :
    Tr vw (romOracle.xof (.chal i h) >>= k) l Post :=
  (Tr.ask _ l).bind fun x _ e => e ▸ hk x _ (hl.cons (by
    unfold Needs; split <;> simp_all [At])) ⟨fun e => (ha.1 e).mono (List.subset_cons_self ..),
      fun e => let ⟨a, m, h⟩ := ha.2 e; ⟨a, m, List.mem_cons_of_mem _ h⟩⟩

theorem tr_absorb {l} (hl : Chained ok l) {i} {h : D} (ha : At ok l i h) (m : Msg) {γ}
    {k : D → Comp (Nizk.Q St Msg Leaf D) (Ans St Msg Leaf D X) γ} {Post}
    (hk : ∀ d l', Chained ok l' → At ok l' (i + 1) d → Tr vw (k d) l' Post) :
    Tr vw (romOracle.hash (.absorb i h m) >>= k) l Post :=
  (Tr.ask _ l).bind fun d _ e => e ▸ hk d _ (hl.cons (by
    unfold Needs; split <;> simp_all [At])) ⟨by simp, fun e => ⟨h, m, by
      obtain rfl : i = 0 := by omega
      exact List.mem_cons_self ..⟩⟩

theorem tr_rounds (st w c r) (h : D) (ms xs) {l} (hl : Chained ok l) (ha : At ok l xs.length h) :
    Tr vw (P.rounds romOracle st w c r h ms xs) l fun _ l' => Chained ok l' := by
  induction r generalizing h ms xs l with
  | zero => exact .pure _ _ _ hl
  | succ r ih =>
    refine tr_round hl ha fun x l' h1 h2 => ?_
    dsimp only
    split
    · exact tr_absorb h1 h2 _ fun d l'' h3 h4 => ih _ _ _ h3 (by simpa using h4)
    · exact .pure _ _ _ h1

omit P in
theorem tr_replay (h : D) (xs) (ms : List Msg) {l} (hl : Chained ok l) (ha : At ok l xs.length h) :
    Tr vw (Iop.replay (romOracle (St := St) (Leaf := Leaf) (X := X)) h xs ms) l
      fun _ l' => Chained ok l' := by
  induction ms generalizing h xs l with
  | nil => exact .pure _ _ _ hl
  | cons m ms ih =>
    exact tr_round hl ha fun x l' h1 h2 => tr_absorb h1 h2 _ fun d l'' h3 h4 =>
      ih _ _ h3 (by simpa using h4)

theorem Tr.and {v : ∀ q, R q → Option ε} {c : Comp Q R α} {l P P'} (h : Tr v c l P) (h' : Tr v c l P') :
    Tr v c l fun a l => P a l ∧ P' a l := by
  induction h with
  | pure a l P ha => cases h' with | pure _ _ _ hb => exact .pure _ _ _ ⟨ha, hb⟩
  | query q k l P _ ih => cases h' with | query _ _ _ _ hb => exact .query _ _ _ _ fun r => ih r (hb r)
  | sample p k l P _ ih => cases h' with | sample _ _ _ _ hb => exact .sample _ _ _ _ fun r => ih r (hb r)

theorem Tame.of {v : ∀ q, R q → Option (Ent St Msg Leaf D)} {c : Comp Q R α}
    (h : ∀ l, Chained ok l → Tr v c l fun _ l' => Chained ok l') : Tame v ok c :=
  fun l hl => (h l hl).and (Tr.sub c l)

theorem tame_prove [Inhabited D] {st} (hs : ok st) (w c) : Tame vw ok (P.prove (romOracle (D := D)) st w c) := by
  refine .of fun l hl => (Tr.ask _ l).bind fun h₀ l₀ e₀ => ?_
  have c₀ : Chained ok l₀ := e₀ ▸ hl.cons trivial
  refine (sim_mapM (Tame.sim vw ok) (g := fun _ => .pure default) (fun _ => tame_hash fun _ => rfl) _
    l₀ c₀).bind fun ds l₁ h₁ => ?_
  refine ((Tame.sim vw ok).build (g := fun _ _ _ => .pure default) (fun _ _ _ => tame_hash fun _ => rfl) _ _ l₁ h₁.1).bind fun t l₂ h₂ => ?_
  refine (Tr.ask _ l₂).bind fun a l₃ e₃ => ?_
  refine (tr_rounds P st w c _ a [] [] (e₃ ▸ h₂.1.cons trivial) ⟨fun _ => ⟨st, h₀, t 1, hs, ?_,
    by simp [e₃, vw]⟩, by simp⟩).bind fun o l₄ h₄ => ?_
  · subst e₃; exact List.mem_cons_of_mem _ (h₂.2 (h₁.2 (by simp [e₀, vw])))
  rcases o with _ | ⟨h, ms, xs⟩
  · exact .pure _ _ _ h₄
  refine (tame_findNonce P _ _ _ l₄ h₄).bind fun o l₅ h₅ => ?_
  rcases o with _ | ⟨n, x⟩
  · exact .pure _ _ _ h₅.1
  dsimp only
  split <;> exact .pure _ _ _ h₅.1

theorem tame_verify [DecidableEq D] {st} (hs : ok st) (π) :
    Tame vw ok (P.verify (romOracle (D := D)) st π) := by
  refine .of fun l hl => (Tr.ask _ l).bind fun h₀ l₀ e₀ => (Tr.ask _ l₀).bind fun a l₃ e₃ => ?_
  refine (tr_replay a [] _ (e₃ ▸ (e₀ ▸ hl.cons trivial : Chained ok l₀).cons trivial)
    ⟨fun _ => ⟨st, h₀, π.rt, hs, by simp [e₃, e₀, vw], by simp [e₃, vw]⟩, by simp⟩).bind fun o l₄ h₄ => ?_
  refine Tr.mono (Tame.bind (tame_query _ _) (fun x => ?_) l₄ h₄) fun _ _ h => h.1
  split
  · exact .pure _
  · exact .bind (sim_mapM (Tame.sim vw ok) (g := fun _ => .pure (0, o.1))
      (fun _ => (tame_hash fun _ => rfl).bind fun _ => .pure _) _) fun _ =>
      .bind ((Tame.sim vw ok).root (g := fun _ _ _ => .pure o.1) (fun _ _ _ => tame_hash fun _ => rfl) _ _ _) fun _ => .pure _

/-! ### The entries that the simulator programs -/

/-- Where an entry comes from. -/
def From (ok : St → Prop) (V : List D) (l : List (Ent St Msg Leaf D)) : (Σ q : (Nizk.Q St Msg Leaf D), (Ans St Msg Leaf D X) q) → Prop
  | ⟨.inl (.absorb 0 a _), _⟩ => Root ok l a
  | ⟨.inr (.chal 1 h), _⟩ => h ∈ V
  | _ => False

theorem From.mono {V} {l l' : List (Ent St Msg Leaf D)} {e : Σ q : (Nizk.Q St Msg Leaf D), (Ans St Msg Leaf D X) q} (h : From ok V l e)
    (s : l ⊆ l') : From ok V l' e := by
  obtain ⟨(_ | _ | ⟨_ | _, _, _⟩ | _ | _) | (⟨_ | _ | _, _⟩ | _), r⟩ := e <;>
    first | exact h | exact Root.mono h s

/-- The program leaves the noted entries alone. -/
def Still (h : D) (x : X) {γ} (c : Comp (Nizk.Q St Msg Leaf D) (Ans St Msg Leaf D X) γ) : Prop :=
  ∀ E l, Tr vw₀ (c.sim (pin true h x) E) l fun o l' => o.2 = E ∧ l ⊆ l'

def still (h : D) (x : X) : Merkle.Sim (Comp (Nizk.Q St Msg Leaf D) (Ans St Msg Leaf D X)) (Comp (Nizk.Q St Msg Leaf D) (Ans St Msg Leaf D X)) where
  rel c _ := Still h x c
  pure _ _ _ := .pure _ _ _ ⟨rfl, List.Subset.refl _⟩
  bind h1 h2 E l := by
    rw [sim_bind]
    exact (h1 E l).bind fun o l' e => (h2 o.1 o.2 l').mono fun _ _ e' =>
      ⟨e'.1.trans e.1, List.Subset.trans e.2 e'.2⟩

theorem still_ask (h : D) (x : X) {q : (Nizk.Q St Msg Leaf D)} (e : ∀ E, pin true h x q E = (·, E) <$> Comp.ask q) :
    Still h x (Comp.ask q) := fun E l => by
  rw [sim_ask, e]; exact (Tr.sub _ l).map fun _ _ s => ⟨rfl, s⟩

variable {V : List D} {h : D} (hV : h ∈ V) (x : X)
include hV

theorem from_rounds (st w c r) (a : D) (ms xs) {E : Log (Nizk.Q St Msg Leaf D) (Ans St Msg Leaf D X)} {l} (hE : ∀ e ∈ E, From ok V l e)
    (h0 : xs.length = 0 → Root ok l a) (h1 : xs.length = 1 → a = h) :
    Tr vw₀ ((P.rounds romOracle st w c r a ms xs).sim (pin true h x) E) l
      fun o l' => (∀ e ∈ o.2, From ok V l' e) ∧ l ⊆ l' := by
  induction r generalizing a ms xs E l with
  | zero => exact .pure _ _ _ ⟨hE, List.Subset.refl _⟩
  | succ r ih =>
    have s1 : Tr vw₀ (pin true h x (.inr (.chal xs.length a)) E) l
        fun o l' => (∀ e ∈ o.2, From ok V l' e) ∧ l ⊆ l' := by
      rcases e : xs.length with _ | _ | n
      · exact (Tr.sub _ l).map fun _ _ s => ⟨fun e he => (hE e he).mono s, s⟩
      · refine .pure _ _ _ ⟨fun e' he => ?_, List.Subset.refl _⟩
        rcases List.mem_cons.1 he with rfl | he
        exacts [h1 e ▸ hV, hE _ he]
      · exact (Tr.sub _ l).map fun _ _ s => ⟨fun e he => (hE e he).mono s, s⟩
    rw [Iop.rounds, sim_bind]
    refine Tr.bind (by rw [romOracle, sim_ask]; exact s1) fun o l' h' => ?_
    dsimp only
    split
    swap; · exact .pure _ _ _ h'
    rw [sim_bind]
    have s2 : ∀ m, Tr vw₀ (pin true h x (.inl (.absorb xs.length a m)) o.2) l'
        fun o l'' => ((∀ e ∈ o.2, From ok V l'' e) ∧ l' ⊆ l'') ∧ (xs.length = 0 → o.1 = h) := by
      intro m
      rcases e : xs.length with _ | n
      · refine .pure _ _ _ ⟨⟨fun e' he => ?_, List.Subset.refl _⟩, fun _ => rfl⟩
        rcases List.mem_cons.1 he with rfl | he
        exacts [(h0 e).mono h'.2, h'.1 _ he]
      · exact (Tr.sub _ l').map fun _ _ s => ⟨⟨fun e he => (h'.1 e he).mono s, s⟩, by simp⟩
    refine Tr.bind (by rw [romOracle, sim_ask]; exact s2 _) fun o' l'' h'' => ?_
    exact (ih _ _ _ h''.1.1 (by simp) (fun e => h''.2 (by simpa using e))).mono
      fun _ _ s => ⟨s.1, List.Subset.trans h'.2 (List.Subset.trans h''.1.2 s.2)⟩

theorem from_body [Inhabited D] [Inhabited X] {st} (hs : ok st) (w c) (h₀ : D) {l}
    (hl : .inl (.init st, h₀) ∈ l) :
    Tr vw₀ ((P.body st w c h₀).sim (pin true h x) []) l
      fun o l' => (∀ e ∈ o.2, From ok V l' e) ∧ l ⊆ l' := by
  have sl : ∀ i v, Still h x (romOracle.hash (.leaf i v) : Comp (Nizk.Q St Msg Leaf D) (Ans St Msg Leaf D X) D) :=
    fun _ _ => still_ask h x fun _ => rfl
  have sn : ∀ i a b, Still h x (romOracle.hash (.node i a b) : Comp (Nizk.Q St Msg Leaf D) (Ans St Msg Leaf D X) D) :=
    fun _ _ _ => still_ask h x fun _ => rfl
  rw [Iop.body, sim_bind]
  refine (sim_mapM (still h x) (g := fun _ => .pure default) (fun _ => sl _ _) _ [] l).bind ?_
  rintro ⟨ds, _⟩ l₁ ⟨rfl, h₁⟩
  rw [Iop.afterLeaves, sim_bind]
  refine ((still h x).build (g := fun _ _ _ => .pure default) sn _ _ [] l₁).bind ?_
  rintro ⟨t, _⟩ l₂ ⟨rfl, h₂⟩
  rw [sim_bind]
  refine Tr.bind (P := fun o l' => o.2 = [] ∧ l' = .inl (.root h₀ (t 1), o.1) :: l₂)
    (.query _ _ _ _ fun _ => .pure _ _ _ ⟨rfl, rfl⟩) ?_
  rintro ⟨a, _⟩ l₃ ⟨rfl, e₃⟩
  have s₃ : l ⊆ l₃ := by
    rw [e₃]; exact List.Subset.trans (List.Subset.trans h₁ h₂) (List.subset_cons_self ..)
  rw [sim_bind]
  refine (from_rounds P hV x st w c _ a [] [] (by simp)
    (fun _ => ⟨st, h₀, t 1, hs, s₃ hl, by rw [e₃]; exact List.mem_cons_self ..⟩) (by simp)).bind fun o l₄ h₄ => ?_
  have fin : ∀ {γ} {c : Comp (Nizk.Q St Msg Leaf D) (Ans St Msg Leaf D X) γ}, Still h x c → Tr vw₀ (c.sim (pin true h x) o.2) l₄
      fun o l' => (∀ e ∈ o.2, From ok V l' e) ∧ l ⊆ l' := fun hc => (hc _ _).mono fun _ _ e =>
    ⟨fun y hy => (h₄.1 y (e.1 ▸ hy)).mono e.2, List.Subset.trans s₃ (List.Subset.trans h₄.2 e.2)⟩
  apply fin
  rcases o with ⟨_ | ⟨a', ms, xs⟩, E⟩
  · exact (still h x).pure _
  have fn : ∀ r s, Still h x (P.findNonce romOracle a' r s) := fun r => by
    induction r with
    | zero => exact fun _ => (still h x).pure _
    | succ r ih =>
      refine fun s => (still h x).bind (y := .pure x) (g := fun _ => .pure none)
        (still_ask h x fun _ => rfl) fun y => ?_
      split
      exacts [(still h x).pure _, ih _]
  refine (still h x).bind (y := .pure none) (g := fun _ => .pure none) (fn _ _) fun o => ?_
  rcases o with _ | ⟨n, y⟩
  · exact (still h x).pure _
  dsimp only
  split <;> exact (still h x).pure _

end Sylvanite.Final.Uc.Unp
