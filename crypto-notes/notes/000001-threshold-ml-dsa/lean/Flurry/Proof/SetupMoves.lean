import Flurry.Proof.SetupBase
import Flurry.Proof.Base.RingCode
/-! # What each move of the layer does to the desk and to the history -/
noncomputable section
open Common
namespace Flurry.Setup
open Classical Finset Function Strong
open scoped ENNReal
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {w : ℕ}
  {Q Z α β σ τ : Type} {R : Q → Type} {V : Z → Type}

/-! ## Vouches stay in the history -/
theorem leaves_back {E : β → Prop} (p : Act σ R α) {f : α → Act σ R β}
    (h : ∀ a, ALeaves (fun _ => True) (f a) fun r _ => ∀ v ∈ r, E v) :
    ALeaves (fun _ => True) (p >>= f) fun r _ => ∀ v ∈ r, E v := (ALeaves.any p).bind h fun _ _ _ h => by cases h
theorem inner_vouched (c : Code G σ R) (rho A m) (x : Call G) :
    ALeaves (fun _ => True) (inner c rho A m x) fun r _ => ∀ v ∈ r, m.vouched ⊆ v.2.vouched := by
  have l {α} (a : α) (m' : Mem G) (h : m.vouched ⊆ m'.vouched) :
      ALeaves (σ := σ) (R := R) (fun _ => True) (pure (a, m')) fun r _ => ∀ v ∈ r, m.vouched ⊆ v.2.vouched :=
    .pure _ fun _ _ => by rintro _ ⟨⟩; exact h
  cases x with
  | g x => rw [inner_h]; exact leaves_back _ fun _ => l _ _ fun _ h => h
  | h y => rw [inner_f]; exact leaves_back _ fun _ => l _ _ fun _ h => h
  | finish κ sp sum =>
    refine leaves_back _ fun k => ?_
    cases k.done with
    | some d => exact l _ _ fun _ h => h
    | none => exact leaves_back _ fun _ => leaves_back _ fun _ => leaves_back _ fun _ => l _ _ fun _ h => h
  | _ =>
    unfold inner
    repeat refine leaves_back _ fun _ => ?_
    refine l _ _ ?_
    first | exact fun _ h => h | exact List.subset_cons_self ..
theorem step_vouched (g : (z : Z) → V z) (c : Code G σ V) (rho A) (x : Call G) (s : Mem G × σ) :
    ∀ r ∈ (atFixed g c rho A x s).support, s.1.vouched ⊆ r.2.1.vouched := by
  refine fx_leaves g (P := fun r : x.Reply × Mem G × σ => s.1.vouched ⊆ r.2.1.vouched) ?_
  rw [show s = (s.1, s.2) from rfl, step_run]
  refine leaves_bind' (inner_vouched c rho A s.1 x s.2 trivial) ?_
  rintro ⟨_ | v, s'⟩ h
  · show s.1.vouched ⊆ (s.1.refused x).vouched
    cases x <;> first | exact fun _ h => h | (unfold Mem.refused; dsimp only; split_ifs <;> exact fun _ h => h)
  · exact h v rfl
/-- Keys that Open made, and vouched keys, have the length of the standard's public key. -/
def Long (m : Mem G) : Prop := (∀ κ k d, m.keys κ = some k → k.made → k.done = some d → d.1.length = 1952) ∧
  ∀ x ∈ m.vouched, x.2.pk.length = 1952
theorem Long.set {m m' : Mem G} (h : Long m) {κ : ℕ} {k : Key G} (e : m'.keys = update m.keys κ (some k))
    (v : m'.vouched = m.vouched) (u : ∀ d, k.made → k.done = some d → d.1.length = 1952) : Long m' := by
  refine ⟨fun κ' k' d e' => ?_, v ▸ h.2⟩
  rw [e] at e'
  by_cases c : κ' = κ
  · subst c; rw [update_self] at e'; cases e'; exact u d
  · rw [update_of_ne c] at e'; exact h.1 κ' k' d e'
theorem leaves_need {E : β → Prop} (o : Option α) {f : α → Act σ R β}
    (h : ∀ a, o = some a → ALeaves (fun _ => True) (f a) fun r _ => ∀ v ∈ r, E v) :
    ALeaves (fun _ => True) (need o >>= f) fun r _ => ∀ v ∈ r, E v := by
  cases o with
  | none => exact fun _ _ _ h => by cases h
  | some a => exact h a rfl
theorem inner_long (c : Code G σ R) (rho A) {m : Mem G} (hm : Long m) (x : Call G) :
    ALeaves (fun _ => True) (inner c rho A m x) fun r _ => ∀ v ∈ r, Long v.2 := by
  have l {α} (a : α) (m' : Mem G) (h : Long m') :
      ALeaves (σ := σ) (R := R) (fun _ => True) (pure (a, m')) fun r _ => ∀ v ∈ r, Long v.2 :=
    .pure _ fun _ _ => by rintro _ ⟨⟩; exact h
  cases x with
  | g x => rw [inner_h]; exact leaves_back _ fun _ => l _ _ hm
  | h y => rw [inner_f]; exact leaves_back _ fun _ => l _ _ hm
  | finish κ sp sum =>
    refine leaves_back _ fun k => ?_
    cases k.done with
    | some d => exact l _ _ hm
    | none =>
      exact leaves_back _ fun _ => leaves_back _ fun _ => leaves_back _ fun _ => l _ _
        (hm.set rfl rfl (by rintro _ - ⟨⟩; exact encodings.2.2.1 _))
  | vouch κ =>
    exact leaves_need _ fun k hk => leaves_need _ fun d hd => leaves_need _ fun _ t => l _ _
      ⟨hm.1, List.forall_mem_cons.2 ⟨hm.1 κ k d hk (by_contra fun n => by simp [n] at t) hd, hm.2⟩⟩
  | «open» o e sum =>
    exact leaves_back _ fun _ => leaves_back _ fun _ => leaves_back _ fun _ => leaves_back _ fun _ => l _ _
      (hm.set rfl rfl nofun)
  | enter =>
    exact leaves_back _ fun _ => leaves_back _ fun _ => leaves_back _ fun _ => l _ _ (hm.set rfl rfl nofun)
  | answer =>
    refine leaves_back _ fun _ => leaves_back _ fun _ => leaves_need _ fun k hk => ?_
    repeat refine leaves_back _ fun _ => ?_
    exact l _ _ (hm.set rfl rfl fun d => hm.1 _ k d hk)
  | check | reveal | give | take =>
    refine leaves_need _ fun k hk => ?_
    repeat refine leaves_back _ fun _ => ?_
    exact l _ _ (hm.set rfl rfl fun d => hm.1 _ k d hk)
  | _ =>
    unfold inner
    repeat refine leaves_back _ fun _ => ?_
    exact l _ _ hm
theorem step_long (g : (z : Z) → V z) (c : Code G σ V) (rho A) (x : Call G) (s : Mem G × σ) (hm : Long s.1) :
    ∀ r ∈ (atFixed g c rho A x s).support, Long r.2.1 := by
  refine fx_leaves g (P := fun r : x.Reply × Mem G × σ => Long r.2.1) ?_
  rw [show s = (s.1, s.2) from rfl, step_run]
  refine leaves_bind' (inner_long c rho A hm x s.2 trivial) ?_
  rintro ⟨_ | v, s'⟩ h
  · show Long (s.1.refused x)
    cases x <;> first | exact hm | (unfold Mem.refused; dsimp only; split_ifs <;> exact hm)
  · exact h v rfl

/-! ## Loops -/
section
variable {g : (z : Z) → V z}
theorem reach_pure {Pre : σ → Prop} {Post : Option α → σ → Prop} (a : α) (h : ∀ s, Pre s → Post (some a) s) :
    AReach g Pre (pure a) Post := .need (some a) h
theorem reach_test {Pre : σ → Prop} {Post : Option β → σ → Prop} (c : Prop) {f : Unit → Act σ V β}
    (h : c → AReach g Pre (f ()) Post) (n : ∀ s, Pre s → Post none s) : AReach g Pre (test c >>= f) Post :=
  AReach.bind (Mid := fun r s => Pre s ∧ (r ≠ none → c)) (.need _ fun s hs => ⟨hs, fun e => by_contra fun u => e (if_neg u)⟩)
    (fun _ s hs => h (hs.2 (by simp)) s hs.1) fun s hs => n s hs.1
theorem reach_need {Pre : σ → Prop} {Post : Option β → σ → Prop} (o : Option α) {f : α → Act σ V β}
    (h : ∀ a, o = some a → AReach g Pre (f a) Post) (n : ∀ s, Pre s → Post none s) : AReach g Pre (need o >>= f) Post :=
  AReach.bind (Mid := fun r s => Pre s ∧ o = r) (.need _ fun _ hs => ⟨hs, rfl⟩) (fun a s hs => h a hs.2 s hs.1) fun s hs => n s hs.1
/-- Each part keeps J and each monotone fact, and leaves a fact of its own. -/
theorem reach_each {n : ℕ} {J : σ → Prop} {f : Fin n → Act σ V α} {E : Fin n → α → σ → Prop} (M : (σ → Prop) → Prop)
    (and : ∀ P P', M P → M P' → M fun s => P s ∧ P' s) (hE : ∀ i a, M (E i a))
    (h : ∀ i P, M P → AReach g (fun s => J s ∧ P s) (f i) fun r s => J s ∧ P s ∧ ∀ v ∈ r, E i v s) :
    ∀ P, M P → AReach g (fun s => J s ∧ P s) (each n f) fun r s => J s ∧ P s ∧ ∀ v ∈ r, ∀ i, E i (v i) s := by
  induction n with
  | zero => exact fun P _ => reach_pure _ fun _ h => ⟨h.1, h.2, fun _ _ i => i.elim0⟩
  | succ n ih =>
    refine fun P hP => (h 0 P hP).bind (fun a => ?_) fun _ h => ⟨h.1, h.2.1, fun _ h => by cases h⟩
    refine (AReach.bind (ih (fun i => hE i.succ) (fun i => h i.succ) _ (and _ _ hP (hE 0 a)))
      (fun v => reach_pure _ fun s h' => ⟨h'.1, h'.2.1.1, ?_⟩) fun _ h => ⟨h.1, h.2.1.1, fun _ h => by cases h⟩).conseq
      (fun s hs => ⟨hs.1, hs.2.1, hs.2.2 a rfl⟩) fun _ _ h => h
    rintro _ ⟨⟩ i
    exact Fin.cases h'.2.1.2 (fun j => h'.2.2 v rfl j) i
/-- Each part keeps J and adds to the list l only entries that its value explains. -/
def Adds (g : (z : Z) → V z) (J : σ → Prop) (l : σ → List β) (p : Act σ V α) (E : α → β → Prop) : Prop :=
  ∀ U : β → Prop, AReach g (fun s => J s ∧ ∀ x ∈ l s, U x) p fun r s => J s ∧ ∀ v ∈ r, ∀ x ∈ l s, U x ∨ E v x
theorem Adds.each {n : ℕ} {J : σ → Prop} {l : σ → List β} {f : Fin n → Act σ V α} {E : Fin n → α → β → Prop}
    (h : ∀ i, Adds g J l (f i) (E i)) : Adds g J l (each n f) fun v x => ∃ i, E i (v i) x := by
  induction n with
  | zero => exact fun U => reach_pure _ fun _ h => ⟨h.1, fun _ _ x hx => .inl (h.2 x hx)⟩
  | succ n ih =>
    refine fun U => (h 0 U).bind (fun a => ?_) fun _ h => ⟨h.1, fun _ h => by cases h⟩
    refine (AReach.bind (ih (fun i => h i.succ) fun x => U x ∨ E 0 a x)
      (fun v => reach_pure _ fun s h' => ⟨h'.1, ?_⟩) fun _ h => ⟨h.1, fun _ h => by cases h⟩).conseq
      (fun s hs => ⟨hs.1, hs.2 a rfl⟩) fun _ _ h => h
    rintro _ ⟨⟩ x hx
    rcases h'.2 v rfl x hx with (u | u) | ⟨i, u⟩
    exacts [.inl u, .inr ⟨0, u⟩, .inr ⟨i.succ, u⟩]
end

/-! ## The moves -/
abbrev St (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) (τ : Type) :=
  Desk G I K × (Mem G × Secrets G) × τ
/-- The signature can pass the test under the key vk. -/
def Ver (g : Ora G) (vk : I.PK) (x : Party G × Bytes × I.Sig) : Prop := True ∈ (onH g (I.verify vk x.2.1 x.2.2)).support
/-- The lasting steps keep a relation between the list of signed strings and their state. -/
structure Logs (E : Steps G I K τ) (Lg : List (Party G × Bytes) → τ → Prop) : Prop where
  mono : ∀ l l' t, l ⊆ l' → Lg l t → Lg l' t
  step : ∀ x l t, Lg l t → (∀ i m, x = .sign i m → (i, m) ∈ l) → ∀ r ∈ (E x t).support, Lg l r.2
variable (S : Strings G K) (g : Ora G) (Lg : List (Party G × Bytes) → τ → Prop)
/-- A string that may be signed once the list has the name h. -/
def Free (h : Option Bytes) (x : Party G × Bytes) (m : Mem G) : Prop :=
  ∀ n ∈ h, ¬ S.Reserved n x.2 ∨ ∃ r, x.2 = S.vouch n r ∧ (x.1, r) ∈ m.vouched
/-- The state s comes after the desk d and the history m by a move that fixes no list. -/
structure Mild (d : Desk G I K) (m : Mem G) (s : St G I K τ) : Prop where
  h : s.1.h = d.h
  vk : s.1.vk = d.vk
  sent : s.1.sent = d.sent
  passed : d.passed ⊆ s.1.passed ∧ ∀ x ∈ s.1.passed, x ∈ d.passed ∨ Ver g (d.vk x.1) x
  signed : d.signed ⊆ s.1.signed ∧ ∀ x ∈ s.1.signed, x ∈ d.signed ∨ Free S d.h x s.2.1.1
  vouched : m.vouched ⊆ s.2.1.1.vouched
  long : Long m → Long s.2.1.1
  log : Lg s.1.signed s.2.2
/-- The state s comes after them by the move that fixes the list. -/
structure Listed (d : Desk G I K) (m : Mem G) (s : St G I K τ) : Prop where
  before : d.h = none
  vk : ∀ i ∉ G.C, s.1.vk i = d.vk i
  passed : s.1.passed = d.passed
  signed : ∃ n, s.1.h = some n ∧ ∀ x ∈ s.1.signed, ¬ S.Reserved n x.2 ∨
    ∃ y, x.2 = S.pair n y ∧ (s.1.sent y.1 y.2.1).map (·.1) = some y.2.2
  vouched : m.vouched ⊆ s.2.1.1.vouched
  long : Long m → Long s.2.1.1
  log : Lg s.1.signed s.2.2
variable {S g Lg} {a : Rho × Mat} {E : Steps G I K τ} {d : Desk G I K} {m : Mem G}
theorem Free.mono {h x} {m m' : Mem G} (f : Free S h x m) (l : m.vouched ⊆ m'.vouched) : Free S h x m' :=
  fun n hn => (f n hn).imp id fun ⟨r, e, u⟩ => ⟨r, e, l u⟩
theorem Mild.refl {s : St G I K τ} (h : Lg s.1.signed s.2.2) : Mild S g Lg s.1 s.2.1.1 s :=
  ⟨rfl, rfl, rfl, ⟨fun _ h => h, fun _ => .inl⟩, ⟨fun _ h => h, fun _ => .inl⟩, fun _ h => h, id, h⟩
/-- Facts on the desk alone. -/
theorem reach_below (x : Call G) (P : Desk G I K → Prop) :
    AReach nil (fun s => Mild S g Lg d m s ∧ P s.1) (onK (lowK g a E) (below x)) fun _ s => Mild S g Lg d m s ∧ P s.1 := by
  rw [below, onK_bind]
  refine AReach.bind (Mid := fun _ s => Mild S g Lg d m s ∧ P s.1) (fun s hs r hr => ?_) (fun _ => .need _ fun _ h => h) fun _ h => h
  rw [fixed_onK_up, run_call, lowK, PMF.map_comp, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  have l := step_vouched g _ _ _ x s.2.1 y hy
  exact ⟨⟨hs.1.h, hs.1.vk, hs.1.sent, hs.1.passed, ⟨hs.1.signed.1, fun x hx => (hs.1.signed.2 x hx).imp id (·.mono l)⟩,
    fun _ u => l (hs.1.vouched u), fun u => step_long g _ _ _ x s.2.1 (hs.1.long u) y hy, hs.1.log⟩, hs.2⟩
theorem reach_peek {Pre : St G I K τ → Prop} :
    AReach nil Pre (onK (lowK g a E) (below .peek)) fun r s => Pre s ∧ r = some s.2.1.1 := fun s hs r hr => by
  have : fixed nil ((onK (lowK g a E) (below (I := I) (K := K) .peek)).run s) = .pure (some s.2.1.1, s) := by
    rw [below, onK_bind, act_run_bind, fx_bind, fixed_onK_up, run_call]
    show (PMF.map _ (PMF.map _ (PMF.pure _))).bind _ = _
    rw [PMF.pure_map, PMF.pure_map, PMF.pure_bind]; rfl
  rw [this, PMF.mem_support_pure_iff] at hr
  subst hr; exact ⟨hs, rfl⟩
variable (hE : Logs E Lg)
include hE
theorem reach_ext (x : Ext G K) (P : Desk G I K → Prop) (hx : ∀ i n, x = .sign i n → ∀ e, P e → (i, n) ∈ e.signed) :
    AReach nil (fun s => Mild S g Lg d m s ∧ P s.1) (onK (lowK g a E) (ext x)) fun _ s => Mild S g Lg d m s ∧ P s.1 :=
  fun s hs r hr => by
    rw [ext, fixed_onK_up, run_call, lowK, PMF.map_comp, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact ⟨{ hs.1 with log := hE.step x _ _ hs.1.log (fun i n e => hx i n e _ hs.2) y hy }, hs.2⟩
theorem reach_signs (i : Party G) (n : Bytes) (U : Party G × Bytes → Prop) :
    AReach nil (fun s => (Mild S g Lg d m s ∧ Free S d.h (i, n) s.2.1.1) ∧ (s.1.passed = d.passed ∧ ∀ x ∈ s.1.signed, U x))
      (onK (lowK g a E) (signs i n)) fun _ s => Mild S g Lg d m s ∧ s.1.passed = d.passed ∧ ∀ x ∈ s.1.signed, U x ∨ x = (i, n) := by
  rw [signs, onK_bind]
  refine AReach.bind (Mid := fun _ s => Mild S g Lg d m s ∧ (s.1.passed = d.passed ∧ (∀ x ∈ s.1.signed, U x ∨ x = (i, n)) ∧
    (i, n) ∈ s.1.signed)) (ALeaves.reach fun s ⟨⟨h, f⟩, p, u⟩ => ?_)
    (fun _ => (reach_ext hE _ (fun e => e.passed = d.passed ∧ (∀ x ∈ e.signed, U x ∨ x = (i, n)) ∧ (i, n) ∈ e.signed)
      (by rintro _ _ ⟨⟩ _ h; exact h.2.2)).conseq (fun _ h => h) fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩) fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
  refine ⟨⟨h.h, h.vk, h.sent, h.passed, ⟨fun _ e => List.mem_cons_of_mem _ (h.signed.1 e), fun x hx => ?_⟩, h.vouched, h.long,
    hE.mono _ _ _ (List.subset_cons_self ..) h.log⟩, p, fun x hx => ?_, List.mem_cons_self⟩ <;>
    rcases List.mem_cons.1 hx with rfl | hx
  exacts [.inr f, h.signed.2 x hx, .inr rfl, .inl (u x hx)]
omit hE in
/-- Facts that more passed signatures keep. -/
def Rises (P : St G I K τ → Prop) : Prop := ∀ s x, P s → P ({ s.1 with passed := x :: s.1.passed }, s.2)
omit hE in
theorem reach_passes (i : Party G) (n : Bytes) (sg : I.Sig) (P : St G I K τ → Prop) (hP : Rises P) :
    AReach nil (fun s => Mild S g Lg d m s ∧ P s) (onK (lowK g a E) (passes i n sg))
      fun r s => Mild S g Lg d m s ∧ P s ∧ ∀ _v ∈ r, (i, n, sg) ∈ s.1.passed := fun s hs r hr => by
  simp only [passes, onK_bind, onK_get, onK_test, onK_modify, act_run_bind, act_run_map, get_run, map_pure, pure_bind,
    Option.map, fx_bind, fixed_onK_up, run_askH, PMF.map_comp, PMF.bind_map, PMF.mem_support_bind_iff, Function.comp_def,
    test_run] at hr
  obtain ⟨v, hv, hr⟩ := hr
  by_cases e : v
  · simp only [if_pos e, fx_pure, PMF.mem_support_pure_iff, modify_run] at hr
    subst hr
    refine ⟨{ hs.1 with passed := ⟨fun _ u => List.mem_cons_of_mem _ (hs.1.passed.1 u), fun x hx => ?_⟩ }, hP _ _ hs.2,
      fun _ _ => List.mem_cons_self⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inr (by rw [Ver, ← hs.1.vk, ← eq_true e]; exact hv)
    · exact hs.1.passed.2 x hx
  · simp only [if_neg e, fx_pure, PMF.mem_support_pure_iff] at hr
    subst hr; exact ⟨hs.1, hs.2, fun _ h => by cases h⟩
omit hE in
/-- A loop of signature tests. If it passes, each tested signature is noted. -/
theorem reach_tests (c : Party G → Prop) [DecidablePred c] (n : Party G → Bytes) (sg : Party G → I.Sig) (P : St G I K τ → Prop)
    (hP : Rises P) : AReach nil (fun s => Mild S g Lg d m s ∧ P s)
      (onK (lowK g a E) (each G.N fun i => if c i then passes i (n i) (sg i) else pure ()))
      fun r s => Mild S g Lg d m s ∧ P s ∧ ∀ _v ∈ r, ∀ i, c i → (i, n i, sg i) ∈ s.1.passed := by
  rw [onK_each]
  refine reach_each (E := fun i _ (s : St G I K τ) => c i → (i, n i, sg i) ∈ s.1.passed) Rises
    (fun _ _ h h' s x u => ⟨h s x u.1, h' s x u.2⟩) (fun i _ s x u e => List.mem_cons_of_mem _ (u e)) (fun i P hP => ?_) P hP
  rw [onK_ite]; split_ifs with e
  · exact (reach_passes i _ _ P hP).conseq (fun _ h => h) fun _ _ h => ⟨h.1, h.2.1, fun v hv _ => h.2.2 v hv⟩
  · exact reach_pure _ fun _ h => ⟨h.1, h.2, fun _ _ u => absurd u e⟩
omit hE in
theorem reach_get {Post : Option β → St G I K τ → Prop} {f : Desk G I K → Act (Desk G I K) (Below G I K) β} {s₀ : St G I K τ}
    (h : AReach nil (· = s₀) (onK (lowK g a E) (f s₀.1)) Post) : AReach nil (· = s₀) (onK (lowK g a E) (get >>= f)) Post := by
  rintro _ rfl; exact h _ rfl
/-- The row of keys at a join. -/
theorem reach_row (strict : Prop) (own : Party G → PairKey) (j : Party G) (c : Party G → K.CT × I.Sig) (e : Desk G I K) (n : Bytes) :
    AReach nil (Mild S g Lg d m) (onK (lowK g a E) (each G.N fun i => if i = j then pure (own j) else
      if j < i then pure ((e.sent j i).elim 0 (·.2)) else if strict ∧ i ∉ G.C then pure ((e.sent i j).elim 0 (·.2))
      else ext (.decaps n i j (c i).1))) fun _ => Mild S g Lg d m := by
  rw [onK_each]
  refine (graded_reach nil (Mild S g Lg d m)).each (k := 0) fun i => ?_
  simp only [onK_ite]
  split_ifs
  iterate 3 exact reach_pure _ fun _ h => h
  exact (reach_ext hE _ (fun _ => True) (by simp)).conseq (fun _ h => ⟨h, trivial⟩) fun _ _ h => h.1
theorem reach_move (strict : Prop) (ek own) (x : Move G I K) (s₀ : St G I K τ) (h₀ : Lg s₀.1.signed s₀.2.2) :
    AReach nil (· = s₀) (onK (lowK g a E) (host S strict ek own x))
      fun _ s => Mild S g Lg s₀.1 s₀.2.1.1 s ∨ (∃ n vk' ek', x = .list n vk' ek') ∧ Listed S Lg s₀.1 s₀.2.1.1 s := by
  have z : ∀ s, s = s₀ → Mild S g Lg s₀.1 s₀.2.1.1 s := by rintro _ rfl; exact .refl h₀
  have z' {p : St G I K τ → Prop} : ∀ s, s = s₀ → Mild S g Lg s₀.1 s₀.2.1.1 s ∨ p s := fun s h => .inl (z s h)
  have bl (x : Call G) : AReach nil (Mild S g Lg s₀.1 s₀.2.1.1) (onK (lowK g a E) (below x)) fun _ => Mild S g Lg s₀.1 s₀.2.1.1 :=
    (reach_below x fun _ => True).conseq (fun _ h => ⟨h, trivial⟩) fun _ _ h => h.1
  cases x with
  | core x =>
    refine reach_get ?_
    rw [onK_bind, onK_test]
    exact reach_test _ (fun _ => (bl x).conseq z fun _ _ => .inl) z'
  | join j c =>
    refine reach_get ?_
    simp only [onK_bind, onK_need, onK_test, onK_modify]
    refine reach_need _ (fun n _ => reach_test _ (fun _ => ?_) z') z'
    refine AReach.bind ((reach_tests _ _ _ (fun _ => True) fun _ _ _ => trivial).conseq (fun s h => ⟨z s h, trivial⟩) fun _ _ h => h.1)
      (fun _ => reach_test _ (fun _ => (reach_row hE strict own j c s₀.1 n).bind (fun _ => (bl _).bind (fun _ => ?_) fun _ => .inl) fun _ => .inl)
        fun _ => .inl) fun _ => .inl
    exact ALeaves.reach fun s h => .inl { h with }
  | vouch κ =>
    refine reach_get ?_
    simp only [onK_bind, onK_need]
    refine reach_need _ (fun n hn => AReach.bind ((bl _).conseq z fun _ _ h => h) (fun _ => AReach.bind reach_peek (fun v =>
      reach_need _ (fun x hx => ?_) fun _ h => .inl h.1) fun _ h => .inl h.1) fun _ => .inl) z'
    intro s hs r hr
    have := reach_signs (d := s.1) (m := s.2.1.1) hE x.1 (S.vouch n x.2) (fun _ => True) s
      ⟨⟨.refl hs.1.log, fun n' e => .inr ⟨x.2, by rw [hs.1.h, hn] at e; cases e; rfl, ?_⟩⟩, rfl, fun _ _ => trivial⟩ r hr
    · have t := this.1
      exact .inl ⟨t.h.trans hs.1.h, t.vk.trans hs.1.vk, t.sent.trans hs.1.sent,
        this.2.1 ▸ hs.1.passed, ⟨fun _ u => t.signed.1 (hs.1.signed.1 u), fun y hy => (t.signed.2 y hy).elim
          (fun u => (hs.1.signed.2 y u).imp id (·.mono t.vouched)) fun u => .inr (hs.1.h ▸ u)⟩,
        fun _ u => t.vouched (hs.1.vouched u), fun u => t.long (hs.1.long u), t.log⟩
    · cases hs.2; exact List.mem_of_mem_head? hx
  | other i n =>
    refine reach_get ?_
    rw [onK_bind, onK_test]
    exact reach_test _ (fun t => (reach_signs hE i n fun _ => True).conseq
      (fun s h => ⟨⟨z s h, fun n' e => .inl (t.2 n' e)⟩, h ▸ rfl, fun _ _ => trivial⟩) fun _ _ h => .inl h.1) z'
  | list n vk' ek' =>
    refine reach_get ?_
    simp only [onK_bind, onK_test, onK_modify, onK_each, onK_pure]
    refine reach_test _ (fun t => ?_) z'
    have loop := Adds.each (g := nil) (J := fun s => Mild S g Lg s₀.1 s₀.2.1.1 s ∧ s.1.passed = s₀.1.passed)
      (l := fun s => s.1.signed) fun i => Adds.each (E := fun j (v : Option ((K.CT × PairKey) × Option I.Sig)) x =>
        ∃ y ∈ v, x.2 = S.pair n (i, j, y.1.1)) (f := fun j => onK (lowK g a E) (if i ∉ G.C ∧ i < j then do
          let c ← ext (.encaps n i j (if j ∈ G.C then ek' j else ek j)); pure (some (c, ← signs i (S.pair n (i, j, c.1))))
        else pure none)) fun j U => by
      by_cases u : i ∉ G.C ∧ i < j
      · simp only [if_pos u, onK_bind, onK_pure]
        refine AReach.bind ((reach_ext hE _ (fun e => e.passed = s₀.1.passed ∧ ∀ x ∈ e.signed, U x) (by simp)).conseq
          (fun _ h => ⟨h.1.1, h.1.2, h.2⟩) fun _ _ h => h) (fun c => AReach.bind ((reach_signs hE i _ U).conseq
            (fun _ h => ⟨⟨h.1, by simp [Free, t.1]⟩, h.2⟩) fun _ _ h => h) (fun v => reach_pure _ fun _ h => ⟨⟨h.1, h.2.1⟩, ?_⟩)
            fun _ h => ⟨⟨h.1, h.2.1⟩, by simp⟩) fun _ h => ⟨⟨h.1, h.2.1⟩, by simp⟩
        rintro _ ⟨⟩ x hx
        exact (h.2.2 x hx).imp id fun e => ⟨_, rfl, by rw [e]⟩
      · rw [if_neg u]; exact reach_pure _ fun _ h => ⟨h.1, fun _ _ x hx => .inl (h.2 x hx)⟩
    refine AReach.bind ((loop fun x => ¬ S.Reserved n x.2).conseq (fun s h => ⟨⟨z s h, h ▸ rfl⟩, h ▸ t.2⟩) fun _ _ h => h)
      (fun out => ALeaves.reach fun s h => .inr ⟨⟨_, _, _, rfl⟩, ?_⟩) fun _ h => .inl h.1.1
    refine ⟨t.1, fun i hi => (if_neg hi).trans (congrFun h.1.1.vk i), h.1.2, ⟨n, rfl, fun x hx => (h.2 out rfl x hx).imp id ?_⟩,
      h.1.1.vouched, h.1.1.long, h.1.1.log⟩
    rintro ⟨i, j, y, hy, e⟩
    exact ⟨_, e, by show ((out i j).map _).map _ = _; rw [Option.mem_def.1 hy]; rfl⟩
theorem reach_host (strict : Prop) (ek own) (x : Move G I K) (s₀ : St G I K τ) (h₀ : Lg s₀.1.signed s₀.2.2) :
    AReach nil (· = s₀) (onK (lowK g a E) (host S strict ek own x))
      fun _ s => Mild S g Lg s₀.1 s₀.2.1.1 s ∨ Listed S Lg s₀.1 s₀.2.1.1 s :=
  (reach_move hE strict ek own x s₀ h₀).conseq (fun _ h => h) fun _ _ h => h.imp id (·.2)
omit hE in
/-- The test of the certificate. -/
theorem reach_certified (o : Output G I w) (s₀ : St G I K τ) (h₀ : Lg s₀.1.signed s₀.2.2) :
    AReach nil (· = s₀) (onK (lowK g a E) (certified S o)) fun r s => Mild S g Lg s₀.1 s₀.2.1.1 s ∧ (s.2 = s₀.2 ∧
      s.1.signed = s₀.1.signed) ∧ ∀ _v ∈ r, G.T ≤ #o.V ∧ ∃ n ∈ s₀.1.h, ∀ j ∈ o.V, (j, S.vouch n o.f.r, o.vouches j) ∈ s.1.passed := by
  have z : ∀ s, s = s₀ → Mild S g Lg s₀.1 s₀.2.1.1 s ∧ s.2 = s₀.2 ∧ s.1.signed = s₀.1.signed := by
    rintro _ rfl; exact ⟨.refl h₀, rfl, rfl⟩
  refine reach_get ?_
  simp only [onK_bind, onK_need, onK_test, onK_pure]
  refine reach_need _ (fun n hn => reach_test _ (fun t => ?_) fun s h => ⟨(z s h).1, (z s h).2, by simp⟩)
    fun s h => ⟨(z s h).1, (z s h).2, by simp⟩
  exact AReach.bind ((reach_tests _ _ _ (fun s => s.2 = s₀.2 ∧ s.1.signed = s₀.1.signed) fun _ _ h => h).conseq z fun _ _ h => h)
    (fun v => reach_pure _ fun _ h => ⟨h.1, h.2.1, fun _ _ => ⟨t.2, n, hn, h.2.2 v rfl⟩⟩) fun _ h => ⟨h.1, h.2.1, by simp⟩
end Flurry.Setup
