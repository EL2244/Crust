import Common.Hops.ExpandA
import Moulin.Proof.Chain.PlantAll
import Moulin.Proof.Chain.SpecWide
import Moulin.Proof.Engine.Inner
import Moulin.Proof.Engine.WholeCalls
import Moulin.Proof.Engine.WholeWide
import Moulin.Proof.ExpandA.Spec
import Moulin.Proof.First.Mean
open Common.ExpandA Common.ExpandA.Bundled Common.Hop Moulin.Base Moulin.Proof
noncomputable section
namespace MoulinUnaided.Whole.Parts.Layouts.Wide
open Classical Shared.Games Common
open Shared.Gauss (Key)
open Common (Game Layer Gains Sends onBelow onSide)
open Common.Hop (Weigh tools raise lower)
open Shared.Gauss.Top (Owed Credit)
open Common.ExpandA (With Apart Slots widen narrow)
open Quantum (Yields yields_bind yields_all)
variable {I Q Z α β γ D : Type} {R : Q → Type} {V : Z → Type}

theorem some_result (h : ∀ x, Nonempty (R x)) (p : Prog Q R β) : Nonempty β := by
  induction p with
  | ret b => exact ⟨b⟩
  | draw q f ih => exact ih q.support_nonempty.some
  | ask x f ih => exact ih (h x).some
theorem lazy_congr' (ν : (z : Z) → PMF (V z)) {p : Prog Z V β} {P : β → Prop} (h : Yields p P) {f f' : β → Prog Z V γ}
    (e : ∀ b, P b → ∀ T, lazy ν (f b) T = lazy ν (f' b) T) (T) : lazy ν (p >>= f) T = lazy ν (p >>= f') T := by
  induction p generalizing T with
  | ret b => exact e b h T
  | draw q k ih => exact Moulin.Base.bind_congr_support fun b hb => ih b (h b hb) T
  | ask z k ih =>
    show lazy ν (.ask z _) T = lazy ν (.ask z _) T
    cases hz : T z
    · rw [lazy_ask_none _ hz, lazy_ask_none _ hz]
      exact congrArg _ (funext fun v => ih v (h.2 v) _)
    · rw [lazy_ask_some _ hz, lazy_ask_some _ hz]
      exact ih _ (h.2 _) T
theorem chance_tame (Γ : Game I R α) (h l) (o : Q → Bool) (Inv : Γ.σ → Prop) (φ : Γ.σ → ℕ) (e N : ℕ)
    (first : Yields (Γ.first ()) fun y => Inv y.2 ∧ φ y.2 ≤ e)
    (host : ∀ x s, Inv s → Γ.host x s = h x s ∧ Yields (Γ.host x s) fun r => Inv r.2 ∧ φ r.2 ≤ φ s + e * (!o x).toNat)
    (last : ∀ a s, Inv s → φ s ≤ e * (N + 1) → Γ.last a s = l a s) {A : I → Prog Q R α} (hA : Sends o A N) :
    Γ.chance A = Game.chance { Γ with host := h, last := l } A := by
  have s (p : Prog Q R α) (n) (hp : Law.Calls (!o ·) p n) (s) (hs : Inv s) (c : φ s + e * n ≤ e * (N + 1)) (T) :
      lazy Γ.ν (p.serve (fun x s => raise (Γ.host x s)) s >>= fun r => raise (Γ.last r.1 r.2)) T =
        lazy Γ.ν (p.serve (fun x s => raise (h x s)) s >>= fun r => raise (l r.1 r.2)) T := by
    induction p generalizing n s T with
    | ret b => exact congrArg (fun p => lazy Γ.ν (raise p) T) (last b s hs (by omega))
    | draw q f ih => exact Moulin.Base.bind_congr_support fun b hb => ih b n (hp b hb) s hs c T
    | ask x f ih =>
      refine (congrArg (lazy Γ.ν · T) (Law.bind_assoc ..)).trans (Eq.trans ?_ (congrArg (lazy Γ.ν · T) (Law.bind_assoc ..)).symm)
      dsimp only
      rw [← (host x s hs).1]
      refine lazy_congr' Γ.ν (yields_via (host x s hs).2 _) (fun r hr T => ih r.1 _ (hp.2 r.1) r.2 hr.1 ?_ T) T
      have := Nat.mul_add e (!o x).toNat (n - (!o x).toNat)
      rw [Nat.add_sub_cancel' hp.1] at this
      have := hr.2
      dsimp only
      omega
  rw [chance_eq, chance_eq]
  exact congrArg (fun p : PMF Bool => (p true).toReal) (lazy_congr' Γ.ν (yields_via first _)
    (fun y hy => s _ N (hA y.1) y.2 hy.1 (by have := hy.2; rw [Nat.mul_add]; omega)) _)
structure Points (Γ : Game I R α) (o : Q → Bool) (ok : Q → Prop)
    (τ : (z : Γ.Z) → Prog (Spot ⊕ Γ.Z) (With Γ.V) (Γ.V z)) (ask : Key → Q) (read : (rho : Key) → R (ask rho) → Mat)
    (σ : (z : Γ.Z) → Prog (Key ⊕ Γ.Z) (ExpandA.Apart Γ.V) (Γ.V z)) : Prop where
  count : ∀ z, Countable (Γ.V z)
  through : ∀ z, τ z = (σ z).via expands
  one : ∀ z, Law.Calls (fun _ => true) (σ z) 1
  law : ∀ (β : Type) (p : Prog Γ.Z Γ.V β),
    lazy (laws (fun _ => unif Mat) Γ.ν) (p.via σ) (fun _ => none) = lazy Γ.ν p fun _ => none
  marked : ∀ rho, o (ask rho)
  asks : ∀ rho s, ∃ back : Mat → R (ask rho),
    (raise (Γ.host (ask rho) s)).via σ = .ask (.inl rho) (fun A => .ret (back A, s)) ∧ ∀ A, read rho (back A) = A
  plain : ∀ c, ok c → o c → ∃ (z : Γ.Z) (m : Γ.V z → R c), ∀ s,
    (raise (Γ.host c s)).via σ = .ask (.inr z) fun r => .ret (m r, s)
theorem lift_owed {Γ : Game I R α} {o ok τ ask read σ} (p : Points Γ o ok τ ask read σ) {data : Γ.σ → D} {fits c w e}
    (h : Owed Γ o (fun _ => false) data fits c w e) {A} {v : Gains} {M : ℕ} (b : v.Bounds (Ask.isOra o) A)
    (n : Sends (Ask.isOra o) A M) : let B := (narrow I R α ok ask read).run A
    ((v.under (· + 1) 0).Bounds o B ∧ Sends o B M) ∧
      ∀ x, Γ.chance B ≤ x → (widen Γ ok τ).chance A ≤ plusShort v (30 * ((w + e * (M + 1)) * (M + 2))) x := by
  have q := (Bundled.passing tools).1 _ _ _ _ o ok ask read A v M p.marked b n
  refine ⟨q, fun x hx => ?_⟩
  obtain ⟨ans, Inv, φ, r, u, -⟩ := h
  have ne (z : Empty ⊕ Γ.Z) : Nonempty (Two Nothing Γ.V z) := by
    rcases z with z | z
    exacts [z.elim, ⟨(Γ.ν z).support_nonempty.some⟩]
  let Γ' : Game I R α := { Γ with
    host := fun x s => if o x ∨ Inv s then Γ.host x s else pure (some_result ne (Γ.host x s)).some
    last := fun a s => if Inv s ∧ φ s ≤ e * (M + 1) then Γ.last a s else pure false }
  have left {β : Type} {g : Prog (Empty ⊕ Γ.Z) (Two Nothing Γ.V) β} {j} (h : Law.Calls (Sum.elim (fun _ => false)
      fun _ => true) g j) (l : j ≤ w + e * (M + 1)) : Law.Calls Sum.isLeft ((raise g).via σ) (w + e * (M + 1)) :=
    Law.calls_mono (via_calls (k := 1) (c := fun _ => true) (fun z => calls_less (fun _ _ => rfl) (p.one z)) (via_calls (k := 1)
      (fun | .inl z => z.elim | .inr z => calls_call _ le_rfl) h)) (by omega)
  have S : Slots Γ' o ok τ ask read σ (w + e * (M + 1)) := by
    refine ⟨p.count, (some_result ne (Γ.first ())).map (·.2), p.through, p.law, fun rho s => ?_, fun c s k m => ?_,
      left (Made.calls_of_spends (u.first ())) (by omega), fun c s m => ?_, fun a s => ?_⟩ <;> simp only [Γ']
    · rw [if_pos (.inl (p.marked rho))]; exact p.asks rho s
    · rw [if_pos (.inl m)]; exact (p.plain c k m).imp fun _ => .imp fun _ h => h s
    · split_ifs with g
      exacts [left (Made.calls_of_spends (u.host c s m (g.resolve_left m))) (by omega), trivial]
    · split_ifs with g
      exacts [left (u.last a s g.1) (by omega), trivial]
  have step (x s) (hs : Inv s) : Yields (Γ.host x s) fun r => Inv r.2 ∧ φ r.2 ≤ φ s + e * (!o x).toNat := by
    cases m : o x
    · simpa using Made.yields_of_spends (u.host x s (by simp [m]) hs)
    · rw [r.host s x m]
      exact yields_bind.2 (yields_all _ fun _ => ⟨hs, Nat.le_add_right _ _⟩)
  have e1 : (widen Γ ok τ).chance A = (widen Γ' ok τ).chance A :=
    chance_tame (widen Γ ok τ) (widen Γ' ok τ).host (widen Γ' ok τ).last (Ask.isOra o) Inv φ e M
      (yields_via (yields_via (yields_via (Made.yields_of_spends (u.first ())) _) _) _) (fun
        | .x _, _, hs => ⟨rfl, le_rfl, fun _ => ⟨hs, Nat.le_add_right _ _⟩⟩
        | .send c _, s, hs => ⟨congrArg (fun p => lower ((raise p).via τ)) (if_pos (.inr hs)).symm,
          yields_via (yields_via (yields_via (step c s hs) _) _) _⟩)
      (fun a s hs c => congrArg (fun p => lower ((raise p).via τ)) (if_pos ⟨hs, c⟩).symm) n
  have e2 : Γ.chance _ = Γ'.chance _ := chance_tame Γ Γ'.host Γ'.last o Inv φ e M (Made.yields_of_spends (u.first ()))
    (fun x s hs => ⟨(if_pos (.inr hs)).symm, step x s hs⟩) (fun a s hs c => (if_pos ⟨hs, c⟩).symm) q.2
  exact e1.trans_le (plusShort_of (chance_nonneg _ _)
    (Bundled.hides tools facts.2.2 _ _ _ _ _ _ _ _ _ _ _ _ A S v M b n)
    ((exact tools _ _ _ _ _ _ _ _ _ _ _ _ A S).trans_le (e2 ▸ hx)))
theorem reads_of' {o} {I' Q' α' : Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o' : Q' → Bool} {data : L.σ → D} {c} (s₁ : L.σ)
    (h : ∀ d x, o x → ∃ f, (∀ s, data s = d → L.host x s = (·, s) <$> f) ∧ ∀ k, Weigh o' k f (c k)) :
    ∃ ans, L.Reads o o' data ans c :=
  ⟨fun d x => if e : o x then (h d x e).choose else Prod.fst <$> L.host x s₁,
    fun s x e => by rw [dif_pos e]; exact (h _ x e).choose_spec.1 s rfl,
    fun d x k e => by rw [dif_pos e]; exact (h d x e).choose_spec.2 k⟩
theorem spends_via {Q' : Type} {R' : Q' → Type} {c : Q → Bool} {c' : Q' → Bool} {g : (x : Q) → Prog Q' R' (R x)} {k n : ℕ}
    (hg : ∀ x, Law.Calls c' (g x) (k * (c x).toNat)) {p : Prog Q R β} {P : β → Prop} (h : Law.Spends c p n fun b _ => P b) :
    Law.Spends c' (p.via g) (k * n) fun b _ => P b :=
  (spends_and (Law.calls_iff.1 (via_calls hg (Made.calls_of_spends h))) (yields_via (Made.yields_of_spends h) g)).imp
    fun _ _ h => h.2

section
variable {I' Q' α' I'' Q'' α'' : Type} {R' : Q' → Type} {R'' : Q'' → Type} {L : Layer I R α I' R' α'}
  {L' : Layer I' R' α' I'' R'' α''}
def Fwd (L : Layer I R α I' R' α') (x : Q) (y : Q') (m : R' y → R x) : Prop :=
  ∀ s, L.host x s = .ask (.inl y) fun r => .ret (m r, s)
def Own (L : Layer I R α I' R' α') (x : Q) : Prop := ∀ s, Law.Calls (onBelow fun _ => true) (L.host x s) 0
theorem Fwd.comp {x y z m m'} (h : Fwd L x y m) (h' : Fwd L' y z m') : Fwd (L.comp L') x z (m ∘ m') := fun s => by
  show _ <$> (L.host x s.1).serve _ s.2 = _
  rw [h]
  show _ <$> Prog.bind (right (L'.host y s.2)) _ = _
  rw [h']; rfl
theorem Own.comp {x} (h : Own L x) : Own (L.comp L') x := fun s => by
  refine Law.calls_map.2 ?_
  have := h s.1
  generalize L.host x s.1 = p at this
  induction p with
  | ret b => trivial
  | draw q f ih => exact fun b hb => ih b (this b hb)
  | ask y f ih =>
    rcases y with y | z
    exacts [absurd this.1 (by simp), ⟨le_rfl, fun r => ih r (this.2 r)⟩]
theorem Fwd.own {x y m} (h : Fwd L x y m) (h' : Own L' y) : Own (L.comp L') x := fun s => by
  refine Law.calls_map.2 ?_
  rw [h]
  exact calls_add (n := 0) (m := 0) (Chain.Wide.calls_right (Shared.Gauss.Top.calls_mark (fun | .inl _, e => e | .inr _, e => e)
    (h' s.2))) fun _ => trivial
end

open Moulin.Proof.Chain Moulin.Proof.Chain.Wide Moulin.Proof.Box
variable {C : Caps} {U : Layer I R α Unit Call.Reply Output} {o : Q → Bool} {ok : Q → Prop}
attribute [local irreducible] rhoOf
def through (g : Prog (Call ⊕ U.Z) (Two Call.Reply U.V) β) (s : (planted C U ok).σ) :
    Prog (Chain.Ask ⊕ (planted C U ok).Z) (Two Chain.Ask.Reply (planted C U ok).V) (β × (planted C U ok).σ) :=
  (fun y => (y.1, y.2, s.2)) <$> Prog.via (streamed U (rhoOf s.1.2.2.1))
    ((fun r => (r.1.1, r.1.2, r.2)) <$> ((·, s.1.1) <$> g).serve ((toCore C).inner U.V) s.1.2)
theorem through_own {k m : ℕ} {g : Prog (Call ⊕ U.Z) (Two Call.Reply U.V) β} (h : Weigh Call.isOra k g m)
    (h' : Law.Calls (onBelow fun _ => true) g 0) (s₀ : (planted C U ok).σ) :
    (∀ s, through g s = (·, s) <$> Prod.fst <$> through g s₀) ∧ Weigh Chain.Ask.isOra k (Prod.fst <$> through g s₀) m := by
  induction g generalizing m with
  | ret b => exact ⟨fun _ => rfl, trivial⟩
  | draw q f ih => exact h.elim
  | ask y f ih =>
    rcases y with y | z
    exacts [absurd h'.1 (by simp), ⟨fun s => congrArg (Prog.ask _) (funext fun r => (ih r (h.2 r) (h'.2 r)).1 s), h.1,
      fun r => (ih r (h.2 r) (h'.2 r)).2⟩]
theorem leads_data {data : U.σ → D} {fits w w' m j adds} (h : Shaped U o Call.isOra data fits (max · 1) w' j adds)
    (a : U.Steps o (Sum.elim Call.isOra fun _ => true) (fun _ => True) w)
    (b : U.Steps o (onBelow (!Call.isOra ·)) (fun _ => True) m) (u : U.σ)
    (sort : ∀ c, o c → ok c → Own U c ∨ ∃ z f, ¬ isA z ∧ Fwd U c (.ora z) f) :
    ShapedAbove (planted C U ok) (ExpandA.Ask.isOra o) Chain.Ask.isOra (fun s => (data s.1.1, (s.1.2.1, s.1.2.2.1), s.2)) (fits ·.1)
      (max · 1) (30 * (w + 1)) m 2 False := by
  obtain ⟨ans, Inv, r, st, f, -⟩ := h
  obtain ⟨ans', rd⟩ := reads_of' (L := planted C U ok) (o := ExpandA.Ask.isOra o) (o' := Chain.Ask.isOra) (c := (max · 1))
      (data := fun s => (data s.1.1, (s.1.2.1, s.1.2.2.1), s.2)) ((u, 0, 0, none), fun _ _ => Classical.arbitrary _) (by
    rintro ⟨d, ⟨A, ω⟩, π⟩ (q | ⟨c, k⟩) e
    · by_cases h : q.1 = rhoOf ω
      · exact ⟨.ret (π q.2.1 q.2.2), by rintro s ⟨⟩; exact if_pos h, fun _ => trivial⟩
      · exact ⟨.ask (.inr (.inl q)) fun v => .ret v.1, by rintro s ⟨⟩; exact if_neg h, fun _ => ⟨le_max_right .., fun _ => trivial⟩⟩
    have send (s : (planted C U ok).σ) {p} (h : U.host c s.1.1 = p) : (planted C U ok).host (.send c k) s =
        (fun y => (y.1, y.2, s.2)) <$> Prog.via (streamed _ (rhoOf s.1.2.2.1))
          ((fun r => (r.1.1, r.1.2, r.2)) <$> p.serve ((toCore C).inner _) s.1.2) := h ▸ rfl
    obtain own | ⟨z, g, n, fw⟩ := sort c e k
    · by_cases hd : ∃ u₀, data u₀ = d
      · obtain ⟨u₀, rfl⟩ := hd
        have none : Law.Calls (onBelow fun _ => true) (ans (data u₀) c) 0 := Law.calls_map.1 (r.host u₀ c e ▸ own u₀)
        refine ⟨Prod.fst <$> through (ans (data u₀) c) ((u₀, A, ω, .none), π), fun s hs => ?_,
          fun j => (through_own (r.weigh _ c j e) none _).2⟩
        refine (send s (r.host _ c e)).trans ?_
        rw [show data s.1.1 = data u₀ from congrArg (·.1) hs]
        exact (through_own (r.weigh _ c 1 e) none _).1 s
      · have ne (y : Call ⊕ U.Z) : Nonempty (Two Call.Reply U.V y) := by
          rcases y with (z | _ | _) | z
          exacts [⟨(Ora.law z).support_nonempty.some⟩, ⟨none⟩, ⟨none⟩, ⟨(U.ν z).support_nonempty.some⟩]
        exact ⟨.ret (some_result ne (U.host c u)).some.1, fun s hs => (hd ⟨_, congrArg (·.1) hs⟩).elim, fun _ => trivial⟩
    · rcases z with y | rho | ⟨rid, w⟩
      · exact ⟨.ask (.inl (.f y)) fun v => .ret (g v), fun s _ => (send s (fw _)).trans rfl,
          fun _ => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩
      · exact (n rfl).elim
      · exact ⟨.ask (.inr (.inr (.inr (.tie rid w)))) fun v => .ret (g v), fun s _ => (send s (fw _)).trans rfl,
          fun _ => ⟨le_max_right .., fun _ => trivial⟩⟩)
  have keep {c w} (h : (planted C U ok).Steps (ExpandA.Ask.isOra o) c (fun _ => True) w) :
      (planted C U ok).Steps (ExpandA.Ask.isOra o) c (fun s => Inv s.1.1) w := by
    refine ⟨fun A => (spends_and (h.first A) ?_).imp fun _ _ h => h.2, fun x s e hs => (spends_and (h.host x s e trivial) ?_).imp
      fun _ _ h => h.2, fun a s _ => h.last a s trivial⟩
    · exact fun ω _ => yields_bind.2 (yields_all _ fun π => yields_bind.2 (yields_via (yields_bind.2
        (yields_fst (Made.yields_of_spends (st.first ())) _ _)) _))
    · rcases x with _ | ⟨c, k⟩
      · exact (e rfl).elim
      · exact yields_bind.2 (yields_via (yields_bind.2 (yields_fst (Made.yields_of_spends (st.host c _ e hs)) _ _)) _)
  refine ⟨ans', _, rd, keep ?_, keep ?_, fun _ h => f _ h, False.elim⟩
  · have := planted_steps (ok := ok) (c := Sum.elim Chain.Ask.isOra fun _ => true) (k := 30) (j := 1) a (inner_all (C := C))
      (streamed_calls (j := 1) (fun y => by cases y <;> exact Nat.le_mul_of_pos_left _ (by decide)) (fun _ => le_rfl)
        fun _ => le_rfl) fun _ => le_rfl
    rwa [show 30 * 1 + 30 * w = 30 * (w + 1) by ring] at this
  · have := planted_steps (ok := ok) (c := onBelow (!Chain.Ask.isOra ·)) (k := 1) (j := 0) b (inner_below (C := C))
      (streamed_calls (j := 0) (fun y => by cases y <;> exact (one_mul _).ge) (fun _ => le_rfl) fun _ => Nat.zero_le _)
        fun _ => le_rfl
    rwa [mul_zero, zero_add, one_mul] at this
end MoulinUnaided.Whole.Parts.Layouts.Wide
