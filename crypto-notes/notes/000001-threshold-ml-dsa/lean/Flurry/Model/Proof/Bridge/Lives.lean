import Flurry.Model.Proof.Bridge.Carries
import Flurry.Proof.Base
/-! # The lives in the table: only Offer and Enter write one, at the next number, so a clash stays -/
noncomputable section
namespace Flurry.Model.Bridge
open Common Classical Function
open Flurry (ALeaves)
variable {W : Scene}

/-- No life is held at or past the next number. -/
def Fresh (T : Table W) : Prop := ∀ n, T.next ≤ n → T.life n = none
/-- A later table: the lives below the old next number stayed, and freshness stayed. -/
def Grows (T T' : Table W) : Prop := (∀ n, n < T.next → T'.life n = T.life n) ∧ (Fresh T → Fresh T')
/-- Two numbers below the next one hold one life. -/
def Bad (T : Table W) : Prop := T.Clash ∧ Fresh T
theorem Bad.grows {T T' : Table W} (b : Bad T) (g : Grows T T') : Bad T' := by
  obtain ⟨⟨m, n, hmn, hs, he⟩, f⟩ := b
  have hm : m < T.next := by by_contra c; rw [f m (by omega)] at hs; simp at hs
  have hn : n < T.next := by
    by_contra c; rw [f n (by omega)] at he; rw [he] at hs; simp at hs
  refine ⟨⟨m, n, hmn, ?_, ?_⟩, g.2 f⟩
  · rw [g.1 m hm]; exact hs
  · rw [g.1 m hm, g.1 n hn]; exact he

/-! ## Acts that keep the state -/
section Stay
variable {σ α β : Type} {Q : Type} {R : Q → Type}
theorem stay_bind {T : σ} {Post : Option β → σ → Prop} {p : Act σ R α} {f : α → Act σ R β}
    (hp : ALeaves (fun s => s = T) p (fun _ s => s = T)) (hf : ∀ a, ALeaves (fun s => s = T) (f a) Post)
    (hn : Post none T) : ALeaves (fun s => s = T) (p >>= f) Post :=
  ALeaves.bind hp (fun a => hf a) fun s h => h ▸ hn
theorem stay_up {T : σ} (p : Prog Q R α) : ALeaves (fun s => s = T) (up p) (fun _ s => s = T) :=
  ALeaves.up p fun _ _ h => h
theorem stay_need {T : σ} (o : Option α) : ALeaves (R := R) (fun s => s = T) (need o) (fun _ s => s = T) :=
  ALeaves.need o fun _ h => h
theorem stay_test {T : σ} (c : Prop) : ALeaves (R := R) (fun s => s = T) (test c) (fun _ s => s = T) :=
  ALeaves.need _ fun _ h => h
theorem stay_set {T t : σ} {Post : Option PUnit → σ → Prop} (h : Post (some ⟨⟩) t) :
    ALeaves (R := R) (fun s => s = T) (set t) Post := fun _ _ => h
theorem stay_pure {T : σ} {Post : Option α → σ → Prop} (a : α) (h : Post (some a) T) :
    ALeaves (R := R) (fun s => s = T) (pure a) Post := fun _ hs => hs ▸ h
theorem get_then {Pre : σ → Prop} {Post : Option α → σ → Prop} {f : σ → Act σ R α}
    (h : ∀ T, Pre T → ALeaves (fun s => s = T) (f T) Post) : ALeaves Pre (get >>= f) Post :=
  ALeaves.bind (Mid := fun a s => a = some s ∧ Pre s) (ALeaves.get fun s h => ⟨rfl, h⟩)
    (fun T s hs => by obtain ⟨e, hp⟩ := hs; have := Option.some_inj.1 e; subst this; exact h T hp T rfl)
    fun _ h => absurd h.1 (by simp)
end Stay

theorem stay_code {T : Table W} {α : Type} (p : Code α) :
    ALeaves (fun s => s = T) (code p : Act (Table W) (High W) α) (fun _ s => s = T) := stay_up _
theorem stay_map {T : Table W} {α β : Type} {p : Act (Table W) (High W) α} (f : α → β)
    (hp : ALeaves (fun s => s = T) p (fun _ s => s = T)) : ALeaves (fun s => s = T) (f <$> p) (fun _ s => s = T) := by
  rw [← bind_pure_comp]
  exact ALeaves.bind hp (fun a => ALeaves.pure _ fun _ h => h) fun _ h => h

/-! ## What a step does to the lives -/
/-- A later table with the same lives. -/
def Same (T T' : Table W) : Prop := T'.life = T.life ∧ T.next ≤ T'.next
theorem Same.trans {T T' T'' : Table W} (a : Same T T') (b : Same T' T'') : Same T T'' := ⟨b.1.trans a.1, a.2.trans b.2⟩
theorem Same.of {T T' : Table W} (hn : T'.next = T.next) (hl : T'.life = T.life) : Same T T' := ⟨hl, hn.ge⟩
theorem same_add (T : Table W) (v : Held) : Same T (T.add v) := ⟨rfl, Nat.le_succ _⟩
/-- Set, then return: the lives stay. -/
theorem keep_then {T T0 t : Table W} {β : Type} {b : β} (hT : Same T0 T) (g : Same T t) :
    ALeaves (fun s => s = T) (set t >>= fun _ => pure b : Act (Table W) (High W) β) fun _ s => Same T0 s :=
  ALeaves.bind (Mid := fun _ s => Same T0 s) (stay_set (hT.trans g)) (fun _ => ALeaves.pure _ fun _ h => h) fun _ h => h
def Move.isOffer : Move W → Bool | .offer _ => true | _ => false
def Move.isEnter : Move W → Bool | .enter .. => true | _ => false
section
variable (lh : Dig) (a : Rho × Mat) (pair : Pairing W) (sign : Seat W → Bytes → P (Option Bytes)) (d : Draw)
/-- Only Offer and Enter write a life. -/
theorem run_same (x : Move W) (h : x.isOffer ≠ true ∧ x.isEnter ≠ true) (T0 : Table W) :
    ALeaves (fun T => Same T0 T) (run lh a pair sign d x) (fun _ T => Same T0 T) := by
  cases x with
  | g x => exact ALeaves.up _ fun _ _ h => h
  | h y => exact ALeaves.up _ fun _ _ h => h
  | name i p => exact ALeaves.modify _ fun s hs => hs.trans (Same.of rfl rfl)
  | offer i => exact absurd rfl h.1
  | «open» i κ req τ =>
    refine get_then fun T hT => ?_
    refine stay_bind (stay_test _) (fun _ => ?_) hT
    split
    · refine stay_bind (stay_code _) (fun res => ?_) hT
      split
      · exact keep_then hT (by exact Same.of rfl rfl)
      · refine stay_bind (stay_test _) (fun _ => ?_) hT
        exact keep_then hT (by exact Same.of rfl rfl)
    · exact ALeaves.need _ fun s h => h ▸ hT
  | finish i κ req =>
    refine get_then fun T hT => ?_
    refine stay_bind (stay_test _) (fun _ => ?_) hT
    split
    · refine stay_bind (stay_code _) (fun res => ?_) hT
      split
      · exact keep_then hT (by exact Same.of rfl rfl)
      · refine stay_bind (stay_code _) (fun pk => ?_) hT
        exact keep_then hT (by exact Same.of rfl rfl)
    · exact ALeaves.need _ fun s h => h ▸ hT
  | enter i x ds e tag τ => exact absurd rfl h.2
  | give i κ req =>
    refine get_then fun T hT => ?_
    refine stay_bind (stay_test _) (fun _ => ?_) hT
    split
    · refine stay_bind (stay_code _) (fun r => ?_) hT
      exact keep_then hT (by exact Same.of rfl rfl)
    · exact ALeaves.need _ fun s h => h ▸ hT
  | take i κ req =>
    refine get_then fun T hT => ?_
    refine stay_bind (stay_test _) (fun _ => ?_) hT
    split
    · refine stay_bind (stay_code _) (fun r => ?_) hT
      exact keep_then hT (by exact Same.of rfl rfl)
    · exact ALeaves.need _ fun s h => h ▸ hT
  | commit i κ =>
    refine get_then fun T hT => ?_
    refine stay_bind (stay_test _) (fun _ => ?_) hT
    refine stay_bind ?_ (fun vr => ?_) hT
    · split
      · exact stay_map _ (stay_code _)
      · exact stay_map _ (stay_code _)
      · exact stay_need _
    · rcases vr with ⟨v, r⟩
      dsimp only
      split
      · exact keep_then hT (by exact Same.of rfl rfl)
      · exact keep_then hT (by exact (Same.of rfl rfl).trans (same_add _ _))
  | reveal i κ n req ctx M =>
    refine get_then fun T hT => ?_
    refine stay_bind (stay_test _) (fun _ => ?_) hT
    split
    · split
      · refine stay_bind (stay_code _) (fun res => ?_) hT
        split
        · exact keep_then hT (by exact Same.of rfl rfl)
        · exact keep_then hT (by exact Same.of rfl rfl)
      · exact ALeaves.need _ fun s h => h ▸ hT
    · exact ALeaves.need _ fun s h => h ▸ hT
  | answer i κ n ops =>
    refine get_then fun T hT => ?_
    refine stay_bind (stay_test _) (fun _ => ?_) hT
    split
    · split
      · split
        · refine stay_bind (stay_code _) (fun r => ?_) hT
          exact keep_then hT (by exact Same.of rfl rfl)
        · exact keep_then hT (by exact Same.of rfl rfl)
      · exact ALeaves.need _ fun s h => h ▸ hT
    · exact ALeaves.need _ fun s h => h ▸ hT
end

theorem leaves_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} (h : (x : Q) → Prog Q' R' (R x))
    {p : Prog Q R α} (hp : Leaves P p) : Leaves P (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact Flurry.leaves_bind' (Flurry.leaves_true' (h x)) fun v _ => ih v (hp v)
theorem enter_nu (g : Group) (K : ℕ → Tag) (i : ℕ) (x : Head) (ds : List Dig) (e : Option (Vec 5 Fq)) (tag : Tag)
    (τ : Nilas.Terms) (nu : Dig) : Leaves (fun r => ∀ y, r = .ok y → y.2 = nu) (enter g K i x ds e tag τ nu) := by
  have no (a : Abort) : Leaves (fun r => ∀ y, r = .ok y → y.2 = nu) (pure (.error a) : Code (Except Abort (Key × Dig))) :=
    fun _ h => by cases h
  unfold enter
  by_cases h1 : i ∉ x.D
  · rw [if_pos h1]; exact no _
  by_cases h2 : x.terms ≠ τ
  · rw [if_neg h1, if_pos h2]; exact no _
  rw [if_neg h1, if_neg h2]
  cases e with
  | none => exact no _
  | some e =>
    refine Flurry.leaves_bind' (Flurry.leaves_true' _) fun _ _ => Flurry.leaves_bind' (Flurry.leaves_true' _) fun _ _ =>
      Flurry.leaves_bind' (Flurry.leaves_true' _) fun v _ => ?_
    by_cases h3 : v ≠ tag
    · rw [if_pos h3]; exact no _
    · rw [if_neg h3]; exact Flurry.leaves_bind' (Flurry.leaves_true' _) fun _ _ _ h => by cases h; rfl
theorem offer_cm (f : Tables) (g : Group) (K : ℕ → Tag) (i : ℕ) (s : Pair) (op : Seed) :
    ∀ r ∈ (fixed f (offer g K i s op)).support, r.1.cm = (f (.share g.h i op)).1 := by
  unfold offer G
  rw [Flurry.fx_bind, Flurry.fx_call, PMF.pure_bind]
  exact Flurry.fx_leaves f (Flurry.leaves_bind' (Flurry.leaves_true' _) fun _ _ => rfl)
theorem fixed_coded {α : Type} (f : Tables) (o : GameTables W) (p : Code α) (T : Table W) :
    fixed (both f o) ((code p : Act (Table W) (High W) α).run T) = (fixed f p).map fun a => (some a, T) := by
  rw [code, Flurry.up_run, Flurry.fx_map, fixed_via_of (both f o) _ f fun _ => rfl]

/-- The life that a step may write on the draw d. -/
def newLife (f : Tables) (lh : Dig) (d : Draw) : Move W → Option (ℕ × Dig)
  | .offer i => some (num i, (f (.share lh (num i) d.2.1)).1)
  | .enter i .. => some (num i, d.2.2)
  | _ => none
/-- The table after one new life. -/
def Born (T : Table W) (l : ℕ × Dig) (T' : Table W) : Prop :=
  T'.life = update T.life T.next (some l) ∧ T'.next = T.next + 1
theorem run_life (lh : Dig) (a : Rho × Mat) (pair : Pairing W) (sign : Seat W → Bytes → P (Option Bytes)) (d : Draw)
    (f : Tables) (o : GameTables W) (x : Move W) (T : Table W) :
    ∀ r ∈ (fixed (both f o) ((run lh a pair sign d x).run T)).support,
      Same T r.2 ∨ ∃ l ∈ newLife f lh d x, Born T l r.2 := by
  by_cases h : x.isOffer ≠ true ∧ x.isEnter ≠ true
  · exact fun r hr => .inl (Flurry.ALeaves.fixed (run_same lh a pair sign d x h T) _ T (Same.of rfl rfl) r hr)
  cases x with
  | offer i =>
    intro r hr
    by_cases hi : i ∉ W.C
    · simp only [run, Flurry.act_run_bind, Flurry.get_run, Flurry.test_run, pure_bind, if_pos hi] at hr
      rw [Flurry.fx_bind, fixed_coded, PMF.bind_map] at hr
      obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      have e := offer_cm f _ _ _ _ _ y hy
      obtain rfl : r = (some y.2, T.born (.offer y.1) (num i, y.1.cm)) := (PMF.mem_support_pure_iff _ _).1 hr
      exact .inr ⟨_, rfl, by rw [← e]; exact ⟨rfl, rfl⟩⟩
    · simp only [run, Flurry.act_run_bind, Flurry.get_run, Flurry.test_run, pure_bind, if_neg hi] at hr
      obtain rfl : r = (none, T) := (PMF.mem_support_pure_iff _ _).1 hr
      exact .inl (Same.of rfl rfl)
  | enter i x ds e tag τ =>
    refine Flurry.ALeaves.fixed (Pre := fun s => s = T)
      (Post := fun _ s => Same T s ∨ ∃ l ∈ newLife f lh d (.enter i x ds e tag τ), Born T l s) ?_ _ T rfl
    refine get_then fun T' hT => ?_
    subst hT
    refine stay_bind (stay_test _) (fun _ => ?_) (.inl (Same.of rfl rfl))
    refine ALeaves.bind (Mid := fun v s => s = T' ∧ ∀ r ∈ v, ∀ y, r = Except.ok y → y.2 = d.2.2) ?_ (fun res s hs => ?_)
      fun s hs => hs.1 ▸ .inl (Same.of rfl rfl)
    · rintro s rfl
      exact Flurry.leaves_bind' (leaves_via _ (enter_nu _ _ _ _ _ _ _ _ _)) fun v hv => ⟨rfl, by rintro _ ⟨⟩; exact hv⟩
    · obtain ⟨rfl, hv⟩ := hs
      rcases res with e | ⟨k, nu⟩
      · exact .inl (Same.of rfl rfl)
      · obtain rfl : nu = d.2.2 := hv _ rfl _ rfl
        exact .inr ⟨_, rfl, rfl, rfl⟩
  | _ => exact absurd ⟨Bool.false_ne_true, Bool.false_ne_true⟩ h

theorem Same.grows {T T' : Table W} (h : Same T T') : Grows T T' :=
  ⟨fun n _ => by rw [h.1], fun f n hn => by rw [h.1]; exact f n (h.2.trans hn)⟩
theorem Born.grows {T T' : Table W} {l : ℕ × Dig} (h : Born T l T') : Grows T T' :=
  ⟨fun n hn => by rw [h.1, update_of_ne hn.ne], fun f n hn => by
    rw [h.2] at hn; rw [h.1, update_of_ne (by omega)]; exact f n (by omega)⟩
theorem host_grows (lh : Dig) (a : Rho × Mat) (pair : Pairing W) (sign : Seat W → Bytes → P (Option Bytes))
    (f : Tables) (o : GameTables W) (x : Move W) (T : Table W) :
    ∀ r ∈ (fixed (both f o) (host lh a pair sign x T)).support, Grows T r.2 := by
  intro r hr
  unfold host at hr
  split at hr <;>
  · rw [fixed_bindM] at hr
    obtain ⟨d, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (run_life lh a pair sign d f o x T r hr).elim Same.grows fun ⟨_, _, b⟩ => b.grows

end Flurry.Model.Bridge
