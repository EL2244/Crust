import Ml87.Nilas.Proof.UHandsOffHost
-- A copy of `Nilas.Proof.UHandsOffGrow` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D, moves off run `u`: what the box keeps

A move off run `u` leaves run `u`'s commitments in the box, and only adds to what the box knows and noted. A pad that becomes
known for a noted digest under a label of `away` loses the box, unless one was known already. -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ}

/-- Commitments that may be deferred are under labels outside `away`; the others hold their secrets and their pads are
known. -/
def MadeOff (away : Label → Prop) (b : Box P U) : Prop := ∀ h x d body p f, b.made h = some ⟨x, d, body, p, f⟩ →
  ¬ away x ∨ ∃ w, p = PMF.pure w ∧ ⟨x, d, body - f w⟩ ∈ b.known
/-- What the box keeps from `b` to `b'`, for the labels `away` and run `u`. -/
structure Grows (away : Label → Prop) (u : ℕ) (b b' : Box P U) : Prop where
  used : ∀ h ∈ b.used, h ∈ b'.used
  known : ∀ e ∈ b.known, e ∈ b'.known
  noted : ∀ e ∈ b.noted, e ∈ b'.noted
  lost : b.lost → b'.lost
  mine : ∀ h : Handle P U, h.1.val = u → b'.made h = b.made h
  fresh : ¬ b'.lost → ∀ (x : Label) d, away x → (x, d) ∈ b.noted → (∀ p, ⟨x, d, p⟩ ∉ b.known) →
    ∀ p, ⟨x, d, p⟩ ∉ b'.known
variable {away : Label → Prop} {u : ℕ}
theorem Grows.refl (b : Box P U) : Grows away u b b :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, id, fun _ _ => rfl, fun _ _ _ _ _ h => h⟩
theorem Grows.trans {b b' b'' : Box P U} (h : Grows away u b b') (h' : Grows away u b' b'') : Grows away u b b'' :=
  ⟨fun x m => h'.used x (h.used x m), fun x m => h'.known x (h.known x m), fun x m => h'.noted x (h.noted x m),
    fun l => h'.lost (h.lost l), fun k e => (h'.mine k e).trans (h.mine k e),
    fun nl x d pj nt nk => h'.fresh nl x d pj (h.noted _ nt) (h.fresh (fun l => nl (h'.lost l)) x d pj nt nk)⟩
/-- A call that the moves off run `u` make: a commitment or a showing under a handle of another run, deferred only under a
label outside `away`. -/
def CallOK (away : Label → Prop) (u : ℕ) (J : Set (Handle P U)) : BoxCall P U → Prop
  | .commit h x _ _ => h.1.val ≠ u ∧ (h ∈ J → ¬ away x)
  | .show h => h.1.val ≠ u
  | _ => True
theorem grows_lateHost (g : (z : Label × Seed ⊕ Label × Dig) → Veiled.Cell Seed Dig (Label.Pd P.b) z)
    (J : Set (Handle P U)) (c : BoxCall P U) (hc : CallOK away u J c) (b : Box P U) (hm : MadeOff away b) :
    ∀ y ∈ (fixed g (Veiled.lateHost J c b)).support, Grows away u b y.2 ∧ MadeOff away y.2 := by
  intro y hy
  cases c with
  | ask x n =>
    rw [Veiled.lateHost, fixed_map] at hy
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact ⟨.refl b, hm⟩
  | look x n =>
    rw [Veiled.lateHost, fixed_map] at hy
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact ⟨⟨fun _ h => h, fun _ h => h, fun _ h => h, fun l => .inl l, fun _ _ => rfl, fun _ _ _ _ _ h => h⟩, hm⟩
  | note x d =>
    rw [Veiled.lateHost] at hy
    have e : y = ((), { b with noted := (x, d) :: b.noted }) := (PMF.mem_support_pure_iff ..).1 hy
    subst e
    exact ⟨⟨fun _ h => h, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h, id, fun _ _ => rfl,
      fun _ _ _ _ _ h => h⟩, hm⟩
  | commit h x p f =>
    obtain ⟨hu, hj⟩ := hc
    simp only [Veiled.lateHost] at hy
    by_cases c1 : h ∈ b.used
    · rw [if_pos c1] at hy
      have e : y = (none, b) := (PMF.mem_support_pure_iff ..).1 hy
      subst e; exact ⟨.refl b, hm⟩
    · rw [if_neg c1] at hy
      have mine : ∀ (v : Option _) (k : Handle P U), k.1.val = u →
          @update _ _ (fun a b => Classical.propDecidable (a = b)) b.made h v k = b.made k := by
        intro v k e
        have ne : k ≠ h := fun c => hu (by rw [← c]; exact e)
        simp only [Function.update, ne, dif_neg, not_false_eq_true]
      by_cases c2 : h ∈ J
      · rw [if_pos c2] at hy
        simp only [fixed_bind, fixed_pure] at hy
        obtain ⟨v, -, hv⟩ := (PMF.mem_support_bind_iff ..).1 hy
        rw [PMF.mem_support_pure_iff] at hv
        subst hv
        refine ⟨⟨fun _ m => List.mem_cons_of_mem _ m, fun _ m => m, fun _ m => m, fun l => .inl l, fun k e => by dsimp only; exact mine _ k e,
          fun _ _ _ _ _ nk p' m => nk p' m⟩, fun k x' d' body p' f' e => ?_⟩
        by_cases ck : k = h
        · subst ck; simp only [Function.update, dif_pos] at e; cases e; exact .inl (hj c2)
        · simp only [Function.update, ck, dif_neg, not_false_eq_true] at e; exact hm k x' d' body p' f' e
      · rw [if_neg c2] at hy
        simp only [fixed_bind, fixed_pure] at hy
        obtain ⟨w, -, hw⟩ := (PMF.mem_support_bind_iff ..).1 hy
        obtain ⟨v, -, hv⟩ := (PMF.mem_support_bind_iff ..).1 hw
        rw [PMF.mem_support_pure_iff] at hv
        subst hv
        refine ⟨⟨fun _ m => List.mem_cons_of_mem _ m, fun _ m => List.mem_cons_of_mem _ m, fun _ m => m, fun l => .inl l,
          fun k e => by dsimp only; exact mine _ k e, fun nl x' d pj nt nk p' m => ?_⟩, fun k x' d' body p' f' e => ?_⟩
        · rcases List.mem_cons.1 m with m | m
          · cases m; exact nl (.inr nt)
          · exact nk p' m
        · by_cases ck : k = h
          · subst ck; simp only [Function.update, dif_pos] at e; cases e
            exact .inr ⟨w, rfl, by rw [add_sub_cancel_left]; exact List.mem_cons_self⟩
          · simp only [Function.update, ck, dif_neg, not_false_eq_true] at e
            rcases hm k x' d' body p' f' e with e' | ⟨w', ep, m⟩
            · exact .inl e'
            · exact .inr ⟨w', ep, List.mem_cons_of_mem _ m⟩
  | «show» h =>
    have hu : h.1.val ≠ u := hc
    simp only [Veiled.lateHost] at hy
    split at hy
    · rename_i x d body p f e
      simp only [fixed_bind, fixed_pure] at hy
      obtain ⟨w, -, hw⟩ := (PMF.mem_support_bind_iff ..).1 hy
      obtain ⟨n, -, hn⟩ := (PMF.mem_support_bind_iff ..).1 hw
      rw [PMF.mem_support_pure_iff] at hn
      subst hn
      refine ⟨⟨fun _ m => m, fun _ m => List.mem_cons_of_mem _ m, fun _ m => m, id,
        fun k ek => by
          have ne : k ≠ h := fun c => hu (by rw [← c]; exact ek)
          simp only [Function.update, ne, dif_neg, not_false_eq_true],
        fun nl x' d' pj nt nk p' m => ?_⟩,
        fun k x' d' body' p' f' e' => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · cases m
          rcases hm h x d body p f e with e1 | ⟨w', -, mk⟩
          · exact e1 pj
          · exact nk _ mk
        · exact nk p' m
      · by_cases ck : k = h
        · subst ck; simp only [Function.update, dif_pos] at e'; cases e'
        · simp only [Function.update, ck, dif_neg, not_false_eq_true] at e'
          rcases hm k x' d' body' p' f' e' with e1 | ⟨w', ep, mk⟩
          · exact .inl e1
          · exact .inr ⟨w', ep, List.mem_cons_of_mem _ mk⟩
    · have e : y = (none, b) := (PMF.mem_support_pure_iff ..).1 hy
      subst e; exact ⟨.refl b, hm⟩

/-- Every call of the box's code meets `CallOK`. -/
def CallsOK (away : Label → Prop) (u : ℕ) (J : Set (Handle P U)) {α : Type} : Steps.Boxed P I U α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, CallsOK away u J (k b)
  | .ask (.inl c) k => CallOK away u J c ∧ ∀ r, CallsOK away u J (k r)
  | .ask (.inr _) k => ∀ r, CallsOK away u J (k r)
theorem CallsOK.bind {J : Set (Handle P U)} {α β : Type} {p : Steps.Boxed P I U α} {f : α → Steps.Boxed P I U β}
    (hp : CallsOK away u J p) (hf : ∀ a, CallsOK away u J (f a)) : CallsOK away u J (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih =>
    rcases x with c | z
    · exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
    · exact fun r => ih r (hp r)
theorem CallsOK.map {J : Set (Handle P U)} {α β : Type} {p : Steps.Boxed P I U α} (f : α → β) (hp : CallsOK away u J p) :
    CallsOK away u J (f <$> p) := hp.bind fun _ => trivial
/-- **The box's code keeps what `Grows` says**, and commitments that may be deferred stay outside `away`. -/
theorem grows_leftAt (g : Table P I) (J : Set (Handle P U)) {α : Type} (p : Steps.Boxed P I U α) (hp : CallsOK away u J p)
    (b : Box P U) (hm : MadeOff away b) : ∀ y ∈ (leftAt g J p b).support, Grows away u b y.2 ∧ MadeOff away y.2 := by
  induction p generalizing b with
  | ret a =>
    intro y hy
    rw [show leftAt g J (.ret a) b = PMF.pure (a, b) from rfl, PMF.mem_support_pure_iff] at hy
    subst hy; exact ⟨.refl b, hm⟩
  | draw q k ih =>
    intro y hy
    obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 (show y ∈ (q.bind fun x => leftAt g J (k x) b).support from hy)
    exact ih x (hp x) b hm y hx
  | ask z k ih =>
    intro y hy
    rcases z with c | x
    · have e : leftAt g J (.ask (.inl c) k) b =
          (fixed (fun z => g (.inr z)) (Veiled.lateHost J c b)).bind fun r => leftAt g J (k r.1) r.2 := by
        show fixed _ (Hop.second (Veiled.lateHost J c b) >>= fun r => (k r.1).serve (Hop.under Point.Ans (Veiled.lateHost J)) r.2) = _
        rw [fixed_bind, fixed_second]
        rfl
      rw [e] at hy
      obtain ⟨r, hr, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      obtain ⟨g1, m1⟩ := grows_lateHost _ J c hp.1 b hm r hr
      obtain ⟨g2, m2⟩ := ih r.1 (hp.2 r.1) r.2 m1 y hy
      exact ⟨g1.trans g2, m2⟩
    · exact ih _ (hp _) b hm y hy
end Nilas.U.Hands
