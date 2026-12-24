import Gyre.Records.Quantum.Proof.ScrubTwin
import Gyre.Records.Quantum.Proof.ScrubLook
/-! # Honest code under two choices of the uniform link keys

The two runs read the masks and gifts of links at their own keys, and their tables hold equal values there. They stay alike until an
encapsulation outside the links gives the hidden key of one of them. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Scrub
open Common Gyre.Circuit Classical Finset Function Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start Path lawWith_serve_eq)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (Coupled.of_left)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β γ δ : Type}

theorem andThen {R : α → β → Prop} {R' : γ → δ → Prop} {q : PMF α} {q' : PMF β} {f : α → PMF γ} {f' : β → PMF δ} (c : Coupled R 1 0 q q')
    (c' : ∀ a b, R a b → Coupled R' 1 0 (f a) (f' b)) : Coupled R' 1 0 (q.bind f) (q'.bind f') :=
  (c.bind c').mono (fun _ _ => id) (by simp) (by simp)
theorem up_self {Z : Type} {V : Z → Type} {U : Tab V} {a v} : update U a v a = v := update_self ..
theorem up_ne {Z : Type} {V : Z → Type} {U : Tab V} {a b v} (h : b ≠ a) : update U a v b = U b := update_of_ne h ..
/-- The seeds with the uniform keys `u`. -/
def keyed (z : Seeds p.N π) (u : Tag π.seats → Slot π → Key) : Seeds p.N π := { z with uniform := u }
/-- An encapsulation outside the links gave a hidden key. -/
def Wrap (z : Seeds p.N π) (b : Book p.N π) : Prop := ∃ w ∈ b.wraps, secret z w.2.1 = some w.2.2
/-- Another slot opens a link to its hidden key. -/
def Opens (z : Seeds p.N π) : Prop := ∃ t a a', a' ≠ a ∧ secret z (z.link t a).1 = some (π.opens (z.kem a').2 (z.link t a).1)
/-- The list of encapsulations has grown by at most `n` entries. -/
def Grown (n : ℕ) (b b' : Book p.N π) : Prop := b.wraps ⊆ b'.wraps ∧ b'.wraps.length ≤ b.wraps.length + n
theorem Grown.refl (n) (b : Book p.N π) : Grown n b b := ⟨fun _ => id, Nat.le_add_right ..⟩
theorem Wrap.grow {z : Seeds p.N π} {b b' n} (h : Wrap z b) (g : Grown n b b') : Wrap z b' := let ⟨w, hw, e⟩ := h; ⟨w, g.1 hw, e⟩
section Grows
variable {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {m : Mem p π}
theorem call_grown (x) (u : (Book p.N π × Log p π) × Known p π) :
    ∀ r ∈ (under (ro law₂) (hostL z ν inlaid m) x u).support, Grown (isWrap x).toNat u.1.1 r.2.1.1 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases x with x | x <;> obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
  · exact (Path.holds (Inv := fun _ => True) (fun _ _ h => h.elim) (path_service z x _) trivial v hv).1
  · exact .refl ..
theorem code_keeps (c : Code p π α) (u : (Book p.N π × Log p π) × Known p π) {z₀ : Seeds p.N π} (h : Wrap z₀ u.1.1) :
    ∀ r ∈ (lawWith (under (ro law₂) (hostL z ν inlaid m)) c u).support, Wrap z₀ r.2.1.1 :=
  lawWith_inv (Inv := fun u : (Book p.N π × Log p π) × Known p π => Wrap z₀ u.1.1) (fun x u h r hr => h.grow (call_grown x u r hr)) c h
theorem inside_grown {c : Code p π α} {n : ℕ} (hc : c.Calls isWrap n) (l : Log p π) (U : Known p π) :
    ∀ r ∈ (lawWith (ro law₂) (inside z ν inlaid m (logged c l)) U).support, Grown n m.book r.1.2 := by
  intro r hr
  rw [lawWith_inside] at hr
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨k, h₁, h₂⟩ := lawWith_inv_calls (Inv := fun k (u : (Book p.N π × Log p π) × Known p π) =>
    m.book.wraps ⊆ u.1.1.wraps ∧ u.1.1.wraps.length + k ≤ m.book.wraps.length + n)
    (fun x u k hk h r hr => have g := call_grown x u r hr; ⟨fun _ k => g.1 (h.1 k), by have := g.2; have := h.2; omega⟩) hc.law ⟨fun _ => id, le_rfl⟩ w hw
  exact ⟨h₁, le_trans (Nat.le_add_right ..) h₂⟩
end Grows

/-- The place of a mask or a gift under a link key. -/
def Hid (a : Late.In (kinds p π) ⊕ Side p π) : Prop := ∃ y, a = PV y ∧ ¬ Keyless (.inr y)
variable (z z' : Seeds p.N π)
/-- The tables agree, where each run holds the masks and gifts of a link at its own hidden key. -/
structure Match (U U' : Known p π) : Prop where
  same : ∀ a, ¬ Hid a → U a = U' a
  mask : ∀ ct v v' sid i l κ, secret z ct = some v → secret z' ct = some v' →
    U (PV (.mask false v ct sid i l κ)) = U' (PV (.mask false v' ct sid i l κ))
  give : ∀ ct v v' sid V i j, secret z ct = some v → secret z' ct = some v' → U (PV (.give v ct sid V i j)) = U' (PV (.give v' ct sid V i j))
/-- Both keys are hidden keys of the ciphertext, or they are one key that is hidden in neither run. -/
def Mates (ct : π.kem.CT) (v v' : Key) : Prop :=
  secret z ct = some v ∧ secret z' ct = some v' ∨ v = v' ∧ secret z ct ≠ some v ∧ secret z' ct ≠ some v
variable {z z'} {U U' : Known p π}
theorem match_path {c : Tabs p π α} {post} (hc : Path (¬ Hid ·) (fun _ _ => True) post c) (h : Match z z' U U') :
    Coupled (fun r r' => r.1 = r'.1 ∧ post r.1 ∧ Match z z' r.2 r'.2) 1 0 (lawWith (ro law₂) c U) (lawWith (ro law₂) c U') := by
  refine Path.couples (Rel := Match z z') (fun a V V' ha hV => ?_) hc h
  cases e : V a with
  | some v =>
    rw [ro_some _ e, ro_some _ ((hV.same a ha).symm.trans e)]
    exact Coupled.pure ⟨rfl, trivial, hV⟩
  | none =>
    rw [ro_none _ e, ro_none _ ((hV.same a ha).symm.trans e)]
    refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro v _ rfl
    have ne (y : In p π) (hy : ¬ Keyless (.inr y)) : PV y ≠ a := fun e => ha ⟨y, e.symm, hy⟩
    refine ⟨rfl, trivial, fun b hb => ?_, fun ct v v' sid i l κ h h' => ?_, fun ct v v' sid W i j h h' => ?_⟩ <;> dsimp only
    · by_cases eb : b = a
      · subst eb; rw [up_self, up_self]
      · rw [up_ne eb, up_ne eb]; exact hV.same b hb
    · rw [up_ne (ne _ id), up_ne (ne _ id)]; exact hV.mask _ _ _ _ _ _ _ h h'
    · rw [up_ne (ne _ id), up_ne (ne _ id)]; exact hV.give _ _ _ _ _ _ _ h h'
theorem match_mask (h : Match z z' U U') {ct v v'} (hv : secret z ct = some v) (hv' : secret z' ct = some v') (sid i l κ) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Match z z' r.2 r'.2) 1 0 (lawWith (ro law₂) (priv (.mask false v ct sid i l κ)) U)
      (lawWith (ro law₂) (priv (.mask false v' ct sid i l κ)) U') := by
  have e' := h.mask ct v v' sid i l κ hv hv'
  unfold priv side
  rw [lawWith_call, lawWith_call]
  cases e : U (PV (.mask false v ct sid i l κ)) with
  | some w => rw [ro_some _ e, ro_some _ (e'.symm.trans e)]; exact Coupled.pure ⟨rfl, h⟩
  | none =>
    rw [ro_none _ e, ro_none _ (e'.symm.trans e)]
    refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro w _ rfl
    refine ⟨rfl, fun b hb => ?_, fun ct₂ v₂ v₂' sid₂ i₂ l₂ κ₂ h₂ h₂' => ?_, fun ct v v' sid W i j h₂ h₂' => ?_⟩ <;> dsimp only
    · rw [up_ne fun e => hb ⟨_, e, id⟩, up_ne fun e => hb ⟨_, e, id⟩]; exact h.same b hb
    · by_cases q : ct₂ = ct ∧ sid₂ = sid ∧ i₂ = i ∧ l₂ = l ∧ κ₂ = κ
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := q
        cases hv.symm.trans h₂; cases hv'.symm.trans h₂'
        rw [up_self, up_self]
      · rw [up_ne fun e => q (by cases e; simp), up_ne fun e => q (by cases e; simp)]; exact h.mask _ _ _ _ _ _ _ h₂ h₂'
    · rw [up_ne fun e => (by cases e), up_ne fun e => (by cases e)]; exact h.give _ _ _ _ _ _ _ h₂ h₂'
theorem match_give (h : Match z z' U U') {ct v v'} (hv : secret z ct = some v) (hv' : secret z' ct = some v') (sid V i j) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Match z z' r.2 r'.2) 1 0 (lawWith (ro law₂) (priv (.give v ct sid V i j)) U)
      (lawWith (ro law₂) (priv (.give v' ct sid V i j)) U') := by
  have e' := h.give ct v v' sid V i j hv hv'
  unfold priv side
  rw [lawWith_call, lawWith_call]
  cases e : U (PV (.give v ct sid V i j)) with
  | some w => rw [ro_some _ e, ro_some _ (e'.symm.trans e)]; exact Coupled.pure ⟨rfl, h⟩
  | none =>
    rw [ro_none _ e, ro_none _ (e'.symm.trans e)]
    refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro w _ rfl
    refine ⟨rfl, fun b hb => ?_, fun ct v v' sid i l κ h₂ h₂' => ?_, fun ct₂ v₂ v₂' sid₂ V₂ i₂ j₂ h₂ h₂' => ?_⟩ <;> dsimp only
    · rw [up_ne fun e => hb ⟨_, e, id⟩, up_ne fun e => hb ⟨_, e, id⟩]; exact h.same b hb
    · rw [up_ne fun e => (by cases e), up_ne fun e => (by cases e)]; exact h.mask _ _ _ _ _ _ _ h₂ h₂'
    · by_cases q : ct₂ = ct ∧ sid₂ = sid ∧ V₂ = V ∧ i₂ = i ∧ j₂ = j
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := q
        cases hv.symm.trans h₂; cases hv'.symm.trans h₂'
        rw [up_self, up_self]
      · rw [up_ne fun e => q (by cases e; simp), up_ne fun e => q (by cases e; simp)]; exact h.give _ _ _ _ _ _ _ h₂ h₂'
/-- A read that names no link key of honest code does not depend on the seeds, and touches no mask or gift of a link. -/
theorem look_open (ν : ℕ → Digest) {honest all : Prop} (inlaid : Prop) (m : Mem p π) {x : In p π} (h : Keyless (.inr x) ∨ ¬ (honest ∨ all)) :
    look z ν honest all inlaid m x = look z' ν honest all inlaid m x ∧
      Path (¬ Hid ·) (fun _ _ => True) (fun _ => True) (look z' ν honest all inlaid m x) := by
  refine ⟨?_, (look_priv z' ν honest all inlaid m x).mono (fun a ha ⟨y, e, hy⟩ => ?_) fun _ => id⟩
  · cases x
    case mask b _ _ _ _ _ _ =>
      have : ¬ ((honest ∨ all) ∧ b = false) := fun a => h.elim (fun k => by cases a.2; exact k) fun k => k a.1
      unfold look; dsimp only; rw [if_neg fun a => this ⟨a.1, a.2.1⟩, if_neg fun a => this ⟨a.1, a.2.1⟩]
    case give => unfold look; dsimp only; rw [if_neg fun a => h.elim id fun k => k a.1, if_neg fun a => h.elim id fun k => k a.1]
    all_goals rfl
  · have := ha y e
    cases y <;> first | exact hy trivial | exact h.elim (fun k => hy (this.2 ▸ k)) fun k => k this.1
/-- Under seeds whose links to different slots differ, the hidden key of a link is the key that its slot finds. -/
theorem secret_of (hz : Apart z) {a ct v} (h : uniformKey True z a ct = some v) : secret z ct = some v := by
  have src {a v} (h : uniformKey True z a ct = some v) : ∃ t, (z.link t a).1 = ct := by
    obtain ⟨t, ht, -⟩ := Option.map_eq_some_iff.1 h
    exact ⟨t, by simpa using List.find?_some ht⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ((List.findSome?_isSome_iff (f := (uniformKey True z · ct))).2 ⟨a, List.mem_finRange a, by rw [h]; rfl⟩)
  obtain ⟨b, -, hb⟩ := List.exists_of_findSome?_eq_some hw
  obtain ⟨t, ht⟩ := src h; obtain ⟨t', ht'⟩ := src hb
  cases hz.2 _ _ _ _ (ht.trans ht'.symm)
  exact hw.trans (hb.symm.trans h)
/-- A slot opens a ciphertext of no link of its own to a key that is not hidden. -/
theorem opens_ne (ho : ¬ Opens z) {a ct} (h : uniformKey True z a ct = none) : secret z ct ≠ some (π.opens (z.kem a).2 ct) := fun e => by
  obtain ⟨b, -, hb⟩ := List.exists_of_findSome?_eq_some e
  obtain ⟨t, ht, -⟩ := Option.map_eq_some_iff.1 hb
  obtain rfl : (z.link t b).1 = ct := by simpa using List.find?_some ht
  exact ho ⟨t, b, a, fun q => (by rw [q, hb] at h; cases h), e⟩
theorem mates_key (hz : Apart z) {u u'} (a ct) : uniformKey True (keyed z u) a ct = none ∧ uniformKey True (keyed z u') a ct = none ∧ (∀ t, (z.link t a).1 ≠ ct) ∨
    ∃ v v', uniformKey True (keyed z u) a ct = some v ∧ uniformKey True (keyed z u') a ct = some v' ∧
      secret (keyed z u) ct = some v ∧ secret (keyed z u') ct = some v' := by
  have e (u) : uniformKey True (keyed z u) a ct = ((List.finRange (π.seats * 2)).find? fun t => True ∧ (z.link t a).1 = ct).map (u · a) := by
    unfold uniformKey; congr 2; funext t; exact decide_eq_decide.2 Iff.rfl
  cases h : (List.finRange (π.seats * 2)).find? fun t => True ∧ (z.link t a).1 = ct with
  | none => exact .inl ⟨by rw [e, h]; rfl, by rw [e, h]; rfl, fun t => by simpa using List.find?_eq_none.1 h t (List.mem_finRange t)⟩
  | some t =>
    have this (u) : uniformKey True (keyed z u) a ct = some (u t a) := by rw [e, h]; rfl
    exact .inr ⟨_, _, this u, this u', secret_of (z := keyed z u) hz (this u), secret_of (z := keyed z u') hz (this u')⟩
theorem Twin.couples (hz : Apart z) {u u'} (hu : ¬ Opens (keyed z u)) (hu' : ¬ Opens (keyed z u')) (ν : ℕ → Digest) (inlaid : Prop) (m : Mem p π)
    {R : α → β → Prop} {n} {c : Code p π α} {c' : Code p π β} (h : Twin (Mates (keyed z u) (keyed z u')) R n c c') (s : Book p.N π × Log p π)
    (hU : Match (keyed z u) (keyed z u') U U') :
    Coupled (fun r r' => (R r.1 r'.1 ∧ r.2.1 = r'.2.1 ∧ Match (keyed z u) (keyed z u') r.2.2 r'.2.2) ∨
        Wrap (keyed z u') r.2.1.1 ∨ Wrap (keyed z u) r'.2.1.1) 1 0
      (lawWith (under (ro law₂) (hostL (keyed z u) ν inlaid m)) c (s, U)) (lawWith (under (ro law₂) (hostL (keyed z u') ν inlaid m)) c' (s, U')) := by
  have now {z : Seeds p.N π} {x s U v s'} (e : hostL z ν inlaid m x s = pure (v, s')) :
      under (ro law₂) (hostL z ν inlaid m) x (s, U) = PMF.pure (v, s', U) := by unfold under; rw [e, lawWith_pure, PMF.pure_map]
  induction h generalizing s U U' with
  | ret h => exact Coupled.pure (.inl ⟨h, rfl, hU⟩)
  | draw q _ _ _ ih => exact andThen (Coupled.refl q) fun a _ e => e ▸ ih a s hU
  | plain x _ _ h _ ih =>
    have e : hostL (keyed z u) ν inlaid m x s = hostL (keyed z u') ν inlaid m x s ∧
        Path (¬ Hid ·) (fun _ _ => True) (fun _ => True) (hostL (keyed z u') ν inlaid m x s) := by
      rcases x with x | x
      · exact ⟨by cases x <;> first | rfl | exact h.elim, ((path_service _ x _).mono (fun _ => False.elim) fun _ => id).map fun _ _ => trivial⟩
      · have := look_open (z := keyed z u) (z' := keyed z u') ν (honest := True) (all := False) inlaid m (.inl h)
        exact ⟨by unfold hostL; dsimp only; rw [this.1], this.2.map fun _ _ => trivial⟩
    refine andThen (R := fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ Match (keyed z u) (keyed z u') r.2.2 r'.2.2) ?_
      fun ⟨v, s, V⟩ ⟨_, _, V'⟩ ⟨e₁, e₂, k⟩ => by cases e₁; cases e₂; exact ih v s k
    unfold under; rw [e.1]
    exact Coupled.map ((match_path e.2 hU).mono (fun r r' k => ⟨congrArg (·.1) k.1, congrArg (·.2) k.1, k.2.2⟩) le_rfl le_rfl)
  | link t a _ _ _ ih =>
    rw [lawWith, lawWith, now rfl, now rfl, PMF.pure_bind, PMF.pure_bind]
    rcases mates_key hz (u := u) (u' := u') a (z.link t a).1 with ⟨-, -, h⟩ | ⟨v, v', h₁, h₂, h₃⟩
    · exact (h t rfl).elim
    · exact ih _ _ (.inr ⟨_, v, v', congrArg (fun k => some (_, Option.getD k _)) h₁, congrArg (fun k => some (_, Option.getD k _)) h₂, .inl h₃⟩) s hU
  | wrap a ek _ _ _ ih =>
    have e : Path (¬ Hid ·) (fun _ _ => True) (fun r => r.1 = none ∨ ∃ w ∈ r.2.1.wraps, r.1 = some w.2)
        (hostL (keyed z u') ν inlaid m (.inl (.wrap a ek)) s) := by
      unfold hostL service serveWith; dsimp only
      split
      · exact .inl rfl
      split
      · next y hy => exact .inr ⟨y, List.mem_of_find?_eq_some hy, rfl⟩
      · exact ((Path.closed _).map (post := fun r => r.1 = none ∨ ∃ w ∈ r.2.wraps, r.1 = some w.2) fun _ _ =>
          .inr ⟨_, List.mem_cons_self, rfl⟩).map fun _ => id
    refine andThen (R := fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ (r.1 = none ∨ ∃ w ∈ r.2.1.1.wraps, r.1 = some w.2) ∧ Match (keyed z u) (keyed z u') r.2.2 r'.2.2)
      (Coupled.map ((match_path e hU).mono (fun r r' k => ⟨congrArg (·.1) k.1, congrArg (·.2) k.1, k.2⟩) le_rfl le_rfl))
      fun ⟨v, s, V⟩ ⟨_, _, V'⟩ ⟨e₁, e₂, hv, k⟩ => ?_
    cases e₁; cases e₂
    by_cases w' : Wrap (keyed z u') s.1
    · exact Coupled.of_left _ fun r hr _ => .inr (.inl (code_keeps _ _ w' r hr))
    by_cases w : Wrap (keyed z u) s.1
    · exact Coupled.of_forall _ fun r hr _ => .inr (.inr (code_keeps _ _ w r hr))
    refine ih v v (hv.imp (fun e => ⟨e, e⟩) fun ⟨y, hy, e⟩ => ⟨_, _, _, e, e, .inr ⟨rfl, fun q => w ⟨y, hy, q⟩, fun q => w' ⟨y, hy, q⟩⟩⟩) s k
  | decaps a ct _ _ _ ih =>
    have e (u) : hostL (keyed z u) ν inlaid m (.inl (.decaps a ct)) s =
        pure ((uniformKey True (keyed z u) a ct).getD (π.opens (z.kem a).2 ct), s) := by
      unfold hostL service serveWith; dsimp only; cases uniformKey True (keyed z u) a ct <;> rfl
    rw [lawWith, lawWith, now (e u), now (e u'), PMF.pure_bind, PMF.pure_bind]
    rcases mates_key hz (u := u) (u' := u') a ct with ⟨h₁, h₂, -⟩ | ⟨v, v', h₁, h₂, h₃⟩ <;> rw [h₁, h₂]
    exacts [ih _ _ (.inr ⟨rfl, opens_ne hu h₁, opens_ne hu' h₂⟩) s hU, ih _ _ (.inl h₃) s hU]
  | mask v v' ct sid i l κ _ _ h _ ih =>
    refine andThen (R := fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ Match (keyed z u) (keyed z u') r.2.2 r'.2.2) ?_
      fun ⟨v, s, V⟩ ⟨_, _, V'⟩ ⟨e₁, e₂, k⟩ => by cases e₁; cases e₂; exact ih v s k
    unfold under hostL look; dsimp only
    rw [lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp]
    rcases h with h | ⟨rfl, h, h'⟩
    · rw [if_pos ⟨.inl trivial, rfl, h.1⟩, if_pos ⟨.inl trivial, rfl, h.2⟩]
      exact Coupled.map ((match_mask hU h.1 h.2 _ _ _ _).mono (fun r r' k => ⟨k.1, rfl, k.2⟩) le_rfl le_rfl)
    · rw [if_neg fun a => h a.2.2, if_neg fun a => h' a.2.2]
      exact Coupled.map ((match_path ((pub_priv (.mask false v ct sid i l κ)).mono (fun a k ⟨y, e, _⟩ => k y e) fun _ => id) hU).mono
        (fun r r' k => ⟨k.1, rfl, k.2.2⟩) le_rfl le_rfl)
  | give v v' ct sid V i j _ _ h _ ih =>
    refine andThen (R := fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ Match (keyed z u) (keyed z u') r.2.2 r'.2.2) ?_
      fun ⟨v, s, V⟩ ⟨_, _, V'⟩ ⟨e₁, e₂, k⟩ => by cases e₁; cases e₂; exact ih v s k
    unfold under hostL look; dsimp only
    rw [lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp]
    rcases h with h | ⟨rfl, h, h'⟩
    · rw [if_pos ⟨.inl trivial, h.1⟩, if_pos ⟨.inl trivial, h.2⟩, lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp]
      exact Coupled.map ((match_give hU h.1 h.2 _ _ _ _).mono (fun r r' k => ⟨by dsimp only [comp]; rw [k.1], rfl, k.2⟩) le_rfl le_rfl)
    · rw [if_neg fun a => h a.2, if_neg fun a => h' a.2]
      exact Coupled.map ((match_path ((pub_priv (.give v ct sid V i j)).mono (fun a k ⟨y, e, _⟩ => k y e) fun _ => id) hU).mono
        (fun r r' k => ⟨k.1, rfl, k.2.2⟩) le_rfl le_rfl)
end Gyre.Records.Typed.Lifted.Scrub
