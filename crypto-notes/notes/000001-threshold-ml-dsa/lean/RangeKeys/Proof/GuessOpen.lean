import RangeKeys.Proof.GuessRel
import RangeKeys.Proof.Through
import ShortLived.Proof.Ledger
/-! # Spares, openings and responses under the two hosts -/
noncomputable section
namespace RangeKeys
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {α β : Type} {g : Cells G} {a : Rho × Mat} {τ κ : Fin G.U} {E : Fin G.f ↪ Party G} {n : ℕ}
  {s : State G} {u : Shown G} {T T' : Vecs G} {st : Signs G} {π : Plan G} {w : Option ℕ} {e : Label G} {l : Party G}

/-! ## Code on free lots -/
def Gentle (τ : Fin G.U) (s : State G) (p : Sim G α) : Prop :=
  ∀ u, Only (Calm (Free τ s)) (p u) ∧ Leaves (fun r => Shows τ s u r.2) (p u)
theorem Shows.refl : Shows τ s u u := ⟨fun _ _ => id, fun _ => .inl⟩
theorem Shows.trans {u' u''} (h : Shows τ s u u') (h' : Shows τ s u' u'') : Shows τ s u u'' :=
  ⟨fun e y x => h'.1 e y (h.1 e y x), fun e x => (h'.2 e x).elim (h.2 e) .inr⟩
theorem gentle_pure (x : α) : Gentle τ s (pure x : Sim G α) := fun _ => ⟨trivial, .refl⟩
theorem gentle_bind {p : Sim G α} {f : α → Sim G β} (h : Gentle τ s p) (h' : ∀ x, Gentle τ s (f x)) : Gentle τ s (p >>= f) :=
  fun u => ⟨only_seq (h u).1 fun r => (h' r.1 r.2).1,
    RangeKeys.leaves_bind (h u).2 fun r x => leaves_mono (h' r.1 r.2).2 fun _ => x.trans⟩
theorem gentle_map {p : Sim G α} (f : α → β) (h : Gentle τ s p) : Gentle τ s (f <$> p) :=
  gentle_bind (f := fun x => pure (f x)) h fun _ => gentle_pure _
theorem gentle_get : Gentle τ s (get : Sim G (Shown G)) := fun _ => ⟨trivial, .refl⟩
theorem gentle_own {z : Own G} (h : Calm (Free τ s) (.inr z)) : Gentle τ s (own z) := fun _ => ⟨⟨h, fun _ => trivial⟩, fun _ => .refl⟩
theorem gentle_ite {c : Prop} [Decidable c] {p p' : Sim G α} (h : c → Gentle τ s p) (h' : ¬ c → Gentle τ s p') :
    Gentle τ s (if c then p else p') := by split; exacts [h ‹_›, h' ‹_›]
theorem gentle_each {m : ℕ} {f : Fin m → Sim G α} (h : ∀ i, Gentle τ s (f i)) : Gentle τ s (each m f) := by
  induction m with
  | zero => exact gentle_pure _
  | succ m ih => exact gentle_bind (h 0) fun _ => gentle_bind (ih fun i => h i.succ) fun _ => gentle_pure _
theorem display_eq (e : Label G) (c : Sim G (Cover G)) (u : Shown G) : display e c u = if u e = none then
    c u >>= fun r => own (.sealed e) r.2 >>= fun o => (fun op => ((), update o.2 e (some (op, o.1.2 - r.1)))) <$> sample (unif Op)
    else pure ((), u) := by
  show (if u e = none then _ else _ : Sim G Unit) u = _
  split <;> rfl
theorem reveal_eq (A : Mat) (e : Label G) (u : Shown G) : reveal A e u = if u e = none then
    own (.vec e) u >>= fun x => own (.sealed e) x.2 >>= fun o =>
      (fun op => ((), update o.2 e (some (op, o.1.2 - content A e.2.2 x.1)))) <$> sample (unif Op) else pure ((), u) := by
  rw [reveal, display_eq]; split <;> rfl
theorem reveal_leaves (A : Mat) (e : Label G) (u : Shown G) :
    Leaves (fun r => r.2 = u ∧ u e ≠ none ∨ u e = none ∧ ∃ y, r.2 = update u e (some y)) (reveal A e u) := by
  rw [reveal_eq]; split
  · exact fun _ _ _ => .inr ⟨‹_›, _, rfl⟩
  · exact .inl ⟨rfl, ‹_›⟩
theorem gentle_reveal (A : Mat) (f : Free τ s e) (h : e.2.1 ∉ G.C) : Gentle τ s (reveal A e) := fun u => by
  refine ⟨?_, leaves_mono (reveal_leaves A e u) ?_⟩
  · rw [reveal_eq]; split
    · exact ⟨f, fun _ => ⟨trivial, fun _ _ => trivial⟩⟩
    · trivial
  · rintro r (⟨x, -⟩ | ⟨x, y, z⟩)
    · exact x ▸ .refl
    · rw [z]; refine ⟨update_stays x y, fun e' c => ?_⟩
      by_cases c' : e' = e
      · exact .inr (c' ▸ ⟨f, h⟩)
      · exact .inl (by rwa [update_of_ne c'] at c)
theorem gentle_opShare (e : Label G) : Gentle τ s (opShare E e l) :=
  gentle_bind (gentle_own trivial) fun _ => gentle_bind gentle_get fun _ => gentle_pure _
theorem gentle_vecShare (f : Free τ s e) : Gentle τ s (vecShare E e l) :=
  gentle_bind (gentle_own trivial) fun _ => gentle_bind (gentle_own f) fun _ => gentle_pure _
theorem gentle_spare (τ') (f : Free τ s e) (h : e.2.1 ∉ G.C) : Gentle τ s (simulated E a.2 τ' (.spare e l)) :=
  gentle_bind (gentle_reveal _ f h) fun _ => gentle_bind (gentle_opShare e) fun _ => gentle_bind (gentle_vecShare f) fun _ =>
    gentle_bind (gentle_own f) fun _ => gentle_bind gentle_get fun _ => gentle_pure _
/-- The places other than the first hold free lots. -/
def Aside (τ : Fin G.U) (s : State G) (κ : Fin G.U) (π : Plan G) (w : Option ℕ) : Prop :=
  ∀ i, i ≠ π.first w → Free τ s (κ, π.place w i)
theorem aside_of (x : s.HoldsPlan κ l π) (y : π.Uses w) : Aside τ s κ π w := fun i hi => by
  by_cases c : κ = τ
  · subst c; exact .inr (.inr ⟨π, w, i, ⟨l, x⟩, y, rfl, hi⟩)
  · exact .inl c
theorem gentle_side (h : Aside τ s κ π w) : Gentle τ s (side E κ π w l) :=
  gentle_bind (gentle_each fun i => gentle_ite (fun _ => gentle_pure _) fun c => gentle_vecShare (h i fun x => c (.inr x)))
    fun _ => gentle_pure _
/-- Shows the honest lots at the places other than the first. -/
def others (A : Mat) (κ : Fin G.U) (π : Plan G) (w : Option ℕ) : Sim G Unit :=
  discard <| each G.D fun i => if (π.place w i).1 ∈ G.C ∨ i = π.first w then pure () else reveal A (κ, π.place w i)
theorem gentle_others (A : Mat) (h : Aside τ s κ π w) : Gentle τ s (others A κ π w) :=
  gentle_map (fun _ => ()) (gentle_each fun i => gentle_ite (fun _ => gentle_pure _) fun c =>
    gentle_reveal A (h i fun x => c (.inr x)) fun x => c (.inl x))
theorem each_shows {m : ℕ} {f : Fin m → Sim G α} {P : Fin m → Shown G → Prop} (mono : ∀ i u u', Stays u u' → P i u → P i u')
    (h : ∀ i u, Leaves (fun r => Stays u r.2 ∧ P i r.2) (f i u)) (u) :
    Leaves (fun r => Stays u r.2 ∧ ∀ i, P i r.2) (each m f u) := by
  induction m generalizing u with
  | zero => exact ⟨fun _ _ => id, fun i => i.elim0⟩
  | succ m ih =>
    exact RangeKeys.leaves_bind (h 0 u) fun r x => RangeKeys.leaves_bind
      (ih (fun i => mono i.succ) (fun i => h i.succ) r.2) fun r' y =>
        ⟨fun e v c => y.1 e v (x.1 e v c), Fin.cases (mono 0 _ _ y.1 x.2) y.2⟩
def Mostly (u : Shown G) (κ : Fin G.U) (π : Plan G) (w : Option ℕ) : Prop :=
  ∀ i, (π.place w i).1 ∉ G.C → i ≠ π.first w → u (κ, π.place w i) ≠ none
theorem others_mostly (A : Mat) (u) : Leaves (fun r => Mostly r.2 κ π w) (others A κ π w u) := by
  refine RangeKeys.leaves_bind (each_shows (P := fun i u => (π.place w i).1 ∉ G.C → i ≠ π.first w → u (κ, π.place w i) ≠ none)
    (fun i u u' k x y z => k.ne (x y z)) (fun i u => ?_) u) fun r x => x.2
  split
  · rename_i c; exact ⟨fun _ _ => id, fun x y => (c.elim x y).elim⟩
  · refine leaves_mono (reveal_leaves A _ u) ?_
    rintro r (⟨x, y⟩ | ⟨x, y, z⟩)
    · rw [x]; exact ⟨fun _ _ => id, fun _ _ => y⟩
    · rw [z]; exact ⟨update_stays x y, fun _ _ => by simp⟩
/-- Equal results, and related states. -/
abbrev Both (g : Cells G) (a : Rho × Mat) (τ : Fin G.U) (s : State G) (p p' : Sim G α) (u : Shown G)
    (T : Vecs G) (st : Signs G) (T' : Vecs G) : Prop :=
  Coupled (fun r r' => r.1 = r'.1 ∧ Rel g a τ s r.1.2 r.2 r'.2.1 r'.2.2) 1 0
    (lawWith (evL g) (p u) T) (lawWith (evR g a) (p' u) (st, T'))
theorem Gentle.both (hG : G.Fit E n) {p : Sim G α} (hp : Gentle τ s p) (h : Rel g a τ s u T st T') : Both g a τ s p p u T st T' :=
  coupled_weaken (coupled_support (same_code g a (hp u).1 st (h.agree_free hG)) (lawWith_leaves (hp u).2 T))
    fun _ _ x => ⟨x.1.1, x.1.2.1 ▸ h.free hG x.2 x.1.2.2⟩
theorem Both.seq {P : α × Shown G → Prop} {p p' : Sim G α} {f f' : α → Sim G β} (c : Both g a τ s p p' u T st T')
    (hp : Leaves P (p u)) (c' : ∀ x u T st T', P (x, u) → Rel g a τ s u T st T' → Both g a τ s (f x) (f' x) u T st T') :
    Both g a τ s (p >>= f) (p' >>= f') u T st T' := by
  show Coupled _ _ _ (lawWith _ (p u >>= fun r => f r.1 r.2) T) (lawWith _ (p' u >>= fun r => f' r.1 r.2) _)
  rw [lawWith_seq, lawWith_seq]
  refine coupled_seq (coupled_support c (lawWith_leaves hp T)) fun x y r => ?_
  rw [← r.1.1]; exact c' _ _ _ _ _ r.2 r.1.2

/-! ## The plant -/
def restSum (g : Cells G) (τ : Fin G.U) (u : Shown G) (π : Plan G) (w : Option ℕ) : Cover G :=
  ∑ i, if i = π.first w then 0 else padAt g τ u π w i
theorem law_each {σ : Type} {h : (y : LowCall G) → σ → PMF (LowAns G y × σ)} {m : ℕ} {p : Fin m → Sim G α} {v : Fin m → α} {s : σ}
    (hp : ∀ i (β : Type) (f : α × Shown G → Lower G β), lawWith h (p i u >>= f) s = lawWith h (f (v i, u)) s)
    (f : (Fin m → α) × Shown G → Lower G β) : lawWith h (each m p u >>= f) s = lawWith h (f (v, u)) s := by
  induction m generalizing β with
  | zero => rw [Subsingleton.elim v Fin.elim0]; rfl
  | succ m ih =>
    show lawWith h ((p 0 u >>= fun r => each m (fun i => p i.succ) r.2 >>= fun r' => pure (Fin.cons r.1 r'.1, r'.2)) >>= f) s = _
    rw [LawfulMonad.bind_assoc, hp, LawfulMonad.bind_assoc, ih fun i => hp i.succ, pure_bind]
    exact congrArg (fun v => lawWith h (f (v, u)) s) (Fin.cons_self_tail v)
theorem law_rest (f : Cover G × Shown G → Lower G β) (σ) :
    lawWith (evR g a) (rest τ π w u >>= f) σ = lawWith (evR g a) (f (restSum g τ u π w, u)) σ := by
  refine (congrArg (lawWith (evR g a) · σ) (LawfulMonad.bind_assoc ..)).trans
    ((law_each (v := fun i => if i = π.first w then 0 else padAt g τ u π w i) (fun i β f => ?_) _).trans rfl)
  unfold padAt; split
  · rfl
  · split
    · exact law_own g (fun _ _ x => evR_still g a x _) (z := .pad _ _) trivial f u σ
    · rfl
theorem total_plant (hπ : π.Ok) (hf : (π.place w (π.first w)).1 ∉ G.C) (op c) :
    total g τ (update u (target τ π w) (some (op, c))) π w = c + restSum g τ u π w := by
  rw [total, restSum, ← add_sum_erase _ _ (mem_univ (π.first w)), ← add_sum_erase _ _ (mem_univ (π.first w)), if_pos rfl, zero_add]
  congr 1
  · simp [padAt, hf, target]
  · refine sum_congr rfl fun i hi => ?_
    have hi := ne_of_mem_erase hi
    have : (τ, π.place w i) ≠ target τ π w := fun x => hi (Plan.dealer_inj hπ w (congrArg (·.2.1) x))
    rw [if_neg hi, padAt, padAt, update_of_ne this]
theorem full_plant (m : Mostly u τ π w) (y) : Full τ (update u (target τ π w) (some y)) π w := fun i hi => by
  by_cases c : (τ, π.place w i) = target τ π w
  · rw [c]; simp
  · rw [update_of_ne c]; exact m i hi fun x => c (x ▸ rfl)
theorem law_vec_none (hT : T e = none) (f : Pair × Shown G → Lower G β) : lawWith (evL g) (own (.vec e) u >>= f) T =
    (lotLaw e.2.2).bind fun x => lawWith (evL g) (f (x, u)) (update T e (some x)) := by
  show (evL g (.inr (.vec e)) T).bind _ = _
  rw [evL_own, cells_vec, vecDraw, hT]; exact PMF.bind_map ..
theorem law_vec_some {x} (hT : T e = some x) (f : Pair × Shown G → Lower G β) :
    lawWith (evL g) (own (.vec e) u >>= f) T = lawWith (evL g) (f (x, u)) T := by
  show (evL g (.inr (.vec e)) T).bind _ = _
  rw [evL_own, cells_vec, vecDraw, hT]; exact PMF.pure_bind ..
theorem law_signer (m : ToSigner G) (f : m.Reply × Shown G → Lower G β) : lawWith (evR g a) (signer m u >>= f) (st, T') =
    (fixed (gH g) (late a m st)).bind fun r => lawWith (evR g a) (f (r.1, u)) (r.2, T') := by
  show (evR g a (.inl m) (st, T')).bind _ = _
  rw [evR_signer]; exact PMF.bind_map ..
theorem rotP_zero (x : Pair) : rotP 0 x = x := by simp [rotP, rot_zero]
/-- After the content is known, both sides read the body, draw the opening and show the lot. -/
theorem show_both {c : Cover G} {U U' st'} (h : ∀ op, Rel g a τ s (update u e (some (op, (g (.inr (.sealed e))).2 - c))) U st' U') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel g a τ s r.1.2 r.2 r'.2.1 r'.2.2) 1 0
      (lawWith (evL g) (own (.sealed e) u >>= fun o => (fun op => ((), update o.2 e (some (op, o.1.2 - c)))) <$> sample (unif Op)) U)
      (lawWith (evR g a) (own (.sealed e) u >>= fun o => (fun op => ((), update o.2 e (some (op, o.1.2 - c)))) <$> sample (unif Op))
        (st', U')) := by
  rw [law_own g (fun _ _ x => evL_still g x _) (z := .sealed e) trivial, law_own g (fun _ _ x => evR_still g a x _) (z := .sealed e) trivial]
  exact coupled_same _ fun op => Coupled.pure ⟨rfl, h op⟩
theorem plant_both (hG : G.Fit E n) (h : Rel g a τ s u T st T') {w : Option (ℕ × Request G)} (x : s.HoldsPlan τ l π)
    (y : ∀ v ∈ w, s.HoldsRequest τ l π v.1 v.2) (m : Mostly u τ π (w.map (·.1))) :
    Both g a τ s (reveal a.2 (target τ π (w.map (·.1)))) (display (target τ π (w.map (·.1))) (planted a.2 τ π w)) u T st T' := by
  have hh : Held τ s π := ⟨l, x⟩
  have ok := (h.inv.plan_ok x.1).2.1
  unfold Both
  rw [reveal_eq, display_eq]
  split
  swap; · exact Coupled.pure ⟨rfl, h⟩
  rename_i z
  rcases w with _ | ⟨v, r⟩
  · simp only [Option.map_none] at m z ⊢
    have hf := hh.first_honest hG h.inv (uses_none π)
    have kind : (target τ π none).2.2.val < G.ks := ((hh.layout hG h.inv (uses_none π)).2 _).2.2.1.2 rfl
    have no : st.t = none := by
      by_contra c; obtain ⟨π', x', z'⟩ := h.keyed c; exact z' (hh.unique hG x' ▸ z)
    rw [law_vec_none (h.unread hG hh (uses_none π) z)]
    show Coupled _ _ _ _ (lawWith _ ((own (.sealed (target τ π none)) u >>= fun o => rest τ π none o.2 >>= fun k =>
      signer (.key 0 (π.sum - (o.1.2 + k.1).1)) k.2 >>= fun t =>
        pure ((t.1.getD 0 - (π.sum - (o.1.2 + k.1).1), (0 : Pad G.b)), t.2)) >>= _) _)
    rw [LawfulMonad.bind_assoc, law_own g (fun _ _ x => evR_still g a x _) (z := .sealed _) trivial, LawfulMonad.bind_assoc,
      law_rest, LawfulMonad.bind_assoc, law_signer]
    simp only [late, lateStep, no, if_true, lotLaw, kind, Hop.fixed_bind, pure_bind]
    rw [show fixed (gH g) (sample G.signer.share) = G.share from PMF.bind_pure _, PMF.bind_bind]
    refine coupled_same _ fun k => ?_
    simp only [step, Hop.fixed_pure, PMF.pure_bind, rotP_zero, Option.getD_some, add_sub_cancel_right, content, kind, if_true]
    refine show_both fun op => ?_
    have := h.plant_key hG hh z (op, (g (.inr (.sealed (target τ π none)))).2 - (image a.2 k, 0)) k rfl (full_plant m _)
    rw [total_plant ok hf] at this
    convert this using 3
    simp only [Prod.fst_add, Prod.fst_sub]; abel
  · replace y : s.HoldsRequest τ l π v r := y _ rfl
    simp only [Option.map_some] at m z ⊢
    have hv := (h.inv.req_plan x.1 (v := v) (by simp [y.2.1])).2
    have hu := uses_some.2 hv
    have hf := hh.first_honest hG h.inv hu
    have kind : ¬ (target τ π (some v)).2.2.val < G.ks := fun c => by simpa using ((hh.layout hG h.inv hu).2 _).2.2.1.1 c
    have no : st.sessions v = none := by
      by_contra c; obtain ⟨π', x', -, z'⟩ := h.slotted v c; exact z' (hh.unique hG x' ▸ z)
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 ((h.inv.proc τ l).req v (by simp [y.2.1])).1
    have cap : v < G.signer.cap := hv.trans_le (min_le_left _ _)
    rw [law_vec_none (h.unread hG hh hu z)]
    show Coupled _ _ _ _ (lawWith _ ((own (.sealed (target τ π (some v))) u >>= fun o => rest τ π (some v) o.2 >>= fun k =>
      signer (.open v r.msg 0 (a.2, r.sum - (o.1.2 + k.1).2)) k.2 >>= fun t =>
        pure (((0 : Vec 6 Fq), t.1.getD 0), t.2)) >>= _) _)
    rw [LawfulMonad.bind_assoc, law_own g (fun _ _ x => evR_still g a x _) (z := .sealed _) trivial, LawfulMonad.bind_assoc,
      law_rest, LawfulMonad.bind_assoc, law_signer]
    simp only [late, lateStep, step, h.t l t ht, no, cap, if_true, lotLaw, kind, if_false, Hop.fixed_bind,
      pure_bind]
    rw [show fixed (gH g) (sample G.signer.nonce) = G.nonce from PMF.bind_pure _, PMF.bind_bind]
    refine coupled_same _ fun k => ?_
    rw [show fixed (gH g) (digest call (PK.of a t) r.msg) = .pure r.mu from by rw [h.mu l v r t y.2.1 ht]; rfl, PMF.pure_bind]
    simp only [challengeOf, Hop.fixed_bind, show ∀ x, fixed (gH g) (call x : P Out) = .pure (gH g x) from fun _ => rfl,
      Hop.fixed_pure, PMF.pure_bind, rotP_zero, Option.getD_some, content, kind, if_false]
    refine show_both fun op => ?_
    have := h.plant_slot hG y z (op, (g (.inr (.sealed (target τ π (some v))))).2 - (0, enc G.b (image a.2 k))) k rfl
      (full_plant m _)
    rw [total_plant ok hf] at this
    convert this using 6
    · exact (h.t l t ht).symm
    · simp only [chal, Prod.snd_add, Prod.snd_sub]; congr 8; abel
end RangeKeys
