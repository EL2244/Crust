import Gyre.Async.Links.Witness.CarrySpec
import Adaptive.Records.Proof.LinkTop
import Quantum.Witness.GroverMat
/-! # The courier on records and on lasting links -/
open Classical Common Function Adaptive.Records Adaptive.Records.Net Adaptive.Records.Link
open Adaptive.Tables (Box)
open Quantum hiding mean mean_map mean_bind mean_const serve_map mean_mul mean_mono
open scoped ENNReal
noncomputable section
namespace Gyre.Async.Links.Witness
variable {G I α K T β γ : Type} {RG : G → Type} {N : Net G RG I α} [Fintype T] [Nonempty T] {E : Env G RG}

/-- Each slot holds the message with the number of its context alone, and nothing has clashed. -/
def Clean (u : N.Tally ℕ) : Prop := u.2 = 0 ∧ ∀ k, ∀ j ∈ u.1 k, j = k.ctx
theorem Clean.book {u : N.Tally ℕ} (h : Clean u) (k : N.Slot ℕ) (c : Prop) [Decidable c] : Clean (if c then u else book u k k.ctx) := by
  split
  · exact h
  unfold Net.book
  split
  · exact h
  next n =>
    have e : u.1 k = [] := List.eq_nil_iff_forall_not_mem.2 fun j m => n (h.2 k j m ▸ m)
    refine ⟨by simp [h.1, e], fun k' j m => ?_⟩
    by_cases q : k' = k
    · subst q
      simpa [e] using m
    · exact h.2 k' j (by simpa [q] using m)
theorem le_cell {X Z τ : Type} {RX : X → Type} {V : Z → Type} {g : (x : X) → τ → PMF (RX x × τ)} {ν : (z : Z) → PMF (V z)}
    {Y : Tab V} {e : τ} {z : Z} {F} {c : ℝ≥0∞}
    (h : ∀ v Y', Y' z = some v → (∀ z' v', Y z' = some v' → Y' z' = some v') → c ≤ F v Y' e) : c ≤ ev g ν (cell z) Y e F := by
  rcases n : Y z with _ | v
  · rw [ev_none n]
    refine le_mean _ fun v _ => h v _ (Adaptive.Records.put_self ..) fun z' v' k => ?_
    rw [Adaptive.Records.put_ne (by rintro rfl; simp [n] at k), k]
  · rw [ev_some n]; exact h v Y n fun _ _ => id
theorem mul_le_mean {p : PMF β} {P : β → Prop} {ρ : ℝ} {c : ℝ≥0∞} {F} (hρ : ρ ≤ Textbook.pr p P) (h : ∀ a, P a → c ≤ F a) :
    .ofReal ρ * c ≤ mean p F := by
  have : ENNReal.ofReal ρ ≤ mean p fun a => ind (P a) := by
    rw [mean_ind]; exact ENNReal.ofReal_le_of_le_toReal hρ
  refine (mul_le_mul_left this c).trans ((mean_mul_const ..).symm.le.trans (mean_mono _ fun a _ => ?_))
  by_cases k : P a
  · rw [ind_pos k, one_mul]; exact h a k
  · simp [ind_neg k]
theorem at_pick {σ : N.St} {i : ℕ} {a b hd x} (h : (N.out σ)[i]? = some (a, b, ⟨hd, x⟩)) :
    (pick fun x => (N.out σ)[i]? = some (a, b, ⟨hd, x⟩)) = some x :=
  pick_eq h fun b e => by simpa using (e.symm.trans h)
theorem heads_at {σ : N.St} {i : ℕ} : (N.shown σ).heads[i]? = (N.out σ)[i]?.map fun y => (y.1, y.2.1, y.2.2.1) := List.getElem?_map

/-! ## Records -/
section
variable {σ : N.St} {u : N.Tally ℕ} {C : Tab (Cell.Val (N := N) (S := ℕ) (T := T))} {e : E.σ}
theorem ev_pub (x : N.Pub) (Φ) : ev E.answer Cell.law (records (T := T) (.pub x) (σ, u)) C e Φ =
    mean (lawWith E.answer (N.pub x σ) e) fun r => Φ (r.1.1, r.1.2, u) C r.2 := by
  simp only [records, ev_map, ev_left]
theorem post_le (hu : Clean u) {p i} {F : Option N.View → N.St → E.σ → ℝ≥0∞} {Φ}
    (H : ∀ r σ' u' C' e', Clean u' → F r σ' e' ≤ Φ (r, σ', u') C' e') :
    mean (lawWith E.answer (framesOn (fun _ _ => True) (.arrive p i) σ) e) (fun r => F r.1.1 r.1.2 r.2) ≤
      ev E.answer Cell.law ((post p i).serve records (σ, u)) C e Φ := by
  rw [post, serve_seq, serve_call, ev_bind, ev_pub, Net.pub, mean_lawWith_pure, framesOn, if_pos fun _ _ => trivial, frames]
  dsimp only
  rw [heads_at]
  rcases hy : (N.out σ)[i]? with _ | ⟨a, b, hd, x⟩
  · exact (mean_lawWith_pure ..).trans_le ((H _ _ _ _ _ hu).trans_eq (ev_pure ..).symm)
  simp only [Option.map_some, Option.elim, serve_seq, serve_call, ev_bind, records, at_pick hy, ev_map, sealBy, ev_pure]
  refine le_cell fun t C₁ h₁ _ => le_cell fun d C₂ h₂ k => ?_
  have cl := hu.book ⟨a, b, i, hd⟩ (Slot.Bare ⟨a, b, i, hd⟩ (N.fell σ))
  split
  · simp only [openBy, ev_bind, ev_pure]
    rw [ev_some h₂, add_sub_cancel_right, ev_some (k _ _ h₁), if_pos rfl]
    simp only [ev_map, ev_left, mean_lawWith_map]
    exact mean_mono _ fun r _ => H _ _ _ _ _ cl
  · exact (mean_lawWith_pure ..).trans_le ((H _ _ _ _ _ cl).trans_eq (ev_pure ..).symm)
theorem poster_le (B : Prog N.Ideal (Ideal.Reply N) β) (fin : β → N.St → E.σ → ℝ≥0∞) (hu : Clean u) :
    mean (lawWith E.answer (B.serve (framesOn fun _ _ => True) σ) e) (fun r => fin r.1.1 r.1.2 r.2) ≤
      ev E.answer Cell.law ((B.via (posted (T := T))).serve records (σ, u)) C e fun y _ e => fin y.1 y.2.1 e * ind (y.2.2.2 ≤ 0) := by
  induction B using Prog.induction_do generalizing σ u C e with
  | hp a => exact (mean_lawWith_pure ..).trans_le (le_of_eq (by rw [via_pure, serve_pure, ev_pure, ind_pos hu.1.le, mul_one]))
  | hs β l k ih =>
    simp only [via_bind, via_sample, serve_seq, serve_sample, ev_bind, ev_map, ev_sample, mean_lawWith_seq, mean_lawWith_map,
      mean_lawWith_sample]
    exact mean_mono _ fun b _ => ih b hu
  | hc x k ih =>
    simp only [via_bind, via_call, serve_seq, serve_call, ev_bind, mean_lawWith_seq]
    rcases x with x | ⟨p, i⟩ | ⟨i, j⟩
    · rw [posted, serve_call, ev_pub]
      exact mean_mono _ fun r _ => ih _ hu
    · exact post_le hu (F := fun r σ' e' => mean (lawWith E.answer ((k r).serve (framesOn fun _ _ => True) σ') e')
        fun r => fin r.1.1 r.1.2 r.2) fun r σ' u' C' e' h => ih r h
    · rw [posted, framesOn, serve_pure, ev_pure, mean_lawWith_pure]
      exact ih _ hu
end
theorem recordsDeliver : RecordsDeliver := by
  intro G I α T RG N _ _ E B
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [Env.law_true, real_run, pr_aside]
  refine mean_mono _ fun e _ => ?_
  simp only [idealOn, ev_bind, ev_map, ev_left, mean_lawWith_seq]
  refine mean_mono _ fun y _ => (poster_le (T := T) (u := (fun _ => [], 0)) (C := fun _ => none) (B y.1.1)
    (fun a σ e => mean (lawWith E.answer (N.win a σ) e) fun r => ind r.1) ⟨rfl, by simp⟩).trans (ev_mono _ fun a _ e => ?_)
  simp only [ind_and, mean_mul_const, le_refl]

/-! ## Lasting links -/
variable {Λ : Link N K ℕ T}
abbrev Spot (Λ : Link N K ℕ T) := (Fin 1 → K) × Λ.CT × N.Cell ℕ T
abbrev Spots (Λ : Link N K ℕ T) := Tab fun _ : Spot Λ => Λ.Y
def beside (Λ : Link N K ℕ T) (E : Env G RG) : (x : Λ.Side) → Λ.Γ.Book Λ.n × E.σ → PMF (Side.Reply Λ x × Λ.Γ.Book Λ.n × E.σ) :=
  (Λ.Γ.beside Λ.n False E).answer
def pointed (Λ : Link N K ℕ T) : (c : Λ.box.Call Λ.Side) → Λ.box.State →
    Prog (Λ.Side ⊕ Spot Λ) (Two (Side.Reply Λ) fun _ => Λ.Y) (c.Reply Λ.box (Side.Reply Λ) × Λ.box.State) :=
  Box.host Box.State.point (fun b c s => .ret (Box.decaps b c s)) fun y => call (Sum.inl y)
/-- The mean of F at the end of q in the game on real links. -/
def evP (E : Env G RG) (q : Λ.Code β) (m : Λ.box.State) (Y : Spots Λ) (u : Λ.Γ.Book Λ.n × E.σ)
    (F : β → Λ.box.State → Spots Λ → Λ.Γ.Book Λ.n × E.σ → ℝ≥0∞) : ℝ≥0∞ :=
  ev (beside Λ E) (fun _ => unif Λ.Y) (q.serve (pointed Λ) m) Y u fun r => F r.1 r.2
variable {m : Λ.box.State} {Y : Spots Λ} {b : Λ.Γ.Book Λ.n} {e : E.σ} {w : Λ.Γ.Book Λ.n × E.σ}
theorem evP_pure (a : β) (F) : evP E (pure a) m Y w F = F a m Y w := ev_pure ..
theorem evP_bind (q : Λ.Code β) (f : β → Λ.Code γ) (F) :
    evP E (q >>= f) m Y w F = evP E q m Y w fun a m Y w => evP E (f a) m Y w F := by simp only [evP, serve_seq, ev_bind]
theorem evP_map (q : Λ.Code β) (f : β → γ) (F) : evP E (f <$> q) m Y w F = evP E q m Y w fun a => F (f a) := by
  simp only [evP, serve_map, ev_map]
theorem evP_sample (p : PMF β) (F) : evP E (sample p) m Y w F = mean p fun a => F a m Y w := by
  simp only [evP, serve_sample, ev_map, ev_sample]
theorem evP_other (x : Λ.Side) (F) : evP E (call (Box.Call.other x)) m Y w F = mean (beside Λ E x w) fun r => F r.1 m Y r.2 := by
  simp only [evP, serve_call, pointed, Box.host, ev_map]; exact ev_up x _
theorem evP_machine (p : Prog G RG β) (F) :
    evP E (machine p) m Y (b, e) F = mean (lawWith E.answer p e) fun r => F r.1 m Y (b, r.2) := by
  induction p using Prog.induction_do generalizing e with
  | hp a => rw [mean_lawWith_pure]; exact evP_pure ..
  | hs β l k ih => simp only [machine, via_bind, via_sample, evP_bind, evP_sample, mean_lawWith_sample_seq] at *; simp only [ih]
  | hc x k ih =>
    simp only [machine, via_bind, via_call, evP_bind, mean_lawWith_call_seq] at *
    exact (evP_other (.inl x) _).trans ((mean_map ..).trans (mean_congr _ fun r _ => ih r.1))
theorem evP_sig (x : Λ.Γ.Call Λ.n) (F) : evP E (keys (aux (.sig x))) m Y (b, e) F =
    mean (lawWith E.answer (Scheme.serve False x b) e) fun r => F r.1.1 m Y (r.1.2, r.2) := by
  simp only [keys, aux, via_call]
  exact (evP_other (.inr x) _).trans (mean_map ..)
theorem evP_keys (F) : evP E (keys (aux (.sig .keys))) m Y (b, e) F = F (fun j => (b.key j).1) m Y (b, e) :=
  (evP_sig .keys F).trans (mean_lawWith_pure ..)
theorem evP_sign (j t F) : evP E (keys (aux (.sig (.sign j t)))) m Y (b, e) F =
    mean (Λ.Γ.sign (b.key j).2 t) fun s => F s m Y ({ b with signed := (j, t) :: b.signed }, e) :=
  (evP_sig (.sign j t) F).trans ((mean_lawWith_map ..).trans (mean_lawWith_sample ..))
theorem keys_bind (p : Setting Λ β) (f : β → Setting Λ γ) : keys (p >>= f) = keys p >>= fun a => keys (f a) := via_bind ..
theorem keys_map (p : Setting Λ β) (f : β → γ) : keys (f <$> p) = f <$> keys p := via_map ..
theorem evP_vouched {fell j t s} (h : Λ.Γ.checks (b.key j).1 (Λ.text t) s) (F) :
    evP E (keys (vouched fell j t s)) m Y (b, e) F = F True m Y (b, e) := by
  unfold vouched; split
  · exact evP_pure ..
  · exact (evP_sig (.check ..) F).trans ((mean_lawWith_pure ..).trans (by simp [h]))
theorem evP_read {p : Λ.box.Place} {ct z} (al : m.Allows (fun _ => p) (ct, z)) (F) : evP E (Link.read p ct z) m Y w F =
    ev (beside Λ E) (fun _ => unif Λ.Y) (cell (fun _ => m.value p, ct, z)) Y w fun y => F (Λ.cut z y) m := by
  simp only [Link.read, evP, serve_map, serve_call, pointed, Box.host, if_pos al, ev_map]
  exact (ev_bind (cell _) (fun y => pure (some y, m)) _).trans (by simp only [ev_pure, Option.getD_some]; rfl)
variable {σ : N.St} {u : N.Tally ℕ} {pub : Λ.box.Public}
theorem evP_pub (x : N.Pub) (Φ) : evP E (code pub (.pub x) (σ, u)) m Y (b, e) Φ =
    mean (lawWith E.answer (N.pub x σ) e) fun r => Φ (r.1.1, r.1.2, u) m Y (b, r.2) := by
  simp only [code, evP_map, evP_machine]
/-- The end that took v gets the ciphertext of the pair x and the place pl. -/
def Gets (E : Env G RG) (m : Λ.box.State) (b : Λ.Γ.Book Λ.n) (x : Λ.E) (v : Λ.Setup) (pl : Λ.box.Place) : Prop :=
  (pl = .sent x ∨ pl = .got x) ∧ ∀ fell Y (e : E.σ) F, evP E (keys (accept fell m.pub x v)) m Y (b, e) F = F (some (m.pub.2 x, pl)) m Y (b, e)
theorem gets_high {x c s} (h : Λ.Γ.checks (b.key (Λ.lo x)).1 (Λ.text (.card x (m.pub.1 x))) s) :
    Gets E m b x (.inl (m.pub.1 x, c), s) (.sent x) := ⟨.inl rfl, fun _ _ _ _ => by
  simp only [accept, keys_bind, evP_bind, evP_vouched h, not_true, if_false, if_true]; exact evP_pure ..⟩
theorem gets_low {x s} (h : Λ.Γ.checks (b.key (Λ.hi x)).1 (Λ.text (.capsule x (m.pub.1 x) (m.pub.2 x))) s) :
    Gets E m b x (.inr (m.pub.2 x), s) (.got x) := ⟨.inr rfl, fun _ _ _ _ => by
  simp only [accept, keys_bind, evP_bind, evP_vouched h, not_true, if_false, if_true]; exact evP_pure ..⟩
theorem record_le (hu : Clean u) {p i a d hd y x v v' pl pl'} (hy : (N.out σ)[i]? = some (a, d, ⟨hd, y⟩))
    (j : Λ.Joins x ⟨a, d, i, hd⟩) (g : Gets E m b x v pl) (g' : Gets E m b x v' pl') (same : m.value pl' = m.value pl)
    (ends : (a = v.mine x ∧ d = v.peer x) ∧ d = v'.mine x ∧ a = v'.peer x) {F : Option N.View → N.St → E.σ → ℝ≥0∞} {Φ}
    (H : ∀ r σ' u' Y' e', Clean u' → F r σ' e' ≤ Φ (r, σ', u') m Y' (b, e')) :
    mean (lawWith E.answer (N.frames (.arrive p i) σ) e) (fun r => F r.1.1 r.1.2 r.2) ≤
      evP E ((call (Link.Call.seal x v i ⟨a, d, i, hd⟩) >>= fun w => w.elim (pure none) fun w =>
        call (Link.Call.open x v' p ⟨a, d, i, hd⟩ w.1 w.2)).serve (code m.pub) (σ, u)) m Y (b, e) Φ := by
  have al {q} (h : q = .sent x ∨ q = .got x) (z : N.Cell ℕ T) (k : z.slot = ⟨a, d, i, hd⟩) : m.Allows (fun _ => q) (m.pub.2 x, z) := by
    rintro _ x' h'
    obtain rfl : x = x' := by rcases h with rfl | rfl <;> rcases h' with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl
    exact ⟨rfl, k ▸ j⟩
  have cl := hu.book ⟨a, d, i, hd⟩ (Slot.Bare ⟨a, d, i, hd⟩ (N.fell σ))
  simp only [serve_seq, serve_call, evP_bind, code, if_pos ends.1, g.2, at_pick hy, evP_map, sealBy, evP_pure, Option.elim_some]
  simp only [frames, hy]
  rw [evP_read (al g.1 _ rfl)]
  refine le_cell fun t Y₁ h₁ _ => ?_
  rw [evP_read (al g.1 _ rfl)]
  refine le_cell fun s Y₂ h₂ k => ?_
  by_cases o : N.owner σ p = some d
  · rw [if_pos o, if_pos ⟨ends.2.1, ends.2.2, o⟩]
    simp only [evP_bind, g'.2, Option.elim_some, openBy, evP_pure]
    rw [evP_read (al g'.1 _ rfl), same, ev_some h₂, add_sub_cancel_right, evP_read (al g'.1 _ rfl), same, ev_some (k _ _ h₁), if_pos rfl]
    simp only [Option.elim_some, evP_map, evP_machine, mean_lawWith_map]
    exact mean_mono _ fun r _ => H _ _ _ _ _ cl
  · rw [if_neg o, if_neg fun n => o n.2.2]
    exact (mean_lawWith_pure ..).trans_le ((H _ _ _ _ _ cl).trans_eq (evP_pure ..).symm)
variable {ρ : ℝ}
/-- The set-up works in the state m, under the keys of b. -/
def Ready (ρ : ℝ) (m : Λ.box.State) (b : Λ.Γ.Book Λ.n) : Prop := ∀ e, m.value (.got e) = m.value (.sent e) ∧
  ρ ≤ passing Λ b (Λ.lo e) (.card e (m.pub.1 e)) ∧ ρ ≤ passing Λ b (Λ.hi e) (.capsule e (m.pub.1 e) (m.pub.2 e))
theorem card_le (W : Ready ρ m b) (x) {c : ℝ≥0∞} {Φ} (h : ∀ s b', b'.key = b.key →
    Λ.Γ.checks (b.key (Λ.lo x)).1 (Λ.text (.card x (m.pub.1 x))) s → c ≤ Φ (some s, σ, u) m Y (b', e)) :
    .ofReal ρ * c ≤ evP E (code m.pub (.admin (.card x)) (σ, u)) m Y (b, e) Φ := by
  rw [code, admin, evP_map]
  refine le_trans (mul_le_mean (W x).2.1 ?_) (evP_sign ..).ge
  rintro _ ⟨s, rfl, hs⟩
  exact h s _ rfl hs
theorem wrap_le (W : Ready ρ m b) {x v s} (hs : Λ.Γ.checks (b.key (Λ.lo x)).1 (Λ.text (.card x (m.pub.1 x))) s) {c : ℝ≥0∞} {Φ}
    (h : ∀ s' b', b'.key = b.key → Λ.Γ.checks (b.key (Λ.hi x)).1 (Λ.text (.capsule x (m.pub.1 x) (m.pub.2 x))) s' →
      c ≤ Φ (some (m.pub.2 x, some s'), σ, u) m Y (b', e)) :
    .ofReal ρ * c ≤ evP E (code m.pub (.admin (.wrap x (m.pub.1 x) v s)) (σ, u)) m Y (b, e) Φ := by
  rw [code, admin, evP_map, keys_bind, evP_bind, (gets_high hs).2, Option.elim_some, keys_map, evP_map]
  refine le_trans (mul_le_mean (W x).2.2 ?_) (evP_sign ..).ge
  rintro _ ⟨s, rfl, hs⟩
  exact h s _ rfl hs
theorem Ready.same (W : Ready ρ m b) {b' : Λ.Γ.Book Λ.n} (h : b'.key = b.key) : Ready ρ m b' := fun x => by
  simpa only [passing, h] using W x
theorem deliver_le (h1 : ρ ≤ 1) (hu : Clean u) (W : Ready ρ m b) {p i} {F : Option N.View → N.St → E.σ → ℝ≥0∞} {Φ}
    (H : ∀ r σ' u' Y' b' e', Clean u' → Ready ρ m b' → F r σ' e' ≤ Φ (r, σ', u') m Y' (b', e')) :
    .ofReal ρ * (.ofReal ρ * mean (lawWith E.answer (framesOn (Paired Λ) (.arrive p i) σ) e) fun r => F r.1.1 r.1.2 r.2) ≤
      evP E ((deliver Λ m.pub p i).serve (code m.pub) (σ, u)) m Y (b, e) Φ := by
  have drop (c : ℝ≥0∞) : .ofReal ρ * (.ofReal ρ * c) ≤ c := by
    have : ENNReal.ofReal ρ ≤ 1 := ENNReal.ofReal_le_one.2 h1
    exact (mul_le_of_le_one_left' this).trans (mul_le_of_le_one_left' this)
  rw [deliver, serve_seq, serve_call, evP_bind, evP_pub, Net.pub, mean_lawWith_pure, framesOn]
  dsimp only
  rw [heads_at]
  rcases hy : (N.out σ)[i]? with _ | ⟨a, d, hd, y⟩
  · rw [if_pos (by simp), frames, hy]
    exact (drop _).trans ((mean_lawWith_pure ..).trans_le ((H _ _ _ _ _ _ hu W).trans_eq (evP_pure ..).symm))
  simp only [Option.map_some, Option.elim_some]
  rcases hx : pick (Λ.Joins · (⟨a, d, i, hd⟩ : N.Slot ℕ)) with _ | x
  · rw [if_neg fun n => let ⟨x, j⟩ := n _ rfl; pick_none hx x j]
    exact (drop _).trans ((mean_lawWith_pure ..).trans_le ((H _ _ _ _ _ _ hu W).trans_eq (evP_pure ..).symm))
  have j := pick_some hx
  rw [if_pos (by rintro _ ⟨⟩; exact ⟨x, j⟩), Option.elim_some, serve_seq, serve_call, evP_bind]
  refine card_le W x fun s b₁ k₁ hs => ?_
  dsimp only
  rw [Option.elim_some, serve_seq, serve_call, evP_bind]
  rw [← k₁] at hs
  refine wrap_le (W.same k₁) hs fun s' b₂ k₂ hs' => ?_
  dsimp only
  rw [← k₂] at hs hs'
  have W₂ := (W.same k₁).same k₂
  rw [Option.bind_some, Option.elim_some]
  by_cases down : a = Λ.who (Λ.hi x) ∧ d = Λ.who (Λ.lo x)
  · rw [if_pos down, if_pos down]
    exact record_le hu hy j (gets_high hs) (gets_low hs') (W x).1 ⟨down, down.2, down.1⟩ fun _ _ _ _ _ c => H _ _ _ _ _ _ c W₂
  · rw [if_neg down, if_neg down]
    have up := (Sym2.eq_iff.1 j).resolve_right down
    exact record_le hu hy j (gets_low hs') (gets_high hs) (W x).1.symm ⟨up, up.2, up.1⟩ fun _ _ _ _ _ c => H _ _ _ _ _ _ c W₂
theorem courier_le (h1 : ρ ≤ 1) (B : Prog N.Ideal (Ideal.Reply N) β) (fin : β → N.St → E.σ → ℝ≥0∞) {n} (hB : Law.Calls arrivals B n)
    (hu : Clean u) (W : Ready ρ m b) :
    .ofReal ρ ^ (2 * n) * mean (lawWith E.answer (B.serve (framesOn (Paired Λ)) σ) e) (fun r => fin r.1.1 r.1.2 r.2) ≤
      evP E ((B.via (delivered Λ m.pub)).serve (code m.pub) (σ, u)) m Y (b, e) fun y _ _ w => fin y.1 y.2.1 w.2 * ind (y.2.2.2 ≤ 0) := by
  induction B using Prog.induction_do generalizing σ u Y b e n with
  | hp a =>
    rw [via_pure, serve_pure, serve_pure, evP_pure, mean_lawWith_pure, ind_pos hu.1.le, mul_one]
    exact mul_le_of_le_one_left' (pow_le_one' (ENNReal.ofReal_le_one.2 h1) _)
  | hs β l k ih =>
    simp only [via_bind, via_sample, serve_seq, serve_sample, evP_bind, evP_map, evP_sample, mean_lawWith_seq, mean_lawWith_map,
      mean_lawWith_sample]
    rw [← mean_mul]
    exact mean_mono _ fun a ha => ih a (hB a ha) hu W
  | hc x k ih =>
    simp only [via_bind, via_call, serve_seq, serve_call, evP_bind, mean_lawWith_seq]
    rcases x with x | ⟨p, i⟩ | ⟨i, j⟩
    · rw [delivered, serve_call, evP_pub, ← mean_mul]
      exact mean_mono _ fun r _ => ih _ (hB.2 _) hu W
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from hB.1)
      refine le_trans (le_of_eq ?_) (deliver_le h1 hu W (F := fun r σ' e' => .ofReal ρ ^ (2 * n) *
        mean (lawWith E.answer ((k r).serve (framesOn (Paired Λ)) σ') e') fun r => fin r.1.1 r.1.2 r.2)
        fun r σ' u' Y' b' e' c w => ih r (hB.2 r) c w)
      rw [mean_mul, ← mul_assoc, ← mul_assoc]
      congr 1; ring
    · rw [delivered, framesOn, serve_pure, evP_pure, mean_lawWith_pure]
      exact ih _ (hB.2 _) hu W
theorem every_after {S : _root_.Quantum.Regs} {Q : Type} {R : Q → Type} {P} (q : Prog Q R α) : (_root_.Quantum.after (S := S) q .ret).Every P := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem linksDeliver : LinksDeliver := by
  intro G I α K T RG N _ _ _ _ Λ E B ρ n h0 h1 hB
  let deal (z : Λ.box.Coins) := Λ.box.deal (fun e => (Λ.gen (z.1 e)).1) z
  have left : (Λ.Γ.beside Λ.n False E).law ((Box.game Box.State.point Prop).run (player 0 (courier Λ B)).shadow ()) True =
      mean (Λ.Γ.start Λ.n) fun b => mean E.start fun e => mean (unif Λ.box.Coins) fun z =>
        evP E ((player 0 (courier Λ B)).shadow (deal z).pub) (deal z) (fun _ => none) (b, e) fun w _ _ _ => ind w := by
    refine (pr_aside (Λ.Γ.beside Λ.n False E) _).trans ((mean_bind ..).trans (mean_congr _ fun b _ => (mean_map ..).trans
      (mean_congr _ fun e _ => (ev_draw ..).trans (mean_congr _ fun z _ => ?_))))
    exact (ev_bind (g := beside Λ E) (ν := fun _ => unif Λ.Y) (((player 0 (courier Λ B)).shadow (deal z).pub).serve (pointed Λ) (deal z))
      (fun w => pure w.1) _).trans (congrArg _ (funext fun _ => funext fun _ => funext fun _ => ev_pure ..))
  have inner (b e z) (W : Works Λ ρ b z) : .ofReal ρ ^ (2 * n) * mean (lawWith E.answer (idealOn (Paired Λ) B) e) (fun r => ind r.1) ≤
      evP E ((player 0 (courier Λ B)).shadow (deal z).pub) (deal z) (fun _ => none) (b, e) fun w _ _ _ => ind w := by
    simp only [player, courier, Attacker.shadow, shadow_after, ← Prog.bind_eq, evP_bind, evP_machine, idealOn,
      mean_lawWith_seq]
    rw [← mean_mul]
    refine mean_mono _ fun y _ => ?_
    refine le_trans ?_ (evP_keys _).ge
    rw [← shadow_serve_eq _ (every_after _), shadow_after, ← Prog.bind_eq, evP_bind]
    simp only [Tree.shadow]
    rw [show ∀ q : Prog Λ.Call Link.Call.Reply α, q.bind .ret = q from fun q => bind_pure q]
    refine (courier_le (u := (fun _ => [], 0)) (Y := fun _ => none) h1 (B y.1.1)
      (fun a σ e => mean (lawWith E.answer (N.win a σ) e) fun r => ind r.1) (hB _) ⟨rfl, by simp⟩ W).trans (ev_mono _ fun a _ w => ?_)
    obtain ⟨b', e'⟩ := w
    simp only [evP_map, evP_machine, ind_and, mean_mul_const, le_refl]
  rw [Link.real, Box.chance, pr_id, left, works, Textbook.pr, Env.Pr, show ρ ^ (2 * n) = (ENNReal.ofReal ρ ^ (2 * n)).toReal by
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal h0], ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (left ▸ PMF.apply_ne_top _ _) ?_
  rw [← mean_ind, mean_bind, Env.law_true, mul_comm, ← mul_assoc, ← mean_mul]
  refine mean_mono _ fun b _ => ?_
  rw [mean_map, ← mean_mul E.start, ← mean_mul_const]
  refine mean_mono _ fun e _ => ?_
  rw [← mean_mul]
  refine mean_mono _ fun z _ => ?_
  by_cases W : Works Λ ρ b z
  · rw [ind_pos W, mul_one]; exact inner b e z W
  · simp [ind_neg W]
end Gyre.Async.Links.Witness
