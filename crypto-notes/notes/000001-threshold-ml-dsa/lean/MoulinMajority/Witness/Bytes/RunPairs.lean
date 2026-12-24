import MoulinMajority.Model.Bytes.Names
import MoulinMajority.Witness.OnBytes.Low
import MoulinMajority.Witness.Runs.Pass
open Common.Hop
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.ByteMove.Wit
open Common (Layer Game Nothing)

variable {Z β γ : Type} {V : Z → Type}

def PrAt (g : (z : Z) → V z) (P : β → Prop) : Prog Z V β → Prop
  | .ret a => P a
  | .draw q f => ∀ b ∈ q.support, PrAt g P (f b)
  | .ask z f => PrAt g P (f (g z))

theorem pr_support {g : (z : Z) → V z} {P : β → Prop} {p : Prog Z V β} (h : PrAt g P p) :
    ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; rw [fixed, PMF.support_pure, Set.mem_singleton_iff] at hb; exact hb ▸ h
  | draw q f ih =>
    intro a ha
    rw [fixed, PMF.mem_support_bind_iff] at ha
    obtain ⟨b, hb, ha⟩ := ha
    exact ih b (h b hb) a ha
  | ask z f ih => exact ih (g z) h

theorem pr_mono {g : (z : Z) → V z} {P P' : β → Prop} {p : Prog Z V β} (h : PrAt g P p) (u : ∀ a, P a → P' a) :
    PrAt g P' p := by
  induction p with
  | ret a => exact u a h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask z f ih => exact ih (g z) h

theorem pr_bind {g : (z : Z) → V z} {P : γ → Prop} {p : Prog Z V β} {f : β → Prog Z V γ}
    (h : PrAt g (fun a => PrAt g P (f a)) p) : PrAt g P (p >>= f) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask z k ih => exact ih (g z) h

theorem pr_map {g : (z : Z) → V z} {P : γ → Prop} {p : Prog Z V β} {f : β → γ} (h : PrAt g (fun a => P (f a)) p) :
    PrAt g P (f <$> p) := pr_bind (pr_mono h fun _ e => e)

theorem pr_of_leaves {g : (z : Z) → V z} {P : β → Prop} {p : Prog Z V β} (h : Leaves P p) : PrAt g P p := by
  induction p with
  | ret a => exact h
  | draw q f ih => exact fun b _ => ih b (h b)
  | ask z f ih => exact ih (g z) (h (g z))

def prExt (g : (z : Z) → V z) : (y : Empty ⊕ Z) → Two Nothing V y
  | .inl e => e.elim
  | .inr z => g z

theorem pr_raise {g : (z : Z) → V z} {P : β → Prop} {p : Prog (Empty ⊕ Z) (Two Nothing V) β} (h : PrAt (prExt g) P p) :
    PrAt g P (raise p) := by
  induction p with
  | ret a => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask y f ih =>
    rcases y with e | z
    · exact e.elim
    · exact ih (g z) h

theorem pr_serve {Q Z₀ σ W α : Type} {R : Q → Type} {V₀ : Z₀ → Type} {U : W → Type} {g : (w : W) → U w}
    {H : (y : Q ⊕ Z₀) → σ → Prog W U (Two R V₀ y × σ)} {Rel : σ → σ → Prop} (refl : ∀ s, Rel s s)
    (trans : ∀ a b c, Rel a b → Rel b c → Rel a c) (step : ∀ y s, PrAt g (fun r => Rel s r.2) (H y s)) :
    ∀ (p : Prog (Q ⊕ Z₀) (Two R V₀) α) s, PrAt g (fun r => Rel s r.2) (p.serve H s) := by
  intro p
  induction p with
  | ret a => intro s; exact refl s
  | draw q f ih => intro s b _; exact ih b s
  | ask y f ih =>
    intro s
    refine pr_bind (pr_mono (step y s) fun r e => pr_mono (ih r.1 r.2) fun r' e' => trans _ _ _ e e')

theorem pr_leaves_bind {Q : Type} {R : Q → Type} {P : γ → Prop} {p : Prog Q R β} {f : β → Prog Q R γ}
    (h : Leaves (fun a => Leaves P (f a)) p) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun v => ih v (h v)
theorem pr_leaves_mono {Q : Type} {R : Q → Type} {P P' : β → Prop} {p : Prog Q R β} (h : Leaves P p) (u : ∀ a, P a → P' a) :
    Leaves P' p := by
  induction p with
  | ret a => exact u a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun v => ih v (h v)
theorem pr_leaves_map {Q : Type} {R : Q → Type} {P : γ → Prop} {p : Prog Q R β} {f : β → γ} (h : Leaves (fun a => P (f a)) p) :
    Leaves P (f <$> p) := pr_leaves_bind (pr_leaves_mono h fun _ e => e)
theorem pr_leaves_all {Q : Type} {R : Q → Type} {P : β → Prop} (h : ∀ a, P a) : ∀ p : Prog Q R β, Leaves P p := by
  intro p
  induction p with
  | ret a => exact h a
  | draw q k ih => exact fun b => ih b
  | ask z k ih => exact fun v => ih v

variable {G : Setup} (k : Kit G)
theorem pr_source (s : Safe G) (b : Bool) : Leaves (fun r : Safe G => r.pairs = s.pairs) (s.source b) := by
  unfold Safe.source
  split_ifs
  · exact pr_leaves_bind (pr_leaves_all (fun _ => pr_leaves_bind (pr_leaves_all (fun _ => rfl) _)) _)
  · exact rfl
theorem pr_next (s : Safe G) (b : Bool) (n : ℕ) : Leaves (fun r : Bytes × Safe G => r.2.pairs = s.pairs) (s.next b n) := by
  unfold Safe.next
  split_ifs
  · exact pr_leaves_map (pr_leaves_mono (pr_source s true) fun _ e => e)
  · exact rfl
  · refine pr_leaves_map (pr_leaves_all (fun _ => ?_) _); rfl
theorem pr_answer (s : Safe G) (x : SecretCall G) (hx : ∀ h ct n a b, x ≠ .pair h ct n a b) :
    Leaves (fun r : x.Reply × Safe G => r.2.pairs = s.pairs) (s.answer k true x) := by
  cases x with
  | ask f => exact fun _ => rfl
  | hash y => exact fun _ => rfl
  | hedge y n => exact rfl
  | source => exact pr_leaves_map (pr_source s true)
  | nonce => exact pr_next s true 64
  | seed => exact pr_leaves_map (pr_leaves_mono (pr_next s true 64) fun r e => e)
  | enc h =>
    unfold Safe.answer
    refine pr_leaves_bind (pr_leaves_mono (pr_next s true 32) fun r e => ?_)
    obtain ⟨c, s'⟩ := r
    refine pr_leaves_bind (pr_leaves_all (fun o => ?_) _)
    rcases o with _ | o
    · exact e
    · exact e
  | pair h ct n a b => exact absurd rfl (hx h ct n a b)
  | outside h ct y =>
    refine pr_leaves_bind (pr_leaves_all (fun _ => ?_) _)
    refine pr_leaves_map (pr_leaves_all (fun _ => ?_) _); rfl
  | run n y => refine pr_leaves_map (pr_leaves_all (fun _ => ?_) _); rfl
  | tag n y => refine pr_leaves_map (pr_leaves_all (fun _ => ?_) _); rfl
  | check n y τ => refine pr_leaves_map (pr_leaves_all (fun _ => ?_) _); rfl
  | commitHash n key y => refine pr_leaves_map (pr_leaves_all (fun _ => ?_) _); rfl
  | onlinePad n y h => refine pr_leaves_map (pr_leaves_all (fun _ => ?_) _); rfl
  | draws n x =>
    show Leaves _ (x.input.elim _ _)
    cases x.input
    · exact rfl
    · refine pr_leaves_map (pr_leaves_all (fun _ => ?_) _); rfl
  | dither n y r => refine pr_leaves_map (pr_leaves_all (fun _ => ?_) _); rfl
  | wideMask =>
    unfold Safe.answer
    refine pr_leaves_bind (pr_leaves_mono (pr_source s true) fun r e => ?_)
    refine pr_leaves_bind (pr_leaves_mono (pr_next r true 64) fun r' e' => ?_)
    obtain ⟨key, s'⟩ := r'
    refine pr_leaves_map (pr_leaves_all (fun _ => ?_) _)
    exact e'.trans e
  | disclose n set => exact rfl
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · show Leaves _ (x.input.elim _ _)
      cases x.input
      · exact rfl
      · refine pr_leaves_map (pr_leaves_all (fun _ => ?_) _); rfl
    · refine pr_leaves_map (pr_leaves_all (fun _ => ?_) _); rfl

theorem pr_leaves_serve {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {P : β → Prop} {p : Prog Q R β}
    (hp : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw q f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact pr_leaves_bind (pr_leaves_all (fun (r : R x × σ) => ih r.1 (hp r.1) r.2) _)

def prE : Bytes := xor64 0 0

def PrGrow (s s' : (Lows k).σ) : Prop := ∃ n, s'.1.pairs = s.1.pairs ++ List.replicate n prE

theorem pr_grow_refl (s : (Lows k).σ) : PrGrow k s s := ⟨0, by simp⟩
theorem pr_grow_trans (a b c : (Lows k).σ) (h : PrGrow k a b) (h' : PrGrow k b c) : PrGrow k a c := by
  obtain ⟨n, e⟩ := h; obtain ⟨m, e'⟩ := h'
  exact ⟨n + m, by rw [e', e, List.append_assoc, List.replicate_add]⟩

theorem pr_lows_other (x : SecretCall G) (hx : ∀ h ct n a b, x ≠ .pair h ct n a b) (s : (Lows k).σ) :
    Leaves (fun r : x.Reply × (Lows k).σ => r.2.1.pairs = s.1.pairs) ((Lows k).host x s) := by
  exact pr_leaves_map (pr_leaves_serve (pr_answer k s.1 x hx) _ s.2)

theorem pr_right {Q Z₀ : Type} {R : Q → Type} {V₀ : Z₀ → Type} {P : β → Prop} {p : Prog (Q ⊕ Z) (Two R V) β}
    {g : (y : Q ⊕ Z₀ ⊕ Z) → Two R (Two V₀ V) y} (hp : PrAt (fun y : Q ⊕ Z => match y with | .inl x => g (.inl x) | .inr z => g (.inr (.inr z))) P p) :
    PrAt g P (right p) := by
  induction p with
  | ret a => exact hp
  | draw q f ih => exact fun b hb => ih b (hp b hb)
  | ask y f ih => rcases y with x | z <;> exact ih _ hp

theorem pr_lows_pair (g : (y : Empty ⊕ (Lows k).Z) → Two Nothing (Lows k).V y) (h : Party G) (ct : Bytes) (n : ℕ) (a b : List Bytes)
    (s : (Lows k).σ) : PrAt g (fun r : ℕ × (Lows k).σ => r.1 = s.1.pairs.length ∧ ∃ u v, r.2.1.pairs = s.1.pairs ++ [xor64 u v] ∧
      u = g (.inr (.inl (.prf (s.1.kems.getD n []) (label "pair") (encode a)))) ∧
      v = g (.inr (.inl (.prf (List.ofFn (k.K.dec (k.K.gen (s.2.1 h)).2 ct)) (label "pair") (encode b))))) ((Lows k).host (.pair h ct n a b) s) :=
  ⟨rfl, _, _, rfl, rfl, by cases List.find? (fun y => decide (y.1 = h ∧ y.2.1 = ct)) s.2.2 <;> rfl⟩

def PrZero (tab : (z : LZ k) → LV k z) : Prop := ∀ key y, tab (.inr (.inl (.prf key (label "pair") y))) = (0 : Stream)

theorem pr_handler {tab : (z : LZ k) → LV k z} (ht : PrZero k tab) (q : Vault G) (m : (Mid G).σ × (Lows k).σ) :
    PrAt tab (fun r => PrGrow k m.2 r.2.2) (raise (handler k q m)) := by
  refine pr_raise (pr_map ?_)
  refine pr_serve (pr_grow_refl k) (pr_grow_trans k) (fun y s => ?_) _ m.2
  rcases y with x | z
  · refine pr_right ?_
    by_cases hx : ∃ h ct n a b, x = .pair h ct n a b
    · obtain ⟨h, ct, n, a, b, rfl⟩ := hx
      refine pr_mono (pr_lows_pair k _ h ct n a b s) fun r ⟨_, u, v, e, eu, ev⟩ => ⟨1, ?_⟩
      have h1 : u = 0 := eu.trans (ht (s.1.kems.getD n []) (encode a))
      have h2 : v = 0 := ev.trans (ht (List.ofFn (k.K.dec (k.K.gen (s.2.1 h)).2 ct)) (encode b))
      rw [e, h1, h2]
      rfl
    · push Not at hx
      exact pr_of_leaves (pr_leaves_mono (pr_lows_other k x hx s) fun r e => ⟨0, by rw [e]; simp⟩)
  · exact pr_grow_refl k s

theorem pr_handler_pair {tab : (z : LZ k) → LV k z} (ht : PrZero k tab) (h : Party G) (ct : Bytes) (n : ℕ) (a b : List Bytes)
    (m : (Mid G).σ × (Lows k).σ) : PrAt tab (fun r => r.1 = m.2.1.pairs.length ∧ r.2.2.1.pairs = m.2.1.pairs ++ [prE])
      (raise (handler k (.sec (.pair h ct n a b)) m)) := by
  refine pr_raise (pr_map (pr_bind (pr_mono (pr_right (pr_lows_pair k _ h ct n a b m.2)) fun r ⟨e0, u, v, e, eu, ev⟩ => ?_)))
  have h1 : u = 0 := eu.trans (ht (m.2.1.kems.getD n []) (encode a))
  have h2 : v = 0 := ev.trans (ht (List.ofFn (k.K.dec (k.K.gen (m.2.2.1 h)).2 ct)) (encode b))
  refine ⟨e0, ?_⟩
  rw [e, h1, h2]
  rfl

theorem pr_step {tab : (z : LZ k) → LV k z} (ht : PrZero k tab) {q : Vault G} {m : (Mid G).σ × (Lows k).σ} {r : q.Reply}
    {m' : (Mid G).σ × (Lows k).σ} (hm : (r, m') ∈ (fixed tab (raise (handler k q m))).support) : PrGrow k m.2 m'.2 :=
  pr_support (pr_handler k ht q m) _ hm

theorem pr_step_pair {tab : (z : LZ k) → LV k z} (ht : PrZero k tab) {h : Party G} {ct : Bytes} {n : ℕ} {a b : List Bytes}
    {m : (Mid G).σ × (Lows k).σ} {r : ℕ} {m' : (Mid G).σ × (Lows k).σ}
    (hm : (r, m') ∈ (fixed tab (raise (handler k (.sec (.pair h ct n a b)) m))).support) :
    r = m.2.1.pairs.length ∧ m'.2.1.pairs = m.2.1.pairs ++ [prE] :=
  pr_support (pr_handler_pair k ht h ct n a b m) _ hm

theorem pr_grow_all {s s' : (Lows k).σ} (h : PrGrow k s s') (hs : ∀ e ∈ s.1.pairs, e = prE) : ∀ e ∈ s'.1.pairs, e = prE := by
  obtain ⟨n, e⟩ := h
  intro x hx
  rw [e, List.mem_append] at hx
  rcases hx with hx | hx
  · exact hs x hx
  · exact (List.mem_replicate.1 hx).2

theorem pr_matches (w : Wires G) (l : List (Party G × KeyInfo)) (h1 : w.stored.map (fun x => (x.1, x.2.2.1)) = l)
    (h2 : ∀ x ∈ w.stored, ∀ y ∈ w.stored, x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1) : ByteMove.Matches w l :=
  ⟨h1, fun x hx y hy => ⟨⟨fun _ => (h2 x hx y hy).2, fun _ => (h2 x hx y hy).1⟩,
    ⟨fun _ => congrArg KeyInfo.runNo (h2 x hx y hy).2, fun _ => (h2 x hx y hy).1⟩⟩⟩
end MoulinMajority.OnBytes.Witness
