import Refine.MoulinMajorityFull.Proof.ClaimPopsSeq
import Refine.MoulinMajorityFull.Proof.ClaimSourcedLower
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β γ : Type}

def secBytes : SecretCall G → ℕ | .nonce => 64 | .seed => 64 | .enc _ => 32 | _ => 0
def srcN : SecretCall G → ℕ | .source => 1 | .wideMask => 1 | _ => 0
def newPos : SecretCall G → ℕ → ℕ | .source, _ => 0 | .wideMask, _ => 64 | x, p => p + secBytes x

theorem spends_popFeed_quiet {P : γ → Prop} {p : Prog (KemCall G ⊕ Fun) (Two KemCall.Reply Fun.Ans) γ} (h : SQuiet P p)
    (l : List Sixty) (n : ℕ) : Law.Spends cS (popFeed Sixty p l) n fun r m => P r.1 ∧ m = n := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw d k ih => exact h.elim
  | ask q k ih => exact ⟨by simp [h.1], fun r => by simpa [h.1] using ih r (h.2 r)⟩

theorem next_eq (s : Safe G) (n : ℕ) (h : s.pos + n ≤ 2 ^ 25) :
    s.next true n = Prog.ret (s.u.read s.pos n, { s with pos := s.pos + n }) := by
  simp only [Safe.next, if_true, if_neg (not_lt.2 h)]; rfl
theorem source_spends (s : Safe G) (l : List Sixty) :
    Law.Spends cS (popFeed Sixty (s.source true) l) 1 fun r _ => r.1.pos = 0 := by
  rw [source_eq]
  cases l with
  | nil =>
    rw [popFeed_empty hT]
    exact fun v _ => ⟨by simp [cS, isSource], fun w => rfl⟩
  | cons a l' =>
    rw [popFeed_pop hT]
    exact ⟨by simp [cS, isSource], fun w => rfl⟩
theorem safe_spends (k : Kit G) (x : SecretCall G) (hx : ∀ f, x = .ask f → isSource (.inr f) = false) (s : Safe G) (l : List Sixty)
    (hroom : 0 < secBytes x → s.pos + secBytes x ≤ 2 ^ 25) :
    Law.Spends cS (popFeed Sixty (s.answer k true x) l) (srcN x) fun r _ => r.1.2.pos = newPos x s.pos := by
  have plain : ∀ {γ : Type} (p : Prog (KemCall G ⊕ Fun) (Two KemCall.Reply Fun.Ans) (γ × Safe G)), SQuiet (fun r => r.2.pos = s.pos) p →
      ∀ m, Law.Spends cS (popFeed Sixty p l) m fun r _ => r.1.2.pos = s.pos :=
    fun p hp m => Law.Spends.imp (spends_popFeed_quiet hp l m) fun r _ h => h.1
  cases x with
  | ask f => exact plain (s.answer k true (.ask f)) (squiet_ask (show cS (G := G) (.inr f) = false from hx f rfl) fun _ => rfl) _
  | hash y => exact plain (s.answer k true (.hash y)) (squiet_ask rfl fun _ => rfl) _
  | hedge y n => exact rfl
  | source =>
    show Law.Spends _ (popFeed Sixty (((), ·) <$> s.source true) l) _ _
    rw [popFeed_map]
    exact Law.spends_map.2 (source_spends s l)
  | nonce =>
    show Law.Spends _ (popFeed Sixty (s.next true 64) l) _ _
    rw [next_eq s 64 (hroom (by simp [secBytes]))]
    exact rfl
  | seed =>
    show Law.Spends _ (popFeed Sixty (_ <$> s.next true 64) l) _ _
    rw [next_eq s 64 (hroom (by simp [secBytes]))]
    exact rfl
  | enc h =>
    show Law.Spends _ (popFeed Sixty ((s.next true 32).bind _) l) _ _
    rw [next_eq s 32 (hroom (by simp [secBytes])), Prog.bind]
    refine Law.Spends.imp (spends_popFeed_quiet (P := fun r => r.2.pos = s.pos + 32) ?_ l 0) fun r _ h => h.1
    rcases h with h | key
    · exact ⟨rfl, fun y => by cases y <;> exact rfl⟩
    · exact rfl
  | pair h ct n x y => exact plain (s.answer k true (.pair h ct n x y)) ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩ _
  | outside h ct y => exact plain (s.answer k true (.outside h ct y)) ⟨rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩ _
  | run n y => exact plain (s.answer k true (.run n y)) (squiet_map _ (squiet_ask rfl fun _ => rfl)) _
  | tag n y => exact plain (s.answer k true (.tag n y)) (squiet_map _ (squiet_ask rfl fun _ => rfl)) _
  | check n y τ => exact plain (s.answer k true (.check n y τ)) (squiet_map _ (squiet_ask rfl fun _ => rfl)) _
  | commitHash n key y =>
    refine plain (s.answer k true (.commitHash n key y)) (squiet_map _ (squiet_ask (cS_g ?_ _) fun _ => rfl)) _
    split_ifs <;> decide +kernel
  | onlinePad n y h => exact plain (s.answer k true (.onlinePad n y h)) (squiet_map _ (squiet_ask rfl fun _ => rfl)) _
  | draws n x =>
    show Law.Spends _ (popFeed Sixty (x.input.elim _ _) l) _ _
    cases hx' : x.input with
    | none => exact plain (pure (0, s)) rfl _
    | some y => exact plain (s.drawn x.2.1 (Safe.gAt y.1 (s.names.getD n [] :: y.2))) (squiet_map _ (squiet_ask (cS_g (ByteMove.Run.input_labels hx').2.1 _) fun _ => rfl)) _
  | dither n y r =>
    exact plain (s.answer k true (.dither n y r)) (squiet_map _ (squiet_mono
      (squiet_each 8 fun j => squiet_ask (cS_g (by decide +kernel) _) fun _ => trivial) fun _ _ => rfl)) _
  | wideMask =>
    show Law.Spends _ (popFeed Sixty ((s.source true).bind _) l) _ _
    rw [popFeed_bind]
    refine Law.spends_bind.2 (Law.Spends.imp (source_spends s l) fun r m hr => ?_)
    show Law.Spends _ (popFeed Sixty ((r.1.next true 64).bind _) r.2) _ _
    rw [next_eq r.1 64 (by rw [hr]; norm_num), Prog.bind]
    refine Law.Spends.imp (spends_popFeed_quiet (P := fun q => q.2.pos = 64) ?_ r.2 m) fun q _ h => h.1
    refine squiet_map _ (squiet_mono (squiet_each 4 fun j => squiet_ask (cS_g (by decide +kernel) _) fun _ => trivial) ?_)
    intro _ _; simp [hr]
  | disclose n set => exact plain (s.answer k true (.disclose n set)) rfl _
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · show Law.Spends _ (popFeed Sixty (x.input.elim _ _) l) _ _
      cases hx' : x.input with
      | none => exact plain (pure ([], s)) rfl _
      | some y =>
        exact plain ((fun o => (o.refused (modulus x.2.1), s)) <$> Safe.gAt y.1 (s.names.getD n [] :: y.2))
          (squiet_map _ (squiet_ask (cS_g (ByteMove.Run.input_labels hx').2.1 _) fun _ => rfl)) _
    · exact plain (s.answer k true (.refused n (.inr (y, h)))) (squiet_map _ (squiet_ask rfl fun _ => rfl)) _

theorem spends_noask {Q : Type} {R : Q → Type} {δ : Type} {c : Q → Bool} {q : Prog Q R γ} (hq : AsksOnly (fun _ => False) q)
    {F : γ → Prog Q R δ} {n : ℕ} {P : δ → ℕ → Prop} (h : ∀ r, Law.Spends c (F r) n P) : Law.Spends c (q.bind F) n P := by
  induction q with
  | ret a => exact h a
  | draw d k ih => exact fun x _ => ih x (hq x)
  | ask y k ih => exact hq.1.elim
theorem spends_pass {Q Z Q' τ : Type} {R : Q → Type} {V : Z → Type} {R' : Q' → Type}
    (h : (y : Q ⊕ Z) → τ → Prog Q' R' (Two R V y × τ)) (c : Q ⊕ Z → Bool) (c' : Q' → Bool) (φ : Z → Q')
    (eφ : ∀ z, R' (φ z) = V z) (hQ : ∀ y, c (.inl y) = false)
    (hl : ∀ y t, AsksOnly (fun _ => False) (h (.inl y) t))
    (hr : ∀ z t, h (.inr z) t = Prog.ask (φ z) fun v => Prog.ret (cast (eφ z) v, t))
    (hc : ∀ z, c' (φ z) = c (.inr z)) :
    ∀ (p : Prog (Q ⊕ Z) (Two R V) γ) (t : τ) {n : ℕ} {P : γ → ℕ → Prop}, Law.Spends c p n P →
      Law.Spends c' (p.serve h t) n fun r m => P r.1 m := by
  intro p
  induction p with
  | ret a => intro t n P hp; exact hp
  | draw d k ih => intro t n P hp; exact fun x hx => ih x t (hp x hx)
  | ask y k ih =>
    intro t n P hp
    rcases y with y | z
    · refine spends_noask (hl y t) fun r => ?_
      have := ih r.1 r.2 (hp.2 r.1)
      simpa [hQ y] using this
    · show Law.Spends c' ((h (.inr z) t).bind fun r => (k r.1).serve h r.2) n _
      rw [hr z t]
      exact ⟨by rw [hc z]; exact hp.1, fun v => by rw [hc z]; exact ih _ t (hp.2 _)⟩
theorem spends_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (φ : Q → Q') (e : ∀ q, R' (φ q) = R q)
    {c : Q → Bool} {c' : Q' → Bool} (hc : ∀ q, c' (φ q) = c q)
    (ρ : (q : Q) → Prog Q' R' (R q)) (hρ : ∀ q, ρ q = Prog.ask (φ q) fun r => Prog.ret (cast (e q) r)) :
    ∀ (p : Prog Q R γ) {n : ℕ} {P : γ → ℕ → Prop}, Law.Spends c p n P → Law.Spends c' (p.via ρ) n P := by
  intro p
  induction p with
  | ret a => intro n P h; exact h
  | draw d k ih => intro n P h; exact fun x hx => ih x (h x hx)
  | ask q k ih =>
    intro n P h
    show Law.Spends c' ((ρ q).bind fun r => (k r).via ρ) n P
    rw [hρ q]
    exact ⟨by rw [hc q]; exact h.1, fun r => by rw [hc q]; exact ih _ (h.2 _)⟩

theorem spends_right {G₀ Z Z₀ : Type} {RG : G₀ → Type} {V : Z → Type} {V₀ : Z₀ → Type} {c : G₀ ⊕ Z₀ ⊕ Z → Bool}
    {p : Prog (G₀ ⊕ Z) (Two RG V) γ} {n : ℕ} {P : γ → ℕ → Prop} (h : Law.Spends c (p.via (rightH V₀)) n P) :
    Law.Spends c (right (V₀ := V₀) p) n P := by
  rw [right_eq_via]; exact h

theorem sr_spends (k : Kit G) (x : SecretCall G) (hx : ∀ f, x = .ask f → isSource (.inr f) = false)
    (s : ((safeFed k).comp (kemGame k)).σ) (hroom : 0 < secBytes x → s.1.1.pos + secBytes x ≤ 2 ^ 25) :
    Law.Spends (cSR k) (((safeFed k).comp (kemGame k)).host x s) (srcN x) fun r _ => r.2.1.1.pos = newPos x s.1.1.pos := by
  obtain ⟨⟨sf, l⟩, rg⟩ := s
  refine Law.spends_map.2 ?_
  have h1 := Law.spends_map (f := fun r : (x.Reply × Safe G) × List Sixty => (r.1.1, r.1.2, r.2))
    (p := popFeed Sixty (sf.answer k true x) l) (P := fun r _ => r.2.1.pos = newPos x sf.pos) |>.2 (safe_spends k x hx sf l hroom)
  exact Law.Spends.imp (spends_pass ((kemGame k).inner (safeFed k).V) (cS (G := G)) (cSR k) (fun f => .inr (.inl f)) (fun _ => rfl)
    (fun _ => rfl) (fun y t => asksOnly_right_empty _) (fun f t => rfl) (fun _ => rfl) _ rg h1) fun r _ h => h

set_option maxHeartbeats 800000 in
theorem ss_serve (k : Kit G) {Z : Type} {V : Z → Type} :
    ∀ (p : Prog (SecretCall G ⊕ Z) (Two SecretCall.Reply V) γ) (n : ℕ) (b : Option ℕ) (s : ((safeFed k).comp (kemGame k)).σ),
      SS n b p → Room k b s → Law.Calls (liftM (cSR k)) (p.serve (((safeFed k).comp (kemGame k)).inner V) s) n := by
  intro p
  induction p with
  | ret a => intro n b s _ _; trivial
  | draw d f ih => intro n b s h hr; exact fun x hx => ih x n b s (h x hx) hr
  | ask q f ih =>
    intro n b s h hr
    rcases q with x | z
    ·
      have one : ∀ (hx : ∀ g, x = .ask g → isSource (.inr g) = false)
          (hroom : 0 < secBytes x → s.1.1.pos + secBytes x ≤ 2 ^ 25) (m : ℕ)
          (hm : srcN x ≤ m) (b' : Option ℕ) (hk : ∀ r, SS (m - srcN x) b' (f r))
          (hb' : ∀ s', s'.1.1.pos = newPos x s.1.1.pos → Room k b' s'),
          Law.Calls (liftM (cSR k)) ((Prog.ask (Sum.inl x) f).serve (((safeFed k).comp (kemGame k)).inner V) s) m := by
        intro hx hroom m hm b' hk hb'
        refine Law.calls_bind.2 ?_
        have hs := spends_via (fun q : Empty ⊕ ((safeFed k).comp (kemGame k)).Z => match q with
            | .inl g => (Sum.inl g : Empty ⊕ Z ⊕ ((safeFed k).comp (kemGame k)).Z) | .inr z => .inr (.inr z))
          (fun q => by cases q <;> rfl) (c := cSR k) (c' := liftM (cSR k)) (fun q => by cases q <;> rfl) (rightH V)
          (fun q => by cases q <;> rfl) _ (sr_spends k x hx s hroom)
        have := Law.Spends.add hs (m - srcN x)
        rw [Nat.add_sub_cancel' hm] at this
        exact spends_right (Law.Spends.imp this fun r j ⟨i, hi, hj⟩ => Law.calls_mono (ih r.1 (m - srcN x) b' r.2 (hk r.1) (hb' r.2 hi))
          (by omega))
      have neutral : secBytes x = 0 → srcN x = 0 → newPos x s.1.1.pos = s.1.1.pos → (∀ g, x = .ask g → isSource (.inr g) = false) →
          (∀ r, SS n b (f r)) → Law.Calls (liftM (cSR k)) ((Prog.ask (Sum.inl x) f).serve (((safeFed k).comp (kemGame k)).inner V) s) n :=
        fun e0 s0 np hx hk => one hx (by omega) n (by omega) b (by rw [s0]; simpa using hk) fun s' e => by
          rw [np] at e; intro c hc; rw [e]; exact hr c hc
      cases x with
      | source => exact one (fun _ e => by cases e) (by simp [secBytes]) n h.1 _ h.2 fun s' e c hc => by obtain rfl := (Option.some.inj hc); simp [newPos] at e; omega
      | wideMask => exact one (fun _ e => by cases e) (by simp [secBytes]) n h.1 _ h.2 fun s' e c hc => by obtain rfl := (Option.some.inj hc); simp [newPos] at e; omega
      | nonce =>
        obtain ⟨c, hc, hle, hk⟩ := h
        exact one (fun _ e => by cases e) (fun _ => by have := hr c hc; simp [secBytes]; omega) n (by simp [srcN]) _
          (by simpa [srcN] using hk) fun s' e c' hc' => by obtain rfl := (Option.some.inj hc'); have := hr c hc; simp [newPos, secBytes] at e; omega
      | seed =>
        obtain ⟨c, hc, hle, hk⟩ := h
        exact one (fun _ e => by cases e) (fun _ => by have := hr c hc; simp [secBytes]; omega) n (by simp [srcN]) _
          (by simpa [srcN] using hk) fun s' e c' hc' => by obtain rfl := (Option.some.inj hc'); have := hr c hc; simp [newPos, secBytes] at e; omega
      | enc h' =>
        obtain ⟨c, hc, hle, hk⟩ := h
        exact one (fun _ e => by cases e) (fun _ => by have := hr c hc; simp [secBytes]; omega) n (by simp [srcN]) _
          (by simpa [srcN] using hk) fun s' e c' hc' => by obtain rfl := (Option.some.inj hc'); have := hr c hc; simp [newPos, secBytes] at e; omega
      | ask g => exact neutral rfl rfl (by simp [newPos, secBytes]) (fun g' e => by cases e; exact h.1) h.2
      | hash y => exact neutral rfl rfl (by simp [newPos, secBytes]) (fun _ e => by cases e) h
      | hedge y m => exact neutral rfl rfl (by simp [newPos, secBytes]) (fun _ e => by cases e) h
      | pair => exact neutral rfl rfl (by simp [newPos, secBytes]) (fun _ e => by cases e) h
      | outside => exact neutral rfl rfl (by simp [newPos, secBytes]) (fun _ e => by cases e) h
      | run => exact neutral rfl rfl (by simp [newPos, secBytes]) (fun _ e => by cases e) h
      | tag => exact neutral rfl rfl (by simp [newPos, secBytes]) (fun _ e => by cases e) h
      | check => exact neutral rfl rfl (by simp [newPos, secBytes]) (fun _ e => by cases e) h
      | commitHash => exact neutral rfl rfl (by simp [newPos, secBytes]) (fun _ e => by cases e) h
      | onlinePad => exact neutral rfl rfl (by simp [newPos, secBytes]) (fun _ e => by cases e) h
      | draws => exact neutral rfl rfl (by simp [newPos, secBytes]) (fun _ e => by cases e) h
      | dither => exact neutral rfl rfl (by simp [newPos, secBytes]) (fun _ e => by cases e) h
      | disclose => exact neutral rfl rfl (by simp [newPos, secBytes]) (fun _ e => by cases e) h
      | refused => exact neutral rfl rfl (by simp [newPos, secBytes]) (fun _ e => by cases e) h
    ·
      exact ⟨by simp [liftM], fun v => ih v n b s (h v) hr⟩
end Refine.MoulinMajorityFull
