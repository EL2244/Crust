import Cost.Proof.Range.Lattice
/-! # Certificates for solvers, and layers over them -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Circuit Shape
open Cost.Gyre (up' hosted run_hosted)
variable {I Q α I' Q' α' β γ σ Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {ρ g : ℕ} {more : Val → ℕ}

/-- `wire` with replies of `ρ` bits. -/
def wireAt (ρ : ℕ) (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] (g : ℕ) (more : Val → ℕ) : Port Q' R' where
  call x u := u = .inl (code x)
  reply x r w := w = code r ∧ w.size ≤ ρ
  fee x := toll g (code x).size + more (code x)
theorem wire_eq [Data Q'] [∀ x, Data (R' x)] : wire R' g more = wireAt (2 ^ 17) R' g more := rfl
section
variable [Data Q'] [∀ x, Data (R' x)]
theorem liftedAt {T : β → γ → ℕ → Prop} {p : Prog Q' R' β} {m : Cost.Run γ} (h : Sim 0 (wireAt ρ R' g more) T p m) :
    Sim 0 (Port.low (library g more) R' ρ Empty.elim fun _ _ => () : Port (Q' ⊕ Empty) (Two R' Void)) T (p.via (up' R')) m := by
  induction h with
  | ret h => exact .ret h
  | @ask T x u k k' hc _ ih => exact Sim.ask (J := Port.low (library g more) R' ρ Empty.elim fun _ _ => ()) (x := Sum.inl x) hc fun r w hr => ih r w hr
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
theorem ends_at {v p} {r : Rep β} {c n} [Inj Q'] (e : Ex lib 0 (wireAt ρ R' g more) v p r c n) (u : ℕ) :
    Ends R' (library g more) ρ (fun y k => ∃ a, r a y.1 ∧ y.2 + k ≤ n + u) (run (library g more) c v) u :=
  run_library g more c ▸ Ends.mono (fun y k ⟨a, j, ⟨h1, h2⟩, h3⟩ => ⟨a, h1, by omega⟩) (e.out.ends
    (fun x _ e => ⟨e ▸ le_rfl, .inl ⟨x, e, fun r hr => ⟨r, rfl, hr⟩⟩⟩ : Grounded (library g more) R' ρ (wireAt ρ R' g more)) u)
/-- What holds at each end of the machine's run may be added to a certificate. -/
theorem Sim.alongside {E} {P : β → γ → ℕ → Prop} {T : γ → Prop} {p : Prog Q' R' β} {m : Cost.Run γ} (h : Sim 0 (wireAt ρ R' g more) P p m) :
    ∀ u, Ends R' E ρ (fun y _ => T y) m u → Sim 0 (wireAt ρ R' g more) (fun a y j => P a y j ∧ T y) p m := by
  induction h with
  | ret h => exact fun _ e => .ret ⟨h, e⟩
  | @ask P x u k k' hc _ ih => intro n e; obtain rfl := hc; exact Sim.ask (J := wireAt ρ R' g more) (x := x) rfl fun r w hr => ih r w hr _ (by
      obtain ⟨rfl, l⟩ := hr; exact e.2 x rfl r l)
  | draw C b hC _ ih => exact fun n e => .draw C b hC fun z hz => ih z hz n (e _ ((PMF.mem_support_map_iff ..).2 ⟨z, hz, rfl⟩))
  | alike h h' _ ih => exact fun n e => .alike h h' (ih n ((Ends.alike h' n).1 e))
end
/-- On each path whose replies are good, the result meets `T`. -/
def Under (good : (x : Q) → R x → Prop) (T : β → Prop) : Prog Q R β → Prop
  | .ret a => T a | .draw l k => ∀ b ∈ l.support, Under good T (k b) | .ask x k => ∀ r, good x r → Under good T (k r)
theorem Under.alike {good : (x : Q) → R x → Prop} {T : β → Prop} {p p' : Prog Q R β} (h : Alike p p') : Under good T p ↔ Under good T p' := by
  induction h with
  | ret a => exact .rfl
  | ask x _ ih => exact forall₂_congr fun r _ => ih r
  | map q f _ ih =>
    refine ⟨fun h c hc => ?_, fun h b hb => (ih b hb).2 (h _ ((PMF.mem_support_map_iff _ _ _).2 ⟨b, hb, rfl⟩))⟩
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
    exact (ih b hb).1 (h b hb)
  | sure b k => exact ⟨fun h => h b (by simp), fun h c hc => (show c = b by simpa using hc) ▸ h⟩
  | split q f k =>
    refine ⟨fun h b hb c hc => h c ((PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hc⟩), fun h c hc => ?_⟩
    obtain ⟨b, hb, hc⟩ := (PMF.mem_support_bind_iff _ _ _).1 hc
    exact h b hb c hc
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
theorem Under.bind {good : (x : Q) → R x → Prop} {T : β → Prop} {T' : γ → Prop} {f : β → Prog Q R γ} (h' : ∀ a, T a → Under good T' (f a)) :
    ∀ {p : Prog Q R β}, Under good T p → Under good T' (p >>= f)
  | .ret a, h => h' a h | .draw _ _, h => fun b hb => Under.bind h' (h b hb) | .ask _ _, h => fun r hr => Under.bind h' (h r hr)
theorem writes_le : ∀ {φ : Shape} {s t : Val} {m m' : ℕ}, φ.Writes keyBits s t m → m ≤ m' → φ.Writes keyBits s t m'
  | .node a b, _, _, _, _, ⟨i, h₁, h₂, h₃⟩, e => ⟨i, by omega, h₂, writes_le h₃ (by omega)⟩
  | .table .., _, _, _, _, ⟨K, a, b⟩, e => ⟨K, a, b.trans e⟩
  | .known _, _, _, _, _, _, _ | .cell .., _, _, _, _, _, _ => trivial
/-- Writes to tables add up. -/
theorem writes_trans : ∀ {φ : Shape} {s t u : Val} {m m' : ℕ}, φ.Writes keyBits s t m → φ.Writes keyBits t u m' → φ.Writes keyBits s u (m + 2 * m')
  | .node a b, _, _, _, _, _, ⟨i, h₁, h₂, h₃⟩, ⟨j, h₄, h₅, h₆⟩ => ⟨i + 2 * j, by omega, writes_trans h₂ h₅, by
      have := writes_trans h₃ h₆; exact writes_le this (by omega)⟩
  | .table _ u, _, _, _, _, _, h, h' => (Nilas.table_after h h').1
  | .known _, _, _, _, _, _, _, _ | .cell .., _, _, _, _, _, _, _ => trivial
theorem Sim.under {J : Port Q R} {good : (x : Q) → R x → Prop} (hg : ∀ x r w, J.reply x r w → good x r) {P : β → γ → ℕ → Prop} {T : β → Prop}
    {p : Prog Q R β} {m : Cost.Run γ} (h : Sim 0 J P p m) : Under good T p → Sim 0 J (fun a y j => P a y j ∧ T a) p m := by
  induction h with
  | ret h => exact fun e => .ret ⟨h, e⟩
  | ask hc _ ih => exact fun e => .ask hc fun r w hr => ih r w hr (e r (hg _ _ _ hr))
  | @draw _ _ _ l _ _ C b hC _ ih =>
    refine fun e => .draw C b hC fun z hz => ih z hz (e _ (by_contra fun u => ?_))
    have a := hC l.support
    rw [zero_mul, add_zero, (l.toOuterMeasure_apply_eq_one_iff _).2 subset_rfl] at a
    have one : (C.map Prod.fst).toOuterMeasure l.support = 1 := le_antisymm ((PMF.toOuterMeasure _).mono (Set.subset_univ _) |>.trans_eq
      ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _))) a
    exact u ((PMF.toOuterMeasure_apply_eq_one_iff _ _).1 one ((PMF.mem_support_map_iff ..).2 ⟨z, hz, rfl⟩))
  | alike h h' _ ih => exact fun e => .alike h h' (ih ((Under.alike h.1).1 e))

theorem ex_chain {J : Port Q R} {v p} {r : Rep β} {c m} (h : Ex lib 0 J v p r c m) {k : β → Prog Q R γ} {r' : Rep γ} {c' m'}
    (h' : ∀ a w, r a w → Ex lib 0 J w (k a) r' c' m') : Ex lib 0 J v (p >>= k) r' (.comp c' c) (m + m' + 1) :=
  ⟨h.out.bind fun a y j ⟨u, l⟩ => (h' a y.1 u).out.right _ fun _ _ _ ⟨x, x'⟩ => ⟨x, by simp only; omega⟩⟩
theorem _root_.Cost.Ex.shift {J : Port Q R} {v v' p} {r : Rep β} {c m} (h : Ex lib 0 J v p r c m) (e : run lib c v' = run lib c v) : Ex lib 0 J v' p r c m := ⟨e ▸ h.out⟩
theorem ex_served {J : Port Q R} {J' : Port Q' R'} {S : ℕ → Rep σ} {h c c'} (H : Hosts lib 0 J J' S h c') {p : Prog Q R β} {r : Rep β} {v n}
    (hp : Ex lib 0 J v p r c n) {s t k} (hS : S k s t) : Ex lib 0 J' (pair v t) (p.serve h s)
      (fun a z => r a.1 z.fst ∧ z = pair z.fst z.snd ∧ ∃ k', S k' a.2 z.snd ∧ k' ≤ n + k) (.serve c c') (n + k + 1) := ⟨by
  rw [run_serve]
  refine (Sim.serve H hp.out s t k 0 hS).right _ ?_
  rintro a z e ⟨j, k', ⟨h0, h1⟩, h2, h3⟩
  exact ⟨⟨h0, rfl, k', h2, by omega⟩, by simp only; omega⟩⟩

/-! ## Solvers -/
/-- The steps of a solver, with a state. -/
structure Plays (I Q : Type) (R : Q → Type) (α I' Q' : Type) (R' : Q' → Type) (α' : Type) : Type 1 where
  (σ : Type) (first : I' → Prog Q' R' (I × σ)) (host : (x : Q) → σ → Prog Q' R' (R x × σ)) (last : α → σ → Prog Q' R' α') (S : Rep σ)
def Plays.run (P : Plays I Q R α I' Q' R' α') (A : I → Prog Q R α) (i : I') : Prog Q' R' α' :=
  P.first i >>= fun y => (A y.1).serve P.host y.2 >>= fun r => P.last r.1 r.2
/-- The numbers of a certificate: the first step, values for the adversary, replies to queries, the bits that a move writes and that the tables hold. -/
structure Sizes where (n₀ b ρ w : ℕ)
variable [Data Q] [∀ x, Data (R x)] [Data α] [Data I] [Data I'] [Data α']
/-- The code `M` plays `P` on the port `J`. Moves that are `fine` take `f` steps and give `good` replies, and states have the form `φ`. -/
structure Cert (J : Port Q' R') (M : Reduction) (P : Plays I Q R α I' Q' R' α') (o : Q → Bool) (fine : Q → Prop) (good : (x : Q) → R x → Prop) (φ : Shape)
    (z : Sizes) (f τ : Q → ℕ) (out : α → ℕ) (room : P.σ → ℕ) : Prop where
  first : ∀ i, Ex lib 0 J (code i) (P.first i) (both (sized z.b) P.S) M.first z.n₀
  ans : ∀ y s t, o y → P.S s t → ∃ p, P.host y s = (·, s) <$> p ∧ Ex lib 0 J (pair (code y) t) p (sized z.ρ) M.ans (τ y)
  host : ∀ y s t, ¬ o y → fine y → P.S s t → Ex lib 0 J (pair (code y) t) (P.host y s)
    (fun r u => both (sized z.b) P.S r u ∧ good y r.1 ∧ φ.Writes keyBits t u.snd z.w) M.host (f y)
  last : ∀ a s t, P.S s t → Ex lib 0 J (pair (code a) t) (P.last a s) (fun x w => w = code x ∧ w.size + (code a).size ≤ out a) M.last (out a)
  room : ∀ s t, P.S s t → φ.Writes keyBits (num 0) t (room s)
variable {M : Reduction} {P : Plays I Q R α I' Q' R' α'} {o : Q → Bool} {fine : Q → Prop} {good : (x : Q) → R x → Prop} {φ : Shape} {z : Sizes} {f τ : Q → ℕ} {out : α → ℕ} {room : P.σ → ℕ}
section
variable [Data Q'] [∀ x, Data (R' x)] [Nonempty α] [∀ x, Nonempty (R x)] [Nonempty I] [Nonempty α'] [Faithful I] [∀ x, Faithful (R x)] [Faithful Q'] [Faithful α']
local instance {bad : Q → Bool} : Data {x // bad x = false} := ⟨fun x => code x.1⟩
theorem Cert.sound (C : Cert (wireAt ρ R' g more) M P o fine good φ z f τ out room) {bad : Q → Bool} {ok : Val → Prop} {N T D : ℕ} (hb : z.ρ ≤ z.b)
    (hD : ∀ s t, P.S s t → room s ≤ D)
    (hf : ∀ y, ¬ o y → bad y = false → fine y)
    (hok : ∀ s t, P.S s t → M.Quick R R' (library g more) o ρ z.ρ (fun y => τ y + (code y).size) t →
      Stays R' (library g more) ρ D (fun _ => z.w) M φ {y | ¬ o y ∧ fine y} t → ok t)
    (hT : z.n₀ + 2 ^ 18 + N ≤ T) {A : I → Prog Q R α}
    (hA : ∀ i, Law.Calls bad (A i) 0 ∧ Charged o (fun y => f y + (code y).size) (fun a => 2 * out a) (A i) N) :
    M.Costs I' α' R' (library g more) o ρ z.b A (2 ^ 18) T ok ∧ ∀ i : I', (code i).size ≤ 2 ^ 18 →
      Close ρ 0 (P.run A i) ((M.layer (library g more) o : Layer I R α I' R' α').run A i) := by
  have up {δ : Type} {v p} {r : Rep δ} {c n} (e : Ex lib 0 (wireAt ρ R' g more) v p r c n) :=
    liftedAt (run_library g more c ▸ e.out : Sim _ _ _ _ (run (library g more) c v))
  have D₀ : Certified (library g more) 0 M (fun x : {x // bad x = false} => o x.1) (hosted P.first (fun x => P.host x.1) P.last)
      (Port.low (library g more) R' ρ Empty.elim fun _ _ => ()) (fun k s t => k = 0 ∧ P.S s t) (2 ^ 18) (z.n₀ + 2 ^ 18) z.b (fun y => τ y.1 + (code y.1).size)
      (fun y => f y.1 + (code y.1).size) fun a => 2 * out a := ⟨
    fun i hi => (up (C.first i)).mono fun y z j ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, 0, ⟨rfl, h2⟩, by omega⟩,
    fun y s t k hy hS => by
      obtain ⟨p, e, h⟩ := C.ans y.1 s t hy hS.2
      change Sim _ _ _ ((P.host _ s).via _) _
      rw [e, run_library]
      exact liftedAt (h.out.left (·, s) fun r z j ⟨u, u'⟩ => ⟨sized_le hb u, rfl, by change z.2 + (code y.1).size + j ≤ _; omega⟩),
    fun y s t k hy hS => (up (C.host y.1 s t hy (hf _ hy y.2) hS.2)).mono fun r z j ⟨⟨⟨h1, h2⟩, _⟩, h3⟩ =>
      ⟨h1, 0, ⟨rfl, h2⟩, by change z.2 + (code y.1).size + j + 0 ≤ _; omega⟩,
    fun a s t k hS => (up (C.last a s t hS.2)).mono fun r z j ⟨h1, h2⟩ => ⟨h1.1, by have := h1.2; omega⟩⟩
  have H := D₀.sound (A := fun i => narrow bad (A i)) (N := N) Lands.rfl (fun z => z.elim) (fun z => z.elim) fun i =>
    narrow_charged (fee := fun y => f y + (code y).size) (hA i).1 (hA i).2
  refine ⟨costs_mono (fun i hi => Ends.mono (fun r m u => ⟨u.1, u.2.1, narrow_own (hA _).1 u.2.2⟩) (H.1 ok (fun k s t hS _ => hok s t hS.2 (fun y hy => by
    obtain ⟨p, -, h⟩ := C.ans y s t hy hS.2
    exact Ends.mono (fun z k ⟨a, h1, h2⟩ => ⟨by beta_reduce; omega, ⟨a, h1.1.symm⟩, h1.2⟩) (ends_at h _)) ⟨writes_le (C.room s t hS.2) (hD s t hS.2), fun y hy =>
      Ends.mono (fun _ _ ⟨_, u, _⟩ => u.2.2) (ends_at (C.host y s t hy.1 hy.2 hS.2) 0)⟩) i hi)) hT, fun i hi σ' h s hρ φ hφ => ?_⟩
  have := H.2 i hi σ' h s hρ φ hφ
  rw [zero_mul, run_hosted] at this
  have e₁ := ((Alike.bind_right (P.first i) fun y => (narrow_serve P.host y.2 (hA y.1).1).bind_left (fun r => P.last r.1 r.2)).lawWith_eq h s)
  let L : Layer I R α I' R' α' := M.layer (library g more) o
  have e₂ : lawWith h ((M.layer (library g more) (fun x : {x // bad x = false} => o x.1) : Layer I _ α I' R' α').run (fun i => narrow bad (A i)) i) s =
      lawWith h (L.run A i) s :=
    ((((Alike.bind_right (L.first i) fun y => (narrow_serve L.host y.2 (hA y.1).1).bind_left (fun r => L.last r.1 r.2)).serve_left
      (keeps L.ν) fun _ => none).fmap Prod.fst).lawWith_eq h s :)
  exact (e₂ ▸ e₁ ▸ this :)
end
/-- The same steps on another port, where `ι` makes each call. -/
def Plays.via {Q'' : Type} {R'' : Q'' → Type} (P : Plays I Q R α I' Q' R' α') (ι : (x : Q') → Prog Q'' R'' (R' x)) : Plays I Q R α I' Q'' R'' α' :=
  ⟨P.σ, fun i => (P.first i).via ι, fun x s => (P.host x s).via ι, fun a s => (P.last a s).via ι, P.S⟩
theorem Cert.via {Q'' : Type} {R'' : Q'' → Type} {J : Port Q' R'} {J' : Port Q'' R''} {ι : (x : Q') → Prog Q'' R'' (R' x)} (C : Cert J M P o fine good φ z f τ out room)
    (h : ∀ {β γ : Type} {T : β → γ → ℕ → Prop} {p : Prog Q' R' β} {m : Cost.Run γ}, Sim 0 J T p m → Sim 0 J' T (p.via ι) m) :
    Cert J' M (P.via ι) o fine good φ z f τ out room :=
  ⟨fun i => ⟨h (C.first i).out⟩, fun y s t hy hs => let ⟨p, e, a⟩ := C.ans y s t hy hs; ⟨p.via ι, (congrArg (Prog.via ι) e).trans (Common.via_map ..), ⟨h a.out⟩⟩,
    fun y s t hy hf hs => ⟨h (C.host y s t hy hf hs).out⟩, fun a s t hs => ⟨h (C.last a s t hs).out⟩, C.room⟩

theorem Cert.mono {J : Port Q' R'} (C : Cert J M P o fine good φ z f τ out room) {fine' : Q → Prop} {f' τ' : Q → ℕ} (h₀ : ∀ y, fine' y → fine y)
    (h₁ : ∀ y, ¬ o y → fine' y → f y ≤ f' y) (h₂ : ∀ y, o y → τ y ≤ τ' y) : Cert J M P o fine' good φ z f' τ' out room :=
  ⟨C.first, fun y s t hy hs => let ⟨p, e, a⟩ := C.ans y s t hy hs; ⟨p, e, a.mono (fun _ _ => id) (h₂ y hy)⟩,
    fun y s t hy hf hs => (C.host y s t hy (h₀ y hf) hs).mono (fun _ _ => id) (h₁ y hy hf), C.last, C.room⟩
theorem Cert.wider {J : Port Q' R'} (C : Cert J M P o fine good φ z f τ out room) {room' : P.σ → ℕ} (h : ∀ s, room s ≤ room' s) : Cert J M P o fine good φ z f τ out room' :=
  ⟨C.first, C.ans, C.host, C.last, fun s t u => writes_le (C.room s t u) (h s)⟩
omit [Data Q] [∀ x, Data (R x)] in
theorem calls_alike {q : Q → Bool} {p p' : Prog Q R β} (h : Alike p p') : ∀ n, Law.Calls q p n ↔ Law.Calls q p' n := by
  induction h with
  | ret a => exact fun _ => .rfl
  | ask x _ ih => exact fun n => and_congr_right fun _ => forall_congr' fun r => ih r _
  | map q f _ ih =>
    refine fun n => ⟨fun h c hc => ?_, fun h b hb => (ih b hb n).2 (h _ ((PMF.mem_support_map_iff _ _ _).2 ⟨b, hb, rfl⟩))⟩
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
    exact (ih b hb n).1 (h b hb)
  | sure b k => exact fun n => ⟨fun h => h b (by simp), fun h c hc => (show c = b by simpa using hc) ▸ h⟩
  | split q f k =>
    refine fun n => ⟨fun h b hb c hc => h c ((PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hc⟩), fun h c hc => ?_⟩
    obtain ⟨b, hb, hc⟩ := (PMF.mem_support_bind_iff _ _ _).1 hc
    exact h b hb c hc
  | symm _ ih => exact fun n => (ih n).symm
  | trans _ _ ih ih' => exact fun n => (ih n).trans (ih' n)
/-- A program that makes no call outside `q` runs on the port that allows these calls alone. -/
theorem Sim.within {J J' : Port Q' R'} {q : Q' → Bool} (hJ : ∀ x u, J.call x u → q x = false → J'.call x u) (hr : J'.reply = J.reply) (hf : J'.fee = J.fee)
    {T : β → γ → ℕ → Prop} {p : Prog Q' R' β} {m : Cost.Run γ} (h : Sim 0 J T p m) : Law.Calls q p 0 → Sim 0 J' T p m := by
  induction h with
  | ret h => exact fun _ => .ret h
  | @ask T x u k k' hc _ ih =>
    intro e
    have z : q x = false := not_bad e.1
    exact .ask (hJ x u hc z) fun r w a => hf ▸ ih r w (hr ▸ a) (by have := e.2 r; rwa [z] at this)
  | @draw _ _ _ l _ _ C b hC _ ih =>
    refine fun e => .draw C b hC fun z hz => ih z hz (e _ (by_contra fun u => ?_))
    have a := hC l.support
    rw [zero_mul, add_zero, (l.toOuterMeasure_apply_eq_one_iff _).2 subset_rfl] at a
    have one : (C.map Prod.fst).toOuterMeasure l.support = 1 := le_antisymm ((PMF.toOuterMeasure _).mono (Set.subset_univ _) |>.trans_eq
      ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _))) a
    exact u ((PMF.toOuterMeasure_apply_eq_one_iff _ _).1 one ((PMF.mem_support_map_iff ..).2 ⟨z, hz, rfl⟩))
  | alike h h' _ ih => exact fun e => .alike h h' (ih ((calls_alike h.1 0).1 e))
/-- What each step keeps may be added to the relation on states. -/
theorem Cert.keep {J : Port Q' R'} (C : Cert J M P o fine good φ z f τ out room) (Inv : P.σ → Prop) (h₁ : ∀ i, Leaves (fun y => Inv y.2) (P.first i))
    (h₂ : ∀ y s, ¬ o y → Inv s → Leaves (fun r => Inv r.2) (P.host y s)) :
    Cert J M { P with S := fun s t => P.S s t ∧ Inv s } o fine good φ z f τ out room :=
  ⟨fun i => ⟨((C.first i).out.leaves (h₁ i)).mono fun _ _ _ ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨⟨a, b, d⟩, c⟩⟩, fun y s t hy hs => C.ans y s t hy hs.1,
    fun y s t hy hf hs => ⟨((C.host y s t hy hf hs.1).out.leaves (h₂ y s hy hs.2)).mono fun _ _ _ ⟨⟨⟨⟨a, b⟩, e⟩, c⟩, d⟩ => ⟨⟨⟨a, b, d⟩, e⟩, c⟩⟩,
    fun a s t hs => C.last a s t hs.1, fun s t hs => C.room s t hs.1⟩

/-! ## A layer over a solver -/
section
variable [Data Z] [∀ x, Data (V x)]
/-- The moves of a solver and further oracles, as a port. A move that is no query leaves a credit `Γ`. -/
def movePort (V : Z → Type) [∀ x, Data (V x)] (o : Q → Bool) (fine : Q → Prop) (good : (x : Q) → R x → Prop) (b : ℕ) (f τ : Q → ℕ) (ζ : Z → ℕ) (Γ : ℕ) : Port (Q ⊕ Z) (Two R V) where
  call x u := u = .inl (code x) ∧ ∀ y, x = .inl y → o y ∨ fine y
  reply | .inl y, r, w => sized b (α := R y) r w ∧ (¬ o y → good y r) | .inr y, r, w => w = code (α := V y) r
  fee | .inl y => if o y then τ y + 50 else f y + 50 + Γ | .inr y => ζ y + 50
def Plays.mid (P : Plays I Q R α I' Q' R' α') (lo : (z : Z) → Prog Q' R' (V z)) : (x : Q ⊕ Z) → P.σ → Prog Q' R' (Two R V x × P.σ)
  | .inl y, s => P.host y s | .inr y, s => (·, s) <$> lo y
/-- The code gives 0 exactly if the bit is not set. -/
def Tells (v : Val) (b : Bool) (c : Code) : Prop := ∃ w n, run lib c v = pure (w, n) ∧ n ≤ 18 ∧ (w = num 0 ↔ ¬ b)
/-- On (the code of a call, the state). `test` tells queries from other moves, and `c` calls a further oracle. -/
def midCode (M : Reduction) (test c : Code) : Code := .ite (.comp .fst .fst) (.pair (.comp c .fst) .snd)
  (.comp (.ite (.comp test .fst) (.pair M.ans .snd) M.host) (.pair (.comp .snd .fst) .snd))
variable {J : Port Q' R'} {lo : (z : Z) → Prog Q' R' (V z)} {test c : Code} {ζ : Z → ℕ}
theorem mid_hosts (C : Cert J M P o fine good φ z f τ out room) (hb : z.ρ ≤ z.b) (ht : ∀ y : Q, Tells (code y) (o y) test)
    (hc : ∀ y, Ex lib 0 J (pair (num 1) (code y)) (lo y) asCode c (ζ y)) (Γ : ℕ) (t₀ : Val) :
    Hosts lib 0 (movePort V o fine good z.b f τ ζ Γ) J (fun k s t => P.S s t ∧ ∃ j, k = j * Γ ∧ (t = t₀ ∨ φ.Writes keyBits t₀ t (j * (2 * z.w))))
      (P.mid lo) (midCode M test c) where
  pass _ _ _ h := nomatch h.1
  call x v s t k e hs := by
    obtain rfl : v = code x := Sum.inl.inj e.1
    obtain ⟨hs, j, rfl, wr⟩ := hs
    have still {δ : Type} {p : Prog Q' R' δ} {r : Rep δ} {v c n} (h : Ex lib 0 J (pair v t) p r c n) : Ex lib 0 J (pair v t) ((·, s) <$> p)
        (fun y u => r y.1 u.fst ∧ y.2 = s ∧ u.snd = t) (.pair c .snd) (n + 2) :=
      ⟨(h.out.maps (·, s) fun y => (pair y.1 t, y.2 + 1 + 1)).mono (by rintro _ _ i ⟨o, z, ⟨u, u'⟩, rfl, rfl⟩; exact ⟨⟨u, rfl, rfl⟩, by simp only; omega⟩)⟩
    rcases x with y | y
    · obtain ⟨w, n, r₀, hn, hw⟩ := ht y
      have r : run lib (.comp test .fst) (pair (code y) t) = pure (w, 1 + n + 1) := by
        change Prog.bind (run lib test (code y)) _ = _; rw [r₀]; rfl
      by_cases hy : o y
      · obtain ⟨p, e', a⟩ := C.ans y s t hy hs
        have b := ex_zero (c := .comp .fst .fst) (t := .pair (.comp c .fst) .snd) (v := pair (code (.inl y : Q ⊕ Z)) t) (k := 3) rfl
          ((ex_pos (e := M.host) r (fun e => hw.1 e hy) (still a)).after (c' := .pair (.comp .snd .fst) .snd) (k := 5) rfl)
        change Sim _ _ _ (P.host y s) _
        rw [e']
        exact b.out.mono fun y' u i ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨sized_le hb h1, fun h => absurd hy h⟩, j * Γ, ⟨h2 ▸ h3 ▸ hs, j, rfl, h3 ▸ wr⟩, by
          simp only [movePort, hy, if_true]; omega⟩
      · have e0 : w = num 0 := hw.2 hy
        have b := ex_zero (c := .comp .fst .fst) (t := .pair (.comp c .fst) .snd) (v := pair (code (.inl y : Q ⊕ Z)) t) (k := 3) rfl
          ((ex_zero (t := .pair M.ans .snd) (e0 ▸ r) (C.host y s t hy ((e.2 y rfl).resolve_left hy) hs)).after (c' := .pair (.comp .snd .fst) .snd) (k := 5) rfl)
        exact b.out.mono fun y' u i ⟨⟨⟨h1, h2⟩, h3, h5⟩, h4⟩ => ⟨⟨h1, fun _ => h3⟩, (j + 1) * Γ, ⟨h2, j + 1, rfl, .inr (wr.elim
          (fun e => writes_le (e ▸ h5) (by rw [Nat.succ_mul]; omega)) fun a => writes_le (writes_trans a h5) (Nat.succ_mul ..).ge)⟩, by
            simp only [movePort, hy, Bool.false_eq_true, if_false, Nat.succ_mul]; omega⟩
    · exact (ex_pos (c := .comp .fst .fst) (w := num 1) (k := 3) rfl (by simp) (still ((hc y).after (c' := .fst) (k := 1) rfl))).out.mono
        fun y' u i ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, j * Γ, ⟨h2 ▸ h3 ▸ hs, j, rfl, h3 ▸ wr⟩, by simp only [movePort]; omega⟩
variable {I₁ Q₁ α₁ : Type} {R₁ : Q₁ → Type} [Data I₁] [Data Q₁] [∀ x, Data (R₁ x)] [Data α₁]
/-- The layer `U` served by the solver `P`. -/
def Plays.on (U : Plays I₁ Q₁ R₁ α₁ I (Q ⊕ Z) (Two R V) α) (P : Plays I Q R α I' Q' R' α') (lo : (z : Z) → Prog Q' R' (V z)) : Plays I₁ Q₁ R₁ α₁ I' Q' R' α' where
  σ := U.σ × P.σ
  first i := P.first i >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (U.first y.1).serve (P.mid lo) y.2
  host x s := (fun r => (r.1.1, r.1.2, r.2)) <$> (U.host x s.1).serve (P.mid lo) s.2
  last a s := (U.last a s.1).serve (P.mid lo) s.2 >>= fun r => P.last r.1 r.2
  S s t := ∃ u w, t = pair u w ∧ U.S s.1 u ∧ P.S s.2 w
omit [Data Q] [∀ x, Data (R x)] [Data α] [Data I] [Data I'] [Data α'] [Data Z] [∀ x, Data (V x)] [Data I₁] [Data Q₁] [∀ x, Data (R₁ x)] [Data α₁] in
theorem run_on (U : Plays I₁ Q₁ R₁ α₁ I (Q ⊕ Z) (Two R V) α) (A : I₁ → Prog Q₁ R₁ α₁) (i : I') :
    (U.on P lo).run A i = P.first i >>= fun y => (U.run A y.1).serve (P.mid lo) y.2 >>= fun r => P.last r.1 r.2 := by
  simp only [Plays.run, Plays.on, LawfulMonad.bind_assoc, bind_map_left, Common.serve_seq, Common.serve_serve_pair U.host]
/-- The code of a layer, on a port of moves with the credit `Γ`. A move of the layer makes at most `n` moves below. -/
structure Over (K : ℕ → Port (Q ⊕ Z) (Two R V)) (N : Reduction) (U : Plays I₁ Q₁ R₁ α₁ I (Q ⊕ Z) (Two R V) α) (o : Q₁ → Bool) (fine : Q₁ → Prop)
    (good : (x : Q₁) → R₁ x → Prop) (ψ : Shape) (z : Sizes) (n : ℕ) (f : Q₁ → ℕ) (out : α₁ → ℕ) (next : α₁ → α → Prop) (room : U.σ → ℕ) : Prop where
  first : ∀ i, Ex lib 0 (K 0) (code i) (U.first i) (both (sized z.b) U.S) N.first z.n₀
  host : ∀ Γ y s t, ¬ o y → fine y → U.S s t → Ex lib 0 (K Γ) (pair (code y) t) (U.host y s)
    (fun r u => both (sized z.b) U.S r u ∧ good y r.1 ∧ ψ.Writes keyBits t u.snd z.w) N.host (f y + n * Γ)
  last : ∀ a s t, U.S s t → Ex lib 0 (K 0) (pair (code a) t) (U.last a s) (fun x w => w = code x ∧ next a x) N.last (out a)
  room : ∀ s t, U.S s t → ψ.Writes keyBits (num 0) t (room s)
abbrev shaped : Code := .pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)
abbrev turned : Code := .pair (.pair .fst (.comp .fst .snd)) (.comp .snd .snd)
/-- The program for the layer over the solver, with the routine `ans` for queries. -/
def stacked (N M : Reduction) (test c ans : Code) : Reduction := ⟨.comp shaped (.comp (.serve N.first (midCode M test c)) M.first), ans,
  .comp shaped (.comp (.serve N.host (midCode M test c)) turned), .comp M.last (.comp (.serve N.last (midCode M test c)) turned)⟩
theorem size_stacked (N M : Reduction) (test c ans : Code) : (stacked N M test c ans).size ≤ N.size + 4 * M.size + 3 * (test.size + c.size) + ans.size + 200 := by
  simp only [stacked, midCode, Reduction.size, Code.size]; omega
theorem Cert.over [Data Q'] [∀ x, Data (R' x)] [Inj Q'] (C : Cert (wireAt ρ R' g more) M P o fine good φ z f τ out room) (hb : z.ρ ≤ z.b)
    (ht : ∀ y : Q, Tells (code y) (o y) test) (hc : ∀ y, Ex lib 0 (wireAt ρ R' g more) (pair (num 1) (code y)) (lo y) asCode c (ζ y))
    (hφ : ∀ t, φ.Writes keyBits t t z.w) {N U o₁ fine₁ good₁ ψ z₁ n f₁ out₁ next room₁} {ans : Code} {τ₁ : Q₁ → ℕ} {out₂ : α₁ → ℕ}
    (D : Over (α₁ := α₁) (I₁ := I₁) (R₁ := R₁) (movePort V o fine good z.b f τ ζ) N U o₁ fine₁ good₁ ψ z₁ n f₁ out₁ next room₁)
    (hn : ∀ a x, next a x → out x + (code a).size + out₁ a + 20 ≤ out₂ a) (hn' : ∀ a, out₁ a + 20 ≤ out₂ a)
    (ha : ∀ y s t, o₁ y → (U.on P lo).S s t → ∃ p, (U.on P lo).host y s = (·, s) <$> p ∧ Ex lib 0 (wireAt ρ R' g more) (pair (code y) t) p (sized z₁.ρ) ans (τ₁ y)) :
    Cert (wireAt ρ R' g more) (stacked N M test c ans) (U.on P lo) o₁ fine₁ good₁ (node ψ φ) ⟨z.n₀ + z₁.n₀ + 20, z₁.b, z₁.ρ, z₁.w + (2 * n + 1) * z.w + 1⟩
      (fun y => f₁ y + 30) τ₁ out₂ fun s => room₁ s.1 + room s.2 + 1 := by
  have H := mid_hosts (V := V) (lo := lo) C hb ht hc
  refine ⟨fun i => ?_, ha, fun y s t hy hf ⟨u, w, e, h₁, h₂⟩ => ⟨?_⟩, fun a s t ⟨u, w, e, h₁, h₂⟩ => ?_, fun s t ⟨u, w, e, h₁, h₂⟩ =>
    e ▸ ⟨room₁ s.1, Nat.lt_succ_of_le (Nat.le_add_right ..), D.room _ _ h₁, writes_le (C.room _ _ h₂) (by omega)⟩⟩
  · have one := ex_chain (C.first i) (m' := z₁.n₀ + 1) (r' := fun r v => both (sized z₁.b) U.S r.1 v.fst ∧ P.S r.2 v.snd) fun y w ⟨p₁, p₂⟩ =>
      ((ex_served (H 0 w.snd) (D.first y.1) (k := 0) ⟨p₂, 0, rfl, .inl rfl⟩).shift (v' := w) (by rw [run_serve, run_serve, p₁.1]; rfl)).mono
        (fun _ _ ⟨a, _, _, ⟨b, _⟩, _⟩ => ⟨a, b⟩) le_rfl
    have two := ex_chain (k := fun r => pure (r.1.1, r.1.2, r.2)) (r' := both (sized z₁.b) (U.on P lo).S) (c' := shaped) (m' := 9) one
      fun r v ⟨⟨q₁, q₂⟩, q₃⟩ => Nilas.ex_pure ⟨_, _, rfl, ⟨q₁, _, _, rfl, q₂, q₃⟩, le_rfl⟩
    rw [LawfulMonad.bind_assoc] at two
    exact two.mono (fun _ _ => id) (by dsimp only; omega)
  · subst e
    have move (Γ : ℕ) : Ex lib 0 (wireAt ρ R' g more) (pair (code y) (pair u w)) ((U.on P lo).host y s) (fun r v => (both (sized z₁.b) (U.on P lo).S r v ∧ good₁ y r.1 ∧
        ψ.Writes keyBits u v.snd.fst z₁.w) ∧ ∃ j, j * Γ ≤ f₁ y + n * Γ + 1 ∧ (v.snd.snd = w ∨ φ.Writes keyBits w v.snd.snd (j * (2 * z.w)))) (stacked N M test c ans).host (f₁ y + 30 + n * Γ) :=
      (ex_chain (k := fun r => pure (r.1.1, r.1.2, r.2)) (c' := shaped) (m' := 9)
        ((ex_served (H Γ w) (D.host Γ y s.1 u hy hf h₁) (k := 0) ⟨h₂, 0, (Nat.zero_mul _).symm, .inl rfl⟩).after (c' := turned) (k := 9) rfl)
        fun r v ⟨⟨⟨q₁, q₂⟩, q₇, q₈⟩, _, k, ⟨q₅, j, e, q₉⟩, q₆⟩ => Nilas.ex_pure ⟨_, _, rfl, ⟨⟨⟨q₁, _, _, rfl, q₂, q₅⟩, q₇, q₈⟩, j, by omega, q₉⟩, le_rfl⟩).mono
        (fun _ _ => id) (by omega)
    have far := Ends.mono (P' := fun v _ => φ.Writes keyBits w v.1.snd.snd ((2 * n + 1) * z.w)) (fun v _ ⟨_, ⟨_, j, l, wr⟩, _⟩ => by
      have few : j ≤ n := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (a := f₁ y + 2) (by rw [Nat.succ_mul]; omega))
      have := Nat.mul_le_mul_right (2 * z.w) few
      have e₀ : (2 * n + 1) * z.w = n * (2 * z.w) + z.w := by ring
      exact wr.elim (fun e => by rw [e]; exact writes_le (hφ w) (by omega)) fun a => writes_le a (by omega))
      (ends_at (move (f₁ y + 2)) 0)
    rw [run_library] at far
    exact (Sim.alongside (move 0).out 0 far).mono fun r v j ⟨⟨⟨⟨a, b, c⟩, _⟩, d⟩, e⟩ =>
      ⟨⟨a, b, z₁.w, by dsimp only; omega, c, writes_le e (by dsimp only; omega)⟩, by omega⟩
  · subst e
    have big : ∀ x, next a x → out x ≤ out₂ a - out₁ a - 20 := fun x h => by have := hn a x h; omega
    by_cases c₀ : out₁ a + 20 ≤ out₂ a
    · exact (ex_chain (m' := out₂ a - out₁ a - 20) ((ex_served (H 0 w) (D.last a s.1 u h₁) (k := 0) ⟨h₂, 0, rfl, .inl rfl⟩).after (c' := turned) (k := 9) rfl)
        fun r v ⟨⟨q₁, q₂⟩, q₃, _, ⟨q₄, _⟩, _⟩ => by
          rw [q₃, q₁]
          exact (C.last r.1 r.2 _ q₄).mono (fun _ _ u => ⟨u.1, by have := u.2; have := hn a _ q₂; omega⟩) (big _ q₂)).mono (fun _ _ => id) (by omega)
    · exact absurd (hn' a) c₀
end
end Cost.Range
