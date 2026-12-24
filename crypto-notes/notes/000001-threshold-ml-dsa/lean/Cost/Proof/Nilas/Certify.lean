import Cost.Proof.Nilas.Plan
import Cost.Proof.Gyre.Gap
/-! # From code for four steps to a counted reduction -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
open Cost.Gyre (up' low' hosted run_hosted)
variable {Q' I' α' β γ σ : Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)] {P : Params} {L g : ℕ}

instance : Faithful (Move P (stock L)) := ⟨fun x y e => by
  cases x <;> cases y <;> first
    | (have h : (_ : ℕ) = _ := num.inj (pair.inj e).1; simp at h; done)
    | (have h := code_inj (pair.inj e).2; simp only [Prod.mk.injEq] at h; simp [h])⟩
def extra (ζ : ℕ → ℕ) (v : Val) : ℕ := if v.fst = num 1 then ζ v.size else 0
theorem extra_zero (v : Val) : extra (fun _ => 0) v = 0 := ite_self _
/-- Calls go by their codes, replies have at most `2^16` bits, and a call is charged its toll. -/
def wired (R' : Q' → Type) [∀ x, Data (R' x)] (g : ℕ) (ζ : ℕ → ℕ) : Port Q' R' where
  call x u := u = .inl (code x)
  reply x r w := w = code r ∧ w.size ≤ 2 ^ 16
  fee x := toll g (code x).size + extra ζ (code x)
abbrev wire (R' : Q' → Type) [∀ x, Data (R' x)] (g : ℕ) : Port Q' R' := wired R' g fun _ => 0
theorem fee_wire (x : Q') : (wire R' g).fee x = toll g (code x).size := by simp only [wired, extra_zero, Nat.add_zero]
theorem charged_zero (g : ℕ) : charged g (fun _ => 0) = (prices g).library := by
  simp only [charged, ite_self]; congr 1; funext u; cases u <;> rfl
theorem run_charged (g ζ) (c : Code) : run (charged g ζ) c = run lib c := by
  induction c with
  | pair f g ih ih' | comp f g ih ih' | serve f g ih ih' => funext v; simp only [run, ih, ih']
  | ite c t e ih ih' ih'' => funext v; simp only [run, ih, ih', ih'']
  | loop c ih => funext v; simp only [run, ih]
  | draw j | keep j => funext v; cases j <;> rfl
  | _ => rfl
variable {ζ : ℕ → ℕ}
theorem toll_is (g n : ℕ) : toll g n = g * (n / 1088 + 61) := by simp only [toll, Oracles.toll, prices]; congr 1
theorem toll_up (g : ℕ) {a b : ℕ} (h : a ≤ b) : toll g a ≤ toll g b := (prices g).toll_mono h
/-- The price at which an upper layer is charged. -/
abbrev above (g : ℕ) : ℕ := 3 * g + 2 ^ 14
theorem toll_over (g n : ℕ) : 2 * toll g (n + 1088) + 15 * n + 2 ^ 16 ≤ toll (above g) n := by
  rw [toll_is, toll_is, Nat.add_div_right _ (by decide)]
  have : n < 1088 * (n / 1088 + 1) := by omega
  generalize n / 1088 = k at *
  nlinarith
theorem toll_above (g n : ℕ) : toll (above g) n ≤ 3 * toll g n + 16 * n + 2 ^ 20 := by
  rw [toll_is, toll_is]
  have : 1088 * (n / 1088) ≤ n := by omega
  generalize n / 1088 = k at *
  nlinarith
abbrev onPoints (P : Params) [Ok P] (L g : ℕ) : Oracles := points L (Ok.b (P := P)).2 g
theorem lifted_wire {T : β → γ → ℕ → Prop} {p : Prog Q' R' β} {m : Cost.Run γ} (h : Sim 0 (wired R' g ζ) T p m) :
    Sim 0 (low' (charged g ζ) R') T (p.via (up' R')) m := by
  induction h with
  | ret h => exact .ret h
  | @ask T x u k k' hc _ ih => exact Sim.ask (J := low' (charged g ζ) R') (x := Sum.inl x) hc fun r w hr => ih r w hr
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
theorem wire_grounded : Grounded (charged g ζ) R' (2 ^ 16) (wired R' g ζ) := fun x _ e =>
  ⟨e ▸ le_rfl, .inl ⟨x, e, fun r hr => ⟨r, rfl, hr⟩⟩⟩
theorem sim_wire {O : Oracles} (e : O.ρ = 2 ^ 16) {T : β → γ → ℕ → Prop} {p : Prog O.Q O.R β} {m : Cost.Run γ} (h : Sim 0 O.port T p m) :
    Sim 0 (wire O.R O.g) T p m := by
  induction h with
  | ret h => exact .ret h
  | @ask T x u k k' hc _ ih =>
    have f : (wire O.R O.g).fee x = O.port.fee x := by rw [fee_wire]; simp only [Oracles.port, toll, Oracles.toll, prices, e]
    exact Sim.ask (J := wire O.R O.g) hc fun r w hr => f ▸ ih r w hr.1
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike h h' ih
theorem ex_wire {O : Oracles} (h : O.ρ = 2 ^ 16) {v p} {r : Rep β} {c n} (e : Ex lib 0 O.port v p r c n) : Ex lib 0 (wire O.R O.g) v p r c n :=
  ⟨sim_wire h e.out⟩
theorem ends_charged {v p} {r : Rep β} {c n} [Inj Q'] (e : Ex lib 0 (wired R' g ζ) v p r c n) (u : ℕ) :
    Ends R' (charged g ζ) (2 ^ 16) (fun y k => ∃ a, r a y.1 ∧ y.2 + k ≤ n + u) (run (charged g ζ) c v) u :=
  run_charged g ζ c ▸ Ends.mono (fun y k ⟨a, j, ⟨h1, h2⟩, h3⟩ => ⟨a, h1, by omega⟩) (e.out.ends wire_grounded u)
theorem ends_of {v p} {r : Rep β} {c n} [Inj Q'] (e : Ex lib 0 (wire R' g) v p r c n) (u : ℕ) :
    Ends R' (prices g).library (2 ^ 16) (fun y k => ∃ a, r a y.1 ∧ y.2 + k ≤ n + u) (run (prices g).library c v) u := charged_zero g ▸ ends_charged e u
theorem charged_two {Q α : Type} {R : Q → Type} {o bad big : Q → Bool} {fee : Q → ℕ} {out : α → ℕ} {F : α → Prop} {f f' b : ℕ}
    (hf : ∀ x, ¬ o x → ¬ bad x → fee x ≤ f + if big x then f' else 0) (hb : ∀ a, F a → out a ≤ b) : ∀ {p : Prog Q R α} {n c : ℕ},
    p.Calls (!o ·) n → Law.Calls big p c → Law.Calls bad p 0 → Leaves F p → Charged o fee out p (n * f + c * f' + b)
  | .ret a, _, _, _, _, _, h => (hb a h).trans (Nat.le_add_left _ _)
  | .draw _ _, _, _, h, h', h'', u => fun c hc => charged_two hf hb (h c) (h' c hc) (h'' c hc) (u c)
  | .ask x k, n, c, ⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, u => by
    have nb : bad x = false := by cases hx : bad x <;> simp_all
    simp only [nb, Bool.toNat_false, Nat.sub_zero] at h6
    change ite _ _ _
    split_ifs with hx
    · simp only [hx, Bool.not_true, Bool.toNat_false, Nat.sub_zero] at h2
      exact fun r => (charged_two hf hb (h2 r) (h4 r) (h6 r) (u r)).mono (by have := Nat.mul_le_mul_right f' (Nat.sub_le c (big x).toNat); omega)
    · simp only [hx, Bool.not_false, Bool.toNat_true] at h1 h2
      have := hf x hx (by simp [nb])
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have next := fun r => charged_two hf hb (h2 r) (h4 r) (h6 r) (u r)
      cases e : big x <;> simp only [e, Bool.toNat_false, Bool.toNat_true, Nat.sub_zero, Nat.add_sub_cancel, if_true, Bool.false_eq_true, if_false] at *
      · exact ⟨by rw [Nat.succ_mul]; omega, fun r => (next r).mono (by rw [Nat.succ_mul]; omega)⟩
      · obtain ⟨c, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
        exact ⟨by rw [Nat.succ_mul, Nat.succ_mul]; omega, fun r => (next r).mono (by rw [Nat.add_sub_cancel, Nat.succ_mul, Nat.succ_mul]; omega)⟩
theorem plain_marked {m : Val → Bool} : ∀ {p : Cost.Run β} {k}, Law.Plain (Sum.elim m fun _ => true) p k → Below p →
    Law.Plain (Sum.elim m fun _ => false) p k
  | .ret _, _, _, _ => trivial
  | .ask (.inl _) _, _, h, u => ⟨h.1, h.2.1, fun r => plain_marked (h.2.2 r) (u.2 r)⟩
  | .ask (.inr _) _, _, _, u => nomatch u.1
variable [Data I'] [Data α'] [Nonempty α']
theorem pointwise_marked (M : Reduction) {k : ℕ} {m} (h : Cost.Plain m M.ans k) (hs : M.ans.simple) {below : Q' → Bool}
    (hm : ∀ y : Q', m (code y) → below y) : Law.Pointwise Move.isOracle (Sum.elim below fun _ => false) k
      (around (L := L) (P := P) R' g M I' α').host := fun x s hx => by
  refine ⟨(fun r => decode r.1) <$> link (prices g).library M.ans (pair (code x) s), plain_map _ ?_, ?_⟩
  · rw [link_eq]
    refine plain_via (fun u hu => ?_) (plain_marked (h.out _ _) (below_run _ _ hs _))
    rcases u with u | u
    · rw [down]; split_ifs with e
      exacts [⟨hm _ (e.choose_spec.symm ▸ hu), Nat.one_pos, fun _ => trivial⟩, trivial]
    · cases hu
  · exact (if_pos hx).trans (bind_bind (link _ M.ans (pair (code x) s)) (fun r => .ret (decode r.1)) fun a => .ret (a, s)).symm
/-- The price of a classical query of `j` bits. -/
def queryFee (g j : ℕ) : ℕ := 2 * toll g (j + 2 ^ 10) + 7 * j + 2 ^ 16
variable [Faithful Q'] [Faithful α']
variable {first : I' → Prog Q' R' (((Rho × Mat) × List (stock L).PK) × σ)} {host : (x : Move P (stock L)) → σ → Prog Q' R' (Seen x × σ)}
  {last : Output (stock L) → σ → Prog Q' R' α'} {S : Rep σ} {M : Reduction} {x : Caps} {n₀ C b T : ℕ} {fee out out' : ℕ → ℕ} {ok : Val → Prop}
theorem certify_charged (h₁ : ∀ i, Ex lib 0 (wired R' g ζ) (code i) (first i) (both (sized ((x.n + 2) * 2 ^ 19)) S) M.first n₀)
    (h₂ : ∀ y s t, S s t → ∃ f, host (.point y) s = (·, s) <$> f ∧ Ex lib 0 (wired R' g ζ) (pair (code (.point y : Move P (stock L))) t) f
      (sized (2 ^ 16)) M.ans (queryFee g (code (.point y : Move P (stock L))).size))
    (h₃ : ∀ y s t, ¬ y.isOracle → S s t → Ex lib 0 (wired R' g ζ) (pair (code y) t) (host y s) (both (sized (replyBits x.U y)) S) M.host
      (fee (code y).size + if isCorrupt y then C else 0))
    (h₄ : ∀ o s t, S s t → Ex lib 0 (wired R' g ζ) (pair (code o) t) (last o s) (sized (b + 19 * (code o).size)) M.last ((o.sigs.length + 1) ^ 2 * out (code o).size + out' (code o).size))
    (hok : ∀ s t, S s t → ok t) (mono : Monotone fee) (mono' : Monotone out) (mono'' : Monotone out')
    (hT : n₀ + 2 ^ 18 + (x.qS * (fee x.w + x.w) + x.c * C + ((x.m + 1) ^ 2 * out x.o + out' x.o + b + 20 * x.o)) ≤ T)
    {A : Player L P} (hA : Capped A x) :
    M.Costs I' α' R' (charged g ζ) Move.isOracle (2 ^ 16) ((x.n + 2) * 2 ^ 19 + x.U * ((P.cap + 1) * 2 ^ 27)) A (2 ^ 18) T ok ∧
    ∀ i : I', (code i).size ≤ 2 ^ 18 → Close (2 ^ 16) 0 (first i >>= fun y => (A y.1).serve host y.2 >>= fun r => last r.1 r.2)
      ((M.layer (charged g ζ) Move.isOracle : Layer _ (Seen (L := L) (P := P)) (Output (stock L)) I' R' α').run A i) := by
  have up {δ : Type} {v p} {r : Rep δ} {c n} (e : Ex lib 0 (wired R' g ζ) v p r c n) := lifted_wire (run_charged g ζ c ▸ e.out : Sim _ _ _ _ (run (charged g ζ) c v))
  have C₀ : Certified (charged g ζ) 0 M Move.isOracle (hosted first host last) (low' (charged g ζ) R') (fun k s t => k = 0 ∧ S s t)
      (2 ^ 18) (n₀ + 2 ^ 18) ((x.n + 2) * 2 ^ 19 + x.U * ((P.cap + 1) * 2 ^ 27)) (fun y => queryFee g (code y).size + (code y).size)
      (fun y => fee (code y).size + (code y).size + if isCorrupt y then C else 0)
      fun o => (o.sigs.length + 1) ^ 2 * out (code o).size + out' (code o).size + b + 20 * (code o).size := ⟨
    fun i hi => (up (h₁ i)).mono fun y z j ⟨⟨h1, h2⟩, h3⟩ => ⟨sized_le (Nat.le_add_right _ _) h1, 0, ⟨rfl, h2⟩, by omega⟩,
    fun y s t k hy hS => by
      cases y <;> try cases hy
      obtain ⟨f, e, h⟩ := h₂ _ s t hS.2
      change Sim _ _ _ ((host _ s).via _) _
      rw [e, run_charged]
      exact lifted_wire (h.out.left (·, s) fun r z j ⟨u, u'⟩ => ⟨sized_le (by omega) u, rfl, by omega⟩),
    fun y s t k hy hS => (up (h₃ y s t hy hS.2)).mono fun r z j ⟨⟨h1, h2⟩, h3⟩ =>
      ⟨sized_le (by unfold replyBits; split_ifs <;> omega) h1, 0, ⟨rfl, h2⟩, by omega⟩,
    fun o s t k hS => (up (h₄ o s t hS.2)).mono fun r z j ⟨h1, h2⟩ => ⟨h1.1, by have := h1.2; omega⟩⟩
  have H := C₀.sound (A := A) (N := x.qS * (fee x.w + x.w) + x.c * C + ((x.m + 1) ^ 2 * out x.o + out' x.o + b + 20 * x.o)) Lands.rfl (fun z => z.elim) (fun z => z.elim)
    fun i => charged_two (fun y hy hb => by
        have e : (code y).size ≤ x.w := by simpa [hy] using hb
        have := mono e; omega) (fun o u => by
        have := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_le_add_right u.1 1) 2) (mono' u.2); have := mono'' u.2; have := u.2; omega) (hA i).1 (hA i).2.2.1 (hA i).2.2.2.1 (hA i).2.2.2.2
  refine ⟨costs_mono (H.1 _ fun k s t hS _ => hok s t hS.2) hT, fun i hi => ?_⟩
  have := H.2 i hi
  rwa [zero_mul, run_hosted] at this
theorem certify (h₁ : ∀ i, Ex lib 0 (wire R' g) (code i) (first i) (both (sized ((x.n + 2) * 2 ^ 19)) S) M.first n₀)
    (h₂ : ∀ y s t, S s t → ∃ f, host (.point y) s = (·, s) <$> f ∧ Ex lib 0 (wire R' g) (pair (code (.point y : Move P (stock L))) t) f
      (sized (2 ^ 16)) M.ans (queryFee g (code (.point y : Move P (stock L))).size))
    (h₃ : ∀ y s t, ¬ y.isOracle → S s t → Ex lib 0 (wire R' g) (pair (code y) t) (host y s) (both (sized (replyBits x.U y)) S) M.host
      (fee (code y).size + if isCorrupt y then C else 0))
    (h₄ : ∀ o s t, S s t → Ex lib 0 (wire R' g) (pair (code o) t) (last o s) (sized (b + 19 * (code o).size)) M.last ((o.sigs.length + 1) ^ 2 * out (code o).size + out' (code o).size))
    (hok : ∀ s t, S s t → Quickly L P R' g M t → ok t) (mono : Monotone fee) (mono' : Monotone out) (mono'' : Monotone out')
    (hT : n₀ + 2 ^ 18 + (x.qS * (fee x.w + x.w) + x.c * C + ((x.m + 1) ^ 2 * out x.o + out' x.o + b + 20 * x.o)) ≤ steps g P.cap L x)
    {A : Player L P} (hA : Capped A x) :
    M.Costs I' α' R' (prices g).library Move.isOracle (2 ^ 16) ((x.n + 2) * 2 ^ 19 + x.U * ((P.cap + 1) * 2 ^ 27)) A (2 ^ 18) (steps g P.cap L x) ok ∧
    ∀ i : I', (code i).size ≤ 2 ^ 18 → Close (2 ^ 16) 0 (first i >>= fun y => (A y.1).serve host y.2 >>= fun r => last r.1 r.2) ((around R' g M I' α').run A i) := by
  have := certify_charged h₁ h₂ h₃ h₄ (fun s t hS => hok s t hS ⟨fun y hy => by
    cases y <;> try cases hy
    obtain ⟨f, -, h⟩ := h₂ _ s t hS
    exact Ends.mono (fun y k ⟨a, h1, h2⟩ => ⟨by unfold queryFee toll at h2; beta_reduce; omega, ⟨a, h1.1.symm⟩, h1.2⟩) (ends_of h _), fun y hy hc =>
    Ends.mono (fun r k ⟨a, h1, _⟩ => h1.1.2.trans (by rw [replyBits, if_neg hc, Nat.add_zero])) (ends_of (h₃ y s t hy hS) 0)⟩) mono mono' mono'' hT hA
  rwa [charged_zero] at this
end Cost.Nilas
