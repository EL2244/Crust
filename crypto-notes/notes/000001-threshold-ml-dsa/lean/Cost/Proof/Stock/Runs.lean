import Cost.Proof.Stock.Host
/-! # A reduction that simulates the signer, between a first and a last program -/
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Cost.Ladder
open Classical Common Common.Ladder Val Cost.Mldsa
open Data (code)
variable {O : Oracles} {ν : (z : O.Z) → PMF (O.V z)} {I α I' α' β σ : Type}

def hosting (first : I' → Prog O.Q O.R (I × σ)) (host : (x : O.Call) → σ → Prog O.Q O.R (O.Reply x × σ))
    (last : α → σ → Prog O.Q O.R α') : Layer I O.Reply α I' O.R α' :=
  ⟨σ, Empty, Void, fun _ => .pure (), fun i => (first i).via (up O), fun x s => (host x s).via (up O), fun a s => (last a s).via (up O)⟩
theorem serve_via (host : (x : O.Call) → σ → Prog O.Q O.R (O.Reply x × σ)) (p : Prog O.Call O.Reply β) (s : σ) :
    p.serve (fun x s => (host x s).via (up O)) s = (p.serve host s).via (up O) := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (congrArg _ (funext fun r : O.Reply x × σ => ih r.1 r.2)).trans (via_bind _ _ _).symm
theorem run_hosting (first : I' → Prog O.Q O.R (I × σ)) (host) (last : α → σ → Prog O.Q O.R α') (A : I → Prog O.Call O.Reply α) (i : I') :
    (hosting first host last).run A i = first i >>= fun y => (A y.1).serve host y.2 >>= fun r => last r.1 r.2 := by
  refine .trans (congrArg (aside _) ?_) (aside_up (fun _ => .pure ()) _)
  refine .trans ?_ (via_bind _ _ _).symm
  refine congrArg (Prog.bind _) (funext fun y => .trans ?_ (via_bind _ _ _).symm)
  exact congrArg (Prog.bind · _) (serve_via host (A y.1) y.2)
/-- The simulator, with the key in its state. -/
def simul (O : Oracles) (L : ℕ) : (x : O.Call) → Instance × Written → Prog O.Q O.R (O.Reply x × Instance × Written)
  | .inl y, s => (·, s) <$> O.look s.2 y
  | .inr m, s => request O L m s
theorem simul_eq (L : ℕ) (k : Instance) (T : Written) : ∀ x, simul O L x (k, T) = (fun r => (r.1, k, r.2)) <$> simHost ν L k x T
  | .inl (.inl y) => (Functor.map_map (·, T) (fun r : Out × Written => (r.1, k, r.2)) (O.overlay T y)).symm
  | .inl (.inr z) => rfl
  | .inr m => by
    change request O L m (k, T) = Prog.bind (Prog.bind (digest (overlay ν T) _ m) fun mu => simAttempts ν k.1.2 k.2 mu T L) _
    rw [bind_bind, overlay_layered]
    refine congrArg (Prog.bind _) (funext fun mu => ?_)
    rw [simAttempts_eq]
    exact (Law.map_bind (finish T) (tries O k.1.2 k.2 mu T L) fun r => .ret (r.1, k, r.2)).symm
theorem serve_simul (L : ℕ) (k : Instance) (p : Prog O.Call O.Reply β) (T : Written) :
    p.serve (simul O L) (k, T) = (fun r => (r.1, k, r.2)) <$> p.serve (simHost ν L k) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw l f ih => exact congrArg _ (funext fun b => ih b T)
  | ask x f ih =>
    change Prog.bind (simul O L x (k, T)) _ = Prog.bind (Prog.bind (simHost ν L k x T) _) _
    rw [simul_eq (ν := ν)]
    exact (Law.map_bind _ (simHost ν L k x T) _).trans ((congrArg _ (funext fun r : O.Reply x × Written => ih r.1 r.2)).trans (bind_bind _ _ _).symm)
theorem spends_mono {Q : Type} {R : Q → Type} {F G : β → Prop} (h : ∀ a, F a → G a) : ∀ {p : Prog Q R β} {n},
    Law.Spends (fun _ => false) p n (fun a _ => F a) → Law.Spends (fun _ => false) p n fun a _ => G a
  | .ret a, _, u => h a u
  | .draw _ _, _, u => fun b hb => spends_mono h (u b hb)
  | .ask _ _, _, u => ⟨u.1, fun r => spends_mono h (u.2 r)⟩
/-- The steps of the answer to a request of n bits. -/
def Oracles.signing (O : Oracles) (L n : ℕ) : ℕ :=
  L * (594000100 + O.fix + 388 * O.slope) + (14431000 + 2 * O.fix + 16200 * O.slope + 13 * n + O.slope * n)
def simulating (L : ℕ) (hL : L < 2 ^ 32) (c c' : Code) : Reduction := ⟨c, lookCode, requestCode L hL, c'⟩
theorem size_simulating (L hL) (c c' : Code) : (simulating L hL c c').size ≤ c.size + c'.size + 41596 := by
  have := Sized.out (c := lookCode); have := Sized.out (c := requestCode L hL)
  simp only [simulating, Reduction.size]; omega
theorem request_sim (L hL) (m : Bytes) {s : Instance × Written} {tbl zs kw : Val} (h1 : Tbl s.2.length s.2 tbl) (h2 : responses s.2 zs)
    (h3 : held s.1 kw) : Sim 0 (low O) (fun y (z : Val × ℕ) g => after s tbl y z.1 ∧
      z.2 + (code (.inr m : O.Call)).size + g ≤ O.signing L (code (.inr m : O.Call)).size)
      ((request O L m s).via (up O)) (run O.library (requestCode L hL) (pair (code (.inr m : O.Call)) (pair tbl (pair zs kw)))) :=
  (lifted (request_ex L hL m h1 h2 h3).out).mono fun y z g ⟨u, u'⟩ => ⟨u, by
    have e : (code m).size ≤ (code (.inr m : O.Call)).size := by change _ ≤ _ + (code m).size + 1; omega
    have := Nat.mul_le_mul_left O.slope e
    unfold Oracles.signing; omega⟩
variable [Data α] [Data I'] [Data α'] [Nonempty α'] [Faithful α']
theorem simulates (L : ℕ) (hL : L < 2 ^ 32) {first : I' → Prog O.Q O.R (Instance × Instance × Written)}
    {last : α → Instance × Written → Prog O.Q O.R α'} {c c' : Code} {n b w qs T : ℕ} {n' : ℕ → ℕ}
    (small : ∀ i : I', (code i).size ≤ 2 ^ 18)
    (h : ∀ i, Ex O.library 0 O.port (code i) (first i) (both (sized (2 ^ 18)) fun s t => state s t ∧ s.2 = []) c n)
    (h' : ∀ a s t, state s t → Ex O.library 0 O.port (pair (code a) t) (last a s) (sized b) c' (n' (code a).size))
    (hT : ∀ k ≤ w, n + 2 ^ 18 + (qs * O.signing L w + (n' k + k + b)) ≤ T) {A : Instance → Prog O.Call O.Reply α}
    (hq : ∀ k, Law.Calls Sum.isRight (A k) qs) (hw : ∀ k, Law.Calls (fun x => x.isRight ∧ w < (code x).size) (A k) 0)
    (hA : ∀ k, Law.Spends (fun _ => false) (A k) 0 fun a _ => (code a).size ≤ w) :
    O.RunsProgrammed I' α' (simulating L hL c c') A qs T ∧ ∀ i, Ladder.Same (O.runProgrammed I' α' (simulating L hL c c') A i)
      (first i >>= fun y => (A y.1).serve (simul O L) y.2 >>= fun r => last r.1 r.2) := by
  let M := simulating L hL c c'
  have C : Certified O.library 0 M Sum.isLeft (hosting first (simul O L) last) (low O) (fun k s t => k = 0 ∧ state s t)
      (2 ^ 18) (n + 2 ^ 18) (2 ^ 18 + O.ρ) (fun y => O.toll (code y).size + 5 * (code y).size + 2 ^ 15)
      (fun x => O.signing L (code x).size) fun a => n' (code a).size + (code a).size + b := ⟨
    fun i hi => (lifted (h i).out).mono fun y z g ⟨⟨h1, h2⟩, h3⟩ =>
      ⟨⟨h1.1, h1.2.trans (Nat.le_add_right _ _)⟩, 0, ⟨rfl, h2.1⟩, by omega⟩,
    by
      rintro (y | m) s _ k hx ⟨-, tbl, zs, kw, rfl, h1, -⟩
      · exact lifted ((look_ex h1 y).out.left (·, s) fun r z g ⟨u, u'⟩ => ⟨⟨u.1, u.2.trans (Nat.le_add_left _ _)⟩, rfl, by omega⟩)
      · exact (Bool.noConfusion hx),
    by
      rintro (y | m) s _ k hx ⟨rfl, tbl, zs, kw, rfl, h1, h2, h3⟩
      · exact absurd rfl hx
      · exact (request_sim L hL m h1 h2 h3).mono fun y z g ⟨u, u'⟩ =>
          ⟨⟨u.1.1, u.1.2.trans (by omega)⟩, 0, ⟨rfl, u.2.1⟩, by omega⟩,
    fun a s t k hS => (lifted (h' a s t hS.2).out).mono fun y z g ⟨h1, h2⟩ => ⟨h1.1, by have := h1.2; omega⟩⟩
  have top : n + 2 ^ 18 + qs * O.signing L w ≤ T := by have := hT 0 (Nat.zero_le _); omega
  have charged (k) : Charged Sum.isLeft (fun x : O.Call => O.signing L (code x).size) (fun a => n' (code a).size + (code a).size + b) (A k)
      (qs * O.signing L w + (T - (n + 2 ^ 18 + qs * O.signing L w))) :=
    Charged.of_calls (fun x hx hb => by
      have e : (code x).size ≤ w := by cases x <;> simp_all
      have := Nat.mul_le_mul_left O.slope e
      unfold Oracles.signing; omega) (by simpa using hq k) (hw k)
      (spends_mono (fun a (u : (code a).size ≤ w) => by have := hT _ u; omega) (hA k))
  have G : Grounded O.library O.R O.ρ (low O) := low_grounded
  have ok (s t) (hs : state s t) (hn : s.2.length ≤ qs) : O.Programs M qs t := by
    obtain ⟨tbl, zs, kw, rfl, h1, h2, h3⟩ := hs
    exact programs_of rfl (h1.mono hn) fun x => Ends.mono (fun _ _ ⟨_, _, u, _⟩ => u.1.2.2.2) ((request_sim L hL x h1 h2 h3).ends G 0)
  have own (p : Prog O.Call O.Reply α) : ∀ (s : Instance × Written) t N j, state s t → Charged Sum.isLeft
      (fun x : O.Call => O.signing L (code x).size) (fun a => n' (code a).size + (code a).size + b) p N → ∀ i, N ≤ i →
      Law.Calls Sum.isRight p j → s.2.length + j ≤ qs →
      M.Own α' O.R O.library Sum.isLeft O.ρ (2 ^ 18 + O.ρ) (O.Programs M qs) p t i := by
    induction p with
    | ret a => exact fun s t N j hs hN i hi _ hj => ⟨ok s t hs (by omega), (C.own G (ok := fun _ => True) (fun _ _ _ _ => trivial)
        (.ret a) s t 0 N i ⟨rfl, hs⟩ hN hi).2⟩
    | draw l f ih => exact fun s t N j hs hN i hi hc hj => ⟨ok s t hs (by omega), fun y hy => ih y s t N j hs (hN y hy) i hi (hc y hy) hj⟩
    | ask x f ih =>
      refine fun s t N j hs hN i hi hc hj => ⟨ok s t hs (by omega), ?_⟩
      cases x with
      | inl y => exact fun r => ih r s t N j hs (hN r) i hi (hc.2 r) hj
      | inr m =>
        obtain ⟨tbl, zs, kw, rfl, h1, h2, h3⟩ := hs
        have a : O.signing L (code (.inr m : O.Call)).size ≤ N := hN.1
        have b' : 1 ≤ j := hc.1
        refine Ends.mono ?_ ((request_sim L hL m h1 h2 h3).ends G _)
        rintro z j' ⟨y, g, ⟨u, u'⟩, hj'⟩
        have := u.2.2.1
        exact ⟨by omega, ⟨⟨_, u.1.1.symm⟩, u.1.2.trans (by omega)⟩,
          ih _ y.2 _ (N - O.signing L (code (.inr m : O.Call)).size) (j - 1) u.2.1 (hN.2 _) _ (by omega) (hc.2 _) (by omega)⟩
  refine ⟨⟨fun i hi => Ends.mono ?_ ((lifted (h i).out).ends G _), pointwise_look rfl⟩, fun i => ?_⟩
  · rintro z j ⟨y, g, ⟨⟨h1, h2, h3⟩, h4⟩, hj⟩
    exact ⟨by omega, ⟨⟨_, h1.1.symm⟩, h1.2.trans (Nat.le_add_right _ _)⟩,
      own _ y.2 _ _ qs h2 (charged _) _ (by omega) (hq _) (by rw [h3]; simp)⟩
  · rw [← run_hosting]
    have H := (C.sound (A := A) Lands.rfl (fun z => z.elim) (fun z => z.elim) charged).2 i (small i)
    rw [zero_mul] at H
    exact (same_of_close H).symm
end Cost.Ladder
