import Gyre.Records.Late.Proof.ChainTop
/-! # The bound on luck, for an adversary behind a host that answers calls of oracles pointwise -/
noncomputable section
namespace Gyre.Records.Late.Chain
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Late.Chain (val walk note carry Code lazy_ro)
open scoped ENNReal
variable {p : Setup} {κ : Kinds p} {Q α β σ : Type} {R : Q → Type}
abbrev Up (κ : Kinds p) := Prog (In κ ⊕ Move κ) (Two In.Out fun _ => Reply κ)

theorem plain_bind {Z : Type} {V : Z → Type} {o : Z → Bool} {c : Prog Z V α} {f : α → Prog Z V β} {m n k} (hc : Law.Plain o c m)
    (hf : ∀ a, Law.Plain o (f a) n) (hk : m + n ≤ k) : Law.Plain o (c >>= f) k := by
  induction c generalizing m k with
  | ret a =>
    have mono {c : Prog Z V β} {n k} (h : Law.Plain o c n) (l : n ≤ k) : Law.Plain o c k := by
      induction c generalizing n k with
      | ret => trivial
      | draw => exact h.elim
      | ask x f ih => exact ⟨h.1, h.2.1.trans_le l, fun r => ih r (h.2.2 r) (by omega)⟩
    exact mono (hf a) (by omega)
  | draw => exact hc.elim
  | ask x g ih => exact ⟨hc.1, by have := hc.2.1; omega, fun r => ih r (hc.2.2 r) (by have := hc.2.1; omega)⟩
theorem plain_zero {Z : Type} {V : Z → Type} {o o' : Z → Bool} {c : Prog Z V α} (h : Law.Plain o c 0) (f : α → β) : Law.Calls o' (f <$> c) 0 := by
  cases c with
  | ret => trivial
  | draw => exact h.elim
  | ask => exact (Nat.lt_irrefl _ h.2.1).elim
variable (F : Format κ) {Γ : Suite} (H : Bytes → Out) (E : Rho → Mat)
theorem one_read (t : Probe (Point κ) ⊕ Empty → Bool) (ht : ∀ x, t (.inl (.ask x)) = true) (ω : Draws κ) (g) (y : In κ) (s) :
    ∃ f, Law.Plain t f (hashes (.inl y)).toNat ∧
      (answer F Γ H E plainHook ω (.inl y) s).via (carry (Y := Val κ) spot part' true g) = (·, s) <$> f := by
  cases y with
  | hash n => exact ⟨.ask (.inl (.ask (.inl n))) fun y => .ret y.1, ⟨ht _, one_pos, fun _ => trivial⟩, rfl⟩
  | kappa k sid i l => exact ⟨.ask (.inl (.ask (.inr (.inl (k, sid, i, l))))) fun y => .ret y.1, ⟨ht _, one_pos, fun _ => trivial⟩, rfl⟩
  | challenge d => exact ⟨.ask (.inl (.ask (.inr (.inr d)))) fun y => .ret y.2, ⟨ht _, one_pos, fun _ => trivial⟩, rfl⟩
  | stream k sid i l => exact ⟨.ret (g (.inl (k, sid, i, l))), trivial, rfl⟩
  | pad k sid d u i l =>
    cases k with
    | some k => exact ⟨.ret (g (.inr (some k, sid, d, u, i, l))), trivial, rfl⟩
    | none =>
      simp only [answer]
      split
      · exact ⟨.ret (g (.inr (none, sid, d, u, i, l))), trivial, rfl⟩
      · exact ⟨.ret (0 : Fq), trivial, rfl⟩
theorem many_reads (t : Probe (Point κ) ⊕ Empty → Bool) (ht : ∀ x, t (.inl (.ask x)) = true) (ω : Draws κ) (g) (s) (c : Up κ α) {j b}
    (h₁ : Law.Plain oracles c j) (h₂ : Law.Calls hashes c b) : ∃ f, Law.Plain t f b ∧
      (c.serve (answer F Γ H E plainHook ω) s).via (carry (Y := Val κ) spot part' true g) = (·, s) <$> f := by
  induction c generalizing j b with
  | ret a => exact ⟨.ret a, trivial, rfl⟩
  | draw => exact h₁.elim
  | ask x k ih =>
    rcases x with y | mv
    swap; · cases h₁.1
    obtain ⟨f, a₁, a₂⟩ := one_read (Γ := Γ) F H E t ht ω g y s
    choose f' b₁ b₂ using fun r => ih r (h₁.2.2 r) (h₂.2 r)
    refine ⟨f >>= f', plain_bind a₁ b₁ (by have := h₂.1; omega), ?_⟩
    rw [Prog.ask_eq, serve_seq, serve_call, via_bind, a₂, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext b₂)
theorem look_reads (o : Probe (Point κ) ⊕ Empty → Bool) (ω : Draws κ) (g) (y : In κ) (s) :
    ((answer F Γ H E plainHook ω (.inl y) s).via (carry (Y := Val κ) spot part' false g)).Calls o (hashes (.inl y)).toNat := by
  cases y with
  | hash n => exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  | kappa k sid i l => exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  | challenge d => exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  | stream k sid i l => trivial
  | pad k sid d u i l =>
    cases k with
    | some k => trivial
    | none => simp only [answer]; split <;> trivial
theorem calls_both (o : Probe (Point κ) ⊕ Empty → Bool) (ω : Draws κ) (g) {n : ℕ}
    (h : ∀ mv s, ((answer F Γ H E plainHook ω (.inr mv) s).via (carry (Y := Val κ) spot part' false g)).Calls o n)
    (c : Up κ α) {a b} (h₁ : c.Calls Sum.isRight a) (h₂ : c.Calls hashes b) (s) :
    ((c.serve (answer F Γ H E plainHook ω) s).via (carry (Y := Val κ) spot part' false g)).Calls o (n * a + b) := by
  induction c generalizing a b s with
  | ret => trivial
  | draw l k ih => exact fun r => ih r (h₁ r) (h₂ r) s
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_call, via_bind]
    rcases x with y | mv
    · exact ((look_reads F H E o ω g y s).bind fun r => ih r.1 (h₁.2 _) (h₂.2 _) r.2).mono (by have := h₂.1; simp; omega)
    · refine ((h mv s).bind fun r => ih r.1 (h₁.2 _) (h₂.2 _) r.2).mono ?_
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a from h₁.1)
      simp [Nat.mul_add]; omega
theorem trail_read (hF : ∀ a, NoDraw (F.code a)) (γ g) (b : Bool) (ω : Draws κ) (x s D) (hb : b = true → oracles x)
    (h : ∀ e ∈ s.1.log, Backed F γ g D e) :
    ∀ r ∈ (lawWith (trail γ g b) (answer F Γ H E plainHook ω x s) D).support, ∀ e ∈ r.1.2.1.log, Backed F γ g r.2 e := by
  rcases x with x | mv
  · intro r hr
    have : r.1.2 = s := by
      refine lawWith_leaves (P := fun y => y.2 = s) ?_ _ r hr
      cases x <;> try exact fun _ => rfl
      rename_i k _ _ _ _ _
      cases k
      · simp only [answer]; split
        exacts [fun _ => rfl, rfl]
      · exact fun _ => rfl
    rw [this]; exact fun e he => (h e he).mono (trail_grows γ g _ _ _ r hr)
  · obtain rfl : b = false := by cases b; rfl; cases hb rfl
    exact trail_answer F Γ H E γ g hF ω (.inr mv) s D h
variable {F} {names : κ.Node → Finset κ.Digest} {c ν : ℕ}
theorem chained_through (G : Γ.Good) (hK : Keeps) (ok : F.Ok names c ν) (o k : Q → Bool) (𝒜 : Prog Q R α)
    (h : (x : Q) → σ → Up κ (R x × σ)) (s₀ : σ) (a n m n₀ : ℕ) (e : ℝ)
    (hpw : ∀ x s, o x → ∃ f : Up κ (R x), h x s = (·, s) <$> f ∧ (∃ j, Law.Plain oracles f j) ∧ Law.Calls hashes f (k x).toNat)
    (hmv : ∀ x s, o x = false → (h x s).Calls Sum.isRight 1 ∧ (h x s).Calls hashes n₀) (ha : Law.Calls (fun x => !o x) 𝒜 a)
    (hn : perMove κ c + n₀ ≤ n) (hm : p.N + 1 + n₀ ≤ m) (rule : HashChain.Resists o k 𝒜 (sizes κ Γ c ν) (n * a) (m * a) e) :
    (mean (unif (Draws κ)) fun ω => mean (Env.closed.law (aside In.law ((𝒜.serve h s₀).serve (answer F Γ H E plainHook ω) (State.empty, ()))))
      fun y => Common.ind (Function.Injective ω.2 ∧ Luck Γ H E y.2.1)).toReal ≤ e := by
  have hF a := noDraw (ok.plain a)
  have hc : 1 ≤ c := by
    obtain ⟨y, hy, -⟩ := ok.root (fun _ => default) (.body [])
    exact (List.length_pos_of_mem hy).trans_le (length_reads _ (ok.plain _))
  let both (ω : Draws κ) (x : Q) (u : σ × State κ × Unit) : Code In.Out (R x × σ × State κ × Unit) :=
    (fun r => (r.1.1, r.1.2, r.2)) <$> (h x u.1).serve (answer F Γ H E plainHook ω) u.2
  let W (g : (z : Far κ) → z.Out) (w : Draws κ) := Late.Chain.relay (Y := Val κ) spot part' o (both w) (s₀, State.empty, ()) g
  have pw (t : Probe (Point κ) → Bool) (ht : ∀ x, t (.ask x) = true) (g w x s) (hx : o x) :
      ∃ f, Law.Plain (Sum.elim t fun _ => true) f (k x).toNat ∧ (W g w).answer x s = (·, s) <$> f := by
    obtain ⟨f, e₁, ⟨j, e₂⟩, e₃⟩ := hpw x s.1 hx
    obtain ⟨f', e₄, e₅⟩ := many_reads (Γ := Γ) F H E (Sum.elim t fun _ => true) ht w g s.2 f e₂ e₃
    refine ⟨f', e₄, ?_⟩
    simp only [W, Late.Chain.relay, both, e₁, hx, serve_map, via_map, e₅, Functor.map_map]; rfl
  have own (t : Probe (Point κ) → Bool) (ht : ∀ x, t (.ask x) = true) (g w) (q : Probe (Point κ) → Bool) (n n' : ℕ) (hn : n + n₀ ≤ n')
      (hq : ∀ mv s, ((answer F Γ H E plainHook w (.inr mv) s).via (carry (Y := Val κ) spot part' false g)).Calls (Sum.elim q fun _ => false) n) :
      (W g w).Fits o t q 𝒜 1 (n' * a) := by
    refine fits_of_own _ (fun x s hx => (pw t ht g w x s hx).imp fun f b => ⟨by simpa using plain_bind b.1 (f := pure) (n := 0) (fun _ => trivial) (Bool.toNat_le _), b.2⟩)
      (Engine.own_of (d := fun x => !o x) (fun x s hx => ?_) 𝒜 _ a _ ha le_rfl)
    simp only [W, Late.Chain.relay, both, hx, via_map]
    exact ((calls_both F H E _ w g hq _ (hmv x s.1 hx).1 (hmv x s.1 hx).2 s.2).mono (by simpa using hn)).map
  have all (g) : HashChain.chance (game F names Γ H E g (sizes κ Γ c ν).l) (fun w => (fun _ => ()) <$> (W g w).run 𝒜) ≤ e := by
    refine rule _ _ _ _ _ (W g) (game_ok Γ H E ok g) fun w =>
      ⟨own _ (fun _ => rfl) g w (fun _ => true) (perMove κ c) n hn fun mv s => ?_,
        own _ (fun _ => rfl) g w (fun y => (partOf y.point).isSome) (p.N + 1) m hm fun mv s => ?_, fun x s hx hk => ?_⟩
    · refine (carry_calls Γ H E g _ true c (fun _ => ⟨le_rfl, hc⟩) (fun _ => le_rfl) hc (fun a => .inl (ok.plain a)) w mv s).mono ?_
      unfold perMove most
      exact (Nat.mul_le_mul_left c (by simp; omega)).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    · exact (carry_calls Γ H E g _ false 1 (fun _ => ⟨le_rfl, by simp⟩) (fun _ => le_rfl) le_rfl (fun a => .inr ⟨rfl, hF a⟩) w mv s).mono
        (by simp [most])
    · obtain ⟨f, e₁, e₂⟩ := pw (fun _ => true) (fun _ => rfl) g w x s hx
      rw [e₂]; exact plain_zero (by simpa [hk] using e₁) _
  refine ENNReal.toReal_le_of_le_ofReal (ENNReal.toReal_nonneg.trans (all fun _ => Classical.arbitrary _)) ?_
  have e₀ (ω) : aside In.law ((𝒜.serve h s₀).serve (answer F Γ H E plainHook ω) (State.empty, ())) =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> aside In.law (𝒜.serve (both ω) (s₀, State.empty, ())) := by
    rw [serve_serve_pair]; simp only [aside, serve_map, Functor.map_map]; rfl
  simp only [e₀, Env.law_map, mean_map]
  refine bad_fixed spot part' o In.law spot_inj spot_law _ both (s₀, State.empty, ())
    (bad := fun ω s => Function.Injective ω.2 ∧ Luck Γ H E s.2.1) (win := fun g => (game F names Γ H E g (sizes κ Γ c ν).l).Wins)
    (fun ω γ g s D => Lasts F γ g ω s.2.1 ∧ ∀ e ∈ s.2.1.log, Backed F γ g D e) (fun ω γ g x s D hJ r hr => ?_)
    (fun ω γ g s D h b => h.1.wins H E ok h.2 b) (fun ω _ _ => ⟨holds_empty _ _ ω, by simp [State.empty]⟩) 𝒜 fun g => chance_mean _ _ (all g)
  obtain ⟨r', hr', rfl⟩ := mem_lawWith_map.1 hr
  clear hr
  rename' r' => r, hr' => hr
  have step (b : Bool) (y u D) (hb : b = true → oracles y) (hJ : Lasts F γ g ω u.1 ∧ ∀ e ∈ u.1.log, Backed F γ g D e) :
      ∀ r ∈ (lawWith (trail γ g b) (answer F Γ H E plainHook ω y u) D).support,
        Lasts F γ g ω r.1.2.1 ∧ ∀ e ∈ r.1.2.1.log, Backed F γ g r.2 e := fun r hr =>
    ⟨holds_step H E G hK hF γ g b ω y u D hJ.1 r hr, trail_read F H E hF γ g b ω y u D hb hJ.2 r hr⟩
  cases hx : o x
  · rw [hx] at hr
    exact lawWith_serve_inv (Inv := fun (u : State κ × Unit) D => Lasts F γ g ω u.1 ∧ ∀ e ∈ u.1.log, Backed F γ g D e)
      (fun y u D hJ => step false y u D (fun h => nomatch h) hJ) _ hJ r hr
  · obtain ⟨f, e₁, ⟨j, e₂⟩, -⟩ := hpw x s.1 hx
    rw [hx, e₁, serve_map] at hr
    obtain ⟨r', hr', rfl⟩ := mem_lawWith_map.1 hr
    clear hr
    rename' r' => r, hr' => hr
    show Lasts F γ g ω r.1.2.1 ∧ ∀ e ∈ r.1.2.1.log, Backed F γ g r.2 e
    clear e₁
    generalize s.2 = u at hr hJ
    induction f generalizing j u D with
    | ret a => rw [mem_lawWith_pure.1 hr]; exact hJ
    | draw => exact e₂.elim
    | ask y f ih =>
      rw [Prog.ask_eq, serve_seq, serve_call] at hr
      obtain ⟨v, hv, hr⟩ := mem_lawWith_seq.1 hr
      exact ih _ _ _ (e₂.2.2 _) _ hr (step true y u D (fun _ => e₂.1) hJ v hv)
end Gyre.Records.Late.Chain
