import IncrementalProofs.AnyGenerator
import IncrementalProofs.SelfProvingFamily
import IncrementalProofs.VerifierQueryTree
/-! Evidence that Theorems A and B are not empty: instances at the page's sizes, and broken
verifiers and hashes that lose. -/
open Classical MeasureTheory
set_option linter.unusedSectionVars false
namespace IncrementalProofs

/-! ### Instances -/
theorem par_at {k lam : ℕ} (hk : 6 ≤ k) (hlam : 1 ≤ lam) : ∃ P : Par, P.k = k ∧ P.lam = lam := by
  obtain ⟨P, h1, h2, -⟩ := par_exists hk hlam
    (fun l => l * lam + 2 ^ k * (parD k lam l + 2 ^ parLg k lam l + 2)) (fun l => by positivity)
    (fun l => Nat.le_add_right _ _) fun l => (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le
  exact ⟨P, h1, h2⟩
/-- v_0 of Theorem B -/
def v0 (k lam l : ℕ) := Stk.vB l (2 ^ lam) (parR k lam l l) (2 * parR k lam l l)
set_option exponentiation.threshold 600 in
theorem v0_values : v0 128 7 3 < 2 ^ 43 ∧ (2 ^ 118 < v0 128 15 15 ∧ v0 128 15 15 < 2 ^ 119) ∧
    2 ^ 128 < v0 128 15 20 ∧ v0 512 91 12 < 2 ^ 185 ∧ v0 512 253 24 < 2 ^ 406 := by
  have c : ∀ n b, 2 ^ b < n → n ≤ 2 ^ (b+1) → Nat.clog 2 n = b + 1 := fun n b h h' =>
    le_antisymm (Nat.clog_le_of_le_pow h') ((Nat.lt_clog_iff_pow_lt (by norm_num)).2 h)
  simp only [v0, Stk.vB, parR, delS, bits_eq, c 512 8 (by norm_num) (by norm_num),
    c 2048 10 (by norm_num) (by norm_num), c 9 3 (by norm_num) (by norm_num),
    c 11 3 (by norm_num) (by norm_num), c 21 4 (by norm_num) (by norm_num),
    c 225 7 (by norm_num) (by norm_num), c 300 8 (by norm_num) (by norm_num),
    c 1092 10 (by norm_num) (by norm_num), c 6072 12 (by norm_num) (by norm_num), Nat.reduceMul, Nat.reduceAdd]
  norm_num
/-- at k = 512, L = 2^91 the top job of a run below L^12 reaches the General case of Batch:
a* ≤ 5 blocks, so level 11 has calls with a ≥ a* + λ and j ≥ 1 -/
theorem general_reached : parA 512 91 11 + 3 ≤ 11 := by
  have : parA 512 91 11 ≤ 4 := Nat.sInf_le (by rw [Set.mem_setOf_eq]; norm_num [parE])
  omega
set_option exponentiation.threshold 600 in
/-- k = 512, runs below 2^1092 steps (the updater's crossover is 2^1082), 2^256 queries, circuits
of every size: the error is below 2^-255 -/
theorem ivc_unique_512 : ∃ (P : Par) (E : P.EncAll), P.k = 512 ∧ P.lam = 91 ∧ ∀ Adv : Alg (List Bool) (fun y => Fin (E.len y) → Bool) (Σ i : ℕ × ℕ, Ckt i.1 (i.2+1) ×
      (Fin i.1 → Bool) × (Fin i.1 → Bool) × ℕ × Pf (Stk.Rec (Fin (i.2+1) → Bool) (∀ J, Fin 3 → P.Vl (i.2+1) J))),
    Adv.Depth (2 ^ 256) → (rom (List Bool) fun y => Fin (E.len y) → Bool).real
      {O | (Par.stk (E.at (Adv.run O).1)).Win 12 O (Adv.run O).2} ≤ 1 / 2 ^ 255 := by
  obtain ⟨P, h1, h2⟩ := par_at (k := 512) (lam := 91) (by norm_num) (by norm_num)
  obtain ⟨E⟩ := P.encAll_exists
  refine ⟨P, E, h1, h2, fun Adv h => (Par.ivc_unique_all E 12 _ Adv h).trans ?_⟩
  have : ((v0 512 91 12 : ℕ) : ℝ) ≤ 2 ^ 185 := by exact_mod_cast v0_values.2.2.2.1.le
  rw [h1, h2, Nat.cast_add]
  refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl this) (by positivity)).trans ?_
  norm_num
/-- a step: two gates that negate one bit twice over, with the second as output -/
def idCkt : Ckt 1 2 := ⟨⟨fun _ => 1, fun g _ => if h : g = 1 then .inr ⟨0, by simp [h]⟩ else .inl 0⟩,
  fun _ _ _ => Subsingleton.elim _ _⟩
example (z) : idCkt.1.fB z = z := by
  funext i; obtain rfl : i = 0 := Subsingleton.elim _ _
  have a := idCkt.1.gates_eq (fun a b => !(a && b)) z 0
  have b := idCkt.1.gates_eq (fun a b => !(a && b)) z 1
  change _ = !(z 0 && z 0) at a
  change _ = !(idCkt.1.gates _ z 0 && idCkt.1.gates _ z 0) at b
  exact b.trans (by rw [a]; simp)

/-! ### The honest proof is accepted and is never a waiver -/
theorem Par.honest {P : Par} {n s} [NeZero s] (E : P.Enc n s) (O C z0 t) :
    ((Par.stk E).sch O C).V z0 (C.1.fB^[t] z0) t (((Par.stk E).sch O C).Pi z0 t) ∧
    ∃ σ, ((Par.stk E).sch O C).Pi z0 t = .st σ :=
  ⟨Sch.V_Pi _ z0 t, _, Sch.Pi_eq ((Par.stk E).hon O C) z0 t⟩

/-! ### The batch verifier never applies the step: it reads the circuit through η alone -/
theorem Frag.bind_bind {α β γ} (g : α → Frag β) (h : β → Frag γ) :
    ∀ f : Frag α, (f.bind g).bind h = f.bind fun a => (g a).bind h
  | .ret _ => rfl
  | .rej => rfl
  | .msg M k => congrArg (Frag.msg M) (funext fun m => bind_bind g h (k m))
  | @Frag.coin _ C i j k => congrArg (@Frag.coin _ C i j) (funext fun c => bind_bind g h (k c))
theorem Sys.batch_free {K Cf Cq : Type} [Field K] [Fintype K] [CharP K 2] [AddCommGroup Cf] [Module K Cf]
    [AddCommGroup Cq] [Module K Cq] (S : Sys K Cf Cq) (F' : Cf → Cf) :
    ∀ j n, Sys.batch { S with F := F' } j n = S.batch j n := by
  have bc : ∀ {t n} (c : Ch K S.dx S.lam t n), Sys.baseCh { S with F := F' } c = S.baseCh c := by
    intro t n c; induction c with
    | nil => rfl
    | snoc c _ _ _ ih => rw [Sys.baseCh, Sys.baseCh, ih]
  have inn : ∀ {j n t} (sub : S.BatchT (j+1) n) s Pre σ τ Λ Λ' wt (c : Ch K S.dx S.lam t (n+1)) χ c0 c1
      (β : Type) (g : S.PC (n+1) → Frag β),
      (Sys.inner { S with F := F' } sub s Pre σ τ Λ Λ' wt c χ c0 c1).bind (fun o => g ⟨o.f, o.φ, o.W, o.z⟩) =
      (S.inner sub s Pre σ τ Λ Λ' wt c χ c0 c1).bind g := by
    intro j n t sub s
    induction s with
    | zero =>
      intro Pre σ τ Λ Λ' wt c χ c0 c1 β g
      refine (Frag.bind_bind _ _ _).trans (Eq.trans ?_ (Frag.bind_bind _ _ _).symm)
      exact congrArg (Frag.bind _) (funext fun o => (Frag.bind_bind _ _ _).trans
        (Eq.trans (by rfl) (Frag.bind_bind _ _ _).symm))
    | succ s ih =>
      intro Pre σ τ Λ Λ' wt c χ c0 c1 β g
      refine (Frag.bind_bind _ _ _).trans (Eq.trans ?_ (Frag.bind_bind _ _ _).symm)
      refine congrArg (Frag.bind _) (funext fun o => (Frag.bind_bind _ _ _).trans
        (Eq.trans ?_ (Frag.bind_bind _ _ _).symm))
      refine Eq.trans ?_ (ih _ _ _ _ _ _ _ _ _ _ _ _)
      exact congrArg (Frag.bind _) (funext fun o => (Frag.bind_bind _ _ _).trans
        (Eq.trans (by rfl) (Frag.bind_bind _ _ _).symm))
  have up : ∀ {j} (prev : ∀ n, S.BatchT j n) r, Sys.upper { S with F := F' } prev r = S.upper prev r := by
    intro j prev r; induction r with
    | zero => rfl
    | succ r ih =>
      rw [Sys.upper, Sys.upper, ih]; funext t c Φ Γ
      exact congrArg (Frag.msg _) (funext fun χ => congrArg (Frag.bind _) (funext fun c0 =>
        inn _ _ _ _ _ _ _ _ _ _ _ _ _ (S.last _ χ)))
  intro j; induction j with
  | zero => intro n; funext t c Φ Γ; simp only [Sys.batch, Sys.base, bc]
            exact congrArg (Frag.bind _) (funext fun o => by cases Γ <;> rfl)
  | succ j ih =>
    intro n
    have e : Sys.batch { S with F := F' } j = S.batch j := funext ih
    rw [Sys.batch, Sys.batch, e, up]; rfl

/-- nor does Pf_j, outside the root -/
theorem Qr.pf_free {K Cb X2 : Type} [Field K] [Fintype K] [AddCommGroup X2] [Module K X2] {ε lam nb N J δ Rr}
    {F F' : Cb → Cb} {row row' : Cb → X2} (T : Qr.Root K ε lam F row nb N J δ Rr)
    (T' : Qr.Root K ε lam F' row' nb N J δ Rr) (h : T.rt = T'.rt) : Qr.pf T = Qr.pf T' := by
  funext j c Q c' y; unfold Qr.pf Qr.fin0; rw [h]

/-! ### Broken verifiers lose to an attacker that asks nothing -/
namespace Sch
variable {Cf Z In Rec : Type} (S : Sch Cf Z In Rec)
/-- item 1 alone says little: it holds for a verifier that rejects every record of positive level
(and for one that accepts every record), since ivc_complete assumes nothing of acc -/
def reacc (a : ℕ → ℕ → In → Rec → Prop) : Sch Cf Z In Rec :=
  { S with
    job := fun J => { S.job J with acc := a J }
    hW := fun J h => by
      have : ∀ j, Job.W { S.job J with acc := a J } j = (S.job J).W j := fun j => by
        induction j with
        | zero => rfl
        | succ j ih => rw [Job.W, Job.W, ih]
      rw [this, S.hW J h] }
example (a z0 z t π) (h : (S.reacc a).V z0 z t π) :
    (S.reacc a).V z0 (S.f z) (t+1) ((S.reacc a).U z0 t π) := (S.reacc a).ivc_complete z0 z t π h
/-- rejecting every record: the honest proof is a waiver, which passes for every value -/
theorem reject_all (z0 z) : (S.reacc fun _ _ _ _ => False).V z0 z 1 ((S.reacc fun _ _ _ _ => False).Pi z0 1) := by
  set T := S.reacc fun _ _ _ _ => False
  have h0 := (T.V_zero z0).1
  have h1 : ¬ T.V0 z0 (T.nxt 0 0).1 (T.nxt 0 0).2 (T.Next z0 0 0 empty) := fun h =>
    h.2 0 0 _ _ (.inl ⟨rfl, 0, by simp [Next, empty], rfl, rfl⟩)
  have : T.Pi z0 1 = .waiver 0 0 empty := by rw [Pi, Pi, U, loop, if_neg h1]
  rw [this]; exact ⟨by omega, by omega, h0, h1⟩
/-- the waiver rule without "V0 rejects the successor" accepts every value -/
theorem waiver_without_rejection (z0 : Z) (t : ℕ) (ht : 0 < t) :
    ∃ t' i σ, t' < t ∧ i ≤ (S.mid t').length + 1 ∧ S.V0 z0 t' i σ :=
  ⟨0, 0, empty, ht, by omega, (S.V_zero z0).1⟩
end Sch

/-! ### Fiat–Shamir: the statement in the hash is needed -/
/-- N statements, all false; statement X passes when the challenge equals X -/
noncomputable def guess (N : ℕ) [NeZero N] (X : Fin N) : Frag Unit :=
  .coin (Fin N) fun c => if c = X then .ret () else .rej
theorem guess_tight (N : ℕ) [NeZero N] (X) : (guess N X).TightAt (1 / N) False fun _ => True :=
  ⟨False.elim, fun _ => Frag.dm_coin_of_bad (· = X)
    (by simpa using dens_le_card (p := fun c : Fin N => c = X) {X} (by simp)) (by simp +contextual)⟩
/-- the challenge is the oracle's answer at its one point, whatever the statement -/
noncomputable def guessCoins (N : ℕ) [NeZero N] (X c : Fin N) : (n : (guess N X).Node) → (guess N X).Coin n
  | none => c
  | some ⟨c', n⟩ => by
      have : ∀ f : Frag Unit, f = .ret () ∨ f = .rej → f.Node → False := by
        rintro _ (rfl | rfl) <;> exact Empty.elim
      exact (this _ (by by_cases h : c' = X <;> simp [h]) n).elim
/-- hashing without the statement: one query finds an accepted false statement on every oracle,
where Lemma 1 gives 2/N -/
theorem weak_fiat_shamir (N : ℕ) [NeZero N] : ∃ A : Alg Unit (fun _ => Fin N) (Fin N), A.Depth 1 ∧
    ∀ O, ∃ τ, (guess N (A.run O)).Cons (guessCoins N _ (O ())) τ ∧ (guess N (A.run O)).res τ = some () := by
  refine ⟨.ask () .ret, fun _ => trivial, fun O => ?_⟩
  have e : ∀ (f : Frag Unit) (_ : f = .ret ()), ∃ τ : f.Tr, (∀ cs, f.Cons cs τ) ∧ f.res τ = some () := by
    rintro _ rfl; exact ⟨(), fun _ => trivial, rfl⟩
  obtain ⟨τ, h1, h2⟩ := e (if O () = O () then .ret () else .rej) (if_pos rfl)
  exact ⟨⟨O (), τ⟩, ⟨rfl, h1 _⟩, h2⟩

/-! ### The parts of the construction at k = 512, L = 2^91 and level bound 12 -/
noncomputable def par512 : Par := (par_at (k := 512) (lam := 91) (by norm_num) (by norm_num)).choose
theorem par512_spec : par512.k = 512 ∧ par512.lam = 91 :=
  (par_at (k := 512) (lam := 91) (by norm_num) (by norm_num)).choose_spec
/-- the hypotheses of Lemma 4, for every circuit -/
theorem hyp_512 {n s} (C : Circ n s) : (sysI par512.k par512.lam 12 (par512.g 12) C).Hyp :=
  sysI_hyp par512.hk par512.hlam (par512.hg 12) (par512.hK 12) C
/-- the low-degree extensions of the two shears and of the hash, for every coin -/
noncomputable def shear512 (n : ℕ) (κ : (Fin 2048 → par512.K 12) × (Fin 2048 → par512.K 12)) :
    PM (par512.K 12) (dxI 2048) (kapI (lam := 91) (par512.g 12) n κ) := kapxI _ n κ
noncomputable def hash512 (A : ℕ) (κ : Fin 2048 → par512.K 12) :
    PH (par512.K 12) (dxI 2048) (hhI (lam := 91) (par512.g 12) A κ) := hxI _ A κ
/-- the root of Lemma 6 and the level built on it -/
noncomputable def root512 {n s} (C : Circ n (s+1)) := par512.root C 12
noncomputable def lvl512 {n s} (C : Ckt n (s+1)) := par512.lvl C 12
/-- the hypotheses of Lemma 6, with a line query of depth one -/
theorem pf_512 {n s} (C : Circ n (s+1)) : ∃ Q : Qr (par512.K 12) _ _ _, Q.on ∧ Q.line ∧ Q.C.length = 1 ∧ Q.th 0 = 1 ∧
    Qr.wf par512.lam 12 (delS par512.k par512.lam 12) 12 Q ∧ ∀ c c' y,
    Frag.TightAt ((1/2) ^ 512) (Qr.pf (root512 C) 12 c Q c' y) (c' = C.FB^[(2 ^ 91) ^ 12] c ∧ y = Qr.ans par512.lam C.FB
      (fun c => ((1 : par512.K 12), bv c, bv (C.FB c))) 12 c Q) fun _ => True := by
  let Q : Qr (par512.K 12) (par512.K 12 × (Fin (s+1) → par512.K 12) × (Fin (s+1) → par512.K 12))
      (bits par512.lam 12) (par512.wid 12 (s+1)) :=
    ⟨fun _ => false, true, [id], 1, true, fun k => if k < bits par512.lam 12 then 1 else 0⟩
  have b : 0 < bits par512.lam 12 := by rw [bits_eq, par512_spec.2]; norm_num
  have h : Qr.wf par512.lam 12 (delS par512.k par512.lam 12) 12 Q :=
    ⟨le_rfl, List.forall_mem_singleton.2 fun v w => (PD.line v w).mono one_le_two, by simp [Q, delS], b, by simp [Q],
      by simp [Q], by simp [Q], by simp +contextual [Q],
      by simpa [Q] using ⟨Empty, inferInstance, nofun, nofun, .id, by simp, nofun, by simp⟩⟩
  refine ⟨Q, rfl, rfl, rfl, if_pos b, h, fun c c' y => ?_⟩
  rw [← par512_spec.1, ← par512_spec.2]
  exact Qr.pf_tight _ (par512.card3 12) (par512.eps2 12) h

/-! ### A toy self-proving family with a challenge -/
abbrev Gf := GaloisField 2 128
noncomputable instance : Fintype Gf := Fintype.ofFinite _
/-- the step c ↦ c² + φ -/
noncomputable def sqStep (φ c : Gf) : Gf := c * c + φ
/-- The message is the end of the run of the step φ + 1. V reruns both steps, and checks the message and the
claimed result in one random linear combination. -/
noncomputable def sqProt (X : ℕ × ℕ × (Gf × Gf) × Gf) : Prot Gf Gf := .msg (X.2.2.1.1 + 1) fun m => .coin Gf fun ρ =>
  if X.2.2.2 - (sqStep X.2.2.1.1)^[2 ^ (X.2.1+1)] X.2.2.1.2 =
    ρ * (m - (sqStep (X.2.2.1.1 + 1))^[2 ^ (X.2.1+1)] X.2.2.1.2) then .acc else .rej
theorem sq_doomed {a b : Gf} (h : a ≠ 0 ∨ b ≠ 0) : Frag.Dm (1 / 2 ^ 128) (fun _ => ¬ True)
    (Prot.coin (A := Gf) (Qy := Gf) Gf fun ρ => if a = ρ * b then .acc else .rej).fr := by
  have c : (Fintype.card Gf : ℝ) = 2 ^ 128 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 128 (by norm_num)]; norm_num
  refine Frag.dm_coin_of_bad (fun ρ => a = ρ * b) ?_ fun ρ hρ => by dsimp only; rw [if_neg hρ]; trivial
  refine (dens_le_card {a / b} fun ρ e => ?_).trans (by simp [c])
  have : b ≠ 0 := by rintro rfl; simp_all
  rw [Finset.mem_singleton, e, mul_div_cancel_right₀ _ this]
def SqAns (y : Σ X, (sqProt X).fr.Node) : Type := (sqProt y.1).fr.Coin y.2
noncomputable instance (y) : Fintype (SqAns y) := Frag.coinFin _ _
theorem Frag.coin_nonempty {α} : ∀ (f : Frag α) (n : f.Node), Nonempty (f.Coin n)
  | .msg _ k, ⟨m, n⟩ => coin_nonempty (k m) n
  | @Frag.coin _ _ _ j _, none => j
  | @Frag.coin _ _ _ _ k, some ⟨c, n⟩ => coin_nonempty (k c) n
instance (y) : Nonempty (SqAns y) := Frag.coin_nonempty _ _
instance (y) : MeasurableSpace (SqAns y) := ⊤
instance (y) : DiscreteMeasurableSpace (SqAns y) := ⟨fun _ => trivial⟩
noncomputable def sqFamily : SPF Gf Gf Gf (Gf × Gf) Gf Gf Gf _ SqAns (1 / 2 ^ 128) :=
  self_proving_family 2 le_rfl sqStep 0 (fun _ => id) (fun _ => id) (fun _ _ => 1) sqProt
    (fun X => ⟨fun h => ⟨_, fun ρ => by dsimp only; rw [if_pos (by rw [h, sub_self, sub_self, mul_zero])]; trivial,
        fun m hm => sq_doomed (.inr (sub_ne_zero.2 hm))⟩, fun h m => sq_doomed (.inl (sub_ne_zero.2 h))⟩)
    (fun J j x => ⟨trivial, fun ρ => by dsimp only; rw [if_pos (by simp)]; trivial,
      fun ρ => by dsimp only; rw [if_pos (by simp)]; rfl⟩)
    id Function.injective_id (fun _ _ => id) fun _ _ _ => rfl
/-- Lemma 7, item 2, for this family: one message and one challenge a record -/
theorem sqFamily_sound (l q : ℕ) (Adv : Alg _ SqAns _) (hA : Adv.Depth q) :
    (rom _ SqAns).real {O | ∃ φ z0 z t π, Adv.run O = (φ, z0, z, t, π) ∧ t < 2 ^ l ∧
      (sqFamily.sch O φ).V z0 z t π ∧ (z, π) ≠ ((sqStep φ)^[t] z0, (sqFamily.sch O φ).Pi z0 t)}
      ≤ (q + Stk.vB l 2 1 1 : ℕ) * (1 / 2 ^ 128) :=
  sqFamily.family_sound (l := l) (κ := 1) (R := 1) (by positivity) (by norm_num)
    (fun X _ _ m ρ => by dsimp only; split_ifs <;> trivial) (fun _ _ _ _ => le_rfl) q Adv hA
#print axioms ivc_unique_512
#print axioms hyp_512
#print axioms pf_512
#print axioms sqFamily_sound
#print axioms Sys.batch_free
#print axioms Sch.reject_all
#print axioms weak_fiat_shamir
end IncrementalProofs
