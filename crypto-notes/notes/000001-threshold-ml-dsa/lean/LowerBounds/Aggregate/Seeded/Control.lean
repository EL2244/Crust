import LowerBounds.Aggregate.Seeded.Witness
/-! # The calls to the hash of key generation must be counted

One deterministic signer. Set-up hashes all `2^256` key seeds, finds the one that gives the signer's key part, and so learns
`K`. It then signs the listed message by itself and hands its signature to the verifier. The aggregate is the hash value
`c~` alone, in 384 bits, and the verifier compares it with its own. This scheme is complete, the framing party fails against
it, and it is far shorter than the bound. It meets all premises of `Size65Seeded` but `0 < p`, with `R = 2^256 + 13108`: the term in
`R` alone makes `p` negative. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset LowerBounds.Oracle

namespace Alg3
variable {K P Y W C S D Z U B B' O O' : Type} {L : ℕ}

/-- Calls the seed hash at each listed key seed, and goes on with the answers. -/
def search {X V : Type} : List Z → (Z → B) → ((Z → B) → Alg3 X C (Z ⊕ U) B V Y O) → Alg3 X C (Z ⊕ U) B V Y O
  | [], g, k => k g
  | ξ :: l, g, k => .seed (.inl ξ) fun o => search l (update g ξ o) k

theorem search_spec {X V : Type} (H : X → C) (T : (Z ⊕ U → B) × (V → Y)) (f : O → O')
    (k : (Z → B) → Alg3 X C (Z ⊕ U) B V Y O) {n : ℕ} (hk : ∀ g, ((k g).reads H T).length ≤ n) : ∀ (l : List Z) (g : Z → B),
    (search l g k).fix T f = (k fun ξ => if ξ ∈ l then T.1 (.inl ξ) else g ξ).fix T f ∧
      ((search l g k).reads H T).length ≤ l.length + n
  | [], g => ⟨by simp [search], by simpa [search] using hk g⟩
  | ξ :: l, g => by
    obtain ⟨h1, h2⟩ := search_spec H T f k hk l (update g ξ (T.1 (.inl ξ)))
    refine ⟨h1.trans ?_, by simp only [search, reads, List.length_cons]; omega⟩
    congr 2
    funext x
    by_cases a : x ∈ l
    · simp [a]
    · by_cases b : x = ξ
      · subst b; simp
      · simp [a, b]

/-- Signs the digest `d` from the nonce seed `b`, with one call to the expansion and one to the challenge hash per attempt. -/
def resign (G : Signer K P Y W C S) (k : K) (d : D) (b : B') :
    {n : ℕ} → (Fin n → Fin L) → Alg3 (D × W) C U B (B' × Fin L) Y (Option S)
  | 0, _ => .ret none
  | _ + 1, ix => .mask (b, ix 0) fun y => .hash (d, G.commit k y) fun c =>
      (G.respond k y c).elim (resign G k d b fun i => ix i.succ) fun s => .ret (some s)

theorem resign_spec (G : Signer K P Y W C S) (k : K) (d : D) (b : B') (H : D × W → C) (T : (U → B) × (B' × Fin L → Y))
    (f : Option S → O') : ∀ {n : ℕ} (ix : Fin n → Fin L),
    (resign G k d b ix).eval H T = G.sign k (fun w => H (d, w)) (fun i => T.2 (b, ix i)) ∧
      (asked H ((resign G k d b ix).fix T f)).length ≤ n ∧ ((resign (U := U) (B := B) G k d b ix).reads H T).length ≤ n
  | 0, _ => ⟨rfl, le_rfl, le_rfl⟩
  | n + 1, ix => by
    obtain ⟨h1, h2, h3⟩ := resign_spec G k d b H T f fun i => ix i.succ
    simp only [resign, eval, fix, reads, asked, Tree.tr, Signer.sign, first_succ, Signer.attempt, List.map_cons,
      List.length_cons] at h1 h2 h3 ⊢
    cases G.respond k (T.2 (b, ix 0)) (H (d, G.commit k (T.2 (b, ix 0)))) with
    | none => exact ⟨h1, Nat.succ_le_succ h2, Nat.succ_le_succ h3⟩
    | some s => exact ⟨rfl, Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ (Nat.zero_le _)⟩
end Alg3

/-- A fresh uniform value meets one of the other entries of a list with probability at most `|I| / |T|`. -/
theorem Lens.Pr_clash {X T I : Type} [Fintype X] [Fintype T] [Fintype I] [Nonempty X] [Nonempty T] (l : Lens X T)
    (i : X → I) (v : X → I → T) (hi : ∀ z t, i (l.set z t) = i z) (hv : ∀ z t x, x ≠ i z → v (l.set z t) x = v z x) :
    (Pr fun z => ∃ x, x ≠ i z ∧ v z x = l.get z) ≤ Fintype.card I / Fintype.card T :=
  (Pr_mono fun z ⟨x, h1, h2⟩ => mem_image.2 ⟨x, mem_erase.2 ⟨h1, mem_univ _⟩, h2⟩).trans
    (l.Pr_hit (fun z => (univ.erase (i z)).image (v z))
      (fun z t => by rw [hi]; exact image_congr fun x hx => hv z t x (ne_of_mem_erase (mem_coe.1 hx)))
      fun z => by exact_mod_cast card_image_le.trans (card_erase_le.trans (card_univ (α := I)).le))

namespace MLDSA
open Common
set_option linter.constructorNameAsVariable false
set_option synthInstance.maxSize 2000
set_option exponentiation.threshold 7000
variable {L : ℕ} {M : Type} [Fintype M] (msg : Fin 1 → M)

/-- A key seed that gives the key part `kp`, if there is one. -/
def found (g : Rho → (KeyPart × Rho) × Dig) (kp : KeyPart) : Rho := Classical.epsilon fun ξ => (g ξ).1.1 = kp
/-- A hash value in 384 bits. -/
def code (c : Seed) : List Bool := enc (N := 0) (Fin.elim0, c)

/-- With the answers `g` at all key seeds, sign the digest `d` under the key `k` with key part `kp`. -/
def signAgain (L : ℕ) (kp : KeyPart) (k : Key) (d : Dig) (g : Rho → (KeyPart × Rho) × Dig) :
    Alg3 (Dig × W1) Seed (Rho ⊕ Rho × Rho × Dig) ((KeyPart × Rho) × Dig) (Dig × Fin L) Nonce (Option Signature) :=
  .seed (.inr ((g (found g kp)).1.2, 0, d)) fun o => .resign signer k d o.2 id

theorem signAgain_reads (kp k d g H T) : ((signAgain L kp k d g).reads H T).length ≤ L + 1 :=
  Nat.succ_le_succ (Alg3.resign_spec signer _ _ _ H T id _).2.2

/-- Set-up searches all key seeds and signs by itself, and the aggregate is `c~`. -/
def searching (L : ℕ) : SeededDesign M 1 L where
  Ω := Tables M × Unit
  St := Option Signature
  Pub := Unit
  R := Unit
  key ω := (World.of ω.1 ω.2.1).key
  rnd _ _ := 0
  digest ω := (World.of ω.1 ω.2.1).digest
  msg _ := msg
  setup ω := .search univ.toList (fun _ => ((ω.1 0, 0), 0))
    (signAgain L (ω.1 0) ((World.of ω.1 ω.2.1).key 0) ((World.of ω.1 ω.2.1).digest 0 (msg 0)))
  shown _ := ()
  agg _ _ σ := .ret ((σ 0).elim [] fun s => code s.ct)
  ver st a := .ret (∃ s, st = some s ∧ a = code s.ct)
  named _ _ := univ

theorem stock_searching : StockSeeded (searching msg L) (Equiv.refl _) := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- The nonces that set-up derives. -/
def own (z : (searching msg L).Game Rho) (i : Fin L) : Nonce :=
  z.ω.2.2 ((z.ω.2.1 (.inr ((z.ω.2.1 (.inl (found (fun ξ => z.ω.2.1 (.inl ξ)) (z.ω.1.1 0)))).1.2, 0,
    (searching msg L).scheme.mu z.ω 0))).2, i)

theorem setup_spec (z : (searching msg L).Game Rho) :
    ((searching msg L).scheme.st z).1 = signer.sign ((searching msg L).scheme.key z.ω 0)
      (fun w => z.H ((searching msg L).scheme.mu z.ω 0, w)) (own msg z) ∧
    (asked z.H ((searching msg L).scheme.setup z.ω)).length ≤ L := by
  have e : (searching msg L).scheme.setup z.ω = _ := (Alg3.search_spec z.H z.ω.2 (·, z.ω.2) (signAgain L _ _ _)
    (fun g => signAgain_reads _ _ _ g _ _) univ.toList _).1
  simp only [mem_toList, mem_univ, if_true] at e
  rw [Scheme.st, e]
  exact ⟨(congrArg Prod.fst (Alg3.run_fix z.H z.ω.2 _ _)).trans (Alg3.resign_spec signer _ _ _ z.H z.ω.2 id _).1,
    (Alg3.resign_spec signer _ _ _ z.H z.ω.2 _ _).2.1⟩

theorem reads_searching : (searching msg 13107).Reads (2 ^ 256 + 13108) := fun ω T H H' r σ => by
  have h := (Alg3.search_spec H T id (signAgain 13107 (ω.1 0) ((World.of ω.1 ω.2.1).key 0)
    ((World.of ω.1 ω.2.1).digest 0 (msg 0))) (fun g => signAgain_reads _ _ _ g _ _) univ.toList (fun _ => ((ω.1 0, 0), 0))).2
  rw [length_toList, card_univ, show Fintype.card Rho = 2 ^ 256 by exact_mod_cast card_Rho] at h
  show (((searching msg 13107).setup ω).reads H T ++ [] ++ []).length ≤ _
  rw [List.append_nil, List.append_nil]
  exact h

/-- Another key seed gives the same key part. -/
def Clash (p : (searching msg L).Game Rho × (Fin 1 → Rho)) : Prop :=
  ∃ ξ, ξ ≠ p.2 0 ∧ (p.1.ω.2.1 (.inl ξ)).1.1 = (p.1.ω.2.1 (.inl (p.2 0))).1.1

theorem Pr_clash : Pr (Clash (L := L) msg) ≤ 1 / 2 ^ 256 := by
  let l : Lens ((searching msg L).Game Rho × (Fin 1 → Rho)) KeyPart :=
    { get := fun p => (p.1.ω.2.1 (.inl (p.2 0))).1.1
      set := fun p k => ({ p.1 with ω := (p.1.ω.1, update p.1.ω.2.1 (.inl (p.2 0))
        ((k, (p.1.ω.2.1 (.inl (p.2 0))).1.2), (p.1.ω.2.1 (.inl (p.2 0))).2), p.1.ω.2.2) }, p.2)
      get_set := fun p k => by simp
      set_get := fun p => by simp; rfl
      set_set := fun p k k' => by simp only [update_self, update_idem] }
  have h := l.Pr_clash (fun p => p.2 0) (fun p ξ => (p.1.ω.2.1 (.inl ξ)).1.1) (fun _ _ => rfl) fun p k ξ hξ =>
    congrArg (·.1.1) (update_of_ne (fun e => hξ (Sum.inl.inj e)) _ p.1.ω.2.1)
  refine h.trans ?_
  rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, card_Rho, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  norm_num

theorem code_injective : Injective code := fun _ _ h => congrArg Prod.snd (enc_injective h)

theorem agg_eq (x r σ H) : ((searching msg L).scheme.agg x r σ).run H = (σ 0).elim [] fun s => code s.ct := rfl
theorem ver_eq (st a H) : ((searching msg L).scheme.ver st a).run H = true ↔ ∃ s, st.1 = some s ∧ a = code s.ct :=
  @decide_eq_true_iff _ (_)

theorem succeeds_searching (p : (searching msg L).Game Rho × (Fin 1 → Rho)) (h : ¬ Clash msg p)
    (ha : (searching msg L).scheme.AllSign signer ((searching msg L).honest p)) :
    (searching msg L).scheme.Succeeds signer 1 L 1 384 ((searching msg L).honest p) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (ha 0)
  obtain ⟨h1, h2⟩ := setup_spec msg ((searching msg L).honest p)
  have e : found (fun ξ => p.1.ω.2.1 (.inl ξ)) (p.1.ω.2.1 (.inl (p.2 0))).1.1 = p.2 0 := by
    by_contra hne
    exact h ⟨_, hne, Classical.epsilon_spec
      (p := fun ξ => (p.1.ω.2.1 (.inl ξ)).1.1 = (p.1.ω.2.1 (.inl (p.2 0))).1.1) ⟨p.2 0, rfl⟩⟩
  have e2 : own msg ((searching msg L).honest p) = ((searching msg L).honest p).ys 0 := by
    funext i
    show p.1.ω.2.2 ((p.1.ω.2.1 (.inr ((p.1.ω.2.1 (.inl (found (fun ξ => p.1.ω.2.1 (.inl ξ))
      (p.1.ω.2.1 (.inl (p.2 0))).1.1))).1.2, _, _))).2, i) = _
    rw [e]; rfl
  rw [e2] at h1
  have o : (searching msg L).scheme.out ((searching msg L).honest p)
      ((searching msg L).scheme.sigs signer ((searching msg L).honest p)) = code s.ct :=
    (agg_eq msg _ _ _ _).trans (by rw [hs, Option.elim_some])
  refine ⟨⟨fun j _ => ha j, ?_⟩, ?_, Nat.zero_le _, ?_, (card_fin 1).ge⟩
  · rw [o]; exact (ver_eq msg _ _ _).2 ⟨s, h1.trans hs, rfl⟩
  · show (asked _ _ ++ [] ++ []).length ≤ L
    rw [List.append_nil, List.append_nil]; exact h2
  · rw [o]; exact (enc_length _).le

theorem unframed_searching {pick : Rho → M} (hp : Injective pick) (j : Fin 1) :
    (Pr fun p : (searching msg 13107).Game Rho × (Fin 1 → Rho) =>
      (searching msg 13107).scheme.Framed signer pick j ((searching msg 13107).framing pick j p)) ≤ 1 / 2 ^ 253 := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  let A := searching msg 13107
  let mu : A.Game Rho × (Fin 1 → Rho) → Dig := fun p => A.scheme.mu (A.framing pick 0 p).ω 0
  let star : A.Game Rho × (Fin 1 → Rho) → Dig := fun p => A.scheme.digest (A.framing pick 0 p).ω 0 (pick p.1.f)
  have t := A.transfer (fun z => update (A.scheme.mu z.ω) 0 (A.scheme.digest z.ω 0 (pick z.f))) (fun _ _ _ => rfl)
    (fun z => ¬ A.scheme.digest z.ω 0 (pick z.f) = A.scheme.mu z.ω 0) (fun _ => []) (Q := 0) (fun _ => le_rfl)
    fun _ _ _ h => h
  rw [Pr_not, Pr_not, card_Rho, card_Dig] at t
  have f := ((stock_searching msg).holds A _).Pr_fresh (L := 13107) hp 0
  have h1 : (Pr fun p => star p = mu p) ≤ 1 / 2 ^ 255 + (1 / 2 ^ 256 + 1 / 2 ^ 512) := by
    have t' : 1 - _ ≤ 1 - (Pr fun p => star p = mu p) + _ := t
    simp only [Nat.cast_one, Nat.cast_zero, add_zero, one_mul] at t'
    linarith
  let row : Lens (A.Game Rho × (Fin 1 → Rho)) (W1 → Seed) :=
    { get := fun p w => p.1.H (mu p, w)
      set := fun p h => ({ p.1 with H := fun q => if q.1 = mu p then h q.2 else p.1.H q }, p.2)
      get_set := fun p h => funext fun w => if_pos rfl
      set_get := fun p => by
        have : (fun q : Dig × W1 => if q.1 = mu p then p.1.H (mu p, q.2) else p.1.H q) = p.1.H := by
          funext q; split_ifs with h
          · rw [← h]
          · rfl
        simp only [this]
      set_set := fun p b b' => by
        have : (fun q : Dig × W1 => if q.1 = mu p then b' q.2 else if q.1 = mu p then b q.2 else p.1.H q) =
            fun q => if q.1 = mu p then b' q.2 else p.1.H q := by
          funext q; split_ifs <;> rfl
        exact congrArg (fun H => (({ p.1 with H := H } : A.Game Rho), p.2)) this }
  have h2 : (Pr fun p => star p ≠ mu p ∧ ∃ s, A.scheme.sigOn signer (A.framing pick 0 p) 0 (star p) = some s ∧ ∃ i,
      p.1.H (mu p, signer.commit (A.scheme.key (A.framing pick 0 p).ω 0) (own msg (A.framing pick 0 p) i)) = s.ct) ≤
      (13107 : ℕ) * (1 / Fintype.card Seed) := row.Pr_le fun p => by
    by_cases hne : star p = mu p
    · exact (Pr_mono (F := fun _ => False) fun h hh => hh.1 hne).trans (Pr_false.trans_le (by positivity))
    have same : ∀ h, A.scheme.sigOn signer (A.framing pick 0 (row.set p h)) 0 (star p) =
        A.scheme.sigOn signer (A.framing pick 0 p) 0 (star p) := fun h => signer.sign_congr _ _ fun i => if_neg hne
    cases e : A.scheme.sigOn signer (A.framing pick 0 p) 0 (star p) with
    | none =>
      refine (Pr_mono (F := fun _ => False) fun h ⟨_, s, hs, _⟩ => ?_).trans (Pr_false.trans_le (by positivity))
      exact Option.some_ne_none s (hs.symm.trans ((same h).trans e))
    | some s =>
      refine (Pr_mono (F := fun h : W1 → Seed => ∃ i, h (signer.commit (A.scheme.key (A.framing pick 0 p).ω 0)
        (own msg (A.framing pick 0 p) i)) = s.ct) fun h ⟨_, s', hs, i, hh⟩ => ⟨i, ?_⟩).trans ((Pr_exists_fin _).trans
          ((sum_le_sum fun i _ => ((Lens.at _).Pr_get fun c => c = s.ct).trans_le
            (Pr_le_inv fun a b ha hb => ha.trans hb.symm)).trans (by simp)))
      obtain rfl : s' = s := Option.some.inj (hs.symm.trans ((same h).trans e))
      exact (if_pos rfl).symm.trans hh
  rw [card_Seed] at h2
  refine (Pr_mono fun p ⟨s, hs, _, hv, _⟩ => (Classical.em _).imp_right fun hne => ⟨hne, s, hs, ?_⟩).trans
    ((Pr_or _ _).trans ((add_le_add h1 h2).trans (by norm_num)))
  obtain ⟨s0, e0, e1⟩ := (ver_eq msg _ _ _).1 hv
  rw [agg_eq, update_self, Option.elim_some] at e1
  obtain ⟨i, -, -, hh⟩ := signer.sign_some ((setup_spec msg _).1.symm.trans e0)
  rw [signer_hash] at hh
  exact ⟨i, hh.symm.trans (code_injective e1).symm⟩

/-- **Control.** All premises of `Size65Seeded` but `0 < p` hold with `R = 2^256 + 13108` and 384 bits. The value `p` would pass 1/2 at `R = 13108`, the
count without the calls at key seeds, and the conclusion fails for each such `p`. -/
theorem searching_fails {pick : Rho → M} (hp : Injective pick) :
    StockSeeded (searching msg 13107) (Equiv.refl _) ∧ (searching msg 13107).Reads (2 ^ 256 + 13108) ∧
      (searching msg 13107).Sound signer pick 1 13107 1 384 (1 / 2 ^ 52) (1 / 2 ^ 253) ∧
      (1 : ℝ) / 2 ≤ 1 - 1 / 2 ^ 52 - 1 * (1 / 2 ^ 253 + 1 / 2 ^ 54) - 1 * (1 + 3) * (1 + 13107 + 13108) / 2 ^ 255 ∧
      ∀ p : ℝ, 1 / 2 ≤ p → ¬ Long 1 1 384 6140 p := by
  refine ⟨stock_searching msg, reads_searching msg, ⟨?_, unframed_searching msg hp⟩, by norm_num, fun p h8 hl => ?_⟩
  · rw [sub_le_comm, ← Pr_not]
    refine (Pr_mono fun p h => ?_).trans ((Pr_or _ _).trans ((add_le_add (Pr_clash msg)
      (all_sign_seeded _ _ (stock_searching msg) (by norm_num))).trans (by norm_num)))
    by_contra hc
    rw [not_or, not_not] at hc
    exact h (succeeds_searching msg p hc.1 hc.2)
  · have := bytes (k := 0) hl one_pos (le_trans (by norm_num) h8) (by norm_num) (by norm_num)
    omega
end MLDSA
end LowerBounds.Aggregate
