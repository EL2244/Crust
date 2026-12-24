import LowerBounds.Aggregate.History.Main
import LowerBounds.Aggregate.Witness.List
import LowerBounds.Aggregate.Proof.Lensed
/-! # The plain list after any history

Set-up runs any program that holds all keys and makes up to `2^64` calls of the challenge hash and as many of the other two,
such as one that signs under each key. Its result picks one of `2^384` lists of messages that are fixed ahead, such as the
votes on each digest of a block of up to 48 bytes. The plain list of signatures on the picked messages meets all
premises of `Size65After`. The limit on the lists serves the bound on equal digests alone. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset Common LowerBounds.Oracle
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 7000

namespace Alg3
variable {X C U B V Y O O' O'' : Type}
/-- The same program with `g` applied to its result. -/
def map (g : O → O') : Alg3 X C U B V Y O → Alg3 X C U B V Y O'
  | ret o => ret (g o)
  | hash x k => hash x fun c => (k c).map g
  | seed u k => seed u fun b => (k b).map g
  | mask v k => mask v fun y => (k y).map g
theorem map_spec (g : O → O') (g' : O' → O'') (H : X → C) (T : (U → B) × (V → Y)) (p : Alg3 X C U B V Y O) :
    (p.map g).eval H T = g (p.eval H T) ∧ (p.map g).reads H T = p.reads H T ∧
      asked H ((p.map g).fix T g') = asked H (p.fix T id) := by
  induction p with
  | ret o => exact ⟨rfl, rfl, rfl⟩
  | hash x k ih => exact ⟨(ih _).1, (ih _).2.1, congrArg (x :: ·) (ih _).2.2⟩
  | seed u k ih => exact ⟨(ih _).1, congrArg (_ :: ·) (ih _).2.1, (ih _).2.2⟩
  | mask v k ih => exact ⟨(ih _).1, congrArg (_ :: ·) (ih _).2.1, (ih _).2.2⟩
end Alg3

/-- A signature on the picked message seldom fits the hash under a digest that the world fixes. -/
theorem Scheme.Pr_fits {K P Y W C S M D F : Type} {N L : ℕ} (G : Signer K P Y W C S) (A : Scheme K W C S M D N)
    (pick : F → M) [Fintype Y] [Fintype W] [Fintype C] [Fintype D] [Fintype F] [Nonempty Y] [Nonempty C] [Nonempty F]
    {ν : ℝ} (hF : A.Fresh pick ν) (g : A.Ω → D) (j : Fin N) :
    (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => ∃ s, A.sigOn G z j (A.digest z.ω j (pick z.f)) = some s ∧
      z.H (g z.ω, G.point (G.pub (A.key z.ω j)) s) = G.hash s) ≤ ν + 1 / Fintype.card C := by
  have h1 := (Coins.worldPick (X := D × W) (C := C) (R := A.R) (Y := Y) (N := N) (L := L)).Pr_get
    (fun p : A.Ω × F => A.digest p.1 j (pick p.2) = g p.1) |>.trans_le (hF j g)
  let row : Lens (Coins A.Ω (D × W) C A.R Y F N L) (W → C) := MLDSA.rowAt g
  have h2 : (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => A.digest z.ω j (pick z.f) ≠ g z.ω ∧
      ∃ s, A.sigOn G z j (A.digest z.ω j (pick z.f)) = some s ∧
        z.H (g z.ω, G.point (G.pub (A.key z.ω j)) s) = G.hash s) ≤ 1 / Fintype.card C :=
    row.Pr_le fun z => by
      by_cases hne : A.digest z.ω j (pick z.f) = g z.ω
      · exact (Pr_mono (F := fun _ => False) fun h hh => hh.1 hne).trans (Pr_false.trans_le (by positivity))
      have same : ∀ h, A.sigOn G (row.set z h) j (A.digest z.ω j (pick z.f)) = A.sigOn G z j (A.digest z.ω j (pick z.f)) :=
        fun h => G.sign_congr _ _ fun i => if_neg hne
      cases e : A.sigOn G z j (A.digest z.ω j (pick z.f)) with
      | none =>
        refine (Pr_mono (F := fun _ => False) fun h ⟨_, s, hs, _⟩ => ?_).trans (Pr_false.trans_le (by positivity))
        exact Option.some_ne_none s (hs.symm.trans ((same h).trans e))
      | some s =>
        refine (Pr_mono fun h ⟨_, s', hs, hh⟩ => ?_).trans (((Lens.at (G.point (G.pub (A.key z.ω j)) s)).Pr_get
          fun c => c = G.hash s).trans_le (Pr_le_inv fun a b ha hb => ha.trans hb.symm))
        obtain rfl : s' = s := Option.some.inj (hs.symm.trans ((same h).trans e))
        exact (if_pos rfl).symm.trans hh
  exact (Pr_mono fun z hz => (Classical.em _).imp_right fun hne => ⟨hne, hz⟩).trans ((Pr_or _ _).trans (add_le_add h1 h2))

namespace Scheme
variable {K P Y W C S M D F : Type} {N L Q : ℕ} (G : Signer K P Y W C S) (A : Scheme K W C S M D N) (pick : F → M)
  (list : A.St → Fin N → M) [Fintype Y] [Fintype W] [Fintype C] [Fintype D] [Fintype F] [Nonempty Y] [Nonempty C]
  [Nonempty F] {m β : ℝ} (hm : 0 ≤ m) (hE : A.Spread G m β) (hQ : ∀ ω H, (asked H (A.setup ω)).length ≤ Q)
include hm hE hQ

/-- An event passes to the coins whose world holds the table of set-up. -/
theorem Pr_up (E : Coins A.Ω (D × W) C A.R Y F N L → Prop) (E' : Coins (A.Ω × (D × W → C)) (D × W) C A.R Y F N L → Prop)
    (h : ∀ z, (∀ j i, G.commit (A.key z.ω.1 j) (z.ys j i) ∉ (A.early z).map Prod.snd) → E (A.down z) → E' z) :
    Pr E ≤ Pr E' + N * (L * β + L * Q * m) := by
  rw [← A.Pr_down]
  exact (Pr_mono fun z hz => (Classical.em _).symm.imp_left fun a => h z (fun j i c => a ⟨hQ .., j, i, c⟩) hz).trans
    ((Pr_or _ _).trans (add_le_add le_rfl (A.Pr_ahead G Q hm hE)))

theorem Pr_unsigned {c : ℝ} (hc : ∀ j (g : A.Ω × (D × W → C) → D),
    (Pr fun z : Coins (A.Ω × (D × W → C)) (D × W) C A.R Y F N L =>
      ¬ (G.sign (A.key z.ω.1 j) (fun w => z.H (g z.ω, w)) (z.ys j)).isSome) ≤ c) :
    (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => ¬ ∀ j, (A.sigOn G z j (A.digest z.ω j (list (A.st z) j))).isSome) ≤
      N * c + N * (L * β + L * Q * m) := by
  refine (A.Pr_up G hm hE hQ _ (fun z => ∃ j, ¬ (G.sign (A.key z.ω.1 j) (fun w => z.H (A.digest z.ω.1 j
    (list ((A.setup z.ω.1).run z.ω.2) j), w)) (z.ys j)).isSome) fun z hn hz => ?_).trans (add_le_add
      ((Pr_exists_fin _).trans ((sum_le_sum fun j _ => hc j fun ω => A.digest ω.1 j
        (list ((A.setup ω.1).run ω.2) j)).trans (by simp))) le_rfl)
  obtain ⟨j, hj⟩ := not_forall.1 hz
  rw [st_down] at hj
  exact ⟨j, fun c => hj ((congrArg Option.isSome (A.sign_down G z hn j _)).symm.trans c)⟩

theorem Pr_fits_after {ν : ℝ} (hF : A.Fresh pick ν) (j : Fin N) :
    (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => ∃ s, A.sigOn G z j (A.digest z.ω j (pick z.f)) = some s ∧
      z.H (A.digest z.ω j (list (A.st z) j), G.point (G.pub (A.key z.ω j)) s) = G.hash s) ≤
      ν + 1 / Fintype.card C + N * (L * β + L * Q * m) := by
  have hF' : (A.folded list Q).Fresh pick ν := fun j guess => by
    let l : Lens ((A.Ω × (D × W → C)) × F) (A.Ω × F) := Lens.fst.beside
    exact l.Pr_le fun z => hF j fun ω => guess (ω, z.1.2)
  refine (A.Pr_up G hm hE hQ _ _ fun z hn ⟨s, h1, h2⟩ => ?_).trans (add_le_add
    ((A.folded list Q).Pr_fits G pick hF' (fun ω => (A.folded list Q).mu ω j) j) le_rfl)
  have h1' := (A.sign_down G z hn j _).trans h1
  obtain ⟨i, -, hx, -⟩ := G.sign_some h1'
  rw [st_down] at h2
  exact ⟨s, h1', (if_neg fun c => hn j i (by have := List.mem_map_of_mem (f := Prod.snd) c; exact hx ▸ this)).symm.trans h2⟩
end Scheme

namespace MLDSA
variable {N L : ℕ} {M Ω₀ ι : Type} [Fintype M] [Fintype Ω₀] [Nonempty Ω₀] [Fintype ι] [Nonempty ι]
  (hist : World N M × Ω₀ → Alg3 (Dig × W1) Seed (Rho × Rho × Dig) Dig (Dig × Fin L) Nonce ι) (ms : ι → Fin N → M)

/-- Under two key digests, two message digests agree with chance `2^-512`. -/
theorem Pr_apart (i j : Fin N) (m m' : M) :
    (Pr fun w : World N M => w.tr (w.pk i) ≠ w.tr (w.pk j) ∧ w.digest i m = w.digest j m') ≤ 1 / 2 ^ 512 := by
  rw [← card_Dig]
  exact (World.muAt i m).Pr_le fun w => Pr_le_inv fun a b ha hb => by
    have e : ∀ c : Dig, (w.tr (w.pk i) ≠ w.tr (w.pk j) ∧ update w.mu (w.tr (w.pk i), m) c (w.tr (w.pk i), m) =
        update w.mu (w.tr (w.pk i), m) c (w.tr (w.pk j), m')) → c = w.mu (w.tr (w.pk j), m') := fun c h => by
      have hne : (w.tr (w.pk j), m') ≠ (w.tr (w.pk i), m) := fun e => h.1 (congrArg Prod.fst e).symm
      rw [← update_of_ne hne c w.mu, ← h.2, update_self]
    exact (e a ha).trans (e b hb).symm

/-- Two digests of one of `2^384` lists seldom agree. -/
theorem Pr_lists (hN : N ≤ 2 ^ 40) (hι : Fintype.card ι ≤ 2 ^ 384) :
    (Pr fun w : World N M => ∃ c, ¬ Injective fun j => w.digest j (ms c j)) ≤ 1 / 2 ^ 47 := by
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have n1 : (N : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hN
  have i1 : (Fintype.card ι : ℝ) ≤ 2 ^ 384 := by exact_mod_cast hι
  let m₀ := ms (Classical.arbitrary ι)
  have one : (Pr fun w : World N M => ∃ x ∈ (univ : Finset (Fin N × Fin N)), x.1 ≠ x.2 ∧
      w.digest x.1 (m₀ x.1) = w.digest x.2 (m₀ x.1)) ≤ 1 / 2 ^ 48 := by
    refine (Pr_exists _ _).trans ((sum_le_sum (g := fun _ => (1 : ℝ) / 2 ^ 255) fun x _ => ?_).trans ?_)
    · by_cases h : x.1 = x.2
      · exact (Pr_mono (F := fun _ => False) fun ω hω => hω.1 h).trans (Pr_false.trans_le (by positivity))
      · exact (Pr_mono fun ω hω => hω.2).trans (Pr_same h _ _)
    · rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact (mul_le_mul_of_nonneg_right (mul_le_mul n1 n1 n0 (by positivity)) (by positivity)).trans (by norm_num)
  have two : (Pr fun w : World N M => ∃ x ∈ (univ : Finset ((Fin N × Fin N) × ι)), w.tr (w.pk x.1.1) ≠ w.tr (w.pk x.1.2) ∧
      w.digest x.1.1 (ms x.2 x.1.1) = w.digest x.1.2 (ms x.2 x.1.2)) ≤ 1 / 2 ^ 48 := by
    refine (Pr_exists _ _).trans ((sum_le_sum (g := fun _ => (1 : ℝ) / 2 ^ 512) fun x _ =>
      Pr_apart x.1.1 x.1.2 (ms x.2 x.1.1) (ms x.2 x.1.2)).trans ?_)
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul n1 n1 n0 (by positivity)) i1 (by positivity)
      (by positivity)) (by positivity)).trans (by norm_num)
  refine (Pr_mono fun w ⟨c, hw⟩ => ?_).trans ((Pr_or _ _).trans ((add_le_add one two).trans (by norm_num)))
  obtain ⟨i, j, h1, h2⟩ := not_injective_iff.1 hw
  by_cases e : w.tr (w.pk i) = w.tr (w.pk j)
  · exact .inl ⟨(i, j), mem_univ _, h2, congrArg (fun t => w.mu (t, m₀ i)) e⟩
  · exact .inr ⟨((i, j), c), mem_univ _, e, h1⟩

/-- The plain list, on the messages that the history picks. -/
def later : Design M N L where
  Ω := World N M × Ω₀
  St := ((Fin N → Pub) × (Fin N → Dig)) × ι
  Pub := Unit
  R := Unit
  key ω := ω.1.key
  stored _ _ := 0
  digest ω := ω.1.digest
  msg _ := ms (Classical.arbitrary ι)
  setup ω := (hist ω).map fun i => ((fun j => (ω.1.key j).pub, fun j => ω.1.digest j (ms i j)), i)
  shown _ := ()
  agg _ _ σ := .ret (sendAll σ)
  ver st a := verifyAll st.1.1 st.1.2 a
  named _ _ := univ

omit [Fintype ι] in
theorem later_stock : Stock (later hist ms) (Equiv.refl _) := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

variable (z : Coins (later hist ms).scheme.Ω (Dig × W1) Seed (later hist ms).scheme.R Nonce Rho N L)
/-- The messages of a run. -/
abbrev now : Fin N → M := (later hist ms).after (fun st => ms st.2) z
/-- All signers sign their messages. -/
def Signs : Prop := ∀ j, ((later hist ms).scheme.sigOn signer z j (z.ω.1.1.digest j (now hist ms z j))).isSome
/-- The signature on the picked message fits the hash under the listed digest. -/
def Fits (pick : Rho → M) (j : Fin N) : Prop :=
  ∃ s, (later hist ms).scheme.sigOn signer z j (z.ω.1.1.digest j (pick z.f)) = some s ∧
    z.H (z.ω.1.1.digest j (now hist ms z j), point (z.ω.1.1.key j).pub s) = s.ct

omit [Fintype ι] in
theorem later_ver (a : List Bool) : (later hist ms).scheme.ver ((later hist ms).scheme.st z) a =
    (verifyAll (fun j => (z.ω.1.1.key j).pub) (fun j => z.ω.1.1.digest j (now hist ms z j)) a).fix z.ω.2 id := by
  have e : (later hist ms).scheme.st z = (_, z.ω.2) := (Alg3.run_fix ..).trans (congrArg (·, z.ω.2) (Alg3.map_spec _ id ..).1)
  simp only [now, Hedged.after, e]
  rfl

omit [Fintype ι] in
theorem later_succeeds {Q : ℕ} (hQ : ∀ ω H T, (asked H ((hist ω).fix T id)).length ≤ Q) (h : Signs hist ms z) :
    ((later hist ms).scheme.listed (now hist ms z)).Succeeds signer N (Q + N) N (8 * 3309 * N) z := by
  choose s hs using fun j => Option.isSome_iff_exists.1 (h j)
  have e : ((later hist ms).scheme.listed (now hist ms z)).sigs signer z = fun j => some (s j) := funext hs
  have v : ∀ σ, (((later hist ms).scheme.listed (now hist ms z)).vq z σ).length ≤ N := fun σ =>
    (congrArg (fun p => (asked z.H p).length) (later_ver hist ms z _)).trans_le (verifyAll_calls ..).2
  refine ⟨⟨fun j _ => h j, ?_⟩, ?_, v _, List.length_ofFn.le, (card_fin N).ge⟩
  · rw [e]
    exact (congrArg (Tree.run z.H) (later_ver hist ms z _)).trans ((Alg3.run_fix ..).trans ((verifyAll_iff ..).2
      ⟨s, readAll_some fun j => short_of_sign (hs j), fun j => ⟨short_of_sign (hs j), hash_at (hs j)⟩⟩))
  · refine List.length_append.trans_le (add_le_add ((congrArg List.length (List.append_nil _)).trans_le ?_) (v _))
    exact (congrArg List.length (Alg3.map_spec ..).2.2).trans_le (hQ ..)

omit [Fintype ι] in
theorem later_framed {pick : Rho → M} {j : Fin N}
    (h : ((later hist ms).scheme.listed (now hist ms z)).Framed signer pick j z) : Fits hist ms z pick j := by
  obtain ⟨s, h1, -, h3, -⟩ := h
  obtain ⟨s', e, g⟩ := (verifyAll_iff ..).1 ((Alg3.run_fix ..).symm.trans
    ((congrArg (Tree.run z.H) (later_ver hist ms z _)).symm.trans h3))
  have g' := (g j).2
  rw [readAll_sendAll e] at g'
  dsimp only at g'
  rw [update_self, Option.elim_some, read_write (short_of_sign h1)] at g'
  exact ⟨s, h1, g'⟩

omit [Fintype ι] in
theorem later_reads (ω T H H' r σ) : (later hist ms).allReads ω T H H' r σ = ((later hist ms).setup ω).reads H T :=
  (congrArg (_ ++ ·) (verifyAll_calls ..).1).trans ((List.append_nil _).trans (List.append_nil _))

omit [Fintype ι] in
theorem now_derive (rnd d) : now hist ms ((later hist ms).derive z rnd d) = now hist ms z := rfl

omit [Fintype ι] in
theorem now_congr (T ys) (h : Alg3.Agree (((later hist ms).setup z.ω.1).reads z.H z.ω.2) z.ω.2 T) :
    now hist ms ((later hist ms).withT z T ys) = now hist ms z := by
  simp only [now, Hedged.after, Scheme.st, Hedged.scheme, Hedged.withT, Alg3.run_fix]
  rw [Alg3.eval_congr _ _ h]
end MLDSA

namespace MLDSA
variable {N : ℕ} {M Ω₀ ι : Type} [Fintype M] [Fintype Ω₀] [Nonempty Ω₀] [Fintype ι] [Nonempty ι]
  (hist : World N M × Ω₀ → Alg3 (Dig × W1) Seed (Rho × Rho × Dig) Dig (Dig × Fin 13107) Nonce ι) (ms : ι → Fin N → M)
  {Q : ℕ} (hQ : ∀ ω H T, (asked H ((hist ω).fix T id)).length ≤ Q) (hN : N ≤ 2 ^ 40) (hQ' : Q ≤ 2 ^ 64)
include hQ hN hQ'

omit [Fintype ι] hN hQ' in
theorem later_calls (ω H) : (asked H ((later hist ms).scheme.setup ω)).length ≤ Q :=
  (congrArg List.length (Alg3.map_spec ..).2.2).trans_le (hQ ..)

omit hQ in
theorem ahead_le : (N : ℝ) * ((13107 : ℕ) * (1 / 2 ^ 295) + (13107 : ℕ) * Q * (1 / 2 ^ 6000)) ≤ 1 / 2 ^ 200 := by
  have n1 : (N : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hN
  have q1 : (Q : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hQ'
  exact (mul_le_mul n1 (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q1 (by positivity))
    (by positivity))) (by positivity) (by positivity)).trans (by norm_num)

omit [Fintype ι] in
theorem Pr_unsigned : (Pr fun z => ¬ Signs hist ms z) ≤ 1 / 2 ^ 13 := by
  have n1 : (N : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hN
  have hB : Holds (((later hist ms).scheme.folded (fun st => ms st.1.2) Q).listed (ms (Classical.arbitrary ι)))
    (Lens.fst.comp (world (later hist ms) (Equiv.refl _))) := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  have u := (later hist ms).scheme.Pr_unsigned signer (F := Rho) (L := 13107) (fun st => ms st.1.2) (by positivity)
    (spread _ _ (later_stock hist ms)) (later_calls hist ms hQ) fun j g =>
      Pr_mono_inst (hB.fails (fun ω _ => g ω) j) fun _ h => h
  exact (Pr_mono_inst u fun _ h => h).trans ((add_le_add (mul_le_mul_of_nonneg_right n1 (by positivity))
    (ahead_le hN hQ')).trans (by norm_num))

omit [Fintype ι] in
theorem Pr_fit {pick : Rho → M} (hp : Injective pick) (j : Fin N) : (Pr fun z => Fits hist ms z pick j) ≤ 1 / 2 ^ 199 := by
  have u := (later hist ms).scheme.Pr_fits_after signer pick (L := 13107) (fun st => ms st.1.2) (by positivity)
    (spread _ _ (later_stock hist ms)) (later_calls hist ms hQ) (digests _ _ (later_stock hist ms) hp).fresh j
  rw [card_Seed, signer_point, signer_pub, signer_hash] at u
  exact (Pr_mono_inst u fun _ h => h).trans ((add_le_add le_rfl (ahead_le hN hQ')).trans (by norm_num))

/-- **Witness.** After any history within these limits, the premises of `Size65After` hold with `p ≥ 1/2`,
`QV = N` and 3,309 bytes a signer. -/
theorem later_meets {R : ℕ} (hR : ∀ ω H T, ((hist ω).reads H T).length ≤ R) (hR' : R ≤ 2 ^ 64)
    (hι : Fintype.card ι ≤ 2 ^ 384) {pick : Rho → M} (hp : Injective pick) :
    Stock (later hist ms) (Equiv.refl _) ∧ (later hist ms).Reads R ∧
      (later hist ms).SoundAfter signer pick (fun st => ms st.2) N (Q + N) N (8 * 3309 * N) (1 / 2 ^ 12) (1 / 2 ^ 149) ∧
      (later hist ms).scheme.DistinctAfter (fun st => ms st.1.2) (1 / 2 ^ 47) ∧
      (1 : ℝ) / 2 ≤ 1 - 1 / 2 ^ 12 - 1 / 2 ^ 47 - N * (1 / 2 ^ 149 + 1 / 2 ^ 54) -
        N * (2 * N + 4) * (N + (Q + N : ℕ) + R) / 2 ^ 255 := by
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have n1 : (N : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hN
  have q1 : (Q : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hQ'
  have r1 : (R : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hR'
  have rd : ∀ ω H T, (((later hist ms).setup ω).reads H T).length ≤ R := fun ω H T =>
    (congrArg List.length (Alg3.map_spec _ id ..).2.1).trans_le (hR ..)
  have ζ : (N : ℝ) * (N + R) * (1 / 2 ^ 256 + 1 / 2 ^ 512) ≤ 1 / 2 ^ 150 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul n1 (add_le_add n1 r1) (by positivity) (by positivity)) (by positivity)).trans
      (by norm_num)
  refine ⟨later_stock hist ms, fun ω T H H' r σ => ?_, ⟨?_, fun j => ?_⟩, ?_, ?_⟩
  · have e : (later hist ms).allReads ω T H H' r σ = ((later hist ms).setup ω).reads H T :=
      later_reads hist ms ω T H H' r σ
    rw [e]
    exact rd ..
  · have t := (later hist ms).transfer_read (fun z j => z.ω.1.1.digest j (now hist ms z j)) (Signs hist ms)
      (fun z => ((later hist ms).setup z.ω.1).reads z.H z.ω.2) (fun z T ys h => by rw [now_congr hist ms z T ys h]; rfl)
      (fun z => rd ..) fun z T h hz j => by rw [now_congr hist ms z T _ h]; exact hz j
    have u := Pr_unsigned hist ms hQ hN hQ'
    rw [Pr_not] at u
    rw [card_Rho, card_Dig] at t
    have f : ∀ x : ℝ, 1 - 1 / 2 ^ 13 ≤ x + 1 / 2 ^ 150 → 1 - 1 / 2 ^ 12 ≤ x := fun x hx => by linarith
    exact (f _ ((sub_le_comm.1 u).trans (t.trans (add_le_add le_rfl ζ)))).trans
      (Pr_mono fun p hp => by have := later_succeeds hist ms _ hQ hp; rwa [now_derive] at this)
  · have t := (later hist ms).transfer_read
      (fun z => update (fun l => z.ω.1.1.digest l (now hist ms z l)) j (z.ω.1.1.digest j (pick z.f)))
      (fun z => ¬ Fits hist ms z pick j) (fun z => ((later hist ms).setup z.ω.1).reads z.H z.ω.2)
      (fun z T ys h => by rw [now_congr hist ms z T ys h]; rfl) (fun z => rd ..)
      fun z T h hz c => hz (by unfold Fits at c; rw [now_congr hist ms z T _ h] at c; exact c)
    have u := Pr_fit hist ms hQ hN hQ' hp j
    rw [Pr_not, Pr_not, card_Rho, card_Dig] at t
    have f : ∀ x : ℝ, 1 - 1 / 2 ^ 199 ≤ 1 - x + 1 / 2 ^ 150 → x ≤ 1 / 2 ^ 149 := fun x hx => by linarith
    exact (Pr_mono fun p hp => later_framed hist ms _ hp).trans
      (f _ ((sub_le_sub_left u 1).trans (t.trans (add_le_add le_rfl ζ))))
  · let l : Lens ((later hist ms).scheme.Ω × (Dig × W1 → Seed)) (World N M) :=
      Lens.fst.comp (world (later hist ms) (Equiv.refl _))
    exact Pr_mono_inst ((l.Pr_get fun w => ∃ c, ¬ Injective fun j => w.digest j (ms c j)).trans_le (Pr_lists ms hN hι))
      fun p hp => ⟨(((later hist ms).scheme.setup p.1).run p.2).1.2, hp⟩
  · have a : (N : ℝ) * (2 * N + 4) * (N + (Q + N : ℕ) + R) ≤ 2 ^ 40 * 2 ^ 42 * 2 ^ 66 := by
      push_cast
      exact mul_le_mul (mul_le_mul n1 (by linarith) (by positivity) (by positivity)) (by linarith) (by positivity)
        (by positivity)
    have a' := div_le_div_of_nonneg_right a (show (0 : ℝ) ≤ 2 ^ 255 by positivity)
    have c := mul_le_mul_of_nonneg_right n1 (show (0 : ℝ) ≤ 1 / 2 ^ 149 + 1 / 2 ^ 54 by positivity)
    refine le_trans ?_ (sub_le_sub (sub_le_sub_left c _) a')
    norm_num
end MLDSA
end LowerBounds.Aggregate
