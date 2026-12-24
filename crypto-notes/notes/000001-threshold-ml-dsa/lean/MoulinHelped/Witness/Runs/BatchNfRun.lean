import MoulinHelped.Proof.AlgSpread
import MoulinHelped.Witness.Runs.BatchNfKeep
import MoulinHelped.Witness.Runs.BatchNfLoad
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (q₀ : Party G → PostCommit G (Option ReadyBatch))

theorem lq_zero_of_fly {j : Party G} {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)}
    (h : q₀ j = .send f k) : lq g t S own q₀ 0 j = .send f k := by
  simp only [lq, lateAt, h]; rfl

theorem lq_succ_of_fly {n : ℕ} {j : Party G} {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)}
    (h : lq g t S own q₀ n j = .send f k) : lq g t S own q₀ (n + 1) j =
      (servedLog g (k (lateView t S own (lq g t S own q₀ n)).broadcast (lateGot t S own (lq g t S own q₀ n) j))).2 := by
  show (match (lateAt g t S own q₀ n j).2 with
    | .send _ k => servedLog g (k (lateView t S own fun i => (lateAt g t S own q₀ n i).2).broadcast
        (lateGot t S own (fun i => (lateAt g t S own q₀ n i).2) j))
    | p => ([], p)).2 = _
  rw [show (lateAt g t S own q₀ n j).2 = .send f k from h]; rfl

theorem trio_point_inj : Set.InjOn (trio 1).point (univ : Finset (Party (trio 1))) := by
  have h := ((trio_ok 1).2 0).1
  rw [trio_on_zero] at h
  exact h.injOn

theorem trio_point_le (j : Party (trio 1)) : (trio 1).point j ≤ 128 := ((trio_ok 1).1 j).2

def listSent (t : Task G) (i : Party G) (n : ℕ × ℕ) (c : ℕ → Vals) : Outgoing G OutputShares :=
  { body := fun _ => { entry := fun _ => if i ∈ t.parties then cat (ceilDiv n.1 (t.f + 1), ceilDiv n.2 (t.f + 1)) (c 0) 0 else 0 }, echo := t.parties, lists := i ∈ t.parties, step := .other }

theorem spreadRest_fly (t : Task G) (i : Party G) (n : ℕ × ℕ) (c : ℕ → Vals) {β : Type} (h : Vals × Vals → PostCommit G β) :
    ∃ k, (spreadRest t i n 0 c >>= h) = .send (listSent t i n c) k ∧ ∀ r l, k r l = ((fitted t.parties t.f l >>= fun c' =>
      pure (cut n fun k => c' (k % (t.f + 1)) (k / (t.f + 1)),
        skip (ceilDiv n.1 (t.f + 1), ceilDiv n.2 (t.f + 1)) (c' 0))) >>= h) :=
  ⟨_, rfl, fun r l => rfl⟩

theorem fitted_some {s : Finset (Party G)} {f : ℕ} {l : Party G → Vals} {c : ℕ → Vals} (h : fit G.point s f l = some c) :
    (fitted s f l : PostCommit G (ℕ → Vals)) = .done c := by
  simp only [fitted, h, Option.elim]

theorem load_one (planned : Planned) (g : Oracles) (key : KeyInfo) (w' : World (trio 1)) (sM : State (trio 1))
    (hbase : BatchBase (w', (sM, false)) key) (T' : Table (trio 1)) (δ' : Row → ℕ → Pair) (N' : ℕ)
    (κ' : Party (trio 1) → PrepResult (trio 1)) (hbe : BatchEarly key T' δ' batchReplies N' κ') :
    ∃ A : ℕ → Vals, ∀ j, ∃ c k, fit (trio 1).point (tb key).parties (tb key).f
      (lateGot (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
        (lq g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
          (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) 0) j) = some c ∧
      (∀ i, lateGot (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
        (lq g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
          (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) 0) j i =
          codeword 1 (cut (2816, 0) (curve 1 A ((trio 1).point i))) ((trio 1).point j)) ∧
      lq g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
        (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) 1 j = .send (listSent (tb key) j (2816, 0) c) k ∧
      ∀ r l, k r l = some <$> ((fitted (tb key).parties (tb key).f l >>= fun c' =>
        pure (cut (2816, 0) fun k => c' (k % ((tb key).f + 1)) (k / ((tb key).f + 1)),
          skip (ceilDiv 2816 ((tb key).f + 1), ceilDiv 0 ((tb key).f + 1)) (c' 0))) >>=
        loadTail (tb key) key ((D (tb key) T' δ' batchReplies N').reply 4).word (κ' j).revealed) := by
  obtain ⟨A, hA⟩ := keep_curve planned hbase.1 hbe hbase.2.2.2 (share_curve hbase)
  refine ⟨A, fun j => ?_⟩
  have hsh := fun i => batchQ_shape (tb key) key (D (tb key) T' δ' batchReplies N') (κ' i).revealed i
  choose F K hFK hFs hFb hFk using hsh
  have h0 : ∀ i, lq g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
      (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) 0 i = .send (F i) (K i) :=
    fun i => lq_zero_of_fly g _ _ _ _ (hFK i)
  have hspread : lateSpread univ (lq g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
      (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) 0) :=
    ⟨j, mem_univ _, F j, K j, h0 j, hFs j⟩
  have hL : ∀ i, lateGot (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
      (lq g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
        (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) 0) j i =
      codeword 1 (cut (2816, 0) (curve 1 A ((trio 1).point i))) ((trio 1).point j) := by
    intro i
    simp only [lateGot, if_pos hspread, lateView, honest, formReply, decide_eq_true hspread, if_true, h0 i, hFb i]
    rw [hA i, tb_f]
  have hLc : ∀ i ∈ (tb key).parties, lateGot (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
      (lq g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
        (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) 0) j i =
      curve (tb key).f (fun m => codeword 1 (cut (2816, 0) (A m)) ((trio 1).point j)) ((trio 1).point i) := by
    intro i _; rw [hL i, symbols_curve, tb_f]
  obtain ⟨c, hc⟩ := fit_of_curve hLc
  obtain ⟨k, hk, hk2⟩ := spreadRest_fly (tb key) j (2816, 0) c
    (loadTail (tb key) key ((D (tb key) T' δ' batchReplies N').reply 4).word (κ' j).revealed)
  refine ⟨c, fun r l => some <$> k r l, hc, hL, ?_, fun r l => by show some <$> k r l = _; rw [hk2]⟩
  rw [lq_succ_of_fly g _ _ _ _ (h0 j), hFk j, fitted_some hc]
  show (servedLog g (some <$> (spreadRest (tb key) j (2816, 0) 0 c >>=
    loadTail (tb key) key ((D (tb key) T' δ' batchReplies N').reply 4).word (κ' j).revealed))).2 = _
  rw [hk]; rfl

theorem curve_zero_vals (f e : ℕ) : curve f (fun _ => (0 : Vals)) e = 0 := by simp [curve]

theorem load_two (planned : Planned) (g : Oracles) (key : KeyInfo) (w' : World (trio 1)) (sM : State (trio 1))
    (hbase : BatchBase (w', (sM, false)) key) (T' : Table (trio 1)) (δ' : Row → ℕ → Pair) (N' : ℕ)
    (κ' : Party (trio 1) → PrepResult (trio 1)) (hbe : BatchEarly key T' δ' batchReplies N' κ') (j : Party (trio 1)) :
    lq g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
      (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) 2 j ≠ .fail := by
  obtain ⟨A, hone⟩ := load_one planned g key w' sM hbase T' δ' N' κ' hbe
  choose c k hc hL h1 hk using hone
  have hnsp : ¬ lateSpread univ (lq g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
      (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) 1) := by
    rintro ⟨i, -, m, k', hm, hs⟩
    rw [h1 i] at hm; obtain ⟨rfl, -⟩ := PartySteps.send.inj hm; exact absurd hs (by simp [listSent])
  have hc0 : ∀ i, c i 0 = codeword 1 (cut (2816, 0) (A 0)) ((trio 1).point i) := by
    intro i
    have := spread_own (x := (trio 1).point) (s := (tb key).parties) trio_point_inj (fun a _ => trio_point_le a) (hc i)
      (K := (tb key).parties) subset_rfl (by rw [tb_f]; show 1 + 1 ≤ #(univ : Finset (Party (trio 1))); rw [Finset.card_fin]; simp [trio])
      (2816, 0) A ((trio 1).point i)
      (fun j' _ => by rw [hL i j', tb_f])
    exact this
  have hL2 : ∀ i, lateGot (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
      (lq g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
        (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) 1) j i =
      cat (ceilDiv 2816 2, ceilDiv 0 2)
        (codeword 1 (cut (2816, 0) (A 0)) ((trio 1).point i)) 0 := by
    intro i
    simp only [lateGot, if_neg hnsp, lateView, honest, formReply, decide_eq_false hnsp, h1 i, listSent]
    simp only [hc0 i, tb_f]
    have hi : i ∈ (tb key).parties := mem_univ i
    simp [hi]
  have hL2c : ∀ i ∈ (tb key).parties, lateGot (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
      (lq g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
        (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) 1) j i =
      curve (tb key).f (fun m => cat (ceilDiv 2816 2, ceilDiv 0 2)
        (groups 1 (cut (2816, 0) (A 0)) m) ((fun _ => (0 : Vals)) m)) ((trio 1).point i) := by
    intro i _
    rw [hL2 i, tb_f, ← cat_curve, ← symbols_eq, curve_zero_vals]
  obtain ⟨c₂, hc₂⟩ := fit_of_curve hL2c
  rw [lq_succ_of_fly g _ _ _ _ (h1 j), hk j, fitted_some hc₂]
  intro h
  cases h
end MoulinHelped.Witness
