import MoulinHelped.Adaptive.Witness.RoundStart
import MoulinHelped.Witness.NonzeroKeyOnBytes.ValuesBase
/-! # A batch of the static game that is ready for four rounds -/
open Common Shared.Gauss Moulin MoulinHelped.Correct
noncomputable section
open MoulinMajority
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common MoulinHelped.Witness MoulinHelped.Witness.More MoulinHelped.Witness.Keyed
open Moulin.Proof.Box (Ora X Finds)

/-- No reply of the transcript names attempts. -/
def Bare {G : Setup} (d : Transcript G) : Prop := ∀ r ∈ d.past, r.request.1 = []
theorem plain_after {G : Setup} {d : Transcript G} (p : Bare d) : Bare d.afterCommit := fun r m => by
  unfold Transcript.afterCommit at m; split_ifs at m
  · exact p r m
  simp only [List.mem_reverse, List.mem_append, List.mem_cons] at m
  rcases m with m | rfl | m
  · exact p r (List.mem_reverse.1 (List.mem_of_mem_take m))
  · unfold Transcript.reply
    rcases u : d.past.reverse[7 - 1]? with _ | x
    · rw [List.getD_eq_getElem?_getD, u]; rfl
    · rw [List.getD_eq_getElem?_getD, u]; exact p x (List.mem_reverse.1 (List.mem_of_getElem? u))
  · exact p r (List.mem_reverse.1 (List.mem_of_mem_drop m))
theorem grows_path {G : Setup} {g : Oracles} (hG : G.Ok) {z z' : Play G} {xs} (h : Path Task.plan g z xs z') (i : z.1.Sane Task.plan) : z.1.Grows z'.1 := by
  induction h with
  | nil => exact .refl _
  | cons x z r y xs z' hx _ ih => exact (grows_step hG (planned G hG) i hx).trans (ih (sane_path hG (.cons x z r y [] y hx (.nil _)) i))
open Approvals in
/-- On a path with no signing session and no named message, no tag lies on a transcript with a request. -/
theorem plain_path {G : Setup} {g : Oracles} (hG : G.Ok) {z z' : Play G} (h : Walks.Walk g z z') (i : Core.Inv (z.1, z.2.1))
    (p : (∀ a ∈ early (z.1, z.2.1), Bare a.2) ∧ (∀ a ∈ late (z.1, z.2.1), Bare a.2) ∧ ∀ τ ∈ z.2.1.tags, Bare τ.2.1) : ∀ τ ∈ z'.2.1.tags, Bare τ.2.1 := by
  obtain ⟨xs, ⟨h, hx⟩, hu⟩ := h
  induction h with
  | nil => exact p.2.2
  | cons x z r y xs z' hs _ ih =>
    obtain ⟨i', m⟩ := Core.step hG x _ r _ i (does_of_step hs)
    refine ih i' ?_ (fun x' h' => hu x' (List.mem_cons_of_mem _ h')) fun x' h' => hx x' (List.mem_cons_of_mem _ h')
    have u := hu x List.mem_cons_self
    have n := hx x List.mem_cons_self
    have more {l : List (Party G × Transcript G)} {e : ℕ} {j d} {r : Broadcast G} (q : ∀ a ∈ l, Bare a.2) (hl : l[e]? = some (j, d)) (hr : r.request.1 = []) :
        Bare (⟨d.task, r :: d.past⟩ : Transcript G) := fun r' m => (List.mem_cons.1 m).elim (· ▸ hr) (q _ (List.mem_of_getElem? hl) r')
    have set {l : List (Party G × Transcript G)} {e : ℕ} {a : Party G × Transcript G} (q : ∀ a ∈ l, Bare a.2) (ha : Bare a.2) : ∀ b ∈ l.set e a, Bare b.2 :=
      fun b m => (List.mem_or_eq_of_mem_set m).elim (q b) (· ▸ ha)
    have tags {a : Party G × Transcript G} (f : Approvals.Fresh (z.1, z.2.1) (y.1, y.2.1) a) (ha : Bare a.2) : ∀ τ ∈ y.2.1.tags, Bare τ.2.1 :=
      fun τ m => (f.1 τ m).elim (p.2.2 τ) fun e => by subst e; exact ha
    have same (e : early (y.1, y.2.1) = early (z.1, z.2.1) ∨ ∀ a ∈ early (y.1, y.2.1), Bare a.2) (e' : y.2.1 = z.2.1) :
        (∀ a ∈ early (y.1, y.2.1), Bare a.2) ∧ (∀ a ∈ late (y.1, y.2.1), Bare a.2) ∧ ∀ τ ∈ y.2.1.tags, Bare τ.2.1 :=
      ⟨e.elim (· ▸ p.1) id, by rw [late, e']; exact p.2.1, e' ▸ p.2.2⟩
    rcases x with ⟨j, t⟩ | ⟨e, r, _⟩ | _ | _ | (_ | ⟨e, r, _⟩ | ⟨e, ts, msg⟩ | _ | ⟨e, ts, msg, v⟩ | ⟨e, r, _⟩ | _)
    · exact same (m.2.imp (·.2) fun w a ma => (List.mem_append.1 (w.2.1 ▸ ma)).elim (p.1 a) fun e => by
        rw [List.mem_singleton.1 e]; exact fun _ u => absurd u List.not_mem_nil) m.1
    · obtain ⟨-, e₁, e₂⟩ | ⟨j, d, e₁, e₂, ⟨e₃, -⟩ | ⟨-, -, e₃, -, f⟩⟩ := m
      · exact same (.inl e₁) e₂
      · exact same (.inr (e₂ ▸ set p.1 (more p.1 e₁ u))) e₃
      · have a := plain_after (more p.1 e₁ u)
        exact ⟨e₂ ▸ set p.1 (more p.1 e₁ u), fun b mb => (List.mem_append.1 (e₃ ▸ mb)).elim (p.2.1 b) fun e => List.mem_singleton.1 e ▸ a, tags f a⟩
    · exact same (.inl m.1) m.2
    · exact same (.inl (congrArg early m)) (congrArg Prod.snd m)
    · exact same (.inl (congrArg early m)) (congrArg Prod.snd m)
    · obtain ⟨e₀, ⟨-, e₁⟩ | ⟨j, d, e₁, e₂, f, -⟩⟩ := m
      exacts [same (.inl e₀) (congrArg Prod.snd e₁), ⟨e₀ ▸ p.1, e₂ ▸ set p.2.1 (more p.2.1 e₁ u), tags f (more p.2.1 e₁ u)⟩]
    · exact absurd rfl (n e ts msg).1
    · exact same (.inl (congrArg early m)) (congrArg Prod.snd m)
    · exact absurd rfl ((n e ts msg).2 v)
    · obtain ⟨e₀, -, ⟨-, e₁⟩ | ⟨j, d, e₁, -, e₂, f⟩⟩ := m
      exacts [same (.inl e₀) (congrArg Prod.snd e₁), ⟨e₀ ▸ p.1, e₂ ▸ set p.2.1 (more p.2.1 e₁ u), tags f (more p.2.1 e₁ u)⟩]
    · exact same (.inl (congrArg early m)) (congrArg Prod.snd m)
/-- The public part of the nonce. -/
def pubOf (w : World duo0) (key : KeyInfo) (D : Transcript duo0) (u : ℕ → Fp) (i : ℕ) : Fq :=
  dy w D (2816 * candidateOf (tD key) (D.reply 3) 0 + i) + (flat (rounded (tD key) u 0) i : ℤ)
/-- A batch with two signers and a helper is ready, and o holds the points after the deposit. -/
structure Poised (g : Oracles) (w : World duo0) (s : State duo0) (key : KeyInfo) (sk : Pair) (Ky : ℕ → Vals) (D : Transcript duo0) (pool : ReadyBatch)
    (o : Party duo0 → OutputShares) (c : ℕ → OutputShares) (ci : Party duo0 → ℕ) (u : ℕ → Fp) (P : Pick) (σ : Sig) : Prop where
  road : Road g 256 Play.init (w, (s, false))
  cut : ∃ K M I T κ, Cut g (tD key) K M (w, (s, false)) I T ∧ D.sid = some I ∧
    (∀ j, (j, key) ∈ K.2.1.reports ∧ (j, key, curve 1 Ky (duo0.point j)) ∈ K.2.1.stored ∧ o j .key = MoulinMajority.cut (2944, 1280) (curve 1 Ky (duo0.point j))) ∧
    (∀ i, ∃ a ∈ w.peerRun D i, a.result = some κ) ∧
    ∀ j, ∃ p : PartyState duo0, (p.streams = fun i => (T j i, T i j)) ∧ (∀ x, x ≠ .key → x ≠ .pad → x ≠ .part → o j x = κ.out j p x) ∧
      o j .pad = padOver j univ p.streams .online
  home : key.committee = 0
  finds : Finds (g (Ora.a key.rho)) key.t sk
  zero : MoulinMajority.cut (2944, 1280) (Ky 0) = keyAndGram Class.c32.row sk
  tags : TrueTags (Ky 0)
  kept : ∀ j, (j, key) ∈ s.reports ∧ (j, key, curve 1 Ky (duo0.point j)) ∈ s.stored
  real : sk.1 ≠ 0
  quiet : s.sessions = []
  bare : ∀ τ ∈ s.tags, ∀ r ∈ τ.2.1.past, r.request.1 = []
  heads : ∀ j κ, w.runs.countP (fun a => a.party = j ∧ a.transcript.task.cap.1 = κ) ≤ 1
  task : D.task = tD key
  ok : (tD key).Ok
  runs : ∀ j, ∃ a, s.runs[ci j]? = some a ∧ a.party = j ∧ a.transcript = D ∧ a.own.2 = o j ∧ a.result = some (some pool)
  lined : ∀ j x, x ≠ .pad → x ≠ .part → o j x = curve 1 c (duo0.point j) x
  pad : ∀ j, o j .pad = 0
  part : ∀ j, o j .part = depositShare (tD key) j pool (o j)
  helper : ∀ k < 1280, ((∑ j ∈ (tD key).holders \ (tD key).signers, depositShare (tD key) j pool (o j)) (2020 + k)).1 = 1
  shown : ∀ i, ∃ a ∈ w.peerRun D i, ∃ κ ∈ a.result, κ.revealed 0 = some u
  pA : pool.A = g (Ora.a key.rho)
  pK : pool.key = key
  image : ∃ v, pool.image 0 = some v ∧ ∀ k : Fin (6 * 256), imaged pool.A 0 (c 0) k + v k = imageOf pool.A (fun i => (c 0 (.nonce 0) i).2 + pubOf w key D u i) k
  picked : Picked g Class.c32.row (key.pk pool.A) msg₁ (enc' 14 (imageOf pool.A fun i => (c 0 (.nonce 0) i).2 + pubOf w key D u i)) P
  keyq : (fun k : Fin (5 * 256) => (c 0 .key k).2) = modq sk.1
  gate : ∑ j ∈ range 120 with Admitted Class.c32.row (testShare (tD key) pool.maskedKey P.c 0 (c 0)) j, (c 0 (.noise 0) (1 + j)).1 = 1
  place : ∃ k : Fin (5 * 256), (c 0 (.nonce 0) k).2 + scale P.c (modq sk.1) k = 3
  carry : ∃ k, q ≤ ∑ i ∈ (tD key).signers, ((weightIn (tD key).signers i).2 * msq P.c 0 (o i) k).val
  ct : σ.ct = P.ct
  response : σ.z = (fun i : Fin (5 * 256) => (c 0 (.nonce 0) i).2) + scale P.c (modq sk.1) + fun i : Fin (5 * 256) => pubOf w key D u i + offset P.k i
  weight : #{i | P.c i ≠ 0} = 49
  high : 523776 < size (centred (scale P.c fun i => (((key.pk pool.A).t1 i).val * 2 ^ 13 : Fq)))
  accepted : Accepted g (key.pk pool.A) msg₁ σ
  others : ∀ m ≠ msg₁, Refused g (key.pk pool.A) m σ.ct σ.z
  less : ∀ v ∈ [(fun i : Fin (5 * 256) => (c 0 (.nonce 0) i).2) + scale P.c (modq sk.1), fun i : Fin (5 * 256) => (c 0 (.nonce 0) i).2, scale P.c (modq sk.1)],
    Refused g (key.pk pool.A) msg₁ σ.ct (σ.z - v)
  odd : ∀ e : Vec 5 ℤ, (∀ i, |e i| ≤ 10) → (∃ i, Odd (e i)) → Refused g (key.pk pool.A) msg₁ σ.ct (σ.z - modq e)
  small : ∃ e : Vec 5 ℤ, (∀ i, |e i| ≤ 4) ∧ (∃ i, e i = 0) ∧ ∀ i : Fin (5 * 256), (c 0 (.nonce 0) i).2 + scale P.c (modq sk.1) i = modq e i

theorem tD_signers (key : KeyInfo) : (tD key).signers = {⟨0, by decide⟩, ⟨1, by decide⟩} := by simp only [Task.signers, duo0_on0]; decide
theorem pair_weights {G : Setup} {i j : Party G} (hi : G.point i = 1) (hj : G.point j = 2) : (weightIn {i, j} i).2 = 2 ∧ (weightIn {i, j} j).2 = -1 := by
  have ne : i ≠ j := fun e => by rw [e, hj] at hi; omega
  generalize hS : ({i, j} : Finset (Party G)) = S
  have m (x) : x ∈ S ↔ x = i ∨ x = j := by simp [← hS]
  have e₁ (d : DecidableEq (Party G)) : @Finset.erase _ d S i = {j} := by ext x; simp only [mem_erase, m, mem_singleton]; grind
  have e₂ (d : DecidableEq (Party G)) : @Finset.erase _ d S j = {i} := by ext x; simp only [mem_erase, m, mem_singleton]; grind
  constructor
  · rw [weightIn, if_pos (by simp [m]), MoulinMajority.weight, e₁, prod_singleton, hi, hj]
    simp; norm_num
  · rw [weightIn, if_pos (by simp [m]), MoulinMajority.weight, e₂, prod_singleton, hi, hj]
    simp; norm_num
attribute [local irreducible] batchProgram in
/-- The values of the batch: each party holds all outputs whole. -/
theorem valued {key : KeyInfo} (hkey : key.committee = 0) (n₀ : ℕ) {r} (hr' : r = batchRepliesC (tD key) n₀) :
    ∃ (T : Table duo0) (N : ℕ) (κ : PrepResult duo0) (x : ℕ → Moulin.Fp) (V : OutputShares), (3 ≤ N ∧ N ≤ 30) ∧ CalmC (tD key) T δ₁ r N ∧
      (∀ j ∈ (tD key).parties, Witness.after (tD key) j (L (tD key) T δ₁ r N) = .done κ) ∧ κ.revealed 0 = some x ∧ (∀ k < 2816, x k = 30) ∧
      (∀ j, κ.out j (own' (tD key) T δ₁ j) = V) ∧ (∀ i j, T i j .online = 0) ∧ V .pad = 0 ∧
      (∀ k < 4 + 1284 * 4, (V .macKeys k).1 = if 5 ≤ k ∧ k ≤ 7 then 0 else 1) ∧
      (∀ k, (V (.cross 0) k).1 = 0) ∧ (∀ k, (V .keyMask k).1 = 0) ∧ (∀ k < 2816, V (.nonce 0) k = (30, ((flat μ₁ k : ℤ) : Fq))) ∧
      (V (.noise 0) 0).1 = ((2 ^ 41 : ℕ) : Moulin.Fp) ∧ (∀ j, (V (.noise 0) (1 + j)).1 = hotOf 0 j) ∧
      ∀ n, ∑ i ∈ (tD key).rounders, ((tD key).plan.roundingMessage (tD key) i (own' (tD key) T δ₁ i) n).2 = 0 := by
  have hG := duo0_ok
  have ht : (tD key).Ok := duo0_tb_ok key hkey
  have hne : (hon (tD key)).Nonempty := duo0_hon_ne
  have hF := planned _ hG _ ht rfl
  have hlen : (tD key).plan.signs + (tD key).plan.masks + 24 ≤ ((tD key).plan.count (tD key) false).1 := by
    show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T₀, hplain, -, hT₀⟩ := exists_plainC shifts hG (tD key) ht rfl hF δ₁ fun n => if n < (tD key).plan.signs then sign₁ n else 0
  obtain ⟨T, hrl, hsame, hkept⟩ := exists_flat' shifts hG rfl (tD key) ht hF δ₁ hplain vD
  have hr (i j) := (hrl i j).1
  have hlate (i j) := (hrl i j).2
  have hp (j) := hkept j ((mem_sort _).2 (on0 j))
  have hT : ∀ j c, c ∈ duo0.corrupt → T j c = 0 ∧ T c j = 0 := fun _ c h => absurd h (notMem_empty c)
  have htot : ∀ n < (tD key).plan.signs, Find.totals (tD key) (own' (tD key) T δ₁) false n = sign₁ n := fun n hn => by
    rw [hsame, hT₀ n (by omega), if_pos hn]
  have hk (n) : Find.totals (tD key) (own' (tD key) T δ₁) true n = (MoulinMajority.cut ((tD key).plan.count (tD key) true) vD n).1 := by
    have := through_Z_smul hG (ρ := 0) (s := (tD key).core true) (fun j _ => on0 j) (Find.core_card hG ht rfl true).ge
      (MoulinMajority.cut ((tD key).plan.count (tD key) true) vD)
    simp only [vanishing, show duo0.corrupt = ∅ from rfl, inter_empty, prod_empty, one_smul] at this
    simp only [Find.totals, hp, this]
  have hk0 (n) (hn : n < 27336) : Find.totals (tD key) (own' (tD key) T δ₁) true n = 0 := by rw [hk]; simp [MoulinMajority.cut, vD, hn]
  have hb : ¬ Find.Bad (tD key) (Find.totals (tD key) (own' (tD key) T δ₁)) :=
    not_bad_of _ ht _ (fun n hn => by rw [htot n hn]; exact sign₁_ne n) fun c hc => by rw [hsame, hT₀ _ (by omega), if_neg (by omega)]
  have haud := batchRepliesC_audit (tD key) n₀ rfl
  simp only [← hr'] at haud
  obtain ⟨N, κ, hN, h30, hcalm, hd, -⟩ := batch_earlyC hG _ ht (show 0 < 4 by norm_num) rfl T δ₁ r hT haud hb rfl
  let i₀ : Party duo0 := ⟨0, by decide⟩
  have hA := agree_ownOf (tD key) T (dithOf (tD key) δ₁)
  obtain ⟨r₂, out, h2, hκ, hsq, hB, hgives, hsem⟩ := pass_sem planned hG ht rfl hA
    (replies_true (tD key) _ r (N := N) fun _ => haud) (hd i₀ (on0 _))
  rw [show ∀ e live, (tD key).plan.program e live = batchProgram (tD key).row (cell true) e 4 live from fun _ _ => rfl] at hsem hgives
  have hlive : ∀ i, candidateOf (tD key) r₂ i < 2 * 4 := fun i => live_lt (tD key) r₂ (show 0 < 4 by norm_num) i rfl
  obtain ⟨htold, h0, hj, hnx, hu, hm, hpd, hgd⟩ := out₂ (r := (tD key).row) hlive hk0 (fun n hn => ⟨(hsq n hn).1, htot n hn⟩) hsem
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 htold
  have held (j y k) : (tD key).plan.eval (tD key) j (own' (tD key) T δ₁ j) (out.shared y k) =
      read (Find.totals (tD key) (own' (tD key) T δ₁)) (out.shared y k) := by
    unfold Plan.eval read
    refine hB y k _ _ fun b n hn => ?_
    cases b
    · simp at hn
    · rw [hp, hk]
  let V : OutputShares := κ.out i₀ (own' (tD key) T δ₁ i₀)
  have same (j) : κ.out j (own' (tD key) T δ₁ j) = V := by
    funext y k
    simp only [V, hκ, Plan.ended, held, hp]
  have V1 (y k) : (V y k).1 = read (Find.totals (tD key) (own' (tD key) T δ₁)) (out.shared y k) := by simp only [V, hκ, Plan.ended, held]
  have hN3 : 3 ≤ N := by
    have : 2 < (L (tD key) T δ₁ r N).length := (List.getElem?_eq_some_iff.1 h2).1
    rwa [L_length] at this
  refine ⟨T, N, κ, x, V, ⟨hN3, h30⟩, hcalm, hd, by rw [hκ]; exact hx, fun k hk => ?_, same, hlate,
    funext fun k => Prod.ext ((V1 ..).trans (hpd k)) (by simp only [V, hκ, Plan.ended]; rfl), fun k c => ?_, fun k => (V1 ..).trans (hu k), fun k => (V1 ..).trans (hm k),
    fun k hk => Prod.ext ((V1 ..).trans ((hnx k hk).trans (by norm_num))) ?_, (V1 ..).trans h0, fun j => (V1 ..).trans (hj j), fields_sum hr hp⟩
  · have h := hnx k hk
    have := hlive 0
    rw [hgives _ (batching_told _ _ _ _ _) 0 x hx k hk, Prog.readAdd, Prog.readSmul, Prog.readOne, mul_one] at h
    exact (zero_add _).symm.trans ((congrArg (· + x k) (hk0 _ (by omega)).symm).trans (h.trans (by norm_num)))
  · have e : ((tD key).plan.count (tD key) true).1 = 6130 * 4 + 2816 + (4 + 1284 * 4) + 8 := rfl
    rw [V1, hgd k c, hk, cut_fst, if_pos (by omega)]
    exact if_congr (by omega) rfl rfl
  · have := hlive 0
    simp only [V, hκ, Plan.ended, htold, true_and, hp, flat_μ₁, if_pos hk]
    refine (if_pos (show _ < 5632 * 4 + (tD key).macCount.2 + 16 by omega)).trans ?_
    simp only [vD, v₁, if_pos (show 2816 * candidateOf (tD key) r₂ 0 + k < 22528 by omega), show (2816 * candidateOf (tD key) r₂ 0 + k) % 2816 = k by omega]
    split_ifs <;> simp

attribute [local irreducible] pickOffset least Up.Table.pick in
theorem ready_duo : ∃ g w s key sk Ky D pool o c ci u P σ, Poised g w s key sk Ky D pool o c ci u P σ := by
  obtain ⟨rng, pass, hbits, s2, gate⟩ := key_facts
  have hG := duo0_ok
  have sz {n b : ℕ} {v : Fin n → ℤ} (h : ∀ i, (v i).natAbs ≤ b) : size v ≤ b := Finset.sup_le fun i _ => h i
  obtain ⟨g, hA₁, t1, hver⟩ := verifies_odd
  obtain ⟨key, w₀, s₀, Ky, hp, hst, hP0, hhome, hT, hK0, tags, hrec, hline, hlen, hruns₀, hplace, whole⟩ :=
    key_placed duo0_ok rfl mk0D_ok duo0_hon_ne (by rw [mk0D_hon]; decide) (by decide) (by decide) g rng hbits sizeD
  let t : Task duo0 := tD key
  have okt : t.Ok := duo0_tb_ok key hhome
  have hon_all (j) : j ∈ hon t := honD key j
  have all3 : duo0.members 0 \ duo0.corrupt = univ := eq_univ_of_forall hon_all
  rw [all3] at hlen hplace
  let j₀ : Party duo0 := ⟨0, by decide⟩
  generalize hr : batchRepliesC t w₀.runs.length = r
  obtain ⟨T, N, κ, u, V, ⟨hN, h30⟩, hcalm, hdone, hu, hux, same, hlate, vpad, hgd, hu0, hm0, hn0, h0, hj, hfields⟩ := valued hhome _ hr.symm
  have f1 : t.f = 1 := rfl
  obtain ⟨w, s, Dr, no, o, c, pool, hpN, hDt, hno, ⟨hlen', hat⟩, ⟨htab, hcut⟩, hsuf, ⟨pK, pA, pd, pim⟩, hall⟩ := ready_placed g (t := t) (u := Ky) rfl ⟨j₀, hon_all _⟩ hG okt rfl
    hst (fun x hx _ => hline x hx) hP0 δ₁_mem nofun (by omega) hr.symm hcalm hdone
  obtain ⟨mid, hcut⟩ := hcut rfl (hp.imp fun _ h => h.1) fun a ha => (hruns₀ a ha).1
  have hruns (j) (hj : j ∈ hon t) : runAt t T δ₁ r N j ∈ w.runs := List.mem_of_getElem? (hat j hj)
  choose hc hkey hout ci ai hci hseat hdg hown hkept using fun j => hall j (hon_all j)
  rw [f1] at hc hkey
  have all := (hp.trans hpN).le (show _ ≤ 256 by
    rw [mk0D_hon, show hon t = univ from eq_univ_of_forall hon_all, show #(univ : Finset (Party duo0)) = 3 from card_fin 3]; omega)
  obtain ⟨_, hPall, -⟩ := id all
  obtain ⟨_, hpN, -⟩ := hpN
  obtain ⟨_, hp, -⟩ := hp
  have hinv0 : Approvals.Core.Inv ((Play.init : Play duo0).1, (Play.init : Play duo0).2.1) :=
    ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
  have hsane : w.Sane Task.plan := sane_reached hG ⟨_, hPall.1⟩
  have fit (j) (x) (hx : x ≠ Output.pad) : o j x = curve 1 c (duo0.point j) x := by rw [← hc j, update_of_ne hx]
  have off (j x) (h1 : x ≠ Output.key) (h2 : x ≠ .pad) : o j x = V x := by rw [hout j x h1, same, Pi.add_apply, Pi.single_eq_of_ne h2, add_zero]
  have pads (j) : padOver j univ (own' t T δ₁ j).streams .online = 0 := by simp [padOver, own', ownOf, hlate, Witness.nth_zero']
  have opad (j) : o j .pad = 0 := by
    rw [hout j .pad nofun, same, Pi.add_apply, vpad, Pi.single_eq_same, zero_add, show t.padSet j = univ from duo0_on0, pads]
  have tot {X : ℕ → Vals} (x) (hx : x ≠ Output.pad) (h : ∀ j, o j x = curve 1 X (duo0.point j)) : c 0 x = X 0 :=
    (curve_total hG okt rfl (E := o) (Lin.name x) (c := (c · x)) fun j _ => (fit j x hx).trans (by simp [curve, Finset.sum_apply]; rfl)).trans
      (curve_total hG okt rfl (E := o) (Lin.name x) (c := X) fun j _ => h j).symm
  have cK (x) (h1 : x ≠ Output.key) (h2 : x ≠ .pad) : c 0 x = V x :=
    tot (X := fun m => match m with | 0 => V x | _ => 0) x h2 fun j => (off j x h1 h2).trans (by simp [curve, sum_range_succ])
  have cY : c 0 .key = keyAndGram Class.c32.row s₁ := (tot (X := fun m => MoulinMajority.cut (2944, 1280) (Ky m)) .key nofun fun j => (hkey j).trans (cut_curveC ..)).trans hK0
  rw [← cK (.cross 0) nofun nofun] at hu0; rw [← cK .keyMask nofun nofun] at hm0; rw [← cK (.nonce 0) nofun nofun] at hn0; rw [← cK (.noise 0) nofun nofun] at h0 hj
  replace hn0 : ∀ k < 2816, c 0 (.nonce 0) k = (((flat x₁ k : ℤ) : Fp), ((flat μ₁ k : ℤ) : Fq)) := fun k hk => by rw [hn0 k hk, flat_x₁ hk]; norm_num
  replace hux : ∀ k < 2816, u k = (flat x₁ k : ℤ) := fun k hk => by rw [hux k hk, flat_x₁ hk]; norm_num
  let a := runAt t T δ₁ r N j₀
  have adg : a.transcript = D t T δ₁ r N := runAt_dg ..
  obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have akept : a.result = some κ := by
    subst hn
    simp only [a, runAt, t, hdone j₀ (on0 _)]
  have arid : a.transcript.sid = some (rid₀ t T δ₁ r) := by rw [adg, hn]; exact D_rid ..
  obtain ⟨ca, hca⟩ := List.getElem?_of_mem (hruns j₀ (hon_all _))
  have four : 4 ≤ N := by
    have := (Later.kept_long hG (hsane.runs ca a hca) akept).2.1 (by rw [adg]; rfl)
    rwa [adg, D, List.length_reverse, L_length] at this
  have word (e : Transcript duo0) (h : (D t T δ₁ r N).past <:+ e.past) : (e.reply 4).word = 0 := by
    obtain ⟨l, h⟩ := h
    have e' : e.past = l ++ (L t T δ₁ r N).reverse := h.symm
    rw [Transcript.reply, e', List.reverse_append, List.reverse_reverse, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [L_length]; omega), List.getElem?_eq_getElem (by rw [L_length]; omega), Option.getD_some]
    exact words_of (fun n => by rw [← hr]; simp only [batchRepliesC]; split_ifs <;> rfl) _ _ _ _ (List.getElem_mem _)
  have round (u : ℕ → Fp) (h : ∀ k < 2816, u k = (flat x₁ k : ℤ)) :
      modq (rounded t u 0).1 = modq ρ₁.1 ∧ modq (rounded t u 0).2 = modq ρ₁.2 := batch_made.2 key u h
  have rho : Common.image A₁ (rounded t u 0) = Common.image A₁ ρ₁ := by simp only [Common.image, round u hux]
  rw [hA₁] at pA pim
  have img : pool.image 0 = some (Common.image A₁ ρ₁) := by
    rw [pim]
    simp only [hu, word _ (List.suffix_refl _), Option.map_some, rho, Pi.zero_apply, Prod.snd_zero, zero_add]
  obtain ⟨pick, acc, others, less⟩ := hver key.rho
  rw [hA₁] at hT
  have hpk : key.pk A₁ = ⟨key.rho, A₁, high (Common.image A₁ s₁)⟩ := by rw [hT]; rfl
  rw [← hpk] at pick acc others less
  generalize hwt : (enc' 14 (Common.image A₁ (μ₁ + ρ₁)) : Digits) = wt at pick acc others less
  generalize hP : (⟨least Class.c32.row A₁ wt 0, take 48 Live.fineOut, Live.fineBall⟩ : Pick) = P at pick acc others less
  have Pc : Live.fineBall = P.c := congrArg (·.c) hP
  have gv : testShare t pool.maskedKey P.c 0 (c 0) = ((logRatio Class.c32.row x₁ s₁ Live.fineBall : ℤ) : Fp) + ((2 ^ 41 : ℕ) : Fp) := by
    have e := gv_true t x₁ s₁ (m := fun _ => 0) (d := pool.maskedKey) (o := c 0) (τ := 0)
      (fun k hk => by
        simp only [pd, cut_fst, if_pos hk, Pi.sub_apply, Prod.fst_sub, hm0, cY, sub_zero, zero_add]; exact FirstBatch.plain_low _ _ hk)
      (fun k hk => (congrArg (·.1) (hn0 k hk)).trans (by simp only [flat, nth_eq, modP]; split_ifs <;> simp))
      (fun k _ => (hu0 k).trans (by simp [slot, ntt])) (fun k hk => by
        rw [cY]; simp [keyAndGram, MoulinMajority.cut, show 2816 + k < 2944 by omega]; rfl) Live.fineBall
    rw [← Pc, e, h0]; rfl
  have low (k : Fin (5 * 256)) : (c 0 (.nonce 0) k).2 = modq μ₁.1 k := by
    have := k.2
    refine (congrArg (·.2) (hn0 k (by omega))).trans ?_
    show ((flat μ₁ k : ℤ) : Fq) = _
    rw [flat, if_pos (by omega), nth_fin]; rfl
  have at' : a.transcript.task = t := by rw [adg]; rfl
  have mate (i) := mate_runAt hsane hN (hruns i (hon_all i)) at' (by rw [adg])
  have f0 : roundedSum w a.transcript 0 = 0 := funext fun k => by
    refine Eq.trans (sum_congr (by rw [at']) fun i _ => ?_) (hfields (2816 * roundingPair a.transcript 0 + k))
    have long := log_long hsane hN (hruns i (hon_all i))
    rw [mate, Option.elim_some, List.getElem?_eq_getElem (by rw [List.length_reverse]; omega), Option.elim_some,
      told_runAt rfl rfl hsane hN (hruns i (hon_all i)) htab rfl _ (List.getElem?_eq_getElem (by rw [List.length_reverse]; omega))]
  have r3 : Dr.reply 3 = a.transcript.reply 3 := by
    obtain ⟨l, h⟩ := hsuf
    have e' : Dr.past = l ++ (L t T δ₁ r N).reverse := h.symm
    rw [adg, Transcript.reply, Transcript.reply, e', D, List.reverse_append, List.reverse_reverse, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [L_length]; omega)]
  have mate' (i) := mate_runAt hsane hN (hruns i (hon_all i)) hDt hsuf
  have pub (k) : pubOf w key Dr u k = (flat (rounded t u 0) k : ℤ) := by
    have e : dy w Dr (2816 * candidateOf t (Dr.reply 3) 0 + k) = roundedSum w a.transcript 0 k := by
      rw [dy, roundedSum, roundingPair, hDt, at', r3]
      exact sum_congr rfl fun i _ => by rw [mate, mate']
    rw [pubOf, e, f0]; exact zero_add _
  obtain ⟨r1, r2⟩ := round u hux
  have e : both (fun i => (c 0 (.nonce 0) i).2 + pubOf w key Dr u i) = (modq (μ₁ + ρ₁).1, modq (μ₁ + ρ₁).2) := by
    simp only [pub]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> have := i.2
    · show (c 0 (.nonce 0) i).2 + ((flat _ i : ℤ) : Fq) = ((μ₁.1 i + ρ₁.1 i : ℤ) : Fq)
      rw [hn0 i (by omega)]
      simp only [flat, if_pos (show i.val < 1280 by omega), nth_fin, Int.cast_add]
      exact congrArg (_ + ·) (congrFun r1 i)
    · show (c 0 (.nonce 0) (1280 + i)).2 + ((flat _ (1280 + i) : ℤ) : Fq) = ((μ₁.2 i + ρ₁.2 i : ℤ) : Fq)
      rw [hn0 _ (by omega)]
      simp only [flat, if_neg (show ¬ 1280 + i.val < 1280 by omega), Nat.add_sub_cancel_left, nth_fin, Int.cast_add]
      exact congrArg (_ + ·) (congrFun r2 i)
  have im : imageOf A₁ (fun i => (c 0 (.nonce 0) i).2 + pubOf w key Dr u i) = Common.image A₁ (μ₁ + ρ₁) := by simp only [imageOf, e]; rfl
  have y1 : (fun i : Fin (5 * 256) => (c 0 (.nonce 0) i).2) = modq μ₁.1 := funext low
  have p1 (i : Fin (5 * 256)) : pubOf w key Dr u i = modq ρ₁.1 i := by
    have := i.2
    rw [pub, ← r1, flat, if_pos (by omega), nth_fin]; rfl
  have res (i) : (runAt t T δ₁ r N i).result = some κ := by
    subst hn
    simp only [runAt, t, hdone i (on0 _)]
  have kq (k : Fin (5 * 256)) : (c 0 .key k).2 = modq s₁.1 k := by
    have := k.2
    rw [cY]; simp [keyAndGram, MoulinMajority.cut, flat, show k.val < 1280 by omega, show k.val < 2816 by omega, nth_fin, modq]
  have at512 : (c 0 (.nonce 0) (⟨512, by norm_num⟩ : Fin (5 * 256))).2 + scale P.c (modq s₁.1) ⟨512, by norm_num⟩ = 3 := by
    rw [low, ← Pc, ← Common.modq_scale, modq, modq, scale_key, if_neg (by decide)]; simp [μ₁]
  have keep (j x) (hx : x ≠ Output.part) : keeperKeep t pool o j x = o j x := update_of_ne hx ..
  have dep (j) : depositShare t j pool (keeperKeep t pool o j) = depositShare t j pool (o j) := term_update_part ..
  have lessZ (l) (ne : l ≠ []) (hl : l.Sublist [modq μ₁.1, modq ρ₁.1, Correct.offset P.k, scale P.c (modq s₁.1)]) := by
    rw [← Pc] at hl
    exact (sum_odd P.k ne hl).elim fun v h => h.1.symm ▸ less v h.2.1 h.2.2
  refine ⟨g, w, s, key, s₁, Ky, Dr, pool, keeperKeep t pool o, c, ci, u, P, assemble (key.pk A₁) wt P (modq (μ₁ + ρ₁).1 + offset P.k + scale P.c (modq s₁.1)),
    all, ⟨_, mid, _, T, κ, hcut, (rid_suffix hDt hsuf (D_past_ne hN)).trans (adg ▸ arid), fun j => ⟨(hrec j (hon_all j)).2, (hrec j (hon_all j)).1, (keep j .key nofun).trans (hkey j)⟩,
      fun i => ⟨_, mate' i, res i⟩, fun j => ⟨own' t T δ₁ j, rfl, fun x a b c => by rw [keep j x c, off j x a b, same], by rw [keep j .pad nofun, opad, pads]⟩⟩,
    hhome, ⟨rng, by rw [hA₁]; exact hT⟩, hK0, tags, fun j => ⟨reports_path hpN.1 _ (hrec j (hon_all j)).2, recs_path' hpN.1 _ (hrec j (hon_all j)).1⟩, fun h => ?_,
    waves_pathN hG hPall hinv0, plain_path hG all.walk hinv0 ⟨nofun, nofun, nofun⟩, fun j k => ?_, hDt, okt,
    fun j => ⟨_, hci j, hseat j, hdg j, by rw [hown], hkept j⟩, fun j x a b => (keep j x b).trans (fit j x a), fun j => (keep j .pad nofun).trans (opad j),
    fun j => (update_self ..).trans (dep j).symm, fun k hk => ?_, fun i => ⟨_, mate' i, κ, res i, hu⟩, pA.trans (hA₁ _).symm, pK,
    ⟨_, img, fun k => ?_⟩, ?_, funext kq, ?_, ⟨_, at512⟩, ⟨⟨512, by norm_num⟩, ?_⟩, rfl, ?_, Pc ▸ Live.fine_weight, by rw [pA, hpk, ← Pc]; exact t1,
    by rw [pA]; exact acc, by rw [pA]; exact others, fun v hv => ?_, by rw [pA]; exact less,
    μ₁.1 + scale Live.fineBall s₁.1, fun i => by
      have := abs_le.1 (scale_le i)
      simp only [Pi.add_apply, μ₁, abs_le]; split_ifs <;> omega,
    ⟨⟨0, by norm_num⟩, by simp only [Pi.add_apply, scale_key, μ₁]; decide⟩, fun i => by rw [low, Keyed.modq_add, Common.modq_scale, Pc]; rfl⟩
  · simpa [s₁] using congrFun h ⟨768, by norm_num⟩
  · have gr := grows_path hG hpN.1 (sane_reached hG ⟨_, hp.1⟩)
    have old (i : Party duo0) : ∃ b, w.runs[i.val]? = some b ∧ b.party = i ∧ b.transcript.task.cap.1 = 0 := by
      obtain ⟨b, hb, e⟩ := hplace i (mem_univ _)
      rw [Fin.sort_univ, List.idxOf_finRange] at hb
      obtain ⟨b', h1, h2, h3, -⟩ := gr.runs _ _ hb
      exact ⟨b', h1, h2.trans e, by rw [h3, (hruns₀ b (List.mem_of_getElem? hb)).2]; rfl⟩
    have new (i : Party duo0) : ∃ b, w.runs[3 + i.val]? = some b ∧ b.party = i ∧ b.transcript.task.cap.1 = 1 := by
      have h := hat i (hon_all i)
      rw [numberedC, hlen, show hon t = univ from eq_univ_of_forall hon_all, Fin.sort_univ, List.idxOf_finRange] at h
      exact ⟨_, h, runAt_seat .., by rw [runAt_dg]; rfl⟩
    have six : w.runs.length = 6 := by rw [hlen', hlen, show hon t = univ from eq_univ_of_forall hon_all]; rfl
    obtain ⟨b₀, e₀, p₀, k₀⟩ := old ⟨0, by decide⟩; obtain ⟨b₁, e₁, p₁, k₁⟩ := old ⟨1, by decide⟩; obtain ⟨b₂, e₂, p₂, k₂⟩ := old ⟨2, by decide⟩
    obtain ⟨b₃, e₃, p₃, k₃⟩ := new ⟨0, by decide⟩; obtain ⟨b₄, e₄, p₄, k₄⟩ := new ⟨1, by decide⟩; obtain ⟨b₅, e₅, p₅, k₅⟩ := new ⟨2, by decide⟩
    have all6 : w.runs = [b₀, b₁, b₂, b₃, b₄, b₅] := List.ext_getElem? fun n => by
      rcases n with _ | _ | _ | _ | _ | _ | n
      exacts [e₀, e₁, e₂, e₃, e₄, e₅, by rw [List.getElem?_eq_none (by omega)]; rfl]
    simp only [all6, List.countP_cons, List.countP_nil, p₀, p₁, p₂, p₃, p₄, p₅, k₀, k₁, k₂, k₃, k₄, k₅, decide_eq_true_eq, Fin.ext_iff]
    split_ifs <;> omega
  · rw [sum_congr rfl fun j _ => dep j]
    exact helper_term key pool opad (fun j k c => by rw [off j .macKeys nofun nofun]; exact hgd k c) hk
  · have nq : both (fun k => (c 0 (.nonce 0) k).2) = (modq μ₁.1, modq μ₁.2) := by
      refine Prod.ext (funext low) (funext fun i => ?_)
      have := i.2
      show (c 0 (.nonce 0) (1280 + i)).2 = _; rw [hn0 _ (by omega)]
      show ((flat μ₁ _ : ℤ) : Fq) = _
      rw [flat, if_neg (by omega), Nat.add_sub_cancel_left, nth_fin]; rfl
    rw [pA, im, Keyed.image_sum]
    refine congrArg (· + _) ?_
    simp only [imaged, nth_fin, imageOf, nq]; rfl
  · rw [pA, im, hwt, Picked, Up.fixed_bind, Hop.fixed_eval _ (noDraw_digest' _ _), PMF.pure_bind, Hop.fixed_eval _ (noDraw_steer' _ _ _ _), eval_steer]
    exact congrArg PMF.pure pick
  · have ha : Admitted Class.c32.row (testShare t pool.maskedKey P.c 0 (c 0)) 0 := by rw [gv]; exact gate x₁ (sz fun _ => by simp [x₁]) (sz fun _ => by simp [x₁])
    rw [sum_congr rfl fun j _ => hj j, sum_eq_single 0]
    · simp [hotOf]
    · intro j _ h; simp [hotOf, Ne.symm h]
    · intro h; exact absurd (mem_filter.2 ⟨by simp, ha⟩) h
  · have flatK (j) (k : Fin (5 * 256)) : (o j .key k).2 = modq s₁.1 k := by
      have a := whole ⟨0, by decide⟩ (on0 _) ⟨1, by decide⟩ (on0 _) k k.2
      have b := congrArg (fun v : Vals => (v k).2) (hK0.trans cY.symm)
      have line (e : ℕ) : (curve 1 Ky e k).2 = (Ky 0 k).2 + e * (Ky 1 k).2 := by simp [curve, sum_range_succ]
      simp only [MoulinMajority.cut, if_pos (show k.val < 1280 from k.2), kq] at b
      simp only [hkey, MoulinMajority.cut, if_pos (show k.val < 1280 from k.2)]
      change (curve 1 Ky 1 k).2 = (curve 1 Ky 2 k).2 at a
      change (curve 1 Ky _ k).2 = _
      rw [line, line] at a
      rw [line, b, show (Ky 1 k).2 = 0 by push_cast at a; linear_combination -a, mul_zero, add_zero]
    have m (j) : msq P.c 0 (keeperKeep t pool o j) ⟨512, by norm_num⟩ = 3 := by
      rw [msq, keep j (.nonce 0) nofun, keep j .key nofun, off j (.nonce 0) nofun nofun, ← cK (.nonce 0) nofun nofun, funext (flatK j)]; exact at512
    simp only [m]
    rw [tD_signers, sum_pair (by decide), (pair_weights rfl rfl).1, (pair_weights rfl rfl).2]
    decide +kernel
  · simp only [p1, y1, assemble]
    funext k
    rw [show modq (μ₁ + ρ₁).1 = modq μ₁.1 + modq ρ₁.1 from funext fun _ => Int.cast_add _ _]
    simp only [Pi.add_apply]; ring
  · rw [pA]
    simp only [y1, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · have := lessZ [modq μ₁.1, scale P.c (modq s₁.1)] (List.cons_ne_nil _ _) (.cons_cons _ (.cons _ (.cons _ (.refl _))))
      rw [List.sum_cons, List.sum_singleton] at this; exact this
    · have := lessZ [modq μ₁.1] (List.cons_ne_nil _ _) (.cons_cons _ (List.nil_sublist _))
      rw [List.sum_singleton] at this; exact this
    · have := lessZ [scale P.c (modq s₁.1)] (List.cons_ne_nil _ _) (.cons _ (.cons _ (.cons _ (.refl _))))
      rw [List.sum_singleton] at this; exact this
end MoulinHelped.Fast.Witness
