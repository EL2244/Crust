import MoulinMajority.Sealed.Keys.Witness.HandsMake
/-! # Three of six machines make the key 0 -/
noncomputable section
namespace MoulinMajority.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Witness hiding honest Keys Ready Signs Hands Stored Named
open MoulinMajority.Witness.More
open Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora X)

/-- The course of a key generation in committee 0 that ends with shares of the key 0. -/
theorem key_some {G : Setup} (hG : G.Ok) (hC : G.corrupt = ∅) (t : Task G) (htm : t = .keygen 0) (ht : t.Ok) (hD : #t.parties ≤ 2 * t.f + 1) (r : ℕ → Broadcast G)
    (hnonce : ∀ j ∈ G.members 0, (r 0).nonces j = .inl (numbered (Task.keygen 0 : Task G) 0 j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < #(G.members 0))
    (haud : (r 2).audited = ∅) (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) : ∃ T δ N κ key u, ∃ c : ℕ → Vals, let D₀ := D t T δ r N
    KeyEarlyOn 0 T δ r N (fun _ => κ) ∧
    (∀ j ∈ t.parties, u j = κ.out j (own' t T δ j) + Pi.single .pad (padOver j t.parties (own' t T δ j).streams .online)) ∧ (∀ j ∉ t.parties, u j = 0) ∧
    LCalm g t t.parties u (keyQ t D₀) 5 ∧ key.committee = t.committee ∧
    (∀ j, Ask.store key (shareOf (firstLate g t t.parties u D₀)) ∈ (lateAt g t t.parties u (keyQ t D₀) 4 j).1) ∧
    c 0 = 0 ∧ ∀ j ∈ t.parties, shareOf (firstLate g t t.parties u D₀) (u j) = curve t.f c (G.point j) := by
  obtain ⟨δ, hδ⟩ := exists_dith
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    subst htm; show _ ≤ _ + _ + 32 + _ + _; omega
  have hn : t.receivers = ∅ := by rw [htm]; rfl
  have hk : t.slots = 0 := by rw [htm]; rfl
  obtain ⟨T, hb, hT⟩ := make_values_key shifts hG hC t htm ht (planned G hG t ht hk) (make_core_nonempty hC t htm ht.2.1)
    (make_core_sub t htm) hlen δ sg0 sg0_ne
  obtain ⟨N, κ, he⟩ := key_early_on planned hG hC t htm ht T δ r hδ hnonce haud hb
    (program_sure_make t 0 htm _ fun n h1 h2 => (hT n h2).trans (sg0_gate n h1))
  obtain ⟨i, hi⟩ := ht.2.1
  let u (j) : OutputShares := if j ∈ t.parties then κ.out j (own' t T δ j) + Pi.single .pad (padOver j t.parties (own' t T δ j).streams .online) else 0
  have hz : ZeroKeep t u := Witness.zero_out _ t 0 _ _ i κ _ _ hG htm ht (agree_ownOf t T (dithOf t δ))
    (replies_true t (own' t T δ) r (fun _ => by rw [haud, htm]; exact ⟨rfl, empty_subset _⟩) hk) (by subst htm; exact he.done i hi) hT
    (pad_cancel_all t T δ (dealers_all t htm hD)) fun j m => if_pos m
  have hnf := (late_goes _ g t t.parties _ (D t T δ r N) hG ht hn hk ht.2.1 hA hz).nofail
  obtain ⟨key, home, -, -, hst, -⟩ := store_T g t t.parties _ (D t T δ r N) hG ht hn ht.2.1 hA hz hk
  obtain ⟨c, hc0, hc⟩ := share_zero g t t.parties _ (D t T δ r N) hG ht hz hk
  exact ⟨T, δ, N, κ, key, u, c, he, fun j m => if_pos m, fun j m => if_neg m, lcalm_key t g _ _ 5 (fun n hn j _ => fly_of_nofail t g _ _ _ hn j (hnf n hn j))
    fun n _ i _ j _ _ _ _ _ hi hj => align_key t g _ _ _ n i j hi hj, home, hst, hc0, hc⟩
theorem three_deal : #(born (trio 2)).parties ≤ 2 * (born (trio 2)).f + 1 := by show #((trio 2).members 0) ≤ 2 * ((3 - 1) / 2) + 1; decide
/-- The network makes the key. Its three holders store shares on one line through 0, and the other machines store nothing. -/
theorem made_on : ∃ (key : KeyInfo) (cy : ℕ → Vals) (W : Wire (trio 2)) (dec : _) (T : Table (trio 2)) (N : ℕ) (R : _), key.committee = 0 ∧ cy 0 = 0 ∧ Undoes W dec ∧
    (∀ j ∈ (trio 2).members 0, (∀ y ∈ R j, y.2 = curve 1 cy ((trio 2).point j)) ∧ key ∈ (R j).map (·.1)) ∧ (∀ j ∉ (trio 2).members 0, R j = []) ∧
    ∀ o, Akin (table Chain.table T 0) o → ∀ M : Task (trio 2) → Dig → Prop, M (.keygen 0) 0 → ∃ x c d P b E, ran o (meetOn W 0 (.keygen 0) >>= roundsOn W dec 0 (.keygen 0) (N + 1) >>=
      roundOn W dec 0 (.keygen 0) true >>= roundOn W dec 0 (.keygen 0) false) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩ = (x, c) ∧
      Now o dec 0 (.keygen 0) 0 d M P 0 b E R (fun j => if j ∈ (trio 2).members 0 then some key else none) c x := by
  obtain ⟨T, δ, N, κ, key, u, cy, he, hu, out, calm, home, hst, c0, hc⟩ := key_some (trio_ok 2) rfl (born (trio 2)) rfl make_ok_trio2 three_deal
    keyReplies2 keyReplies2_nonce rfl Chain.table fun _ _ _ _ => rfl
  obtain ⟨⟨W, dec, hW⟩, -, slim, -⟩ := decodes (trio 2) (trio_ok 2) (by decide)
  let t := born (trio 2)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 + 1 := ⟨N - 2, by have := he.long; omega⟩
  let D₀ := D t T δ keyReplies2 (n + 1 + 1)
  let z (k) := within (everyone t) none fun j => firstStore (u j) (lateAt Chain.table t t.parties u (keyQ t D₀) k j).1
  have mem {j} : j ∈ everyone t ↔ j ∈ (trio 2).members 0 := by rw [all_born]; rfl
  have last (j) (m : j ∈ (trio 2).members 0) : z 4 j = some (key, curve 1 cy ((trio 2).point j)) :=
    (if_pos (mem.2 m)).trans (((once_late Chain.table t _ u D₀ j (u j) 4).2 _ _ (hst j)).trans (by rw [hc j m]; rfl))
  refine ⟨key, cy, W, dec, T, n + 1 + 1, fun j => [] ++ (z 1 j).toList ++ (z 2 j).toList ++ (z 3 j).toList ++ (z 4 j).toList, home, c0, hW,
    fun j m => ⟨fun y v => ?_, List.mem_map.2 ⟨_, List.mem_append_right _ (Option.mem_toList.2 (last j m)), rfl⟩⟩,
    fun j m => by simp only [z, within, if_neg (mt mem.1 m)]; rfl, fun o' like M hM => ?_⟩
  · simp only [List.nil_append, List.mem_append, Option.mem_toList, z, within, if_pos (mem.2 m)] at v
    rcases v with ((v | v) | v) | v <;> obtain ⟨sh, w, e⟩ := first_mem v <;> exact e.trans (by rw [store_share _ _ _ _ _ w]; exact hc j m)
  obtain ⟨p, rfl⟩ := akin_over like
  set o := laid Chain.table p
  have fit : FitOn W o dec T δ keyReplies2 (n + 1 + 1) := ⟨akin_flat like, dealers_all t rfl three_deal, rfl, hW,
    akin_wide like, he.calm, fun k v => if_neg v, fun i => (slim 0 i make_ok_trio2).1⟩
  have brief (j) (m : j ∈ t.parties) : Brief (u j) := by
    obtain ⟨γ, e⟩ := after_engine (T := T) (δ := δ) (r := keyReplies2) (n := n + 1 + 1) (by omega) j
    have := yields_after (slim 0 j make_ok_trio2).2.1 γ
    rw [← e, he.done j m] at this
    simpa [Brief, hu j m] using this j (own' t T δ j)
  choose k ek using fun j => after_one t T δ keyReplies2 j rfl
  obtain ⟨x₁, c₁, e₁, b₁⟩ := meet_on (W := W) (dec := dec) (p := 0) (t := t) (rid := 0) (M := M) (c := ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩) fit.flat
    ⟨clear_start, fun _ _ ⟨_, _, _, _, _, _, m, _⟩ => (nomatch m), nofun, fun _ => rfl⟩ make_ok_trio2 not_batch hM (akin_name like _) (T := T)
    (fun _ _ _ => (akin_streams like ..).trans (if_pos rfl)) (R := fun _ => []) (v := 0) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => ⟨.nil, nofun⟩) (fun i _ => by unfold Desk.holds; split_ifs <;> exact ⟨_, rfl⟩) fun j => ⟨_, rfl, ek j⟩
  obtain ⟨x₂, c₂, e₂, b₂⟩ := befores_on fit hM (b₁.mono (fun j _ m e => ⟨_, _, k j, e, rfl, rfl, rfl, ek j, rfl, rfl⟩)
    (funext fun j => ite_congr rfl (fun _ => by simp only [bodies, nextBody, t, ek]; rfl) fun _ => rfl)
    (funext fun j => by simp only [within, tagSets, Sealed.Seen.echoOf, t, ek, ite_self]) rfl rfl) n (by omega)
  obtain ⟨x₃, c₃, e₃, b₃⟩ := commit_on (u := u) (D₀ := D₀) fit hM (Nat.succ_ne_zero _) he.done hu (by
    have := L_head t T δ keyReplies2 (n + 1)
    simp only [D₀, D, Transcript.reply, List.reverse_reverse, Nat.sub_self, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, this]; rfl) brief b₂
  have round (k) (hk : k + 1 < 5) {sp e ks} (hs : (keyKinds t).drop k = (e, sp) :: ks) {d l Z c x} (b : AfterOn (W := W) o dec M u D₀ k d l Z c x) :=
    late_on fit hM calm hk brief out (sp := sp) (by
      have (j s k') (v : stage o u D₀ k j = .send s k') : s.spread = sp := by
        have : Kinds ((e, sp) :: ks) (stage o u D₀ k j) := hs ▸ kinds_lq t Chain.table t.parties u D₀ k j
        rw [v] at this
        obtain ⟨_, _, _, e, -, v, -⟩ := this; cases e; exact v
      obtain ⟨i, hi⟩ := make_ok_trio2.2.1
      obtain ⟨s, k', v, -⟩ := calm.fly k (by omega) i hi
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact ⟨fun w => ⟨i, hi, s, k', v, (this _ _ _ v).trans w⟩, fun ⟨j, _, s, k', v, w⟩ => (this _ _ _ v).symm.trans w⟩) b
  obtain ⟨x₄, c₄, e₄, b₄⟩ := round 0 (by decide) rfl b₃
  obtain ⟨x₅, c₅, e₅, b₅⟩ := round 1 (by decide) rfl b₄
  obtain ⟨x₆, c₆, e₆, b₆⟩ := round 2 (by decide) rfl b₅
  obtain ⟨x₇, c₇, e₇, b₇⟩ := round 3 (by decide) rfl b₆
  refine ⟨x₇, c₇, _, _, _, _, (ran_then o ((ran_then o ((ran_then o e₁).trans ((ran_then o ((ran_then o ((ran_then o e₂).trans e₃)).trans e₄)).trans e₅))).trans e₆)).trans e₇,
    b₇.mono (fun _ _ _ => id) rfl rfl rfl (funext fun j => ?_)⟩
  show (z 4 j).map _ = _
  split_ifs with m
  · rw [last j m]; rfl
  · simp only [z, within, if_neg (mt mem.1 m)]; rfl
end MoulinMajority.Sealed.Keys.Seen
