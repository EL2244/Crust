import MoulinHelped.Sealed.Keys.Witness.HandsKey
import MoulinHelped.Sealed.Keys.Stored.Meet
/-! # Three of six machines make the key 0, and each stores one share -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Witness hiding honest Keys Ready Signs Hands Stored Named
open MoulinHelped.Witness.More
open Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

/-- After a store the steps never store again. -/
def Single : PostCommit G β → Prop
  | .send _ k => ∀ r l, Single (k r l)
  | .ask (.store ..) k => Dry (k ())
  | .ask _ k => ∀ y, Single (k y)
  | _ => True
theorem Dry.single {p : PostCommit G α} {f : α → PostCommit G β} (h : Dry p) (h' : ∀ a, Single (f a)) : Single (p >>= f) := by
  show Single (p.bind f)
  induction p with
  | done a => exact h' a
  | fail => trivial
  | send m k ih => exact fun r l => ih r l (h r l)
  | ask x k ih => cases x <;> first | exact (h.1 _ _ rfl).elim | exact fun y => ih y (h.2 y)
theorem Single.last {p : PostCommit G α} (h : Single p) (b : β) : Single (p >>= fun _ => pure b) := by
  show Single (p.bind _)
  induction p with
  | done a | fail => trivial
  | send m k ih => exact fun r l => ih r l (h r l)
  | ask x k ih =>
    cases x with
    | store key sh => exact Dry.bind (p := k ()) h fun _ => trivial
    | _ => exact fun y => ih y (h y)
theorem single_key (t : Task G) (D₀ j) : Single (keyQ t D₀ j) := by
  have lst (s e x z) : Dry (listing j s e x z : PostCommit G _) := fun _ _ => trivial
  have ex (m) : Dry (exchange m : PostCommit G _) := fun _ _ => trivial
  have ak (x) (h : ∀ key sh, x ≠ .store key sh) : Dry (ask x : PostCommit G _) := ⟨h, fun _ => trivial⟩
  have opn (x z) : Dry (openChecked t j x z) := (lst _ _ _ _).bind fun _ => (dry_fitted ..).bind fun _ => trivial
  refine Single.last (p := keygenFinish t j _ _ _) ?_ none
  unfold keygenFinish
  refine Dry.single (ex _) fun ⟨_, _⟩ => Dry.single (opn _ _) fun _ => Dry.single (ak _ nofun) fun _ => Dry.single (ak _ nofun) fun _ => Dry.single ?_ fun ⟨_, _⟩ =>
    (dry_require _).single fun _ => (dry_require _).single fun _ => Dry.single ?_ fun _ _ _ => ⟨nofun, fun _ => trivial⟩
  swap
  · have one (x z) : Dry (do pure ((← fitted t.testers (t.degree true) (← listing j t.testers t.testers x z)) 0) : PostCommit G Vals) :=
      (lst _ _ _ _).bind fun _ => (dry_fitted ..).bind fun _ => trivial
    unfold tagTest
    exact (one _ _).bind fun _ => (one _ _).bind fun _ => (one _ _).bind fun _ => (one _ _).bind fun _ => dry_require _
  exact Dry.bind (ex _) fun ⟨_, _⟩ => (dry_fitted ..).bind fun _ => (lst _ _ _ _).bind fun _ => (dry_fitted ..).bind fun _ => trivial
theorem Dry.served (g) {p : PostCommit G β} (h : Dry p) : Dry (servedLog g p).2 ∧ ∀ key sh, Ask.store key sh ∉ (servedLog g p).1 := by
  induction p with
  | ask x k ih =>
    cases x with
    | store key sh => exact (h.1 _ _ rfl).elim
    | spend | offsets => exact ⟨h, nofun⟩
    | _ => exact ⟨(ih _ (h.2 _)).1, fun key sh m => (List.mem_cons.1 m).elim nofun ((ih _ (h.2 _)).2 key sh)⟩
  | _ => exact ⟨h, nofun⟩
theorem Dry.single' {p : PostCommit G β} (h : Dry p) : Single p := by
  induction p with
  | done a | fail => trivial
  | send m k ih => exact fun r l => ih r l (h r l)
  | ask x k ih => cases x <;> first | exact (h.1 _ _ rfl).elim | exact fun y => ih y (h.2 y)
theorem Single.served (g) {p : PostCommit G β} (h : Single p) : Single (servedLog g p).2 ∧ ∀ key sh, Ask.store key sh ∈ (servedLog g p).1 → Dry (servedLog g p).2 := by
  induction p with
  | ask x k ih =>
    cases x with
    | store key sh => exact ⟨(Dry.served g h).1.single', fun _ _ _ => (Dry.served g h).1⟩
    | spend | offsets => exact ⟨h, nofun⟩
    | _ => exact ⟨(ih _ (h _)).1, fun key sh m => (List.mem_cons.1 m).elim nofun ((ih _ (h _)).2 key sh)⟩
  | _ => exact ⟨h, nofun⟩
section
variable (g : Oracles) (t : Task G) (S : Finset (Party G)) (u : Party G → OutputShares) (D₀ : Transcript G) (j : Party G)
theorem single_late : ∀ n, Single (lateAt g t S u (keyQ t D₀) n j).2 ∧
    ∀ key sh, Ask.store key sh ∈ (lateAt g t S u (keyQ t D₀) n j).1 → Dry (lateAt g t S u (keyQ t D₀) n j).2
  | 0 => (single_key t D₀ j).served g
  | n + 1 => by
    have ih := (single_late n).1
    rw [lateAt]; split
    · rename_i e; rw [e] at ih; exact (ih _ _).served g
    · exact ⟨ih, nofun⟩
theorem dry_late {n} (h : Dry (lateAt g t S u (keyQ t D₀) n j).2) :
    Dry (lateAt g t S u (keyQ t D₀) (n + 1) j).2 ∧ ∀ key sh, Ask.store key sh ∉ (lateAt g t S u (keyQ t D₀) (n + 1) j).1 := by
  rw [lateAt]; split
  · rename_i e; rw [e] at h; exact Dry.served g (h _ _)
  · exact ⟨h, nofun⟩
theorem none_before {key sh n} (h : Ask.store key sh ∈ (lateAt g t S u (keyQ t D₀) (n + 1) j).1) {k} (hk : k ≤ n) (own) :
    firstStore own (lateAt g t S u (keyQ t D₀) k j).1 = none := by
  refine Option.eq_none_iff_forall_not_mem.2 fun y m => ?_
  obtain ⟨sh', m, -⟩ := first_mem m
  have d : Dry (lateAt g t S u (keyQ t D₀) n j).2 := Nat.le_induction ((single_late g t S u D₀ j k).2 _ _ m) (fun _ _ d => (dry_late g t S u D₀ j d).1) n hk
  exact (dry_late g t S u D₀ j d).2 _ _ h
end
theorem key_nought (hG : G.Ok) (hC : G.corrupt = ∅) (t : Task G) (htm : t = .keygen 0) (ht : t.Ok) (hD : #t.parties ≤ 2 * t.f + 1) (r : ℕ → Broadcast G)
    (hnonce : ∀ j ∈ G.members 0, (r 0).nonces j = .inl (numbered (Task.keygen 0 : Task G) 0 j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < #(G.members 0))
    (haud : (r 2).audited = ∅) (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) : ∃ T δ N κ key u, ∃ c : ℕ → Vals, let D₀ := D t T δ r N
    KeyEarlyOn 0 T δ r N (fun _ => κ) ∧
    (∀ j ∈ t.parties, u j = κ.out j (own' t T δ j) + Pi.single .pad (padOver j t.parties (own' t T δ j).streams .online)) ∧ (∀ j ∉ t.parties, u j = 0) ∧
    LCalm g t t.parties u (keyQ t D₀) 9 ∧ key.committee = t.committee ∧ key.t = 0 ∧
    (∀ j, Ask.store key (shareOf (firstLate g t t.parties u D₀)) ∈ (lateAt g t t.parties u (keyQ t D₀) 8 j).1) ∧
    cut (2944, 1280) (c 0) = 0 ∧ TrueTags (c 0) ∧ ∀ j ∈ t.parties, shareOf (firstLate g t t.parties u D₀) (u j) = curve t.f c (G.point j) := by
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
  obtain ⟨key, home, -, t0, hst, -⟩ := store_T g t t.parties _ (D t T δ r N) hG ht hn ht.2.1 hA hz hk
  obtain ⟨c, c0, tg, hc⟩ := share_zero g t t.parties _ (D t T δ r N) hG ht hn hz hk
  exact ⟨T, δ, N, κ, key, u, c, he, fun j m => if_pos m, fun j m => if_neg m, lcalm_key t g _ _ 9 (fun n hn j _ => fly_of_nofail t g _ _ _ hn j (hnf n hn j))
    fun n _ i _ j _ _ _ _ _ hi hj => align_key t g _ _ _ n i j hi hj, home, t0, hst, c0, tg, hc⟩
/-- The names after round 1, where party i got the ciphertext φ i ct₀ from each partner. -/
def named (φ : Party G → Ct → Ct) (t : Task G) (i j : Party G) : Option (Handle G) :=
  if i ∈ everyone t ∧ j ∈ mates i t then some (if i < j then (t, ct₀, φ i ct₀) else (t, φ i ct₀, ct₀)) else none
theorem made_with : ∃ (key : KeyInfo) (cy : ℕ → Vals) (W : Wire six) (dec : _) (T : Table six) (N : ℕ), N ≤ 23 ∧ key.committee = 0 ∧ key.t = 0 ∧
    cut (5912, 2608) (cy 0) = cy 0 ∧ cut (2944, 1280) (cy 0) = 0 ∧ TrueTags (cy 0) ∧ W.Undoes dec ∧
    ∀ o, Akin (table Chain.table T 0) o → ∀ M : Task six → Dig → Prop, M (.keygen 0) 0 → ∀ φ, ∃ x c d P b E, ran o (meetWith W φ 0 (.keygen 0) >>= roundsOn W dec 0 (.keygen 0) (N + 1) >>=
      roundOn W dec 0 (.keygen 0) true >>= roundsOn W dec 0 (.keygen 0) 5) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩ = (x, c) ∧ Ringed' (named φ (.keygen 0)) c ∧
      Now o dec 0 (.keygen 0) 0 d M P 0 b E (fun j => if j ∈ six.members 0 then [(key, curve 1 cy (six.point j))] else [])
        (fun j => if j ∈ six.members 0 then some key else none) c x := by
  obtain ⟨T, δ, N, κ, key, u, cy, he, hu, out, calm, home, t0, hst, c0, tg, hc⟩ := key_nought (six_ok) rfl (born six) rfl six_make three_deal
    sixReplies sixReplies_nonce rfl Chain.table fun _ _ _ _ => rfl
  obtain ⟨⟨W, dec, hW⟩, slim, -⟩ := decodes six (six_ok) (by decide)
  let t := born six
  have len : N ≤ 23 := by
    obtain ⟨s, k, e, -⟩ := he.calm.fly (N - 1) (by have := he.long; omega) 0 (by decide)
    have := (along_after (along_keyRun (t := t) (i := 0) nofun six_make) _ e).le
    simp only [List.length_map, L_length, lockK, t] at this; omega
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 + 1 := ⟨N - 2, by have := he.long; omega⟩
  let D₀ := D t T δ sixReplies (n + 1 + 1)
  let z (k) := within (everyone t) none fun j => firstStore (u j) (lateAt Chain.table t t.parties u (keyQ t D₀) k j).1
  have mem {j} : j ∈ everyone t ↔ j ∈ six.members 0 := by rw [all_born]; rfl
  have last (j) (m : j ∈ six.members 0) : z 8 j = some (key, curve 1 cy (six.point j)) :=
    (if_pos (mem.2 m)).trans (((once_late Chain.table t _ u D₀ j (u j) 8).2 _ _ (hst j)).trans (by rw [hc j m]; rfl))
  have early (k) (hk : k ≤ 7) (j) : z k j = none := by
    simp only [z, within]; split_ifs; exacts [none_before _ _ _ _ _ j (hst j) hk _, rfl]
  have short : cut (5912, 2608) (cy 0) = cy 0 := by
    have e : ∀ x : Vals, cut (5912, 2608) x = cutL (5912, 2608) x := fun _ => rfl
    have one := through_curve (trio2_inj 0) (trio2_le 0) (f := 1) (by decide) cy 0
    rw [show curve 1 cy 0 = cy 0 by simp [curve, sum_range_succ']] at one
    rw [← one, MoulinMajority.through, e, map_sum]
    refine sum_congr rfl fun j m => ?_
    rw [map_smul, ← e, show curve 1 cy ((trio 2).point j) = _ from (hc j m).symm]
    simp only [shareOf, keyTagged, cut_cut, min_self]
  refine ⟨key, cy, W, dec, T, n + 1 + 1, len, home, t0, short, c0, tg, hW, fun o' like M hM φ => ?_⟩
  obtain ⟨p, rfl⟩ := akin_over like
  set o := laid Chain.table p
  have fit : FitOn W o dec T δ sixReplies (n + 1 + 1) := ⟨akin_flat like, dealers_all t rfl three_deal, rfl, hW,
    akin_wide like, he.calm, fun k v => if_neg v, fun i => (slim 0 i six_make).1⟩
  have brief (j) (m : j ∈ t.parties) : Brief (u j) := by
    obtain ⟨γ, e⟩ := after_engine (T := T) (δ := δ) (r := sixReplies) (n := n + 1 + 1) (by omega) j
    have := yields_after (slim 0 j six_make).2.1 γ
    rw [← e, he.done j m] at this
    simpa [Brief, hu j m] using this j (own' t T δ j)
  choose k ek using fun j => after_one t T δ sixReplies j rfl
  obtain ⟨x₁, c₁, e₁, ring, b₁⟩ := meet_with φ (W := W) (dec := dec) (p := 0) (t := t) (rid := 0) (M := M) (c := ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩) fit.flat
    ⟨clear_start, fun _ _ ⟨_, _, _, _, _, _, m, _⟩ => (nomatch m), nofun, fun _ => rfl⟩ six_make not_batch hM (akin_name like _) (T := T)
    (fun _ _ _ => (akin_streams like ..).trans (if_pos rfl)) (R := fun _ => []) (v := 0) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => ⟨.nil, nofun⟩) (κ := fun _ _ => none) (fun i _ => by unfold Desk.holds; split_ifs <;> rfl)
    (fun i hi j m => ⟨mem_erase.2 ⟨(mem_erase.1 m).1.symm, all_born ▸ hi⟩, all_born ▸ (mem_erase.1 m).2⟩) fun j => ⟨_, rfl, ek j⟩
  have ring₁ : Ringed' (named φ t) c₁ := fun i => ⟨fun a m => (ring i a m).2.trans (funext fun j => by simp only [named, (ring i a m).1, true_and]),
    fun r m => by rw [List.map_eq_nil_iff.1 (b₁.recs i)] at m; cases m⟩
  obtain ⟨x₂, c₂, e₂, b₂⟩ := befores_on fit hM (b₁.mono (fun j _ m e => ⟨_, _, k j, e, rfl, rfl, rfl, ek j, rfl, rfl⟩)
    (funext fun j => ite_congr rfl (fun _ => by simp only [bodies, nextBody, t, ek]; rfl) fun _ => rfl)
    (funext fun j => by simp only [within, tagSets, Sealed.Seen.echoOf, t, ek, ite_self]) rfl rfl) n (by omega)
  obtain ⟨x₃, c₃, e₃, b₃⟩ := commit_on (u := u) (D₀ := D₀) fit hM (Nat.succ_ne_zero _) he.done hu (by
    have := L_head t T δ sixReplies (n + 1)
    simp only [D₀, D, Transcript.reply, List.reverse_reverse, Nat.sub_self, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, this]; rfl) brief b₂
  have round (k) (hk : k + 1 < 9) {sp e ks} (hs : (keyKinds t).drop k = (e, sp) :: ks) {d l Z c x} (b : AfterOn (W := W) o dec M u D₀ k d l Z c x) :=
    late_on fit hM calm hk brief out (sp := sp) (by
      have (j s k') (v : stage o u D₀ k j = .send s k') : s.spread = sp := by
        have : Kinds ((e, sp) :: ks) (stage o u D₀ k j) := hs ▸ kinds_lq t Chain.table t.parties u D₀ k j
        rw [v] at this
        obtain ⟨_, _, _, e, -, v, -⟩ := this; cases e; exact v
      obtain ⟨i, hi⟩ := six_make.2.1
      obtain ⟨s, k', v, -⟩ := calm.fly k (by omega) i hi
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact ⟨fun w => ⟨i, hi, s, k', v, (this _ _ _ v).trans w⟩, fun ⟨j, _, s, k', v, w⟩ => (this _ _ _ v).symm.trans w⟩) b
  obtain ⟨x₄, c₄, e₄, b₄⟩ := round 0 (by decide) rfl b₃
  obtain ⟨x₅, c₅, e₅, b₅⟩ := round 1 (by decide) rfl b₄
  obtain ⟨x₆, c₆, e₆, b₆⟩ := round 2 (by decide) rfl b₅
  obtain ⟨y₁, d₁, f₁, b₆⟩ := round 3 (by decide) rfl b₆
  obtain ⟨y₂, d₂, f₂, b₆⟩ := round 4 (by decide) rfl b₆
  obtain ⟨y₃, d₃, f₃, b₆⟩ := round 5 (by decide) rfl b₆
  obtain ⟨y₄, d₄, f₄, b₆⟩ := round 6 (by decide) rfl b₆
  obtain ⟨x₇, c₇, f₅, b₇⟩ := round 7 (by decide) rfl b₆
  have e₇ : ran o (roundsOn W dec 0 (.keygen 0) 5 x₆) c₆ = (x₇, c₇) :=
    (ran_then o ((ran_then o ((ran_then o ((ran_then o ((ran_then o (ran_pure o x₆ c₆)).trans f₁)).trans f₂)).trans f₃)).trans f₄)).trans f₅
  refine ⟨x₇, c₇, _, _, _, _, (ran_then o ((ran_then o ((ran_then o e₁).trans ((ran_then o ((ran_then o ((ran_then o e₂).trans e₃)).trans e₄)).trans e₅))).trans e₆)).trans e₇, ?_,
    b₇.mono (fun _ _ _ => id) rfl rfl (funext fun j => ?_) (funext fun j => ?_)⟩
  · have r₅ : ran o (roundsOn W dec 0 t (n + 1 + 1 + 1) x₁) c₁ = (x₅, c₅) := (ran_then o ((ran_then o ((ran_then o e₂).trans e₃)).trans e₄)).trans e₅
    have a₅ := ringed_ran (o := o) (mild_rounds (dec := dec) t (n + 1 + 1 + 1) x₁) ring₁
    rw [r₅] at a₅
    have a₆ := ringed_ran (o := o) (mild_round (dec := dec) t true x₅) a₅
    rw [e₆] at a₆
    have a₇ := ringed_ran (o := o) (mild_rounds (dec := dec) (.keygen 0) 5 x₆) a₆
    rwa [e₇] at a₇
  · show [] ++ (z 1 j).toList ++ (z 2 j).toList ++ (z 3 j).toList ++ (z 4 j).toList ++ (z 5 j).toList ++ (z 6 j).toList ++ (z 7 j).toList ++ (z 8 j).toList = _
    rw [early 1 (by decide), early 2 (by decide), early 3 (by decide), early 4 (by decide), early 5 (by decide), early 6 (by decide), early 7 (by decide)]
    split_ifs with m
    · rw [last j m]; rfl
    · simp only [z, within, if_neg (mt mem.1 m)]; rfl
  show (z 8 j).map _ = _
  split_ifs with m
  · rw [last j m]; rfl
  · simp only [z, within, if_neg (mt mem.1 m)]; rfl
end MoulinHelped.Sealed.Keys.Seen
