import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.KeepsStatement
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.SignsRun
import MoulinMajority.Witness.NonzeroKey.All
/-! # A key other than 0 is made and moved -/
noncomputable section
namespace MoulinMajority.ByteMove.Hand
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Core MoulinMajority.Witness MoulinMajority.ByteMove.Hand.Script
open MoulinMajority.ByteMove.Run.Script (fol_done)
open MoulinMajority.Witness.Keyed (sgKey sgKey_ne program_sure_key KeyKeep key_out key_stored key_shared)
theorem key_at {G : Setup} (hG : G.Ok) (hC : G.corrupt = ∅) (t : Task G) (htm : t = .keygen 0) (ht : t.Ok) (hD : #t.parties ≤ 2 * t.f + 1) (r : ℕ → Broadcast G)
    (hnonce : ∀ j ∈ G.members 0, (r 0).nonces j = .inl (numbered (Task.keygen 0 : Task G) 0 j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < #(G.members 0))
    (haud : (r 2).audited = ∅) (g : Oracles) {s : Pair} (hs : InRange s) (hb' : bits t.row s = (true, true)) : ∃ T δ N κ key, ∃ c : ℕ → Vals,
    KeyEarlyOn 0 T δ r N (fun _ => κ) ∧ KeyLateOn g 0 T δ r N (fun _ => κ) (fun _ => 0) 5 key ∧ Common.image (g (Moulin.Proof.Box.Ora.a key.rho)) s = key.t ∧ c 0 = keyAndGram t.row s ∧
    ∀ j ∈ t.parties, shareOf (firstLate g t t.parties (keepOn 0 T δ r N (fun _ => κ) fun _ => 0) (D t T δ r N)) (keepOn 0 T δ r N (fun _ => κ) (fun _ => 0) j) =
      curve t.f c (G.point j) := by
  obtain ⟨δ, hδ⟩ := exists_dith
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    subst htm; show _ ≤ _ + _ + 32 + _ + _; omega
  have hk : t.slots = 0 := by rw [htm]; rfl
  obtain ⟨T, hb, hT⟩ := make_values_key shifts hG hC t htm ht (planned G hG t ht hk) (make_core_nonempty hC t htm ht.2.1) (make_core_sub t htm) hlen δ (sgKey s) sgKey_ne
  obtain ⟨N, κ, he⟩ := key_early_on planned hG hC t htm ht T δ r hδ hnonce haud hb (program_sure_key t 0 htm _ hT)
  obtain ⟨i, hi⟩ := ht.2.1
  have hz : KeyKeep t (keepOn 0 T δ r N (fun _ => κ) fun _ => 0) s := key_out (i := i) hG htm ht (agree_ownOf t T (dithOf t δ))
    (replies_true t (own' t T δ) r (fun _ => by rw [haud, htm]; exact ⟨rfl, empty_subset _⟩) hk) (by subst htm; exact he.done i hi) hs hb' hT
    (pad_cancel_all t T δ (dealers_all t htm hD)) fun j _ => by subst htm; exact keepOn_eq hC 0 T δ r he.long κ j
  obtain ⟨hnf, key, home, hT0, hst, hrep⟩ := key_stored g t t.parties _ (D t T δ r N) hG ht hk ht.2.1 hs hz
  obtain ⟨c, hc0, hc⟩ := key_shared g t t.parties _ (D t T δ r N) hG ht hk hs hz
  refine ⟨T, δ, N, κ, key, c, he, ?_, hT0, hc0, hc⟩
  subst htm
  exact KeyLateOn.of (fun _ => Witness.wide_zero _) (fun n hn j _ => hnf n hn j) (fun j _ => ⟨4, by omega, hst j⟩) (fun j _ => ⟨5, le_rfl, hrep j⟩) home
theorem keyRun_at (g : Oracles) {s : Pair} (hs : InRange s) (hb : bits Class.c32.row s = (true, true)) : ∃ T B key v, ∃ c : ℕ → Vals, KeyRun g T B 0 (fun _ => 0) key v ∧
    Common.image (g (Moulin.Proof.Box.Ora.a key.rho)) s = key.t ∧ c 0 = keyAndGram Class.c32.row s ∧ ∀ j ∈ Tri.members 0, v j = curve 1 c (Tri.point j) := by
  obtain ⟨T, δ, N, κ₀, key, c, he, hl, hT0, c0, hc⟩ := key_at (trio_ok 2) rfl (.keygen 0) rfl make_ok_trio2
    (by show #((trio 2).members 0) ≤ _; rw [trio2_card]; rfl) keyReplies2 keyReplies2_nonce rfl g hs hb
  set r := keyReplies2
  set κ : Sit → PrepResult Tri := fun _ => κ₀
  set wd : Sit → Vals := fun _ => 0
  have k : Script.Kind (.keygen 0) := rfl
  have h₀ : (⟨0, by decide⟩ : Sit) ∈ Tri.members 0 := (on0 _).2 (by decide)
  have aud : (r 2).audited = ∅ := by
    have a := done_at k (he.done _ h₀); rw [List.length_map, L_length] at a
    obtain ⟨m, f, e, -⟩ := he.calm.fly 3 (lt_of_lt_of_le (by decide) a) ⟨0, by decide⟩ (k.old ▸ h₀)
    obtain ⟨σ, st, -⟩ := (member_fly k.k).1 ⟨f, e⟩
    have sq : (Task.keygen 0 : Task Tri).plan.Squared (.keygen 0) (V (.keygen 0) T δ r 2).broadcast := by
      by_contra c
      have : _ = _ := st
      simp only [L_succ, show L (.keygen 0) T δ r 0 = [] from rfl, List.nil_append, List.cons_append, List.map_cons, List.map_nil, Plan.stage,
        k.new, if_true, Plan.engineStage, if_neg c] at this
      cases this
    exact card_eq_zero.1 sq.2.1
  set q₀ := keyQ (.keygen 0) (D (.keygen 0) T δ r N)
  set own := keepOn 0 T δ r N κ wd
  let B := wholeB (.keygen 0) (earlyB (.keygen 0) T δ r) (lateB g (.keygen 0) own q₀)
  have b1 : B 1 = earlyB (.keygen 0) T δ r 1 := whole_early 1 (by decide)
  have d0 : dithOf (.keygen 0 : Task Tri) δ = 0 := by funext j; simp [dithOf, Task.attempts]
  obtain ⟨-, early⟩ := Script.early_of k (B := B) he.dith he.calm he.done ⟨aud, .inl rfl⟩ whole_early
  have eo (j) (hj : j ∈ Tri.members 0) : outOf (.keygen 0) (plainOf T) 0 B κ j + Pi.single .wideMask (wd j) = own j := by
    rw [← d0, ← entry_out k b1 he.long hj (he.done j hj)]; rfl
  have part (j) (hj : j ∈ Tri.members 0) (x : Output) (a : x ≠ .pad) (b : x ≠ .wideMask) : own j x = (κ j).out j (own' (.keygen 0) T δ j) x := by
    rw [← eo j hj, ← d0]; simp only [out_eq k b1 hj (he.done j hj), Pi.add_apply, Pi.single_eq_of_ne a, Pi.single_eq_of_ne b, add_zero]
  have w (j) (hj : j ∈ S0) : Wk (Tight (.keygen 0) j (own j)) 4 (fun _ _ => True) (q₀ j) 0 := wk_keying hj (by
    obtain ⟨_, _, -, u, -⟩ := fol_done (member_shape k.ok (by rw [k.old]; exact mem_union_left _ hj)) (he.done j hj)
    rw [part j hj .seedCoin nofun nofun]; exact van_of_cut (u _).1) _
  have st (j) (hj : j ∈ S0) : ∃ sh m f, stores (lateAt g (.keygen 0) S0 own q₀ 4 j).1 = [(key, sh)] ∧ lq g (.keygen 0) S0 own q₀ 4 j = .send m f ∧
      sh = shareOf (firstLate g (.keygen 0) S0 own (D (.keygen 0) T δ r N)) := by
    obtain ⟨n, le, sh, mem⟩ := hl.store j hj
    have mem' : (key, sh) ∈ stores (lateAt g (.keygen 0) S0 own q₀ n j).1 := List.mem_filterMap.2 ⟨_, mem, rfl⟩
    rcases (walk_at hl.calm hj (w j hj) n le).2 with e | ⟨rfl, x, m, f, e, e'⟩ <;> rw [e] at mem'
    · cases mem'
    · exact ⟨sh, m, f, by rw [e, List.mem_singleton.1 mem'], e', store_share _ _ _ _ _ mem⟩
  have e : ((D (.keygen 0) T δ r N).reply 1).sid = 0 := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := he.long; omega⟩
    have := L_head (.keygen 0) T δ r n
    simp only [D, Transcript.reply, List.reverse_reverse, Nat.sub_self, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, this]; rfl
  rw [← e]
  refine ⟨plainOf T, B, key, fun j => shareOf (firstLate g (.keygen 0) S0 own (D (.keygen 0) T δ r N)) (own j), c,
    ⟨κ, fun n j => (lateAt g (.keygen 0) S0 own q₀ n j).1, lq g (.keygen 0) S0 own q₀, d0 ▸ early, hl.wide, hl.home, ?_, fun j hj => ⟨fun n u => ?_, ?_⟩⟩, hT0, c0, hc⟩
  · exact late_congr (fun j hj => (eo j (k.act ▸ hj)).symm) (late_of k hl.calm (by omega) w whole_late)
  · rw [k.act] at hj; exact (walk_at hl.calm hj (w j hj) n (by omega)).2.resolve_right fun c => by omega
  · rw [k.act] at hj
    obtain ⟨sh, m, f, a, -, c⟩ := st j hj
    exact ⟨sh, a, by simp only [c]; rw [eo j hj]⟩
/-- The old parties open the value at 0. -/
theorem sum_at (key : KeyInfo) {v : Sit → Vals} {c : ℕ → Vals} (hc : ∀ j ∈ Tri.members 0, v j = curve 1 c (Tri.point j)) :
    cut (2944, 1280) (sumOf (at' (tH key) 3) (handB key v 3)) = cut (2944, 1280) (c 0) := by
  have th := MoulinMajority.through_curve (trio2_inj 0) (trio2_le 0) (f := 1) (by decide) c 0
  have z : ∑ j ∈ Tri.members 0, weight Tri.point (Tri.members 0) j 0 • v j = c 0 := by
    rw [sum_congr rfl fun j u => by rw [hc j u]]
    exact th.trans (by simp [curve, sum_range_succ])
  show cut _ (cut (2960, 1312) (∑ j ∈ ((Tri.members 0).sort (· ≤ ·)).toFinset, (handB key v 3 j).sum)) = _
  rw [sort_toFinset]
  funext n
  have e (j) (u : j ∈ Tri.members 0) : (handB key v 3 j).sum n =
      (if n < 2944 then ((weight Tri.point (Tri.members 0) j 0 • v j) n).1 else 0, if n < 1280 then ((weight Tri.point (Tri.members 0) j 0 • v j) n).2 else 0) := by
    simp only [handB, if_true, sent0, Task.parties, u, weightIn, heldH]
    refine Prod.ext ?_ ?_ <;> simp [cut, cat, handOwn, u] <;> omega
  have z' := congrFun z n
  rw [Finset.sum_apply] at z'
  have s : (∑ j ∈ Tri.members 0, (handB key v 3 j).sum) n = cut (2944, 1280) (c 0) n := by
    rw [Finset.sum_apply, sum_congr rfl e]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; simp only [cut]; split_ifs
      exacts [(Prod.fst_sum ..).symm.trans (congrArg Prod.fst z'), sum_const_zero]
    · rw [Prod.snd_sum]; simp only [cut]; split_ifs
      exacts [(Prod.snd_sum ..).symm.trans (congrArg Prod.snd z'), sum_const_zero]
  simp only [cut] at s ⊢
  rw [s]; refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> first | rfl | omega
theorem cut_key (r : Row) (s : Pair) : cut (2944, 1280) (keyAndGram r s) = keyAndGram r s := by
  funext k
  refine Prod.ext ?_ ?_
  · rw [cut_fst, plain_fst]; dsimp only; split_ifs <;> rfl
  · by_cases u : k < 1280 <;> simp [cut, keyAndGram, u]
end MoulinMajority.ByteMove.Hand
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Hand (Tri Sit tK tH zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Hand (outOf Sc)
open MoulinMajority.ByteMove.Hand (Kind ownOf)
open MoulinMajority.Linking (passAt)
theorem plots_at (form : FormPart) (g : Oracles) {s : Pair} (hs : InRange s) (hb : bits Class.c32.row s = (true, true)) : ∃ S S' : Sc,
    Plot S 0 ∧ Plot S' (fun j => if j ∈ Tri.members 0 then S.v j else 0) ∧ S.t = tK ∧ S'.t = tH S.key ∧ S.key.committee = 0 ∧
    S'.g = S.g ∧ S'.T = 0 ∧ S'.key = { S.key with runNo := 1, committee := 1 } ∧ S.sto = 4 ∧ S'.sto = 3 ∧ S.g = g ∧ Common.image (g (Ora.a S.key.rho)) s = S.key.t ∧
    ∃ a a' : ℕ → Vals, a 0 = keyAndGram Class.c32.row s ∧ a' 0 = a 0 ∧ (∀ j ∈ Tri.members 0, S.v j = curve 1 a (Tri.point j)) ∧ ∀ j ∈ new, S'.v j = curve 1 a' (Tri.point j) := by
  obtain ⟨T, B, key, v, c, K, hT0, c0, hc⟩ := MoulinMajority.ByteMove.Hand.keyRun_at g hs hb
  obtain ⟨κ, A, q, ⟨pl, p, p0, pd, pe⟩, wd, home, ll, st⟩ := K
  have k₂ : MoulinMajority.ByteMove.Hand.Kind (tH key) := .inr ⟨key, home, rfl⟩
  let v' (j : Sit) : Vals := if j ∈ Tri.members 0 then v j else 0
  let r (n) := gotAt tK (B n) n
  let r' (n) := gotAt (tH key) (MoulinMajority.ByteMove.Hand.handB key v' n) n
  have moved {j : Sit} : cut (2944, 1280) (MoulinMajority.ByteMove.Hand.handOwn v' j .keyMask + (r' 3).sum) = curve 1 (fun m => if m = 0 then c 0 else 0) (Tri.point j) := by
    rw [((form _ k₂).fits _ 3).1.1, show MoulinMajority.ByteMove.Hand.handOwn v' j .keyMask = 0 by simp [MoulinMajority.ByteMove.Hand.handOwn], zero_add,
      MoulinMajority.ByteMove.Hand.sum_at key (c := c) fun i u => (if_pos u).trans (hc i u), c0, MoulinMajority.ByteMove.Hand.cut_key]
    simp [curve]
  let I : SessionId Tri := (tK, fun _ => none, 0)
  refine ⟨⟨g, tK, T, B, fun _ => 0, key, κ, fun j => outOf tK T 0 B κ j + Pi.single .wideMask 0, fun _ => 4, A, q, p, r, [], 3, 4,
      fun l => ∀ y ∈ l, y.2.1 = key ∧ y.2.2 = v y.1 ∧ y.1 ∈ seats tK, v⟩, MoulinMajority.ByteMove.Hand.handSc g key v' r' [(I, 0)], ⟨?_, .inl rfl, fun _ => rfl, fun _ => rfl, nofun, fun j hj m a e => ?_⟩,
    ⟨MoulinMajority.ByteMove.Hand.hand_ok g v' (fun n => ((form _ k₂).fits _ n).1) rfl (List.lookup_eq_none_iff.2 fun x m => by
      rw [List.mem_singleton.1 m]; exact bne_iff_ne.2 fun e => by have : tH key = tK := congrArg Prod.fst e; cases this), k₂, fun _ => rfl, fun j => ?_,
      fun _ _ => MoulinMajority.ByteMove.Hand.hand_last g v' fun n => ((form _ k₂).fits _ n).1, fun j _ m a e => ?_⟩,
    rfl, rfl, home, rfl, rfl, rfl, rfl, rfl, rfl, hT0, c, fun m => if m = 0 then c 0 else 0, c0, rfl, hc, fun j _ => moved⟩
  · have fits (n) : MoulinMajority.ByteMove.Hand.Fits tK (F tK n) (B n) (r n) := ((form _ (.inl rfl)).fits _ n).1
    refine ⟨pl, p0, pd, show 3 ≤ 23 by decide, rfl, rfl, show 4 ≠ 0 by decide, fun n hn j hj => ?_,
      fun j hj s f k of a _ c => ?_, fun j hj n hn => ?_, fun j hj n hn m k a => ?_, fun j hj n hn => ?_, fun j hj _ l u y m => ?_⟩
    · obtain ⟨m, k, a, b, c, d, f⟩ := pe n hn j hj
      exact ⟨m, k, a, b, c, fun u => (congrFun (fits n).2.1 j).trans (d u), f _ (fits n)⟩
    · obtain rfl := c rfl
      refine MoulinMajority.ByteMove.Hand.OnBytes.sup_enter (ρ := 0) rfl ?_
      erw [Sc.past_first _ 22]
      exact (ll j hj).1.trans (congrArg (Prod.mk _) a)
    · obtain ⟨m, k, a, b, -⟩ := (ll j hj).2 n hn; exact ⟨m, k, a, b⟩
    · obtain ⟨m', k', a', -, c⟩ := (ll j hj).2 n hn.le
      cases a.symm.trans a'
      have : (r (passAt tK + n)).list = _ := (fits _).2.1
      show let l := if m.spread then handOf tK (F tK (passAt tK + n)) (B (passAt tK + n)) j false else (r (passAt tK + n)).list; _
      rw [this]
      exact ⟨(c hn).1, (c hn).2 _ (fits _)⟩
    · split_ifs with e
      · exact (show n = 4 from e) ▸ (st j hj).2
      · exact (st j hj).1 n (lt_of_le_of_ne hn e)
    · rcases List.mem_cons.1 m with rfl | m
      exacts [⟨rfl, rfl, hj⟩, u y m]
  · refine ⟨(fun _ => none) <$> keygenFinish tK j 0 0 0, ?_, (ll j hj).1, fun past h => follows_map _ (MoulinMajority.Linking.Core.keying_shape h 0 0 0)⟩
    dsimp only [entered, ridAt] at e ⊢
    rw [code_zero, e]; rfl
  · show 3 + (if _ then 2 else 3) = if _ then 5 else 6
    split_ifs <;> rfl
  · refine ⟨(fun _ => none) <$> resharing (tH key) j key 1 1, ?_, rfl, fun past h => follows_map _ (MoulinMajority.Linking.Core.handing_shape h 1)⟩
    have z := MoulinMajority.ByteMove.Hand.out_zero key v' j
    dsimp only [entered, ridAt, MoulinMajority.ByteMove.Hand.handSc] at e ⊢
    rw [code_one, e]
    refine congrArg (fun o => onward _ _ ⟨j, _, o, [], none, none⟩ _) (funext fun x => ?_)
    unfold outOf at z
    rw [z]
    by_cases u : j ∈ Tri.members 0 <;> cases x <;> simp [MoulinMajority.ByteMove.Hand.handOwn, u, v']

theorem keeps : Keeps := by
  obtain ⟨g, gA, big, -⟩ := MoulinMajority.Witness.Keyed.verifies
  obtain ⟨hs, hp, hb, h₂, -⟩ := MoulinMajority.Witness.Keyed.key_facts
  obtain ⟨S, S', ok, ok', t₁, t₂, home, g₂, T₂, k₂, s₁, s₂, eg, im, α, α', α0, α0', li, li'⟩ := plots_at formPart g hs hb
  obtain ⟨l, h⟩ := handedV ok ok' t₁ t₂ home g₂ T₂ k₂ s₁ s₂
  obtain ⟨f, tb⟩ := tablePart S.g S.T (t₁ ▸ ok.ok.plain)
  let j₀ : Sit := ⟨0, by decide⟩; let j₁ : Sit := ⟨3, by decide⟩
  have t0 : S.key.t ≠ 0 := fun e => by
    rw [gA, e] at im
    have z : (fun i => ((high (0 : Vec 6 Fq) i).val * 2 ^ 13 : Fq)) = 0 := funext fun i => by simp [high_form, modpm]
    have c : centred (0 : Vec 6 Fq) = fun _ => 0 := funext fun _ => by simp [centred]
    rw [im, z, Chain.scale_right, c] at big
    simp [size] at big
  refine ⟨Tri, site, kem, S.g, f, l, S.key, 1, one, MoulinMajority.Witness.Keyed.s₁, α, α', MoulinMajority.Witness.trio_ok 2,
    fun _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), even_codes.1, even_codes.2, MoulinMajority.ByteMove.Wit.plain_fail, by rw [home]; decide,
    by rw [home]; exact ⟨j₀, by decide⟩, ⟨j₁, by decide⟩, fun e => by simpa [MoulinMajority.Witness.Keyed.s₁] using congrFun e ⟨768, by decide⟩, h₂, t0, hs, hp, eg ▸ im, α0, α0', fun m => ?_⟩
  obtain ⟨a, q, mem, st⟩ := tb m
  refine ⟨_, mem _, ?_⟩
  obtain ⟨-, hr, h, -⟩ := h _ a st q
  show (let c := RealKem.plain (asRead (after (tableAt S.g f m) l start)); _)
  rw [show (eval (tableAt S.g f m) ((sending kem l).serve rule.answer start)).2 = after (tableAt S.g f m) l start from rfl]
  generalize after (tableAt S.g f m) l start = c at h hr ⊢
  dsimp only
  rw [code_one, ← k₂]
  have ran {t rid} (v : Ran (seen c) t rid) : t = tK ∧ rid = 0 ∨ t = tH S.key ∧ rid = one := let ⟨_, _, _, _, _, _, m, e⟩ := v; (h.marks _ _ _ _ _ m).2 _ e
  have clean (j) : ¬ (seen c).Corrupt j := fun u => by
    obtain ⟨e, u, w⟩ := List.mem_map.1 u
    obtain ⟨e', u', rfl⟩ := List.mem_map.1 u
    cases e' with
    | step => cases w
    | corrupt => cases w; exact h.clear.clean _ u'
  have stored {k} : Named (seen c).events k → Stored (seen c) k := fun ⟨i, r, x, y, n, u, v, _⟩ => ⟨i, r, x, y, n, u, v⟩
  have one' (P : Dig → Prop) (x) (h : ∀ y, P y → y = x) : {y | P y}.ncard ≤ 1 := (Set.ncard_le_ncard (t := {x}) h).trans (Set.ncard_singleton x).le
  have bu : Budget (seen c) := fun t rid v => by
    rcases ran v with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨j₀, mem_union_left _ (show j₀ ∈ Tri.members 0 by decide), clean _, h.line _ _⟩
  have ca : Capped (seen c) := ⟨⟨one' _ 0 fun y ⟨_, v⟩ => (ran v).elim (·.2) (nomatch ·.1), one' _ one fun y ⟨_, _, _, v⟩ => (ran v).elim (nomatch ·.1) (·.2)⟩,
    fun _ _ _ _ _ _ v => (nomatch (h.marks _ _ _ _ _ v).1), h.trusted⟩
  refine ⟨bu, ca, stored h.old, stored h.moved, (k₂ ▸ h : Handed' S.key _ S.v S'.v c).handover home hr, fun ⟨i, _, x, u, y, v, _, w⟩ => w ((h.clear.made i x u).trans (h.clear.made i y v).symm),
    fun ⟨i, _, x, u, y, v, q, w⟩ => w ((h.clear.tops i x u).trans (q ▸ (h.clear.tops i y v).symm)), fun i u => ?_, fun i u => ?_, ?_⟩
  · rw [home] at u ⊢
    obtain ⟨κ, w⟩ := h.held i u
    exact ⟨_, List.mem_map.2 ⟨(zeros 64, S.key, S.v i, κ), w, rfl⟩, rfl, li i u⟩
  · obtain ⟨κ, w⟩ := (h.desk i u).2.2
    exact ⟨_, List.mem_map.2 ⟨(zeros 64, S'.key, S'.v i, κ), by show _ ∈ (c.state i).1.1.2.named; rw [w]; exact .head _, rfl⟩, rfl, li' i u⟩
  · exact congrArg PMF.pure (eq_true ⟨⟨stored h.moved, by rw [k₂]; exact ⟨hs, eg ▸ im⟩⟩, bu, ca⟩)
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
