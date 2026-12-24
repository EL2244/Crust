import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.StoresInner
import Moulin.Proof.Chain.WitLive
/-! # The values of the key run and of the move, at the table of the signature -/
noncomputable section
namespace MoulinHelped.ByteMove.Hand
open Classical Finset MoulinMajority Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Core MoulinHelped.Witness MoulinHelped.ByteMove.Hand.Script
open MoulinHelped.ByteMove.Run.Script (fol_done)
theorem keyRun_table : ∃ T B key v, KeyRun Chain.table T B 0 (fun _ => 0) key v := by
  obtain ⟨T, δ, N, κ₀, key, he, hl⟩ := key_on (trio_ok 2) rfl (.keygen 0) rfl make_ok_trio2
    (by show #((trio 2).members 0) ≤ _; rw [trio2_card]; rfl) keyReplies2 keyReplies2_nonce rfl Chain.table fun _ _ _ _ => rfl
  set g := Chain.table
  set r := keyReplies2
  set κ : Sit → PrepResult Tri := fun _ => κ₀
  set wd : Sit → MoulinMajority.Vals := fun _ => 0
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
  obtain ⟨-, early⟩ := early_of k (B := B) he.dith he.calm he.done ⟨aud, .inl rfl⟩ whole_early
  have eo (j) (hj : j ∈ Tri.members 0) : outOf (.keygen 0) (plainOf T) 0 B κ j + Pi.single .wideMask (wd j) = own j := by
    rw [← d0, ← entry_out k b1 he.long hj (he.done j hj)]; rfl
  have part (j) (hj : j ∈ Tri.members 0) (x : Output) (a : x ≠ .pad) (b : x ≠ .wideMask) : own j x = (κ j).out j (own' (.keygen 0) T δ j) x := by
    rw [← eo j hj, ← d0]; simp only [out_eq k b1 hj (he.done j hj), Pi.add_apply, Pi.single_eq_of_ne a, Pi.single_eq_of_ne b, add_zero]
  have w (j) (hj : j ∈ S0) : Wk (Tight (.keygen 0) j (own j)) 8 (fun _ _ => True) (q₀ j) 0 := wk_keying hj (by
    obtain ⟨_, _, -, u, -⟩ := fol_done (member_shape k.ok (by rw [k.old]; exact mem_union_left _ hj)) (he.done j hj)
    rw [part j hj .seedCoin nofun nofun]; exact van_of_cut (u _)) _
  have st (j) (hj : j ∈ S0) : ∃ sh m f, stores (lateAt g (.keygen 0) S0 own q₀ 8 j).1 = [(key, sh)] ∧ lq g (.keygen 0) S0 own q₀ 8 j = .send m f ∧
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
  refine ⟨plainOf T, B, key, fun j => shareOf (firstLate g (.keygen 0) S0 own (D (.keygen 0) T δ r N)) (own j),
    ⟨κ, fun n j => (lateAt g (.keygen 0) S0 own q₀ n j).1, lq g (.keygen 0) S0 own q₀, d0 ▸ early, hl.wide, hl.home, ?_, fun j hj => ⟨fun n u => ?_, ?_⟩⟩⟩
  · exact late_congr (fun j hj => (eo j (k.act ▸ hj)).symm) (late_of k hl.calm (by omega) w whole_late)
  · rw [k.act] at hj; exact (walk_at hl.calm hj (w j hj) n (by omega)).2.resolve_right fun c => by omega
  · rw [k.act] at hj
    obtain ⟨sh, m, f, a, -, c⟩ := st j hj
    exact ⟨sh, a, by simp only [c]; rw [eo j hj]⟩
end MoulinHelped.ByteMove.Hand
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinHelped.ByteMove.Hand (Tri Sit tK tH Kind zeros commonOf privateOf listOf handOf sumOf Plain keyTask handTask)
open MoulinHelped.Linking (passAt)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.ByteMove.Hand (ownOf outOf Sc Has)
open MoulinHelped.Witness (servedLog)
open MoulinHelped.Linking (Follows Fields Picks)
open MoulinHelped.Sealed.OnBytes.Run (eval_send)
variable {α β : Type}

theorem plots' (form : FormPart) : ∃ S S' : Sc, Plot S 0 ∧ Plot S' (fun j => if j ∈ Tri.members 0 then S.v j else 0) ∧ S.t = tK ∧ S'.t = tH S.key ∧ S.key.committee = 0 ∧
    S'.g = S.g ∧ S'.T = 0 ∧ S'.key = { S.key with runNo := 1, committee := 1 } ∧ S.sto = 8 ∧ S'.sto = 5 ∧ S.g = Chain.table ∧ ∃ d, ∀ j ∈ Tri.members 1, S'.v j = d := by
  obtain ⟨T, B, key, v, K⟩ := MoulinHelped.ByteMove.Hand.keyRun_table
  set g := Chain.table
  obtain ⟨κ, A, q, ⟨pl, p, p0, pd, pe⟩, wd, home, ll, st⟩ := K
  have k₂ : Kind (tH key) := .inr ⟨key, home, rfl⟩
  let v' (j : Sit) : Vals := if j ∈ Tri.members 0 then v j else 0
  let r (n) := gotAt tK (B n) n
  let r' (n) := gotAt (tH key) (MoulinHelped.ByteMove.Hand.handB key v' n) n
  let I : SessionId Tri := (tK, fun _ => none, 0)
  refine ⟨⟨g, tK, T, B, fun _ => 0, key, κ, fun j => outOf tK T 0 B κ j + Pi.single .wideMask 0, fun _ => 8, A, q, p, r, [], 3, 8,
      fun l => ∀ y ∈ l, y.2.1 = key ∧ y.2.2 = v y.1 ∧ y.1 ∈ seats tK, v⟩, MoulinHelped.ByteMove.Hand.handSc g key v' r' [(I, 0)], ⟨?_, .inl rfl, fun _ => rfl, fun _ => by rw [if_neg fun u => nomatch u.1]; rfl, fun _ u => (nomatch u.1), nofun, fun j hj m a e => ?_⟩,
    ⟨MoulinHelped.ByteMove.Hand.hand_ok g v' (fun n => ((form _ k₂).fits _ n).1) rfl (List.lookup_eq_none_iff.2 fun x m => by
      rw [List.mem_singleton.1 m]; exact bne_iff_ne.2 fun e => by have : tH key = tK := congrArg Prod.fst e; cases this), k₂, fun _ => rfl, fun j => ?_, fun j u => ?_,
      fun _ _ => MoulinHelped.ByteMove.Hand.hand_last g v' fun n => ((form _ k₂).fits _ n).1, fun j _ m a e => ?_⟩,
    rfl, rfl, home, rfl, rfl, rfl, rfl, rfl, rfl, MoulinHelped.Witness.heldH (r' 3).sum 0, fun j u => congrArg (MoulinHelped.Witness.heldH (r' 3).sum)
      (funext fun x => if_neg fun c => absurd ((mem_filter.1 c.1).2.symm.trans (mem_filter.1 u).2) (by decide))⟩
  · have fits (n) : MoulinHelped.ByteMove.Hand.Fits tK (F tK n) (B n) (r n) := ((form _ (.inl rfl)).fits _ n).1
    refine ⟨pl, p0, pd, show 3 ≤ 23 by decide, rfl, rfl, show 8 ≠ 0 by decide,
      fun j o e => by rwa [show tK.padSet j = tK.parties by simp [Task.padSet, Task.receivers, Task.holders]] at e, fun n hn j hj => ?_,
      fun j hj s f k of a _ c => ?_, fun j hj n hn => ?_, fun j hj n hn m k a => ?_, fun j hj n hn => ?_, fun j hj _ l u y m => ?_⟩
    · obtain ⟨m, k, a, b, c, d, f⟩ := pe n hn j hj
      exact ⟨m, k, a, b, c, fun u => (congrFun (fits n).2.1 j).trans (d u), f _ (fits n)⟩
    · obtain rfl := c rfl
      refine MoulinHelped.ByteMove.Hand.OnBytes.sup_enter (ρ := 0) rfl ?_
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
      · exact (show n = 8 from e) ▸ (st j hj).2
      · exact (st j hj).1 n (lt_of_le_of_ne hn e)
    · rcases List.mem_cons.1 m with rfl | m
      exacts [⟨rfl, rfl, hj⟩, u y m]
  · refine ⟨(fun _ => none) <$> keygenFinish tK j 0 0 0, ?_, (ll j hj).1, fun past h => follows_map _ (MoulinHelped.Linking.Core.keying_shape h 0 0 0)⟩
    dsimp only [entered, ridAt] at e ⊢
    rw [code_zero, e, show tK.padSet j = tK.parties by simp [Task.padSet, Task.receivers, Task.holders]]; rfl
  · have d : Departs j (tH key) ↔ j ∈ Tri.members 0 := ⟨fun u => (by decide : ∀ j : Sit, j ∉ Tri.members 1 → j ∈ Tri.members 0) j u.2,
      fun u => ⟨rfl, (by decide : ∀ j : Sit, j ∈ Tri.members 0 → j ∉ Tri.members 1) j u⟩⟩
    show 3 + (if _ then 0 else 5) + (if Departs j (tH key) then 2 else 0) = if _ then 5 else 8
    rw [if_congr d rfl rfl]; split_ifs <;> rfl
  · have m : j ∈ Tri.members 0 := (by decide : ∀ j : Sit, j ∉ Tri.members 1 → j ∈ Tri.members 0) j u.2
    have te : j ∉ (tH key).testers := by rw [show (tH key).testers = Tri.members 1 from if_neg (show Tri.members 1 ≠ ∅ by decide)]; exact u.2
    refine ⟨if_pos m, rfl, rfl, fun s k e => ?_, rfl, ?_⟩
    · cases e; exact ⟨rfl, nofun⟩
    · show ({ entry := fun _ => if j ∈ (tH key).testers then _ else 0 } : Message Tri) = {}
      rw [if_neg te]; rfl
  · refine ⟨(fun _ => none) <$> resharing (tH key) j key 1 1, ?_, rfl, fun past h => follows_map _ (MoulinHelped.Linking.Core.handing_shape h 1)⟩
    have z := MoulinHelped.ByteMove.Hand.out_zero key v' j
    dsimp only [entered, ridAt, MoulinHelped.ByteMove.Hand.handSc] at e ⊢
    rw [code_one, e]
    refine congrArg (fun o => onward _ _ ⟨j, _, o, [], none, none⟩ _) (funext fun x => ?_)
    unfold outOf at z
    rw [show padOver j ((tH key).padSet j) (ownOf (tH key) 0 0 (MoulinHelped.ByteMove.Hand.handB key v') j).streams .online =
      padOver j (tH key).parties (ownOf (tH key) 0 0 (MoulinHelped.ByteMove.Hand.handB key v') j).streams .online from (MoulinHelped.Witness.padOver_zeroK ..).trans (MoulinHelped.Witness.padOver_zeroK ..).symm, z]
    by_cases u : j ∈ Tri.members 0 <;> cases x <;> simp [MoulinHelped.ByteMove.Hand.handOwn, u, v', MoulinHelped.Witness.cut_zero', MoulinHelped.Witness.skip_zero']
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen
