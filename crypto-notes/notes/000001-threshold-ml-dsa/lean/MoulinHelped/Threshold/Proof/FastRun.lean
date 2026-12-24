import MoulinHelped.Threshold.Phase
import MoulinHelped.Threshold.Proof.Unnamed.FastKey
import MoulinHelped.Threshold.Proof.Unnamed.FastBatch
import MoulinHelped.Threshold.Proof.Unnamed.FastRounds
import MoulinHelped.Witness.Fast.ReadyDuoC
import MoulinHelped.Witness.Fast.VerPlain
/-! # A fast phase that ends in a signature, by moves whose replies name no message -/
open Common Common.Hop Moulin MoulinHelped.Correct MoulinHelped.Witness
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fast.Witness.Walks
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (hon CalmC HalfC numberedC own' L D rid₀ passedAfter enterAll keepB entryAt lq lateAt lateView lrun Dl LHalf batchQ PathN lateHeard runAt)
open MoulinHelped.Witness.More (Plain zeroSign)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Threshold (Plays Finished TruePartBeside holds)

/-- The run of the fast phase, with what the common game needs of it. -/
def Runs : Prop := ∃ (G : Setup) (o : Oracles) (z : GameState G) (b : FastPhase G) (S K ts m past sid : _), G.Ok ∧
  (0 < G.f b.key.committee ∧ #(b.d.task.signers ∩ G.corrupt) = G.f b.key.committee) ∧
  ((b.d.task.parties \ b.d.task.signers) \ G.corrupt).Nonempty ∧ Plays o z ∧
  b.d = ⟨.batch S b.key K, { request := (ts, m), fast := true } :: past⟩ ∧ ts ≠ [] ∧ b.d.task.Ok ∧ b.d.sid = some sid ∧ z.2.Signed b.d ∧
  fixed o (Correct.fails b.phase (Finished b) (fun z _ a _ _ _ ok => ¬ (ok ∧ TruePartBeside b.phase z a)) z) = .pure true
attribute [local irreducible] pickOffset least
theorem runs_at {G : Setup} (hD : Duo G) (room : 6 ≤ G.maxRuns ∧ 0 < G.maxKeys ∧ 0 < G.maxBatches ∧ 2 ≤ G.maxAttempts) (j₀ j₁ : Party G)
    (e₀ : j₀ ∉ G.corrupt ∧ G.point j₀ ∈ ({1, 2} : Finset ℕ)) (e₁ : j₁ ∉ G.corrupt ∧ G.point j₁ ∉ ({1, 2} : Finset ℕ))
    (hmk : (Task.keygen 0 : Task G).Ok) (hok' : ∀ key : KeyInfo, key.committee = 0 → (Task.batch (G.members 0) key sizeD : Task G).Ok)
    (hbad : #({j ∈ G.members 0 | G.point j ∈ ({1, 2} : Finset ℕ)} ∩ G.corrupt) = 1) : Runs := by
  have hG := hD.1
  have on0 (j : Party G) : j ∈ G.members 0 := by rw [hD.2.2.1]; exact mem_univ j
  have hc3 : #(hon (Task.keygen 0 : Task G)) ≤ 3 := (card_le_univ _).trans (by rw [Fintype.card_fin, hD.2.1])
  have hneK : (hon (Task.keygen 0 : Task G)).Nonempty := ⟨j₀, mem_sdiff.2 ⟨on0 _, e₀.1⟩⟩
  set g := Chain.table
  have hH : ∀ y, g (Ora.h y) = Chain.full := fun _ => rfl
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hT⟩ := More.key_table hG (Task.keygen 0 : Task G) hmk rfl δ
  obtain ⟨n, key, w, s, ⟨xs, hp, hu₀⟩, hk⟩ := key_walk hG (Task.keygen 0 : Task G) rfl hmk hneK (by omega) room.2.1 hδ hT
  obtain ⟨hst, ⟨u, hu⟩, hpass, hmet, hhome⟩ := start_of_keyed G g 0 _ T δ n key w s xs sizeD hG rfl room.2.2.1
    (by omega) hp hk
  have hneB : (hon (Task.batch (G.members 0) key sizeD : Task G)).Nonempty := hneK
  obtain ⟨w', s', Dr, T', rr, N, x, ⟨ys, hpN, hu₁⟩, hDt, hword, ⟨pool, no, hno, hall⟩, ⟨hPl, hTC⟩, hN3, hruns, htab,
    hsuf, hx0, htold⟩ := batch_walk g hneB hG (hok' key hhome) rfl rfl hst (by rw [hhome]; exact hu) hpass
  set t : Task G := Task.batch (G.members 0) key sizeD with ht_def
  have hPall : PathN g Play.init (xs ++ ys) (w', (s', false)) := PathN.append g hp hpN
  have hinv0 : Approvals.Core.Inv ((Play.init : Play G).1, (Play.init : Play G).2.1) :=
    ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
  have hside : s'.fast = {} := side_pathN hG hPall hinv0 rfl
  have hmet0 : s'.attemptsSpent = 0 := (PathN.met g hpN).trans hmet
  have hhon : ∀ j ∉ G.corrupt, j ∈ hon t := fun j hj => mem_sdiff.2 ⟨on0 j, hj⟩
  have : Nonempty (OnlineRun G) := ⟨(hall j₀ (hhon _ e₀.1)).choose_spec.choose⟩
  choose! ci ai hci hseat hdg hkept hkey hA hi0 hg hnx hpt hnum hc0 hc1 using fun j (hj : j ∉ G.corrupt) => hall j (hhon j hj)
  replace hkey := hkey j₀; replace hA := hA j₀; replace hi0 := hi0 j₀
  have hkey := hkey e₀.1; have hA := hA e₀.1; have hi0 := hi0 e₀.1
  set l := (t.signers \ G.corrupt).sort (· ≤ ·) with hl
  have okt := hok' key hhome
  have sub : t.core true ⊆ t.parties \ G.corrupt := (Correct.total_fst hG okt rfl 0 .key 0).2.2
  let o (j : Party G) : OutputShares := if j ∈ G.corrupt then fun x => if x = .part ∨ x = .pad then 0 else
    through G.point (t.core true) (fun i => (ai i).own.2) (G.point j) x else (ai j).own.2
  have oh (j) (hj : j ∉ G.corrupt) : o j = (ai j).own.2 := if_neg hj
  have oz (x) (h : ∀ j ∉ G.corrupt, (ai j).own.2 x = 0) (j) : o j x = 0 := by
    by_cases hj : j ∈ G.corrupt
    swap; · rw [oh j hj, h j hj]
    simp only [o, if_pos hj, through, Finset.sum_apply, Pi.smul_apply]; split_ifs
    exacts [rfl, sum_eq_zero fun i hi => by rw [h i (mem_sdiff.1 (sub hi)).2, smul_zero]]
  have oc (j) : (o j (.noise 0) 0).1 = ((2 ^ 41 : ℕ) : Fp) := by
    by_cases hj : j ∈ G.corrupt
    swap; · rw [oh j hj, hc0 j hj]
    have one := congrArg Prod.fst (MoulinMajority.weights_sum (x := G.point) (s := t.core true) (card_pos.1 (by
      rw [core_total rfl okt]; exact (Nat.succ_pos _).trans_eq (coreOf_card (honest_more hG okt rfl)).symm))
      ((old_injOn hG okt).mono fun i hi => (mem_sdiff.1 (sub hi)).1) (fun a _ => (point_le hG a).2) (G.point j))
    simp only [o, if_pos hj, reduceCtorEq, or_self, if_false, through, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Prod.fst_mul]
    rw [sum_congr rfl fun i hi => by rw [hc0 i (mem_sdiff.1 (sub hi)).2], ← sum_mul, ← Prod.fst_sum, one, Prod.fst_one, one_mul]
  let f₂ : Outgoing G OutputShares := sentGv t pool.maskedKey zeroPick [0] ([0].filter (zeroPick · ≠ none)) 0
  set v3 : Party G → Vals := fun j => f₂.shown (f₂.body (additiveShares t j (o j))).sum with hv3
  have hv (j) (hj : j ∉ G.corrupt) : v3Of g (ai j) pool [] = v3 j := by
    simp only [hv3, v3Of, chOf_zero g hH, hdg j hj, hDt, hseat j hj, oh j hj]; rfl
  set rx : Vals := ∑ j ∈ t.signers, v3 j with hrx
  have hlen : l.length ≤ 2 := by
    have := Task.Ok.keepers_card (S := G.members 0) (key := key) (K := sizeD) hG (hok' key hhome)
    rw [hl, length_sort]
    exact (card_le_card sdiff_subset).trans (this.trans_le (by rw [show G.threshold _ = G.threshold 0 by rw [← hhome], hD.2.2.2.1]))
  obtain ⟨s'', hpw, -, -, hrep, -, -, hother, -, hmarks, hpz, -, -, hruns'⟩ := signers_play g hH key (g (Ora.a key.rho))
    Dr [] ci ai (fun _ => pool) w' rx l s' (sort_nodup _ _) (fun j hj => by
      have hj' := (mem_sort _).1 hj
      have hc := (mem_sdiff.1 hj').2
      exact ⟨hci j hc, hseat j hc, hdg j hc, hkept j hc, hkey, hA, hi0, by rw [hDt]; exact (mem_sdiff.1 hj').1,
        hg j hc, hpt j hc, hnx j hc⟩)
    (by omega) (by rw [hside]; nofun)
  have hplays : Plays g (w', s'') := hpw (plays_path g hPall.1 (fun x m => (List.mem_append.1 m).elim (hu₀ x) (hu₁ x)) .init)
  have hreach' : Witness.Reached g (w', (s', false)) := ⟨_, hPall.1⟩
  have hsane : w'.Sane Task.plan := More.sane_reached hG hreach'
  have hdt : (firstDg Dr []).task = t := hDt
  obtain ⟨κ, hκ, hκx⟩ := htold j₀ (hhon _ e₀.1)
  let a := runAt t T' (fun _ => 0) rr N j₀
  have adg : a.transcript = D t T' (fun _ => 0) rr N := runAt_dg ..
  obtain ⟨m, hm⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have arid : a.transcript.sid = some (rid₀ t T' (fun _ => 0) rr) := by rw [adg, hm]; exact D_rid ..
  let b : FastPhase G := ⟨no, key, firstDg Dr [], 0, κ.revealed, 0, {}, { sum := rx }, {}, fun _ => 0, v3, fun _ => 0, fun _ => 0, 0, 0, 0, 0⟩
  obtain ⟨ca, hca⟩ := List.getElem?_of_mem (hruns j₀ (hhon _ e₀.1))
  have four : 4 ≤ N := by
    have := (Later.kept_long hG (hsane.runs ca a hca) hκ).2.1 (by rw [adg]; rfl)
    rwa [adg, D, List.length_reverse, L_length] at this
  have word : (b.phase.d.reply 4).word = 0 := by
    obtain ⟨l, e⟩ := hsuf.trans (List.suffix_cons ({ request := ([0], []), fast := true } : Broadcast G) _)
    have e' : b.phase.d.past = l ++ (L t T' (fun _ => 0) rr N).reverse := e.symm
    rw [Transcript.reply, e', List.reverse_append, List.reverse_reverse, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [L_length]; omega), List.getElem?_eq_getElem (by rw [L_length]; omega), Option.getD_some]
    exact words_of hword _ _ _ _ (List.getElem_mem _)
  have img : b.phase.image 0 0 = 0 := funext fun k => by
    simp only [Phase.image, word, show b.phase.told 0 = some x from hκx, Option.getD_some, More.rounded_zero _ hx0, Pi.zero_apply,
      Prod.snd_zero, zero_add]
    simp [Common.image, Chain.app_zero, modq]
  have dig : b.phase.digits 0 0 = some (enc' 14 0) := by
    show some (enc' 14 fun k => ((0 : Vals) (1536 * 0 + k)).2 + b.phase.image 0 0 k) = _
    rw [img]; exact congrArg (some ∘ enc' 14) (funext fun k => add_zero _)
  have pk : Correct.picksAt g b.phase 0 = some ⟨least b.phase.d.task.row 0 (enc' 14 0) 0, take 48 Chain.full, 0⟩ := by
    simp only [Correct.picksAt, Ask.ans]
    rw [if_pos (by omega), show g (.a b.phase.key.rho) = (0 : Mat) from rfl, dig, Option.bind_some, Up.Table.pick]
    simp only [hH, Chain.ball_full, Chain.first_zero, Option.map_some]
  have tk : b.phase.taken (Correct.picksAt g b.phase) = [0] := by
    have l : b.phase.attempts.filter (Correct.picksAt g b.phase · ≠ none) = [0] := List.filter_cons_of_pos (by simp [pk])
    rw [Phase.taken, l]; exact List.filter_cons_of_pos (decide_eq_true rfl)
  have gv : (rx 0).1 = ((2 ^ 41 : ℕ) : Fp) := by
    have one := congrArg Prod.fst (sum_weightIn_deg (g := fun _ => (1 : Twin)) hG ((Task.keepers_old t).trans okt.1) (keepers_card hG okt rfl).2.1
      ⟨fun m => if m = 0 then 1 else 0, fun e => by simp [curve]⟩)
    simp only [smul_eq_mul, mul_one, Prod.fst_sum, Prod.fst_one] at one
    have hX := oc
    generalize ((2 ^ 41 : ℕ) : Fp) = X at hX ⊢
    rw [hrx, Finset.sum_apply, Prod.fst_sum, ← one_mul X, ← one, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    simp only [hv3, f₂]
    rw [gv_zero, ← hX j, additiveShares, if_neg (show Output.noise 0 ≠ .part from nofun)]; rfl
  have helper (j) (hj : j ∉ t.signers) (nc : j ∉ G.corrupt) : ai j ∈ s''.runs := by
    have hne : ∀ i ∈ l, ci j ≠ ci i := fun i hi e => by
      obtain ⟨hi, ni⟩ := mem_sdiff.1 ((mem_sort _).1 hi)
      have h1 := hci j nc; rw [e, hci i ni] at h1
      have : j = i := by rw [← hseat j nc, ← Option.some.inj h1, hseat i ni]
      exact hj (this ▸ hi)
    exact List.mem_of_getElem? ((hother (ci j) (List.getElem?_eq_some_iff.1 (hci j nc)).1 hne).trans (hci j nc))
  have h₁ : j₁ ∉ t.signers := fun h => e₁.2 (mem_filter.1 h).2
  have H : Finished b (w', s'') 0 (Correct.picksAt g b.phase) a o := by
    refine ⟨⟨⟨by rw [adg]; exact hdt, _, _, hdt⟩, ⟨j₀, ?_⟩, ⟨hruns j₀ (hhon _ e₀.1), by rw [arid]; rfl, by rw [arid]; exact hno, κ, hκ, rfl⟩,
      by rw [show b.phase.τ = 0 from rfl, img, Chain.app_zero]; exact (add_zero _).symm⟩,
      fun j hj => ?_, fun j hj => ?_, ⟨fun i hi => ⟨fun x x₁ x₂ => ?_, ai j₁, helper j₁ h₁ e₁.1, hnum j₁ e₁.1, pool, hkept j₁ e₁.1, ?_⟩, ?_⟩,
      fun i hi => ?_, ⟨by simp [b], by show rx = _ + 0; rw [hdt, add_zero], by simp [b]⟩, ?_⟩
    · exact hrep ▸ reports_path hpN.1 _ (hk.holds.2.1 j₀ (mem_sdiff.2 ⟨by rw [hhome]; exact on0 _, e₀.1⟩))
    · obtain ⟨hj, nc⟩ := mem_sdiff.1 hj
      obtain ⟨n, e, he, hes, hed, hel, -, hlog, hfl, hown, ⟨kw, hkw⟩, hds, hsh⟩ := hruns' j ((mem_sort _).2 (mem_sdiff.2 ⟨hdt ▸ hj, nc⟩))
      obtain ⟨y₄, y₃, y₂, y₁, lg⟩ : ∃ y₄ y₃ y₂ y₁, e.log = [y₄, y₃, y₂, y₁] := match e.log, hel with | [_, _, _, _], _ => ⟨_, _, _, _, rfl⟩
      have pad {d y m} (hd : d ∈ [firstDg Dr [], ⟨Dr.task, {} :: (firstDg Dr []).past⟩, ⟨Dr.task, { sum := rx } :: {} :: (firstDg Dr []).past⟩, e.transcript]) (ht : d.task = Dr.task) (hy : y ∈ e.log) (hm : y.2.sum = m) :
          Correct.Padded s'' j (o j) d y m := by
        obtain ⟨v, hv⟩ : ∃ v, s''.fast.pads.lookup d = some v := by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hds d hd)
          exact Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨x, hx, by simp⟩)
        refine ⟨v, hv, hm, ?_⟩
        rw [show v = 0 from hpz _ (Up.lookup_mem hv), Pi.zero_apply, add_zero, ht, oh j nc, ← hsh y hy, hm]
      rw [lg] at hlog hfl
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, flightsOf] at hlog hfl
      have hub : b.coordinator o = 0 := funext fun x => by
        unfold FastPhase.coordinator; split_ifs
        exacts [sum_eq_zero fun j _ => oz _ hpt j, rfl]
      refine ⟨n, e, kw, he, hkw, hes, hown.trans (Prod.ext (hnum j nc) (oh j nc).symm), hed, y₁, y₂, y₃, y₄, lg,
        pad List.mem_cons_self rfl (by simp [lg]) hlog.2.2.2,
        pad (List.mem_cons_of_mem _ List.mem_cons_self) rfl (by simp [lg]) (hlog.2.2.1.trans (hv j nc)),
        pad (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl (by simp [lg]) hlog.2.1,
        pad (by simp) (by rw [hed]) (by simp [lg]) hlog.1, ?_⟩
      simp only [List.map_cons, List.map_nil, hub, hfl.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2, (lin_sentW (G := G) _ _ _).map_zero,
        (lin_sentGv _ _ _ _ _ _).map_zero, (lin_sentAcc _ _ _ _ _).map_zero]
      rw [sentShut_zero _ j _ [0] rx 0 0 rfl rfl (fun _ _ => rfl) fun τ hτ => by rw [List.mem_singleton.1 hτ]; rfl]
    · obtain ⟨hj, nc⟩ := mem_sdiff.1 hj
      exact ⟨ai j, helper j (hdt ▸ (mem_sdiff.1 hj).2) nc, hseat j nc, Prod.ext (hnum j nc) (oh j nc).symm, pool, hkept j nc⟩
    · show o i x = through G.point (((firstDg Dr []).task.parties \ G.corrupt).sort (· ≤ ·) |>.take ((firstDg Dr []).task.f + 1)).toFinset o (G.point i) x
      rw [hdt, ← core_total rfl okt]
      simp only [o, if_pos (mem_inter.1 hi).2, x₁, x₂, or_self, if_false, through, Finset.sum_apply]
      exact sum_congr rfl fun k hk => by rw [if_neg (mem_sdiff.1 (sub hk)).2]
    · have pz : o i .pad = 0 := by simp only [o, if_pos (mem_inter.1 hi).2, or_true, if_true]
      simp only [oz _ hpt i, depositShare, deposited_zero pool (oz _ hg i), smul_zero, pz, add_zero]
      funext k; simp [cut]; rfl
    · refine (sum_eq_zero fun i hi => by simp only [o, if_pos (mem_inter.1 hi).2, or_true, if_true]).trans (neg_eq_zero.2 (sum_eq_zero fun j hj => ?_)).symm
      have hj' := hhon j (mem_sdiff.1 hj).2
      have ho : w'.own (runAt t T' (fun _ => 0) rr N j) = own' t T' (fun _ => 0) j := by
        rw [← own_ge_twoC t T' (fun _ => 0) rr hTC (n := N) (by omega) j rfl, hm]
        simp only [World.own, ownT, runAt_dg, D_rid, Option.bind_some, htab, Option.getD_some]
      rw [More.mate_runAt hsane hN3 (hruns j hj') (by rw [adg]; rfl) (by rw [adg]), Option.elim_some, ho, plain_late hPl]
    · obtain ⟨j, hj⟩ := (keepers_card hG okt rfl).2.2.2
      obtain ⟨n, e, he, -, hed, hel, -, -, hfl, -⟩ := hruns' j ((mem_sort _).2 hj)
      obtain ⟨y₄, y₃, y₂, y₁, lg⟩ : ∃ y₄ y₃ y₂ y₁, e.log = [y₄, y₃, y₂, y₁] := match e.log, hel with | [_, _, _, _], _ => ⟨_, _, _, _, rfl⟩
      rw [lg] at hfl
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, flightsOf, hDt] at hfl
      have sg := shares_zero t i (oz _ hg i); have sp := shares_zero t i (oz _ hpt i); have sn := shares_zero t i (oz _ hnx i)
      refine ⟨e, List.mem_of_getElem? he, hed, y₁, y₂, y₃, y₄, lg, ?_⟩
      simp only [show b.d.task = t from hdt, hfl.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2]
      rw [sentW_zero _ _ _ _ fun τ hτ => by rw [List.mem_singleton.1 hτ]; exact sn, sentAcc_zero _ _ _ _ _ _ sg sp,
        sentShut_zero _ j _ [0] rx 0 _ sg sp (fun τ hτ => by rw [List.mem_singleton.1 hτ]; exact sn) fun τ hτ => by rw [List.mem_singleton.1 hτ]; rfl]
      refine ⟨?_, ?_, ?_, fun _ => ⟨rfl, fun _ => rfl⟩⟩
      · funext k; simp [b, sentW, briefSent, cut]; rfl
      · show f₂.shown _ = _; simp only [f₂, show [0].filter (zeroPick · ≠ none) = [0] from List.filter_cons_of_pos (by simp [zeroPick])]
      · funext k; simp [b, sentShut, briefSent, cut]; rfl
    · have ha : Admitted t.row ((2 ^ 41 : ℕ) : Fp) 0 := by
        have := Chain.accepts0 (G.params t.committee)
        rwa [Accepts, ZMod.val_zero, Nat.zero_div] at this
      have tot (k) : (secretOf t.parties t.f o (.noise 0) (1 + k)).1 = hotOf 0 k := by
        obtain ⟨h1, h2, -⟩ := Correct.total_fst hG okt rfl o (.noise 0) (1 + k)
        rw [h1, sum_congr rfl fun j hj => by rw [oh j (mem_sdiff.1 (sub hj)).2, hc1 j (mem_sdiff.1 (sub hj)).2], ← sum_mul, h2, one_mul]
      show ∑ j ∈ range 120 with Admitted (firstDg Dr []).task.row (rx ((b.phase.taken _).idxOf 0)).1 j,
        (secretOf (firstDg Dr []).task.parties (firstDg Dr []).task.f _ (.noise 0) (1 + j)).1 = 1
      rw [tk, hdt, show [0].idxOf 0 = 0 from rfl, gv, sum_congr rfl fun j _ => tot j, sum_eq_single 0]
      · simp [hotOf]
      · intro j _ h; simp [hotOf, Ne.symm h]
      · intro h; exact absurd (mem_filter.2 ⟨by simp, ha⟩) h
  have part : TruePartBeside b.phase (w', s'') a := by
    have at' : a.transcript.task = t := by rw [adg]; rfl
    have f0 : roundedSum w' a.transcript 0 = 0 := funext fun k =>
      dy_zeroC hTC rfl hPl hsane hN3 (fun j hj => hruns j (hhon j hj)) htab at' (by rw [adg]) _ rfl
    refine ⟨by rw [at']; rfl, T', Witness.dithOf t fun _ => 0, fun j e he => ?_, fun i _ => by funext c; simp [Witness.dithOf], ?_⟩
    · obtain ⟨me, ej, -⟩ := mate_spec he
      obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 me
      have hj : j ∉ G.corrupt := ej ▸ (mem_sdiff.1 (hsane.runs c e hc).task.2).2
      cases (More.mate_runAt hsane hN3 (hruns j (hhon j hj)) at' (by rw [adg])).symm.trans he
      rw [at']; show _ = own' t T' (fun _ => 0) j
      rw [← own_ge_twoC t T' (fun _ => 0) rr hTC (n := N) (by omega) j rfl, hm]
      simp only [World.own, ownT, runAt_dg, D_rid, Option.bind_some, htab, Option.getD_some]
    have z0 (i) : t.plan.roundingMessage t i (holds t T' (Witness.dithOf t fun _ => 0) i) = 0 := hPl.field (t := t) i rfl
    show (0 : Both Fq) = both (fun k => roundedSum w' a.transcript 0 k + _) + (modq (rounded b.phase.d.task ((b.phase.told 0).getD 0) 0).1,
      modq (rounded b.phase.d.task ((b.phase.told 0).getD 0) 0).2)
    rw [f0, show b.phase.told 0 = some x from hκx, Option.getD_some, More.rounded_zero _ hx0]
    simp only [at', z0]
    exact Prod.ext (funext fun _ => by simp [both, modq]) (funext fun _ => by simp [both, modq])
  obtain ⟨sid, hsid⟩ : ∃ sid, b.d.sid = some sid := by
    unfold Transcript.sid; rw [List.getLast?_eq_some_getLast (l := b.d.past) (List.cons_ne_nil _ _)]; exact ⟨_, rfl⟩
  refine ⟨G, g, (w', s''), b, G.members 0, sizeD, [0], [], Dr.past, sid, hG, ?_, ⟨j₁, mem_sdiff.2 ⟨?_, e₁.1⟩⟩, hplays,
    congrArg (Transcript.mk · _) hDt, List.cons_ne_nil _ _, hdt ▸ okt, hsid,
    fun j hj => .inr (hmarks j ((mem_sort _).2 (hdt ▸ hj))), ?_⟩
  · rw [show b.key.committee = 0 from hhome, hD.2.2.2.2.1, show b.d.task = t from hdt]
    exact ⟨Nat.one_pos, hbad⟩
  · rw [show b.d.task = t from hdt]; exact mem_sdiff.2 ⟨on0 _, h₁⟩
  rw [Correct.fails_eq, show b.phase.τ = 0 from rfl, pk, show g (.a b.phase.key.rho) = (0 : Mat) from rfl, dig]
  dsimp only
  have acc : Correct.Accepted g (b.phase.key.pk 0) b.phase.msg (Correct.assemble (b.phase.key.pk 0) (enc' 14 0)
      ⟨least b.phase.d.task.row 0 (enc' 14 0) 0, take 48 Chain.full, 0⟩ (b.phase.z (Correct.picksAt g b.phase)
        ⟨least b.phase.d.task.row 0 (enc' 14 0) 0, take 48 Chain.full, 0⟩)) :=
    More.accepted_zero _ _ _ _ fun k => by
      show (((∑ j ∈ (firstDg Dr []).task.signers, (0 : Vals) + 0 : Vals) _).1.val : Fq) + Correct.offset _ k + 0 = _
      simp
  rw [Up.fixed_bind, show fixed g _ = _ from acc, PMF.pure_bind, Up.fixed_pure]
  exact congrArg PMF.pure (decide_eq_true ⟨by rw [tk]; simp, a, _, H, not_not.2 ⟨trivial, part⟩⟩)
theorem finished_iff {G : Setup} {b : FastPhase G} {z A pick a o} (h : Disjoint b.d.task.parties G.corrupt) :
    Finished b z A pick a o ↔ b.Completed z A pick a o := by
  have no {j} (m : j ∈ b.d.task.parties) : j ∉ G.corrupt := disjoint_left.1 h m
  have e : b.d.task.parties ∩ G.corrupt = ∅ := disjoint_iff_inter_eq_empty.1 h
  refine ⟨fun u => ⟨u.toReady, h, fun j m => u.sent j (mem_sdiff.2 ⟨m, no (Task.keepers_old _ m)⟩),
    fun j m => u.deposited j (mem_sdiff.2 ⟨m, no (mem_sdiff.1 m).1⟩), u.sums, u.passes⟩, fun u => ⟨u.toReady, fun j m => u.sent j (mem_sdiff.1 m).1,
    fun j m => u.deposited j (mem_sdiff.1 m).1, ⟨fun i m => (notMem_empty i (e ▸ m)).elim, ?_⟩,
    fun i m => (no (Task.keepers_old _ (mem_inter.1 m).1) (mem_inter.1 m).2).elim, u.sums, u.passes⟩⟩
  rw [e, sum_empty, eq_comm, neg_eq_zero]
  refine sum_eq_zero fun j _ => ?_
  cases z.1.peerRun a.transcript j <;> simp [padOver]
theorem mkC_ok : mkC.Ok := by
  refine ⟨subset_rfl, ?_, ?_, trivial⟩
  · show (duoC.members 0).Nonempty; rw [duoC_on0]; exact univ_nonempty_iff.2 ⟨⟨0, by decide⟩⟩
  · show duoC.minBatch 0 ≤ #(duoC.members 0); rw [duoC_on0]; show 3 ≤ #(univ : Finset (Fin 3)); simp
theorem _root_.MoulinHelped.Threshold.fast_run : Runs :=
  runs_at duoC_duo (by decide) ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) mkC_ok duoC_tb_ok (by rw [duoC_on0]; decide)
end MoulinHelped.Fast.Witness.Walks
