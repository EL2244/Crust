import MoulinHelped.Witness.Correct.Full
import MoulinHelped.Witness.Fast.DuoPathReady
import MoulinHelped.Witness.Fast.KeyStart
import MoulinHelped.Witness.Fast.Ready
import MoulinHelped.Witness.Fast.VerKeeper
import MoulinHelped.Witness.Fast.VerLoad
import MoulinHelped.Witness.Fast.VerPlain
import MoulinHelped.Witness.Fast.VerSide
import MoulinHelped.Witness.Spec.CorrectFast
open Common Common.Hop Moulin MoulinMajority MoulinHelped.Correct MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (hon CalmC HalfC numberedC own' L D rid₀ passedAfter enterAll keepB entryAt lq lateAt lateView lrun Dl LHalf batchQ PathN lateHeard runAt)
open MoulinHelped.Witness.More (Plain zeroSign)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

theorem gv_zero (t : Task G) (d w) (o : OutputShares) : let f := sentGv t d zeroPick [0] ([0].filter (zeroPick · ≠ none)) w
    (f.shown (f.body o).sum 0).1 = (o (.noise 0) 0).1 := by
  have l : [0].filter (zeroPick · ≠ none) = [0] := List.filter_cons_of_pos (by simp [zeroPick])
  have c : (zeroPick 0).getD 0 = 0 := rfl
  simp only [l, sentGv, briefSent, cut, List.length_singleton, mul_one, Nat.lt_one_iff, if_true, byTry_one, Nat.zero_div, fieldGv,
    Pi.add_apply, Prod.fst_add, ofP, ofQ, add_zero, c, gvPoint_zero]
theorem words_of {r : ℕ → Broadcast G} (h : ∀ n, (r n).word = 0) (t : Task G) (o) : ∀ n, ∀ x ∈ replies t o r n, x.word = 0
  | 0, _, h => nomatch h
  | n + 1, x, hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact words_of h t o n x hx
    · rw [List.mem_singleton.1 hx]; exact h n
attribute [local irreducible] batchProgram in
theorem batch_tied (g : Oracles) {S : Finset (Party G)} {key : KeyInfo} {K : Size} {w₀ : World G} {s₀ : State G}
    {u : ℕ → Vals} (hne : (hon (Task.batch S key K : Task G)).Nonempty) (hG : G.Ok)
    (ht : (Task.batch S key K : Task G).Ok) (hk : K.slots = 0) (h4 : K.attempts = 4) (hs : Start (.batch S key K) key w₀ s₀)
    (hline : ∀ x ∈ s₀.stored, x.2.1 = key → x.2.2 = curve (G.f key.committee) u (G.point x.1)) (hP0 : ∀ y ∈ w₀.committed, y.2 = 0) :
    ∃ (xs : List (Move G)) (z₁ : Play G) (c : ℕ) (r : Broadcast G) (p : Private G) (w : World G) (s : State G)
      (Dr : Transcript G) (said : Response G) (T : Table G) (rr : ℕ → Broadcast G) (N : ℕ) (x : ℕ → Fp),
      PathN g (w₀, (s₀, false)) xs z₁ ∧
      (said, (w, (s, false))) ∈ (step Task.plan (at' Task.plan g) (.online (.next c r p)) z₁).support ∧
      Dr.task = .batch S key K ∧ s.attemptsSpent = s₀.attemptsSpent ∧ (∀ x ∈ s₀.stored, x ∈ s.stored) ∧
      (∃ a pool, s.runs[c]? = some a ∧ a.party = (hon (Task.batch S key K : Task G)).max' hne ∧ a.transcript = Dr ∧
        a.result = some (some pool) ∧ pool.A = g (Ora.a key.rho) ∧ (a.party ∉ (Task.batch S key K : Task G).signers →
          said = .sent { sum := depositShare (.batch S key K) a.party pool a.own.2 })) ∧
      (∀ n, (rr n).word = 0) ∧ (∃ (pool : ReadyBatch) (no : ℕ), (w.committed.map (·.1))[no]? = some (rid₀ (.batch S key K) T (fun _ => 0) rr) ∧ ∀ j ∈ hon (Task.batch S key K : Task G), ∃ (i : ℕ) (a : OnlineRun G), s.runs[i]? = some a ∧ a.party = j ∧
        a.transcript = Dr ∧ a.result = some (some pool) ∧ pool.key = key ∧ pool.A = g (Ora.a key.rho) ∧ pool.image 0 ≠ none ∧
        a.own.2 .macKeys = 0 ∧ a.own.2 (.nonce 0) = 0 ∧ a.own.2 .part = 0 ∧ a.own.1 = no ∧
        (a.own.2 (.noise 0) 0).1 = ((2 ^ 41 : ℕ) : Fp) ∧ ∀ k, (a.own.2 (.noise 0) (1 + k)).1 = hotOf 0 k) ∧
      (More.Plain T ∧ ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) ∧ 3 ≤ N ∧ (∀ j ∈ hon (Task.batch S key K : Task G), runAt (.batch S key K) T (fun _ => 0) rr N j ∈ w.runs) ∧
      w.tables.lookup (rid₀ (.batch S key K) T (fun _ => 0) rr) = some T ∧ (D (.batch S key K) T (fun _ => 0) rr N).past <:+ Dr.past ∧
      (∀ g < 2816, x g = 0) ∧
      ∀ j ∈ hon (Task.batch S key K : Task G), ∃ κ, (runAt (.batch S key K) T (fun _ => 0) rr N j).result = some κ ∧
        κ.revealed 0 = some x := by
  have hn : (Task.batch S key K : Task G).receivers = ∅ := rfl
  have htk : (Task.batch S key K : Task G).slots = 0 := hk
  have htr : (Task.batch S key K : Task G).attempts = 4 := h4
  set δ : Row → ℕ → Pair := fun _ => 0 with hδ_def
  have hδ : ∀ row : Row, δ row ∈ (Engine.nth <$> each 64 fun _ => dither row).support := fun row =>
    (PMF.mem_support_map_iff _ _ _).2 ⟨0, Chain.mem_each fun _ => Chain.zero_dither row, Witness.nth_zero'⟩
  have hlen : (Task.batch S key K : Task G).plan.signs + (Task.batch S key K : Task G).plan.masks + 24 ≤
      ((Task.batch S key K : Task G).plan.count (.batch S key K) false).1 := by
    show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T, hP, hT, hT0⟩ := exists_plainC shifts hG (.batch S key K) ht hn (planned G hG _ ht htk) δ
    fun n => if n < (Task.batch S key K : Task G).plan.signs then zeroSign n else 0
  have htot : ∀ n < (Task.batch S key K : Task G).plan.signs,
      Find.totals (.batch S key K) (own' (.batch S key K) T δ) false n = zeroSign n := fun n hn' => by
    rw [hT0 n (by omega), if_pos hn']
  have hb : ¬ Find.Bad (.batch S key K) (Find.totals (.batch S key K) (own' (.batch S key K) T δ)) :=
    not_bad_of _ ht _ (fun n hn' => by rw [htot n hn']; exact More.zeroSign_ne n) fun c hc => by
      rw [hT0 _ (by omega), if_neg (by omega)]
  set r := batchRepliesC (Task.batch S key K) w₀.runs.length with hr
  obtain ⟨N, κ, hN, -, hcalm, hd, -⟩ := batch_earlyC hG _ ht (by omega) hn T δ r hT (batchRepliesC_audit _ _ htr) hb htk
  have hdg : ∀ j, (entryAt (.batch S key K) T δ r w₀.committed (N - 1) j κ).transcript = D (.batch S key K) T δ r N := by
    intro j
    have e : (entryAt (.batch S key K) T δ r w₀.committed (N - 1) j κ).transcript = (D (.batch S key K) T δ r (N - 1 + 1)).afterCommit := rfl
    rw [e, D_after (t := .batch S key K) htk, show N - 1 + 1 = N by omega]
  have hS : ∀ j, (entryAt (.batch S key K) T δ r w₀.committed (N - 1) j ((fun _ => κ) j)).transcript.task = .batch S key K :=
    fun j => by rw [hdg j]; rfl
  set l := (hon (Task.batch S key K)).sort (· ≤ ·) with hl
  set s₁ := enterAll T δ r S key K w₀.committed (N - 1) (fun _ => κ) s₀ l s₀ with hs₁
  have hen := enters_batch g T δ r S key K w₀.committed (N - 1) (fun _ => κ) s₀ hS l s₀ rfl
  have htakes : ∀ j ∈ hon (Task.batch S key K), (later G g).takes (.batch S key K) j (s₀, false) = true := by
    intro j hj
    obtain ⟨v, hv⟩ := hs.stored j hj
    have hjo : j ∈ (Task.batch S key K : Task G).parties := (mem_sdiff.1 hj).1
    simp only [later, State.share, if_pos hjo, Option.isSome_map]
    exact List.find?_isSome.2 ⟨_, hv, by simp⟩
  have hun : w₀.tables.lookup (rid₀ (.batch S key K) T δ r) = none := by
    apply lookup_none
    intro q hq hqe
    obtain ⟨a, ha, hrid⟩ := hs.tables q.1 (List.mem_map_of_mem hq)
    rw [hqe] at hrid
    simp only [Transcript.sid, Option.map_eq_some_iff] at hrid
    obtain ⟨_, _, hrid⟩ := hrid
    have h1 := congrArg (·.1) hrid
    have hc := hs.kinds a ha
    simp only [rid₀] at h1
    rw [h1] at hc; exact hc rfl
  obtain ⟨xs₁, w', hp₁, hhalf, -, hpassed⟩ := early_pathCN g _ T δ r pins hδ ht hne hN hcalm (fun _ => κ)
    (fun j hj => hd j (mem_sdiff.1 hj).1) w₀ s₀ false s₁ htakes hs.room
    (fun j _ _ => by
      rw [List.countP_eq_zero.2 fun a ha h => hs.kinds a ha (by have h' := of_decide_eq_true h; rw [h'.2]; rfl)]
      exact hs.batches)
    hs.named hun (batchRepliesC_nonce _ _) hen
  have hsh := share_curveC (t := .batch S key K) rfl hs.stored hline
  obtain ⟨c, hc⟩ := keep_linedC hG (.batch S key K) rfl ht hk hT hN hd hP0 hsh
  set own := ownC (keepB T δ r S key K w₀.committed (N - 1) (fun _ => κ) s₀) (Task.batch S key K : Task G).f c with hown
  have hA := ownC_key_m (.batch S key K) hc
  have hownH : ∀ j ∈ hon (Task.batch S key K), own j = keepB T δ r S key K w₀.committed (N - 1) (fun _ => κ) s₀ j :=
    fun j hj => if_neg (mem_sdiff.1 hj).2
  set D₀ := D (.batch S key K) T δ r N with hD₀
  set q₀ : Party G → PostCommit G (Option ReadyBatch) := fun j => batchQ (.batch S key K) key D₀ κ.revealed j with hq₀
  have hcard : (Task.batch S key K : Task G).f + 1 ≤ #(Task.batch S key K : Task G).parties := by
    have h1 := ht.2.2.1.1
    have h2 : 2 * G.f key.committee + 1 ≤ G.minBatch key.committee := le_max_right _ _
    show G.f key.committee + 1 ≤ #S; omega
  have hne' : ∃ j ∈ hon (Task.batch S key K), True := ⟨hne.choose, hne.choose_spec, trivial⟩
  obtain ⟨hcalmL, -⟩ := batch_lateC g (.batch S key K) (hon (.batch S key K)) own hG key ht sdiff_subset
    (hon_union _) hne' hcard D₀ κ.revealed hA
  obtain ⟨p, hall, hpk, hpA, hpim⟩ := load_doneA g (.batch S key K) (hon (.batch S key K)) own key D₀ κ.revealed hG ht hcard hne' hA
  set no : Party G → ℕ := fun j => (entryAt (.batch S key K) T δ r w₀.committed (N - 1) j κ).runNo with hno
  set d : Party G → ℕ := fun j => s₀.runs.length + l.idxOf j with hd'
  have hdi : Set.InjOn d (hon (Task.batch S key K)) := fun a ha b hb h =>
    (List.idxOf_inj ((mem_sort _).2 ha)).1 (by simpa [d] using h)
  obtain ⟨-, -, hruns1, -, hnew1⟩ := enterAll_facts T δ r S key K w₀.committed (N - 1) (fun _ => κ) s₀ l s₀ rfl
  have hq0 : ∀ j, lq g (.batch S key K) (hon (.batch S key K)) own q₀ 0 j = q₀ j ∧
      (lateAt g (.batch S key K) (hon (.batch S key K)) own q₀ 0 j).1 = [] := by
    intro j
    obtain ⟨f, k, hf, -⟩ := batchQ_fly (.batch S key K) key D₀ κ.revealed j
    simp only [lq, lateAt, q₀, hf]; exact ⟨rfl, rfl⟩
  have hs0 : LHalf g (.batch S key K) (hon (.batch S key K)) own no D₀ q₀ d 0 ∅ s₁ := by
    refine ⟨fun j hj => ?_, fun i hi m hm f k hf hie => ?_, fun i _ m hm key' sh h => ?_, fun i _ m hm key' h => ?_⟩
    · have hidx : l.idxOf j < l.length := List.idxOf_lt_length_of_mem ((mem_sort _).2 hj)
      simp only [notMem_empty, if_false]
      rw [hruns1, List.getElem?_append_right (by simp [d]), show d j - s₀.runs.length = l.idxOf j by simp [d],
        List.getElem?_map, List.getElem?_eq_getElem hidx, List.getElem_idxOf hidx]
      simp only [Option.map_some, lrun, (hq0 j).1, hdg, hownH j hj]; rfl
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      rw [(hq0 i).1] at hf
      have := hnew1 i ((mem_sort _).2 hi) ((i, D₀, (f.body (own i)).entry))
      apply this
      simp only [batchTags, hdg, show batchQ (.batch S key K) key D₀ κ.revealed i = .send f k from hf, if_pos hie,
        hownH i hi]
      exact List.mem_singleton_self _
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      rw [(hq0 i).2] at h; simp at h
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      rw [(hq0 i).2] at h; simp at h
  have hlall : ∀ j ∈ l, j ∈ hon (Task.batch S key K) ∧ j ∉ (∅ : Finset (Party G)) := fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩
  obtain ⟨xs₂, s₂, hp₂, hs₂⟩ := late_listXN g _ _ own no D₀ q₀ d hdi (N := 2) (n := 0) (by omega) hcalmL w' false l ∅ s₁
    (sort_nodup _ _) hlall hs0
  have hl₁ : (∅ : Finset (Party G)) ∪ l.toFinset = hon (Task.batch S key K) := by rw [empty_union, hl, sort_toFinset]
  rw [hl₁] at hs₂
  have hs₂' := LHalf.nextC g _ _ own no D₀ q₀ hs₂
  have hlne : l ≠ [] := fun h => by
    have := congrArg List.length h; rw [hl, length_sort] at this; exact hne.card_pos.ne' this
  set jl := (hon (Task.batch S key K)).max' hne with hjl
  have hlast : l.getLast hlne = jl := by
    rw [List.getLast_eq_getElem, hjl, Finset.max'_eq_sorted_last]
  have hsplit : l = l.dropLast ++ [jl] := by rw [← hlast]; exact (List.dropLast_append_getLast hlne).symm
  have hnd : (l.dropLast ++ [jl]).Nodup := by rw [← hsplit]; exact sort_nodup _ _
  have hjlm : jl ∈ hon (Task.batch S key K) := max'_mem _ _
  have hjlD : jl ∉ l.dropLast := fun h => (List.nodup_append.1 hnd).2.2 jl h jl (List.mem_singleton_self _) rfl
  obtain ⟨xs₃, s₃, hp₃, hs₃⟩ := late_listXN g _ _ own no D₀ q₀ d hdi (N := 2) (n := 1) (by omega) hcalmL w' false l.dropLast ∅ s₂
    (List.nodup_append.1 hnd).1 (fun j hj => ⟨(mem_sort _).1 (List.mem_of_mem_dropLast hj), notMem_empty _⟩) hs₂'
  have hjlD' : jl ∉ (∅ : Finset (Party G)) ∪ l.dropLast.toFinset := by simpa using hjlD
  have hpd := hall jl
  obtain ⟨s₄', hfix'⟩ := said_lastX g _ _ own D₀ no q₀ d (N := 2) (n := 1) (by omega) hcalmL hs₃ hjlm hjlD' hpd
  obtain ⟨said, s₄, hfix, hs₄⟩ := late_halfX g _ _ own no D₀ q₀ d hdi (N := 2) (n := 1) (by omega) hcalmL hs₃
    hjlm hjlD'
  have hsame := pure_eq (hfix.symm.trans hfix')
  obtain ⟨hsaid, -⟩ := Prod.mk.inj hsame
  have hstep := after_mem g w' s₃ false _ said s₄ hfix
  have hl₂ : insert jl ((∅ : Finset (Party G)) ∪ l.dropLast.toFinset) = hon (Task.batch S key K) := by
    ext i
    have hmem : i ∈ l ↔ i ∈ hon (Task.batch S key K) := mem_sort _
    rw [hsplit, List.mem_append, List.mem_singleton] at hmem
    simp only [mem_insert, empty_union, List.mem_toFinset]
    rw [← hmem]; tauto
  rw [hl₂] at hs₄
  have hs₄' := LHalf.nextC g _ _ own no D₀ q₀ hs₄
  have hpN : PathN g (w₀, (s₀, false)) (xs₁ ++ (xs₂ ++ xs₃)) (w', (s₃, false)) :=
    PathN.append g hp₁ (PathN.append g hp₂ hp₃)
  have hmet : s₄.attemptsSpent = s₀.attemptsSpent :=
    (met_step (noWave_next _ _ _) hstep).trans (PathN.met g hpN)
  have hrecs : ∀ x ∈ s₀.stored, x ∈ s₄.stored := fun x hx =>
    recs_path' (Path.single g hstep) x (recs_path' hpN.1 x hx)
  have hrun : ∀ j ∈ hon (Task.batch S key K), s₄.runs[d j]? = some (lrun g _ _ own no D₀ q₀ 2 j) := fun j hj => by
    simpa using hs₄'.runs j hj
  have hkept : ∀ j (pj : ReadyBatch), lq g (.batch S key K) (hon (.batch S key K)) own q₀ 2 j = .done (some pj) →
      (lrun g (.batch S key K) (hon (.batch S key K)) own no D₀ q₀ 2 j).result = some (some pj) := fun j pj h => by
    simp only [lrun, h, settleRun]; rfl
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨r₂, out, h2, hκ, hsq, hB, hgives, hsem⟩ := pass_sem planned hG ht hn
    (agree_ownOf (.batch S key K) T (dithOf _ δ))
    (replies_true (.batch S key K) _ r (N := N) fun _ => batchRepliesC_audit _ _ htr) (hd i₀ (mem_sdiff.1 hi₀).1)
  have hrun4 : ∀ e live, (Task.batch S key K : Task G).plan.program e live = batchProgram (Task.batch S key K : Task G).row (cell true) e 4 live := by
    intro e live; rcases K with ⟨K', k', w'', kp'⟩; simp only at h4; subst h4; rfl
  have hsig : (Task.batch S key K : Task G).plan.signs = 62716 * 4 := by
    rcases K with ⟨K', k', w'', kp'⟩; simp only at h4; subst h4; rfl
  rw [hrun4] at hsem hgives
  obtain ⟨htold, hnx0, hg0, hpt0, hpd0⟩ := zero_outG (r := (Task.batch S key K : Task G).row)
    (fun i => htr ▸ live_lt _ r₂ (by omega) i htk)
    (fun n hn' => ⟨(hsq n (by rw [hsig]; exact hn')).1, htot n (by rw [hsig]; exact hn')⟩) hsem
  obtain ⟨-, hc0, hc1, -⟩ := More.zero_out (r := (Task.batch S key K : Task G).row)
    (fun i => htr ▸ live_lt _ r₂ (by omega) i htk)
    (fun n hn' => ⟨(hsq n (by rw [hsig]; exact hn')).1, htot n (by rw [hsig]; exact hn')⟩) hsem
  have hout := fun j => ended_zero hP (.batch S key K) δ r₂ hB (fun k => (hg0 k).trans (spare_plain hP _ _ _ _ _))
    hnx0 hpt0 hpd0 j
  have hκ' : ∀ j, κ.out j (own' (.batch S key K) T δ j) = ((Task.batch S key K : Task G).plan.ended _ out r₂).out j
      (own' (.batch S key K) T δ j) := fun j => by rw [hκ]
  have hkeep : ∀ j, keepB T δ r S key K w₀.committed (N - 1) (fun _ => κ) s₀ j = update
      (κ.out j (own' (.batch S key K) T δ j) + Pi.single .pad (padOver j ((Task.batch S key K : Task G).padSet j)
        (own' (.batch S key K) T δ j).streams .online)) .key (cut (2944, 1280) ((s₀.share (.batch S key K) j).getD 0)) := fun j => by
    simp only [keepB, entryAt, own_ge_twoC _ T δ r hT (show 2 ≤ N - 1 + 1 by omega) j htk,
      passed_zero hP0, Pi.zero_apply, add_zero]
  have hzero : ∀ j (x : Output), x = .macKeys ∨ x = .nonce 0 ∨ x = .part ∨ x = .pad →
      keepB T δ r S key K w₀.committed (N - 1) (fun _ => κ) s₀ j x = 0 := by
    intro j x hx
    have hxk : x ≠ .key := by rcases hx with rfl | rfl | rfl | rfl <;> exact nofun
    obtain ⟨h1, h2, h3, h4⟩ := hout j
    rw [hkeep j, update_of_ne hxk, Pi.add_apply, hκ' j, plain_late hP]
    rcases hx with rfl | rfl | rfl | rfl
    · rw [h1, Pi.single_eq_of_ne (show Output.macKeys ≠ .pad from nofun), add_zero]
    · rw [h2, Pi.single_eq_of_ne (show Output.nonce 0 ≠ .pad from nofun), add_zero]
    · rw [h3, Pi.single_eq_of_ne (show Output.part ≠ .pad from nofun), add_zero]
    · rw [h4, Pi.single_eq_same, add_zero]
  have hready : ∀ j ∈ hon (Task.batch S key K), ∀ pj : ReadyBatch,
      lq g (.batch S key K) (hon (.batch S key K)) own q₀ 2 j = .done (some pj) →
      (lrun g (.batch S key K) (hon (.batch S key K)) own no D₀ q₀ 2 j).own.2 .macKeys = 0 ∧
      (lrun g (.batch S key K) (hon (.batch S key K)) own no D₀ q₀ 2 j).own.2 (.nonce 0) = 0 ∧
      (lrun g (.batch S key K) (hon (.batch S key K)) own no D₀ q₀ 2 j).own.2 .part = 0 := by
    intro j hj pj hpj
    rw [lrun_ready (no := no) (D₀ := D₀) (M := 2) (fun m hm => by
      obtain ⟨f', k', h', -⟩ := hcalmL.fly m hm j hj; exact ⟨f', k', h'⟩) hpj, hownH j hj]
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [update_of_ne (show Output.macKeys ≠ .part from nofun)]; exact hzero j _ (.inl rfl)
    · rw [update_of_ne (show Output.nonce 0 ≠ .part from nofun)]; exact hzero j _ (.inr (.inl rfl))
    · rw [update_self]
      simp only [depositShare, deposited_zero pj (hzero j _ (.inl rfl)), smul_zero, hzero j _ (.inr (.inr (.inr rfl))), add_zero]
      funext k; simp [cut]
  have hN3 : 3 ≤ N := by
    have : 2 < (L (.batch S key K) T δ r N).length := (List.getElem?_eq_some_iff.1 h2).1
    rw [L_length] at this; omega
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 htold
  have hx0 : ∀ g < 2816, x g = 0 := fun g hg => by
    have h := hnx0 g
    rw [hgives _ (More.batching_told _ _ _ _ _) 0 x hx g hg] at h
    have hk0 : Find.totals (.batch S key K) (own' (.batch S key K) T δ) true
        (2816 * candidateOf (Task.batch S key K : Task G) r₂ 0 + g) = 0 := plain_kept_total hP _ _ _
    rw [Prog.readAdd, Prog.readSmul, Prog.readOne, mul_one] at h
    exact (zero_add _).symm.trans ((congrArg (· + x g) hk0.symm).trans h)
  have hNN : N - 1 + 1 = N := by omega
  refine ⟨xs₁ ++ (xs₂ ++ xs₃), (w', (s₃, false)), d jl, _, _, w', s₄, Dl g _ _ own D₀ q₀ 2, said, T, r, N, x, hpN, hstep,
    by rw [Dl_t]; rfl, hmet, hrecs, ⟨_, p, hrun jl hjlm, (lrun_seat g _ _ own no D₀ q₀ 2 jl).1,
    (lrun_seat g _ _ own no D₀ q₀ 2 jl).2.2, hkept jl p hpd, hpA, fun hjk => ?_⟩, fun n => by simp only [r, batchRepliesC]; split_ifs <;> rfl, ⟨p, no i₀, by
      rw [hpassed]
      refine List.getElem?_idxOf ?_
      unfold passedAfter; split_ifs with h
      exacts [lookup_isSome_iff.1 h, by simp], fun j hj => ?_⟩, ⟨hP, hT⟩, hN3,
    fun j hj => ?_, hhalf.table (.inr ⟨i₀, hi₀⟩), More.Dl_suffix g _ _ own D₀ q₀ 2, hx0, fun j hj => ?_⟩
  · obtain ⟨f1, k1, hf1, -⟩ := (hcalmL.fly 1 (by omega) jl hjlm)
    have hown1 := lrun_own g _ _ own no D₀ q₀ hf1
    have hs1 := lrun_seat g (.batch S key K) (hon (.batch S key K)) own no D₀ q₀ 1 jl
    have hs2 := lrun_seat g (.batch S key K) (hon (.batch S key K)) own no D₀ q₀ 2 jl
    have hjk' : jl ∉ (Task.batch S key K : Task G).signers := by rw [hs2.1] at hjk; exact hjk
    have hready' : (lrun g (.batch S key K) (hon (.batch S key K)) own no D₀ q₀ 2 jl).own =
        (no jl, update (own jl) .part (depositShare D₀.task jl p (own jl))) := lrun_ready (no := no) (D₀ := D₀) (M := 2) (fun m hm => by
      obtain ⟨f', k', h', -⟩ := hcalmL.fly m hm jl hjlm; exact ⟨f', k', h'⟩) hpd
    have hdgt : (lrun g (.batch S key K) (hon (.batch S key K)) own no D₀ q₀ 1 jl).transcript.task = (Task.batch S key K : Task G) := by
      rw [hs1.2.2, Dl_t]; rfl
    rw [hsaid, hs2.1]
    simp only [hready', term_update_part]
    unfold OnlineRun.deposit OnlineRun.ready
    simp only [lateHeard, hown1, hs1.1, hdgt, Option.isSome_some, true_and, if_pos hjk', Option.elim, update_self]
  · obtain ⟨g1, g2, g3⟩ := hready j hj p (hall j)
    have coin (k) : ((lrun g (.batch S key K) (hon (.batch S key K)) own no D₀ q₀ 2 j).own.2 (.noise 0) k).1 =
        read (Find.totals (.batch S key K) (own' (.batch S key K) T δ)) (out.shared (.noise 0) k) := by
      rw [lrun_ready (no := no) (D₀ := D₀) (M := 2) (fun m hm => by
        obtain ⟨f', k', h', -⟩ := hcalmL.fly m hm j hj; exact ⟨f', k', h'⟩) (hall j), hownH j hj]
      dsimp only
      rw [update_of_ne (show Output.noise 0 ≠ .part from nofun), hkeep j, update_of_ne (show Output.noise 0 ≠ .key from nofun), Pi.add_apply, hκ' j,
        Pi.single_eq_of_ne (show Output.noise 0 ≠ .pad from nofun), add_zero]
      exact plain_held hP _ δ j (hB _ k)
    refine ⟨d j, _, hrun j hj, (lrun_seat g _ _ own no D₀ q₀ 2 j).1,
      (lrun_seat g _ _ own no D₀ q₀ 2 j).2.2, hkept j p (hall j), hpk, hpA, ?_, g1, g2, g3,
      (lrun_seat g _ _ own no D₀ q₀ 2 j).2.1, (coin 0).trans hc0, fun k => (coin _).trans (hc1 k)⟩
    intro h; have := hpim 0; rw [h, hκ] at this; simp [Plan.ended, htold] at this
  · have h := hhalf.runs j hj
    rw [if_pos hj, hNN] at h
    exact List.mem_of_getElem? h
  · refine ⟨κ, ?_, by rw [hκ]; exact hx⟩
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    simp only [runAt, hd j (mem_sdiff.1 hj).1]
variable (g : Oracles) in
theorem keeper_waits (hH : ∀ y, g (Ora.h y) = Chain.full) (w : World G) (b : Bool) (s : State G) (c : ℕ) (a : OnlineRun G)
    (hc : s.runs[c]? = some a) (pool : ReadyBatch) (hk : a.result = some (some pool)) (msg : Bytes) (h0 : pool.image 0 ≠ none)
    (hmet : s.attemptsSpent + 1 ≤ G.maxAttempts) (hkeep : a.party ∈ a.transcript.task.signers) (hg : a.own.2 .macKeys = 0) (hp : a.own.2 .part = 0)
    (hnx : a.own.2 (.nonce 0) = 0) (rx : Vals) (hpad : ∀ v ∈ s.fast.pads, v.2 = 0) :
    ∃ xs s', Witness.Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ s'.tags = s.tags ∧ s'.stored = s.stored ∧
      s'.reports = s.reports ∧ s'.sessions = (pool.key.keyNo, dOf a msg, msg, muOf g pool msg) :: s.sessions ∧
      s'.attemptsSpent ≤ s.attemptsSpent + 1 ∧ s'.runs.length = s.runs.length + 1 ∧ (∀ i, i ≠ c → i < s.runs.length → s'.runs[i]? = s.runs[i]?) ∧
      (∀ m ∈ s.fast.marks, m ∈ s'.fast.marks) ∧ (a.party, dOf a msg) ∈ s'.fast.marks.map (·.1) ∧
      (∀ v ∈ s'.fast.pads, v.2 = 0) ∧ (∀ x ∈ s.fast.waits, x.1 ≠ s.runs.length → x ∈ s'.fast.waits) ∧ s.fast.pads ⊆ s'.fast.pads ∧
      ∃ e, s'.runs[s.runs.length]? = some e ∧ e.party = a.party ∧
        e.transcript = ⟨a.transcript.task, ({} : Broadcast G) :: { sum := rx } :: ({} : Broadcast G) :: (dOf a msg).past⟩ ∧
        e.log.length = 4 ∧ (a.party, e.transcript) ∈ s'.fast.marks.map (·.1) ∧ e.log.map (·.2.sum) = [0, 0, v3Of g a pool msg, 0] ∧
        e.log.map (·.1) = flightsOf a.transcript.task a.party pool rx ∧ e.own = a.own ∧ (∃ k, (s.runs.length, k) ∈ s'.fast.waits) ∧
        (∀ d ∈ [dOf a msg, ⟨a.transcript.task, {} :: (dOf a msg).past⟩, ⟨a.transcript.task, { sum := rx } :: {} :: (dOf a msg).past⟩, e.transcript], d ∈ s'.fast.pads.map (·.1)) ∧
        ∀ y ∈ e.log, y.2.sum = y.1.shown (y.1.body (additiveShares a.transcript.task a.party a.own.2)).sum := by
  have hlt : c < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc with ⟨h, -⟩; exact h
  set n := s.runs.length with hn
  set mu := muOf g pool msg
  set t := a.transcript.task
  set j := a.party
  have hts : [0] ≠ [] ∧ [0].Pairwise (· < ·) ∧ (∀ τ ∈ [0], pool.image τ ≠ none) ∧
      s.attemptsSpent + (if t.IsSpender j then [0].length else 0) ≤ G.maxAttempts ∧ j ∈ t.signers :=
    ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _, by simpa using h0, by split_ifs <;> simp <;> omega, hkeep⟩
  have sg : additiveShares t j a.own.2 .macKeys = 0 := shares_zero t j hg
  have sp : additiveShares t j a.own.2 .part = 0 := shares_zero t j hp
  have sn : additiveShares t j a.own.2 (.nonce 0) = 0 := shares_zero t j hnx
  set o := opened g s c a pool [0] msg with ho
  have hpo : ∀ v ∈ o.fast.pads, v.2 = 0 := by rw [opened_pads]; exact hpad
  set fW := sentW (G := G) pool.A [0] (pool.on [0])
  set b0 := shortRun a [0] msg
  set s1 := briefed o n b0 fW (afterW t j pool [0] mu) 0 with hs1
  have h1 := brief_open g s c a hc pool hk [0] msg 0 hts
  have ho_len : o.runs.length = n + 1 := by simp [o, opened, List.length_set, n]
  have hon : n < o.runs.length := by omega
  have f2 : formedAt o b0 fW 0 = 0 := formed_zero hpo b0 fW (sentW_zero _ _ _ _ fun τ hτ => by
    rw [List.mem_singleton.1 hτ]; exact sn)
  set b1 := { b0 with log := (fW, { sum := fW.shown (formedAt o b0 fW 0) }) :: b0.log }
  have hb1 : s1.runs[n]? = some b1 := briefed_at o n b0 fW _ 0 hon
  have hp1 : ∀ v ∈ s1.fast.pads, v.2 = 0 := briefed_pads hpo n b0 fW (afterW t j pool [0] mu) 0
  set r1 : Broadcast G := {}
  set r2 : Broadcast G := { sum := rx }
  set ch := chOf (pickAt g t.row pool.A mu (tildes pool [0] r1.sum))
  set live := [0].filter (ch · ≠ none)
  set fGv := sentGv t pool.maskedKey ch [0] live r1.sum
  set h2s := heard s1 n b1 r1
  set s2 := briefed h2s n (heardRun b1 r1) fGv (fun r' _ => shortAcc t j ch live r'.sum) 0
  have h2 := onward_gv g s1 n b1 hb1 t j pool [0] mu (briefed_waits ..) r1 0 hH ⟨0, List.mem_singleton_self _, by norm_num⟩
  have hn2 : n < h2s.runs.length := by simp [h2s, s1, ho_len]
  set b2 := { heardRun b1 r1 with log := (fGv, { sum := fGv.shown (formedAt h2s (heardRun b1 r1) fGv 0) }) :: (heardRun b1 r1).log }
  have hb2 : s2.runs[n]? = some b2 := briefed_at h2s n (heardRun b1 r1) fGv _ 0 hn2
  have hp1' : ∀ v ∈ h2s.fast.pads, v.2 = 0 := by rw [heard_pads]; exact hp1
  have f3 : formedAt h2s (heardRun b1 r1) fGv 0 = (fGv.body (additiveShares t j a.own.2)).sum := by
    have eo : (heardRun b1 r1).own = a.own := rfl
    have et : (heardRun b1 r1).transcript.task = t := rfl
    have es : (heardRun b1 r1).party = j := rfl
    rw [formedAt, eo, et, es, padsAt_zero hp1', Pi.zero_apply, add_zero, add_zero]
  have hp2 : ∀ v ∈ s2.fast.pads, v.2 = 0 := briefed_pads (s := h2s) hp1' n (heardRun b1 r1) fGv (fun r' _ => shortAcc t j ch live r'.sum) 0
  set fAcc := sentAcc t j ch live r2.sum
  set h3s := heard s2 n b2 r2
  set s3 := briefed h3s n (heardRun b2 r2) fAcc (fun r' _ => shortShut t j ch live r2.sum r'.sum) 0
  have h3 := onward_acc g s2 n b2 hb2 t j ch live (briefed_waits ..) r2 0
  have hn3 : n < h3s.runs.length := by simp [h3s, s2, h2s, s1, ho_len]
  have hp2' : ∀ v ∈ h3s.fast.pads, v.2 = 0 := by rw [heard_pads]; exact hp2
  have f4 : formedAt h3s (heardRun b2 r2) fAcc 0 = 0 := formed_zero hp2' _ fAcc (sentAcc_zero _ _ _ _ _ _ sg sp)
  set b3 := { heardRun b2 r2 with log := (fAcc, { sum := fAcc.shown (formedAt h3s (heardRun b2 r2) fAcc 0) }) :: (heardRun b2 r2).log }
  have hb3 : s3.runs[n]? = some b3 := briefed_at h3s n (heardRun b2 r2) fAcc _ 0 hn3
  have hp3 : ∀ v ∈ s3.fast.pads, v.2 = 0 := briefed_pads (s := h3s) hp2' n (heardRun b2 r2) fAcc (fun r' _ => shortShut t j ch live r2.sum r'.sum) 0
  set r3 : Broadcast G := {}
  have hT : ∀ k, ownAt t j live k → (r3.sum k).2 + ((heard s3 n b3 r3).last (heardRun b3 r3) k).2 = 0 := by
    intro k _
    have e : (heard s3 n b3 r3).last (heardRun b3 r3) = formedAt h3s (heardRun b2 r2) fAcc 0 := by
      simp [State.last, heard, heardRun, s3, briefed, b3]
    rw [e, f4]; rfl
  set fShut := sentShut t j ch live r2.sum r3.sum
  set h4s := heard s3 n b3 r3
  have hp3' : ∀ v ∈ h4s.fast.pads, v.2 = 0 := by rw [heard_pads]; exact hp3
  set s4 := briefed h4s n (heardRun b3 r3) fShut (fun _ _ => .fail) 0
  have h4 := onward_shut g s3 n b3 hb3 t j ch live r2.sum (briefed_waits ..) r3 0 hT
  have hn4 : n < h4s.runs.length := by simp [h4s, s3, h3s, s2, h2s, s1, ho_len]
  have hch : ∀ τ ∈ live, (ch τ).getD 0 = 0 := by
    intro τ hτ
    have hτ0 : τ = 0 := List.mem_singleton.1 (List.mem_of_mem_filter hτ)
    subst hτ0
    simp only [ch, chOf, pickAt, dif_pos (show 0 < 32 by norm_num), eval_each]
    cases tildes pool [0] r1.sum 0 with
    | none => rfl
    | some d => simp only [Option.elim, steer_const g hH, Option.map_some, Option.getD_some]
  have f5 : formedAt h4s (heardRun b3 r3) fShut 0 = 0 := formed_zero hp3' _ fShut (sentShut_zero _ _ _ _ _ _ _ sg sp
    (fun τ hτ => by rw [List.mem_singleton.1 (List.mem_of_mem_filter hτ)]; exact sn) hch)
  refine ⟨_, s4, path_append g (path_one g (after_mem' g w s b _ _ s1 h1)) (path_append g
    (path_one g (after_mem' g w s1 b _ _ s2 h2)) (path_append g (path_one g (after_mem' g w s2 b _ _ s3 h3))
      (path_one g (after_mem' g w s3 b _ _ s4 h4)))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, briefed_pads (s := h4s) hp3' n (heardRun b3 r3) fShut (fun _ _ => .fail) 0, ?_, ?_, ?_⟩
  · simp [s4, h4s, s3, h3s, s2, h2s, s1, o, opened]
  · simp [s4, h4s, s3, h3s, s2, h2s, s1, o, opened]
  · simp [s4, h4s, s3, h3s, s2, h2s, s1, o, opened]
  · simp [s4, h4s, s3, h3s, s2, h2s, s1, o, opened, dOf, b0]; rfl
  · simp only [s4, h4s, s3, h3s, s2, h2s, s1, o, opened, briefed_met, heard_met]; split_ifs <;> simp
  · simp [s4, h4s, s3, h3s, s2, h2s, s1, ho_len]
  · intro i hi hin
    have hin' : i ≠ n := by omega
    rw [briefed_ne _ _ _ _ _ _ hin', heard_ne _ _ _ _ hin', briefed_ne _ _ _ _ _ _ hin', heard_ne _ _ _ _ hin',
      briefed_ne _ _ _ _ _ _ hin', heard_ne _ _ _ _ hin', briefed_ne _ _ _ _ _ _ hin']
    show (s.runs.set c _ ++ [shortRun a [0] msg])[i]? = s.runs[i]?
    rw [List.getElem?_append_left (by simp only [List.length_set]; omega), List.getElem?_set_ne (Ne.symm hi)]
  · intro m hm
    simp [s4, h4s, s3, h3s, s2, h2s, s1, o, opened, hm]
  · exact List.mem_map.2 ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩
  · intro x hx ne
    simp [s4, h4s, s3, h3s, s2, h2s, s1, o, opened, briefed, heard, hx, show ¬ x.1 = n from ne]
  · intro x hx
    simp [s4, h4s, s3, h3s, s2, h2s, s1, o, opened, briefed, heard, hx]
  · refine ⟨{ heardRun b3 r3 with log := (fShut, { sum := fShut.shown (formedAt h4s (heardRun b3 r3) fShut 0) }) :: (heardRun b3 r3).log },
      briefed_at h4s n (heardRun b3 r3) fShut _ 0 hn4, rfl, ?_, ?_, ?_, ?_, ?_, rfl, ⟨_, List.mem_cons_self⟩, ?_, ?_⟩
    · simp [heardRun, b3, b2, b1, b0, dOf, shortRun, r1, r2, r3, t]
    · simp [heardRun, b3, b2, b1, b0, shortRun]
    · exact List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩
    · show [fShut.shown (formedAt h4s (heardRun b3 r3) fShut 0), fAcc.shown (formedAt h3s (heardRun b2 r2) fAcc 0),
        fGv.shown (formedAt h2s (heardRun b1 r1) fGv 0), fW.shown (formedAt o b0 fW 0)] = _
      rw [f5, f4, f2, f3]
      simp [fShut, fAcc, fW, sentShut, sentAcc, sentW, briefSent]
      refine ⟨?_, ?_, rfl, ?_⟩ <;> funext k <;> simp [cut] <;> rfl
    · have e : ch = zeroPick := chOf_zero g hH _ _ _ _ _
      have e' : live = [0] := by simp [live, e, zeroPick]
      show [sentShut t j ch live rx 0, sentAcc t j ch live rx, sentGv t pool.maskedKey ch [0] live 0, fW] = _
      rw [e', e]; rfl
    · simp [s4, h4s, s3, h3s, s2, h2s, s1, briefed, heard, heardRun, b3, b2, b1, b0, dOf, shortRun, r1, r2, t]
    · intro y hy
      simp only [heardRun, b3, b2, b1, b0, shortRun, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact congrArg fShut.shown (by rw [formedAt, padsAt_zero hp3', Pi.zero_apply, add_zero, add_zero])
      · exact congrArg fAcc.shown (by rw [formedAt, padsAt_zero hp2', Pi.zero_apply, add_zero, add_zero])
      · exact congrArg fGv.shown f3
      · exact congrArg fW.shown (by rw [formedAt, padsAt_zero hpo, Pi.zero_apply, add_zero, add_zero])
variable (g : Oracles) in
theorem keepers_wait (hH : ∀ y, g (Ora.h y) = Chain.full) (key : KeyInfo) (A₀ : Mat) (D : Transcript G) (msg : Bytes)
    (c : Party G → ℕ) (a : Party G → OnlineRun G) (pool : Party G → ReadyBatch) (w : World G) (b : Bool) (rx : Vals) :
    ∀ (l : List (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, s.runs[c j]? = some (a j) ∧ (a j).party = j ∧ (a j).transcript = D ∧ (a j).result = some (some (pool j)) ∧
      (pool j).key = key ∧ (pool j).A = A₀ ∧ (pool j).image 0 ≠ none ∧ j ∈ D.task.signers ∧ (a j).own.2 .macKeys = 0 ∧
      (a j).own.2 .part = 0 ∧ (a j).own.2 (.nonce 0) = 0) →
    s.attemptsSpent + l.length ≤ G.maxAttempts → (∀ v ∈ s.fast.pads, v.2 = 0) →
    ∃ xs s', Witness.Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ s'.tags = s.tags ∧ s'.stored = s.stored ∧
      s'.reports = s.reports ∧
      s'.sessions = l.reverse.map (fun _ => (key.keyNo, firstDg D msg, msg, Hop.eval g (digest hash (key.pk A₀) msg))) ++
        s.sessions ∧
      s.runs.length ≤ s'.runs.length ∧ (∀ i < s.runs.length, (∀ j ∈ l, i ≠ c j) → s'.runs[i]? = s.runs[i]?) ∧
      (∀ m ∈ s.fast.marks, m ∈ s'.fast.marks) ∧ (∀ j ∈ l, (j, firstDg D msg) ∈ s'.fast.marks.map (·.1)) ∧
      (∀ v ∈ s'.fast.pads, v.2 = 0) ∧ (∀ x ∈ s.fast.waits, x.1 < s.runs.length → x ∈ s'.fast.waits) ∧ s.fast.pads ⊆ s'.fast.pads ∧
      ∀ j ∈ l, ∃ (n : ℕ) (e : OnlineRun G), s'.runs[n]? = some e ∧ e.party = j ∧
        e.transcript = ⟨D.task, ({} : Broadcast G) :: { sum := rx } :: ({} : Broadcast G) :: (firstDg D msg).past⟩ ∧
        e.log.length = 4 ∧ (j, e.transcript) ∈ s'.fast.marks.map (·.1) ∧ e.log.map (·.2.sum) = [0, 0, v3Of g (a j) (pool j) msg, 0] ∧
        e.log.map (·.1) = flightsOf D.task j (pool j) rx ∧ e.own = (a j).own ∧ (∃ k, (n, k) ∈ s'.fast.waits) ∧
        (∀ d ∈ [firstDg D msg, ⟨D.task, {} :: (firstDg D msg).past⟩, ⟨D.task, { sum := rx } :: {} :: (firstDg D msg).past⟩, e.transcript], d ∈ s'.fast.pads.map (·.1)) ∧
        ∀ y ∈ e.log, y.2.sum = y.1.shown (y.1.body (additiveShares D.task j (a j).own.2)).sum
  | [], s, _, _, _, hpad => ⟨[], s, .nil _, rfl, rfl, rfl, by simp, le_rfl, fun _ _ _ => rfl, fun _ h => h,
      fun _ h => absurd h List.not_mem_nil, hpad, fun _ h _ => h, fun _ h => h, fun _ h => absurd h List.not_mem_nil⟩
  | j :: l, s, hnd, hl, hmet, hpad => by
    obtain ⟨hc, hseat, hdg, hk, hkey, hA, h0, hkeep, hg, hp, hnx⟩ := hl j List.mem_cons_self
    obtain ⟨xs, s₁, hp1, htag, hrec, hrep, hwv, hmet1, hlen, hother, hmk, hmine, hpad1, hwt, hsub, e, he, hes, hed, hel, hem, hlog, hfl, hown, ⟨kw, hkw⟩, hds, hsh⟩ :=
      keeper_waits g hH w b s (c j) (a j) hc (pool j) hk msg h0 (by simp only [List.length_cons] at hmet; omega)
        (by rw [hdg]; rw [← hseat] at hkeep; exact hkeep) hg hp hnx rx hpad
    have hfirst : dOf (a j) msg = firstDg D msg := by simp [dOf, shortRun, firstDg, hdg]
    have hl₁ : ∀ j' ∈ l, s₁.runs[c j']? = some (a j') ∧ (a j').party = j' ∧ (a j').transcript = D ∧
        (a j').result = some (some (pool j')) ∧ (pool j').key = key ∧ (pool j').A = A₀ ∧ (pool j').image 0 ≠ none ∧
        j' ∈ D.task.signers ∧ (a j').own.2 .macKeys = 0 ∧ (a j').own.2 .part = 0 ∧ (a j').own.2 (.nonce 0) = 0 := by
      intro j' hj'
      obtain ⟨hc', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hl j' (List.mem_cons_of_mem _ hj')
      have hne : c j' ≠ c j := by
        intro h
        rw [h, hc] at hc'
        have ha : a j = a j' := Option.some.inj hc'
        have hjj : j' = j := by rw [← h1, ← ha, hseat]
        exact (List.nodup_cons.1 hnd).1 (hjj ▸ hj')
      have hlt : c j' < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc' with ⟨h, -⟩; exact h
      exact ⟨by rw [hother _ hne hlt, hc'], h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    obtain ⟨ys, s', hp', htag', hrec', hrep', hwv', hlen', hother', hmk', hmine', hpad', hwt', hsub', hruns'⟩ :=
      keepers_wait hH key A₀ D msg c a pool w b rx l s₁ (List.nodup_cons.1 hnd).2 hl₁
        (by simp only [List.length_cons] at hmet; omega) hpad1
    have hkeepn : ∀ j' ∈ l, s.runs.length ≠ c j' := by
      intro j' hj' h
      obtain ⟨hc', -⟩ := hl j' (List.mem_cons_of_mem _ hj')
      have : c j' < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc' with ⟨h, -⟩; exact h
      omega
    refine ⟨xs ++ ys, s', path_append g hp1 hp', htag'.trans htag, hrec'.trans hrec, hrep'.trans hrep, ?_,
      by omega, fun i hi hne => ?_, fun m hm => hmk' m (hmk m hm), fun j' hj' => ?_, hpad',
      fun x hx lt => hwt' x (hwt x hx lt.ne) (by omega), List.Subset.trans hsub hsub', fun j' hj' => ?_⟩
    · rw [hwv', hwv, hfirst]
      simp [muOf, hkey, hA]
    · rw [hother' i (by omega) fun j' hj' => hne j' (List.mem_cons_of_mem _ hj'), hother i (hne j List.mem_cons_self) hi]
    · rcases List.mem_cons.1 hj' with rfl | hj'
      · obtain ⟨m, hm, he⟩ := List.mem_map.1 hmine
        exact List.mem_map.2 ⟨m, hmk' m hm, by rw [he, hseat, hfirst]⟩
      · exact hmine' j' hj'
    · rcases List.mem_cons.1 hj' with rfl | hj'
      · refine ⟨s.runs.length, e, ?_, by rw [hes, hseat], by rw [hed, hfirst, hdg], hel, ?_, hlog, by rw [hfl, hdg, hseat], hown,
          ⟨kw, hwt' _ hkw (by omega)⟩, fun d hd => List.map_subset _ hsub' (hds d (by rwa [hfirst, hdg])), by rwa [hdg, hseat] at hsh⟩
        · have := hother' s.runs.length (by omega) hkeepn
          rwa [he] at this
        · obtain ⟨m, hm, hme⟩ := List.mem_map.1 hem
          exact List.mem_map.2 ⟨m, hmk' m hm, by rw [hme, hseat]⟩
      · exact hruns' j' hj'
attribute [local irreducible] pickOffset least
theorem completes_at {G : Setup} (hD : Duo G) (room : 6 ≤ G.maxRuns ∧ 0 < G.maxKeys ∧ 0 < G.maxBatches ∧ 2 ≤ G.maxAttempts) (j₀ : Party G)
    (e₀ : j₀ ∉ G.corrupt ∧ G.point j₀ ∈ ({1, 2} : Finset ℕ))
    (hmk : (Task.keygen 0 : Task G).Ok) (hok' : ∀ key : KeyInfo, key.committee = 0 → (Task.batch (G.members 0) key sizeD : Task G).Ok)
    (hC : G.corrupt = ∅) : CompletesFast := by
  have hG := hD.1
  have on0 (j : Party G) : j ∈ G.members 0 := by rw [hD.2.2.1]; exact mem_univ j
  have hc3 : #(hon (Task.keygen 0 : Task G)) ≤ 3 := (card_le_univ _).trans (by rw [Fintype.card_fin, hD.2.1])
  have hneK : (hon (Task.keygen 0 : Task G)).Nonempty := ⟨j₀, mem_sdiff.2 ⟨on0 _, e₀.1⟩⟩
  set g := Chain.table
  have hH : ∀ y, g (Ora.h y) = Chain.full := fun _ => rfl
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hT⟩ := More.key_table hG (Task.keygen 0 : Task G) hmk rfl δ
  obtain ⟨n, key, w, s, ⟨xs, hp⟩, hk⟩ := key_reachedN hG (Task.keygen 0 : Task G) rfl hmk hneK (by omega) room.2.1 hδ hT
  obtain ⟨hst, ⟨u, hu⟩, hpass, hmet, hhome⟩ := start_of_keyed G g 0 _ T δ n key w s xs sizeD hG rfl room.2.2.1
    (by omega) hp hk
  have hneB : (hon (Task.batch (G.members 0) key sizeD : Task G)).Nonempty := hneK
  obtain ⟨ys, z₁, c, r, p, w', s', Dr, said, T', rr, N, x, hpN, hstep, hDt, hmet', hrecs, -, hword, ⟨pool, no, hno, hall⟩, ⟨hPl, hTC⟩, hN3, hruns, htab,
    hsuf, hx0, htold⟩ := batch_tied g hneB hG (hok' key hhome) rfl rfl hst (by rw [hhome]; exact hu) hpass
  set t : Task G := Task.batch (G.members 0) key sizeD with ht_def
  have hPall : PathN g Play.init (xs ++ ys ++ [.online (.next c r p)]) (w', (s', false)) :=
    PathN.append g (PathN.append g hp hpN)
      ⟨Path.single g hstep, fun x hx => by rw [List.mem_singleton.1 hx]; exact noWave_next _ _ _⟩
  have hinv0 : Approvals.Core.Inv ((Play.init : Play G).1, (Play.init : Play G).2.1) :=
    ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
  have hside : s'.fast = {} := side_pathN hG hPall hinv0 rfl
  have hwv0 : s'.sessions = [] := More.waves_pathN hG hPall hinv0
  have hmet0 : s'.attemptsSpent = 0 := hmet'.trans hmet
  have hhon : ∀ j ∉ G.corrupt, j ∈ hon t := fun j hj => mem_sdiff.2 ⟨on0 j, hj⟩
  have : Nonempty (OnlineRun G) := ⟨(hall j₀ (hhon _ e₀.1)).choose_spec.choose⟩
  choose! ci ai hci hseat hdg hkept hkey hA hi0 hg hnx hpt hnum hc0 hc1 using fun j (hj : j ∉ G.corrupt) => hall j (hhon j hj)
  replace hkey := hkey j₀; replace hA := hA j₀; replace hi0 := hi0 j₀
  have hkey := hkey e₀.1; have hA := hA e₀.1; have hi0 := hi0 e₀.1
  set l := (t.signers \ G.corrupt).sort (· ≤ ·) with hl
  set v3 : Party G → Vals := fun j => if j ∈ G.corrupt then 0 else v3Of g (ai j) pool [] with hv3
  set rx : Vals := ∑ j ∈ t.signers, v3 j with hrx
  have hlen : l.length ≤ 2 := by
    have := Task.Ok.keepers_card (S := G.members 0) (key := key) (K := sizeD) hG (hok' key hhome)
    rw [hl, length_sort]
    exact (card_le_card sdiff_subset).trans (this.trans_le (by rw [show G.threshold _ = G.threshold 0 by rw [← hhome], hD.2.2.2.1]))
  obtain ⟨zs, s'', hpw, htag, hrec, hrep, hwv, -, hother, -, hmarks, hpz, -, -, hruns'⟩ := keepers_wait g hH key (g (Ora.a key.rho))
    Dr [] ci ai (fun _ => pool) w' false rx l s' (sort_nodup _ _) (fun j hj => by
      have hj' := (mem_sort _).1 hj
      have hc := (mem_sdiff.1 hj').2
      exact ⟨hci j hc, hseat j hc, hdg j hc, hkept j hc, hkey, hA, hi0, by rw [hDt]; exact (mem_sdiff.1 hj').1,
        hg j hc, hpt j hc, hnx j hc⟩)
    (by omega) (by rw [hside]; nofun)
  have hreach : Witness.Reached g (w', (s'', false)) := ⟨_, path_append g hPall.1 hpw⟩
  have hreach' : Witness.Reached g (w', (s', false)) := ⟨_, hPall.1⟩
  have hsane : w'.Sane Task.plan := More.sane_reached hG hreach'
  have hdt : (firstDg Dr []).task = t := hDt
  have nc (j : Party G) : j ∉ G.corrupt := by rw [hC]; exact notMem_empty j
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
  have okt := hok' key hhome
  have gv : (rx 0).1 = ((2 ^ 41 : ℕ) : Fp) := by
    have one := congrArg Prod.fst (sum_weightIn_deg (g := fun _ => (1 : Twin)) hG ((Task.keepers_old t).trans okt.1) (keepers_card hG okt rfl).2.1
      ⟨fun m => if m = 0 then 1 else 0, fun e => by simp [curve]⟩)
    simp only [smul_eq_mul, mul_one, Prod.fst_sum, Prod.fst_one] at one
    have hX (j) := hc0 j (nc j)
    generalize ((2 ^ 41 : ℕ) : Fp) = X at hX ⊢
    rw [hrx, Finset.sum_apply, Prod.fst_sum, ← one_mul X, ← one, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    simp only [hv3, if_neg (nc j), v3Of, chOf_zero g hH, hdg j (nc j), hDt, hseat j (nc j)]
    rw [gv_zero, ← hX j, additiveShares, if_neg (show Output.noise 0 ≠ .part from nofun)]; rfl
  have H : b.Completed (w', s'') 0 (Correct.picksAt g b.phase) a fun j => (ai j).own.2 := by
    refine ⟨⟨⟨by rw [adg]; exact hdt, _, _, hdt⟩, ⟨j₀, ?_⟩, ⟨hruns j₀ (hhon _ e₀.1), by rw [arid]; rfl, by rw [arid]; exact hno, κ, hκ, rfl⟩,
      by rw [show b.phase.τ = 0 from rfl, img, Chain.app_zero]; exact (add_zero _).symm⟩, by rw [hC]; exact disjoint_empty_right _,
      fun j hj => ?_, fun j hj => ?_, ⟨by simp [b], by show rx = _ + 0; rw [hdt, add_zero], by simp [b]⟩, ?_⟩
    · exact hrep ▸ reports_path (Path.append _ hpN.1 (Path.single g hstep)) _
        (hk.holds.2.1 j₀ (mem_sdiff.2 ⟨by rw [hhome]; exact on0 _, e₀.1⟩))
    · obtain ⟨n, e, he, hes, hed, hel, -, hlog, hfl, hown, ⟨kw, hkw⟩, hds, hsh⟩ := hruns' j ((mem_sort _).2 (mem_sdiff.2 ⟨hdt ▸ hj, nc j⟩))
      obtain ⟨y₄, y₃, y₂, y₁, lg⟩ : ∃ y₄ y₃ y₂ y₁, e.log = [y₄, y₃, y₂, y₁] := match e.log, hel with | [_, _, _, _], _ => ⟨_, _, _, _, rfl⟩
      have pad {d y m} (hd : d ∈ [firstDg Dr [], ⟨Dr.task, {} :: (firstDg Dr []).past⟩, ⟨Dr.task, { sum := rx } :: {} :: (firstDg Dr []).past⟩, e.transcript]) (ht : d.task = Dr.task) (hy : y ∈ e.log) (hm : y.2.sum = m) :
          Correct.Padded s'' j (ai j).own.2 d y m := by
        obtain ⟨v, hv⟩ : ∃ v, s''.fast.pads.lookup d = some v := by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hds d hd)
          exact Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨x, hx, by simp⟩)
        refine ⟨v, hv, hm, ?_⟩
        rw [show v = 0 from hpz _ (Up.lookup_mem hv), Pi.zero_apply, add_zero, ht, ← hsh y hy, hm]
      rw [lg] at hlog hfl
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, flightsOf] at hlog hfl
      have hub : b.coordinator (fun j => (ai j).own.2) = 0 := funext fun x => by
        unfold FastPhase.coordinator; split_ifs
        exacts [sum_eq_zero fun j _ => hpt j (nc j), rfl]
      refine ⟨n, e, kw, he, hkw, hes, hown.trans (Prod.ext (hnum j (nc j)) rfl), hed, y₁, y₂, y₃, y₄, lg,
        pad List.mem_cons_self rfl (by simp [lg]) hlog.2.2.2,
        pad (List.mem_cons_of_mem _ List.mem_cons_self) rfl (by simp [lg]) (hlog.2.2.1.trans (if_neg (nc j)).symm),
        pad (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl (by simp [lg]) hlog.2.1,
        pad (by simp) (by rw [hed]) (by simp [lg]) hlog.1, ?_⟩
      simp only [List.map_cons, List.map_nil, hub, hfl.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2, (lin_sentW (G := G) _ _ _).map_zero,
        (lin_sentGv _ _ _ _ _ _).map_zero, (lin_sentAcc _ _ _ _ _).map_zero]
      rw [sentShut_zero _ j _ [0] rx 0 0 rfl rfl (fun _ _ => rfl) fun τ hτ => by rw [List.mem_singleton.1 hτ]; rfl]
    · obtain ⟨-, hk'⟩ := mem_sdiff.1 hj
      have hne : ∀ i ∈ l, ci j ≠ ci i := fun i hi e => by
        have h1 := hci j (nc j); rw [e, hci i (nc i)] at h1
        have : j = i := by rw [← hseat j (nc j), ← Option.some.inj h1, hseat i (nc i)]
        exact hk' (hdt ▸ this ▸ (mem_sdiff.1 ((mem_sort _).1 hi)).1)
      have hr := hother (ci j) (List.getElem?_eq_some_iff.1 (hci j (nc j))).1 hne
      rw [hci j (nc j)] at hr
      exact ⟨ai j, List.mem_of_getElem? hr, hseat j (nc j), Prod.ext (hnum j (nc j)) rfl, pool, hkept j (nc j)⟩
    · have ha : Admitted t.row ((2 ^ 41 : ℕ) : Fp) 0 := by
        have := Chain.accepts0 (G.params t.committee)
        rwa [Accepts, ZMod.val_zero, Nat.zero_div] at this
      have tot (k) : (secretOf t.parties t.f (fun j => (ai j).own.2) (.noise 0) (1 + k)).1 = hotOf 0 k := by
        obtain ⟨h1, h2, -⟩ := Correct.total_fst hG okt rfl (fun j => (ai j).own.2) (.noise 0) (1 + k)
        rw [h1, sum_congr rfl fun j _ => by rw [hc1 j (nc j)], ← sum_mul, h2, one_mul]
      show ∑ j ∈ range 120 with Admitted (firstDg Dr []).task.row (rx ((b.phase.taken _).idxOf 0)).1 j,
        (secretOf (firstDg Dr []).task.parties (firstDg Dr []).task.f _ (.noise 0) (1 + j)).1 = 1
      rw [tk, hdt, show [0].idxOf 0 = 0 from rfl, gv, sum_congr rfl fun j _ => tot j, sum_eq_single 0]
      · simp [hotOf]
      · intro j _ h; simp [hotOf, Ne.symm h]
      · intro h; exact absurd (mem_filter.2 ⟨by simp, ha⟩) h
  refine ⟨G, g, (w', (s'', false)), b, hG, hreach, ?_⟩
  rw [Correct.fails_eq, show b.phase.τ = 0 from rfl, pk, show g (.a b.phase.key.rho) = (0 : Mat) from rfl, dig]
  dsimp only
  have acc : Correct.Accepted g (b.phase.key.pk 0) b.phase.msg (Correct.assemble (b.phase.key.pk 0) (enc' 14 0)
      ⟨least b.phase.d.task.row 0 (enc' 14 0) 0, take 48 Chain.full, 0⟩ (b.phase.z (Correct.picksAt g b.phase)
        ⟨least b.phase.d.task.row 0 (enc' 14 0) 0, take 48 Chain.full, 0⟩)) :=
    More.accepted_zero _ _ _ _ fun k => by
      show (((∑ j ∈ (firstDg Dr []).task.signers, (0 : Vals) + 0 : Vals) _).1.val : Fq) + Correct.offset _ k + 0 = _
      simp
  rw [Up.fixed_bind, show fixed g _ = _ from acc, PMF.pure_bind, Up.fixed_pure]
  exact congrArg PMF.pure (decide_eq_true ⟨by rw [tk]; simp, a, _, H, not_not.2 ⟨trivial,
    More.public_zero rfl (More.public_plain hC rfl rfl hPl hsane hN3 (fun j => hruns j (hhon j (nc j))) htab adg 0) fun k => by
      rw [Phase.x, show b.phase.d.task = t from hdt, (Correct.total_fst hG okt rfl _ _ _).1]
      exact sum_eq_zero fun j _ => by rw [show b.phase.τ = 0 from rfl, hnx j (nc j)]; exact mul_zero _⟩⟩)
theorem _root_.MoulinHelped.Correct.completesFast : CompletesFast :=
  completes_at duo0_duo (by decide) ⟨0, by decide⟩ (by decide) mk0D_ok duo0_tb_ok rfl
end MoulinHelped.Fast.Witness
