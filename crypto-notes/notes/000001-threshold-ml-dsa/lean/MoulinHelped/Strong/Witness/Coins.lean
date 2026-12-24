import MoulinHelped.Witness.Correct.Fast
/-! # A batch whose first attempt has the nonce 0, the mask 0 and noise from chosen bits -/
section
open Moulin.Proof.Nonce
noncomputable section
namespace MoulinHelped.Witness.More
open MoulinMajority (Vals cut curve)
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common

variable (cb : ℕ → Bool)
def bitW (n : ℕ) : Bool := if n < 247808 then rowBit (n / 11264) else cb (n - 247808)
def signW' (n : ℕ) : Moulin.Fp := if bitW cb n then sqrtLow 1 else -sqrtLow 1
def coinW : Coin := (fun u => ⟨(∑ l ∈ range 46, 2 ^ l * (cb (46 * u + l)).toNat) % 2 ^ 46, Nat.mod_lt _ (by positivity)⟩, fun j => cb (552 + j))
variable {cb}
theorem signW_sq (n : ℕ) : signW' cb n ^ 2 = 1 := by
  unfold signW'; split <;> simp [sq, coin_root_sq]
theorem signW_ne (n : ℕ) : signW' cb n ≠ 0 := fun h => by simpa [h] using signW_sq (cb := cb) n

theorem progSign_zeroW {y : Vals} {v : Dealt} {n : ℕ} (hy : (y n).1 = v false n ^ 2) (hv : v false n = signW' cb n) :
    progSignAt y v n = if bitW cb n then 1 else -1 := by
  unfold progSignAt signsOf
  rw [read_smul]
  show (sqrtLow (y n).1)⁻¹ * v false n = _
  rw [hy, hv, signW_sq, signW']
  split
  · exact inv_mul_cancel₀ coin_root_ne
  · rw [mul_neg, inv_mul_cancel₀ coin_root_ne]

variable {E : ℕ → Moulin.Fp} (hE : ∀ n < 62716 * 4, E n = if bitW cb n then 1 else -1)
include hE

theorem isOne_zeroW {n : ℕ} (hn : n < 62716 * 4) : isOne (E n) = bitW cb n := by
  unfold isOne
  rw [hE n hn]
  cases bitW cb n <;> simp [Prog.neg_one_ne_one']

theorem nonce_zeroW (g : Fin 11264) : (blockOf E 0).nonce g = 0 := by
  have h : ∀ h : Fin 11264, (blockOf E 0).2 h = zeroOm := fun h => by
    have hh := h.2
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have hi := i.2
      show isOne (E (247808 * 0 + 11264 * i + h)) = rowBit i
      rw [isOne_zeroW hE (by omega), bitW, if_pos (by omega), show (247808 * 0 + 11264 * i.val + h.val) / 11264 = i by omega]
    · have hi := i.2
      show isOne (E (247808 * 0 + 11264 * (14 + i) + h)) = rowBit (14 + i)
      rw [isOne_zeroW hE (by omega), bitW, if_pos (by omega),
        show (247808 * 0 + 11264 * (14 + i.val) + h.val) / 11264 = 14 + i by omega]
  unfold Block.nonce
  rw [sum_eq_zero fun x _ => by rw [h x, tv_zero, mul_zero], mul_zero]

theorem coinOf_zeroW (hcb : ∀ j, 552 ≤ j → cb j = false) : coinOf 4 E 0 = coinW cb ∧ gateVal 4 E 0 = 0 ∧ gateVal 4 E 2 = 0 := by
  have hb : ∀ j < 764, bitAt 4 E 0 j = cb j := fun j hj => by
    unfold bitAt
    rw [isOne_zeroW hE (by omega), bitW, if_neg (by omega), show 61952 * 4 + 764 * 0 + j - 247808 = j by omega]
  refine ⟨Prod.ext (funext fun u => Fin.ext ?_) (funext fun j => hb _ (by omega)), ?_, ?_⟩
  · have h : numAt 4 E 0 (46 * u) 46 = ∑ l ∈ range 46, 2 ^ l * (cb (46 * u + l)).toNat :=
      sum_congr rfl fun l hl => by rw [hb _ (by have := mem_range.1 hl; omega)]
    exact congrArg (· % 2 ^ 46) h
  · unfold gateVal numAt
    refine sum_eq_zero fun l hl => ?_
    have := mem_range.1 hl
    rw [show 0 / 2 = 0 from rfl, hb _ (by omega), hcb _ (by omega)]; rfl
  · unfold gateVal numAt bitAt
    refine sum_eq_zero fun l hl => ?_
    have := mem_range.1 hl
    rw [isOne_zeroW hE (by omega), bitW, if_neg (by omega), hcb _ (by omega)]; rfl
omit hE

attribute [local irreducible] batchProgram Block.nonce in
theorem zero_outW (hcb : ∀ j, 552 ≤ j → cb j = false) {r : Row} {y : Vals} {live : ℕ → ℕ} {v : Dealt} (hl : ∀ i, live i < 2 * 4)
    (hy : ∀ n < 62716 * 4, (y n).1 = v false n ^ 2 ∧ v false n = signW' cb n) {out : Outputs Affine}
    (h : ∀ last, (batchProgram r (cell true) (signsOf y) 4 live).Sem v last → ∃ ys P, P ∧ last ys P out) :
    (out.revealed 0).isSome ∧ read v (out.shared (.noise 0) 0) = (coinW cb).gn ∧
      (∀ j, read v (out.shared (.noise 0) (1 + j)) = hotOf 0 j) ∧ ∀ g, read v (out.shared (.nonce 0) g) = 0 := by
  obtain ⟨ys, P, hP, hl⟩ := h _ (Prog.semBatch_of Prog.semCoins' r y 4 live v le_rfl (by norm_num) dvd_rfl hl)
  have hE : ∀ n < 62716 * 4, progSignAt y v n = if bitW cb n then 1 else -1 :=
    fun n hn => progSign_zeroW (hy n hn).1 (hy n hn).2
  obtain ⟨-, htold, hcond, hval⟩ := hl fun n hn => by rw [hE n hn]; split <;> simp
  obtain ⟨hc, hg, -⟩ := coinOf_zeroW hE hcb
  have hgood : goodOf ys 0 = 1 := by rw [(hcond.1 hP).2 0 (by norm_num), hg, if_pos (by norm_num)]
  have hsel : selOf ys 0 = some 0 := by simp [selOf, hgood]
  have ht : toldOf 4 ys 0 := ⟨by norm_num, by rw [hsel]; rfl⟩
  have hz : (zOf 4 ys (progSignAt y v) (.ofNat 8 (0 / 4))).2 (.ofNat 4 0) = (coinW cb, 0) := by
    show (coinOf 4 (progSignAt y v) 0, (((selOf ys 0).elim 0 (gateVal 4 (progSignAt y v)) : ℕ) : Moulin.Fp)) = _
    rw [hc, hsel, Option.elim_some, hg, Nat.cast_zero]
  have hn : (zOf 4 ys (progSignAt y v) (.ofNat 8 (0 / 4))).1.nonce = 0 := funext (nonce_zeroW hE)
  refine ⟨(htold 0).2 ht, ?_, fun j => ?_, fun g => ?_⟩
  · rw [hval hP]; simp only [withSpare, batchFirst, if_pos ht, hz, add_zero]
  · rw [hval hP, add_comm 1 j]; simp only [withSpare, batchFirst, if_pos ht, hz]
  · rw [hval hP]; simp only [withSpare, batchFirst, if_pos ht, hn]
    simp [flat, modP, Moulin.Proof.slice, Moulin.Engine.nth]
end MoulinHelped.Witness.More
end
end
open Common Common.Hop Moulin MoulinHelped.Correct MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open MoulinMajority (Vals cut curve)
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (hon CalmC HalfC numberedC own' L D rid₀ passedAfter enterAll keepB entryAt lq lateAt lateView lrun Dl LHalf batchQ PathN lateHeard runAt)
open MoulinHelped.Witness.More (Plain zeroSign)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

open MoulinHelped.Witness.More (coinW signW' bitW progSign_zeroW)
variable {cb : ℕ → Bool}
attribute [local irreducible] batchProgram Block.nonce in
theorem zero_outGW (hcb : ∀ j, 552 ≤ j → cb j = false) {r : Row} {y : Vals} {live : ℕ → ℕ} {v : Dealt} (hl : ∀ i, live i < 2 * 4)
    (hy : ∀ n < 62716 * 4, (y n).1 = v false n ^ 2 ∧ v false n = signW' cb n) {out : Outputs Affine}
    (h : ∀ last, (batchProgram r (cell true) (signsOf y) 4 live).Sem v last → ∃ ys P, P ∧ last ys P out) :
    (out.revealed 0).isSome ∧ (∀ g, read v (out.shared (.nonce 0) g) = 0) ∧
    (∀ k, read v (out.shared .macKeys k) = below (4 + 1284 * 4) (spareOf (6130 * 4 + 2816) (4 + 1284 * 4) v) k) ∧
    (∀ k, read v (out.shared .part k) = 0) ∧ ∀ k, read v (out.shared .pad k) = 0 := by
  obtain ⟨h1, -, -, h4⟩ := More.zero_outW hcb hl hy h
  obtain ⟨ys, P, hP, hl'⟩ := h _ (Prog.semBatch_of Prog.semCoins' r y 4 live v le_rfl (by norm_num) dvd_rfl hl)
  have hE : ∀ n < 62716 * 4, progSignAt y v n = if bitW cb n then 1 else -1 :=
    fun n hn => progSign_zeroW (hy n hn).1 (hy n hn).2
  obtain ⟨-, -, -, hval⟩ := hl' fun n hn => by rw [hE n hn]; split <;> simp
  refine ⟨h1, h4, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [hval hP]; rfl
  · rw [hval hP]; rfl
  · rw [hval hP]; rfl
attribute [local irreducible] batchProgram in
theorem batch_coins (hcb : ∀ j, 552 ≤ j → cb j = false) (g : Oracles) {S : Finset (Party G)} {key : KeyInfo} {K : Size} {w₀ : World G} {s₀ : State G}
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
        (a.own.2 (.noise 0) 0).1 = (coinW cb).gn ∧ ∀ k, (a.own.2 (.noise 0) (1 + k)).1 = hotOf 0 k) ∧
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
    fun n => if n < (Task.batch S key K : Task G).plan.signs then signW' cb n else 0
  have htot : ∀ n < (Task.batch S key K : Task G).plan.signs,
      Find.totals (.batch S key K) (own' (.batch S key K) T δ) false n = signW' cb n := fun n hn' => by
    rw [hT0 n (by omega), if_pos hn']
  have hb : ¬ Find.Bad (.batch S key K) (Find.totals (.batch S key K) (own' (.batch S key K) T δ)) :=
    not_bad_of _ ht _ (fun n hn' => by rw [htot n hn']; exact More.signW_ne n) fun c hc => by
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
  obtain ⟨htold, hnx0, hg0, hpt0, hpd0⟩ := zero_outGW hcb (r := (Task.batch S key K : Task G).row)
    (fun i => htr ▸ live_lt _ r₂ (by omega) i htk)
    (fun n hn' => ⟨(hsq n (by rw [hsig]; exact hn')).1, htot n (by rw [hsig]; exact hn')⟩) hsem
  obtain ⟨-, hc0, hc1, -⟩ := More.zero_outW hcb (r := (Task.batch S key K : Task G).row)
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
end MoulinHelped.Fast.Witness
