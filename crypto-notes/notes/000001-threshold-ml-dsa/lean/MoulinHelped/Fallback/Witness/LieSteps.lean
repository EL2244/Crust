import MoulinHelped.Fallback.Witness.Batch
import MoulinHelped.Proof.Blame.LateFrame
import MoulinHelped.Proof.Simulation.ShapeLin
/-! The first three rounds of a six-round phase beside the coordinator and one corrupt party. -/
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.Beside
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Check (ceilDiv)
open MoulinHelped.Packed.CoordinatorWitness.Run (walk_afterH le_mul_per)
variable {G : Setup} {g : Oracles}

theorem cat_symbols_modq (F n : ℕ) (Y : Vals) (e : ℕ) :
    cat (ceilDiv 0 (F + 1), ceilDiv n (F + 1)) (codeword F (cut (0, n) Y) e) 0 = codeword F (cut (0, n) Y) e := by
  have h0 : ceilDiv 0 (F + 1) = 0 := by unfold ceilDiv; simp
  have hper := le_mul_per n (F + 1) (Nat.succ_pos F)
  funext i
  have hs1 : (codeword F (cut (0, n) Y) e i).1 = 0 := by
    simp [symbols_eq, curve, groups, cut, Finset.sum_apply, Prod.fst_sum]
  have hs2 : ceilDiv n (F + 1) ≤ i → (codeword F (cut (0, n) Y) e i).2 = 0 := by
    intro hi
    have hle : (F + 1) * ceilDiv n (F + 1) ≤ (F + 1) * i := Nat.mul_le_mul_left _ hi
    simp only [symbols_eq, curve, groups, cut, Finset.sum_apply, Prod.snd_sum, Pi.smul_apply, smul_eq_mul, Prod.snd_mul]
    refine sum_eq_zero fun k _ => ?_
    rw [if_neg (by omega), mul_zero]
  simp only [cat, h0]
  ext
  · dsimp only
    rw [hs1]; simp
  · dsimp only
    split_ifs with h
    · rfl
    · rw [hs2 (by omega)]; rfl
theorem nonce_line (hG : G.Ok) {t : Task G} (ht : t.Ok) (hall : t.parties = univ) (hn : t.receivers = ∅) (hk : t.slots = 0) {T δ r N κ i}
    (hd : after t i (L t T δ r N) = .done κ) : ∃ b : ℕ → OutputShares, ∀ j ∈ hon t, ∀ τ, κ.out j (own' t T δ j) (.nonce τ) = curve t.f b (G.point j) (.nonce τ) := by
  obtain ⟨out, r₃, hκ, hout⟩ := done_ended (planned G hG t ht hk) hn ((member_done hk).1 hd)
  obtain ⟨a, ha⟩ := Find.points_onCurve hG ht hn (agree_ownOf t T (dithOf t δ))
  obtain ⟨b, hb⟩ := lined_entry hout r₃ (o := own' t T δ) ⟨a true, fun j _ => ha true j (by simp [Task.dealtTo, hn, hall])⟩ 0 0
  refine ⟨b, fun j hj τ => ?_⟩
  have hm := congrFun (hb j hj) (.nonce τ)
  simp only [update_of_ne (show Output.nonce τ ≠ Output.pad by simp), update_of_ne (show Output.nonce τ ≠ Output.key by simp),
    Pi.single_zero, Pi.zero_apply, add_zero] at hm
  rw [hκ, hm]
theorem ready_matrix {t : Task G} {S own key D₀ told j p} (h : lq g t S own (fun j => batchQ t key D₀ told j) 2 j = .done (some p)) : p.A = g (.a key.rho) := by
  obtain ⟨F, k, hF, -, -, hk⟩ := batchQ_shape t key D₀ told j
  have h1 := lq_succ_of_fly g t S own _ (lq_zero_of_fly g t S own (fun j => batchQ t key D₀ told j) hF)
  rw [hk] at h1
  rcases e : fit G.point t.parties t.f (lateGot t S own (lq g t S own (fun j => batchQ t key D₀ told j) 0) j) with _ | c
  · have : lq g t S own (fun j => batchQ t key D₀ told j) 1 j = .fail := h1.trans (by simp only [fitted, e, Option.elim]; rfl)
    rw [lq, lateAt, show (lateAt g t S own (fun j => batchQ t key D₀ told j) 1 j).2 = .fail from this] at h
    cases h
  obtain ⟨k₂, e₂, hk₂⟩ := spreadRest_fly t j (2816, 0) c (loadTail t key (D₀.reply 4).word told)
  have h1' : lq g t S own (fun j => batchQ t key D₀ told j) 1 j = .send (listSent t j (2816, 0) c) fun r l => some <$> k₂ r l := by
    refine h1.trans ?_
    rw [fitted_some e]
    show (servedLog g (some <$> (spreadRest t j (2816, 0) 0 c >>= loadTail t key (D₀.reply 4).word told))).2 = _
    rw [e₂]; rfl
  rw [lq_succ_of_fly g t S own _ h1', hk₂] at h
  rcases e' : fit G.point t.parties t.f (lateGot t S own (lq g t S own (fun j => batchQ t key D₀ told j) 1) j) with _ | c'
  · simp only [fitted, e', Option.elim] at h; cases h
  · rw [fitted_some e'] at h; cases h; rfl
theorem waveQ_shape (t : Task G) (j : Party G) (p : ReadyBatch) (ts : List ℕ) (m mu : Bytes) : ∃ f₀ k₀ F k, ∃ h : Vals × Vals → PostCommit G Unit,
    waveQ t j p ts m mu = .send f₀ k₀ ∧ f₀.echo = t.parties ∧ f₀.lists = false ∧ f₀.spread = false ∧ (∀ o, f₀.body o = {}) ∧ (∀ r l, k₀ r l = .send F k) ∧
    F.spread = true ∧ F.lists = true ∧ F.echo = t.parties ∧ (∀ o, F.body o = { toCoordinator := cut (0, 1536 * ts.length) (signW p.A ts o), entry := fun j' => (if j' ∈ t.parties
      then codeword t.f (cut (0, 1536 * ts.length) (signW p.A ts o)) (G.point j') else 0) }) ∧
    ∀ r l, k r l = (fun _ => none) <$> ((fitted t.parties t.f l >>= spreadRest t j (0, 1536 * ts.length) 0) >>= h) :=
  ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
theorem wave_values (hG : G.Ok) (g : Oracles) {t : Task G} (ht : t.Ok) (all : t.parties = univ) (some' : (hon t).Nonempty) (card : t.f + 1 ≤ #t.parties)
    {p : Party G → ReadyBatch} {A₀ : Mat} (hA : ∀ j, (p j).A = A₀) (ts : List ℕ) (msg : Bytes) (mu : Party G → Bytes) {own : Party G → OutputShares} {K : ℕ → OutputShares}
    (line : ∀ j τ, own j (.nonce τ) = curve t.f K (G.point j) (.nonce τ)) : let q₀ := fun j => waveQ t j (p j) ts msg (mu j); let q := lq g t (hon t) own q₀
    ∃ (f₀ F F' : Party G → Outgoing G OutputShares) (k₀ k k' : Party G → Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)) (c₀ : ℕ → Vals),
      LCalmX g t (hon t) own q₀ 2 ∧ ¬ lateSpread (hon t) (q 0) ∧ lateSpread (hon t) (q 1) ∧
      fit G.point t.parties t.f (fun j => ((F j).body (own j)).toCoordinator) = some c₀ ∧
      ∀ j, (q₀ j = .send (f₀ j) (k₀ j) ∧ q 0 j = .send (f₀ j) (k₀ j) ∧ (f₀ j).spread = false ∧ (f₀ j).lists = false ∧ (f₀ j).echo = t.parties ∧ ∀ o, (f₀ j).body o = {}) ∧
        (q 1 j = .send (F j) (k j) ∧ (F j).spread = true ∧ (F j).lists = true ∧ (F j).echo = t.parties) ∧
        q 2 j = .send (F' j) (k' j) ∧ (F' j).spread = false ∧ (F' j).echo = t.parties ∧ ((F' j).body (own j)).entry j = codeword t.f (c₀ 0) (G.point j) := by
  intro q₀ q
  have inj : Set.InjOn G.point (t.parties : Set (Party G)) := (point_injOn hG t.committee).mono (coe_subset.2 ht.1)
  have le : ∀ a ∈ t.parties, G.point a ≤ 128 := fun a _ => (point_le hG a).2
  have mem (j) : j ∈ t.parties := all ▸ mem_univ j
  choose f₀ k₀ F k h e₀ ec ls sp₀ b₀ e₁ sp lsF ecF bd hk using fun j => waveQ_shape t j (p j) ts msg (mu j)
  let n : ℕ × ℕ := (0, 1536 * ts.length)
  let Y (e : ℕ) : Vals := signW A₀ ts (K e)
  have lin (j) : signW (p j).A ts (own j) = curve t.f Y (G.point j) := by
    rw [hA, show signW A₀ ts (own j) = signW A₀ ts (curve t.f K (G.point j)) by simp only [signW, line]]
    exact map_curve ⟨⟨signW A₀ ts, (lin_signW A₀ ts).1⟩, (lin_signW A₀ ts).2⟩ t.f K _
  have h0 (j) : q 0 j = .send (f₀ j) (k₀ j) := lq_zero_of_fly g _ _ _ _ (e₀ j)
  have s0 : ¬ lateSpread (hon t) (q 0) := by rintro ⟨j, -, f, k, e, s⟩; cases (h0 j).symm.trans e; rw [sp₀] at s; cases s
  have h1 (j) : q 1 j = .send (F j) (k j) := (lq_succ_of_fly g _ _ _ _ (h0 j)).trans (by rw [e₁]; rfl)
  obtain ⟨i, hi⟩ := some'
  have s1 : lateSpread (hon t) (q 1) := ⟨i, hi, _, _, h1 i, sp i⟩
  have tl (j) : ((F j).body (own j)).toCoordinator = curve t.f (fun e => cut n (Y e)) (G.point j) := by
    rw [bd, lin]; exact map_curve (cutL n) _ Y _
  obtain ⟨c₀, hc₀⟩ := fit_of_curve (s := t.parties) fun j _ => tl j
  have z₀ : c₀ 0 = cut n (Y 0) := fit_unique inj le card hc₀ (fun j _ => tl j) 0 (Nat.zero_le _)
  have got (j l) : lateGot t (hon t) own (q 1) j l = codeword t.f (cut n (curve t.f Y (G.point l))) (G.point j) := by
    simp only [lateGot, if_pos s1, lateView, honest, formReply, decide_eq_true s1, if_true, h1 l, bd l, lin l, n]
  choose c hc using fun j => fit_of_curve (s := t.parties) fun l _ => (got j l).trans (symbols_curve ..)
  choose k₂ e₂ hk₂ using fun j => spreadRest_fly t j n (c j) (h j)
  have h2 (j) : q 2 j = .send (listSent t j n (c j)) fun r l => (fun _ => none) <$> k₂ j r l := by
    refine (lq_succ_of_fly g _ _ _ _ (h1 j)).trans ?_
    rw [hk j, fitted_some (hc j)]
    show (servedLog g ((fun _ => none) <$> (spreadRest t j n 0 (c j) >>= h j))).2 = _
    rw [e₂]; rfl
  have ent (j) : ((listSent t j n (c j)).body (own j)).entry j = codeword t.f (c₀ 0) (G.point j) := by
    simp only [listSent, mem j, if_true, spread_own inj le (hc j) subset_rfl card _ Y _ fun l _ => got j l, z₀]; exact cat_symbols_modq _ _ _ _
  have two {n} (u : n < 2) : n = 0 ∨ n = 1 := by omega
  refine ⟨f₀, F, _, k₀, k, _, c₀, ⟨fun n u j _ => ?_, fun n u a _ b _ fa ka fb kb ea eb => ?_, fun n u a _ f' k' e b _ => ?_, fun n u j _ x k' e => ?_⟩,
    s0, s1, hc₀, fun j => ⟨⟨e₀ j, h0 j, sp₀ j, ls j, ec j, b₀ j⟩, ⟨h1 j, sp j, lsF j, ecF j⟩, h2 j, rfl, rfl, ent j⟩⟩
  · rcases two u with rfl | rfl
    exacts [⟨_, _, h0 j, ec j ▸ hon_union t, iff_of_false (by simp [sp₀]) s0⟩, ⟨_, _, h1 j, ecF j ▸ hon_union t, iff_of_true (sp j) s1⟩]
  · rcases two u with rfl | rfl
    · cases (h0 a).symm.trans ea; cases (h0 b).symm.trans eb; exact (ec a).trans (ec b).symm
    · cases (h1 a).symm.trans ea; cases (h1 b).symm.trans eb; exact (ecF a).trans (ecF b).symm
  · rcases two u with rfl | rfl
    · cases (h0 a).symm.trans e
      show _ = lateGot t (hon t) own (q 0) b a
      simp only [lateGot, if_neg s0, lateView, honest, formReply, h0 a, b₀]
      split_ifs <;> rfl
    · cases (h1 a).symm.trans e; rw [bd, got, ← lin]; exact if_pos (mem b)
  · rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · cases (h0 j).symm.trans e
    · cases (h1 j).symm.trans e
    · cases (h2 j).symm.trans e

variable (t : Task G) (own : Party G → OutputShares) (no : Party G → ℕ) (D₀ : Transcript G) (xs : List (Move G)) (A : ℕ → CorruptReply G) (e : ℕ)
theorem gather_opens (hA : (A (e + 1)).mute = ∅) (hD : D₀.task = t) {p : Party G → ReadyBatch} {c : Party G → ℕ} (inj : Set.InjOn c (hon t)) (τ : ℕ) (msg : Bytes)
    (w₀ : World G) (s : State G) (met : s.attemptsSpent + G.n ≤ G.maxAttempts) (img : ∀ j ∈ hon t, (p j).image τ ≠ none)
    (runs : ∀ j ∈ hon t, ∃ a ∈ s.runs[c j]?, a.party = j ∧ a.transcript = D₀ ∧ a.own = (no j, own j) ∧ a.result = some (some (p j))) (v : View G) (m : CoordRuns G)
    {f : Party G → Outgoing G OutputShares} {k : Party G → Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} (hq : ∀ j, waveQ t j (p j) [τ] msg (muAt g (p j) msg) = .send (f j) (k j)) (bd : ∀ j o, (f j).body o = {}) :
    ∃ w at' m' s', Goes g (listed xs A) (gather t v true fun j => move (.online (.sign (c j) [τ] msg))) m ((e + 1 : ℕ), (w₀, s))
      (A (e + 1), w, at') m' ((e + 2 : ℕ), (w₀, s')) ∧ (∀ j ∈ G.corrupt, w j = (A (e + 1)).said j) ∧ (∀ j ∈ hon t, w j = .sent {} ∧ (at' j).2 = More.slot t s.runs.length j) ∧
      s'.reports = s.reports ∧ (∀ x, (∀ j ∈ hon t, x ≠ c j) → x < s.runs.length → s'.runs[x]? = s.runs[x]?) ∧
      LHalf g t (hon t) own no (waveDg D₀ [τ] msg) (fun j => waveQ t j (p j) [τ] msg (muAt g (p j) msg)) (More.slot t s.runs.length) 0 ∅ s' := by
  subst hD
  obtain ⟨w, a, m', ⟨w', s'⟩, hg, hC, hQ, -, rfl, ⟨h2, h3⟩, -, -, -, h5⟩ := Goes.gather2 (g := g) xs A e hA D₀.task v true
    (fun j => move (.online (.sign (c j) [τ] msg)))
    (fun i z => z.1 = w₀ ∧ (z.2.reports = s.reports ∧ ∀ x, (∀ j ∈ hon D₀.task, x ≠ c j) → x < s.runs.length → z.2.runs[x]? = s.runs[x]?) ∧
      z.2.attemptsSpent ≤ s.attemptsSpent + i ∧ (∀ j ∈ hon D₀.task, i ≤ j.val → z.2.runs[c j]? = s.runs[c j]?) ∧
      z.2.runs.length = s.runs.length + #(More.below D₀.task i) ∧ ∀ j ∈ More.below D₀.task i,
        z.2.runs[More.slot D₀.task s.runs.length j]? = some (settleRun ⟨j, waveDg D₀ [τ] msg, (no j, own j), [], none, none⟩ (.send (f j) (k j))) ∧
        (j, waveDg D₀ [τ] msg, (0 : Party G → Vals)) ∈ z.2.tags)
    (fun j y n => y = .sent {} ∧ n.2 = More.slot D₀.task s.runs.length j)
    (fun j hj ⟨w, s'⟩ ⟨h1, hrep, hmet, hold', len, had⟩ => by
      obtain ⟨x, hx, x1, x2, x3, x4⟩ := runs j hj
      have hx' : s'.runs[c j]? = some x := (hold' j hj le_rfl).trans hx
      have hts : [τ] ≠ [] ∧ [τ].Pairwise (· < ·) ∧ (∀ τ' ∈ [τ], (p j).image τ' ≠ none) ∧
          s'.attemptsSpent + (if x.transcript.task.IsSpender x.party then [τ].length else 0) ≤ G.maxAttempts := ⟨by simp, by simp, by simpa using img j hj, by
        have : j.val < G.n := j.2
        dsimp only at hmet; split_ifs <;> simp <;> omega⟩
      obtain ⟨y, s₂, hfix, ln, tg, -, -, rp, -, tag, mt, oth, new⟩ := wave_step g s' (c j) x hx' (p j) x4 [τ] msg hts
      have sy := wave_says s' (c j) x hx' (p j) x4 [τ] msg hts hfix (f := f j) (k := k j) (by rw [x1, x2]; exact hq j)
      have lt (i) (hi : i ∈ hon D₀.task) : c i < s.runs.length := let ⟨_, u, _⟩ := runs i hi; (List.getElem?_eq_some_iff.1 u).1
      dsimp only at len hmet
      refine ⟨y, (w, s₂), fun m σ => Goes.move _ m σ (walk_afterH g _ w s' s₂ y hfix), ⟨by rw [sy, bd], len⟩, h1,
        ⟨rp.trans hrep.1, fun x u v => (oth x (u j hj) (by omega)).trans (hrep.2 x u v)⟩, ?_, fun i hi u => ?_, ?_, fun i hi => ?_⟩
      · dsimp only; rw [mt]; split_ifs <;> simp <;> omega
      · exact (oth _ (fun e => by have := inj hi hj e; subst this; omega) (by have := lt i hi; omega)).trans (hold' i hi (by omega))
      · dsimp only; rw [below_in _ hj, card_insert_of_notMem (not_below _ j), ln, len, add_assoc]
      · rcases mem_insert.1 (below_in D₀.task hj ▸ hi) with rfl | hi
        · refine ⟨?_, ?_⟩
          · rw [More.slot, ← len, new, waveRun, x1, x2, x3, hq]; rfl
          · have := tag (by rw [x1, x2]; exact (mem_sdiff.1 hj).1)
            rwa [x1, x2] at this
        · have l3 : s.runs.length ≤ More.slot D₀.task s.runs.length i := Nat.le_add_right ..
          exact ⟨(oth _ (by have := lt j hj; omega) (List.getElem?_eq_some_iff.1 (had i hi).1).1).trans (had i hi).1, tg _ (had i hi).2⟩)
    (fun j hj z ⟨a, b, c, d, e, f⟩ => ⟨a, b, by omega, fun i hi u => d i hi (by omega), by rwa [below_out _ hj], by rwa [below_out _ hj]⟩) m (w₀, s)
    ⟨rfl, ⟨rfl, fun _ _ _ => rfl⟩, le_rfl, fun _ _ _ => rfl, by simp [below_zero], by simp [below_zero]⟩
  rw [below_all] at h5
  have q0 (j) : lateAt g D₀.task (hon D₀.task) own (fun j => waveQ D₀.task j (p j) [τ] msg (muAt g (p j) msg)) 0 j = ([], .send (f j) (k j)) := by
    simp only [lateAt, hq j]; rfl
  refine ⟨w, a, m', s', hg, hC, hQ, h2, h3, fun j hj => ?_, fun i hi m hm f' k' hf _ => ?_, fun i _ m hm key sh u => ?_, fun i _ m hm key u => ?_⟩
  · rw [if_neg (notMem_empty j), (h5 j hj).1, lrun, lq, q0]
  all_goals obtain rfl : m = 0 := by simpa using hm
  · rw [lq, q0] at hf; cases hf; rw [bd]; exact (h5 i hi).2
  all_goals rw [q0] at u; cases u
variable (q₀ : Party G → PostCommit G (Option ReadyBatch))
theorem gather_sends (hA : (A (e + 1)).mute = ∅) {d : Party G → ℕ} (hdi : Set.InjOn d (hon t)) {N n : ℕ} (hn : n < N)
    (hcalm : LCalmX g t (hon t) own q₀ N) {s : State G} (hs : LHalf g t (hon t) own no D₀ q₀ d n ∅ s) {v : View G}
    (hv : v = lateView t (hon t) own (lq g t (hon t) own q₀ n)) {c : Party G → ℕ} (hc : ∀ j ∈ hon t, c j = d j) (w₀ : World G) (m : CoordRuns G)
    {f : Party G → Outgoing G OutputShares} {k : Party G → Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} (hq : ∀ j, lq g t (hon t) own q₀ (n + 1) j = .send (f j) (k j)) :
    ∃ w at' m' s', Goes g (listed xs A) (gather t v false fun j => move (.online (.next (c j) v.broadcast (v.priv j)))) m
      ((e + 1 : ℕ), (w₀, s)) (A (e + 1), w, at') m' ((e + 2 : ℕ), (w₀, s')) ∧ LHalf g t (hon t) own no D₀ q₀ d (n + 1) ∅ s' ∧
      (∀ j ∈ G.corrupt, w j = (A (e + 1)).said j) ∧ (∀ j ∈ hon t, w j = .sent ((f j).body (own j))) ∧ s.reports ⊆ s'.reports ∧
      s.Spares (fun x => ∀ j ∈ hon t, x ≠ d j) s' := by
  subst hv
  obtain ⟨w, a, m', ⟨w₁, s₁⟩, hg, hC, hQ, -, rfl, hz2, hz3⟩ := Goes.gather2 (g := g) xs A e hA t _ false
    (fun j => move (.online (.next (c j) (lateView t (hon t) own (lq g t (hon t) own q₀ n)).broadcast ((lateView t (hon t) own (lq g t (hon t) own q₀ n)).priv j))))
    (fun k z => z.1 = w₀ ∧ LHalf g t (hon t) own no D₀ q₀ d n (More.below t k) z.2 ∧ s.reports ⊆ z.2.reports ∧ s.Spares (fun x => ∀ j ∈ hon t, x ≠ d j) z.2)
    (fun j y _ => y = .sent ((f j).body (own j)))
    (fun j hj z ⟨h1, h2, h3, h4⟩ => by
      obtain ⟨said, s', hfix, hs'⟩ := late_halfX g t (hon t) own no D₀ q₀ d hdi hn hcalm h2 hj (not_below t j)
      have sp := spares_answer_mem _ z.2 (said, s') (by rw [hfix]; exact (PMF.mem_support_pure_iff _ _).2 rfl)
      have e := hfix
      have hc' := h2.runs j hj; rw [if_neg (not_below t j)] at hc'
      obtain ⟨f₁, k₁, hf, -, -⟩ := hcalm.fly n hn j hj
      rw [late_one g z.2 (d j) _ hc' _ _ (late_takeX g t (hon t) own no D₀ q₀ hn hcalm d h2 hj hf), ← lq_succ_of_fly g t _ own q₀ hf] at e
      have lt := (List.getElem?_eq_some_iff.1 hc').1
      have lk := (logged_keeps (lateHeard (lrun g t (hon t) own no D₀ q₀ n j) (lateView t (hon t) own (lq g t (hon t) own q₀ n)).broadcast)
        (servedLog g (k₁ (lateView t (hon t) own (lq g t (hon t) own q₀ n)).broadcast (lateGot t (hon t) own (lq g t (hon t) own q₀ n) j))).1
        { z.2 with runs := z.2.runs.set (d j) (lateHeard (lrun g t (hon t) own no D₀ q₀ n j) (lateView t (hon t) own (lq g t (hon t) own q₀ n)).broadcast) }).2
      rw [hq, late_fly g _ (d j) _ ((congrArg (·[d j]?) (logged_runs ..).1).trans (List.getElem?_set_self lt)) (f j) (k j)] at e
      have fin : z.2.reports ⊆ s'.reports ∧ said = .sent ((f j).body (own j)) := by
        cases pure_inj e
        exact ⟨lk, congrArg (fun o : ℕ × OutputShares => Response.sent ((f j).body o.2)) (lrun_own g t (hon t) own no D₀ q₀ hf)⟩
      refine ⟨said, (z.1, s'), fun m σ => Goes.move _ m σ ?_, fin.2, h1, by rwa [below_in t hj], fun _ u => fin.1 (h3 u), h4.trans (sp.mono fun x _ u => u j hj)⟩
      rw [hc j hj]
      exact walk_afterH g _ z.1 z.2 s' said hfix)
    (fun j hj z ⟨h1, h2, h3⟩ => ⟨h1, by rwa [below_out t hj], h3⟩) m (w₀, s) ⟨rfl, by rwa [below_zero], fun _ => id, .refl _ _⟩
  rw [below_all] at hz2
  exact ⟨w, a, m', s₁, hg, LHalf.nextC g t _ own no D₀ q₀ hz2, hC, hQ, hz3⟩
end MoulinHelped.Witness.Beside
