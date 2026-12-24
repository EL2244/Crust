import MoulinHelped.Witness.Correct.FullReady
import MoulinHelped.Witness.Correct.Top
import MoulinHelped.Witness.Spec.FullChallenge
open _root_.Common Common.Hop Shared.Gauss Moulin Moulin.Engine Moulin.Proof MoulinMajority MoulinMajority.Check MoulinHelped.Correct
noncomputable section
namespace MoulinHelped.Witness.More
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each)

def fineTable : Oracles := fun | .h _ => Live.fineOut | .a _ => 0 | .tie .. => 0
theorem fine_h (y) : fineTable (.h y) = Live.fineOut := rfl
theorem first_fine : first (fun _ => Live.fineBall) = some 0 := by
  have fil : Proof.Filter Live.fineBall := by
    rw [Proof.Filter, sides, sum_filter, Fin.sum_univ_def, Live.times_eq, Live.fine_energy]; norm_num
  simp [first, List.finRange_succ, fil]
section
attribute [local irreducible] least sampleInBall first points each
variable {G : Setup} {g : Oracles} (t : Task G)
theorem steer_fine (hH : ∀ y, g (Box.Ora.h y) = Live.fineOut) (r : Row) (A : Mat) (mu : Bytes) (wt : Digits) :
    Hop.eval g (pickOffset r hash A mu wt) = some ⟨least r A wt 0, take 48 Live.fineOut, Live.fineBall⟩ := by
  have a : Hop.eval g (each 16 fun j => take 48 <$> hash (points r A mu wt j)) = fun _ => take 48 Live.fineOut := by
    rw [eval_each]; funext j; rw [eval_map]; exact congrArg (take 48) (hH _)
  have b : Hop.eval g (each 16 fun _ => sampleInBall <$> hash (take 48 Live.fineOut)) = fun _ => Live.fineBall := by
    rw [eval_each]; funext j; rw [eval_map]; exact (congrArg sampleInBall (hH _)).trans Live.fine_ball
  rw [pickOffset, eval_bind, a, eval_bind, b, eval_pure, first_fine]; rfl

attribute [local irreducible] pickOffset
theorem chalW_fine (hH : ∀ y, g (Box.Ora.h y) = Live.fineOut) (p : ReadyBatch) (mu : Bytes) (c : ℕ → Vals) :
    chalW g t p [0] mu c 0 = some Live.fineBall := by
  unfold chalW pickW Ask.at Ask.code
  rw [eval_map, eval_each]
  simp only [show (0 : ℕ) < 32 by norm_num, dif_pos, List.idxOf?_cons, beq_self_eq_true, if_true, Option.map_some,
    Option.elim, steer_fine hH]

theorem liveW_fine (hH : ∀ y, g (Box.Ora.h y) = Live.fineOut) (p : ReadyBatch) (mu : Bytes) (c : ℕ → Vals) :
    liveW g t p [0] mu c = [0] := by
  have h : (pickW g t p [0] mu c 0).map (·.c) = some Live.fineBall := chalW_fine t hH p mu c
  unfold liveW
  rw [List.filter_cons_of_pos (by rw [h]; simp), List.filter_nil]

end
variable {G : Setup}
def read4 : List Output := [.cross 0, .nonce 0, .noise 0, .key]
theorem lin_keep {L : OutputShares → Vals} (hL : Lin L) (reads : ∀ o o' : OutputShares, (∀ x ∈ read4, o x = o' x) → L o = L o') {o : OutputShares} {K : ℕ → OutputShares}
    {f e : ℕ} (h : ∀ x ∈ read4, o x = curve f (K · x) e) : L o = curve f (fun m => L (K m)) e :=
  (reads o (curve f K e) fun x hx => (h x hx).trans (by simp [curve, Finset.sum_apply])).trans (map_curve (hL.mk' L) f K e)
theorem gvPoints_at (t : Task G) {d : ℕ → Fp} {c : ℕ → Option Chal} {x} (h : c 0 = some x) (o : OutputShares) :
    gvPoints t d c [0] o = gvPoints t d (fun _ => some x) [0] o := by
  refine congrArg ofP (funext fun k => ?_)
  rw [byTry_one, byTry_one, h]
theorem gv_reads (t : Task G) (d : ℕ → Fp) (o o' : OutputShares) (h : ∀ x ∈ read4, o x = o' x) :
    gvPoints t d (fun _ => some Live.fineBall) [0] o = gvPoints t d (fun _ => some Live.fineBall) [0] o' := by
  refine congrArg ofP (funext fun k => ?_)
  rw [byTry_one, byTry_one, testShare, testShare, h (.cross 0) (by simp [read4]), h (.nonce 0) (by simp [read4]), h (.noise 0) (by simp [read4]),
    h .key (by simp [read4])]
theorem cut_line (n : ℕ × ℕ) (f : ℕ) (c : ℕ → Vals) (e : ℕ) : MoulinMajority.cut n (curve f c e) = curve f (fun k => MoulinMajority.cut n (c k)) e := by
  funext i
  simp only [MoulinMajority.cut, curve, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_mul, Prod.snd_mul] <;> split_ifs <;> simp
def withKey (K : OutputShares) (y : Vals) : OutputShares := fun | .key => y | x => K x
theorem gv_at (t : Task G) (d : ℕ → Fp) (K : OutputShares) {y : Vals} (hu : ∀ k, (K (.cross 0) k).1 = 0) (hn : ∀ k, (K (.nonce 0) k).1 = 0) (hy : y = 0) :
    (gvPoints t d (fun _ => some Live.fineBall) [0] (withKey K y) 0).1 = (K (.noise 0) 0).1 := by
  have s (b k) : slot (fun _ => (0 : Fp)) b k = 0 := by simp [slot, ntt]
  simp only [gvPoints, ofP, byTry_one, Nat.zero_div, if_true, testShare, withKey, hy, hu, hn, s, mul_zero, sum_const_zero, add_zero, zero_add, Pi.zero_apply, Prod.fst_zero]
def zPoints (o : OutputShares) : Vals := ofQ (byAttempt [0] 1280 fun τ => nth (signZ (fun _ => some Live.fineBall) o τ))
theorem z_reads (o o' : OutputShares) (h : ∀ x ∈ read4, o x = o' x) : zPoints o = zPoints o' := by
  refine congrArg ofQ (funext fun k => ?_)
  rw [byTry_one, byTry_one]
  unfold signZ
  rw [h (.nonce 0) (by simp [read4]), h .key (by simp [read4])]
theorem lin_zPoints : Lin zPoints := .ofQ fun k => Half.byTry _ _ (f := fun o τ => nth (signZ (fun _ => some Live.fineBall) o τ))
  (fun τ k => Half.nth (f := fun o => signZ (fun _ => some Live.fineBall) o τ)
    (fun _ => .add (.snd _ _) (Half.ringMul _ (fun _ => .snd _ _) _ _)) k) k
theorem z_at (K : OutputShares) (hn : ∀ k, (K (.nonce 0) k).2 = 0) (hk : K .key = 0) : zPoints K = 0 := ofQ_byTry_zero fun τ hτ => by
  obtain rfl := List.mem_singleton.1 hτ
  have : signZ (fun _ => some Live.fineBall) K 0 = 0 := funext fun k => by
    simp only [signZ, hn, hk, Pi.zero_apply, Prod.snd_zero, zero_add]; exact congrFun (Chain.scale_right _) k
  rw [this, nth_zero']

section
variable {g : Oracles} (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (p : Party G → ReadyBatch) (mu : Party G → Bytes) (m : Bytes)
theorem wave_fits_fine (hH : ∀ y, g (Box.Ora.h y) = Live.fineOut) (hS : t.parties ⊆ S) (hinj : Set.InjOn G.point t.parties)
    (h128 : ∀ a ∈ t.parties, G.point a ≤ 128) (hf : t.f + 1 ≤ #t.parties) {A : Mat} (hA : ∀ j, (p j).A = A) {X C : ℕ → Vals}
    (hX : ∀ j ∈ t.parties, own j (.nonce 0) = curve t.f X (G.point j)) (hC : ∀ j ∈ t.parties, own j (.noise 0) = curve t.f C (G.point j))
    {d : ℕ → Fp} (hd : ∀ j, (p j).maskedKey = d) {V : ℕ → Vals}
    (hV : ∀ j ∈ t.parties, gvPoints t d (fun _ => some Live.fineBall) [0] (own j) = curve t.f V (G.point j))
    (hV0 : (V 0 0).1 = ((2 ^ 41 : ℕ) : Fp)) (hhot : ∀ j, (C 0 (1 + j)).1 = hotOf 0 j)
    (q₀ : Party G → PostCommit G (Option ReadyBatch)) (hq : ∀ j, q₀ j = waveQ t j (p j) [0] m (mu j)) (j : Party G) :
    ∃ c1 c2 c3 c4 : ℕ → Vals, fit G.point t.parties t.f (heardAtW g t S own q₀ 1 j).2 = some c1 ∧
      fit G.point t.parties t.f (heardAtW g t S own q₀ 2 j).2 = some c2 ∧ liveW g t (p j) [0] (mu j) c2 ≠ [] ∧
      fit G.point t.parties t.f (heardAtW g t S own q₀ 3 j).2 = some c3 ∧
      fit G.point t.parties t.f (heardAtW g t S own q₀ 4 j).2 = some c4 ∧ takenW g t (p j) [0] (mu j) c2 c4 ≠ [] := by
  have hw : ∀ n i, lqW g t S own q₀ n i =
      (walkLogW g (waveQ t i (p i) [0] m (mu i)) ((List.range n).map fun k => heardAtW g t S own q₀ k i)).2 :=
    fun n i => by rw [lqW_walk, hq]
  have hlive : ∀ i c, liveW g t (p i) [0] (mu i) c ≠ [] := fun i c => by rw [liveW_fine t hH]; simp
  have hW : ∀ i ∈ t.parties, signW A [0] (own i) = curve t.f (fun k => signW A [0] (Pi.single (.nonce 0) (X k))) (G.point i) :=
    fun i hi => lin_on_curve (lin_signW A [0]) (.nonce 0) (signW_reads A) (hX i hi)
  generalize (fun k => signW A [0] (Pi.single (.nonce 0) (X k))) = W at hW
  have e1 : ∀ j, ∀ i ∈ t.parties, (heardAtW g t S own q₀ 1 j).2 i =
      codeword t.f (MoulinMajority.cut (0, 1536 * 1) (curve t.f W (G.point i))) (G.point j) := fun j i hi => by
    obtain ⟨f, k, hfk, hs, hb⟩ := wave_sends_two g t i (p i) [0] m (mu i) (heardAtW g t S own q₀ 0 i)
    rw [heardW_spread g t S own q₀ (hS hi) ((hw 1 i).trans hfk) hs j, hb, hA, hW i hi]; rfl
  have f1 : ∀ j, ∃ c, fit G.point t.parties t.f (heardAtW g t S own q₀ 1 j).2 = some c := fun j =>
    fit_of_curve fun i hi => by rw [e1 j i hi, symbols_curve]
  choose c1 h1 using f1
  have v1 : ∀ j, c1 j 0 = codeword t.f (MoulinMajority.cut (0, 1536 * 1) (W 0)) (G.point j) := fun j =>
    spread_own hinj h128 (h1 j) subset_rfl hf _ W _ (e1 j)
  have e2 : ∀ j, ∀ i ∈ t.parties, (heardAtW g t S own q₀ 2 j).2 i =
      cat (ceilDiv 0 (t.f + 1), ceilDiv (1536 * 1) (t.f + 1)) (c1 i 0) 0 := fun j i hi =>
    heardW_list g t S own q₀ (E := fun i => cat (ceilDiv 0 (t.f + 1), ceilDiv (1536 * 1) (t.f + 1)) (c1 i 0) 0) (fun i => by
      obtain ⟨f, k, hfk, hs, hb⟩ := wave_sends_three g t i (p i) [0] m (mu i) (heardAtW g t S own q₀ 0 i) _ (h1 i)
      exact ⟨f, k, (hw 2 i).trans hfk, hs, hb _⟩) j hi
  have f2 : ∀ j, ∃ c, fit G.point t.parties t.f (heardAtW g t S own q₀ 2 j).2 = some c := fun j =>
    fit_of_curve (c := fun k => cat (ceilDiv 0 (t.f + 1), ceilDiv (1536 * 1) (t.f + 1)) (groups t.f (MoulinMajority.cut (0, 1536 * 1) (W 0)) k)
      ((fun _ => (0 : Vals)) k)) fun i hi => by rw [e2 j i hi, v1, ← cat_curve, ← symbols_eq, curve_zero_vals]
  choose c2 h2 using f2
  have e3 : ∀ j, ∀ i ∈ t.parties, (heardAtW g t S own q₀ 3 j).2 i =
      curve t.f V (G.point i) := fun j i hi => by
    rw [← hV i hi]
    refine heardW_list g t S own q₀ (E := fun i => gvPoints t d (fun _ => some Live.fineBall) [0] (own i)) (fun i => ?_) j hi
    obtain ⟨f, k, hfk, hs, hb⟩ := wave_sends_four g t i (p i) [0] m (mu i) (heardAtW g t S own q₀ 0 i) _ _ (h1 i) (h2 i)
      (hlive i _)
    refine ⟨f, k, (hw 3 i).trans hfk, hs, fun j => ?_⟩
    rw [hb, liveW_fine t hH, hd, gvPoints_at t (chalW_fine t hH _ _ _)]
  have f3 : ∀ j, ∃ c, fit G.point t.parties t.f (heardAtW g t S own q₀ 3 j).2 = some c := fun j => fit_of_curve (e3 j)
  choose c3 h3 using f3
  have v3 : ∀ j, c3 j 0 = V 0 := fun j =>
    fit_unique hinj h128 hf (h3 j) (e3 j) 0 (Nat.zero_le _)
  generalize V 0 = V at v3 hV0
  have e4 : ∀ i ∈ t.parties, (heardAtW g t S own q₀ 4 j).2 i =
      curve t.f (fun k => accPoints t [0] (gvOf [0] V) (Pi.single (.noise 0) (C k))) (G.point i) := fun i hi => by
    rw [← lin_on_curve (lin_accPoints t [0] (gvOf [0] V)) (.noise 0) (accPoints_reads t _) (hC i hi)]
    refine heardW_list g t S own q₀ (E := fun i => accPoints t [0] (gvOf [0] V) (own i)) (fun i => ?_) j hi
    obtain ⟨f, k, hfk, hs, hb⟩ := wave_sends_five g t i (p i) [0] m (mu i) (heardAtW g t S own q₀ 0 i) _ _ _ (h1 i) (h2 i)
      (hlive i _) (h3 i)
    refine ⟨f, k, (hw 4 i).trans hfk, hs, fun j => ?_⟩
    rw [hb, liveW_fine t hH, v3]
  obtain ⟨c4, h4⟩ := fit_of_curve e4
  have v4 : (c4 0 0).1 = 1 := by
    rw [fit_unique hinj h128 hf h4 e4 0 (Nat.zero_le _)]; exact acc_one t V (C 0) hV0 hhot
  refine ⟨c1 j, c2 j, c3 j, c4, h1 j, h2 j, hlive j _, h3 j, h4, ?_⟩
  unfold takenW
  rw [liveW_fine t hH, List.filter_cons_of_pos (by simpa using v4)]
  exact List.cons_ne_nil _ _

end
variable (g : Oracles) in
theorem wave_sent_fine (hH : ∀ y, g (Box.Ora.h y) = Live.fineOut) (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch)
    (D₀ : Transcript (trio 1)) (m : Bytes) (hold : D₀.task.parties = univ) (hA : ∀ j, (p j).A = 0)
    (hnx : ∀ j k, ((own j).2 (.nonce 0) k).2 = 0) (hgo : ∀ j, WaveGo g own p D₀ [0] m j)
    (w : World (trio 1)) (s : State (trio 1)) (b : Bool) (base : ℕ)
    (hruns : ∀ j : Party (trio 1), ∃ a, a.party = j ∧ a.transcript = D₀ ∧ a.own = own j ∧
      s.runs[base + j.val]? = some (waveRun a (p j) [0] m (muAt g (p j) m)))
    (htags : ∀ j : Party (trio 1), (j, waveDg D₀ [0] m, (0 : Party (trio 1) → Vals)) ∈ s.tags) :
    ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ KeepsW s s' ∧
      ∃ lb cb, fit (trio 1).point D₀.task.parties D₀.task.f lb = some cb ∧ (cb 0 0).1 = 1 ∧ ∀ j, ∃ a ∈ s'.runs, a.party = j ∧ a.own = own j ∧
        a.wait.isSome ∧ a.transcript.task = D₀.task ∧ a.transcript.past.drop 5 = (waveDg D₀ [0] m).past ∧ ∃ b₁ b₂ b₃ b₄ b₅ b₆,
          a.log.map (·.2) = [b₆, b₅, b₄, b₃, b₂, b₁] ∧ b₂.toCoordinator = 0 ∧ b₅.entry j = lb j ∧ b₆.toCoordinator = zPoints (own j).2 := by
  have hnf := wave_nofail_of g own p D₀ [0] m hgo
  have hq : ∀ j, EveryL (Calm1L D₀.task) AnyAsk (waveQ₀ g p D₀ [0] m j) := fun j => (waveQ_facts D₀.task j (p j) [0] m _).1
  have hk : ∀ j, Kinds (waveKinds D₀.task) (waveQ₀ g p D₀ [0] m j) := fun j => (waveQ_facts D₀.task j (p j) [0] m _).2
  have hlen : (waveKinds D₀.task).length = 6 := rfl
  have hfly : ∀ n ≤ 5, ∀ j, ∃ f k, lqW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) n j = .send f k :=
    fun n hn j => fly_of_nofailW D₀.task g _ _ _ hq hk univ (by rw [hlen]; omega) j (hnf n hn j)
  have hcalm := lcalm_ofW D₀.task g (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 5 hq
    (fun n hn j _ => by rw [hold]; exact hfly n hn.le j)
    (fun n _ i _ j _ _ _ _ _ hi hj => align_ofW D₀.task g _ _ _ hq hk _ n i j hi hj)
  rw [hold] at hcalm
  have hlq0 : ∀ j, lqW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 j = waveQ₀ g p D₀ [0] m j ∧
      (lateAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 j).1 = [] := by
    intro j
    obtain ⟨f, k, hf, -, -⟩ := waveQ₀_fly g p D₀ [0] m j
    simp only [lqW, lateAtW, hf]; exact ⟨rfl, rfl⟩
  have h0 : LHalfW g D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ [0] m) (waveQ₀ g p D₀ [0] m)
      (fun j => base + j.val) 0 ∅ s := by
    refine ⟨fun j _ => ?_, fun i _ m' hm f k hf hie => ?_, fun i _ m' hm key sh h => ?_, fun i _ m' hm key h => ?_⟩
    · obtain ⟨a, h1, h2, h3, h4⟩ := hruns j
      simp only [notMem_empty, if_false]
      rw [h4]
      congr 1
      simp only [waveRun, lrunW, (hlq0 j).1, waveQ₀, h1, h2, h3, waveDg]
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      obtain ⟨f', k', hf', -, hen⟩ := waveQ₀_fly g p D₀ [0] m i
      rw [(hlq0 i).1, hf'] at hf; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hf
      have : (f'.body (own i).2).entry = 0 := hen _
      rw [this]; exact htags i
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      rw [(hlq0 i).2] at h; simp at h
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      rw [(hlq0 i).2] at h; simp at h
  obtain ⟨xs, s', hp, hs', hkeep⟩ := late_roundsN' g D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ [0] m)
    (waveQ₀ g p D₀ [0] m) rfl (fun j => base + j.val) (fun i _ j _ h => Fin.ext (by simpa using h)) hcalm w b 5 0 s le_rfl h0
  let j₀ : Party (trio 1) := ⟨0, by decide⟩
  obtain ⟨-, d2, -, d4, -, -, -, -, e4, et⟩ := hgo j₀
  have acc : (d4 0 0).1 = 1 := by
    unfold takenW at et
    rw [liveW_fine D₀.task hH] at et
    by_contra n
    exact et (List.filter_cons_of_neg (by simpa using n))
  refine ⟨xs, s', hp, hkeep, _, d4, e4, acc, fun j => ?_⟩
  have hr := hs'.runs j (mem_univ _)
  simp only [notMem_empty, if_false, zero_add] at hr
  obtain ⟨hseat, -, hdg⟩ := lrunW_seat g D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ [0] m)
    (waveQ₀ g p D₀ [0] m) 5 j
  obtain ⟨c1, c2, c3, c4, h1, h2, hl, h3, h4, ht⟩ := hgo j
  obtain ⟨f₁, k₁, e₁, hstep, hb₁⟩ := wave_two_step g D₀.task j (p j) [0] m (muAt g (p j) m)
    (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 j)
  obtain ⟨f₅, k₅, e₅, hb₅⟩ := wave_sends_six g D₀.task j (p j) [0] m (muAt g (p j) m)
    (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 j) _ _ _ _ h1 h2 hl h3 h4 ht
  have q₁ := (lqW_walk g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 1 j).trans e₁
  have q₅ := (lqW_walk g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 5 j).trans e₅
  choose f k hf using fun n (hn : n ≤ 5) => hfly n hn j
  have five (i) : ∃ f k, lqW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 4 i = .send f k ∧ f.spread = false := by
    obtain ⟨c1, c2, c3, c4, h1, h2, hl, h3, -⟩ := hgo i
    obtain ⟨f, k, e, s⟩ := wave_five_step g D₀.task i (p i) [0] m (muAt g (p i) m)
      (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 i) _ _ _ h1 h2 hl h3
    exact ⟨f, k, (lqW_walk g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 4 i).trans e, s⟩
  refine ⟨_, List.mem_of_getElem? hr, hseat, by simp only [lrunW, hf 0 (by omega), q₁, hf 2 (by omega), hf 3 (by omega), hf 4 (by omega), q₅, settleRun],
    by rw [(lrunW_fly g D₀.task univ _ _ _ _ q₅).1]; rfl, by rw [hdg, DlW_t]; rfl,
    by rw [hdg]; rfl, (f 0 (by omega)).body (own j).2, f₁.body (own j).2, (f 2 (by omega)).body (own j).2, (f 3 (by omega)).body (own j).2,
    (f 4 (by omega)).body (own j).2, f₅.body (own j).2, ?_, ?_, ?_, ?_⟩
  · simp only [lrunW, hf 0 (by omega), q₁, hf 2 (by omega), hf 3 (by omega), hf 4 (by omega), q₅, settleRun, List.map_cons, List.map_nil]
  · rw [hb₁, hA, signW_zero (hnx j)]
    funext k; simp [MoulinMajority.cut]
  · have ns : ¬ lateSpread univ (lqW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 4) := by
      rintro ⟨i, -, f, k, e, s⟩
      obtain ⟨f', k', e', s'⟩ := five i
      cases e.symm.trans e'; rw [s'] at s; cases s
    simp only [heardAtW, lateGot, if_neg ns, lateView, decide_eq_false ns, honest, formReply, hf 4 (by omega), hold]
    simp
  · have tk : takenW g D₀.task (p j) [0] (muAt g (p j) m) c2 c4 = [0] := by
      unfold takenW at ht ⊢
      rw [liveW_fine D₀.task hH] at ht ⊢
      by_cases c : (c4 0 (List.idxOf 0 [0])).1 = 1
      · exact List.filter_cons_of_pos (by simpa using c)
      · exact absurd (List.filter_cons_of_neg (by simpa using c)) ht
    rw [hb₅, tk, zPoints]
    refine congrArg ofQ (funext fun k => ?_)
    rw [byTry_one, byTry_one]
    unfold signZ
    rw [chalW_fine D₀.task hH]

attribute [local irreducible] pickOffset least
theorem accepted_fine (key : KeyInfo) (hT : key.t = 0) (r : Row) (m : Bytes) (z : Vec 5 Fq) (hz : ∀ k, z k = Correct.offset (least r 0 (enc' 14 0) 0) k) :
    Correct.Accepted fineTable (key.pk 0) m (Correct.assemble (key.pk 0) (enc' 14 0) ⟨least r 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩ z) := by
  have bk : bucket (Proof.moved 0 (enc' 14 0) (least r 0 (enc' 14 0) 0)) = 0 := by
    have z : enc' 14 (0 : Vec 6 Fq) = 0 := funext fun i => by simp [enc', q]
    have c (j) : Proof.column 0 j = 0 := rfl
    rw [Proof.moved, c, c, Correct.rot_zero, Correct.rot_zero, z]
    funext i; simp only [bucket, Pi.add_apply, Pi.zero_apply, add_zero, zero_add]; rfl
  have rc (z) : Correct.recomputed (key.pk 0) Live.fineBall z = 0 := by
    have h : (fun i => (((key.pk 0).t1 i).val * 2 ^ 13 : Fq)) = 0 := funext fun i => by simp [KeyInfo.pk, hT, high_form, modpm]
    rw [Correct.recomputed, h, Chain.scale_right, sub_zero]; exact Chain.app_zero _
  refine Correct.assembles' (r := r) (Correct.picked_iff.2 ?_) ?_ (fun k => ⟨0, by norm_num, ?_⟩) ?_
  · rw [Up.Table.pick]
    simp only [fine_h, Live.fine_ball, first_fine, Option.map_some]; rfl
  · rw [show z = 0 + Chain.shiftOf (least r 0 (enc' 14 0) 0) from funext fun k => (hz k).trans (zero_add _).symm]
    exact (Chain.small_shift _).trans_lt (by norm_num)
  · exact (congrFun (rc _) k).trans (Eq.trans (by simp) (congrArg (fun w : Vec 6 (ZMod 16) => (523776 * (w k).val + ((0 : ℤ) : Fq) : Fq)) bk).symm)
  · refine le_trans (le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ => ?_))) (Nat.zero_le _)
    simp only [Correct.assemble, decide_eq_true_eq, not_not]
    exact (congrArg (useHint false) (congrFun (rc _) i)).trans ((Correct.high_small (x := 0) (by norm_num)).trans (congrFun bk i).symm)
theorem total_line {o : Party (trio 1) → OutputShares} {x : Output} {X : ℕ → Vals} (u : ∀ j, o j x = curve 1 X ((trio 1).point j)) : secretOf univ 1 o x = X 0 := by
  have c : 1 + 1 ≤ #((((univ : Finset (Party (trio 1))) \ (trio 1).corrupt).sort (· ≤ ·)).take (1 + 1)).toFinset := by
    rw [List.toFinset_card_of_nodup ((sort_nodup ..).sublist (List.take_sublist ..)), List.length_take, length_sort, show (trio 1).corrupt = ∅ from rfl, sdiff_empty,
      card_univ, Fintype.card_fin]; decide
  have := through_deg (x := (trio 1).point) (trio_point_inj.mono (by simp)) (fun j _ => trio_point_le j) c (g := curve 1 X) ⟨_, fun _ => rfl⟩ 0
  rw [show X 0 = curve 1 X 0 by simp [curve, Finset.sum_range_succ], ← this]
  simp only [secretOf, MoulinMajority.through, Finset.sum_apply, Pi.smul_apply, u]
theorem public_zero {v : Phase G} {z : GameState G} {a o} (p0 : v.pub = 0) (f0 : roundedSum z.1 a.transcript v.τ = 0 ∧ ∀ k, Correct.mask z.1 a.transcript v.τ k = 0)
    (x0 : ∀ k, v.x o k = 0) : v.TruePublic z a o := by
  rw [Phase.TruePublic, p0, f0.1, rounded_zero _ fun k _ => by rw [x0, f0.2, sub_zero]]
  exact Prod.ext (funext fun _ => by simp [both, modq]) (funext fun _ => by simp [both, modq])
theorem public_plain {t : Task G} {T : Table G} {r N} {w : World G} (hC : G.corrupt = ∅) (hn : t.receivers = ∅) (hk : t.slots = 0) (hP : Plain T) (hw : w.Sane Task.plan)
    (hN : 3 ≤ N) (hj : ∀ j, runAt t T (fun _ => 0) r N j ∈ w.runs) (hT : w.tables.lookup (rid₀ t T (fun _ => 0) r) = some T) {d : Transcript G}
    (e : d = D t T (fun _ => 0) r N) (τ : ℕ) : roundedSum w d τ = 0 ∧ ∀ k, Correct.mask w d τ k = 0 := by
  subst e
  refine ⟨funext fun k => dy_zero hC hn hP hw hN hj hT rfl List.suffix_rfl _ hk, fun k => sum_eq_zero fun i _ => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have ho : w.own (runAt t T (fun _ => 0) r (n + 1) i) = own' t T (fun _ => 0) i := by
    rw [← own_ge_two t T (fun _ => 0) r hC (n := n + 1) (by omega) i]
    simp only [World.own, ownT, runAt_dg, D_rid, Option.bind_some, hT, Option.getD_some]
  rw [mate_runAt hw hN (hj i) rfl List.suffix_rfl, Option.elim_some, ho, show (D t T (fun _ => 0) r (n + 1)).task = t from rfl, Plan.additiveShare, Plan.weightedMask,
    Plan.cx_plain hk, hP.kept, smul_zero, hP.pad]
  simp
theorem _root_.MoulinHelped.Correct.fullChallenge : Correct.FullChallenge := by
  obtain ⟨T, δ, r, N, κ, wd, key, he, hl, hT0, Ky, hK0, hKy⟩ := key_zero_at fineTable fun _ _ _ _ => rfl
  obtain ⟨T', N', κ', x, hplain, hbe, hN', hx, hx0, ⟨K, hK, hu0, hn0, h0, hj⟩, hq0, -⟩ := batch_full key hl.home
  obtain ⟨⟨w, s, b⟩, d, own, p, D₀, hat, hwv, hsuf, hruns₀, htab, ⟨no, hno, hpass⟩, himg, hd, hkey, hown⟩ := ready_full he hl hbe
  have hA : ∀ j, (p j).A = 0 := fun j => (hown j).1
  let j₀ : Party (trio 1) := ⟨0, by decide⟩
  let K' (m : ℕ) : OutputShares := withKey (K m) (MoulinMajority.cut (2944, 1280) (Ky m))
  have onc (j) : ∀ x ∈ read4, (own j).2 x = curve 1 (K' · x) ((trio 1).point j) := fun x hx => by
    simp only [read4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ((hown j).2 0).2.2.1.trans (hK j _ (.inl rfl))
    · exact ((hown j).2 0).1.trans (hK j _ (.inr (.inl rfl)))
    · exact ((hown j).2 0).2.1.trans (hK j _ (.inr (.inr rfl)))
    · exact (hkey j).trans ((congrArg _ (hKy j)).trans (cut_line ..))
  have hgo : ∀ j, WaveGo fineTable own p D₀ [0] [] j := fun j => by
    have hold : D₀.task.parties = univ := by rw [hat.task]; rfl
    have hf : D₀.task.f = 1 := by rw [hat.task]; exact tb_f key
    refine wave_fits_fine D₀.task univ (fun j => (own j).2) p (fun j => muAt fineTable (p j) []) [] (fun _ => rfl) (subset_univ _)
      (by rw [hold]; exact trio_point_inj) (fun a _ => trio_point_le a) (by rw [hold, hf, Finset.card_fin]; simp [trio]) hA
      (X := (K' · (.nonce 0))) (C := (K' · (.noise 0))) (fun j _ => by rw [hf]; exact onc j _ (by simp [read4]))
      (fun j _ => by rw [hf]; exact onc j _ (by simp [read4])) (fun j => hd j j₀)
      (fun j _ => by rw [hf]; exact lin_keep (lin_gvPoints ..) (gv_reads _ _) (onc j)) ?_ hj (waveQ₀ fineTable p D₀ [0] []) (fun _ => rfl) j
    exact (gv_at _ _ _ hu0 hn0 hK0).trans h0
  have hsort : (univ : Finset (Party (trio 1))).sort (· ≤ ·) = List.finRange (trio 1).n := Fin.sort_univ _
  have hL : ((univ : Finset (Party (trio 1))).sort (· ≤ ·)).length = 3 := by rw [hsort, List.length_finRange]; rfl
  have hmem : ∀ j : Party (trio 1), j ∈ (univ : Finset (Party (trio 1))).sort (· ≤ ·) := fun j => (mem_sort _).2 (mem_univ _)
  have hold : D₀.task.parties = univ := by rw [hat.task]; rfl
  obtain ⟨xs, s₁, hp₁, -, -, hrec, htag, -, -, hruns⟩ := waves_only fineTable D₀ d hat.inj own p [0] [] (by simp)
    (fun j τ hτ => by obtain rfl := List.mem_singleton.1 hτ; exact ((hown j).2 0).2.2.2 (by rw [hx]; rfl)) w b
    (univ.sort (· ≤ ·)) s (sort_nodup _ _) (fun j _ => hat.loads j)
    (by rw [hL, show s.attemptsSpent = 0 from hat.met]; decide)
  obtain ⟨xs₀, hp₀⟩ := hat.reached
  have hreach : Reached fineTable (w, (s₁, b)) := ⟨_, Path.append _ hp₀ hp₁⟩
  obtain ⟨ys, s₂, hp₂, hkeep, lb, cb, hlb, hcb, hsent⟩ := wave_sent_fine fineTable (fun _ => rfl) own p D₀ [] hold hA
    (fun j k => by rw [((hown j).2 0).1]; exact hq0 j k) hgo w s₁ b
    s.runs.length (fun j => by
      obtain ⟨a, h1, h2, h3, h4⟩ := hruns j.val (by rw [hL]; exact j.2)
      have hj : ((univ : Finset (Party (trio 1))).sort (· ≤ ·))[j.val]'(by rw [hL]; exact j.2) = j := by
        simp only [hsort, List.getElem_finRange]; rfl
      rw [hj] at h1 h3 h4
      exact ⟨a, h1, h2, h3, h4⟩) fun j => htag j (hmem j) (by rw [hold]; exact mem_univ _)
  have hend : Reached fineTable (w, (s₂, b)) := hreach.elim fun _ h => ⟨_, Path.append _ h hp₂.1⟩
  have hsane : w.Sane Task.plan := sane_reached (trio_ok 1) hend
  have hdt : (waveDg D₀ [0] []).task = tb key := hat.task
  obtain ⟨c0, hc0⟩ := fit_zero_some (trio 1).point D₀.task.parties D₀.task.f
  have z0 : c0 0 = 0 := fit_zero_at _ _ (by rw [hold]; exact trio_point_inj) (fun a _ => trio_point_le a) _
    (by rw [hold, show D₀.task = tb key from hat.task, tb_f, Finset.card_fin]; simp [trio]) (fun _ _ => rfl) hc0
  have zl (j) (_ : j ∈ D₀.task.parties) : zPoints (own j).2 = curve D₀.task.f (fun m => zPoints (K' m)) ((trio 1).point j) := by
    rw [show D₀.task.f = 1 by rw [hat.task]; exact tb_f key]; exact lin_keep lin_zPoints z_reads (onc j)
  obtain ⟨cz, hcz⟩ := fit_of_curve zl
  have cz0 : cz 0 = zPoints (K' 0) := fit_unique (by rw [hold]; exact trio_point_inj) (fun a _ => trio_point_le a)
    (by rw [hold, show D₀.task = tb key from hat.task, tb_f, Finset.card_fin]; simp [trio]) hcz zl 0 (Nat.zero_le _)
  have nx0 (k) : (K' 0 (.nonce 0) k).2 = 0 := by
    have e := fit_unique (x := (trio 1).point) (s := univ) trio_point_inj (fun a _ => trio_point_le a) (f := 1)
      (by rw [Finset.card_fin]; simp [trio]) (l := fun _ => (0 : Vals)) (c' := fun m => ofQ fun k => (K' m (.nonce 0) k).2)
      (fit_zero_some _ _ _).choose_spec (fun j _ => funext fun k => Prod.ext (by rw [vals_curve_fst]; simp [ofQ]) (by
        have := congrArg (fun v => (v k).2) (onc j (.nonce 0) (by simp [read4]))
        rw [((hown j).2 0).1] at this
        rw [vals_curve_snd] at this ⊢
        exact (hq0 j k).symm.trans this)) 0 (Nat.zero_le _)
    have z := fit_zero_at (trio 1).point univ trio_point_inj (fun a _ => trio_point_le a) 1 (by rw [Finset.card_fin]; simp [trio])
      (fun _ _ => rfl) (fit_zero_some _ _ _).choose_spec
    exact congrArg (fun v => (v k).2) (e.symm.trans z)
  let a := runAt (tb key) T' (fun _ => 0) batchReplies N' j₀
  have adg : a.transcript = D (tb key) T' (fun _ => 0) batchReplies N' := runAt_dg ..
  have akept : a.result = some κ' := by
    obtain ⟨n, rfl⟩ : ∃ n, N' = n + 1 := ⟨N' - 1, by omega⟩
    simp only [a, runAt, hbe.done j₀]
  obtain ⟨n, hn⟩ : ∃ n, N' = n + 1 := ⟨N' - 1, by omega⟩
  have arid : a.transcript.sid = some (rid₀ (tb key) T' (fun _ => 0) batchReplies) := by rw [adg, hn]; exact D_rid ..
  let v : Phase (trio 1) := ⟨no, key, waveDg D₀ [0] [], 0, κ'.revealed, fun _ => 0, lb, fun j => zPoints (own j).2, c0, cb, cz, 0⟩
  obtain ⟨ca, hca⟩ := List.getElem?_of_mem (hruns₀ j₀)
  have four : 4 ≤ N' := by
    have := (Later.kept_long (trio_ok 1) (hsane.runs ca a hca) akept).2.1 (by rw [adg]; rfl)
    rwa [adg, D, List.length_reverse, L_length] at this
  have word : (v.d.reply 4).word = 0 := by
    obtain ⟨l, e⟩ := hsuf.trans (List.suffix_cons ({ request := ([0], []) } : Broadcast (trio 1)) _)
    have e' : v.d.past = l ++ (L (tb key) T' (fun _ => 0) batchReplies N').reverse := e.symm
    rw [Transcript.reply, e', List.reverse_append, List.reverse_reverse, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [L_length]; omega), List.getElem?_eq_getElem (by rw [L_length]; omega), Option.getD_some]
    exact words_zero _ _ _ _ (List.getElem_mem _)
  have img : v.image 0 0 = 0 := funext fun k => by
    simp only [Phase.image, word, show v.told 0 = some x from hx, Option.getD_some, rounded_zero _ hx0, Pi.zero_apply, Prod.snd_zero, zero_add]
    simp [Common.image, Chain.app_zero, modq]
  have H (pick) : v.Completed (w, s₂) 0 pick a fun j => (own j).2 := ⟨⟨⟨by rw [adg]; exact hdt, _, _, hdt⟩,
    hat.report.imp fun j h => hkeep.2.2.2 _ (reports_path hp₁ _ h), ⟨hruns₀ j₀, by rw [arid]; rfl, by rw [arid]; exact hpass, κ', akept, rfl⟩,
    by rw [show v.τ = 0 from rfl, img, Chain.app_zero]; exact (add_zero _).symm⟩,
    fun j _ => by
      obtain ⟨b, h1, h2, h3, h4⟩ := hsent j
      exact ⟨b, h1, h2, h3.trans (Prod.ext (hno j) rfl), h4⟩,
    ⟨hc0, hlb, hcz⟩⟩
  have dig : v.digits 0 0 = some (enc' 14 0) := by
    show some (enc' 14 fun k => (c0 0 (1536 * 0 + k)).2 + v.image 0 0 k) = _
    rw [img, z0]; exact congrArg (some ∘ enc' 14) (funext fun k => add_zero _)
  have pk : Correct.picksAt fineTable v 0 = some ⟨least v.d.task.row 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩ := by
    simp only [Correct.picksAt, Ask.ans]
    rw [if_pos (by omega), show fineTable (.a v.key.rho) = (0 : Mat) from rfl, dig, Option.bind_some, Up.Table.pick]
    simp only [fine_h, Live.fine_ball, first_fine, Option.map_some]
  have tk : v.taken (Correct.picksAt fineTable v) = [0] := by
    have l : v.attempts.filter (Correct.picksAt fineTable v · ≠ none) = [0] := List.filter_cons_of_pos (by simp [pk])
    rw [Phase.taken, l]; exact List.filter_cons_of_pos (by simpa using hcb)
  refine ⟨trio 1, fineTable, (w, (s₂, b)), v, trio_ok 1, hend, fails_of pk dig (by rw [tk]; simp [v]) (H _) ?_ (not_not.2 ⟨trivial, Live.fine_weight,
    public_zero rfl (public_plain rfl rfl rfl hplain hsane hN' hruns₀ htab adg 0) fun k => by
      rw [Phase.x, show v.d.task = tb key from hdt, tb_f, show (tb key).parties = univ from rfl, total_line fun j => onc j (.nonce 0) (by simp [read4])]
      exact hn0 k⟩)⟩
  refine accepted_fine _ hT0 _ _ _ fun k => ?_
  show (cz 0 _).2 + Correct.offset _ k + 0 = _
  rw [cz0, z_at _ nx0 (show K' 0 .key = 0 from hK0), add_zero]; exact zero_add _
end MoulinHelped.Witness.More
