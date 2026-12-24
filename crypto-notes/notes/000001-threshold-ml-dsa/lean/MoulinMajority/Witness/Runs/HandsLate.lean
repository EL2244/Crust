import MoulinMajority.Witness.Runs.LateRounds
open Moulin.Engine
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (δ : Row → ℕ → Pair) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares)
  (no : Party G → ℕ) (D₀ : Transcript G) (q₀ : Party G → PostCommit G (Option ReadyBatch))

def lateViewS (q : Party G → PostCommit G (Option ReadyBatch)) : View G :=
  let v := honest t (decide (lateSpread S q)) (fun j => match q j with | .send m _ => m.body (own j) | _ => {}) {}
  { v with broadcast := { v.broadcast with list := fun j => if j ∈ S ∧ ¬ lateSpread S q then
      (match q j with | .send m _ => m.body (own j) | _ => {}).entry j else 0 } }
def lateGotS (q : Party G → PostCommit G (Option ReadyBatch)) (j : Party G) : Party G → Vals :=
  if lateSpread S q then ((lateViewS t S own q).priv j).received false else (lateViewS t S own q).broadcast.list
def lateAtS : ℕ → Party G → List Ask × PostCommit G (Option ReadyBatch)
  | 0, j => servedLog g (q₀ j)
  | n + 1, j => match (lateAtS n j).2 with
    | .send _ k => servedLog g (k (lateViewS t S own fun i => (lateAtS n i).2).broadcast (lateGotS t S own (fun i => (lateAtS n i).2) j))
    | p => ([], p)
def lqS (n : ℕ) : Party G → PostCommit G (Option ReadyBatch) := fun i => (lateAtS g t S own q₀ n i).2
def DlS : ℕ → Transcript G
  | 0 => D₀
  | n + 1 => ⟨D₀.task, (lateViewS t S own (lqS g t S own q₀ n)).broadcast :: (DlS n).past⟩
def lrunS : ℕ → Party G → OnlineRun G
  | 0, j => settleRun ⟨j, D₀, (no j, own j), [], none, none⟩ (lqS g t S own q₀ 0 j)
  | n + 1, j => settleRun { lrunS n j with wait := none, transcript := DlS g t S own D₀ q₀ (n + 1) } (lqS g t S own q₀ (n + 1) j)

structure LHalfS (d : Party G → ℕ) (n : ℕ) (D' : Finset (Party G)) (s : State G) : Prop where
  runs : ∀ j ∈ S, s.runs[d j]? = some (lrunS g t S own no D₀ q₀ (if j ∈ D' then n + 1 else n) j)
  tags : ∀ i ∈ S, ∀ m ≤ (if i ∈ D' then n + 1 else n), ∀ f k, lqS g t S own q₀ m i = .send f k → i ∈ f.echo →
    (i, DlS g t S own D₀ q₀ m, (f.body (own i)).entry) ∈ s.tags
  recs : ∀ i ∈ S, ∀ m ≤ (if i ∈ D' then n + 1 else n), ∀ key sh, Ask.store key sh ∈ (lateAtS g t S own q₀ m i).1 →
    (i, key, sh (own i)) ∈ s.stored
  reports : ∀ i ∈ S, ∀ m ≤ (if i ∈ D' then n + 1 else n), ∀ key, Ask.report key ∈ (lateAtS g t S own q₀ m i).1 →
    (i, key) ∈ s.reports

structure LCalmS (N : ℕ) : Prop where
  fly : ∀ n < N, ∀ j ∈ S, ∃ f k, lqS g t S own q₀ n j = .send f k ∧ f.echo ⊆ S ∧ (f.spread = true ↔ lateSpread S (lqS g t S own q₀ n))
  echo : ∀ n < N, ∀ i ∈ S, ∀ j ∈ S, ∀ fi ki fj kj, lqS g t S own q₀ n i = .send fi ki → lqS g t S own q₀ n j = .send fj kj →
    fi.echo = fj.echo
  entry : ∀ n < N, ∀ i ∈ S, ∀ f k, lqS g t S own q₀ n i = .send f k → ∀ j ∈ S,
    (f.body (own i)).entry j = lateGotS t S own (lqS g t S own q₀ n) j i
  noask : ∀ n ≤ N, ∀ j ∈ S, ∀ x k, lqS g t S own q₀ n j ≠ .ask x k

theorem lrun_seatS (n : ℕ) (j : Party G) : (lrunS g t S own no D₀ q₀ n j).party = j ∧ (lrunS g t S own no D₀ q₀ n j).own = (no j, own j) ∧
    (lrunS g t S own no D₀ q₀ n j).transcript = DlS g t S own D₀ q₀ n := by
  induction n with
  | zero => simp only [lrunS]; exact settleRun_fields _ _
  | succ n ih =>
    simp only [lrunS]
    exact ⟨(settleRun_fields _ _).1.trans ih.1, (settleRun_fields _ _).2.1.trans ih.2.1, (settleRun_fields _ _).2.2⟩

theorem lrun_flyS {n : ℕ} {j : Party G} {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)}
    (h : lqS g t S own q₀ n j = .send f k) : (lrunS g t S own no D₀ q₀ n j).wait = some k ∧
      (lrunS g t S own no D₀ q₀ n j).log.head? = some (f, f.body (own j)) := by
  cases n with
  | zero => simp [lrunS, h, settleRun]
  | succ n => simp [lrunS, h, settleRun, (lrun_seatS g t S own no D₀ q₀ n j).2.1]

theorem Dl_tS (n : ℕ) : (DlS g t S own D₀ q₀ n).task = D₀.task := by
  cases n <;> rfl

theorem got_eqS {q : Party G → PostCommit G (Option ReadyBatch)} {f : Outgoing G OutputShares} (h : f.spread = true ↔ lateSpread S q) (j : Party G) :
    (if f.spread then ((lateViewS t S own q).priv j).received false else (lateViewS t S own q).broadcast.list) = lateGotS t S own q j := by
  unfold lateGotS; by_cases hs : lateSpread S q
  · rw [if_pos hs, if_pos (h.2 hs)]
  · rw [if_neg hs, if_neg (fun h' => hs (h.1 h'))]

theorem lateView_badS (hC : G.corrupt = ∅) (q : Party G → PostCommit G (Option ReadyBatch)) (j : Party G) : ((lateViewS t S own q).priv j).spoiled = ∅ := by
  simp [lateViewS, honest, formReply, hC]

theorem late_takeS (hC : G.corrupt = ∅) {N n : ℕ} (hn : n < N) (hcalm : LCalmS g t S own q₀ N) (d : Party G → ℕ)
    {D' : Finset (Party G)} {s : State G} (hs : LHalfS g t S own no D₀ q₀ d n D' s) {j : Party G} (hj : j ∈ S)
    {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} (hf : lqS g t S own q₀ n j = .send f k) :
    (lrunS g t S own no D₀ q₀ n j).take s.tags (fun _ => False) (lateViewS t S own (lqS g t S own q₀ n)).broadcast
      ((lateViewS t S own (lqS g t S own q₀ n)).priv j) =
      some (.inr (k (lateViewS t S own (lqS g t S own q₀ n)).broadcast (lateGotS t S own (lqS g t S own q₀ n) j))) := by
  obtain ⟨f', k', hf', hsub, hspr⟩ := hcalm.fly n hn j hj
  rw [hf] at hf'; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hf'
  obtain ⟨hwait, hhead⟩ := lrun_flyS g t S own no D₀ q₀ hf
  obtain ⟨hseat, -, hdg⟩ := lrun_seatS g t S own no D₀ q₀ n j
  rw [← got_eqS t S own hspr j]
  refine take_ok' _ _ _ _ _ hwait hhead (fun _ => ?_) (lateView_badS t S own hC _ j) fun i hi _ => ⟨id, ?_⟩
  · rw [hseat, got_eqS t S own hspr j, hcalm.entry n hn j hj f k hf j hj]
  · have hiS : i ∈ S := hsub (mem_of_mem_erase hi)
    obtain ⟨fi, ki, hfi, -, -⟩ := hcalm.fly n hn i hiS
    have hie : i ∈ fi.echo := by rw [hcalm.echo n hn i hiS j hj fi ki f k hfi hf]; exact mem_of_mem_erase hi
    refine ⟨_, hs.tags i hiS n (by split_ifs <;> omega) fi ki hfi hie, rfl, hdg.symm, ?_⟩
    dsimp only
    rw [hseat, hcalm.entry n hn i hiS fi ki hfi j hj, got_eqS t S own hspr j]

theorem lhalf_ofS (d : Party G → ℕ) {n : ℕ} {D' : Finset (Party G)} {s s' : State G} (hs : LHalfS g t S own no D₀ q₀ d n D' s)
    {j : Party G} (hjD : j ∉ D') (hrun : s'.runs[d j]? = some (lrunS g t S own no D₀ q₀ (n + 1) j))
    (hother : ∀ i ∈ S, i ≠ j → s'.runs[d i]? = s.runs[d i]?) (htags : ∀ x ∈ s.tags, x ∈ s'.tags)
    (htagj : ∀ f k, lqS g t S own q₀ (n + 1) j = .send f k → j ∈ f.echo → (j, DlS g t S own D₀ q₀ (n + 1), (f.body (own j)).entry) ∈ s'.tags)
    (hrecs : ∀ x ∈ s.stored, x ∈ s'.stored) (hrecj : ∀ key sh, Ask.store key sh ∈ (lateAtS g t S own q₀ (n + 1) j).1 → (j, key, sh (own j)) ∈ s'.stored)
    (hreps : ∀ x ∈ s.reports, x ∈ s'.reports) (hrepj : ∀ key, Ask.report key ∈ (lateAtS g t S own q₀ (n + 1) j).1 → (j, key) ∈ s'.reports) :
    LHalfS g t S own no D₀ q₀ d n (insert j D') s' := by
  have stage : ∀ i ∈ S, ∀ m, m ≤ (if i ∈ insert j D' then n + 1 else n) → (i = j ∧ m = n + 1) ∨ m ≤ (if i ∈ D' then n + 1 else n) := by
    intro i _ m hm
    by_cases hij : i = j
    · subst hij
      by_cases hm' : m = n + 1
      · exact .inl ⟨rfl, hm'⟩
      · right; rw [if_neg hjD]; rw [if_pos (mem_insert_self _ _)] at hm; omega
    · right; simpa [mem_insert, hij] using hm
  refine ⟨fun i hi => ?_, fun i hi m hm f k hf hie => ?_, fun i hi m hm key sh hmem => ?_, fun i hi m hm key hmem => ?_⟩
  · by_cases hij : i = j
    · subst hij; simpa using hrun
    · rw [hother i hi hij, hs.runs i hi]; simp [hij]
  · rcases stage i hi m hm with ⟨rfl, rfl⟩ | h
    · exact htagj f k hf hie
    · exact htags _ (hs.tags i hi m h f k hf hie)
  · rcases stage i hi m hm with ⟨rfl, rfl⟩ | h
    · exact hrecj key sh hmem
    · exact hrecs _ (hs.recs i hi m h key sh hmem)
  · rcases stage i hi m hm with ⟨rfl, rfl⟩ | h
    · exact hrepj key hmem
    · exact hreps _ (hs.reports i hi m h key hmem)

theorem late_halfS (hC : G.corrupt = ∅) (d : Party G → ℕ) (hdi : Set.InjOn d S) {N n : ℕ} (hn : n < N) (hcalm : LCalmS g t S own q₀ N)
    {D' : Finset (Party G)} {s : State G} (hs : LHalfS g t S own no D₀ q₀ d n D' s) {j : Party G} (hj : j ∈ S) (hjD : j ∉ D') :
    ∃ said s', fixed g (State.answer realHooks (.next (d j) (lateViewS t S own (lqS g t S own q₀ n)).broadcast
      ((lateViewS t S own (lqS g t S own q₀ n)).priv j)) s) = PMF.pure (said, s') ∧ LHalfS g t S own no D₀ q₀ d n (insert j D') s' := by
  have hc := hs.runs j hj; rw [if_neg hjD] at hc
  obtain ⟨f, k, hf, -, -⟩ := hcalm.fly n hn j hj
  have htake := late_takeS g t S own no D₀ q₀ hC hn hcalm d hs hj hf
  rw [late_one g s (d j) _ hc _ _ htake]
  have hla : lateAtS g t S own q₀ (n + 1) j = servedLog g (k (lateViewS t S own (lqS g t S own q₀ n)).broadcast
      (lateGotS t S own (lqS g t S own q₀ n) j)) := by
    show (match (lateAtS g t S own q₀ n j).2 with
      | .send _ k => servedLog g (k (lateViewS t S own fun i => (lateAtS g t S own q₀ n i).2).broadcast
          (lateGotS t S own (fun i => (lateAtS g t S own q₀ n i).2) j))
      | p => ([], p)) = _
    rw [show (lateAtS g t S own q₀ n j).2 = .send f k from hf]; rfl
  rw [← hla]
  have hlt : d j < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc with ⟨h, -⟩; exact h
  obtain ⟨hseat, hown, hdg⟩ := lrun_seatS g t S own no D₀ q₀ n j
  have hrec : lateHeard (lrunS g t S own no D₀ q₀ n j) (lateViewS t S own (lqS g t S own q₀ n)).broadcast =
      { lrunS g t S own no D₀ q₀ n j with wait := none, transcript := DlS g t S own D₀ q₀ (n + 1) } := by
    simp only [lateHeard, hdg, Dl_tS]; rfl
  have hl1 : lrunS g t S own no D₀ q₀ (n + 1) j = settleRun (lateHeard (lrunS g t S own no D₀ q₀ n j)
      (lateViewS t S own (lqS g t S own q₀ n)).broadcast) (lateAtS g t S own q₀ (n + 1) j).2 := by rw [hrec]; rfl
  have hs' := (lateHeard (lrunS g t S own no D₀ q₀ n j) (lateViewS t S own (lqS g t S own q₀ n)).broadcast).party
  have hsa : (lateHeard (lrunS g t S own no D₀ q₀ n j) (lateViewS t S own (lqS g t S own q₀ n)).broadcast).party = j ∧
      (lateHeard (lrunS g t S own no D₀ q₀ n j) (lateViewS t S own (lqS g t S own q₀ n)).broadcast).own = (no j, own j) := ⟨hseat, hown⟩
  obtain ⟨hr₂, ht₂⟩ := logged_runs { s with runs := s.runs.set (d j) (lateHeard (lrunS g t S own no D₀ q₀ n j)
    (lateViewS t S own (lqS g t S own q₀ n)).broadcast) } (lateHeard (lrunS g t S own no D₀ q₀ n j) (lateViewS t S own (lqS g t S own q₀ n)).broadcast)
    (lateAtS g t S own q₀ (n + 1) j).1
  obtain ⟨hrecs₂, hrecj₂, hreps₂, hrepj₂⟩ := logged_recs (lateHeard (lrunS g t S own no D₀ q₀ n j) (lateViewS t S own
    (lqS g t S own q₀ n)).broadcast) (lateAtS g t S own q₀ (n + 1) j).1 { s with runs := s.runs.set (d j) (lateHeard
    (lrunS g t S own no D₀ q₀ n j) (lateViewS t S own (lqS g t S own q₀ n)).broadcast) }
  rw [hsa.1, hsa.2] at hrecj₂; rw [hsa.1] at hrepj₂
  replace hrecj₂ : ∀ key sh, Ask.store key sh ∈ (lateAtS g t S own q₀ (n + 1) j).1 → (j, key, sh (own j)) ∈ _ :=
    fun key sh h => hrecj₂ key sh h
  have hne : ∀ i ∈ S, i ≠ j → d j ≠ d i := fun i hi hij h => hij (hdi hi hj h.symm)
  cases hq : (lateAtS g t S own q₀ (n + 1) j).2 with
  | send f' k' =>
    rw [late_fly g _ (d j) (lateHeard (lrunS g t S own no D₀ q₀ n j) (lateViewS t S own (lqS g t S own q₀ n)).broadcast)
      (by rw [hr₂]; simp [List.getElem?_set_self hlt]) f' k']
    refine ⟨_, _, rfl, lhalf_ofS g t S own no D₀ q₀ d hs hjD ?_ ?_ ?_ ?_ hrecs₂ hrecj₂ hreps₂ hrepj₂⟩
    · rw [hl1, hq]; simp only [hr₂, List.set_set, List.getElem?_set_self (by simpa using hlt)]; rfl
    · intro i hi hij; simp only [hr₂, List.set_set, List.getElem?_set_ne (hne i hi hij)]
    · intro x hx; simp only [Run.send, ht₂]; split_ifs <;> simp [hx]
    · intro f k hf hie
      have : lqS g t S own q₀ (n + 1) j = .send f' k' := hq
      rw [this] at hf; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hf
      simp only [Run.send, hsa.1, hsa.2, if_pos hie, ht₂]
      rw [hrec]; exact List.mem_cons_self
  | done b =>
    rw [late_done]
    refine ⟨_, _, rfl, lhalf_ofS g t S own no D₀ q₀ d hs hjD ?_ ?_ (by simpa [ht₂] using fun x hx => hx) (fun f k hf => ?_)
      hrecs₂ hrecj₂ hreps₂ hrepj₂⟩
    · rw [hl1, hq]; simp only [hr₂, List.getElem?_modify, List.getElem?_set_self (by simpa using hlt), if_true, Option.map_some]; rfl
    · intro i hi hij; simp only [hr₂, List.getElem?_modify, List.getElem?_set_ne (hne i hi hij), if_neg (hne i hi hij)]
      rw [hs.runs i hi]; simp
    · have : lqS g t S own q₀ (n + 1) j = .done b := hq
      rw [this] at hf; cases hf
  | fail =>
    refine ⟨_, _, rfl, lhalf_ofS g t S own no D₀ q₀ d hs hjD ?_ ?_ (by simpa [ht₂] using fun x hx => hx) (fun f k hf => ?_)
      hrecs₂ hrecj₂ hreps₂ hrepj₂⟩
    · rw [hl1, hq]; simp only [hr₂, List.getElem?_set_self (by simpa using hlt)]; rfl
    · intro i hi hij; simp only [hr₂, List.getElem?_set_ne (hne i hi hij)]
    · have : lqS g t S own q₀ (n + 1) j = .fail := hq
      rw [this] at hf; cases hf
  | ask x k => exact absurd hq (hcalm.noask (n + 1) hn j hj x k)

theorem late_listS (T : Table G) (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hC : G.corrupt = ∅) (d : Party G → ℕ) (hdi : Set.InjOn d S) {N n : ℕ} (hn : n < N) (hcalm : LCalmS g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, j ∈ S ∧ j ∉ D') → LHalfS g t S own no D₀ q₀ d n D' s →
    ∃ xs s', Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ LHalfS g t S own no D₀ q₀ d n (D' ∪ l.toFinset) s'
  | [], D', s, _, _, hs => ⟨[], s, .nil _, by simpa using hs⟩
  | j :: l, D', s, hnd, hl, hs => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨said, s₁, hfix, hs₁⟩ := late_halfS g t S own no D₀ q₀ hC d hdi hn hcalm hs hj hjD
    have hp₁ := Path.single g (after_mem g w s b _ _ s₁ hfix)
    obtain ⟨xs, s', hp, hs'⟩ := late_listS T hP hδ hC d hdi hn hcalm w b l (insert j D') s₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hs₁
    refine ⟨_ ++ xs, s', Path.append g hp₁ hp, ?_⟩
    have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
    rw [e]; exact hs'

theorem LHalfS.next {d : Party G → ℕ} {n : ℕ} {s : State G} (h : LHalfS g t S own no D₀ q₀ d n S s) :
    LHalfS g t S own no D₀ q₀ d (n + 1) ∅ s :=
  ⟨fun j hj => by simpa [hj] using h.runs j hj, fun i hi m hm => h.tags i hi m (by simpa [hi] using hm),
    fun i hi m hm => h.recs i hi m (by simpa [hi] using hm), fun i hi m hm => h.reports i hi m (by simpa [hi] using hm)⟩

theorem late_roundsS (T : Table G) (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hC : G.corrupt = ∅) (d : Party G → ℕ) (hdi : Set.InjOn d S) {N : ℕ} (hcalm : LCalmS g t S own q₀ N) (w : World G) (b : Bool) :
    ∀ (k n : ℕ) (s : State G), n + k ≤ N → LHalfS g t S own no D₀ q₀ d n ∅ s →
    ∃ xs s', Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ LHalfS g t S own no D₀ q₀ d (n + k) ∅ s'
  | 0, n, s, _, hs => ⟨[], s, .nil _, hs⟩
  | k + 1, n, s, hk, hs => by
    obtain ⟨xs₁, s₁, hp₁, hs₁⟩ := late_listS g δ t S own no D₀ q₀ T hP hδ hC d hdi (n := n) (by omega) hcalm w b
      (S.sort (· ≤ ·)) ∅ s (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hs
    have hs₁' := LHalfS.next g t S own no D₀ q₀ (by simpa using hs₁)
    obtain ⟨xs, s', hp, hs'⟩ := late_roundsS T hP hδ hC d hdi hcalm w b k (n + 1) s₁ (by omega) hs₁'
    exact ⟨_ ++ xs, s', Path.append g hp₁ hp, by rwa [show n + (k + 1) = n + 1 + k by omega]⟩
end MoulinMajority.Witness
