import MoulinHelped.Live.Proof.Commit
/-! # The dithers that the commit point leaves

The middle game draws afresh the summed dither of f + 1 rounding parties. The other f rounding parties keep theirs,
and their sum is atypical only with the chance that f fresh dithers have. -/
open MoulinMajority
open Common.Hop
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} (Typ : Task G → Pair → Prop)

def others (t : Task G) : Finset (Party G) := t.rounders \ t.leastHonest
def Counts (t : Task G) : Prop := t.Ok ∧ t matches .batch ..
/-- Fresh dithers of the other rounding parties sum to an atypical value with chance at most δ. -/
def Rarely (δ : ℝ≥0∞) : Prop := ∀ t : Task G, Counts t →
  mean (each G.n fun _ => dither t.roundingRow) (fun u => ind (¬ Typ t (∑ i ∈ others t, u i))) ≤ δ
def Atypical (w : World G) : Prop := ∃ a ∈ w.runs, a.result.isSome ∧ (a.transcript.task matches .batch ..) ∧ Disjoint a.transcript.task.rounders G.corrupt ∧
  ∃ c < 64, ¬ Typ a.transcript.task (∑ i ∈ others a.transcript.task, (w.peerRun a.transcript i).elim 0 (·.own.2 c))

abbrev Glance (G : Setup) := Party G × Transcript G × (ℕ → Pair)
def glances (w : World G) : List (Glance G) := w.runs.map fun a => (a.party, a.transcript, a.own.2)
def known (L : List (Glance G)) (I : SessionId G) (j : Party G) : Option (ℕ → Pair) := match I.2.1 j with
  | some (.inl k) => L[k]?.bind fun y => if y.1 = j ∧ y.2.1.sid = some I ∧ 2 ≤ y.2.1.past.length then some y.2.2 else none
  | _ => none
def rids (L : List (Glance G)) : Finset (SessionId G) := (L.filterMap (·.2.1.sid)).toFinset
def chanceOf (t : Task G) (K : Party G → Option (ℕ → Pair)) (c : ℕ) : ℝ≥0∞ := if Counts t then
  mean (each G.n fun _ => dither t.roundingRow) fun u => ind (¬ Typ t (∑ i ∈ others t, ((K i).map (· c)).getD (u i))) else 0
def restPot (N : ℕ) (δ : ℝ≥0∞) (L : List (Glance G)) : ℝ≥0∞ :=
  ∑ I ∈ rids L, ∑ c ∈ range 64, chanceOf Typ I.1 (known L I) c + (N - #(rids L) : ℕ) * (64 * δ)

variable {Typ} {N : ℕ} {δ : ℝ≥0∞} {L : List (Glance G)}
theorem mem_rids {I : SessionId G} : I ∈ rids L ↔ ∃ y ∈ L, y.2.1.sid = some I := by simp [rids]
theorem card_rids : #(rids L) ≤ L.length := (List.toFinset_card_le _).trans (List.length_filterMap_le ..)
theorem rid_nil (t : Task G) : (⟨t, []⟩ : Transcript G).sid = none := rfl
theorem rid_more (d : Transcript G) (r : Broadcast G) (hp : d.past ≠ []) : (⟨d.task, r :: d.past⟩ : Transcript G).sid = d.sid := by
  obtain ⟨t, past⟩ := d
  cases past with
  | nil => exact absurd rfl hp
  | cons x xs => simp [Transcript.sid, List.getLast?_cons_cons]
theorem rid_task {d : Transcript G} {I} (h : d.sid = some I) : I.1 = d.task := by
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
theorem known_none {I : SessionId G} (h : ∀ y ∈ L, y.2.1.sid = some I → y.2.1.past.length < 2) (j) : known L I j = none := by
  unfold known
  split
  · rename_i k _
    rcases e : L[k]? with _ | y
    · rfl
    · simp only [Option.bind_some]
      rw [if_neg fun ⟨_, h1, h2⟩ => absurd (h y (List.mem_of_getElem? e) h1) (by omega)]
  · rfl

theorem pot_append (j : Party G) (t : Task G) (v) : restPot Typ N δ (L ++ [(j, ⟨t, []⟩, v)]) = restPot Typ N δ L := by
  have r : rids (L ++ [(j, ⟨t, []⟩, v)]) = rids L := by
    ext I; simp [mem_rids, rid_nil, or_and_right, exists_or]
  have k (I : SessionId G) : known (L ++ [(j, ⟨t, []⟩, v)]) I = known L I := funext fun i => by
    unfold known
    split
    · rename_i k _
      rcases lt_trichotomy k L.length with h | rfl | h
      · rw [List.getElem?_append_left h]
      · simp
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none h.le]
    · rfl
  simp only [restPot, r, k]

variable {c : ℕ} {j : Party G} {d : Transcript G} {v₀ : ℕ → Pair} (hc : L[c]? = some (j, d, v₀)) (r : Broadcast G)
include hc
theorem known_set (v : ℕ → Pair) (I : SessionId G) (i : Party G) : known (L.set c (j, ⟨d.task, r :: d.past⟩, v)) I i =
    if I.2.1 i = some (.inl c) ∧ j = i ∧ d.sid = some I ∧ 1 ≤ d.past.length then some v
    else if I.2.1 i = some (.inl c) then none else known L I i := by
  have lt : c < L.length := (List.getElem?_eq_some_iff.1 hc).1
  unfold known
  split
  · rename_i k e
    by_cases hk : k = c
    · subst hk
      simp only [e, true_and, if_true, List.getElem?_set_self lt, Option.bind_some, List.length_cons]
      by_cases hp : d.past = []
      · simp [hp]
      · rw [rid_more d r hp]
        have : 1 ≤ d.past.length := List.length_pos_iff.2 hp
        simp [this]
    · rw [List.getElem?_set_ne (Ne.symm hk)]
      simp [e, hk]
  · rename_i n
    have : I.2.1 i ≠ some (.inl c) := fun e => n c e
    simp [this]
theorem known_at (I : SessionId G) (i : Party G) (e : I.2.1 i = some (.inl c)) :
    known L I i = if j = i ∧ d.sid = some I ∧ 2 ≤ d.past.length then some v₀ else none := by
  simp only [known, e, hc, Option.bind_some]
theorem rids_set (v : ℕ → Pair) : rids (L.set c (j, ⟨d.task, r :: d.past⟩, v)) =
    if d.past = [] then rids L ∪ (⟨d.task, r :: d.past⟩ : Transcript G).sid.toFinset else rids L := by
  have lt : c < L.length := (List.getElem?_eq_some_iff.1 hc).1
  have one (I) : (∃ y ∈ L.set c (j, ⟨d.task, r :: d.past⟩, v), y.2.1.sid = some I) ↔
      (⟨d.task, r :: d.past⟩ : Transcript G).sid = some I ∨ ∃ k, k ≠ c ∧ ∃ y, L[k]? = some y ∧ y.2.1.sid = some I := by
    constructor
    · rintro ⟨y, hy, e⟩
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hy
      by_cases kc : k = c
      · subst kc; rw [List.getElem?_set_self lt] at hk; cases hk; exact .inl e
      · rw [List.getElem?_set_ne (Ne.symm kc)] at hk; exact .inr ⟨k, kc, y, hk, e⟩
    · rintro (e | ⟨k, kc, y, hk, e⟩)
      · exact ⟨_, List.mem_of_getElem? (List.getElem?_set_self lt), e⟩
      · exact ⟨y, List.mem_of_getElem? ((List.getElem?_set_ne (Ne.symm kc)).trans hk), e⟩
  have two (I) : (∃ y ∈ L, y.2.1.sid = some I) ↔ d.sid = some I ∨ ∃ k, k ≠ c ∧ ∃ y, L[k]? = some y ∧ y.2.1.sid = some I := by
    constructor
    · rintro ⟨y, hy, e⟩
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hy
      by_cases kc : k = c
      · subst kc; rw [hc] at hk; cases hk; exact .inl e
      · exact .inr ⟨k, kc, y, hk, e⟩
    · rintro (e | ⟨k, -, y, hk, e⟩)
      · exact ⟨_, List.mem_of_getElem? hc, e⟩
      · exact ⟨y, List.mem_of_getElem? hk, e⟩
  ext I
  split_ifs with hp
  · have : d.sid = none := by obtain ⟨t, past⟩ := d; cases hp; rfl
    simp only [mem_rids, one, two, this, mem_union, Option.mem_toFinset, Option.mem_def, reduceCtorEq, false_or]
    exact or_comm
  · rw [mem_rids, mem_rids, one, two, rid_more d r hp]

theorem pot_first (h : Rarely Typ δ) (hp : d.past = []) (len : L.length ≤ N) (v) :
    restPot Typ N δ (L.set c (j, ⟨d.task, r :: d.past⟩, v)) ≤ restPot Typ N δ L := by
  have k (I : SessionId G) : known (L.set c (j, ⟨d.task, r :: d.past⟩, v)) I = known L I := funext fun i => by
    rw [known_set hc]
    split_ifs with h1 h2
    · simp [hp] at h1
    · rw [known_at hc I i h2, if_neg (by simp [hp])]
    · rfl
  have card : #(rids (L.set c (j, ⟨d.task, r :: d.past⟩, v))) ≤ N := card_rids.trans (by rw [List.length_set]; exact len)
  obtain ⟨I, hI⟩ : ∃ I, (⟨d.task, r :: d.past⟩ : Transcript G).sid = some I := by simp [Transcript.sid, hp]
  simp only [restPot, k]
  rw [rids_set hc, if_pos hp, hI] at card ⊢
  rw [show rids L ∪ (some I).toFinset = insert I (rids L) by ext; simp [or_comm]] at card ⊢
  by_cases old : I ∈ rids L
  · rw [insert_eq_of_mem old]
  · rw [card_insert_of_notMem old] at card
    have fresh : ∑ c ∈ range 64, chanceOf Typ I.1 (known L I) c ≤ 64 * δ := by
      have none : known L I = fun _ => none := funext (known_none fun y hy e => absurd (mem_rids.2 ⟨y, hy, e⟩) old)
      refine (sum_le_card_nsmul _ _ δ fun c _ => ?_).trans_eq (by simp)
      unfold chanceOf
      split_ifs with ct
      · simpa [none] using h _ ct
      · exact zero_le
    rw [sum_insert old, card_insert_of_notMem old, show N - #(rids L) = (N - (#(rids L) + 1)) + 1 by omega]
    push_cast
    rw [add_mul, one_mul]
    calc _ ≤ 64 * δ + _ + _ := by gcongr
      _ = _ := by ring

theorem pot_keep (hp : d.past ≠ []) (h : ¬ (d.past.length = 1 ∧ j ∈ d.task.rounders ∧ d.task.attempts ≠ 0)) :
    restPot Typ N δ (L.set c (j, ⟨d.task, r :: d.past⟩, v₀)) = restPot Typ N δ L := by
  have pos : 1 ≤ d.past.length := List.length_pos_iff.2 hp
  simp only [restPot]
  rw [rids_set hc, if_neg hp]
  refine congrArg (· + _) (sum_congr rfl fun I _ => sum_congr rfl fun x _ => ?_)
  unfold chanceOf
  split_ifs with ct
  swap; · rfl
  refine mean_congr _ fun u _ => congrArg (fun y => ind (¬ Typ I.1 y)) (sum_congr rfl fun i hi => ?_)
  rw [known_set hc]
  split_ifs with h1 h2
  · obtain ⟨e, rfl, hI, -⟩ := h1
    have two : 2 ≤ d.past.length := by
      by_contra n
      refine h ⟨by omega, rid_task hI ▸ (mem_sdiff.1 hi).1, ?_⟩
      rw [← rid_task hI]
      obtain ⟨ok, b⟩ := ct
      rcases e : I.1 with _ | ⟨S, key, K⟩ | _ <;> rw [e] at b ok
      · cases b
      · have := ok.2.2.2.1; show K.attempts ≠ 0; omega
      · cases b
    rw [known_at hc I j e, if_pos ⟨rfl, hI, two⟩]
  · rw [known_at hc I i h2, if_neg fun ⟨a, b, _⟩ => h1 ⟨h2, a, b, pos⟩]
  · rfl

theorem pot_draw (one : d.past.length = 1) :
    mean (nth <$> each 64 fun _ => dither d.task.roundingRow) (fun v => restPot Typ N δ (L.set c (j, ⟨d.task, r :: d.past⟩, v))) =
      restPot Typ N δ L := by
  have hp : d.past ≠ [] := fun e => by simp [e] at one
  simp only [restPot, rids_set hc, if_neg hp]
  rw [mean_add, mean_const, mean_sum]
  refine congrArg (· + _) (sum_congr rfl fun I _ => ?_)
  rw [mean_sum]
  refine sum_congr rfl fun x hx => ?_
  have old (i) (e : I.2.1 i = some (.inl c)) : known L I i = none := by rw [known_at hc I i e, if_neg (by omega)]
  by_cases hit : I.2.1 j = some (.inl c) ∧ d.sid = some I
  · have k (v) : known (L.set c (j, ⟨d.task, r :: d.past⟩, v)) I = update (known L I) j (some v) := funext fun i => by
      rw [known_set hc]
      by_cases ij : i = j
      · subst ij; simp [hit.1, hit.2, one]
      · rw [update_of_ne ij, if_neg fun h => ij h.2.1.symm]
        split_ifs with h2
        · exact (old i h2).symm
        · rfl
    simp only [k, chanceOf]
    split_ifs with ct
    swap; · simp
    have lt : x < 64 := mem_range.1 hx
    rw [mean_map', ← rid_task hit.2]
    let F (y : Pair) (u : Party G → Pair) : ℝ≥0∞ := ind (¬ Typ I.1 (∑ i ∈ others I.1, (((known L I) i).map (· x)).getD (update u j y i)))
    have e (v : Fin 64 → Pair) (u : Party G → Pair) : ind (¬ Typ I.1 (∑ i ∈ others I.1,
        ((update (known L I) j (some (nth v)) i).map (· x)).getD (u i))) = F (v ⟨x, lt⟩) u := by
      refine congrArg (fun y => ind (¬ Typ I.1 y)) (sum_congr rfl fun i _ => ?_)
      by_cases ij : i = j
      · subst ij; simp [old i hit.1, nth_eq, lt]
      · simp [update_of_ne ij]
    simp only [e]
    rw [mean_each_update (fun _ : Fin 64 => dither I.1.roundingRow) ⟨x, lt⟩, mean_each_update (fun _ : Party G => dither I.1.roundingRow) j]
    simp [F]
  · have k (v) : known (L.set c (j, ⟨d.task, r :: d.past⟩, v)) I = known L I := funext fun i => by
      rw [known_set hc]
      split_ifs with h1 h2
      · obtain ⟨e, rfl, hI, -⟩ := h1; exact absurd ⟨e, hI⟩ hit
      · exact (old i h2).symm
      · rfl
    simp only [k, mean_const]
omit hc

def worldOf (w : World G) {x : Move G} : MoveOutcome x → World G | .said _ w' => w' | .pass w' .. => w' | .late .. => w
theorem rest_runs {U : Above G} (μ : Mode G (Laws U)) (w : World G) (s : U.σ) {x : Move G} (y : MoveOutcome x) :
    ∀ q ∈ (MoveOutcome.rest w μ s y).support, q.2.1.runs = (worldOf w y).runs := fun q hq => by
  cases y with
  | said b w' => cases (PMF.mem_support_pure_iff ..).1 hq; rfl
  | late y f => obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hq; rfl
  | pass w' a κ f =>
    simp only [MoveOutcome.rest] at hq
    rcases e : a.transcript.sid with _ | I <;> rw [e] at hq
    · cases (PMF.mem_support_pure_iff ..).1 hq; rfl
    · simp only [Option.elim, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hq
      obtain ⟨z, hz, u, -, rfl⟩ := hq
      split_ifs at hz
      · cases (PMF.mem_support_pure_iff ..).1 hz; rfl
      · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz; rfl
theorem glances_same {w : World G} {c : ℕ} {a b : PrepRun G} (h : w.runs[c]? = some a) (e : (b.party, b.transcript, b.own.2) = (a.party, a.transcript, a.own.2)) :
    glances { w with runs := w.runs.set c b } = glances w := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  simp only [glances, List.map_set, e]
  exact List.ext_getElem (by simp) fun n h1 h2 => by
    rw [List.getElem_set]; split_ifs with k
    · subst k; simp
    · rfl
theorem glances_land (w : World G) (c : ℕ) (r : Broadcast G) (p : Private G) (b : PrepRun G) (k : PreCommit G (PrepResult G)) (w₀ : World G) :
    glances (worldOf w₀ (w.land c r p b k)) = (glances w).set c (b.party, b.transcript, b.own.2) := by
  cases k <;> simp [World.land, worldOf, glances, World.flown, List.map_set]
theorem draw_runs (w : World G) (d : Transcript G) : ∀ w₁ ∈ (w.draw d).support, glances w₁ = glances w := fun w₁ h => by
  unfold World.draw at h
  split at h
  · split_ifs at h
    · cases (PMF.mem_support_pure_iff ..).1 h; rfl
    · obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; rfl
  · cases (PMF.mem_support_pure_iff ..).1 h; rfl
theorem ahead_pot (h : Rarely Typ δ) {w : World G} (len : w.runs.length ≤ N) (tk) (x : Move G) :
    mean (w.ahead tk x) (fun y => restPot Typ N δ (glances (worldOf w y))) ≤ restPot Typ N δ (glances w) := by
  cases x with
  | online y => exact (mean_pure' ..).le
  | look => exact (mean_pure' ..).le
  | start j t =>
    refine (mean_pure' ..).trans_le ?_
    split_ifs
    · exact le_of_eq (by simpa [worldOf, glances, World.begun] using pot_append (L := glances w) j t 0)
    · exact le_rfl
  | abort c =>
    refine (mean_pure' ..).trans_le ?_
    rcases e : w.runs[c]? with _ | a
    · exact le_rfl
    · exact le_of_eq (congrArg _ (glances_same e rfl))
  | reply c r p =>
    simp only [World.ahead]
    split
    · rename_i a k e _
      have hc : (glances w)[c]? = some (a.party, a.transcript, a.own.2) := by simp [glances, e]
      rw [mean_bind']
      refine mean_le _ fun w₁ hw => ?_
      have e (v : ℕ → Pair) : glances (worldOf w (w₁.land c r p (heard a r p v) k)) =
          (glances w).set c (a.party, ⟨a.transcript.task, r :: a.transcript.past⟩, v) := by rw [glances_land, draw_runs w _ w₁ hw]; rfl
      split_ifs with dr
      · simp only [mean_bind', mean_pure', e]
        exact (pot_draw hc r dr.1).le
      · simp only [mean_bind', mean_pure', e]
        by_cases hp : a.transcript.past = []
        · exact pot_first hc r h hp (by simpa [glances] using len) _
        · exact (pot_keep hc r hp dr).le
    · rename_i a y e _
      exact (mean_pure' ..).trans_le (le_of_eq (congrArg _ (glances_same e rfl)))
    · exact (mean_pure' ..).le
theorem step_pot (h : Rarely Typ δ) (g : Oracles) (x : Move G) (z : World G × State G × Bool) (len : z.1.runs.length ≤ N) :
    mean (step Task.plan (midMode g) x z) (fun q => restPot Typ N δ (glances q.2.1)) ≤ restPot Typ N δ (glances z.1) := by
  rw [show step Task.plan (midMode g) x z = _ from step_parts g x z.1 z.2, mean_bind]
  refine (mean_mono _ fun y _ => mean_le _ fun q hq => le_of_eq ?_).trans (ahead_pot h len _ x)
  simp only [glances, rest_runs _ _ _ y q hq]

theorem chance_le_pot {I : SessionId G} (mem : I ∈ rids L) {c : ℕ} (hc : c < 64) : chanceOf Typ I.1 (known L I) c ≤ restPot Typ N δ L := by
  have a : chanceOf Typ I.1 (known L I) c ≤ ∑ c ∈ range 64, chanceOf Typ I.1 (known L I) c :=
    single_le_sum (f := fun c => chanceOf Typ I.1 (known L I) c) (fun _ _ => zero_le) (mem_range.2 hc)
  have b : ∑ c ∈ range 64, chanceOf Typ I.1 (known L I) c ≤ ∑ I ∈ rids L, ∑ c ∈ range 64, chanceOf Typ I.1 (known L I) c :=
    single_le_sum (f := fun I : SessionId G => ∑ c ∈ range 64, chanceOf Typ I.1 (known L I) c) (fun _ _ => zero_le) mem
  exact le_add_right (a.trans b)
theorem chance_full {t : Task G} (ct : Counts t) {K : Party G → Option (ℕ → Pair)} {c : ℕ} {v : Party G → Pair}
    (all : ∀ i ∈ others t, (K i).map (· c) = some (v i)) (bad : ¬ Typ t (∑ i ∈ others t, v i)) : chanceOf Typ t K c = 1 := by
  rw [chanceOf, if_pos ct]
  refine (mean_congr _ fun u _ => ?_).trans (mean_const _ 1)
  have : ∑ i ∈ others t, ((K i).map (· c)).getD (u i) = ∑ i ∈ others t, v i := sum_congr rfl fun i hi => by rw [all i hi, Option.getD_some]
  rw [this]
  exact if_pos bad
theorem pot_full (hG : G.Ok) {w : World G} (sane : w.Sane Task.plan) (bad : Atypical Typ w) : 1 ≤ restPot Typ N δ (glances w) := by
  obtain ⟨a, ha, hk, hb, hd, c, hc, bad⟩ := bad
  have long := (Glob.kept_spec sane.toTidy ha hk).2
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨ca, hca⟩ := List.getElem?_of_mem ha
  have ok := (sane.runs ca a hca).task.1
  obtain ⟨I, hI⟩ : ∃ I, a.transcript.sid = some I := by
    rcases e : a.transcript.past.getLast? with _ | y
    · rw [List.getLast?_eq_none_iff] at e; simp [e] at long
    · exact ⟨_, by rw [Transcript.sid, e]; rfl⟩
  have task := rid_task hI
  have mem : I ∈ rids (glances w) := mem_rids.2 ⟨_, List.mem_map_of_mem ha, hI⟩
  have all (i) (hi : i ∈ others a.transcript.task) : (known (glances w) I i).map (· c) = some ((w.peerRun a.transcript i).elim 0 (·.own.2 c)) := by
    have hr := (mem_sdiff.1 hi).1
    have ho : i ∈ a.transcript.task.parties := by
      have := List.mem_of_mem_take (List.mem_toFinset.1 hr); rw [mem_sort] at this; exact Task.holders_subset _ this
    obtain ⟨b, hb, -, len, up, -⟩ := passed G _ w hG (planned G hG) sane a ha κ hκ i
      (mem_sdiff.2 ⟨mem_union_left _ ho, disjoint_left.1 hd hr⟩)
    obtain ⟨m1, m2, m3, m4⟩ := mate_spec hb
    obtain ⟨cb, hcb⟩ := List.getElem?_of_mem m1
    have two : 2 ≤ b.transcript.past.length := by
      have := congrArg (·.past.length) up
      simp only [Transcript.upto, List.length_drop] at this
      omega
    have rid : b.transcript.sid = some I := m4.trans hI
    have bt : b.transcript.task = a.transcript.task := Transcript.t_of_rid m3 m4
    have non : I.2.1 i = some (.inl cb) := by
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 rid
      have := ((sane.runs cb b hcb).nonce y hy).1
      show (if i ∈ b.transcript.task.parties ∪ b.transcript.task.receivers then some (y.nonces i) else none) = _
      rw [bt, if_pos (mem_union_left _ ho), ← m2, this]
    have at' : (glances w)[cb]? = some (b.party, b.transcript, b.own.2) := by simp [glances, hcb]
    rw [known_at at' I i non, if_pos ⟨m2, rid, two⟩, show w.peerRun a.transcript i = some b from hb]; rfl
  have one : chanceOf Typ I.1 (known (glances w) I) c = 1 := by rw [task]; exact chance_full ⟨ok, hb⟩ all bad
  exact one.ge.trans (chance_le_pot mem hc)

def startsRun : Move G → Bool | .start .. => true | _ => false
theorem ahead_length {w : World G} (tk) (x : Move G) : ∀ y ∈ (w.ahead tk x).support,
    (worldOf w y).runs.length ≤ w.runs.length + (startsRun x).toNat := fun y hy => by
  have len (w : World G) : (glances w).length = w.runs.length := List.length_map ..
  cases x with
  | online u => cases (PMF.mem_support_pure_iff ..).1 hy; exact Nat.le_add_right ..
  | look => cases (PMF.mem_support_pure_iff ..).1 hy; exact Nat.le_add_right ..
  | start j t =>
    cases (PMF.mem_support_pure_iff ..).1 hy
    split_ifs
    · exact le_of_eq (by simp [worldOf, World.begun, startsRun])
    · exact Nat.le_add_right ..
  | abort c =>
    cases (PMF.mem_support_pure_iff ..).1 hy
    rcases e : w.runs[c]? with _ | a
    · exact Nat.le_add_right ..
    · exact le_of_eq (by simp [worldOf, startsRun])
  | reply c r p =>
    simp only [World.ahead] at hy
    split at hy
    · obtain ⟨w₁, hw, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      have e (b k) : (worldOf w (x := .reply c r p) (w₁.land c r p b k)).runs.length = w.runs.length := by
        rw [← len, glances_land, draw_runs w _ w₁ hw, List.length_set, len]
      split_ifs at hy
      · obtain ⟨v, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
        cases (PMF.mem_support_pure_iff ..).1 hy; exact (e ..).le
      · obtain ⟨v, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
        cases (PMF.mem_support_pure_iff ..).1 hy; exact (e ..).le
    · cases (PMF.mem_support_pure_iff ..).1 hy; exact le_of_eq (by simp [worldOf, startsRun])
    · cases (PMF.mem_support_pure_iff ..).1 hy; exact Nat.le_add_right ..
theorem step_length (g : Oracles) (x : Move G) (z : World G × State G × Bool) : ∀ q ∈ (step Task.plan (midMode g) x z).support,
    q.2.1.runs.length ≤ z.1.runs.length + (startsRun x).toNat := fun q hq => by
  rw [show step Task.plan (midMode g) x z = _ from step_parts g x z.1 z.2] at hq
  obtain ⟨y, hy, hq⟩ := (PMF.mem_support_bind_iff ..).1 hq
  rw [rest_runs _ _ _ y q hq]
  exact ahead_length _ x y hy
theorem val_starts {α : Type} (hG : G.Ok) (h : Rarely Typ δ) (g : Oracles) (p : Prog (Move G) Move.Reply α) :
    ∀ (k : ℕ) (z : World G × State G × Bool), z.1.Sane Task.plan → Law.Calls startsRun p k → z.1.runs.length + k ≤ N →
      Hop.val (step Task.plan (midMode g)) (fun _ z => ind (Atypical Typ z.1)) p z ≤ restPot Typ N δ (glances z.1) := by
  have K := keeps G Task.plan hG (planned G hG)
  induction p with
  | ret a =>
    intro k z sane _ _
    refine (val_ret ..).trans_le ?_
    by_cases bad : Atypical Typ z.1
    · exact (ind_le_one _).trans (pot_full hG sane bad)
    · exact (if_neg bad).trans_le zero_le
  | draw q f ih => intro k z sane c l; exact (val_draw ..).trans_le (avg_le_of _ _ _ fun b hb => ih b k z sane (c b hb) l)
  | ask x f ih =>
    intro k z sane c l
    refine (val_ask ..).trans_le ?_
    exact (avg_mono' _ fun q hq => ih q.1 _ q.2 (K.2.1 x _ _ sane (K.2.2 _ _ x z q hq)) (c.2 q.1)
      (by have := step_length g x z q hq; have := c.1; omega)).trans (step_pot h g x z (by omega))
theorem rest_starts {α : Type} (hG : G.Ok) (h : Rarely Typ δ) (A : Adversary G α) {r : ℕ} (starts : Law.Calls startsRun (A ()) r) :
    lazy Ora.law (middleGame A fun _ z => pure (decide (Atypical Typ z.1))) (fun _ => none) true ≤ r * (64 * δ) := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have zero : lazy Ora.law (pure false : X Bool) (fun _ => none) true = 0 := (PMF.pure_apply false true).trans (if_neg nofun)
  have l := lazy_le Ora.law (middleGame A fun _ z => pure (decide (Atypical Typ z.1))) (pure false) (pure false) 0
    (r * (64 * δ)) fun g => by
      unfold middleGame
      rw [fixed_run g middleHost (fun _ z => pure (decide (Atypical Typ z.1))) (A ()) (World.empty, GameState.init.2, false)]
      refine le_add_left (le_of_eq_of_le ?_ ((val_starts (N := r) hG h g (A ()) r (World.empty, GameState.init.2, false)
        (keeps G Task.plan hG (planned G hG)).1 starts (Nat.zero_add r).le).trans_eq ?_))
      · congr 1
        · funext x z; exact fixed_midHost g x z
        · funext _ z
          refine (PMF.pure_apply (decide (Atypical Typ z.1)) true).trans ?_
          by_cases e : Atypical Typ z.1 <;> simp [ind, e]
      · simp [restPot, glances, rids, World.empty]
  rwa [zero, zero_mul, zero_add, zero_add] at l
theorem card_others (hG : G.Ok) {t : Task G} (h : Counts t) : #(others t) = t.f := by
  have hn : t.receivers = ∅ := by
    obtain ⟨-, b⟩ := h
    rcases t with _ | _ | _
    · cases b
    · rfl
    · cases b
  rw [others, card_sdiff_of_subset ((firsts_subset hG h.1).trans sdiff_subset), (Find.rounders_facts hG h.1 hn).2.1,
    firsts_card hG h.1 hn]
  omega
end MoulinHelped.Live
