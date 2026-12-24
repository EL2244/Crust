import MoulinMajority.Proof.EarlyFix
import MoulinMajority.Proof.EarlyGrow
import MoulinMajority.Proof.Findings.AuditRun
import MoulinMajority.Proof.Findings.Fail
open Common.Hop Shared.Gauss Moulin.Engine
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup}

def corruptOwn (h : RoundLog G) (j : Party G) : PartyState G := ⟨h.streams j, h.rounds[1]?.elim 0 fun y => (y.2.priv j).received, h.dither j⟩

def dealOnly (t : Task G) (o : PartyState G) : PartyState G := { o with received := t.receives 1 0 o.received }
def mixOwn (t : Task G) (h : RoundLog G) (c : Party G → ℕ) (w : World G) (j : Party G) : PartyState G :=
  if j ∈ G.corrupt then dealOnly t (corruptOwn h j) else (w.runs[c j]?).elim ⟨0, 0, 0⟩ fun a => dealOnly t (w.own a)

def drawnSet (t : Task G) (c : Party G → ℕ) (w : World G) : Finset (Party G) :=
  t.rounders.filter fun j => j ∈ G.corrupt ∨ ∃ a ∈ w.runs[c j]?, 2 ≤ a.transcript.past.length

def auditPot (t : Task G) (h : RoundLog G) (c : Party G → ℕ) (w : World G) : ℝ≥0∞ :=
  potential t (drawnSet t c w) (residues t (mixOwn t h c w))

variable {g : Oracles} (B : Cheaters G)

def auditFin (n₀ : ℕ) : ((Finding G ⊕ PrepResult G × RoundLog G × (Party G → ℕ)) × CoordRuns G) × B.σ → St (later G g) → ℝ≥0∞ :=
  fun y z' => if (∃ f, y.1.1 = .inl f ∧ ¬ f.Nonempty) ∧ ¬ OwnHit n₀ y.1.2 z'.1 then 1 else 0

def runKey (t : Task G) (c : Party G → ℕ) (w : World G) (j : Party G) : Option (Bool × PartyState G) :=
  (w.runs[c j]?).map fun a => (decide (2 ≤ a.transcript.past.length), dealOnly t (w.own a))

theorem potential_congr (t : Task G) (D : Finset (Party G)) {e e' : Party G → ℕ → Pair} (he : ∀ j ∈ D, e j = e' j) :
    potential t D e = potential t D e' := by
  have hf : ∀ e'' : Party G → Fin 64 → Both Moulin.Fp, (fun j k => if j ∈ D then e j k else centred (e'' j (.ofNat 64 k))) =
      (fun j k => if j ∈ D then e' j k else centred (e'' j (.ofNat 64 k))) := fun e'' =>
    funext fun j => funext fun k => by by_cases hj : j ∈ D <;> simp [hj, he j]
  unfold potential completion
  simp only [hf]

theorem residues_congr (t : Task G) {o o' : Party G → PartyState G} {j : Party G} (h : o j = o' j) :
    residues t o j = residues t o' j := by
  funext k; simp only [residues, h]

theorem auditPot_frame (t : Task G) (h : RoundLog G) (c : Party G → ℕ) {w w' : World G}
    (hk : ∀ j ∈ t.rounders \ G.corrupt, runKey t c w' j = runKey t c w j) : auditPot t h c w' = auditPot t h c w := by
  have hD : drawnSet t c w' = drawnSet t c w := by
    unfold drawnSet
    refine Finset.filter_congr fun j hj => ?_
    by_cases hC : j ∈ G.corrupt
    · simp [hC]
    · have := hk j (Finset.mem_sdiff.2 ⟨hj, hC⟩)
      unfold runKey at this
      rcases e1 : w.runs[c j]? with _ | a <;> rcases e2 : w'.runs[c j]? with _ | a' <;> simp_all
  unfold auditPot
  rw [hD]
  refine potential_congr t _ fun j hj => residues_congr t ?_
  have hjR : j ∈ t.rounders := (Finset.mem_filter.1 hj).1
  unfold mixOwn
  by_cases hC : j ∈ G.corrupt
  · simp [hC]
  · have := hk j (Finset.mem_sdiff.2 ⟨hjR, hC⟩)
    unfold runKey at this
    simp only [hC, if_false]
    rcases e1 : w.runs[c j]? with _ | a <;> rcases e2 : w'.runs[c j]? with _ | a' <;> simp_all

theorem settle_own (μ : Mode G Id) (w : World G) (c : ℕ) (b : PrepRun G) (p : PreCommit G (PrepResult G)) :
    ∃ b', b'.party = b.party ∧ b'.transcript = b.transcript ∧ b'.own = b.own ∧ (w.settle μ c b p).2.runs = w.runs.set c b' ∧
      (w.settle μ c b p).2.tables = w.tables := by
  cases p with
  | send f k => exact ⟨{ b with wait := some k, log := (f, f.body (w.own b)) :: b.log }, rfl, rfl, rfl, by rw [settle_fly]; rfl,
      by rw [settle_fly]; rfl⟩
  | fail => exact ⟨b, rfl, rfl, rfl, by rw [settle_fail]; rfl, by rw [settle_fail]; rfl⟩
  | done κ =>
    refine ⟨{ b with result := some κ }, rfl, rfl, rfl, ?_, ?_⟩
    · rw [settle_done]; exact (pass_id μ _ _ κ).1
    · rw [settle_done]; exact (pass_id μ _ _ κ).2
  | ask x k => exact x.elim

theorem moves_run {w : World G} {x : Move G} {y : x.Reply × World G} (hM : Moves Task.plan w x y) {i : ℕ} {a : PrepRun G}
    (ha : w.runs[i]? = some a) : ∃ b, y.2.runs[i]? = some b ∧ b.party = a.party ∧ b.transcript.task = a.transcript.task ∧
      ((b.transcript = a.transcript ∧ b.own = a.own) ∨ ∃ r p v, x = .reply i r p ∧ b.transcript.past = r :: a.transcript.past ∧
        b.own = (heard a r p v).own ∧ (¬ Draws a → v = a.own.2)) := by
  have hl : i < w.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  obtain ⟨μ, rfl⟩ := hM
  cases x with
  | start j t =>
    rw [answer_start]
    show ∃ b, (if w.Starts j t (μ.takes t j) then _ else _ : Response G × World G).2.runs[i]? = some b ∧ _
    split_ifs
    · refine ⟨a, ?_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
      show (w.runs ++ _)[i]? = some a
      rw [List.getElem?_append_left hl]; exact ha
    · exact ⟨a, ha, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  | abort c =>
    rw [answer_stop]
    rcases hc : w.runs[c]? with _ | a'
    · exact ⟨a, ha, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    · by_cases e : c = i
      · subst e
        rw [hc] at ha; cases ha
        exact ⟨{ a with wait := none }, by show (w.runs.set c _)[c]? = _; simp [hl], rfl, rfl, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨a, by show (w.runs.set c _)[i]? = _; rw [List.getElem?_set_ne e]; exact ha, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  | look => exact ⟨a, ha, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  | online x => exact ⟨a, ha, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  | reply c r p =>
    rcases hh : w.hears c r p with _ | (z | f)
    · rw [answer_reply_none Task.plan μ w hh]; exact ⟨a, ha, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨a', ha'⟩ := hears_run hh
      rw [answer_reply_word Task.plan μ w ha' hh]
      by_cases e : c = i
      · subst e
        rw [ha'] at ha; cases ha
        exact ⟨{ a with wait := none }, by show (w.runs.set c _)[c]? = _; simp [hl], rfl, rfl, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨a, by show (w.runs.set c _)[i]? = _; rw [List.getElem?_set_ne e]; exact ha, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨a', ha'⟩ := hears_run hh
      rw [answer_reply Task.plan μ w ha' hh]
      change ∃ b, (replyRest μ c a' r p f (w.drawn μ ⟨a'.transcript.task, r :: a'.transcript.past⟩)).2.runs[i]? = some b ∧ _
      obtain ⟨d1, d2⟩ := drawn_id μ w ⟨a'.transcript.task, r :: a'.transcript.past⟩
      set v := if Draws a' then μ.dither (w.drawn μ ⟨a'.transcript.task, r :: a'.transcript.past⟩) (took a' r) else a'.own.2 with hv
      obtain ⟨b', h1, h2, h3, h4, -⟩ := settle_own μ (w.drawn μ ⟨a'.transcript.task, r :: a'.transcript.past⟩) c (heard a' r p v) f
      have hrest : (replyRest μ c a' r p f (w.drawn μ ⟨a'.transcript.task, r :: a'.transcript.past⟩)).2.runs = w.runs.set c b' := by
        rw [← d2]; exact h4
      rw [hrest]
      by_cases e : c = i
      · subst e
        rw [ha'] at ha; cases ha
        refine ⟨b', by simp [hl], h1, by rw [h2]; rfl, .inr ⟨r, p, v, rfl, by rw [h2]; rfl, h3, fun hd => by rw [hv, if_neg hd]⟩⟩
      · exact ⟨a, by rw [List.getElem?_set_ne e]; exact ha, rfl, rfl, .inl ⟨rfl, rfl⟩⟩

theorem moves_tables' {w : World G} {x : Move G} {y : x.Reply × World G} (hM : Moves Task.plan w x y) :
    y.2.tables = w.tables ∨ ∃ I T, w.tables.lookup I = none ∧ y.2.tables = (I, T) :: w.tables := by
  obtain ⟨μ, rfl⟩ := hM
  cases x with
  | start j t =>
    left
    rw [answer_start]
    show (if w.Starts j t (μ.takes t j) then _ else _ : Response G × World G).2.tables = w.tables
    split_ifs <;> rfl
  | abort c => left; rw [answer_stop]; rcases w.runs[c]? with _ | a <;> rfl
  | look => left; rfl
  | online x => left; rfl
  | reply c r p =>
    rcases hh : w.hears c r p with _ | (z | f)
    · left; rw [answer_reply_none Task.plan μ w hh]; rfl
    · obtain ⟨a, ha⟩ := hears_run hh
      left; rw [answer_reply_word Task.plan μ w ha hh]; rfl
    · obtain ⟨a, ha⟩ := hears_run hh
      rw [answer_reply Task.plan μ w ha hh]
      change (replyRest μ c a r p f (w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩)).2.tables = w.tables ∨ ∃ I T,
        w.tables.lookup I = none ∧ (replyRest μ c a r p f (w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩)).2.tables = (I, T) :: w.tables
      rw [rest_tables_id]
      unfold World.drawn
      rcases hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
      · left; rfl
      · dsimp only
        by_cases hl : (w.tables.lookup I).isSome = true
        · left; rw [if_pos hl]; rfl
        · right; rw [if_neg hl]; exact ⟨I, _, Option.not_isSome_iff_eq_none.1 hl, rfl⟩

def PotInv (t : Task G) (c : Party G → ℕ) (w : World G) : Prop :=
  w.Sane Task.plan ∧ ∀ j ∈ t.rounders \ G.corrupt, ∃ a ∈ w.runs[c j]?, a.party = j ∧ a.transcript.task = t ∧ 1 ≤ a.transcript.past.length ∧
    ∃ I, a.transcript.sid = some I ∧ (w.tables.lookup I).isSome

theorem lookup_cons_ne {β : Type} {l : List (SessionId G × β)} {I I' : SessionId G} {T : β} (hI : (l.lookup I).isSome)
    (hI' : l.lookup I' = none) : ((I', T) :: l).lookup I = l.lookup I := by
  have hne : I ≠ I' := by rintro rfl; rw [hI'] at hI; simp at hI
  have hbq : (I == I') = false := beq_eq_false_iff_ne.2 hne
  simp only [List.lookup, hbq]

theorem deal_eq_of {t : Task G} {w w' : World G} {a b : PrepRun G} {I : SessionId G} (hs : b.party = a.party)
    (h1 : b.own.1.named = a.own.1.named) (h2 : t.receives 1 0 b.own.1.received = t.receives 1 0 a.own.1.received) (h3 : b.own.2 = a.own.2)
    (hr : b.transcript.sid = a.transcript.sid) (hrid : a.transcript.sid = some I) (hl : w'.tables.lookup I = w.tables.lookup I) :
    dealOnly t (w'.own b) = dealOnly t (w.own a) := by
  simp only [dealOnly, World.own, hs, h1, h2, h3, hr, hrid, Option.bind_some, hl]

def DrawMove (t : Task G) (c : Party G → ℕ) (w : World G) (x : Move G) : Prop :=
  ∃ j ∈ t.rounders \ G.corrupt, ∃ r p, x = .reply (c j) r p ∧ ∃ a ∈ w.runs[c j]?, a.transcript.past.length = 1

theorem pot_frame (t : Task G) (h : RoundLog G) (c : Party G → ℕ) {w : World G} (hinv : PotInv t c w)
    {x : Move G} {y : x.Reply × World G} (hM : Moves Task.plan w x y) (hx : ¬ DrawMove t c w x) :
    auditPot t h c y.2 = auditPot t h c w := by
  refine auditPot_frame t h c fun j hj => ?_
  obtain ⟨a, ha, hseat, ht, h1, I, hrid, hlk⟩ := hinv.2 j hj
  obtain ⟨b, hb', bseat, bt, hcase⟩ := moves_run hM ha
  have hlI : y.2.tables.lookup I = w.tables.lookup I := by
    rcases moves_tables' hM with e | ⟨I', T, hI', e⟩
    · rw [e]
    · rw [e]; exact lookup_cons_ne hlk hI'
  unfold runKey
  rw [hb', ha, Option.map_some, Option.map_some]
  rcases hcase with ⟨hdg, hown⟩ | ⟨r, p, v, hx', hpast, hown, hv⟩
  · refine congrArg some (Prod.ext ?_ ?_)
    · show decide (2 ≤ b.transcript.past.length) = decide (2 ≤ a.transcript.past.length); rw [hdg]
    · exact deal_eq_of bseat (by rw [hown]) (by rw [hown]) (by rw [hown]) (by rw [hdg]) hrid hlI
  · have h2 : 2 ≤ a.transcript.past.length := by
      by_contra hn
      exact hx ⟨j, hj, r, p, hx', a, ha, by omega⟩
    have hnd : ¬ Draws a := fun hd => by have := hd.1; omega
    have hvv := hv hnd
    have hr : b.transcript.sid = a.transcript.sid := rid_grows bt (by rw [hpast]; exact List.suffix_cons _ _) (by rw [hrid]; rfl)
    refine congrArg some (Prod.ext ?_ ?_)
    · show decide (2 ≤ b.transcript.past.length) = decide (2 ≤ a.transcript.past.length)
      rw [hpast]; simp only [List.length_cons]; simp [h2]; omega
    · refine deal_eq_of bseat ?_ ?_ ?_ hr hrid hlI
      · rw [hown]; simp only [heard]; rw [if_neg (by omega)]
      · rw [hown]; simp only [heard, ht]; exact hands_later h2 _ _
      · rw [hown, hvv]; rfl

theorem mem_pure_pmf {α : Type} {x q : α} (h : q ∈ (pure x : PMF α).support) : q = x := (PMF.mem_support_pure_iff _ _).1 h

theorem pass_support {U : Above G} (μ : Mode G (Laws U)) (w₁ : World G) (b₁ : PrepRun G) (κ : PrepResult G) (s : U.σ) :
    ∀ q ∈ ((w₁.commit μ b₁ κ).run s).support, q.1.2.runs = w₁.runs ∧ q.1.2.tables = w₁.tables := by
  intro q hq
  cases hr : b₁.transcript.sid with
  | none =>
    rw [pass_none (h := hr), StateT.run_pure] at hq
    have hq := mem_pure_pmf hq
    subst hq; exact ⟨rfl, rfl⟩
  | some I =>
    rw [pass_eq (h := hr), StateT.run_bind] at hq
    obtain ⟨p, hp, hq⟩ := (PMF.mem_support_bind_iff _ _ _).1 hq
    rw [StateT.run_map] at hq
    obtain ⟨p', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hq
    unfold World.firstAt at hp
    split_ifs at hp
    · rw [StateT.run_pure] at hp
      have hp := mem_pure_pmf hp
      subst hp; exact ⟨rfl, rfl⟩
    · rw [StateT.run_map] at hp
      obtain ⟨p'', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hp
      exact ⟨rfl, rfl⟩

theorem settle_support {U : Above G} (μ : Mode G (Laws U)) (w : World G) (c : ℕ) (b : PrepRun G) (k : PreCommit G (PrepResult G))
    (s : U.σ) : ∀ q ∈ ((w.settle μ c b k).run s).support, ∃ b', b'.party = b.party ∧ b'.transcript = b.transcript ∧ b'.own = b.own ∧
      q.1.2.runs = w.runs.set c b' ∧ q.1.2.tables = w.tables := by
  intro q hq
  cases k with
  | send f k =>
    rw [settle_fly] at hq
    rw [StateT.run_pure] at hq
    have hq := mem_pure_pmf hq
    subst hq
    exact ⟨{ b with wait := some k, log := (f, f.body (w.own b)) :: b.log }, rfl, rfl, rfl, rfl, rfl⟩
  | fail =>
    rw [settle_fail] at hq
    rw [StateT.run_pure] at hq
    have hq := mem_pure_pmf hq
    subst hq
    exact ⟨b, rfl, rfl, rfl, rfl, rfl⟩
  | done κ =>
    rw [settle_done] at hq
    refine ⟨{ b with result := some κ }, rfl, rfl, rfl, ?_⟩
    exact pass_support μ _ _ κ s q hq
  | ask x k => exact x.elim

theorem c_ne_of (t : Task G) {c : Party G → ℕ} {w : World G} (hinv : PotInv t c w) {j j0 : Party G}
    (hj : j ∈ t.rounders \ G.corrupt) (hj0 : j0 ∈ t.rounders \ G.corrupt) (hne : j ≠ j0) : c j ≠ c j0 := by
  intro e
  obtain ⟨a, ha, hs, -⟩ := hinv.2 j hj
  obtain ⟨a0, ha0, hs0, -⟩ := hinv.2 j0 hj0
  rw [e, ha0, Option.mem_some_iff] at ha
  subst ha
  exact hne (hs.symm.trans hs0)

theorem pot_after_reply (t : Task G) (h : RoundLog G) (c : Party G → ℕ) {w : World G} (hinv : PotInv t c w) {j0 : Party G}
    (hj0 : j0 ∈ t.rounders \ G.corrupt) {a : PrepRun G} (ha : w.runs[c j0]? = some a) (hpast : a.transcript.past.length = 1)
    (r : Broadcast G) (p : Private G) (v : ℕ → Pair) :
    auditPot t h c { w with runs := w.runs.set (c j0) (heard a r p v) } =
      potential t (insert j0 (drawnSet t c w)) (Function.update (residues t (mixOwn t h c w)) j0 fun k =>
        residue t.row (both (after (2816 * k) (t.plan.additiveShare t j0 (dealOnly t (w.own (heard a r p 0)))))) (v k)) := by
  have hl : c j0 < w.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  have hC0 : j0 ∉ G.corrupt := (Finset.mem_sdiff.1 hj0).2
  have hset : ∀ j, c j ≠ c j0 → ({ w with runs := w.runs.set (c j0) (heard a r p v) } : World G).runs[c j]? = w.runs[c j]? :=
    fun j hne => List.getElem?_set_ne (Ne.symm hne)
  have hself : ({ w with runs := w.runs.set (c j0) (heard a r p v) } : World G).runs[c j0]? = some (heard a r p v) := by
    show (w.runs.set (c j0) _)[c j0]? = _; simp [hl]
  have hD : drawnSet t c { w with runs := w.runs.set (c j0) (heard a r p v) } = insert j0 (drawnSet t c w) := by
    ext j
    simp only [drawnSet, Finset.mem_filter, Finset.mem_insert]
    by_cases hjj : j = j0
    · subst hjj
      simp only [true_or, iff_true, hself, Option.mem_some_iff, exists_eq_left']
      refine ⟨(Finset.mem_sdiff.1 hj0).1, .inr ?_⟩
      simp [heard, hpast]
    · simp only [hjj, false_or]
      by_cases hjR : j ∈ t.rounders
      · by_cases hjC : j ∈ G.corrupt
        · simp [hjR, hjC]
        · rw [hset j (c_ne_of t hinv (Finset.mem_sdiff.2 ⟨hjR, hjC⟩) hj0 hjj)]
      · simp [hjR]
  unfold auditPot
  rw [hD]
  refine potential_congr t _ fun j hj => ?_
  by_cases hjj : j = j0
  · subst hjj
    rw [Function.update_self]
    funext k
    simp only [residues, mixOwn, if_neg hC0, hself, Option.elim]
    rfl
  · rw [Function.update_of_ne hjj]
    have hjD : j ∈ drawnSet t c w := (Finset.mem_insert.1 hj).resolve_left hjj
    have hjR : j ∈ t.rounders := (Finset.mem_filter.1 hjD).1
    refine residues_congr t ?_
    unfold mixOwn
    by_cases hjC : j ∈ G.corrupt
    · simp [hjC]
    · simp only [hjC, if_false]
      rw [hset j (c_ne_of t hinv (Finset.mem_sdiff.2 ⟨hjR, hjC⟩) hj0 hjj)]
      rfl

theorem val_le_pot {α : Type} (Φ : St (later G g) → ℝ≥0∞) (Inv : St (later G g) → Prop)
    (hInv : ∀ x z, Inv z → ∀ r ∈ (step Task.plan (realMode G g) x z).support, Inv r.2)
    (hstep : ∀ x z, Inv z → avg (step Task.plan (realMode G g) x z) (fun r => Φ r.2) ≤ Φ z) :
    ∀ (P : Prog (Move G) Move.Reply α) (z : St (later G g)), Inv z →
      Hop.val (step Task.plan (realMode G g)) (fun _ z' => Φ z') P z ≤ Φ z := by
  intro P
  induction P with
  | ret a => intro z _; rw [Tool.Hyb.val_ret]
  | draw q k ih =>
    intro z hz; rw [Tool.Hyb.val_draw]
    exact (Tool.Hyb.avg_mono q fun b => ih b z hz).trans (Tool.Hyb.avg_const q _).le
  | ask x k ih =>
    intro z hz; rw [Tool.Hyb.val_ask]
    exact (avg_le_avg fun r hr => ih r.1 r.2 (hInv x z hz r hr)).trans (hstep x z hz)

theorem val_le_support {Q σ α : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (fin fin' : α → σ → ℝ≥0∞)
    (p : Prog Q R α) (s : σ) (hle : ∀ r ∈ (lawWith h p s).support, fin r.1 r.2 ≤ fin' r.1 r.2) :
    Hop.val h fin p s ≤ Hop.val h fin' p s := by
  unfold Hop.val
  exact avg_le_avg hle

theorem avg_eq_of_support {α : Type} (p : PMF α) (φ : α → ℝ≥0∞) (c : ℝ≥0∞) (h : ∀ q ∈ p.support, φ q = c) :
    avg p φ = c :=
  le_antisymm ((avg_le_avg fun q hq => (h q hq).le).trans (Tool.Hyb.avg_const p c).le)
    ((Tool.Hyb.avg_const p c).ge.trans (avg_le_avg fun q hq => (h q hq).ge))

theorem pot_step (law : ResidueLaw) (keeps : Keeps) (planned : Planned) (hG : G.Ok) (t : Task G) (hb : t.Batch) (h : RoundLog G)
    (c : Party G → ℕ) (x : Move G) (z : St (later G g)) (hinv : PotInv t c z.1) :
    avg (step Task.plan (realMode G g) x z) (fun q => auditPot t h c q.2.1) ≤ auditPot t h c z.1 := by
  have hK := keeps G Task.plan hG (planned G hG)
  by_cases hx : DrawMove t c z.1 x
  swap
  · exact (avg_le_avg fun q hq => le_of_eq (pot_frame t h c hinv (hK.2.2 _ _ x z q hq) hx)).trans
      (Tool.Hyb.avg_const _ _).le
  obtain ⟨j0, hj0, r, p, rfl, a, ha, hpast⟩ := hx
  rw [Option.mem_def] at ha
  rcases hh : z.1.hears (c j0) r p with _ | (wd | k)
  · unfold step
    rw [answer_reply_none _ _ _ hh, StateT.run_pure, Tool.Hyb.avg_map]
    exact le_of_eq (avg_pure _ _)
  · unfold step
    rw [answer_reply_word _ _ _ ha hh, StateT.run_pure, Tool.Hyb.avg_map]
    refine le_of_eq ((avg_pure _ _).trans ?_)
    refine auditPot_frame t h c fun j hj => ?_
    have hl : c j0 < z.1.runs.length := (List.getElem?_eq_some_iff.1 ha).1
    unfold runKey
    by_cases e : c j = c j0
    · show Option.map _ ((z.1.runs.set (c j0) _)[c j]?) = Option.map _ (z.1.runs[c j]?)
      rw [e, ha]; simp [hl]; rfl
    · show Option.map _ ((z.1.runs.set (c j0) _)[c j]?) = Option.map _ (z.1.runs[c j]?)
      rw [List.getElem?_set_ne (Ne.symm e)]; rfl
  · obtain ⟨a', ha', hseat, ht, -, I, hrid, hlk⟩ := hinv.2 j0 hj0
    rw [ha, Option.mem_some_iff] at ha'
    subst ha'
    obtain ⟨hok, S, key, K, ht0⟩ := hb
    have hd : Draws a := ⟨hpast, by rw [hseat, ht]; exact (Finset.mem_sdiff.1 hj0).1, by
      rw [ht, ht0]; rw [ht0] at hok; have := hok.2.2.2.1; show K.attempts ≠ 0; omega⟩
    have hrid' : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I :=
      (rid_grows (d := a.transcript) (d' := ⟨a.transcript.task, r :: a.transcript.past⟩) rfl (List.suffix_cons _ _) (by rw [hrid]; rfl)).trans hrid
    have hdr : z.1.drawn (realMode G g) ⟨a.transcript.task, r :: a.transcript.past⟩ = pure z.1 := by
      unfold World.drawn; rw [hrid']; dsimp only; rw [if_pos hlk]
    have hl : c j0 < z.1.runs.length := (List.getElem?_eq_some_iff.1 ha).1
    have hin : ∀ q : (ℕ → Pair) × (later G g).σ, avg ((z.1.settle (realMode G g) (c j0) (heard a r p q.1) k).run q.2)
        (fun y => auditPot t h c y.1.2) = auditPot t h c { z.1 with runs := z.1.runs.set (c j0) (heard a r p q.1) } := by
      intro q
      refine avg_eq_of_support _ _ _ fun y hy => ?_
      obtain ⟨b', h1, h2, h3, h4, h5⟩ := settle_support (realMode G g) z.1 (c j0) (heard a r p q.1) k q.2 y hy
      refine auditPot_frame t h c fun j hj => ?_
      unfold runKey
      rw [h4]
      by_cases e : c j = c j0
      · show Option.map _ ((z.1.runs.set (c j0) _)[c j]?) = Option.map _ ((z.1.runs.set (c j0) _)[c j]?)
        rw [e]; simp only [List.getElem?_set_self hl, Option.map_some]
        refine congrArg some (Prod.ext (by simp [h2]) ?_)
        simp only [World.own, h1, h2, h3, h5]
      · show Option.map _ ((z.1.runs.set (c j0) _)[c j]?) = Option.map _ ((z.1.runs.set (c j0) _)[c j]?)
        rw [List.getElem?_set_ne (Ne.symm e), List.getElem?_set_ne (Ne.symm e)]
        simp only [World.own, h5]
    unfold step
    rw [answer_reply _ _ _ ha hh, hdr, pure_bind, if_pos hd, StateT.run_bind, Tool.Hyb.avg_map]
    change avg (PMF.bind _ _) _ ≤ _
    rw [avg_bind]
    refine (avg_le_avg fun q _ => le_of_eq (hin q)).trans ?_
    have hdt : (took a r).transcript.task = t := ht
    change avg (PMF.map (·, z.2) (PMF.map nth (each 64 fun _ => dither (took a r).transcript.task.roundingRow))) _ ≤ _
    rw [Tool.Hyb.avg_map, Tool.Hyb.avg_map, hdt]
    have hjD : j0 ∈ t.rounders \ drawnSet t c z.1 := by
      refine Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hj0).1, fun hm => ?_⟩
      rcases (Finset.mem_filter.1 hm).2 with hC | ⟨b, hb, h2⟩
      · exact (Finset.mem_sdiff.1 hj0).2 hC
      · rw [ha, Option.mem_some_iff] at hb; subst hb; omega
    have key := potential_draw law t (Task.thin hG hok) (drawnSet t c z.1) (residues t (mixOwn t h c z.1)) hjD
      (fun k' => both (after (2816 * k') (t.plan.additiveShare t j0 (dealOnly t (z.1.own (heard a r p 0))))))
    refine le_trans (le_of_eq ?_) key
    refine congrArg (avg _) (funext fun d => ?_)
    exact pot_after_reply t h c hinv hj0 ha hpast r p (nth d)

theorem pot_inv_step (keeps : Keeps) (planned : Planned) (hG : G.Ok) (t : Task G) (c : Party G → ℕ) (x : Move G)
    (z : St (later G g)) (hinv : PotInv t c z.1) : ∀ q ∈ (step Task.plan (realMode G g) x z).support, PotInv t c q.2.1 := by
  have hK := keeps G Task.plan hG (planned G hG)
  intro q hq
  have hM := hK.2.2 _ _ x z q hq
  refine ⟨hK.2.1 x z.1 (q.1, q.2.1) hinv.1 hM, fun j hj => ?_⟩
  obtain ⟨a, ha, hseat, ht, h1, I, hrid, hlk⟩ := hinv.2 j hj
  obtain ⟨b, hb, bseat, bt, hcase⟩ := moves_run hM ha
  have hpast : a.transcript.past <:+ b.transcript.past := by
    rcases hcase with ⟨hdg, -⟩ | ⟨r, p, v, -, hp, -⟩
    · rw [hdg]
    · rw [hp]; exact List.suffix_cons _ _
  have hr : b.transcript.sid = a.transcript.sid := rid_grows bt hpast (by rw [hrid]; rfl)
  refine ⟨b, hb, bseat.trans hseat, bt.trans ht, le_trans h1 hpast.length_le, I, hr.trans hrid, ?_⟩
  rcases moves_tables' hM with e | ⟨I', T, hI', e⟩
  · show (q.2.1.tables.lookup I).isSome; rw [show q.2.1.tables = z.1.tables from e]; exact hlk
  · show (q.2.1.tables.lookup I).isSome; rw [show q.2.1.tables = (I', T) :: z.1.tables from e, lookup_cons_ne hlk hI']; exact hlk

end MoulinMajority.Find
