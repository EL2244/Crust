import ExactSeeds.Robust.Proof.AccountsFit
import ExactSeeds.Robust.Proof.AccountsBookStock
/-! Batches, items and values of the game on points, and what each ask keeps of them. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Acc
open Classical Finset Function Common Engine Setup
open RobustTools (Quad Claim Checks Accounting Veiling Affine Lies veil)
open Shares (Rg Place Wire)
open Protocol (Batch partsOf)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_map leaves_mono)

variable {X : Setup}
/-- The memory follows the batches, and all items that parties hold come from batches on which a preparer is ready. -/
structure Book (m : X.Mem) (st : X.St) : Prop where
  reqs : m.reqs = st.batches.map (·.req)
  passed : ∀ b, m.passed b ↔ Passed st b
  going : ∀ b, Going st b → ∃ g, m.digest b = some g ∧ m.shown g
  offers : ∀ g, m.offers g ≠ none → m.shown g
  known : ∀ g, m.shown g → m.known ≠ none
  stock : Stock X.C st
  parts : ∀ x r, Going st x.1 → reqOf st x.1 = some r → st.values.parts x = r.attempts.getD x.2 default
variable {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type}
theorem Book.start : Book (X := X) (Mem.start _ _) (.start (Held.empty _)) :=
  ⟨rfl, fun _ => ⟨nofun, fun ⟨_, h, _⟩ => by simp [State.start] at h⟩, fun _ ⟨_, h, _⟩ => by simp [State.start] at h,
    fun _ e => (e rfl).elim, nofun, .start _, fun _ _ ⟨_, h, _⟩ => by simp [State.start] at h⟩
theorem Book.level (h : Book m st) (k : Level m m') : Book m' st := by
  obtain ⟨a, -, b, c, d, e, f⟩ := k
  exact ⟨b ▸ h.reqs, f ▸ h.passed, e ▸ d ▸ h.going, c ▸ d ▸ h.offers, a ▸ d ▸ h.known, h.stock, h.parts⟩
theorem Book.calm (h : Book m st) (k : Calm st st') : Book m st' := by
  have s := h.stock.calm k
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := st'
  obtain ⟨rfl, rfl, -⟩ : _ = st.batches ∧ _ = st.values ∧ _ := k
  exact ⟨h.reqs, h.passed, h.going, h.offers, h.known, s, h.parts⟩
theorem Book.req (h : Book m st) (b : ℕ) : m.reqs[b]? = reqOf st b := by rw [h.reqs, List.getElem?_map, reqOf]
theorem few (X : Setup) : #X.C ≤ X.Γ.f := (card_le_card X.fits.corrupt).trans X.G.plus.2.le
theorem out_iff {c w} : m.Out c w ↔ (∀ b ∈ Shares.Wire.batch c w, m.passed b) ∧
    ∀ x, Setup.topName c w = some x → ∃ r ∈ m.reqs[x.1]?, x.2 < r.attempts.length := by
  rcases c with _ | _ | _ <;> cases w <;> simp [Mem.Out, Setup.topName, Shares.Wire.batch]
theorem Book.shown (h : Book m st) {b} (p : Passed st b) : ∃ g, m.digest b = some g ∧ m.shown g := h.going b (h.stock.batches.passed p)
/-- The parts of an attempt of a batch that has passed. -/
theorem Book.attempt (h : Book m st) {x : Name} {r} (p : Passed st x.1) (hr : reqOf st x.1 = some r) (l : x.2 < r.attempts.length) :
    Passed st r.attempts[x.2].1.1 ∧ Passed st r.attempts[x.2].2.1 :=
  ⟨h.stock.part (k := .kept) (few X) p hr (List.mem_map_of_mem (List.getElem_mem l)),
    h.stock.part (k := .fresh) (few X) p hr (List.mem_map_of_mem (List.getElem_mem l))⟩

/-- The asks of runs and audits to the rules. -/
def Mild : Robust.Ask X.Γ X.ρ → Prop
  | .start .. | .reply .. | .audit .. | .closeRun .. | .restart _ => True
  | _ => False
theorem Book.soft (h : Book m st) {y} (q : Soft y) : Leaves (fun r => Book m r.2 ∧ r.2.values = st.values) (rulesOf X Q R y st) :=
  leaves_mono (calm_memory q st) fun _ k => ⟨h.calm k, k.2.1⟩
theorem Book.rules (h : Book m st) {y} (q : Mild y) : Leaves (fun r => Book m r.2 ∧ r.2.values = st.values) (rulesOf X Q R y st) :=
  h.soft (by cases y <;> first | exact q | trivial)
theorem Book.pinned (h : Book m st) {i r} (k : MayStart st i r) (l g) : Pinned m (m.first r l g) := by
  intro a (ha : a < r.attempts.length)
  obtain ⟨p, q, hq, lt⟩ := h.stock.ready i _ (k.2.2.2.2.2.2.1 _ (List.getElem_mem ha))
  have e : (m.first r l g).seen a = ⟨r.attempts[a], q.attempts[r.attempts[a].2].1, q.attempts[r.attempts[a].2].2, default,
      m.tag r.attempts[a], l.getD a (Classical.arbitrary _), r.slot a, [], 0, ∅, 0, Classical.arbitrary _, 0⟩ := by
    simp only [Mem.first, List.getElem?_eq_getElem ha, Option.bind_some, h.req, hq, List.getElem?_eq_getElem lt, Option.getD_some,
      Option.map_some]
  refine ⟨fun c w ⟨o, t⟩ => out_iff.2 ⟨fun b hb => ?_, fun x hx => ?_⟩, ?_⟩
  · rcases o with o | ⟨x, hx, o⟩
    · rw [o] at hb; cases hb
    obtain rfl : x.1 = b := Option.some.inj (o.symm.trans hb)
    rw [h.passed]
    rw [e] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact p
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (h.attempt p hq lt).1
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (h.attempt p hq lt).2
    · exact h.stock.held i .gate x (by simp [k.2.2.2.2.2.2.2.1 x hx])
  · obtain rfl := t x hx
    rw [e]
    exact ⟨q, (h.req _).trans hq, lt⟩
  · obtain ⟨d, hd, s⟩ := h.shown p
    rw [e]
    simpa only [Mem.tag, hd, Option.getD_some] using s
theorem Book.starts (h : Book m st) (i r) : Leaves (fun z => z.1 = .done →
    i ∉ X.C ∧ r.attempts.Nodup ∧ m.known ≠ none ∧ ∀ l g, Pinned m (m.first r l g)) (rulesOf X Q R (.start i r) st) := by
  simp only [memory, host]
  by_cases k : i ∉ X.G.corrupt ∧ MayStart st i r
  · refine leaves_all (fun _ _ => ⟨k.1, k.2.2.2.2.1, ?_, h.pinned k.2⟩) _
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ k.2.2.2.1
    obtain ⟨d, -, s⟩ := h.shown (h.stock.ready i x (k.2.2.2.2.2.2.2.1 x hx)).1
    exact h.known d s
  · rw [if_neg k]; exact nofun
theorem audits (st : X.St) (i l) : Leaves (fun z => z.1 = .done → i ∉ X.C ∧ (st.party i).MayAudit l) (rulesOf X Q R (.audit i l) st) := by
  simp only [memory, host]
  split_ifs with k
  exacts [fun _ => k, nofun]

/-! ## Asks on batches -/

/-- A step that keeps the streams, and the values and named points of all fixed wires. -/
theorem kept_of (k : m'.known = m.known) (s : m'.shown = m.shown) (o : ∀ c w, m.Out c w → m'.Out c w ∧
    Shares.Wire.value X.A X.s st'.values c w = Shares.Wire.value X.A X.s st.values c w ∧ ∀ l, m'.named l c w = m.named l c w) :
    Kept m st m' st' := fun n =>
  have e : m'.streams = m.streams := by rw [Mem.streams, k, Mem.streams]
  ⟨k ▸ n, o, fun _ x => ⟨s ▸ x, e ▸ rfl, fun _ => e ▸ rfl⟩, e ▸ rfl, e ▸ rfl, e ▸ rfl, e ▸ rfl⟩
theorem Book.spoil (h : Book m st) (b) : Leaves (fun r => Book m r.2 ∧ r.2.values = st.values) (rulesOf X Q R (.spoil b) st) := by
  simp only [memory, host]; split
  · rename_i r e
    have q := reqs_set (B' := ⟨r, true, true, false⟩) e rfl
    refine ⟨⟨h.reqs.trans q.symm, fun c => (h.passed c).trans (flag_same (·.passed) e (by rfl)).symm,
      fun c g => h.going c ((flag_same (·.going) e (by rfl)).1 g), h.offers, h.known,
      h.stock.fixed (cap := 0) (E := fun _ _ _ => 0) (T := fun _ _ => 0) (.spoil b r _ e) rfl, fun x r' g hr => ?_⟩, rfl⟩
    refine h.parts x r' ((flag_same (·.going) e (by rfl)).1 g) ?_
    rwa [reqOf, ← List.getElem?_map, ← q, List.getElem?_map]
  · exact ⟨h, rfl⟩
theorem Book.join (h : Book m st) (i b) : Leaves (fun r => Book m r.2 ∧ r.2.values = st.values) (rulesOf X Q R (.join i b) st) := by
  simp only [memory, host]; split
  · split_ifs with k
    · exact ⟨⟨h.reqs, h.passed, h.going, h.offers, h.known, h.stock.join ‹_› k.1 k.2, h.parts⟩, rfl⟩
    · exact ⟨h, rfl⟩
  · exact ⟨h, rfl⟩
theorem Book.name (h : Book m st) (r) : Book { m with reqs := m.reqs ++ [r] } { st with batches := st.batches ++ [⟨r, false, false, false⟩] } := by
  have n : Next X.C 0 (fun _ _ _ => 0) (fun _ _ => 0) st _ := .name r
  refine ⟨by simp [h.reqs], fun c => (h.passed c).trans (flag_name (·.passed) (by rfl)).symm, fun c g => h.going c ((flag_name (·.going) (by rfl)).1 g),
    h.offers, h.known, h.stock.fixed n rfl, fun x r' g hr => ?_⟩
  have g' : Going st x.1 := (flag_name (·.going) (by rfl)).1 g
  obtain ⟨B, hB, -⟩ := id g'
  exact h.parts x r' g' ((reqOf_eq hB).trans ((n.keeps.req (reqOf_eq hB)).symm.trans hr))
theorem kept_name (r) (e : st'.values = st.values) : Kept m st { m with reqs := m.reqs ++ [r] } st' :=
  kept_of rfl rfl fun c w o => ⟨out_iff.2 ⟨(out_iff.1 o).1, fun x hx =>
    let ⟨q, hq, l⟩ := (out_iff.1 o).2 x hx
    ⟨q, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hq).1).trans hq, l⟩⟩, by rw [e], fun _ => rfl⟩
theorem Book.offer (h : Book m st) (g y) : Book (m.offer g y) st ∧ Kept m st (m.offer g y) st := by
  have up {d} (s : m.shown d) : update m.shown g True d := by by_cases e : d = g <;> simp [e, s]
  refine ⟨⟨h.reqs, h.passed, fun b k => (h.going b k).imp fun _ e => ⟨e.1, up e.2⟩, fun d k => ?_, fun _ _ => nofun, h.stock, h.parts⟩,
    fun _ => ⟨nofun, fun c w o => ⟨out_iff.2 (out_iff.1 o), rfl, fun _ => rfl⟩, fun x s => ⟨up s, ?_, fun _ => ?_⟩, rfl, rfl, rfl, rfl⟩⟩
  · by_cases e : d = g
    · simp [Mem.offer, e]
    · exact up (h.offers d (by simpa [Mem.offer, e] using k))
  · exact if_neg fun e => e.2 (e.1 ▸ s)
  · exact if_neg fun e => e.2 (e.1 ▸ s)
/-- The value of a wire reads the values under its name, and a bit of `w₁` reads the nonce of its attempt. -/
theorem value_same {v v' : Held X.ρ} {c w} (e : ∀ x : Name, Shares.Wire.batch c w = some x.1 → v'.kept x = v.kept x ∧ v'.fresh x = v.fresh x ∧
      v'.gate x = v.gate x ∧ v'.parts x = v.parts x ∧ v'.slot x = v.slot x)
    (t : ∀ x, Setup.topName c w = some x → Shares.Wire.batch c w = some x.1 → v'.nonce x = v.nonce x) :
    Shares.Wire.value X.A X.s v' c w = Shares.Wire.value X.A X.s v c w := by
  rcases c with _ | _ | _ <;> cases w <;> simp only [Shares.Wire.value]
  all_goals first | rw [t _ rfl rfl] | rw [(e _ rfl).2.2.2.2] | rw [(e _ rfl).1] | rw [(e _ rfl).2.1] | rw [(e _ rfl).2.2.1]
theorem Book.go (h : Book m st) {g} (s : m.shown g) (b z n) : Leaves (fun r => if r.1 = .done then
      Book { m with digest := update m.digest b (some g) } r.2 ∧ Kept m st { m with digest := update m.digest b (some g) } r.2 else r.2 = st)
    (rulesOf X Q R (.go b z n) st) := by
  have no : Leaves (fun r : Robust.Answer X.ρ × X.St => if r.1 = .done then Book { m with digest := update m.digest b (some g) } r.2 ∧
      Kept m st { m with digest := update m.digest b (some g) } r.2 else r.2 = st) (pure (.refused, st) : Prog Q R _) := (if_neg nofun).mpr rfl
  simp only [memory, host]; split
  swap
  · exact no
  rename_i B e
  split_ifs with k
  swap
  · exact no
  refine leaves_bind (go_values X.A b B.req z n st.values) fun v hv => (if_pos rfl).mpr ?_
  have nx : Next X.C X.cap (fun _ _ _ => 0) (fun _ _ => 0) st _ := .go b B v ⟨e, k.1, k.2.1, k.2.2.1, k.2.2.2.1⟩
  have q := reqs_set (B' := { B with going := true }) e rfl
  have off {c} (p : Passed st c) : c ≠ b := by
    rintro rfl
    obtain ⟨D, hD, d⟩ := h.stock.batches.passed p
    obtain rfl : D = B := Option.some.inj (hD.symm.trans e)
    simp [k.1] at d
  refine ⟨⟨h.reqs.trans q.symm, fun c => (h.passed c).trans (flag_same (·.passed) e (by rfl)).symm, fun c k' => ?_, h.offers, h.known,
    h.stock.fixed nx rfl, fun x r k' hr => ?_⟩, kept_of rfl rfl fun c w o => ⟨out_iff.2 (out_iff.1 o), ?_, fun _ => rfl⟩⟩
  · by_cases d : c = b
    · exact ⟨g, by simp [d], s⟩
    · simpa only [update_of_ne d] using h.going c ((if_neg d).mp ((flag_set (·.going) e).1 k'))
  · have hr : reqOf st x.1 = some r := by rwa [reqOf, ← List.getElem?_map, ← q, List.getElem?_map]
    by_cases d : x.1 = b
    · obtain rfl : B.req = r := Option.some.inj ((reqOf_eq e).symm.trans (d ▸ hr))
      exact hv.2 x d
    · exact (hv.1 x d).2.2.2.1.trans (h.parts x r ((if_neg d).mp ((flag_set (·.going) e).1 k')) hr)
  · obtain ⟨o, t⟩ := out_iff.1 o
    refine value_same (fun x hx => hv.1 x (off ((h.passed _).1 (o _ hx)))) fun x hx d => ?_
    obtain ⟨r, hr, l⟩ := t x hx
    have p := (h.passed _).1 (o _ d)
    have hr : reqOf st x.1 = some r := (h.req _).symm.trans hr
    have pt := h.parts x r (h.stock.batches.passed p) hr
    rw [List.getD_eq_getElem _ _ l] at pt
    rw [Held.nonce, Held.nonce, (hv.1 x (off p)).2.2.2.1, pt, (hv.1 _ (off (h.attempt p hr l).1)).1, (hv.1 _ (off (h.attempt p hr l).2)).2.1]
/-- The memory after a verdict. -/
def judged (m : X.Mem) (b : ℕ) (ready : Bool) (y : X.G.H → X.G.Wires) : X.Mem :=
  if ready ∧ ¬ m.passed b then { m.name (some b) y with passed := update m.passed b True } else m
theorem Book.verdict (h : Book m st) (i b ready y) : Leaves (fun r => if r.1 = .done then
      Book (judged m b ready y) r.2 ∧ Kept m st (judged m b ready y) r.2 else r.2 = st) (rulesOf X Q R (.verdict i b ready) st) := by
  have no : Leaves (fun r : Robust.Answer X.ρ × X.St => if r.1 = .done then Book (judged m b ready y) r.2 ∧
      Kept m st (judged m b ready y) r.2 else r.2 = st) (pure (.refused, st) : Prog Q R _) := (if_neg nofun).mpr rfl
  simp only [memory, host]; split
  swap
  · exact no
  rename_i B e
  split_ifs with k
  swap
  · exact no
  refine (if_pos rfl).mpr ?_
  have q := reqs_set (B' := { B with passed := B.passed || ready }) e rfl
  have s := h.stock.verdict e k.1 k.2.1 k.2.2
  have ps : Passed st b ↔ B.passed = true := by simp [Passed, e]
  have core {m' : X.Mem} (a : m'.reqs = m.reqs) (d : m'.digest = m.digest) (sh : m'.shown = m.shown) (o : m'.offers = m.offers)
      (kn : m'.known = m.known) (p : ∀ c, m'.passed c ↔ if c = b then (B.passed || ready) = true else m.passed c) :
      Book m' { put st i ((st.party i).verdict b B.req ready) with batches := st.batches.set b { B with passed := B.passed || ready } } := by
    refine ⟨a.trans (h.reqs.trans q.symm), fun c => (p c).trans ((flag_set (·.passed) e).trans ?_).symm,
      fun c g => d ▸ sh ▸ h.going c ((flag_same (·.going) e (by rfl)).1 g), o ▸ sh ▸ h.offers, kn ▸ sh ▸ h.known, s, fun x r g hr => ?_⟩
    · rw [h.passed c]; rfl
    · exact h.parts x r ((flag_same (·.going) e (by rfl)).1 g) (by rwa [reqOf, ← List.getElem?_map, ← q, List.getElem?_map])
  unfold judged
  split_ifs with n
  · refine ⟨core rfl rfl rfl rfl rfl fun c => ?_, kept_of rfl rfl fun c w o => ⟨out_iff.2 ⟨fun d hd => ?_, (out_iff.1 o).2⟩, rfl, fun l => ?_⟩⟩
    · by_cases d : c = b <;> simp [d, n.1]
    · have := (out_iff.1 o).1 d hd
      by_cases d' : d = b <;> simp [d', this]
    · exact if_neg fun d => n.2 ((out_iff.1 o).1 b d)
  · refine ⟨core rfl rfl rfl rfl rfl fun c => ?_, kept_of rfl rfl fun c w o => ⟨o, rfl, fun _ => rfl⟩⟩
    split_ifs with d
    · subst d
      rw [h.passed, ps] at n ⊢
      cases ready <;> simp_all
    · rfl

/-- The asks on streams, batches and items. -/
def Clerical : X.G.Ask X.ρ → Prop
  | .plain (.closeRun ..) | .plain (.restart _) | .start .. | .audit .. | .reply .. | .account .. | .answer .. => False
  | _ => True
theorem lifted {P : Robust.Answer X.ρ × X.St → Prop} {y} (p : Leaves P (rulesOf X Q R y st)) (oracle : (z : X.G.Hash) → Prog Q R z.Ans) (tl) :
    Leaves (fun r => P (r.1, r.2.1) ∧ r.2.2 = tl) ((holders μ oracle).rules y (st, tl)) := leaves_map p fun _ k => ⟨k, rfl⟩
theorem Book.front (h : Book m st) {y} (q : Clerical y) (up : (y : Q₀) → Prog Q R (R₀ y)) (oracle : (z : X.G.Hash) → Prog Q R z.Ans) (tl) :
    Leaves (fun r => Book r.2.1 r.2.2.1 ∧ Kept m st r.2.1 r.2.2.1 ∧ r.2.1.tasks = m.tasks ∧ r.2.1.ended = m.ended ∧
      r.2.1.trail = m.trail ∧ r.2.1.proved = m.proved ∧ r.2.1.signed = m.signed ∧ r.2.2.2 = tl)
      (Engine.front up oracle (fun y => pure (X.H y)) X.pk (holders μ oracle) (.inr y) (m, st, tl)) := by
  have still {st' : X.St} (e : st'.values = st.values) : Kept m st m st' := kept_of rfl rfl fun _ _ o => ⟨o, by rw [e], fun _ => rfl⟩
  have no : Book m st ∧ Kept m st m st ∧ m.tasks = m.tasks ∧ m.ended = m.ended ∧ m.trail = m.trail ∧ m.proved = m.proved ∧
    m.signed = m.signed ∧ tl = tl := ⟨h, still rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases y with
  | start | audit | reply | account | answer => exact q.elim
  | fix known key =>
    simp only [Engine.front]
    split_ifs with k
    · exact ⟨⟨h.reqs, h.passed, h.going, h.offers, fun _ _ => nofun, h.stock, h.parts⟩, fun n => (n k).elim, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact no
  | plain y =>
    cases y with
    | closeRun | restart => exact q.elim
    | approve | closeAttempt | drop =>
      exact leaves_map (lifted (h.soft (by trivial)) oracle tl) fun _ k => ⟨k.1.1, still k.1.2, rfl, rfl, rfl, rfl, rfl, k.2⟩
    | spoil b => exact leaves_map (lifted (h.spoil b) oracle tl) fun _ k => ⟨k.1.1, still k.1.2, rfl, rfl, rfl, rfl, rfl, k.2⟩
    | join i b =>
      refine leaves_map (lifted (h.join i b) oracle tl) fun _ ⟨k, q⟩ => ⟨⟨k.1.reqs, k.1.passed, k.1.going, fun g n => h.offers g ?_,
        k.1.known, k.1.stock, k.1.parts⟩, kept_of rfl rfl fun _ _ o => ⟨out_iff.2 (out_iff.1 o), congrArg (Shares.Wire.value _ _ · _ _) k.2,
        fun _ => rfl⟩, rfl, rfl, rfl, rfl, rfl, q⟩
      exact fun e => n (by simp [e])
    | name r => exact ⟨h.name r, kept_name r rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | _ => exact no
  | offer y =>
    simp only [Engine.front]
    split_ifs
    · exact no
    · exact fun g => ⟨(h.offer g y).1, (h.offer g y).2, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | go g =>
    simp only [Engine.front]
    rcases e : m.offers g with _ | y
    · exact no
    refine leaves_bind (lifted (h.go (h.offers g (by simp [e])) y.b y.z y.named) oracle tl) ?_
    rintro ⟨z, st', _⟩ ⟨k, rfl⟩
    cases z
    case done => exact ⟨((if_pos rfl).mp k).1, ((if_pos rfl).mp k).2, rfl, rfl, rfl, rfl, rfl, rfl⟩
    all_goals
      obtain rfl : st' = st := (if_neg nofun).mp k
      exact no
  | verdict i b ready y =>
    simp only [Engine.front]
    refine leaves_bind (lifted (h.verdict i b ready y) oracle tl) ?_
    rintro ⟨z, st', _⟩ ⟨k, rfl⟩
    cases z
    case done =>
      refine ⟨((if_pos rfl).mp k).1, ((if_pos rfl).mp k).2, ?_⟩
      dsimp only
      split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    all_goals
      obtain rfl : st' = st := (if_neg nofun).mp k
      exact no
end ExactSeeds.Robust.Proof.Acc
