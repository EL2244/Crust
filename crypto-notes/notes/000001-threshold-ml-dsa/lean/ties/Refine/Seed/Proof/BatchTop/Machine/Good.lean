import Refine.Seed.Proof.BatchTop.Machine.Early
import Refine.Seed.Proof.BatchTop.Machine.Late
import Refine.Seed.Proof.BatchTop.Machine.Replay
import Refine.Seed.Proof.BatchTop.Machine.Congr
import Refine.Seed.Proof.BatchTop.Machine.Shape

/-! # One round on both sides, and what the game keeps -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Machine

open Aeneas Aeneas.Std varve Classical Finset Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Plan Env Member Body Ctx Step Inbox Got Post Part Point Dealing Slot Host Scene Act active nameOf
  runOf frameOf countedOf seedOf context view under catchUp recorded seedsIn joinsIn trueDeal trueShare trueSlices trueRead
  keyPair capsule streamTo sharing parts dealing checked nodes valuesOf maskedOf extract slices note late)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (Wide rising parties present following packF unpackF setOfPoints words octets numbers sourceOf)
open _root_.Refine.Seed.SessionTop (Block ofBlock toBlock Posts fit vec ringOf ran Ct Vk Msg ctBytes tabled decoded)
open _root_.Refine.Seed.SessionTop.Proof.Machine (Bytes)
open _root_.Refine.Seed.Batch.Proof (Inv Core Many Joined Noted Under)
attribute [local irreducible] rising ofBlock toBlock List.ofFn vec keysWidth ranks squaresList

variable {st : setup.Setup} {G : Given st}

section Bodies
variable {T : Posts} {y : Y G} {known : List (Part F (τ G))} {m m' : Member F (τ G)} {j : F}
theorem gotUp_body (s l x) : (gotUp y.2.2.1 T known m j s l x).1 = bodyUp y.2.2.1 x.id l (bodyA T y m j s l x) := by
  have e : (bodyOf (reading y.2.2.1 T known m) st (proc G j) (bare m) s l x).1 = bodyA T y m j s l x := by
    have h1 := body_is (T := T) (Nm := fun _ => 0) (y := y) (m := m) (μ := m) (j := j) (K := known) (J := fun _ => none)
      (ρ := 0) (jk := fun _ => none) (sk := 0) rfl (u := bare m) rfl (.inr rfl) l (x := x) (x' := x) (s := s) rfl
    exact h1
  unfold gotUp
  dsimp only
  rw [e]
  split
  · rfl
  · split <;> simp only [*]
theorem bodyA_congr (ho : m'.out = m.out) {s : Step} (hs : s.noted) (l x) : bodyA T y m' j s l x = bodyA T y m j s l x :=
  (body_is (T := T) (Nm := fun _ => 0) (y := y) (m := m') (μ := m) (j := j) (K := []) (J := fun _ => none) (ρ := 0)
    (jk := fun _ => none) (sk := 0) rfl (u := bare m') rfl (.inl hs) l rfl).symm.trans
    (body_is (T := T) (Nm := fun _ => 0) (y := y) (m := m) (μ := m) (j := j) (K := []) (J := fun _ => none) (ρ := 0)
      (jk := fun _ => none) (sk := 0) rfl (u := bare m') ho (.inl hs) l rfl)
/-- A dealing that bytes give is in the form of bytes. -/
theorem canon_read {l x d} {u : Dig} (h : bodyUp y.2.2.1 u l (bodyA T y m j .deal l x) = .deal d) :
    Canon y.2.2.1 (committee st \ m.out) l d := by
  unfold bodyA bodyOf at h
  dsimp only at h
  split at h
  · obtain rfl := Body.deal.inj h
    refine ⟨fun i hi => (if_neg hi).trans ?_, fun κ i hi => funext fun c => if_neg hi⟩
    show y.2.2.1 (partIn [] m []) = _
    simp [partIn, partUp]
  · cases h
theorem join_iff {l u} {b : Body F (types st)} : (∃ ek, bodyUp y.2.2.1 u l b = .join ek) ↔ ∃ ek, b = .join ek := by
  cases b <;> simp [bodyUp]
end Bodies

theorem joinsIn_isSome {τ : _root_.Seed.Phase.Types} {q : Plan F τ} {m : Member F τ} {X l} :
    (joinsIn q m X l).isSome ↔ l ∈ active q m ∧ ∃ ek, (X .join l).map (·.1) = some (.join ek) := by
  unfold joinsIn
  split
  · split <;> simp_all
  · simp [*]

theorem inv_fresh {H : Calls} {γ π c} {d : Member F (types st)} (h1 : (start st c).batch = d.batch)
    (h2 : (start st c).out = d.out) (h : d = { batch := d.batch, out := d.out, found := d.found }) : Inv H st γ π c d {} := by
  rw [h, ← h1, ← h2]
  have I := Batch.Proof.inv_start (H := H) (st := st) (γ := γ) (π := π) (c := c)
  exact ⟨⟨rfl, rfl, I.joins, I.posted, I.early, I.framed, I.went, I.unvalued, I.valued, I.values, I.squares, I.squared,
    I.held⟩, fun _ _ _ h => (by cases h), fun _ _ _ => rfl, empty_subset _⟩

variable {T : Posts} {Nm : Names st} {vk : Holder → Vk} {y : Y G}
theorem good_fresh {j : F} {m : Member F (τ G)} (h : m = { batch := m.batch, out := m.out, found := m.found })
    (h1 : G.first ⊆ m.out) (h2 : m.out ⊆ committee st) : Good T Nm y j m {} := by
  have l : m.last = none := by rw [h]
  refine ⟨⟨h1, h2⟩, fun _ => ⟨h, rfl⟩, fun a => absurd l a, fun c a b => inv_fresh a b (by rw [h]; rfl), fun a => ?_,
    fun _ _ _ a => (by cases a), fun _ _ _ => by rw [h], fun _ _ a => ?_, fun _ a => ?_⟩
  · rw [last, show (bare m).last = none from l] at a; cases a
  · rw [h] at a; cases a
  · rw [h] at a; cases a

namespace Setting
variable {S : Setting G} (f : S.Fine)
include f
/-- The invariant of the code's machine, under the round's calls. -/
theorem inv_round : Inv S.H st (ground G) S.π S.c S.d S.t := by
  obtain ⟨ρ, e⟩ := S.H_eq
  rw [show S.d = _ from down_known]
  exact inv_calls rfl e rfl rfl (f.good.inv S.c f.batch f.left)
theorem framed (h : S.m.last = some .deal) : S.m.joins.isSome := by
  have I := inv_round f
  have := I.framed (.inl ((I.posted (by rw [show S.d.last = _ from h]; nofun)).trans h))
  simpa [down, bare] using this

variable (calm : S.Calm) (hb : ¬ (S.m.last ≠ none ∧ Log.entriesFrom S.b 0 = none))
include calm hb
theorem follows : S.Follows := by
  unfold Follows
  rcases hl : S.m.last with _ | s
  · have e1 : S.out = _root_.Seed.Phase.join S.q S.tb S.e S.m := by simp only [out, _root_.Seed.Phase.round, hl]
    have e2 : S.outA = _root_.Seed.Phase.join S.qA (tables S.H st) (env S.H st S.π) S.d := by
      simp only [outA, next, _root_.Seed.Phase.round, show S.d.last = none from hl]
    rw [e1, e2]; exact join_rel f hl
  have hb' : Log.entriesFrom S.b 0 ≠ none := fun a => hb ⟨by simp [hl], a⟩
  have e1 : S.out = stepAt S.q S.tb S.e (notedAt S.q S.m S.i s) S.X S.i s := round_at hl
  have e2 : S.outA = stepAt S.qA (tables S.H st) (env S.H st S.π) (notedAt S.qA S.d S.iA s) S.XA S.iA s :=
    round_at (m := S.d) hl
  have en : notedAt S.qA S.d S.iA s = S.dn (notedAt S.q S.m S.i s) := by
    unfold notedAt
    split
    · exact note_down f calm.repeats hl ‹_›
    · exact (dn_self f).symm
  have hn : S.Noting (notedAt S.q S.m S.i s) := notedAt_eq s
  have plain : ¬ s.noted → notedAt S.q S.m S.i s = S.m := fun a => if_neg a
  rw [en] at e2
  generalize notedAt S.q S.m S.i s = n at e1 e2 hn plain
  unfold stepAt at e1 e2
  by_cases c : ¬ S.q.timely ∧ s.early ∧ _root_.Seed.Phase.Lacking S.q S.e n S.X s
  · rw [if_pos c] at e1
    rw [if_pos ⟨c.1, c.2.1, (lacking_iff f calm hn hl c.2.1).2 c.2.2⟩] at e2
    rw [e1, e2]
    exact follow_rel f calm hn hl (by revert c; cases s <;> simp [Step.early, Step.noted])
  rw [if_neg c] at e1
  rw [if_neg fun a => c ⟨a.1, a.2.1, (lacking_iff f calm hn hl a.2.1).1 a.2.2⟩] at e2
  cases s <;> dsimp only at e1 e2 <;> rw [e2]
  · rw [e1]; exact deal_rel f calm hn hl hb' e1
  · rw [e1]; exact state_rel f calm hn hl
  · rw [e1]; exact spread_rel f calm hn hl
  · rw [e1]; exact gather_rel f calm hn hl hb' e1
  · rw [e1]; exact decide_rel f calm hn hl
  · rw [e1]; exact follow_rel f calm hn hl rfl
  all_goals rw [e1]; try rw [plain (by decide), dn_self f]
  · exact blame_rel f hl calm
  · exact spreadKeys_rel f calm hl
  · exact gatherKeys_rel f calm hl
  · exact show_rel f calm hl
  · rfl

omit calm hb in
theorem notes_out {m' o} (e : S.out = some (m', o)) (hn : m'.last ≠ none) : S.Notes m' := by
  have k : ∀ n : Member F (τ G), m'.seen = n.seen → S.Notes n → S.Notes m' := fun n a b s l => by
    rw [a]; exact b s l
  rcases hl : S.m.last with _ | s
  · exact k S.m (by rw [(round_none hl e).1]) (notes_self f)
  by_cases r : s = .reveal
  · subst r
    rw [(blame_stays ((round_reveal hl).symm.trans e) hn).1]
    exact notes_catchUp f hl
  refine k (notedAt S.q S.m S.i s) ?_ ?_
  · rcases round_shape hl r e with a | ⟨-, a⟩ | ⟨-, a⟩
    · exact a.seen
    · rw [a]
    · rw [a]
  · unfold notedAt
    split
    · exact notes_note f hl ‹_›
    · exact notes_self f

omit calm hb in
/-- The held dealings and the squares keep their form, and the joins stay. -/
theorem forms_out {m' o} (e : S.out = some (m', o)) (hn : m'.last ≠ none) :
    (∀ l, ∀ d ∈ m'.held l, m'.joins.isSome ∧ Canon S.h S.A l d) ∧ (∀ u ∈ m'.squares, ∀ s, square st s = none → u s = 0) ∧
    (S.m.last ≠ some .join → ∀ L ∈ S.m.joins, m'.joins = some L) := by
  have g := f.good
  rcases hl : S.m.last with _ | s
  · rw [(round_none hl e).1]; exact ⟨g.held, g.squares, fun _ _ a => a⟩
  by_cases r : s = .reveal
  · subst r
    rw [(blame_stays ((round_reveal hl).symm.trans e) hn).1]
    obtain ⟨a, d, k, -⟩ := Batch.Proof.catchUp_shape S.q S.m S.i
    have j : ∀ L ∈ S.m.joins, Batch.Proof.joinsAfter S.q S.m S.i = some L := fun L hL => by
      unfold Batch.Proof.joinsAfter
      rw [show S.m.joins = some L from hL]; split <;> rfl
    rw [k]
    refine ⟨fun l d hd => ⟨?_, (g.held l d hd).2⟩, g.squares, fun _ => j⟩
    obtain ⟨L, hL⟩ := Option.isSome_iff_exists.1 (g.held l d hd).1
    show (Batch.Proof.joinsAfter S.q S.m S.i).isSome
    rw [j L hL]; rfl
  have en := notedAt_eq (q := S.q) (m := S.m) (x := S.i) s
  have sh := round_shape hl r e
  dsimp only at sh
  generalize notedAt S.q S.m S.i s = n at en sh
  have n1 : n.joins = S.m.joins := by rw [en]
  have n2 : n.held = S.m.held := by rw [en]
  have n3 : n.squares = S.m.squares := by rw [en]
  rcases sh with a | ⟨rfl, a⟩ | ⟨rfl, a⟩
  · refine ⟨by rw [a.held, a.joins, n1, n2]; exact g.held, fun u hu => ?_, fun _ L hL => a.joins.trans (n1.trans hL)⟩
    rcases a.squares with k | k
    · exact g.squares u (n3 ▸ k ▸ hu)
    · exact fun s hs => decoded_zero (k.symm.trans hu) s hs
  · rw [a]
    exact ⟨fun l d hd => ⟨rfl, (g.held l d (n2 ▸ hd)).2⟩, fun u hu => g.squares u (n3 ▸ hu), fun k => absurd rfl k⟩
  · rw [a]
    refine ⟨fun l d hd => ⟨n1 ▸ framed f hl, ?_⟩, fun u hu => g.squares u (n3 ▸ hu), fun _ L hL => n1.trans hL⟩
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hd
    obtain ⟨-, z, hz⟩ := receive_some hw
    rw [show (view S.q S.m S.i).1 = S.X from rfl, view_up f (by simp [hl])] at hz
    obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.1 hz
    exact canon_read ((gotUp_body ..).symm.trans (congrArg Prod.fst hx))

theorem good_round {m' o} (e : S.out = some (m', o)) : Good S.T S.Nm S.y S.j m' (S.trailTo m') := by
  have R := follows f calm hb
  unfold Follows Rel at R
  rw [e] at R
  obtain ⟨a, oA, eA, r1, r2, -⟩ := R
  have g := f.good
  by_cases hn : m'.last = none
  · obtain ⟨-, -, -, k, -, -, k1, k2⟩ := r1 hn
    rw [show S.trailTo m' = {} from if_pos hn]
    exact good_fresh k (g.out.1.trans k1) k2
  obtain ⟨rfl, b1, b2⟩ := r2 hn
  obtain ⟨u, hu⟩ := f.slice
  obtain ⟨ρ, eH⟩ := S.H_eq
  have N := notes_out f e hn
  obtain ⟨f1, f2, -⟩ := forms_out f e hn
  have I := inv_round f
  have eA' : next S.H st (ground G) S.π S.d S.c S.t (Rust.nats u.val) = some (S.dn m', oA) := by rw [hu]; exact eA
  have I' := I.step u eA' hn
  rw [hu] at I'
  have first : ∀ s l, (S.trailTo m').first s l = (S.t.first s l <|> if (m'.seen s l).isSome then S.P s l else none) :=
    fun s l => by simp only [trailTo, BatchTop.trailTo, if_neg hn]
  refine ⟨b2 ▸ g.out, fun k => absurd k hn, fun _ => ?_, fun c c1 c2 => ?_, Batch.Proof.digits_kept (m := S.d) (m' := S.dn m') eA' hn g.digits,
    fun s l x hx => ?_, fun s l hx => ?_, b2 ▸ f1, f2⟩
  · rw [b1, b2]
    by_cases hl : S.m.last = none
    · obtain ⟨-, k1, k2, k3⟩ := round_none hl e
      exact ⟨k1, k2, q_active S.m ▸ k3⟩
    · exact g.joined hl
  · rw [← dn_trail f N hn]
    exact inv_carry (c1.trans (b1.trans f.batch.symm)) (c2.trans (b2.trans f.left.symm))
      (inv_calls eH rfl b1 b2 (inv_alike (trail_alike f N hn) I'))
  · rw [Option.mem_def, first] at hx
    rcases ht : S.t.first s l with _ | x'
    · rw [ht] at hx
      rcases (N s l).2 ht with k | ⟨x'', k1, k2, -, k3⟩
      · simp [k] at hx
      · rw [k3, show S.P s l = some x'' from k1] at hx
        obtain rfl : x'' = x := by simpa using hx
        exact ⟨_, fun n hn => by rw [b1, b2]; exact own_context f s n hn, by rw [k3, bodyA_congr b2 k2]⟩
    · rw [ht] at hx
      obtain rfl : x' = x := by simpa using hx
      obtain ⟨k, k1, k2⟩ := g.seen s l x' ht
      obtain ⟨-, _, -, -, un⟩ := I.first s l x' ht
      exact ⟨k, fun n hn => by rw [b1, b2]; exact k1 n hn, by rw [(N s l).1 x' ht, k2, bodyA_congr b2 un.noted]⟩
  · rw [first] at hx
    rcases ht : S.t.first s l with _ | x'
    · rcases (N s l).2 ht with k | ⟨x'', k1, -, -, k3⟩
      · exact k
      · rw [ht, k3, show S.P s l = some x'' from k1] at hx
        simp at hx
    · simp [ht] at hx

omit calm hb in
theorem refusal_is {m'} (hl : m'.last ≠ none) :
    silent S.m S.q S.i m' = .inr (.inl (refusal S.H st (ground G) S.π S.d S.c S.t S.b)) := by
  unfold silent refusal
  rw [if_neg hl]
  dsimp only
  have : (S.m.last = some .join ∧ ∀ l ∈ active S.q S.m, (joinsIn S.q S.m (view S.q S.m S.i).1 l).isSome) ↔
      (S.d.last = some .join ∧ ∀ l ∈ activeOf st S.d, (joinsIn S.qA S.d S.XA l).isSome) := by
    refine and_congr_right fun hj => ?_
    have r : S.m.last ≠ some .reveal := by simp [hj]
    have eA : active S.qA S.d = S.A := Batch.Proof.active_planOf ..
    rw [q_active, active_d]
    refine forall₂_congr fun l _ => ?_
    rw [joinsIn_isSome, joinsIn_isSome, eA, q_active]
    refine and_congr_right fun _ => ?_
    rw [view_down f r ⟨_, hj, .inl rfl⟩, show (view S.q S.m S.i).1 = S.X from rfl, view_up f r, Option.map_map]
    rcases S.P .join l with _ | x
    · simp
    · simpa [gotUp_body] using join_iff
  split
  · rw [if_pos (this.1 ‹_›)]
  · rw [if_neg fun a => ‹¬ _› (this.2 a)]
end Setting

theorem good_start (ok : Ok G) (j : F) : Good T Nm y j { out := G.first } {} :=
  good_fresh rfl Subset.rfl ok.2.2.2.2.2.2.2.2.1
/-- A round of an open, good party has a setting, with a carry that is admitted once the member has joined. -/
theorem fine_of (ok : Ok G) {g : Ghost G} {j : F} (h : Good T Nm y j (g.σ.mem j) (g.trail j)) (live : ¬ Closed vk j g.σ)
    (b : Slice U8) (sk : Key) : ∃ c, Setting.Fine (G := G) ⟨T, Nm, vk, y, g, j, Rust.nats b.val, sk, c⟩ ∧
      ((g.σ.mem j).last ≠ none → Admits st (ground G) (proc G j) c) := by
  obtain ⟨c, c1, c2, c3, c4⟩ := carry_exists (vk := vk) ok j (g.σ.mem j).batch h.out.2
  refine ⟨c, ⟨ok, h, Log.Proof.nats_lt _, ⟨b, rfl⟩, live, c1, c2, c3⟩, fun hl => ?_⟩
  obtain ⟨k1, k2, k3⟩ := h.joined hl
  exact c4 k1 k2 k3 h.out.1 (by_contra fun k => live (.inr (.inr (.inr (.inl k)))))
/-- A round of an open party after which nothing has met or been forged. -/
theorem clean_round {g : Ghost G} {cert j} {b : Slice U8} (h1 : ¬ (moved T Nm vk y g cert (.round j b)).met)
    (h2 : ¬ (moved T Nm vk y g cert (.round j b)).forged) (live : ¬ Closed vk j g.σ) :
    ¬ Meets T Nm vk j (Rust.nats b.val) y g ∧ ∀ o ∈ passed T Nm vk g.known (g.σ.mem j) (g.trail j) j (Rust.nats b.val) y,
      o.1.1 ∉ g.σ.exposed → (o.1, o.2.1) ∈ g.signed := by
  have f0 : ¬ g.forged := mt moved_forged h2
  have c : outcome T Nm vk j (Rust.nats b.val) y g ≠ .closed := by
    unfold outcome
    rw [if_neg live]
    split
    · nofun
    · split <;> nofun
  simp only [moved] at h1 h2
  split at h1
  · exact absurd ‹_› c
  all_goals
    rename_i k
    rw [k] at h2
    exact ⟨fun a => h1 (.inr ⟨f0, a⟩), fun o ho a => by_contra fun n => h2 (.inr ⟨o, ho, a, n⟩)⟩
theorem unexposed {cs} {j : F} (live : ¬ Closed vk j (gAfter T Nm vk y cs).σ) : j ∉ (gAfter T Nm vk y cs).σ.exposed :=
  fun a => live (.inr (.inl (exposed_corrupt cs a)))
/-- While nothing has met or been forged, each party's member is good. -/
theorem good_after (ok : Ok G) (cs) (h1 : ¬ (gAfter T Nm vk y cs).met) (h2 : ¬ (gAfter T Nm vk y cs).forged) (j : F) :
    Good T Nm y j ((gAfter T Nm vk y cs).σ.mem j) ((gAfter T Nm vk y cs).trail j) := by
  induction cs with
  | nil => exact good_start ok j
  | cons c cs ih =>
    have g := ih (mt moved_met h1) (mt moved_forged h2)
    rw [gAfter_cons, mNext] at h1 h2 ⊢
    by_cases a : ∃ b, c = .round j b
    swap
    · obtain ⟨k1, k2⟩ := moved_other (T := T) (Nm := Nm) (vk := vk) (y := y) (g := gAfter T Nm vk y cs)
        (cert := fun k => Proof G T vk (rootOf G k)) (c := c) (j := j) fun b e => a ⟨b, e⟩
      rwa [k1, k2]
    obtain ⟨b, rfl⟩ := a
    have mv := moved_round (T := T) (Nm := Nm) (vk := vk) (y := y) (g := gAfter T Nm vk y cs)
      (cert := fun k => Proof G T vk (rootOf G k)) (j := j) (b := b)
    dsimp only at mv
    split at mv
    swap
    · rwa [mv.1, mv.2]
    rename_i m' o ho
    rw [mv.1, mv.2]
    have live : ¬ Closed vk j (gAfter T Nm vk y cs).σ := fun k => by rw [outcome, if_pos k] at ho; cases ho
    obtain ⟨c, f, -⟩ := fine_of ok g live b 0
    obtain ⟨n1, n2⟩ := clean_round h1 h2 live
    have oe := Setting.outcome_eq (S := ⟨T, Nm, vk, y, gAfter T Nm vk y cs, j, Rust.nats b.val, 0, c⟩) live
    rw [show outcome _ _ _ _ _ _ _ = _ from ho] at oe
    split at oe
    · cases oe
    split at oe
    · cases oe
    · cases oe
      exact Setting.good_round f (Setting.calm_of f n1 (unexposed live) n2) ‹_› ‹_›

end Refine.Seed.BatchTop.Proof.Machine
