import ExactSeeds.Robust.Proof.ProgressTurnedFlat
import ExactSeeds.Proof.OneJoin
import ExactSeeds.Proof.RunsClaimsLoop
/-! Progress: the nonce of an attempt is drawn after its message is fixed. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open LowerBounds.Exact (fixedHash)
open scoped ENNReal

variable {X : Setup}
/-- Batch `b` has gone on with one new part of each kind, and these parts are turned down on the message of its first offer, which lies in `M`. -/
def Missed (b : ℕ) (M : Set Bytes) (L : Trace X) (m : X.Mem) (h : Held X.ρ) : Prop := m.digest b ≠ none ∧
  (∃ q, m.reqs[b]? = some q ∧ q.kept = 1 ∧ q.fresh = 1) ∧
  ∃ msg ∈ M, L.asked.lookup b = some msg ∧ Turned X msg (join (h.kept (b, 0)) (h.fresh (b, 0)))

namespace Flat
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_map leaves_mono)
open ExactSeeds.Proof.Loop (capped capped_eq law_pure law_sample_seq)
variable {μ : X.G.Streams} {b : ℕ} {M : Set Bytes} {p : ℝ≥0∞} {L L' : Trace X} {m m' : X.Mem} {st st' : X.St}
/-- The memory follows the requests, and a batch with a digest or an offer has a message. -/
structure Fixed (b : ℕ) (L : Trace X) (m : X.Mem) (st : X.St) : Prop where
  reqs : m.reqs = st.batches.map (·.req)
  going : m.digest b ≠ none → Going st b ∧ L.asked.lookup b ≠ none
  offers : ∀ g y, m.offers g = some y → y.b = b → L.asked.lookup b ≠ none
/-- The potential. -/
def level (b : ℕ) (M : Set Bytes) (p : ℝ≥0∞) (L : Trace X) (m : X.Mem) (h : Held X.ρ) : ℝ≥0∞ :=
  if m.digest b = none then p else ind (Missed b M L m h)
theorem note_asked (L : Trace X) (q y) : ∃ l, (L.note q y).asked = L.asked ++ l := by
  unfold Trace.note
  split <;> first | exact ⟨_, rfl⟩ | exact ⟨[], (List.append_nil _).symm⟩
theorem lookup_more {l l' : List (ℕ × Bytes)} (h : l.lookup b ≠ none) : (l ++ l').lookup b = l.lookup b := by
  obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 h
  rw [List.lookup_append, e, Option.some_or]
/-- A step that keeps the digest, the request and the parts of the batch does not raise the potential. -/
theorem level_le (k : Fixed b L m st) {l} (a : L'.asked = L.asked ++ l) (d : m'.digest b = m.digest b) {l'} (r : m'.reqs = m.reqs ++ l')
    {h' : Held X.ρ} (v : h'.kept (b, 0) = st.values.kept (b, 0) ∧ h'.fresh (b, 0) = st.values.fresh (b, 0)) :
    level b M p L' m' h' ≤ level b M p L m st.values := by
  unfold level
  rw [d]
  split_ifs with c
  · exact le_rfl
  obtain ⟨⟨B, hB, -⟩, lk⟩ := k.going c
  have lt : b < m.reqs.length := by rw [k.reqs, List.length_map]; exact (List.getElem?_eq_some_iff.1 hB).1
  refine ind_mono fun ⟨_, q, msg, hm, e, t⟩ => ⟨c, ?_, msg, hm, ?_, ?_⟩
  · rwa [r, List.getElem?_append_left lt] at q
  · rwa [a, lookup_more lk] at e
  · rwa [v.1, v.2] at t
theorem Fixed.still (k : Fixed b L m st) {l} (a : L'.asked = L.asked ++ l) {r} (s : Still m st r) : Fixed b L' r.2.1 r.2.2.1 :=
  have more (h : L.asked.lookup b ≠ none) : L'.asked.lookup b ≠ none := by rwa [a, lookup_more h]
  ⟨s.2.1.trans (k.reqs.trans s.2.2.2.2.1.symm), fun h => ((k.going (s.1 ▸ h)).imp (s.2.2.2.2.2 b) more),
    fun g y e c => more (k.offers g y (s.2.2.1 g y e) c)⟩

/-- A fresh nonce is turned down with the chance that a pass fails. -/
theorem turned_le {msg} (hp : LowerBounds.Exact.law (digest (fixedHash X.H) (.of X.a (image X.a.2 X.s)) msg >>=
      ExactSeeds.Completes.cappedPass (fixedHash X.H) X.Γ.σ X.a.2 X.s) none ≤ p) :
    (mean (nonce 3) fun k => mean (nonce 2) fun f => ind (Turned X msg (join k f))) ≤ p := by
  obtain ⟨mu, e⟩ : ∃ mu, digest (fixedHash X.H) (.of X.a (image X.a.2 X.s)) msg = pure mu := ⟨_, rfl⟩
  rw [← ExactSeeds.Proof.One.mean_nonce_join fun y => ind (Turned X msg y)]
  refine le_trans ?_ hp
  simp only [e, pure_bind, ExactSeeds.Completes.cappedPass, capped_eq, law_sample_seq, law_pure]
  rw [← mean_ind_eq, mean_bind]
  refine mean_mono _ fun y _ => (ind_mono fun t => ?_).trans (Eq.ge (mean_pure _ _))
  have c := capped_eq X.H X.Γ.σ X.a.2 X.s mu y
  split_ifs at c with o
  · exact (Prog.ret.inj c).symm
  · have t := t.resolve_right o
    rw [stock, e, pure_bind, c] at t
    exact Prog.ret.inj t
theorem mean_one {Q σ α β : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (l : PMF α) (d : α) (f : (ℕ → α) → Prog Q R β) (s : σ)
    (φ : β × σ → ℝ≥0∞) (ψ : α → ℝ≥0∞) (k : ∀ v, mean (lawWith h (f v) s) φ ≤ ψ (v 0)) :
    mean (lawWith h (several 1 l d >>= f) s) φ ≤ mean l ψ := by
  simp only [several, each, bind_assoc, pure_bind, map_bind, map_pure, mean_lawWith_sample_seq]
  exact mean_mono _ fun x _ => k _

variable (hp : ∀ msg ∈ M, LowerBounds.Exact.law (digest (fixedHash X.H) (.of X.a (image X.a.2 X.s)) msg >>=
  ExactSeeds.Completes.cappedPass (fixedHash X.H) X.Γ.σ X.a.2 X.s) none ≤ p)
include hp
theorem go_le (k : Fixed b L m st) (g tl T) : Leaves (fun r => Fixed b L r.2.1 r.2.2.1) (real X μ (.inr (.go g)) (m, st, tl)) ∧
    mean (lawWith (ro X.G.uniform) (real X μ (.inr (.go g)) (m, st, tl)) T) (fun r => level b M p L r.1.2.1 r.1.2.2.1.values) ≤
      level b M p L m st.values := by
  have no : Leaves (fun r => Fixed b L r.2.1 r.2.2.1) (pure (Engine.Answer.refused, m, st, tl) : Prog X.G.Hash Hash.Ans (X.G.Answer X.ρ × Real X)) ∧
      mean (lawWith (ro X.G.uniform) (pure (Engine.Answer.refused, m, st, tl) : Prog X.G.Hash Hash.Ans (X.G.Answer X.ρ × Real X)) T)
        (fun r => level b M p L r.1.2.1 r.1.2.2.1.values) ≤ level b M p L m st.values := ⟨k, (mean_pure _ _).le⟩
  simp only [real, front, parties, memory, host]
  rcases e : m.offers g with _ | y
  · exact no
  dsimp only
  rcases e' : st.batches[y.b]? with _ | B
  · exact no
  dsimp only
  split_ifs with c
  swap
  · exact no
  have lt := (List.getElem?_eq_some_iff.1 e').1
  simp only [map_bind, map_pure, bind_assoc, pure_bind]
  have vals := Acc.go_values (Q := X.G.Hash) (R := Hash.Ans) (s := X.s) X.A y.b B.req y.z y.named st.values
  refine ⟨leaves_then fun v => ⟨k.reqs.trans (Acc.reqs_set e' (by rfl)).symm, fun d => ?_, k.offers⟩, ?_⟩
  · by_cases n : b = y.b
    · subst n
      exact ⟨⟨_, List.getElem?_set_self lt, rfl⟩, k.offers g y e rfl⟩
    · obtain ⟨⟨D, hD, q⟩, lk⟩ := k.going (by simpa [n] using d)
      exact ⟨⟨D, (List.getElem?_set_ne (Ne.symm n)).trans hD, q⟩, lk⟩
  by_cases n : b = y.b
  swap
  · rw [mean_lawWith_seq]
    refine mean_le _ fun r hr => (mean_pure _ _).le.trans
      (level_le (m' := { m with digest := update m.digest y.b (some g) }) k (List.append_nil _).symm (update_of_ne n ..) (List.append_nil _).symm ?_)
    have := (lawWith_leaves vals T r hr).1 (b, 0) n
    exact ⟨this.1, this.2.1⟩
  subst n
  have none : m.digest y.b = none := by_contra fun d => by
    obtain ⟨D, hD, q⟩ := (k.going d).1
    obtain rfl : D = B := Option.some.inj (hD.symm.trans e')
    simp [c.1] at q
  have req : m.reqs[y.b]? = some B.req := by rw [k.reqs, List.getElem?_map, e']; rfl
  rw [level, if_pos none]
  by_cases w : B.req.kept = 1 ∧ B.req.fresh = 1 ∧ ∃ msg ∈ M, L.asked.lookup y.b = some msg
  swap
  · rw [mean_lawWith_seq]
    refine mean_le _ fun r _ => (mean_pure _ _).le.trans ((if_neg (by simp)).le.trans ((ind_neg ?_).le.trans zero_le))
    rintro ⟨-, ⟨q, hq, a⟩, msg, hm, lk, -⟩
    obtain rfl : B.req = q := Option.some.inj (req.symm.trans hq)
    exact w ⟨a.1, a.2, msg, hm, lk⟩
  obtain ⟨w₁, w₂, msg, hm, lk⟩ := w
  refine le_trans ?_ (turned_le (hp msg hm))
  simp only [trueValues, w₁, w₂, bind_assoc, pure_bind]
  refine mean_one _ _ _ _ _ _ _ fun kp => mean_one _ _ _ _ _ _ _ fun f => mean_le _ fun r hr => ?_
  refine lawWith_leaves (P := fun r : X.G.Answer X.ρ × Real X => level y.b M p L r.2.1 r.2.2.1.values ≤ ind (Turned X msg (join (kp 0) (f 0))))
    (leaves_then fun _ => leaves_then fun _ => leaves_then fun _ => ?_) T r hr
  refine (if_neg (by simp)).le.trans (ind_mono ?_)
  rintro ⟨-, -, msg', -, lk', t⟩
  obtain rfl : msg = msg' := Option.some.inj (lk.symm.trans lk')
  simpa using t
theorem ask_le (k : Fixed b L m st) (q tl T) : Leaves (fun r => Fixed b (L.note q r.1) r.2.1 r.2.2.1) (real X μ (.inr q) (m, st, tl)) ∧
    mean (lawWith (ro X.G.uniform) (real X μ (.inr q) (m, st, tl)) T) (fun r => level b M p (L.note q r.1.1) r.1.2.1 r.1.2.2.1.values) ≤
      level b M p L m st.values := by
  have both (h : Leaves (fun r => Fixed b (L.note q r.1) r.2.1 r.2.2.1 ∧ level b M p (L.note q r.1) r.2.1 r.2.2.1.values ≤
      level b M p L m st.values) (real X μ (.inr q) (m, st, tl))) :=
    And.intro (leaves_mono h fun _ => And.left) (mean_le _ fun r hr => (lawWith_leaves (h := ro X.G.uniform) h T r hr).2)
  by_cases c : Plain q
  · refine both (leaves_mono (real_still c tl) fun r s => ?_)
    obtain ⟨l, a⟩ := note_asked L q r.1
    exact ⟨k.still a s, level_le k a (congrFun s.1 b) (s.2.1.trans (List.append_nil _).symm) (by rw [s.2.2.2.1]; exact ⟨rfl, rfl⟩)⟩
  cases q
  case go g => exact go_le hp k g tl T
  case offer y =>
    refine both ?_
    simp only [real, front]
    split_ifs
    · exact ⟨k, le_rfl⟩
    have more (h : L.asked.lookup b ≠ none) : (L.asked ++ [(y.b, L.last)]).lookup b ≠ none := by rwa [lookup_more h]
    refine fun g => ⟨⟨k.reqs, fun h => (k.going h).imp_right more, fun d z e c => ?_⟩,
      level_le (m' := m.offer g y) k rfl rfl (List.append_nil _).symm ⟨rfl, rfl⟩⟩
    by_cases n : d = g
    · obtain rfl : y = z := by simpa [Mem.offer, n] using e
      subst c
      change (L.asked ++ [(y.b, L.last)]).lookup y.b ≠ none
      rw [List.lookup_append]
      cases L.asked.lookup y.b <;> simp
    · exact more (k.offers d z (by simpa [Mem.offer, n] using e) c)
  case plain y =>
    cases y
    case name r =>
      refine both ⟨⟨by simp [k.reqs], fun h => (k.going h).imp_left fun ⟨B, e, d⟩ => ⟨B, ?_, d⟩, k.offers⟩,
        level_le (m' := { m with reqs := m.reqs ++ [r] }) k (List.append_nil _).symm rfl rfl ⟨rfl, rfl⟩⟩
      exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e
    all_goals exact (c trivial).elim
  all_goals exact (c trivial).elim
theorem run_le {α : Type} (B : Planner X α) {s : Real X} (k : Fixed b L s.1 s.2.1) (T : X.Tb) :
    mean (lawWith (ro X.G.uniform) ((B.serve (watch X) L).serve (real X μ) s) T)
      (fun r => ind (Missed b M r.1.1.2 r.1.2.1 r.1.2.2.1.values)) ≤ level b M p L s.1 s.2.1.values := by
  induction B generalizing L s T with
  | ret a =>
    refine (mean_pure _ _).le.trans ?_
    unfold level
    split_ifs with c
    exacts [(ind_neg fun h => h.1 c).le.trans zero_le, le_rfl]
  | draw l f ih => exact (mean_bind ..).le.trans (mean_le _ fun x _ => ih x k T)
  | ask x f ih =>
    rcases x with ((e | z) | q) | pl
    · exact e.elim
    · refine (mean_lawWith_seq (ro X.G.uniform) _ (real X μ (.inl (.inr z)) s)
        (fun r => ((f r.1).serve (watch X) L).serve (real X μ) r.2) T).le.trans (mean_le _ fun r hr => ?_)
      obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr
      exact ih _ k _
    · obtain ⟨h₁, h₂⟩ := ask_le (μ := μ) hp k q s.2.2 T
      exact (mean_lawWith_seq (ro X.G.uniform) _ (real X μ (.inr q) s) (fun r => ((f r.1).serve (watch X) (L.note q r.1)).serve (real X μ) r.2)
        T).le.trans ((mean_mono _ fun r hr => ih _ (lawWith_leaves h₁ T r hr) _).trans h₂)
    · exact ih () (L := { L with plan := pl }) ⟨k.reqs, k.going, k.offers⟩ T
end Flat
theorem missed_rare (X : Setup) (μ : X.G.Streams) {α : Type} (B : Planner X α) (b : ℕ) (M : Set Bytes) (p : ℝ≥0∞)
    (hp : ∀ msg ∈ M, LowerBounds.Exact.law (digest (fixedHash X.H) (.of X.a (image X.a.2 X.s)) msg >>=
      ExactSeeds.Completes.cappedPass (fixedHash X.H) X.Γ.σ X.a.2 X.s) none ≤ p) :
    mean (lawWith (ro X.G.uniform) ((traced X B).serve (real X μ) (realStart X)) fun _ => none)
      (fun r => ind (Missed b M r.1.1.2 r.1.2.1 r.1.2.2.1.values)) ≤ p :=
  (Flat.run_le hp B ⟨rfl, fun h => (h rfl).elim, fun _ _ e => by cases e⟩ _).trans (if_pos rfl).le
end ExactSeeds.Robust.Proof.Progress
