import MoulinHelped.Sealed.OnBytes.Proof.CoreBase
import MoulinHelped.Sealed.OnBytes.Proof.GuardInner
import MoulinHelped.Proof.Fast.AlgShort
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {o : Oracles} {a b b₀ : Phase G} {ts : List ℕ} {msg : Bytes} {Y : List Vals} {y : Vals}

def ownOf (b : Phase G) : Bool := stepOf b matches .accept _
/-- What the part d of a term adds to the message f of party j. -/
def imageOf' (t : Task G) (j : Party G) (f : Outgoing G OutputShares) (d : Vals) : Vals :=
  (f.body (additiveShares t j (Pi.single .part d))).sum - (f.body (additiveShares t j 0)).sum
/-- The form of a four-round run that has sent its message after the sums Y. -/
structure Brief (a : Phase G) (ts : List ℕ) (msg : Bytes) (Y : List Vals) (b : Phase G) (f : Outgoing G OutputShares)
    (k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)) : Prop where
  (party : b.party = a.party) (own : b.own = a.own) (result : b.result = none) (head : b.log.head? = some (f, {})) (wait : b.wait = some k)
  (len : b.log.length = Y.length + 1) (stage : stageOf f.step = Y.length) (le : Y.length ≤ 3)
  script : b.transcript = ⟨a.transcript.task, Y.map (fun y => ({ sum := y } : Broadcast G)) ++ { request := (ts, msg), fast := true } :: a.transcript.past⟩
  attempts : ts ≠ [] → attemptsOf b = ts
  shown : f.shown = leaves a.transcript.task.signers (sizeOf a.transcript.task ts f.step) (f.step matches .accept _) a.party
  linear : ∀ o o' d, Same o o' → o .part = o' .part + d → (f.body (additiveShares a.transcript.task a.party o)).sum =
    (f.body (additiveShares a.transcript.task a.party o')).sum + imageOf' a.transcript.task a.party f d
  holds : Y.length ≤ 2 → ∀ v, f.holds v
theorem eval_asked_map (p : PostCommit G α) (φ : α → β) : Hop.eval o (Sessions.asked (φ <$> p)) = φ <$> Hop.eval o (Sessions.asked p) := by
  induction p with
  | ask x k ih => exact (eval_asked o x _).trans ((ih _).trans (congrArg _ (eval_asked o x k).symm))
  | _ => rfl
/-- The four messages with what follows them. -/
inductive Fourfold (t : Task G) (i : Party G) (ts : List ℕ) :
    List Vals → Outgoing G OutputShares → (Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)) → Prop
  | w p mu : Fourfold t i ts [] (sentW p.A ts (p.on ts)) fun r _ => (fun _ => none) <$> shortGv t i p ts mu r.sum
  | gv d c w : Fourfold t i ts [w] (sentGv t d c ts (ts.filter (c · ≠ none)) w) fun r _ => (fun _ => none) <$> shortAcc t i c (ts.filter (c · ≠ none)) r.sum
  | acc c w x : Fourfold t i ts [x, w] (sentAcc t i c (ts.filter (c · ≠ none)) x) fun r _ => (fun _ => none) <$> shortShut t i c (ts.filter (c · ≠ none)) x r.sum
  | shut c w x y : Fourfold t i ts [y, x, w] (sentShut t i c (ts.filter (c · ≠ none)) x y) fun _ _ => .fail
theorem Fourfold.next {t : Task G} {i f k f' k'} (h : Fourfold t i ts Y f k) (e : Hop.eval o (Sessions.asked (k { sum := y } 0)) = .send f' k') :
    Fourfold t i ts (y :: Y) f' k' := by
  cases h with
  | w p mu =>
    rw [eval_asked_map, shortGv, eval_asked] at e
    dsimp only at e
    split_ifs at e
    · cases e; exact .gv ..
    · cases e
  | gv d c w => cases e; exact .acc ..
  | acc c w x => cases e; exact .shut ..
  | shut => cases e
theorem quick_shape (h : quickAt o a ts msg Y = some b) : ∃ f k, Fourfold a.transcript.task a.party ts Y f k ∧ b.party = a.party ∧ b.own = a.own ∧
    b.result = none ∧ b.log.head? = some (f, {}) ∧ b.wait = some k ∧ b.log.length = Y.length + 1 ∧ b.transcript = ⟨a.transcript.task,
      Y.map (fun y => ({ sum := y } : Broadcast G)) ++ { request := (ts, msg), fast := true } :: a.transcript.past⟩ := by
  induction Y generalizing b with
  | nil =>
    obtain ⟨p, -, e⟩ := Option.bind_eq_some_iff.1 h
    rw [eval_asked_map, short_eq, eval_asked] at e
    cases e
    exact ⟨_, _, .w .., rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons y Y ih =>
    obtain ⟨b₀, h₀, e⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨f, k, sh, p₁, p₂, p₃, -, p₅, p₆, p₇⟩ := ih h₀
    rw [p₅, Option.bind_some] at e
    split at e
    · rename_i f' k' e'
      cases e
      exact ⟨f', k', sh.next e', p₁, p₂, p₃, rfl, rfl, by simp [p₆], by simp [p₇]⟩
    · cases e
theorem live_kept (c : ℕ → Option Shared.Gauss.Chal) (x : Vals) (D : ∀ τ, Decidable (gvOf (ts.filter (c · ≠ none)) x τ ≠ none)) :
    ts.filter (fun τ => @decide _ (D τ)) = ts.filter (c · ≠ none) :=
  List.filter_congr fun τ m => by simp [gvOf, List.idxOf?_eq_none_iff, m]
theorem size_gv (t : Task G) (c) : sizeOf t ts (.testValue c) = (1 * (ts.filter (c · ≠ none)).length, 8 * (ts.filter (c · ≠ none)).length) := by
  rw [one_mul]; rfl
theorem size_acc (t : Task G) (c : ℕ → Option Shared.Gauss.Chal) (x) : sizeOf t ts (.accept (gvOf (ts.filter (c · ≠ none)) x)) =
    (4 * (ts.filter (c · ≠ none)).length, 8 * #t.signers * (ts.filter (c · ≠ none)).length) := by
  unfold sizeOf; dsimp only; rw [live_kept]
theorem size_shut (t : Task G) (c : ℕ → Option Shared.Gauss.Chal) (x) : sizeOf t ts (.release (gvOf (ts.filter (c · ≠ none)) x)) =
    (1280 * (ts.filter (c · ≠ none)).length, 0 * (ts.filter (c · ≠ none)).length) := by
  unfold sizeOf; dsimp only; rw [live_kept, zero_mul]
theorem shares_split {t : Task G} {i} {u u' : OutputShares} {d} (h : Same u u') (e : u .part = u' .part + d) (x) (n : x ≠ .pad) :
    additiveShares t i u x = (additiveShares t i u' + additiveShares t i (Pi.single .part d)) x := by
  unfold additiveShares; rw [Pi.add_apply]
  split_ifs with c
  · subst c; rw [e, Pi.single_eq_same]
  · rw [h x n c, Pi.single_eq_of_ne c, smul_zero, add_zero]
theorem lin_image {t : Task G} {i} {L : OutputShares → Vals} (l : Lin L) (c : ∀ u u', (∀ x, x ≠ .pad → u x = u' x) → L u = L u') {u u' d} (h : Same u u')
    (e : u .part = u' .part + d) : L (additiveShares t i u) = L (additiveShares t i u') + (L (additiveShares t i (Pi.single .part d)) - L (additiveShares t i 0)) := by
  have z : L (additiveShares t i 0) = 0 := by
    have z₀ : additiveShares t i 0 = 0 := funext fun x => by unfold additiveShares; split_ifs <;> simp
    have := l.1 0 0; rw [add_zero] at this; rw [z₀]; exact left_eq_add.1 this
  rw [c _ _ (shares_split h e), l.1, z, sub_zero]
theorem quick_brief (h : quickAt o a ts msg Y = some b) : ∃ f k, Brief a ts msg Y b f k := by
  obtain ⟨f, k, sh, p₁, p₂, p₃, p₄, p₅, p₆, p₇⟩ := quick_shape h
  have at' (ne : ts ≠ []) : attemptsOf b = ts := by
    rw [attemptsOf, p₇]; dsimp only
    rw [List.find?_append, List.find?_eq_none.2 (by simp), Option.none_or, List.find?_cons_of_pos (by simpa using ne)]; rfl
  cases sh with
  | w p mu =>
    refine ⟨_, _, p₁, p₂, p₃, p₄, p₅, p₆, rfl, by simp, p₇, at', funext fun v => ?_, fun u u' d h e => lin_image (lin_sentW ..) (fun u u' e => ?_) h e, fun _ _ => trivial⟩
    · simp [sentW, briefSent, leaves, sizeOf]
    · exact rows_congr fun τ _ => by rw [fieldW_congr _ _ (e _ nofun)]
  | gv d c w =>
    refine ⟨_, _, p₁, p₂, p₃, p₄, p₅, p₆, rfl, by simp, p₇, at', funext fun v => ?_, fun u u' d h e => lin_image (lin_sentGv ..) (fun u u' e => ?_) h e, fun _ _ => trivial⟩
    · show _ = leaves _ (sizeOf a.transcript.task ts (.testValue c)) false a.party v
      rw [size_gv]; simp [sentGv, briefSent, leaves]
    · refine rows_congr fun τ _ => congrArg _ ?_
      unfold fieldGv depositOf macOf
      rw [gvPoint_congr _ _ _ _ ⟨e _ nofun, e _ nofun, e _ nofun, e _ nofun⟩, e .part nofun, e .macKeys nofun]
  | acc c w x =>
    refine ⟨_, _, p₁, p₂, p₃, p₄, p₅, p₆, rfl, by simp, p₇, at', funext fun v => ?_, fun u u' d h e => lin_image (lin_sentAcc ..) (fun u u' e => ?_) h e, fun _ _ => trivial⟩
    · show _ = leaves _ (sizeOf a.transcript.task ts (.accept (gvOf (ts.filter (c · ≠ none)) x))) true a.party v
      rw [size_acc]; simp only [sentAcc, briefSent, leaves, true_and]; rfl
    · exact rows_congr fun τ _ => by rw [fieldAcc_congr _ _ _ _ _ ⟨e _ nofun, e _ nofun⟩]
  | shut c w x y =>
    refine ⟨_, _, p₁, p₂, p₃, p₄, p₅, p₆, rfl, by simp, p₇, at', funext fun v => ?_, fun u u' d h e => ?_, fun l => by simp at l⟩
    · show _ = leaves _ (sizeOf a.transcript.task ts (.release (gvOf (ts.filter (c · ≠ none)) x))) false a.party v
      rw [size_shut]; simp [sentShut, briefSent, leaves]
    · have L := lin_image (t := a.transcript.task) (i := a.party) (Lin.rows (ts.filter (c · ≠ none)) (1280, 0) (lin_shutter a.transcript.task (ts.filter (c · ≠ none)) y))
        (fun u u' e => rows_congr fun τ _ => by rw [shutter_congr _ _ _ _ ⟨e _ nofun, e _ nofun⟩]) h e
      have same {u u' : OutputShares} (n : ∀ τ, u (.nonce τ) = u' (.nonce τ)) (k : u .key = u' .key) :
          Brief.rows (ts.filter (c · ≠ none)) (1280, 0) (fun τ => lifted ((c τ).getD 0) τ (additiveShares a.transcript.task a.party u)) =
            Brief.rows (ts.filter (c · ≠ none)) (1280, 0) fun τ => lifted ((c τ).getD 0) τ (additiveShares a.transcript.task a.party u') :=
        congrArg _ (funext fun τ => by unfold lifted additiveShares; simp only [reduceCtorEq, if_false, n, k])
      rw [imageOf', sentShut_sum, sentShut_sum, sentShut_sum, sentShut_sum, L, same (u := u) (u' := u') (fun τ => (h (.nonce τ) nofun nofun).symm) (h .key nofun nofun).symm,
        same (u := Pi.single .part d) (u' := 0) (fun τ => by simp) (by simp)]
      abel
theorem quick_tail (h : quickAt o a ts msg (y :: Y) = some b) : ∃ b₀, quickAt o a ts msg Y = some b₀ :=
  let ⟨b₀, h₀, _⟩ := Option.bind_eq_some_iff.1 h; ⟨b₀, h₀⟩
/-- Rounds 3 and 4 always follow, and nothing follows round 4. -/
theorem quick_on (h : quickAt o a ts msg Y = some b₀) (l : Y.length = 1 ∨ Y.length = 2) (y) : (quickAt o a ts msg (y :: Y)).isSome := by
  obtain ⟨f, k, sh, -, -, -, -, w, -⟩ := quick_shape h
  rw [quickAt, h, Option.bind_some, w, Option.bind_some]
  generalize a.transcript.task = t at *
  generalize a.party = i at *
  cases sh with
  | gv => rfl
  | acc => rfl
  | _ => simp at l
/-- Verdict, and a reply to round 3 that differs in its part modulo q alone. -/
theorem quick_verdict (h₀ : quickAt o a ts msg Y = some b₀) (l : Y.length = 2) (h : quickAt o a ts msg (y :: Y) = some b) {y'} (e : ∀ n, (y' n).1 = (y n).1) :
    ∃ f k f' k', ∃ k₀ ∈ b₀.wait, b.log.head? = some (f, {}) ∧ k₀ { sum := y } 0 = .send f k ∧ k₀ { sum := y' } 0 = .send f' k' ∧ f'.body = f.body ∧
      f'.step = f.step ∧ f'.shown = f.shown ∧ ∀ v, f'.holds v ↔
        ∀ n, Owns a.transcript.task.signers (sizeOf a.transcript.task ts (stepOf b₀)) a.party n → (y' n).2 + (v n).2 = 0 := by
  obtain ⟨f, k, sh, -, -, -, hd, w, -⟩ := quick_shape h₀
  rw [quickAt, h₀, Option.bind_some, w, Option.bind_some] at h
  rw [stepOf, hd]
  generalize a.transcript.task = t at *
  generalize a.party = i at *
  cases sh with
  | acc c w' x =>
    cases h
    refine ⟨_, _, _, _, _, w, rfl, rfl, rfl, funext fun u => congrArg (fun s => ({ sum := s } : Message G)) (rows_congr fun τ _ => funext fun n => Prod.ext ?_ (by simp [cut])),
      rfl, rfl, fun v => ?_⟩
    · have el : (MacField.element y' ((ts.filter (c · ≠ none)).idxOf τ)).1 = (MacField.element y ((ts.filter (c · ≠ none)).idxOf τ)).1 := by
        simp only [MacField.element, MacField.wide, skip, e]
      simp only [cut, fieldShut, macTimes, MacField.byCoef, Pi.add_apply, Prod.fst_add, Prod.fst_mul, el]
    · show _ ↔ ∀ n, Owns _ (sizeOf t ts (.accept (gvOf (ts.filter (c · ≠ none)) x))) i n → _
      rw [size_acc]; rfl
  | _ => simp at l
/-- Spent attempts outside ts change nothing. -/
theorem quick_spend {spent : ℕ → Prop} (h : ∀ n ∈ ts, ¬ spent n) {p} (e : a.result = some (some p)) :
    fastSigning a.transcript.task a.party { p with image := fun τ => if spent τ then none else p.image τ } ts msg = fastSigning a.transcript.task a.party p ts msg := by
  have kept : ReadyBatch.on { p with image := fun τ => if spent τ then none else p.image τ } ts = p.on ts := funext fun τ => by
    unfold ReadyBatch.on; split_ifs with c
    exacts [by dsimp only; rw [if_neg (h τ c)], rfl]
  rw [short_eq, short_eq, kept]
  refine congrArg _ (funext fun mu => congrArg _ (funext₂ fun r _ => ?_))
  unfold shortGv tildes; rw [kept]
theorem quick_first {p} (e : a.result = some (some p)) : (quickAt o a ts msg []).isSome := by
  rw [quickAt, e, Option.join_some, Option.bind_some, eval_asked_map, short_eq, eval_asked]; rfl

/-! ## Places -/
variable {S : Finset (Party G)} {n : ℕ × ℕ} {own : Bool} {i j : Party G}
theorem Owns.apart (hi : i ∈ S) (hj : j ∈ S) {k} (h : Owns S n i k) (h' : Owns S n j k) : i = j :=
  (List.idxOf_inj (by simpa using hi)).1 (h.2.symm.trans h'.2)
theorem leaves_add (x y : Vals) : leaves S n own i (x + y) = leaves S n own i x + leaves S n own i y := funext fun c => by
  simp only [leaves, cut, Pi.add_apply]; ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> split_ifs <;> simp
theorem leaves_fst (x : Vals) (c) : (leaves S n own i x c).1 = if c < n.1 then (x c).1 else 0 := rfl
theorem leaves_snd (x : Vals) (c) : (leaves S n own i x c).2 = if c < n.2 ∧ ¬ (own ∧ Owns S n i c) then (x c).2 else 0 := by
  simp only [leaves, cut]; split_ifs <;> simp_all
theorem sum_pads {H : Finset (Party G)} (hi : i ∈ H) {W : Type} [AddCommGroup W] (μ π ω : Party G → W) (z : ∑ k ∈ H, π k = 0) :
    ∑ k ∈ H, (μ k + π k) - ∑ k ∈ H.erase i, ω k = μ i + ∑ k ∈ H.erase i, (μ k - ω k) := by
  rw [sum_add_distrib, z, add_zero, ← add_sum_erase H μ hi, sum_sub_distrib]; abel
/-- The message that closes a context. μ are the messages, π pads that sum to 0, and ω what the others sent. -/
theorem closing_eq {H : Finset (Party G)} (sub : H ⊆ S) (hi : i ∈ H) (μ π ω : Party G → Vals) (z : ∑ k ∈ H, π k = 0) (u : Vals) :
    let left := ∑ k ∈ H, leaves S n own k (μ k + π k) - ∑ k ∈ H.erase i, leaves S n own k (ω k)
    let x := μ i + ∑ k ∈ H.erase i, (μ k - ω k)
    leaves S n own i (fun c => ((left c).1, if own ∧ ∃ k ∈ H.erase i, Owns S n k c then (u c).2 else (left c).2)) =
      leaves S n own i fun c => ((x c).1, if own ∧ ∃ k ∈ H.erase i, Owns S n k c then (u c).2 else (x c).2) := by
  intro left x
  funext c
  refine Prod.ext ?_ ?_
  · rw [leaves_fst, leaves_fst]
    refine ite_congr rfl (fun l => ?_) fun _ => rfl
    simp only [left, x, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Prod.fst_sub, Prod.fst_add, Prod.fst_sum, leaves_fst, if_pos l]
    exact sum_pads hi (fun k => (μ k c).1) (fun k => (π k c).1) (fun k => (ω k c).1) (by rw [← Prod.fst_sum, ← Finset.sum_apply, z]; rfl)
  · rw [leaves_snd, leaves_snd]
    refine ite_congr rfl (fun l => ite_congr rfl (fun _ => rfl) fun l' => ?_) fun _ => rfl
    have no (k) (hk : k ∈ H) : c < n.2 ∧ ¬ (own ∧ Owns S n k c) := ⟨l.1, fun e => by
      by_cases d : k = i
      exacts [l.2 (d ▸ e), l' ⟨e.1, k, mem_erase.2 ⟨d, hk⟩, e.2⟩]⟩
    simp only [left, x, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Prod.snd_sub, Prod.snd_add, Prod.snd_sum]
    rw [sum_congr rfl fun k hk => (leaves_snd _ c).trans (if_pos (no k hk)), sum_congr rfl fun k hk => (leaves_snd _ c).trans (if_pos (no k (mem_of_mem_erase hk)))]
    exact sum_pads hi (fun k => (μ k c).2) (fun k => (π k c).2) (fun k => (ω k c).2) (by rw [← Prod.snd_sum, ← Finset.sum_apply, z]; rfl)
/-- The gap lies at places of verdicts alone. -/
theorem gap_low {H : Finset (Party G)} (sub : H ⊆ S) (hi : i ∈ H) (μ π ω : Party G → Vals) (z : ∑ k ∈ H, π k = 0) (u : Vals)
    (e : ω i = fun c => (((μ i + ∑ k ∈ H.erase i, (μ k - ω k) : Vals) c).1,
      if own ∧ ∃ k ∈ H.erase i, Owns S n k c then (u c).2 else ((μ i + ∑ k ∈ H.erase i, (μ k - ω k) : Vals) c).2)) :
    let d := ∑ k ∈ H, (leaves S n own k (μ k + π k) - leaves S n own k (ω k))
    (∀ c, (d c).1 = 0) ∧ (¬ own → d = 0) := by
  intro d
  have all {W : Type} [AddCommGroup W] (μ π ω : Party G → W) (z : ∑ k ∈ H, π k = 0) (e : ω i = μ i + ∑ k ∈ H.erase i, (μ k - ω k)) :
      ∑ k ∈ H, (μ k + π k - ω k) = 0 := by
    rw [sum_sub_distrib, ← add_sum_erase H ω hi, e, ← sum_pads hi μ π ω z]; abel
  have one (c) : (d c).1 = 0 := by
    simp only [d, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Prod.fst_sub, Prod.fst_add, Prod.fst_sum, leaves_fst]
    split_ifs
    · refine all (fun k => (μ k c).1) (fun k => (π k c).1) (fun k => (ω k c).1) (by rw [← Prod.fst_sum, ← Finset.sum_apply, z]; rfl) ?_
      rw [e]; simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Prod.fst_sub, Prod.fst_add, Prod.fst_sum]
    · simp
  refine ⟨one, fun no => funext fun c => Prod.ext (one c) ?_⟩
  simp only [d, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Prod.snd_sub, Prod.snd_add, Prod.snd_sum, leaves_snd, no, false_and, not_false_eq_true, and_true,
    Bool.false_eq_true]
  split_ifs
  · refine all (fun k => (μ k c).2) (fun k => (π k c).2) (fun k => (ω k c).2) (by rw [← Prod.snd_sum, ← Finset.sum_apply, z]; rfl) ?_
    rw [e]; simp only [no, false_and, if_false, Bool.false_eq_true, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Prod.snd_sub, Prod.snd_add, Prod.snd_sum]
  · simp
/-- At a place of its own verdict, the kept share in the game with the gap is the true one. -/
theorem gap_own {H : Finset (Party G)} (sub : H ⊆ S) (hj : j ∈ H) (μ π ω : Party G → Vals) (z : ∑ k ∈ H, π k = 0) {c} (h : Owns S n j c) :
    ((∑ k ∈ H, (leaves S n true k (μ k + π k) - leaves S n true k (ω k)) : Vals) c).2 + ((μ j + π j) c).2 =
      ((μ j + ∑ k ∈ H.erase j, (μ k - ω k) : Vals) c).2 := by
  have no (k) (hk : k ∈ H.erase j) : c < n.2 ∧ ¬ (true ∧ Owns S n k c) :=
    ⟨h.1, fun e => (mem_erase.1 hk).1 (Owns.apart (sub (mem_of_mem_erase hk)) (sub hj) e.2 h)⟩
  have z' : (π j c).2 + ∑ k ∈ H.erase j, (π k c).2 = 0 := by
    rw [add_sum_erase H (fun k => (π k c).2) hj, ← Prod.snd_sum, ← Finset.sum_apply, z]; rfl
  simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Prod.snd_sub, Prod.snd_add, Prod.snd_sum]
  rw [← add_sum_erase H _ hj, leaves_snd, leaves_snd, if_neg fun u => u.2 ⟨rfl, h⟩, if_neg fun u => u.2 ⟨rfl, h⟩,
    sum_congr rfl fun k hk => by rw [leaves_snd, leaves_snd, if_pos (no k hk), if_pos (no k hk)]]
  simp only [Pi.add_apply, Prod.snd_add, sum_sub_distrib, sum_add_distrib]
  linear_combination z'
end MoulinHelped.Sealed.OnBytes.Core
