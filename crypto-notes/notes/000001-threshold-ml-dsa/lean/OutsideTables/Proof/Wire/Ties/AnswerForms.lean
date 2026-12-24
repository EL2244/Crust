import OutsideTables.Proof.Wire.Ties.Order
import OutsideTables.Proof.Wire.Ties.Reads

/-! # The last message of an Answer: the code of both boards, and the relation after it -/
noncomputable section
namespace OutsideTables.Wire.Ties
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Fp)
open Screens (Done Next Sums restOf rest_eq)
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {B B' B₂ B₂' : Board R} {K K₂ : Coarse R} {S S₂ : Side R}
  {F F₂ : Cells R}

/-- The relation after a step that opens the keys `U` of the attempt `n`. -/
theorem Rel.after (h : Rel C Cs cap B K B' S F) {n : Name} (nx : Next B B₂) (td : Tidy C Cs cap B₂) (eq : B₂ = strip B₂') (ans : Answered Cs B₂ n)
    {U : Set (Secret p)} (hU : ∀ c ∈ U, F (.inl c) ≠ none ∧ ∃ a, c = .tok n a ∨ ∃ b, c = .two n a b) (op : S₂.opened = S.opened ∪ U)
    (lg : S₂.log = S.log) (gK : Grows K K₂) (gF : Grows F F₂) (shut : ∀ a, .tok n a ∉ S.opened)
    (offK : ∀ c, K₂ c ≠ K c → ∃ z, c = gc z ∧ Real F z ∧ ((guess z).1 ∈ U ∨ ∃ a x, z = .wrap n a x))
    (offF : ∀ c, F₂ c ≠ F c → (∃ z, c = .inr (gc z) ∧ Real F z ∧ (guess z).1 ∈ U) ∨ c = .inr (.inr (.ahead n)) ∧ ∃ a, .two n a true ∈ U)
    (set : ∀ z, B₂'.set z ≠ B'.set z → Real F z ∧ (guess z).1 ∈ U) (new : ∀ z, Real F z → (guess z).1 ∈ U → K₂ (gc z) = view B₂' F₂ z)
    (rel : ∀ a, .two n a true ∈ U → ∃ l i π v e T, (l.at i).attempt = n ∧ Done Cs B₂ (.answer l i π v e) ∧
      F₂ (.inr (.inr (.ahead n))) = some T ∧ ∀ B₃ K₃, Next B₂ B₃ → Grows K₂ K₃ → left (B₃.responded C l i π v) K₃ = .pure (T, K₃)) :
    Rel C Cs cap B₂ K₂ B₂' S₂ F₂ := by
  have sK (c) (k : ∀ z, c ≠ gc z) : K₂ c = K c := by_contra fun x => let ⟨z, e, _⟩ := offK c x; k z e
  have sF (c) (k : ∀ z, c ≠ .inr (gc z)) (k' : c ≠ .inr (.inr (.ahead n))) : F₂ c = F c :=
    by_contra fun x => (offF c x).elim (fun ⟨z, e, _⟩ => k z e) fun e => k' e.1
  have key (c) : F₂ (.inl c) = F (.inl c) := sF _ nofun nofun
  have oF (z) (k : ¬ (Real F z ∧ (guess z).1 ∈ U)) : F₂ (.inr (gc z)) = F (.inr (gc z)) :=
    by_contra fun x => (offF _ x).elim (fun ⟨z', e, r⟩ => by cases e; exact k r) fun e => nomatch e.1
  refine ⟨eq, td, fun z => ?_, fun b a j s => ?_, fun m => ?_, fun m => ?_, fun z q => ?_, fun z q => ?_, fun z q => ?_, fun c q => ?_,
    fun z r o q => ?_, fun m q => ?_, fun m a q => ?_⟩
  · rw [sK (.inr (.rows z)) nofun, sF (.inr (.inr (.rows z))) nofun nofun]; exact h.rows z
  · rw [sK (.inr (.mac b a j s)) nofun, sF (.inr (.inr (.mac b a j s))) nofun nofun]; exact h.macs ..
  · refine (h.attempt m).imp (fun t => (t.grow gK gF).next nx) fun t => ?_
    simp only [key, sK (.inr (.gifts m)) nofun, sK (.inl (.inl (.tokens m))) nofun, sF (.inr (.inr (.gifts m))) nofun nofun]; exact t
  · refine (h.coin m).imp (fun t => (t.grow gK gF).next nx) fun t => ?_
    simp only [key, sK (.inl (.inl (.seeds m))) nofun, sF (.inr (.inr (.seals m))) nofun nofun]; exact t
  · rw [real_congr key, op] at q
    by_cases c : Real F z ∧ (guess z).1 ∈ U
    · exact new z c.1 c.2
    have q' : ¬ Real F z ∨ (guess z).1 ∈ S.opened := by
      by_cases r : Real F z
      exacts [.inr ((q.resolve_left (· r)).resolve_right fun u => c ⟨r, u⟩), .inl r]
    have : K₂ (gc z) = K (gc z) := by_contra fun x => by
      obtain ⟨z', e, r, u | ⟨a, y, rfl⟩⟩ := offK _ x <;> cases e
      exacts [c ⟨r, u⟩, q'.elim (· r) (shut a)]
    rw [this, view, oF z c, show B₂'.set z = B'.set z from by_contra fun x => c (set z x)]; exact h.agree z q'
  · rw [real_congr key, op]
    by_cases c : B₂'.set z = B'.set z
    exacts [(h.set z (c ▸ q)).imp_right .inl, (set z c).imp_right .inr]
  · rw [lg, op]
    by_cases c : Real F z ∧ (guess z).1 ∈ U
    exacts [.inr (.inr c.2), (h.asked z (oF z c ▸ q)).imp_right .inl]
  · rw [key]
    rcases op ▸ q with q | q
    · exact ⟨(h.opened c q).1, by have := (h.opened c q).2; cases c <;> first | exact this.next nx | trivial⟩
    · obtain ⟨x, a, rfl | ⟨b, rfl⟩⟩ := hU c q <;> exact ⟨x, ans⟩
  · rw [real_congr key] at r; rw [op] at o
    by_cases c : K₂ (gc z) = K (gc z)
    · have := h.hidden z r (fun x => o (.inl x)) (c ▸ q); cases z <;> first | exact this.next nx | trivial
    · obtain ⟨z', e, -, u | ⟨a, y, rfl⟩⟩ := offK _ c <;> cases e
      exacts [(o (.inr u)).elim, ans]
  · rw [op]
    by_cases c : F₂ (.inr (.inr (.ahead m))) = F (.inr (.inr (.ahead m)))
    · exact (h.ahead m (c ▸ q)).imp (fun ⟨a, x⟩ => ⟨a, .inl x⟩) (·.next nx)
    · obtain ⟨z, e, -⟩ | ⟨e, a, x⟩ := offF _ c <;> cases e
      exact .inl ⟨a, .inr x⟩
  · rcases op ▸ q with q | q
    · obtain ⟨l, i, π, v, e, T, a₁, a₂, a₃, a₄⟩ := h.released m a q
      exact ⟨l, i, π, v, e, T, a₁, nx.done a₂, gF _ _ a₃, fun B₃ K₃ x g => a₄ B₃ K₃ (next_trans nx x) (gK.trans g)⟩
    · obtain ⟨-, _, e | ⟨_, e⟩⟩ := hU _ q <;> cases e
      exact rel a q

/-! ## The code -/
variable (C Cs cap) (j : p.Holder) (l : Listing p) (i : ℕ) (π : Pick) (v : Fp) (e : R.L × R.K)
/-- The rows of the position. -/
def rowsAt : Work R (Fin 3 → p.Helper → Rows R) := each 3 fun g => mine (.rows (homes (R := R) l.signers (l.at i) g))
/-- The message and the board after it, from the sum of all honest messages. -/
def noted (B : Board R) (T : Sums R) : Sums R × Board R :=
  let m := T - ∑ x ∈ (l.signers \ Cs).erase j, B.sent (.answer l i π v e) x; (m, B.note j (.answer l i π v e) m)
/-- The sum on the first board. -/
def total (B : Board R) (κ : p.Helper → R.Tok × (Bool → R.K)) (u : Sums R) (w : p.Place → Wrap R) (e' : R.L × R.K) : Sums R := fun t =>
  let k := honest C (.attempt (l.at i).attempt) κ; let b := decide (B.Passes (l.at i).kit v)
  (if v = B.number l i π ∧ e.1 = e'.1 then (k t).1 else (u t).1, if e.2 = e'.2 then update (u t).2 b ((k t).2 b + ∑ t', w t' t b) else (u t).2)
def told (B : Board R) (ρ : Fin 3 → p.Helper → Rows R) : R.L × R.K := ∑ x ∈ l.signers \ Cs, B.sent (.open l i π v) x + restOf C B.desk (.open l i π v) ρ
/-- What the first board draws and reads before the rows. -/
def before (B : Board R) : Work R (Sums R × (p.Helper → R.Tok × (Bool → R.K)) × (p.Place → Wrap R)) := do
  let u ← sample (unif (Sums R)); let κ ← hidden (.tokens (l.at i).attempt); let w ← B.wraps C (l.at i).attempt; pure (u, κ, w)
def behind (B : Board R) (x : Sums R × (p.Helper → R.Tok × (Bool → R.K)) × (p.Place → Wrap R)) (ρ : Fin 3 → p.Helper → Rows R) : Work R (Sums R × Board R) := do
  let ρ' ← rowsAt l i; after C Cs cap B (.send j (.answer l i π v e))
  pure (noted Cs j l i π v e B (total C l i π v e B x.2.1 x.1 x.2.2 (told C Cs l i π v B ρ) - restOf C B.desk (.answer l i π v e) ρ'))
variable {C Cs cap j l i π v e}
theorem first_answer (h : Last C Cs cap B j (.answer l i π v e)) : first C Cs cap (.send j (.answer l i π v e)) B =
    touch B (.attempt (l.at i).attempt) >>= fun _ => before C l i B >>= fun x => rowsAt l i >>= behind C Cs cap j l i π v e B x := by
  simp only [first, if_pos h.1, touched, if_pos h, List.forM, naming, board, screenForm, sendBy, if_neg h.2.1, if_pos h.2.2, before, behind, rest_eq,
    bind_assoc, pure_bind, map_bind, bind_map_left, map_pure]
  rfl
theorem second_answer (h : Last C Cs cap B' j (.answer l i π v e)) : second C Cs cap (.send j (.answer l i π v e)) (B', S) =
    touch' (.attempt (l.at i).attempt) >>= fun _ => answers C Cs j l i π v e B' S := by
  simp only [second, if_pos h.1, touched, if_pos h, List.forM, rowed, mid, bind_assoc, pure_bind]

/-! ## Steps that are pure -/
theorem left_skip {α β : Type} {q : Work R α} {a} (h : left q K = .pure (a, K)) (f : α → Work R β) : left (q >>= f) K = left (f a) K := by
  rw [left, lawWith_seq, show lawWith _ q K = _ from h, PMF.pure_bind]
theorem right_skip {α β : Type} {q : Code R α} {a} (h : right q F = .pure (a, F)) (f : α → Code R β) : right (q >>= f) F = right (f a) F := by
  rw [right, lawWith_seq, show lawWith _ q F = _ from h, PMF.pure_bind]
theorem left_rest {ρ} (h : left (rowsAt l i) K = .pure (ρ, K)) (W : Desk R) (L : Label R) (e : L.listing = l ∧ L.position = l.at i) :
    left (rest C W L) K = .pure (restOf C W L ρ, K) := by
  rw [rest_eq, e.1, e.2, left, lawWith_map]; exact (congrArg (PMF.map _) h).trans (PMF.pure_map ..)
theorem right_rest {ρ} (h : right (up (rowsAt l i)) F = .pure (ρ, F)) (W : Desk R) (L : Label R) (e : L.listing = l ∧ L.position = l.at i) :
    right (up (rest C W L)) F = .pure (restOf C W L ρ, F) := by
  rw [rest_eq, e.1, e.2, up_map, right, lawWith_map]; exact (congrArg (PMF.map _) h).trans (PMF.pure_map ..)
theorem fold_rest {ι : Type} (z : ι → Oracle R) (w : (t : ι) → (z t).Val) (L : List ι) (M : Notes R) :
    L.foldl (fun M t => M.put (z t) (w t)) M = { M with set := (L.foldl (fun M t => M.put (z t) (w t)) M).set } := by
  induction L generalizing M with
  | nil => rfl
  | cons a L ih => exact ih _
theorem fold_off {ι : Type} {z : ι → Oracle R} (w : (t : ι) → (z t).Val) {L : List ι} (M : Notes R) {y} (h : ∀ t ∈ L, y ≠ z t) :
    (L.foldl (fun M t => M.put (z t) (w t)) M).set y = M.set y := by
  induction L generalizing M with
  | nil => rfl
  | cons a L ih => exact (ih _ fun t ht => h t (by simp [ht])).trans (update_of_ne (h a (by simp)) ..)
theorem fold_at {ι : Type} {z : ι → Oracle R} (inj : Injective z) (w : (t : ι) → (z t).Val) {L : List ι} (M : Notes R) {t} (h : t ∈ L) :
    (L.foldl (fun M t => M.put (z t) (w t)) M).set (z t) = some (w t) := by
  induction L using List.reverseRecOn with
  | nil => cases h
  | append_singleton L a ih =>
    rw [List.foldl_append]
    by_cases c : t = a
    · subst c; simp only [List.foldl_cons, List.foldl_nil, Notes.put, update_self]
    · simp only [List.foldl_cons, List.foldl_nil]; rw [Notes.put, ← ih (by simpa [c] using h)]; exact update_of_ne (inj.ne c) ..
variable (Cs j l i π v e) in
/-- The message and the middle board after it. -/
def ended (B' : Board R) (r : Sums R × Notes R × Set (Listing p × ℕ × Bool)) : Sums R × Board R :=
  let L : Label R := .answer l i π v e; let m := r.1 - ∑ x ∈ (l.signers \ Cs).erase j, B'.sent L x
  (m, { B' with
    toNotes := { r.2.1 with who := update r.2.1.who L (insert j (r.2.1.who L)), sent := update r.2.1.sent L (update (r.2.1.sent L) j m) }
    released := r.2.2 })
/-- The release under the label. -/
abbrev freed (B' : Board R) (l : Listing p) (i : ℕ) (π : Pick) (v : Fp) : Option (Vec 5 Fq) :=
  if B'.Passes (l.at i).kit v then some (B'.response (l.at i).attempt π.chal) else none
theorem lock_answer (h : Last C Cs cap B' j (.answer l i π v e)) (u : Sums R) : lockBy C Cs j (.answer l i π v e) B' 0 u =
    ended Cs j l i π v e B' <$> closing C Cs B'.desk B'.toNotes l i π (B'.number l i π) v e u
      (fun s => pure (freed B' l i π v, insert (l, i, (freed B' l i π v).isSome) s)) B'.released := by
  simp only [lockBy, fakeWith, truths, if_pos h.2.2, bind_assoc, pure_bind, bind_map_left, map_eq_pure_bind, reduceCtorEq, false_and, if_false]
  rfl
theorem ended_strip (T : Sums R) (M : Notes R) (s) (h : M = { B'.toNotes with set := M.set }) :
    noted Cs j l i π v e (strip B') T = ((ended Cs j l i π v e B' (T, M, s)).1, strip (ended Cs j l i π v e B' (T, M, s)).2) := by
  rw [h]; rfl

end OutsideTables.Wire.Ties
