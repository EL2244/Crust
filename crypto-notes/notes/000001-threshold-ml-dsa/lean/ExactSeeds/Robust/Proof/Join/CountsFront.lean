import ExactSeeds.Robust.Proof.Join.CountsPays
import RobustTools.Statement.BatchSimulator
/-! # The cost of the order of acts of batches

A run opens at most once, so its start pays for its opening. -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Counting
open Classical Finset Function Common
open SlotBatch.Joined.Proof
open RobustTools (Extra)
open RobustTools.Extra (Course Phase front latches commits')
open SeedEngine (Setting)

variable {G : Setting} [G.Chosen] {E : Extra G}
/-- The number `k` pays for an opening of each run that may still open. -/
def Room (runs : G.H → ℕ → Option (Course G)) (k : ℕ) : Prop :=
  ∃ F : Finset (G.H × ℕ), 3 * #F ≤ k ∧ ∀ i n u, runs i n = some u → u.phase ≠ .dead → (i, n) ∈ F
section Room
variable {runs : G.H → ℕ → Option (Course G)} {k k' : ℕ} {i : G.H} {n : ℕ} {u : Course G}
theorem put_at (b : Option (Course G)) (j m) : Setting.put runs i n b j m = if (j, m) = (i, n) then b else runs j m := by
  unfold Setting.put
  by_cases e : j = i
  · subst e
    by_cases e' : m = n <;> simp [e']
  · simp [e]
theorem Room.more (h : Room runs k) (l : k ≤ k') : Room runs k' := h.imp fun _ e => ⟨e.1.trans l, e.2⟩
theorem Room.put (h : Room runs k) (e : runs i n = some u) (live : u.phase ≠ .dead) (u') : Room (Setting.put runs i n (some u')) k :=
  h.imp fun F f => ⟨f.1, fun j m y hy hd => by
    rw [put_at] at hy
    split at hy
    · next q => exact q ▸ f.2 i n u e live
    · exact f.2 j m y hy hd⟩
theorem Room.new (h : Room runs k) (i n u') : Room (Setting.put runs i n (some u')) (k + 3) := by
  obtain ⟨F, l, f⟩ := h
  refine ⟨insert (i, n) F, by have := card_insert_le (i, n) F; omega, fun j m y hy hd => ?_⟩
  rw [put_at] at hy
  split at hy
  · next q => exact q ▸ mem_insert_self ..
  · exact mem_insert_of_mem (f j m y hy hd)
theorem Room.dies (h : Room runs k) (e : runs i n = some u) (live : u.phase ≠ .dead) :
    ∃ k', 3 + k' ≤ k ∧ ∀ u', u'.phase = .dead → Room (Setting.put runs i n (some u')) k' := by
  obtain ⟨F, l, f⟩ := h
  have := card_erase_add_one (f i n u e live)
  refine ⟨3 * #(F.erase (i, n)), by omega, fun u' d => ⟨_, le_rfl, fun j m y hy hd => ?_⟩⟩
  rw [put_at] at hy
  split at hy
  · cases hy
    exact absurd d hd
  · exact mem_erase.2 ⟨‹_›, f j m y hy hd⟩
end Room

/-- The cost of a call of the batches. -/
def batchCost : E.Call → ℕ
  | .inl (.inl _) => 1
  | .inr (.start ..) | .inr (.ready ..) => 3
  | .inr (.list ..) => 6
  | .inr (.reply ..) => 16
  | _ => 0
/-- The call starts a run. -/
def Starts (x : E.Call) : Prop := ∃ i y p, x = .inr (.start i y p)

variable {Q τ : Type} {R : Q → Type} {c : Q → ℕ} {X : G.Profile} {hash : (z : G.Hash) → Prog Q R (Setting.Hash.Ans G z)}
  {hash' : E.Hash → Prog Q R G.Dg} {core : E.Core Q R τ} {strict : Prop}
variable (c core) in
/-- The costs of the parts. The reply to the last round leaves room for the commit that follows. -/
structure Costs : Prop where
  fix : ∀ k k' x, (core.fix k k' x).Spent c 0
  draw : ∀ i x, (core.draw i x).Spent c 0
  start : ∀ i y p x, (core.start i y p x).Spent c 0
  go : ∀ i n x, (core.go i n x).Spent c 6
  reply : ∀ i n e x, Pays c (fun r m => ∀ v, r.1 = some (v, none) → 3 ≤ m) (core.reply i n e x) 16
  entry : ∀ m i n check u x, (core.entry m i n check u x).Spent c (3 * check.toNat)
  finish : ∀ i n x, (core.finish i n x).Spent c 3
  result : ∀ i n x, (core.result i n x).Spent c 0
  shows : ∀ m i n u x, (core.shows m i n u x).Spent c 3

theorem spent_side {Z α : Type} {V : Z → Type} {g : (z : Z) → Prog Q R (V z)} (hg : ∀ z, (g z).Spent c 0) (p : Prog Z V α) :
    (p.via g).Spent c 0 := Spent.via hg (Spent.free p)
variable (h' : ∀ z, (hash' z).Spent c 0)
include h'
theorem pays_latches (m : E.Mem) (a) (k : ℕ) :
    Pays c (fun r k' => r.2.runs = m.runs ∧ k' = k) (latches hash' strict m a) k :=
  Pays.spend_map (spent_side (fun _ => h' _) _) fun _ => ⟨rfl, rfl⟩
variable (K : Costs c core)
include K
theorem pays_commits {P : (G.H → ℕ → Option (Course G)) → Prop} (m : E.Mem) (i n check u x) (k : ℕ)
    (hP : ∀ u', P (Setting.put m.runs i n (some u'))) :
    Pays c (fun r k' => P r.2.1.runs ∧ k' = k) (commits' X hash' core m i n check u x) (3 * check.toNat + k) := by
  unfold commits'
  exact .ite (fun _ => .spend (b := k) (K.entry ..) fun _ => .first (spent_side (fun _ => h' _) _) fun _ => .pure' ⟨hP _, rfl⟩)
    fun _ => .pure' ⟨hP _, rfl⟩
theorem pays_start (i y p) (m : E.Mem) (x : τ) {k : ℕ} (r : Room m.runs k) :
    Pays c (fun z k' => Room z.2.1.runs k' ∧ Room m.runs k') (front X hash hash' core strict (.inr (.start i y p)) (m, x)) (3 + k) := by
  simp only [front]
  refine .first (K.start ..) fun z => ?_
  split
  · refine ((pays_commits h' K (P := (Room · (k + 3))) m i _ false _ _ (k + 3) fun _ => r.new ..).more (by simp; omega)).map ?_
    rintro z _ ⟨e, rfl⟩
    exact ⟨e, r.more (by omega)⟩
  · exact .pure' ⟨r, r⟩
theorem pays_front (h : ∀ z, (hash z).Spent c 1) (y : E.Call) (s : E.Mem × τ) {k : ℕ} (r : Room s.1.runs k) :
    Pays c (fun z k' => Room z.2.1.runs k' ∧ (Starts y → Room s.1.runs k')) (front X hash hash' core strict y s) (batchCost y + k) := by
  obtain ⟨m, x⟩ := s
  by_cases st : Starts y
  · obtain ⟨i, y, p, rfl⟩ := st
    exact (pays_start h' K i y p m x r).weaken fun _ _ e => ⟨e.1, fun _ => e.2⟩
  refine Pays.weaken (P := fun z k' => Room z.2.1.runs k') ?_ fun _ _ e => ⟨e, fun e' => absurd e' st⟩
  have run {i n b} {f : Course G → Prog Q R (E.Answer × E.Mem × τ)}
      (hf : ∀ u, m.runs i n = some u → Pays c (fun z k' => Room z.2.1.runs k') (f u) (b + k)) :
      Pays c (fun z k' => Room z.2.1.runs k') ((m.runs i n).elim (pure (.refused, m, x)) f) (b + k) := by
    cases e : m.runs i n
    exacts [.pure' r, hf _ e]
  rcases y with (z | z) | y
  · exact .spend_map (h z) (fun _ => r) le_rfl
  · exact .spend_map (h' z) (fun _ => r) le_rfl
  cases y <;> simp only [front, batchCost]
  case fix => exact .spend_map (K.fix ..) fun _ => r
  case draw => exact .spend_map (K.draw ..) fun _ => r
  case start => exact absurd ⟨_, _, _, rfl⟩ st
  case root => exact run fun u e => .ite (fun _ => .pure' r) fun _ => .pure' r
  case list =>
    refine run fun u e => .ite (fun p => ?_) fun _ => .pure' r
    have live : u.phase ≠ .dead := fun d => by simp [d] at p
    refine .first (spent_side (fun _ => h' _) _) fun t => .ite (fun _ => .pure' r) fun _ =>
      .ite (fun _ => .pure' (r.put e live _)) fun _ => .ite (fun _ => ?_) fun _ => ?_
    · refine ((pays_latches h' _ _ k).more (by omega)).map ?_
      rintro z _ ⟨q, rfl⟩
      exact Room.put (q ▸ r) (q ▸ e) live _
    · refine (pays_latches h' _ _ _).bind ?_
      rintro z _ ⟨q, rfl⟩
      exact .spend (b := k) (K.go ..) fun _ => .pure' (Room.put (q ▸ r) (q ▸ e) live _)
  case reply =>
    refine run fun u e => .ite (fun p => ?_) fun _ => .pure' r
    have live : u.phase ≠ .dead := fun d => by simp [d] at p
    refine .ite (fun _ => .pure' (r.put e live _)) fun _ => ((K.reply ..).frame k).bind ?_
    rintro z _ ⟨l, q, rfl⟩
    split
    · exact .pure' (r.put e live _)
    · exact .pure' (r.put e live _)
    · have := q _ rfl
      refine ((pays_commits h' K (P := (Room · k)) m _ _ true _ _ k fun _ => r.put e live _).more (by simp; omega)).map ?_
      rintro z _ ⟨q, rfl⟩
      exact q
  case ready =>
    refine run fun u e => .ite (fun p => ?_) fun _ => .pure' r
    have live : u.phase ≠ .dead := fun d => by simp [d] at p
    refine (pays_latches h' _ _ _).bind ?_
    rintro z _ ⟨q, rfl⟩
    exact .ite (fun _ => .spend_map (K.finish ..) fun _ => Room.put (q ▸ r) (q ▸ e) live _) fun _ => .pure' (show Room z.2.runs k from q ▸ r)
  case «open» =>
    refine run fun u e => .ite (fun p => ?_) fun _ => .pure' r
    obtain ⟨l, le, d⟩ := r.dies e fun d => by simp [d] at p
    exact .spend_map (K.shows ..) fun _ => d _ rfl
  case pads => exact run fun u e => .ite (fun _ => .pure' r) fun _ => .pure' r
  case entry => exact run fun u e => .ite (fun _ => .pure' r) fun _ => .pure' r
  case result => exact .spend_map (K.result ..) fun _ => r
end ExactSeeds.Robust.Join.Proof.Counting
