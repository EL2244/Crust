import Refine.FrazilRobust.Proof.Coordinator.Lists
/-! # The counts of open elements -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable {g : Group} {p : Profile} {y : Tale} {h n k : ℕ} {c : Course} {H : Prop}

/-- The groups of one step, and the elements of a kind among groups. -/
def stepSheaves (p : Profile) (y : Tale) (h : ℕ) (s : Stride × ℕ) : List Sheaf :=
  let a := y.releasedIn s.2; let b := a + s.1.released; let d := s.1.d
  (if a = 0 ∧ 0 < b then [⟨d, 1, 0, 0, p.t.val⟩] else []) ++ (if a < b then [⟨d, 2, a, b, p.f.val + 1⟩] else []) ++
    (List.range' a (min b h - a)).map (⟨d, 3, ·, 0, p.t.val⟩) ++ (List.range' (y.maskedIn s.2) s.1.masked).map (⟨d, 4, ·, 0, 1⟩)
theorem sheaves_eq : y.sheaves p h = ⟨y.first, 0, 0, 0, 2⟩ :: y.steps.zipIdx.flatMap (stepSheaves p y h) := rfl
def countIn (z : List Sheaf) (k : ℕ) : ℕ := ((z.filter (·.kind = k)).map (·.count)).sum
@[simp] theorem countIn_nil : countIn [] k = 0 := rfl
theorem countIn_append (a b : List Sheaf) : countIn (a ++ b) k = countIn a k + countIn b k := by simp [countIn]
theorem countIn_cons (a : Sheaf) (b : List Sheaf) : countIn (a :: b) k = (if a.kind = k then a.count else 0) + countIn b k := by
  by_cases e : a.kind = k <;> simp [countIn, e]
theorem countIn_take (z : List Sheaf) (i : ℕ) : countIn (z.take i) k ≤ countIn z k := by
  conv_rhs => rw [← List.take_append_drop i z, countIn_append]
  omega
theorem countIn_le (z : List Sheaf) : countIn z k ≤ (z.map (·.count + 1)).sum := by
  induction z with
  | nil => simp
  | cons a z ih => rw [countIn_cons, List.map_cons, List.sum_cons]; split <;> omega
theorem countsOf_kind (z : List Sheaf) (k : ℕ) : countsOf (z.filter (·.kind = k)) = if OverP k then (0, countIn z k) else (countIn z k, 0) := by
  have e (f : Sheaf → Bool) (v : Bool) (hf : ∀ b, b.kind = k → f b = v) : (z.filter (·.kind = k)).filter f = if v then z.filter (·.kind = k) else [] := by
    cases v
    · exact List.filter_eq_nil_iff.2 fun b m => by simp [hf b (by simpa using (List.mem_filter.1 m).2)]
    · exact List.filter_eq_self.2 fun b m => hf b (by simpa using (List.mem_filter.1 m).2)
  unfold countsOf
  by_cases o : OverP k
  · rw [e _ false fun b hb => by simp [hb, o], e _ true fun b hb => by simp [hb, o], if_pos o]; rfl
  · rw [e _ true fun b hb => by simp [hb, o], e _ false fun b hb => by simp [hb, o], if_neg o]; rfl
theorem sheaf_kind {b} (m : b ∈ y.sheaves p h) :
    b.kind < 5 ∧ (b.kind = 0 → b.count = 2) ∧ (b.kind = 1 ∨ b.kind = 3 → b.count = p.t.val) ∧ (b.kind = 3 → b.position < h) := by
  rw [sheaves_eq, List.mem_cons, List.mem_flatMap] at m
  rcases m with rfl | ⟨s, -, m⟩
  · simp
  · simp only [stepSheaves, List.mem_append, List.mem_map, List.mem_ite_nil_right, List.mem_singleton, List.mem_range'_1] at m
    rcases m with ((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, -, rfl⟩ <;> simp
    omega
/-- What a step adds to the elements in the clear. -/
def gain (p : Profile) (y : Tale) (k : ℕ) (s : Stride × ℕ) : ℕ :=
  if k = 1 then (if y.releasedIn s.2 = 0 ∧ 0 < s.1.released then p.t.val else 0) else if k = 2 then (if 0 < s.1.released then p.f.val + 1 else 0)
  else if k = 4 then s.1.masked else 0
theorem countIn_range (f : ℕ → Sheaf) (j n : ℕ) (hf : ∀ i, (f i).kind = j ∧ (f i).count = n) (l : List ℕ) :
    countIn (l.map f) k = if j = k then l.length * n else 0 := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, countIn_cons, ih, (hf a).1, (hf a).2, List.length_cons, Nat.succ_mul]; split <;> omega
theorem countIn_step (hk : k ≠ 3 ∨ h = 0) (s) : countIn (stepSheaves p y h s) k = gain p y k s := by
  unfold stepSheaves gain
  simp only [countIn_append]
  rw [countIn_range _ 3 p.t.val fun _ => ⟨rfl, rfl⟩, countIn_range _ 4 1 fun _ => ⟨rfl, rfl⟩]
  have one (c : Prop) [Decidable c] (b : Sheaf) : countIn (if c then [b] else []) k = if c ∧ b.kind = k then b.count else 0 := by
    by_cases e : c <;> simp [e, countIn_cons]
  rw [one, one, List.length_range', List.length_range']
  dsimp only
  have : h = 0 → (min (y.releasedIn s.2 + s.1.released) h - y.releasedIn s.2) * p.t.val = 0 := fun e => by simp [e]
  split_ifs <;> omega
theorem countIn_sheaves (hk : k ≠ 3 ∨ h = 0) : countIn (y.sheaves p h) k = (if k = 0 then 2 else 0) + (y.steps.zipIdx.map (gain p y k)).sum := by
  rw [sheaves_eq, countIn_cons]
  congr 1
  · simp [eq_comm]
  · induction y.steps.zipIdx with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, countIn_append, ih, countIn_step hk]; rfl
/-- The elements of a kind that a signer has sent in the clear on the first n steps. -/
def sentBy (p : Profile) (y : Tale) (n k : ℕ) : ℕ := countIn ({ y with steps := y.steps.take n }.sheaves p 0) k
theorem sentBy_eq : sentBy p y n k = (if k = 0 then 2 else 0) + ((y.steps.zipIdx.take n).map (gain p y k)).sum := by
  rw [sentBy, countIn_sheaves (.inr rfl)]
  congr 2
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have : i < n := by simp at h1; omega
  simp [gain, Tale.releasedIn, List.take_take, Nat.min_eq_left this.le]
theorem sentBy_all (hk : k ≠ 3) : countIn (y.sheaves p h) k = sentBy p y y.steps.length k := by
  rw [sentBy_eq, countIn_sheaves (.inl hk), List.take_of_length_le (by simp)]
theorem sentBy_succ (hn : n < y.steps.length) : sentBy p y (n + 1) k = sentBy p y n k + gain p y k (y.steps[n], n) := by
  rw [sentBy_eq, sentBy_eq, take_step _ (by simpa using hn), List.map_append, List.sum_append]; simp [Nat.add_assoc]
theorem sentBy_forms (hn : n ≤ y.steps.length) : sentBy p y n 0 = 2 ∧ sentBy p y n 1 = (if 0 < y.releasedIn n then p.t.val else 0) ∧
    sentBy p y n 2 ≤ n * (p.f.val + 1) ∧ sentBy p y n 3 = 0 ∧ sentBy p y n 4 = y.maskedIn n := by
  induction n with
  | zero => simp [sentBy_eq, Tale.releasedIn, Tale.maskedIn]
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := ih (by omega)
    have hn : n < y.steps.length := hn
    simp only [sentBy_succ hn, maskedIn_succ y hn, releasedIn_succ y hn, gain, h0, h1, h3, h4, Nat.succ_mul]
    refine ⟨by simp, ?_, ?_, by simp, by simp⟩ <;> simp <;> split_ifs <;> omega
theorem small_steps (hp : p.t.val ≤ 17 ∧ p.f.val ≤ 8) (l : List (Stride × ℕ)) : ((l.flatMap (stepSheaves p y h)).map (·.count + 1)).sum ≤
    28 * l.length + 18 * (l.map (·.1.released)).sum + 2 * (l.map (·.1.masked)).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    have a : (min (y.releasedIn s.2 + s.1.released) h - y.releasedIn s.2) * (p.t.val + 1) ≤ s.1.released * 18 := Nat.mul_le_mul (by omega) (by omega)
    have : ((stepSheaves p y h s).map (·.count + 1)).sum ≤ 28 + 18 * s.1.released + 2 * s.1.masked := by
      unfold stepSheaves
      dsimp only
      split_ifs <;> simp [Function.comp_def] <;> omega
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.length_cons]
    omega

/-! ## What a signer has sent -/
/-- The counts of the elements in the clear, by kind. -/
def Counts (v : Voice) (f : ℕ → ℕ) : Prop :=
  v.sent.length = 5 ∧ ∀ k < 5, (v.sent[k]!.k.length, v.sent[k]!.p.length) = if OverP k then (0, f k) else (f k, 0)
theorem counts_iff (v : Voice) (f : ℕ → ℕ) :
    v.sent.map (fun x => (x.k.length, x.p.length)) = (List.range 5).map (fun k => if OverP k then (0, f k) else (f k, 0)) ↔ Counts v f := by
  refine ⟨fun e => ?_, fun e => List.ext_getElem (by simp [e.1]) fun i h1 h2 => ?_⟩
  · have l : v.sent.length = 5 := by simpa using congrArg List.length e
    refine ⟨l, fun k hk => ?_⟩
    have := map_at e k (by omega)
    rw [getElem!_pos v.sent k (by omega), this]; simp
  · have hi : i < 5 := by simpa using h2
    have := e.2 i hi
    rw [getElem!_pos v.sent i (by simpa using h1)] at this
    simp [this]
theorem fit_counts : (fun kind => if H then countsOf (({ y with steps := y.steps.take n }.sheaves p 0).filter (·.kind = kind)) else (0, 0)) =
    fun k => if OverP k then (0, if H then sentBy p y n k else 0) else (if H then sentBy p y n k else 0, 0) := by
  funext k
  rw [countsOf_kind]
  split_ifs <;> rfl
theorem _root_.Refine.FrazilRobust.FitCourse.voice (h : FitCourse g c n H) {v} (m : v ∈ c.voices) :
    v.terms.length = c.opened ∧ (∀ x ∈ v.terms, x.1.length = g.profile.t.val) ∧ Counts v fun k => if H then sentBy g.profile c.tale n k else 0 := by
  obtain ⟨a, b, e⟩ := h.voices.2 v m
  rw [fit_counts] at e
  exact ⟨a, b, (counts_iff ..).1 e⟩
/-- The same list with other voices. -/
theorem _root_.Refine.FrazilRobust.FitCourse.voiced (h : FitCourse g c n H) {n' : ℕ} {H' : Prop} {l : List Voice} {k U s}
    (hl : l.length = g.profile.t.val) (ht : 0 < g.profile.t.val) (hU : U < 2 ^ g.profile.n.val) (hs : ∀ x ∈ s, x.1 ||| x.2 < 2 ^ g.profile.n.val)
    (hv : ∀ v ∈ l, v.terms.length = k ∧ (∀ x ∈ v.terms, x.1.length = g.profile.t.val) ∧ Counts v fun k => if H' then sentBy g.profile c.tale n' k else 0) :
    FitCourse g { c with voices := l, missed := U, shown := s } n' H' ∧ Course.opened { c with voices := l, missed := U, shown := s } = k := by
  have o : Course.opened { c with voices := l, missed := U, shown := s } = k := by
    show l[0]!.terms.length = k
    rw [getElem!_pos l 0 (by omega)]; exact (hv _ (List.getElem_mem _)).1
  refine ⟨⟨h.tale, h.names, ⟨h.picks.1, or_lt_iff.2 ⟨hU, h.cut_lt⟩, hs⟩, hl, fun v m => ⟨by rw [o, (hv v m).1], (hv v m).2.1, ?_⟩⟩, o⟩
  rw [fit_counts]
  exact (counts_iff ..).2 (hv v m).2.2

end Refine.FrazilRobust.Proof.Bureau
