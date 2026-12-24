import RobustTables.Proof.Joined.Whole.Counts
import RobustTables.Proof.Sworn.Clashes

/-! # Digests rarely collide -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open RobustTables.Sworn.Clashing (list_union one_value)
namespace Clashing
section Table
variable {Z : Type} {V : Z → Type} {μ : (z : Z) → PMF (V z)} {z : Z} {T : Tab V} {r : V z × Tab V} (hr : r ∈ (ro μ z T).support)
include hr
theorem ro_same : r.2 z = some r.1 := by rw [(mem_ro _ hr).1, update_self]
theorem ro_other {y : Z} (h : y ≠ z) : r.2 y = T y := by rw [(mem_ro _ hr).1, update_of_ne h]
end Table
variable (S : Setup E J) (ν : Shares → PMF Pair)

/-- The record of calls, the state of the game below and the table of all oracles. -/
abbrev St (E : RobustTools.Extra (F.setting C C')) (J : Y.firm.Knit) := Note C J × Inside E J.toJoint × Tab (Oracle.Val (E := E) (J := J))
/-- The host of the calls of the simulator, under random oracles. -/
def drawing : (z : Lower E J) → St E J → PMF (Lower.Val z × St E J) := under (under (ro (laws E J ν)) (playing S)) noting
theorem mean_simRun (e : Hid E) (A : Player E J (Bytes × Sig)) (φ : Note C J → ℝ≥0∞) : mean (drawn ν (simRun S e A)) (fun r => φ r.2) =
    mean (lawWith (drawing S ν) (core S.X S.many A) ([], first J e, fun _ => none)) fun r => φ r.2.1 := by
  rw [drawn, MoulinCores.Blur.lazy_ro, mean_map, simRun, mean_lawWith_seq]
  simp only [mean_lawWith_map, mean_const]
  rw [mean_lawWith_serve, mean_lawWith_serve]
  rfl
/-- Code of the game below leaves the further oracles as they are. -/
theorem lift_keeps {α : Type} (c : Prog (Low E J) Low.Val α) (T : Tab (Oracle.Val (E := E) (J := J))) :
    ∀ r ∈ (lawWith (ro (laws E J ν)) (lift c) T).support, ∀ z, r.2 (.inr z) = T (.inr z) := by
  rw [lift, lawWith_via]
  refine lawWith_inv (Inv := fun T' : Tab (Oracle.Val (E := E) (J := J)) => ∀ z, T' (.inr z) = T (.inr z)) (fun x T' h r hr z => ?_) c fun _ => rfl
  rw [lawWith_call] at hr
  rw [ro_other hr (by simp), h]
theorem drawing_more (z : More J C) (N s T) : drawing S ν (.inr (.inl z)) (N, s, T) =
    (ro (laws E J ν) (.inr (.inl z)) T).map fun r => (r.1, noted z r.1 N, s, r.2) := by
  simp only [drawing, under, noting, playing, extra, own, lawWith_map, lawWith_call, PMF.map_comp]; rfl
/-- All other calls keep the record and these oracles. -/
theorem drawing_rest {x : Lower E J} (hx : ∀ z, x ≠ .inr (.inl z)) (N s T) : ∀ r ∈ (drawing S ν x (N, s, T)).support,
    r.2.1 = N ∧ ∀ z, r.2.2.2 (.inr (.inl z)) = T (.inr (.inl z)) := by
  intro r hr
  rcases x with (z | x) | z | u
  · simp only [drawing, under, noting, playing, lawWith_map, lawWith_call, PMF.map_comp, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact ⟨rfl, fun z => ro_other hy (by simp)⟩
  · simp only [drawing, under, noting, playing, lawWith_map, lawWith_call, PMF.map_comp, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact ⟨rfl, fun z => lift_keeps ν _ T y hy _⟩
  · exact (hx z rfl).elim
  · simp only [drawing, under, noting, playing, extra, own, lawWith_map, lawWith_call, PMF.map_comp, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact ⟨rfl, fun z => ro_other hy (by simp)⟩

section Marks
variable {D : Type} (f : (z : More J C) × z.Val → Option D) (mark : More J C → Bool) (γ : ℝ≥0∞)
/-- The calls that mark marks. -/
def marked : Lower E J → Bool | .inr (.inl z) => mark z | _ => false
/-- Only marked oracles give digests, their calls are recorded, and a new digest meets a given one with a chance of at most γ. -/
structure Marks (E : RobustTools.Extra (F.setting C C')) : Prop where
  off : ∀ z v, mark z = false → f ⟨z, v⟩ = none
  kept : ∀ z v N, mark z = true → noted z v N = ⟨z, v⟩ :: N
  rare : ∀ z y, mark z = true → mean (laws E J ν (.inr (.inl z))) (fun v => ind (f ⟨z, v⟩ = some y)) ≤ γ
theorem noted_cases (z : More J C) (v N) : noted z v N = N ∨ noted z v N = ⟨z, v⟩ :: N := by cases z <;> first | exact .inr rfl | exact .inl rfl
/-- The marked entries are counted, and each drawn value of a marked oracle is recorded. -/
def Counted (n k : ℕ) (s : St E J) : Prop :=
  (s.1.filter fun x => mark x.1).length + k ≤ n ∧ ∀ z v, mark z = true → s.2.2 (.inr (.inl z)) = some v → ⟨z, v⟩ ∈ s.1
variable {f mark γ ν}
theorem clash_cons {x} {N : Note C J} (h : Clash f (x :: N)) : Clash f N ∨ x ∉ N ∧ ∃ y ∈ N, f x ≠ none ∧ f x = f y := by
  by_cases m : x ∈ N
  · obtain ⟨a, ha, b, hb, e⟩ := h
    exact .inl ⟨a, (List.mem_cons.1 ha).elim (· ▸ m) id, b, (List.mem_cons.1 hb).elim (· ▸ m) id, e⟩
  obtain ⟨a, ha, b, hb, ne, s, e⟩ := h
  rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
  exacts [(ne rfl).elim, .inr ⟨m, b, hb', s, e⟩, .inr ⟨m, a, ha', e ▸ s, e.symm⟩, .inl ⟨a, ha', b, hb', ne, s, e⟩]
theorem counted_step (h : Marks ν f mark γ E) (n : ℕ) (x : Lower E J) (s : St E J) (k : ℕ) (l : (marked mark x).toNat ≤ k) (i : Counted mark n k s) :
    ∀ r ∈ (drawing S ν x s).support, Counted mark n (k - (marked mark x).toNat) r.2 := by
  obtain ⟨N, s, T⟩ := s
  intro r hr
  by_cases e : ∃ z, x = .inr (.inl z)
  · obtain ⟨z, rfl⟩ := e
    rw [drawing_more] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have a := i.1
    have sub {i} (hw : i ∈ N) : i ∈ noted z y.1 N := by rcases noted_cases z y.1 N with c | c <;> simp [c, hw]
    refine ⟨?_, fun o v m e => ?_⟩
    · simp only [marked] at l a ⊢
      rcases noted_cases z y.1 N with c | c <;> rw [c]
      · omega
      · rw [List.filter_cons]
        revert l
        cases mark z <;> simp <;> omega
    · by_cases c : o = z
      · subst c
        rw [h.kept _ _ _ m, Option.some.inj ((ro_same hy).symm.trans e)]
        exact List.mem_cons_self
      · exact sub (i.2 o v m ((ro_other hy (by simpa using c)).symm.trans e))
  · obtain ⟨a, b⟩ := drawing_rest S ν (fun z c => e ⟨z, c⟩) N s T r hr
    exact ⟨by rw [a]; have := i.1; dsimp only at this; omega, fun z v m c => a ▸ i.2 z v m ((b z).symm.trans c)⟩
theorem clash_step (h : Marks ν f mark γ E) (n : ℕ) (x : Lower E J) (s : St E J) (k : ℕ) (i : Counted mark n k s) :
    mean (drawing S ν x s) (fun r => ind (Clash f r.2.1)) ≤ ind (Clash f s.1) + (marked mark x).toNat * (n * γ) := by
  obtain ⟨N, s, T⟩ := s
  by_cases e : ∃ z, x = .inr (.inl z)
  swap
  · exact mean_le _ fun r hr => le_trans (by rw [(drawing_rest S ν (fun z c => e ⟨z, c⟩) N s T r hr).1]) le_self_add
  obtain ⟨z, rfl⟩ := e
  rw [drawing_more, mean_map]
  dsimp only [marked]
  cases m : mark z with
  | false =>
    refine (mean_le _ fun r _ => ind_mono fun c => ?_).trans le_self_add
    rcases noted_cases z r.1 N with a | a <;> rw [a] at c
    · exact c
    · exact (clash_cons c).resolve_right fun ⟨_, _, _, b, _⟩ => b (h.off _ _ m)
  | true =>
    simp only [h.kept _ _ _ m, Bool.toNat_true, Nat.cast_one, one_mul]
    rcases t : T (.inr (.inl z)) with _ | v
    · rw [ro_none _ t, mean_map]
      calc _ ≤ mean (laws E J ν (.inr (.inl z))) (fun v => ind (Clash f N) + ind (∃ y ∈ N.filter fun x => mark x.1, ∃ o, f y = some o ∧ f ⟨z, v⟩ = some o)) :=
            mean_mono _ fun v _ => (ind_mono fun c => (clash_cons c).imp_right fun ⟨_, y, hy, a, b⟩ => by
              obtain ⟨o, hw⟩ := Option.ne_none_iff_exists'.1 a
              refine ⟨y, List.mem_filter.2 ⟨hy, ?_⟩, o, b ▸ hw, hw⟩
              by_contra c
              exact a (b.trans (h.off y.1 y.2 (by simpa using c)))).trans (ind_or_le _ _)
        _ ≤ ind (Clash f N) + (N.filter fun x => mark x.1).length * γ := by
            rw [mean_add, mean_const]
            refine add_le_add le_rfl (list_union _ _ _ fun y _ => ?_)
            rcases e : f y with _ | o
            · simp
            · exact (mean_mono _ fun v _ => ind_mono fun ⟨u, a, b⟩ => Option.some.inj a ▸ b).trans (h.rare z o m)
        _ ≤ _ := by
            have : (N.filter fun x => mark x.1).length ≤ n := le_self_add.trans i.1
            gcongr
    · rw [ro_some _ t, mean_pure]
      exact (ind_mono fun c => (clash_cons c).resolve_right fun a => a.1 (i.2 z v m t)).trans le_self_add
/-- **The birthday bound on recorded calls.** -/
theorem clash_le (h : Marks ν f mark γ E) {e : Hid E} {A : Player E J (Bytes × Sig)} {n : ℕ} (hA : Law.Calls (marked mark) (core S.X S.many A) n) :
    mean (drawn ν (simRun S e A)) (fun r => ind (Clash f r.2)) ≤ n * (n * γ) := by
  rw [mean_simRun S ν e A fun N => ind (Clash f N)]
  have := mean_lawWith_le_calls (h := drawing S ν) (Ψ := fun s => ind (Clash f s.1)) (Inv := Counted mark n) (counted_step S h n)
    (fun x s k _ i => clash_step S h n x s k i) hA hA (s := ([], first J e, fun _ => none)) ⟨by simp, nofun⟩
  simpa [Clash] using this
end Marks

def digests : More J C → Bool | .name .. | .sketch .. => true | _ => false
def summaries : More J C → Bool | .summary _ => true | _ => false
theorem digest_marks : Marks ν (digestOf (J := J) (C := C)) digests (Fintype.card J.Y.Dg : ℝ≥0∞)⁻¹ E where
  off z v e := by cases z <;> first | rfl | cases e
  kept z v N e := by cases z <;> first | rfl | cases e
  rare z y e := by cases z <;> first | exact one_value J.Y.Dg y | cases e
theorem summary_marks : Marks ν (summaryOf (J := J) (C := C)) summaries (Fintype.card J.Y.Sm : ℝ≥0∞)⁻¹ E where
  off z v e := by cases z <;> first | rfl | cases e
  kept z v N e := by cases z <;> first | rfl | cases e
  rare z y e := by cases z <;> first | exact one_value J.Y.Sm y | cases e
open Counting in
/-- Each call of the adversary makes at most one marked call, if d + e ≤ 1 bounds those for digests and summaries. -/
theorem marked_calls {mark : More J C → Bool} {d e : ℕ} (de : d + e ≤ 1) (step : ∀ r g y, mark (.step r g y) = false)
    (name : ∀ j y, (mark (.name j y)).toNat ≤ d) (sketch : ∀ j y, (mark (.sketch j y)).toNat ≤ d) (summary : ∀ z, (mark (.summary z)).toNat ≤ e)
    {α : Type} {A : Player E J α} {h h' h'' m b a g : ℕ} (hA : A.Calls h h' h'' m b a g) : Law.Calls (marked mark) (core S.X S.many A) (h' + m) := by
  refine (pays_iff.1 ((pays_core S.X S.many (a := 0) (b := 0) (r := 0) (d := d) (e := e) (u := 1)
    ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl, rfl,
      fun r g y => by simp [marked, step], name, sketch, summary, fun _ => Bool.toNat_le _, Nat.zero_le _⟩
    (fun _ => le_rfl) (fun x => by simp [marked]) (fun x hx => ?_) (weighed hA 1 1 0)).le (by omega))).law
  rw [onDeed_deed _ _ _ hx]
  split_ifs <;> omega
end Clashing
open Clashing

theorem clashes : Clashes := fun p F Y C C' E J _ _ S _ _ ν e A h h' h'' m b a g hA => by
  rw [sq, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_assoc]
  exact ⟨clash_le S (digest_marks ν) (marked_calls S (d := 1) (e := 0) le_rfl (fun _ _ _ => rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ => le_rfl) hA),
    clash_le S (summary_marks ν) (marked_calls S (d := 0) (e := 1) le_rfl (fun _ _ _ => rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ => le_rfl) hA)⟩

end RobustTables.Whole.Knit.Hop
