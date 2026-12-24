import Refine.Frazil.Proof.Joined.Key.Lays
import Refine.Frazil.Proof.Keygen.Rounds
import Refine.SeedEngine.Proof.Plan.Codes
/-! # Replies that stand, and what they hold -/
noncomputable section
namespace Refine.Frazil.Joined.Key
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Refine.SeedEngine.Batch Classical
open frazil.profile (Profile)
open frazil.keygen (Layout)
open seed_engine.program (Plan Program Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Refine.SeedEngine.Batch.Proof
variable {P : Plan}

/-- The replies of the open places before round n are there. -/
def Heard (P : Plan) (v : ℕ → Vec) (n : ℕ) : Prop := ∀ q < P.steps.val.length, (step P q).round.val < n →
  (step P q).mask = none → ∀ u ∈ (step P q).public, (v u.val).There
theorem sum_there {ring c parts v} (hr : RingOk ring) (h : sumOf ring c parts = some v) : v.There := by
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
  have all : ∀ a ∈ l, a.Has ring c := by
    clear h
    induction parts generalizing l with
    | nil => cases hl; simp
    | cons b parts ih =>
      simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hl
      obtain ⟨a, ha, r, hr', rfl⟩ := hl
      exact fun z m => (List.mem_cons.1 m).elim (· ▸ has_of_decode hr ha) (ih r hr' z)
  exact (List.foldlRecOn (motive := fun z : Vec => z.Has ring c) l _ (Vec.has_zero ..) fun z hz a m => hz.add (all a m)).there
theorem put_self {u : Public} {v : Vec} {x : ℕ → Vec} (h : v.There) : (put (some u) v x u.val).There := by simpa [put] using h
theorem there_put {o : Option Public} {v : Vec} {x : ℕ → Vec} (hv : v.There) {u : ℕ} (h : (x u).There) : (put o v x u).There := by
  cases o with
  | none => exact h
  | some a =>
    by_cases e : u = a.val
    · exact e ▸ put_self hv
    · simpa [put, Function.update_of_ne e] using h
theorem answer_keeps (R : Plain P) {r i : ℕ} {m a} (hq : (Batch.places P r)[i]! < P.steps.val.length) (h : answer P r m i = some a) (v : ℕ → Vec) :
    (∀ u, (v u).There → (a.keep v u).There) ∧
      ((step P (Batch.places P r)[i]!).mask = none → ∀ u ∈ (step P (Batch.places P r)[i]!).public, (a.keep v u.val).There) := by
  have S := (R.sized hq).ring
  unfold answer at h
  dsimp only at h
  generalize (Batch.places P r)[i]! = q at *
  split at h
  · obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 h
    have t (l) : (residuesOf l).There := by simp [residuesOf, Vec.There]
    refine ⟨fun u hu => there_put (t _) (there_put (by simp [Vec.There]) hu), fun _ u hu => ?_⟩
    rw [show (step P q).public = some u from hu]; exact put_self (t _)
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    have t : z.There := by
      split at hz
      · cases hz; unfold Batch.unpacked; dsimp only
        split
        · simp [Vec.There]
        · split <;> simp [Vec.There, numbersOf]
      · exact sum_there S hz
    refine ⟨fun u hu => ?_, fun e u hu => ?_⟩
    · dsimp only; split
      · exact there_put t hu
      · exact hu
    · dsimp only; rw [if_pos e, show (step P q).public = some u from hu]; exact put_self t
theorem fold_keeps {α : Type} (f : α → (ℕ → Vec) → ℕ → Vec) (l : List α) (h : ∀ a ∈ l, ∀ v u, (v u).There → (f a v u).There) (v : ℕ → Vec) :
    (∀ u, (v u).There → (l.foldl (fun y a => f a y) v u).There) ∧
      ∀ a ∈ l, ∀ u, (∀ v, (f a v u).There) → (l.foldl (fun y a => f a y) v u).There := by
  induction l generalizing v with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih (fun b m => h b (List.mem_cons_of_mem _ m)) (f a v)
    exact ⟨fun u t => h1 u (h a List.mem_cons_self v u t), fun b m u t => (List.mem_cons.1 m).elim (fun e => h1 u (e ▸ t v)) (h2 b · u t)⟩
theorem coordinate_heard (R : Plain P) {x : Coordinator} {m out} (h : ∀ n ∈ x.next, Heard P x.publics n)
    (e : (coordinate P x m).1 = .ok out) : ∀ n ∈ (coordinate P x m).2.next, Heard P (coordinate P x m).2.publics n := by
  unfold coordinate at e ⊢
  cases hr : x.next with
  | none => simp [hr] at e
  | some r =>
    have H := h r hr
    simp only [hr] at e ⊢
    split_ifs at e ⊢ with c1 c2 c3 c4
    · generalize unsealed P r x.g m = m at c3 ⊢
      rintro n ⟨⟩ q hq lt
      have mem {i} (hi : i < (Batch.places P r).length) := (R.mem_places c2.1 c2.2).1 (getElem!_pos (Batch.places P r) i hi ▸ List.getElem_mem hi)
      have ea : answers P r m = (List.range (Batch.places P r).length).filterMap (answer P r m) := by
        rw [answers, if_pos c3.1, List.takeWhile_eq_self_iff.2 fun i hi => c3.2.1 i (List.mem_range.1 hi)]
      obtain ⟨k1, k2⟩ := fold_keeps (fun a : Answer => a.keep) (answers P r m) (fun a ma v => by
        obtain ⟨i, hi, ei⟩ := List.mem_filterMap.1 (ea ▸ ma)
        exact (answer_keeps R (mem (List.mem_range.1 hi)).1 ei v).1) x.publics
      by_cases c : (step P q).round.val = r
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((R.mem_places c2.1 c2.2).2 ⟨hq, c⟩)
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (c3.2.1 i hi)
        have ma : a ∈ answers P r m := ea ▸ List.mem_filterMap.2 ⟨i, List.mem_range.2 hi, ha⟩
        have t := answer_keeps R (mem hi).1 ha
        rw [getElem!_pos _ i hi] at t
        exact fun e u hu => k2 a ma _ fun v => (t v).2 e u hu
      · exact fun e u hu => k1 _ (H q hq (by omega) e u hu)
    all_goals
      intro n hn q hq lt
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hn
      have := (R.steps q hq).2.2.2
      exact H q hq (by omega)

/-! ## ρ and t -/
variable {p : Profile} {l : Layout} {v : List Data} {x : ℕ → Vec}
theorem shown_at (S : Shows P v x) {u : Public} {ring c} (h : IsShown P u.val ring c) :
    ∃ d, v[u.val]? = some d ∧ IsVec (Batch.deg P) 1 ring c d (x u.val) := by
  have lt : u.val < v.length := S.1 ▸ h.1
  exact ⟨v[u.val], List.getElem?_eq_getElem lt, h.2.1 ▸ h.2.2.1 ▸ (S.2 _ lt).resolve_right fun c => h.2.2.2 c.1⟩
theorem has_rho (S : Shows P v x) (h : IsShown P l.rho.val .Bit 256) (t : (x l.rho.val).There) : Keygen.HasRho v l := by
  obtain ⟨d, e, i⟩ := shown_at S h
  obtain ⟨a, rfl, -, b, -⟩ := i.bit t
  simp only [Keygen.HasRho, e, Keygen.wordsIn, b]; norm_num
theorem sum_sizes (hp : Loose p) {n : ℕ} (hn : 25 ≤ n) : ∀ k ≤ p.n.val, ((List.range k).map (Keygen.size p n)).sum = cut p n k
  | 0, _ => (Proof.cut_le (p := p) hp n).1.symm
  | k + 1, h => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_sizes hp hn k (by omega)]
    simpa using (Keygen.Proof.size_facts hp hn (k := k) h).1
theorem flat_sizes {α β : Type} (hp : Loose p) {n : ℕ} (hn : 25 ≤ n) {a : List α} {f : α → List β} (ha : a.length = p.n.val)
    (h : ∀ k (hk : k < a.length), (f a[k]).length = Keygen.size p n k) : (a.flatMap f).length = n := by
  rw [List.length_flatMap, ← (Proof.cut_le (p := p) hp n).2.1, ← sum_sizes hp hn _ le_rfl]
  exact congrArg List.sum (List.ext_getElem (by simp [ha]) fun k h1 _ => by simpa using h k (by simpa using h1))
theorem has_t (hp : Loose p) (L : Lays p l P) (S : Shows P v x) (t : ∀ y ∈ l.t.val, (x y.2.val).There) : Keygen.HasT v l := by
  have one (k) (hk : k < l.t.val.length) : (nats (Keygen.residuesIn v[l.t.val[k].2.val]?)).length = Keygen.size p 1536 k ∧
      ∀ y ∈ nats (Keygen.residuesIn v[l.t.val[k].2.val]?), y < q := by
    obtain ⟨d, e, i⟩ := shown_at S (L.t.2 k hk).1
    obtain ⟨a, rfl, -, b, c⟩ := i.residue (t _ (List.getElem_mem hk))
    refine ⟨by simp [e, Keygen.residuesIn, nats, b], fun y hy => ?_⟩
    rw [e] at hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    exact c z hz
  refine ⟨fun y hy => ?_, flat_sizes hp (by norm_num) L.t.1 fun k hk => (one k hk).1, fun y hy => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    exact S.1 ▸ (L.t.2 k hk).1.1
  · obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    exact (one k hk).2 y hy

end Refine.Frazil.Joined.Key
