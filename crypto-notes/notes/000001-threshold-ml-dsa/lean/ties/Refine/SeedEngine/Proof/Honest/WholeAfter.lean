import Refine.SeedEngine.Proof.Honest.WholeDefs
import Refine.SeedEngine.Proof.Honest.Forms
import Refine.SeedEngine.Proof.Run.SafeBase
/-! # The memory after a reply -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Whole
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {T : Table} {aes : Cipher} {k : ℕ → keys.Keys} {done : ℕ} {g : Bytes} {x z x' y : ℕ → Party} {m reply : ℕ → Bytes}
  {c c' : Coordinator}

/-- The wires and the public vectors that a place writes. -/
def wiresOf (s : Step) : List ℕ := (s.mask.toList ++ s.out.toList).map (·.val)
def shownOf (s : Step) : List ℕ := (s.public.toList ++ s.voids.toList).map (·.val)
theorem put_other {o : Option Public} {u : ℕ} (h : u ∉ o.toList.map (·.val)) (v : Vec) (a : ℕ → Vec) : put o v a u = a u := by
  cases o with
  | none => rfl
  | some b => exact Function.update_of_ne (by simpa using h) ..
theorem shows_points {p w : ℕ} (F : OnFields P) (h : w ∉ wiresOf (step P p)) (e : Vec × Vec) (a : Mem) : (Party.shows P p e a).points w = a.points w := by
  unfold Party.shows wiresOf at *
  simp only [F.also, List.foldl_nil]
  generalize step P p = s at *
  cases h1 : s.mask <;> cases h2 : s.out <;> simp only [h1, h2] at h ⊢ <;> split_ifs <;> simp_all [Function.update_of_ne]
theorem shows_publics {p u : ℕ} (h : u ∉ shownOf (step P p)) (e : Vec × Vec) (a : Mem) : (Party.shows P p e a).publics u = a.publics u := by
  unfold Party.shows shownOf at *
  generalize step P p = s at *
  rw [List.map_append, List.mem_append, not_or] at h
  cases h1 : s.mask <;> cases h2 : s.out <;> dsimp only <;> split_ifs <;> simp only [put_other h.1, put_other h.2, h1, h2]
theorem shows_public {p : ℕ} {u : Public} (h : (step P p).public = some u) (hr : (step P p).ring ≠ .Bit) (e : Vec × Vec) (a : Mem) :
    (Party.shows P p e a).publics u.val = e.1 := by
  unfold Party.shows
  simp [h, hr, put]
theorem fold_skip {β : Type} (π : Mem → β) (F : Mem → ℕ → Mem) (l : List ℕ) (h : ∀ i ∈ l, ∀ a, π (F a i) = π a) (a : Mem) :
    π (l.foldl F a) = π a := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, ih (fun j hj => h j (List.mem_cons_of_mem _ hj)), h i List.mem_cons_self]
theorem range_split {n i : ℕ} (hi : i < n) : ∃ l, List.range n = List.range i ++ i :: l ∧ ∀ j ∈ l, i < j ∧ j < n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hi
  refine ⟨(List.range d).map (i + 1 + ·), ?_, fun j hj => ?_⟩
  · rw [show i + d + 1 = i + 1 + d by omega, List.range_add, List.range_succ, List.append_assoc]; rfl
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hj
    have := List.mem_range.1 ha
    omega
theorem apart_steps {f : Step → List ℕ} (h : (P.steps.val.flatMap f).Nodup) {p p' w : ℕ} (hp : p < P.steps.val.length)
    (hp' : p' < P.steps.val.length) (ne : p ≠ p') (hw : w ∈ f (step P p)) : w ∉ f (step P p') := fun hw' => by
  have := List.pairwise_iff_getElem.1 (List.nodup_flatMap.1 h).2
  rw [← step_eq hp] at hw
  rw [← step_eq hp'] at hw'
  rcases Nat.lt_or_gt_of_ne ne with c | c
  · exact this p p' hp hp' c hw hw'
  · exact this p' p hp' hp c hw' hw
theorem places_ne (h : OnFields P) {r i i' : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hi : i < (places P r).length) (hi' : i' < (places P r).length)
    (ne : i ≠ i') : (places P r)[i]! ≠ (places P r)[i']! := by
  rw [getElem!_pos (places P r) i hi, getElem!_pos (places P r) i' hi']
  exact fun e => ne ((List.Nodup.getElem_inj_iff ((h.places_sorted h1 h2).imp fun a => a.ne)).1 e)

/-- A place that the engine hands in is not packed, and holds no bits. -/
theorem handed_facts (h : OnFields P) {p : ℕ} (hp : p < P.steps.val.length) (hk : (step P p).kind = .Kept ∨ (step P p).kind = .Open)
    (hf : (step P p).form = none) : (step P p).packed = none ∧ (step P p).ring ≠ .Bit := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, pk, -, kd⟩ := h.stepsF p hp
  constructor
  · cases e : (step P p).packed with
    | none => rfl
    | some a => have := (pk a e).2.2.2.1; simp [hf] at this
  · rcases hk with e | e <;> simp only [e] at kd <;> exact kd.2 hf

/-- The wire and the public vector of a place after the reply, where e is what all targets read. -/
theorem after_place (_ok : RunOk P) (pl : Placed P) {y : ℕ → Mem} (h : Through P T aes k done g z x' m reply y) {i : ℕ}
    (hi : i < (places P (done + 1)).length) (hk : (step P (places P (done + 1))[i]!).kind = .Kept ∨ (step P (places P (done + 1))[i]!).kind = .Open)
    (hf : (step P (places P (done + 1))[i]!).form = none) {j : ℕ} (hj : j ∈ allTargets P) :
    let p := (places P (done + 1))[i]!
    (∀ a ∈ (step P p).mask, ∀ o ∈ (step P p).out, (y j).points o.val = ((z j).mem.points a.val).add (partSum P z p)) ∧
    ∀ u ∈ (step P p).public, (y j).publics u.val = partSum P z p := by
  intro p
  have hP := h.sending.plain
  have lt : ∀ n < (places P (done + 1)).length, (places P (done + 1))[n]! < P.steps.val.length :=
    fun n hn => Relay.place_lt hP (by omega) h.round hn
  obtain ⟨pk, nb⟩ := handed_facts hP (lt i hi) hk hf
  obtain ⟨u, c, ea⟩ := h.answer
  obtain ⟨reply', c', e, e1, -, e2, -⟩ := Honest.roundPasses_of padsCancel_holds aes P k (done + 1) g z x' m u h.sending h.round
  have same : reply j = reply' j := by
    rw [ea] at e1
    exact List.map_inj_left.1 (Except.ok.inj (Prod.mk.inj e1).1) j hj
  have nc : ∀ c, (step P (places P (done + 1))[i]!).kind ≠ .Cut c := fun c => by rcases hk with e | e <;> rw [e] <;> nofun
  have nl : ¬ IsLoose (step P (places P (done + 1))[i]!) := by rintro ⟨t, ht⟩; rcases hk with e | e <;> rw [e] at ht <;> cases ht
  have op : (x' j).openedAt (reply j) i = some (partSum P z p, .none) := by
    rw [same, (e2 i hi).2 j hj fun c => absurd c nl, (e2 i hi).1 nc, pk]; rfl
  obtain ⟨w, r1, r2⟩ := h.sending.round hj h.round
  obtain ⟨s1, s2, -⟩ := h.sending.state j hj
  obtain ⟨-, -, -, parts, -, -, r3⟩ := Party.round_ok (s1 ▸ hP) (by have := h.round; rw [s1]; omega) r1
  have t1 : (x' j).plan = P := by rw [r2, r3]; exact s1
  have t2 : (x' j).done + 1 = done + 1 := by rw [r2, r3]; exact s2
  have t3 : ∀ a, a ∉ dropsAt P done → (x' j).mem.points a = (z j).mem.points a := fun a ha => by
    rw [r2, r3]; exact if_neg ha
  obtain ⟨-, ey, all⟩ := h.after j hj
  obtain ⟨l, el, hl⟩ := range_split hi
  rw [ey, Party.afterReply, t1, t2, List.takeWhile_eq_self_iff.2 fun n hn =>
    Option.isSome_iff_ne_none.2 (all n (List.mem_range.1 hn)), el, List.foldl_append, List.foldl_cons, op, Option.getD_some]
  have ne := fun n hn e => places_ne hP (by omega) h.round hi hn (e : i ≠ n)
  refine ⟨fun a ha o ho => ?_, fun b hb => ?_⟩
  · have wa : a.val ∈ wiresOf (step P p) := by simp [wiresOf, show (step P p).mask = some a from ha]
    have wo : o.val ∈ wiresOf (step P p) := by simp [wiresOf, show (step P p).out = some o from ho]
    rw [fold_skip (·.points o.val) _ l fun n hn _ => shows_points hP (apart_steps pl.apart.1 (lt i hi) (lt n (hl n hn).2)
        (ne n (hl n hn).2 (hl n hn).1.ne) wo) _ _, shows_out ha ho (hP.also _),
      fold_skip (·.points a.val) _ _ fun n hn _ => shows_points hP (apart_steps pl.apart.1 (lt i hi) (lt n ((List.mem_range.1 hn).trans hi))
        (ne n ((List.mem_range.1 hn).trans hi) (List.mem_range.1 hn).ne') wa) _ _, t3]
    intro d
    have d1 : lastRead P a.val = done := by simpa using (List.mem_filter.1 d).2
    have d2 := Safe.read_mask (Safe.step_mem (lt i hi)) ha
    have d3 := hP.lengths.2.2.2.2.2.1
    have d4 := h.round
    have d5 : 4294967295 ≤ Usize.max := by scalar_tac
    rw [cap_eq] at d3
    omega
  · have wb : b.val ∈ shownOf (step P p) := by simp [shownOf, show (step P p).public = some b from hb]
    rw [fold_skip (·.publics b.val) _ l fun n hn _ => shows_publics (apart_steps pl.apart.2 (lt i hi) (lt n (hl n hn).2)
        (ne n (hl n hn).2 (hl n hn).1.ne) wb) _ _, shows_public hb nb]

end Refine.SeedEngine.Batch.Proof.Whole
