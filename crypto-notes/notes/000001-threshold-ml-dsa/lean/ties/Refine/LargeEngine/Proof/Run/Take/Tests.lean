import Refine.LargeEngine.Proof.Run.Take.Read
/-! The sum of MACs, notes and lists in a reply. -/
noncomputable section
namespace Refine.LargeEngine.Reply
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Proof

def sumTest (s : Party) (k : Keys) (σ : Stage) (b : Bytes) : Except Abort Unit :=
  if s.round ≤ 2 ∨ σ = .Echo then
    if 32 ≤ b.length ∧ (2 < s.round → b.length = 32) then
      if b.take 32 = macsFrom k (min (s.round - 1) 2) s.view then .ok () else .error .Test
    else .error .Malformed
  else .ok ()
def notesTest (s : Party) (b : Bytes) : Except Abort Unit :=
  if b.length = 32 * s.plan.terms.n.val then if (b.drop (32 * s.me)).take 32 = s.note then .ok () else .error .Test else .error .Malformed
def listLen (P : Plan) (σ : Stage) : ℕ := handedBytes (partsAt P σ) + 32
def listTest (s : Party) (k : Keys) (σ : Stage) (b : Bytes) : Except Abort (List Vector) :=
  if listLen s.plan σ ≤ b.length ∧ (σ = .Last → b.length ≤ listLen s.plan σ) then
    listTaken k (s.listNamed σ) (partsAt s.plan σ) s.listed (b.take (listLen s.plan σ)) else .error .Malformed
theorem listTest_last (s : Party) (k : Keys) (b : Bytes) :
    listTest s k .Last b = listTaken k (s.listNamed .Last) (partsAt s.plan .Last) s.listed b := by
  unfold listTest
  split
  · rename_i c; rw [List.take_of_length_le (c.2 rfl)]
  · rename_i c; rw [listTaken, if_pos fun e => c (by unfold listLen; omega)]

/-! ## The slots of a list -/
theorem openPart_shape {t : Terms} {p : list.Part} {b : Bytes} {x} (h : openPart t p b = .ok x) :
    Sized x.1 p.ring (t.slots.val * coords p.ring) p.count.val := by
  simp only [openPart] at h
  split at h
  · cases h
  rcases e : gridOf p.ring (bitsOf p.ring) ((p.degree.val + 1) * coords p.ring) p.count.val b with _ | K <;> rw [e] at h <;> cases h
  refine ⟨_, rfl, rfl, ?_⟩
  simp only [gridOf] at e
  split at e
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
  · cases e
theorem openParts_shape {t : Terms} {l : List list.Part} {b : Bytes} {x} (h : openParts t l b = .ok x) :
    List.Forall₂ (fun p v => Sized v p.ring (t.slots.val * coords p.ring) p.count.val) l x.1 := by
  induction l generalizing b x with
  | nil => cases h; exact .nil
  | cons p l ih =>
    rw [openParts] at h
    rcases e : openPart t p (b.take ((p.degree.val + 1) * partBytes p)) with _ | y <;> rw [e] at h
    · cases h
    rcases e' : openParts t l (b.drop ((p.degree.val + 1) * partBytes p)) with _ | z <;> rw [ok_bind, e'] at h <;> cases h
    exact .cons (openPart_shape e) (ih e')
theorem listTaken_shape {k : Keys} {ν b : Bytes} {l : List list.Part} {own v : List Vector} (h : listTaken k ν l own b = .ok v) :
    List.Forall₂ (fun p v => Sized v p.ring (k.terms.slots.val * coords p.ring) p.count.val) l v := by
  unfold listTaken at h
  split at h
  · cases h
  rcases e : openParts k.terms l (b.take (handedBytes l)) with _ | y <;> rw [e] at h
  · cases h
  simp only [Except.bind] at h
  split at h <;> cases h
  exact openParts_shape e

variable [W : Fact Words64]
theorem parts_spec {P : Plan} (hP : Formed P) (σ : Stage) : places.listed P σ ⦃ x => x.val = partsAt P σ ⦄ :=
  spec_mono ((ordered_holds W.out P hP).2.2.2.2 σ).2 fun x h => by simp [partsAt, ← h, Function.comp_def]
omit W in
theorem parts_ok {P : Plan} (hP : Formed P) (σ : Stage) : PartsOk (partsAt P σ) := by
  refine ⟨?_, fun p hp => ?_⟩
  · have := tests_le hP
    simp only [partsAt, listedParts, List.length_map]
    exact (List.length_filter_le ..).trans (by omega)
  · simp only [partsAt, listedParts, List.map_map, List.mem_map] at hp
    obtain ⟨T, -, rfl⟩ := hp
    have := ring_sizes T.ring
    have := Supply.sizes hP.terms
    have := Nat.div_le_self (degreeOf T.ring) (coords T.ring)
    have : (if σ = .Form then deg P.terms else P.terms.f.val) < 2 ^ 10 := by unfold deg; split <;> omega
    dsimp only [Function.comp]
    rw [Build.word_small (by omega), Build.word_small (by omega)]
    exact ⟨by omega, this⟩

variable (r : run.Run) (s : Party) (k : Keys) (σ : Stage) (b : Slice U8)
theorem take_sum_spec (hr : r.round.val = s.round) (h1 : 1 ≤ s.round) (hv : bytes r.view.val = s.view) (hk : Fit k) :
    run.Run.take_sum r k σ b ⦃ o => Matches (fun _ _ => True) o (sumTest s k σ (bytes b.val)) ⦄ := by
  unfold run.Run.take_sum sumTest
  rw [stageEq, bind_tc_ok, bytes_length]
  split
  · rename_i c
    rw [if_neg (show ¬ (s.round ≤ 2 ∨ σ = .Echo) by simp at c; scalar_tac)]; exact (spec_ok _).2 trivial
  rename_i c
  rw [if_pos (show s.round ≤ 2 ∨ σ = .Echo by simp at c; by_cases d : s.round ≤ 2; exacts [.inl d, .inr (c (by scalar_tac))])]
  apply spec_bind (Pₘ := fun (i : Usize) => i.val = min (s.round - 1) 2)
  · split
    · step as ⟨i, hi⟩; scalar_tac
    · simp only [spec_ok]; scalar_tac
  intro i hi
  apply spec_bind (Pₘ := fun (u : U8) => u.val = i.val)
  · have := Calls.macs.JOIN_val; have := Calls.macs.FIRST_val; have := Calls.macs.SECOND_val
    step as ⟨u, hu⟩
    have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases this with e | e | e <;> simp_all
  intro u hu
  step with Calls.rule.JOIN_spec as ⟨a⟩
  step with Calls.rule.FIRST_spec as ⟨a'⟩
  step with Calls.rule.SECOND_spec as ⟨a''⟩
  step as ⟨w, _⟩
  split
  · rename_i d
    rw [if_neg (by simp at d; scalar_tac)]; exact (spec_ok _).2 rfl
  rename_i d
  have d : 32 ≤ b.val.length ∧ (2 < s.round → b.val.length = 32) := by simp at d; scalar_tac
  rw [if_pos d]
  step as ⟨x, hx, _⟩
  step with Calls.macs.holds_spec k u r.view x r.without hk as ⟨y, hy⟩
  rw [hx, hu, hi, hv, show bytes (b.val.slice 0 32) = (bytes b.val).take 32 by simp [List.slice, bytes_take]] at hy
  cases y
  · rw [if_neg (mt hy.2 nofun)]
    simp [run.Run.off, rule.off, Matches]
  · rw [if_pos (hy.1 rfl)]
    simp [Matches]
theorem take_notes_spec (hP : r.plan = s.plan) (hm : r.me.val = s.me) (ht : Valid s.plan.terms) (hme : s.me < s.plan.terms.n.val)
    (hn : bytes r.note.val = s.note) :
    run.Run.take_notes r b ⦃ o => Matches (fun v _ => v.val = b.val) o (notesTest s (bytes b.val)) ⦄ := by
  have := Build.umax
  have := Supply.sizes ht
  unfold run.Run.take_notes notesTest
  rw [bytes_length, hP]
  step as ⟨i, hi⟩
  split
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  have e : b.val.length = 32 * s.plan.terms.n.val := by scalar_tac
  rw [if_pos e]
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨x, hx, lx⟩
  have ex : bytes x.val = ((bytes b.val).drop (32 * s.me)).take 32 := by
    rw [hx, List.slice, bytes_take, bytes_drop]; congr 2 <;> scalar_tac
  have lx : x.val.length = r.note.val.length := by have := r.note.property; scalar_tac
  obtain ⟨u, eu, -⟩ := spec_imp_exists Calls.rule.NOTES_spec
  simp only [Slice.Insts.CoreCmpPartialEqArray.ne, core.cmp.sameList, lx, if_true, ← ex, ← hn, bytes_inj, eu, run.Run.off, rule.off, to_vec_eq,
    core.cmp.listEq_lawful core.cmp.PartialEqU8 fun _ _ => by simp]
  by_cases c : x.val = r.note.val <;> simp [c, Matches]
theorem take_list_spec (hP : r.plan = s.plan) (hF : Formed s.plan) (hv : bytes r.view.val = s.view) (hk : Fit k)
    (hl : AreData r.listed.val s.listed) (hL : Light s.listed) : run.Run.take_list r k σ b ⦃ o =>
      Matches (fun a v => AreData a.1.val v ∧ a.2.val = listLen s.plan σ) o (listTest s k σ (bytes b.val)) ⦄ := by
  unfold run.Run.take_list listTest
  rw [hP, bytes_length]
  step with parts_spec hF σ as ⟨parts, hp⟩
  have ok : PartsOk (alloc.vec.Vec.deref parts).val := by rw [deref_val, hp]; exact parts_ok hF σ
  step with Calls.list.bytes_spec _ _ hF.terms ok as ⟨a, len, _, hlen⟩
  rw [deref_val, hp] at hlen
  rw [stageEq, bind_tc_ok, show listLen s.plan σ = len.val from hlen.symm]
  split
  · rename_i c
    rw [if_neg (by simp at c; rintro ⟨d, d'⟩; rcases c with c | ⟨c, c'⟩; omega; have := d' c; omega)]; exact (spec_ok _).2 rfl
  rename_i c
  have c : len.val ≤ b.val.length ∧ (σ = .Last → b.val.length ≤ len.val) := by simpa using c
  rw [if_pos c]
  step with list_name_spec r s σ hv as ⟨ν, hν⟩
  step as ⟨x, hx, _⟩
  step with Calls.list.take_spec k ν _ (alloc.vec.Vec.deref r.listed) s.listed (by simpa using hl) x r.without hk hL ok as ⟨o, ho⟩
  rw [hν, deref_val, hp, hx, show bytes (b.val.slice 0 len.val) = (bytes b.val).take len.val by simp [List.slice, bytes_take]] at ho
  obtain ⟨u, eu, -⟩ := spec_imp_exists Calls.rule.FORM_spec
  obtain ⟨x, y, rfl, e, h⟩ | ⟨x, rfl, e⟩ := matches_cases ho <;> rw [e]
  · exact (spec_ok _).2 ⟨h, rfl⟩
  · cases x <;> simp [stageEq, eu, run.Run.off, rule.off, Matches]
/-- The test of form: the list, and then the slots of each Y. -/
def formTest (s : Party) (k : Keys) (b : Bytes) : Except Abort (List Vector) :=
  listTest s k .Form b >>= fun _ => shownIn s.plan .Form (b.drop (listLen s.plan .Form))
theorem take_form_spec (hP : r.plan = s.plan) (hF : Formed s.plan) (hv : bytes r.view.val = s.view) (hk : Fit k)
    (hl : AreData r.listed.val s.listed) (hL : Light s.listed) (hb : b.val.length < 2 ^ 56) : run.Run.take_form r k b ⦃ o r' =>
      r' = { r with last := r'.last } ∧ Matches (fun a v => AreData r'.last.val v ∧
        List.Forall₂ (fun x v => Sized v x.1 x.2.1 x.2.2) (shown s.plan .Form) v ∧
        bytes a.val = (bytes b.val).take (listLen s.plan .Form - 32) ++ (bytes b.val).drop (listLen s.plan .Form)) o
        (formTest s k (bytes b.val)) ⦄ := by
  have := Build.umax
  unfold run.Run.take_form formTest
  step with take_list_spec r s k .Form b hP hF hv hk hl hL as ⟨o, ho⟩
  obtain ⟨⟨x, len⟩, y, rfl, e, -, hlen⟩ | ⟨x, rfl, e⟩ := matches_cases ho <;> rw [e]
  swap
  · simp only [branchErr, fromErr, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  have le : len.val ≤ b.val.length := by
    by_contra c
    rw [listTest, if_neg fun d => c (by simpa [← hlen] using d.1)] at e
    cases e
  have : 32 ≤ len.val := by rw [hlen, listLen]; omega
  dsimp only at hlen
  simp only [branchOk, bind_tc_ok, uncurry_apply_pair, ok_bind, ← hlen]
  step as ⟨z, hz, lz⟩
  step with shown_spec r (hP ▸ hF) .Form z (by scalar_tac) as ⟨o, ho⟩
  rw [hP, hz, bytes_drop] at ho
  obtain ⟨x, y, rfl, e, h1, h2⟩ | ⟨x, rfl, e⟩ := matches_cases ho <;> rw [e]
  swap
  · simp only [branchErr, fromErr, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  simp only [branchOk, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨u, hu, lu⟩
  step as ⟨v, hv⟩
  · simp
  step as ⟨u', hu', lu'⟩
  step as ⟨v', hv'⟩
  · rw [hv]; simp; scalar_tac
  refine ⟨h1, h2, ?_⟩
  rw [hv', hv, hu, hu', hi]
  simp [List.slice, bytes_take, bytes_drop]

end Refine.LargeEngine.Reply
