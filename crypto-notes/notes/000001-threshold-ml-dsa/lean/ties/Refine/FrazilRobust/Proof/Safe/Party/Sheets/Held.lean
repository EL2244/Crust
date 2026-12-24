import Refine.FrazilRobust.Proof.Safe.Party.Sheets.Draws
import Refine.FrazilRobust.Proof.Story.Reread
/-! # A holder's sheets on all cases -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Sheets
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Batch Refine.SeedEngineFirm
open seed_engine.program (Plan Wire Public)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.account.record (Record Sent)
open seed_engine.firm.mirror (Mirror)
open frazil_robust.batch (Layout Opening)
open Refine.FrazilRobust.Proof.Served (Sheeted Shadowed new_ends plain_ends lowered_ends row_ends vec_K vec_F vec_six flat_le from_left)
variable [X : Ext] {aes : Cipher} {sh : Share} {k : Keys} {provers : List ℕ} {t : Terms}

/-- A sheet with room on some prover. -/
def Roomy (t : Terms) (s : Sheet) : Prop := ∃ j < 32, Shadow t j s
omit X in
theorem Shadow.of {j s} (h : Shadowed t j s) : Shadow t j s := let ⟨p, a, b, c, d⟩ := h; ⟨p, a, d, b, c⟩
omit X in
theorem vec_sub {α : Type} {l : List α} {a} (h : a ∈ (vec l).val) : a ∈ l := by
  by_cases c : l.length ≤ Usize.max
  · rwa [toVec_le c] at h
  · simp [Script.vec, c] at h
/-- The sheets of a holder, after n of them were taken from a run. -/
def Stocked (aes : Cipher) (k : Keys) (n : ℕ) : case.Sheets → Prop
  | .Made all => ∀ s ∈ all.val, Roomy k.terms s
  | .Due R => R.terms = k.terms ∧ Checking aes (some k) True n R
/-- The call adds up to c entries. -/
def Adding (t : Terms) (c : ℕ) (e : Entry) : Prop := ∀ j n s, Sheeted t j n s → n + c < 2 ^ 28 → Ends (Entry.on s e) (Sheeted t j (n + c + 8))
theorem entries_ends {c j n s} {l : List Entry} (h : ∀ e ∈ l, Adding t c e) (hs : Sheeted t j n s) (hn : n + l.length * (c + 8) < 2 ^ 27) :
    Ends (l.foldlM Entry.on s) (Sheeted t j (n + l.length * (c + 8))) :=
  Ends.foldlM (fun i s => Sheeted t j (n + i * (c + 8)) s) (by simpa using hs) fun i hi s q => by
    have := Nat.mul_le_mul_right (c + 8) (show i + 1 ≤ l.length from hi)
    rw [Nat.add_mul] at this ⊢
    exact (h _ (List.getElem_mem hi) j _ s q (by omega)).mono fun _ q => q.mono (by omega)
theorem all_new (W : Words64) (hp : ∀ j ∈ provers, j < 32) :
    Ends (provers.mapM fun j => ask (Sheet.new k.terms (word j) (some k))) fun l => ∀ s ∈ l, ∃ j < 32, Sheeted k.terms j 0 s :=
  (Ends.mapM (R := fun j s => Sheeted k.terms j 0 s) fun j m => new_ends W (hp j m) _).mono fun _ q _ m =>
    let ⟨j, a, b⟩ := from_left q m; ⟨j, hp j a, b⟩
theorem sheets_ends (W : Words64) (ht : Valid k.terms) (hp : ∀ j ∈ provers, j < 32) {c a} {groups : List (List Entry)}
    (h : ∀ l ∈ groups, l.length ≤ a ∧ ∀ e ∈ l, Adding k.terms c e) (hl : groups.length * (a * (c + 8)) < 2 ^ 27) :
    Ends (sheetsOn k provers groups) fun l => ∀ s ∈ l, Roomy k.terms s := by
  refine (all_new W hp).bind fun all h0 => (Ends.foldlM (fun i l => ∀ s ∈ l, ∃ j < 32, Sheeted k.terms j (i * (a * (c + 8))) s) (by simpa using h0)
    fun i hi l q => ?_).mono fun l q s m => let ⟨j, a, b⟩ := q s m; ⟨j, a, .of (b.shadowed (c := 0) ht (by omega))⟩
  obtain ⟨h1, h2⟩ := h _ (List.getElem_mem hi)
  have := Nat.mul_le_mul_right (a * (c + 8)) (show i + 1 ≤ groups.length from hi)
  have := Nat.mul_le_mul_right (c + 8) h1
  rw [Nat.add_mul] at *
  refine (Ends.mapM (R := fun _ s => ∃ j < 32, Sheeted k.terms j (i * (a * (c + 8)) + 1 * (a * (c + 8))) s) fun s m => ?_).mono
    fun _ q s m => (from_left q m).choose_spec.2
  obtain ⟨j, a, b⟩ := q s m
  exact (entries_ends h2 b (by omega)).mono fun _ q => ⟨j, a, q.mono (by omega)⟩
omit X in
theorem source_ok {b x} (h : sourceFor sh b provers = .ok x) : IsSource sh.group x.1 ∧ x.2.length ≤ b.length := by
  unfold sourceFor at h
  cases e : cutOff 171 b <;> rw [e] at h
  · cases h
  rename_i y
  cases e' : sourceIn sh.group y.1 <;> simp only [e', Bind.bind, Except.bind] at h
  · cases h
  split at h <;> cases h
  exact ⟨(sourceIn_ok e').1, by rw [← (cutOff_ok e).2]; simp⟩
omit X in
theorem set_ok {n b l} (h : orElse Abort.Malformed (setIn n b) = .ok l) : l.length ≤ 8 ∧ ∀ y ∈ l, y < n := by
  cases e : setIn n b <;> rw [e] at h <;> cases h
  simp only [setIn, Option.filter_eq_some_iff, Option.map_eq_some_iff, decide_eq_true_eq] at e
  obtain ⟨⟨_, -, rfl⟩, e⟩ := e
  exact ⟨e, fun y m => List.mem_range.1 (List.mem_of_mem_filter m)⟩

variable (O : Outside aes) (H : Holds sh k) (hp : ∀ j ∈ provers, j < 32)
include O H hp
theorem dispute_sheets (b) : Ends (disputeSheets aes sh k b provers) fun l => ∀ s ∈ l, Roomy k.terms s := by
  have W := O.1.words
  have ht := H.keys.1.valid
  refine (Ends.plainly (P := fun y => y.1.Told sh.group y.2.height) fun y e => (told_of_read e).1).bind fun ⟨y, x⟩ T => Ends.test.bind fun _ _ =>
    (Ends.rich (Served.weights_some O.2.2.1 ..) fun _ _ => trivial).bind fun w _ => ?_
  obtain ⟨c1, c2, -⟩ := Served.small_counts T.toSized
  have c3 := T.counts.2.2.2.1
  have c4 := T.seats.1
  dsimp only at *
  refine (verdicts_ends O H (fun s m => (T.signers.2.2 s m).1) (by simp; omega) fun a m => ?_).bind fun bits _ => ?_
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m
    have := List.mem_range.1 hi
    exact ⟨(Nat.mod_lt _ (by rw [H.share.group.row.cells]; omega)).trans_eq H.share.group.row.cells, (T.seats.2 _ (bang_mem (by omega))).2⟩
  obtain ⟨a, b⟩ := Served.sheaves_small T.toSized sh.group.profile x.height
  generalize hz : weighed _ w = z
  have len : z.length ≤ 1200 := by rw [← hz, weighed, List.length_mapIdx]; exact a
  have k1 := flat_le (k := 2) (l := z) (f := y.products aes k bits) fun b _ => by unfold Tale.products; split_ifs <;> simp
  have k2 (v) := flat_le (k := 16) (l := z) (f := y.gaps aes k v) fun e m => by
    rw [← hz] at m
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 m
    rw [Tale.gaps, List.length_map]; exact b _ (List.getElem_mem hi)
  refine (Ends.mapM (R := fun j s => Shadowed k.terms j s) fun j m => Served.sheet_ends (c := 2 ^ 15) W ht (hp j m) ?_ fun e m n s h hn => ?_).mono
    fun _ q s m => let ⟨j, a, b⟩ := from_left q m; ⟨j, hp j a, .of b⟩
  · unfold bothRows; split <;> simp
  simp only [bothRows, List.mem_cons, List.mem_ite_nil_right, List.not_mem_nil, or_false] at m
  rcases m with rfl | ⟨-, rfl⟩
  · refine (row_ends W ht h ?_ (vec_K ?_) (Served.same_length _ ▸ vec_K ?_) (vec_K (l := [_]) (by simp))).mono fun _ q => q.mono ?_ <;>
      simp only [List.length_map] <;> omega
  · refine (row_ends W ht h ?_ (vec_six ?_) (Served.same_length _ ▸ vec_six ?_) (vec_six (l := [_]) (by simp))).mono fun _ q => q.mono ?_ <;>
      simp only [List.length_map] <;> exact (by first | exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (k2 _) _) (by omega) | exact (k2 _).trans_lt (by omega) |
        exact Nat.add_le_add_right (Nat.add_le_add_left ((k2 _).trans (by omega)) _) _)
theorem lanes_sheets (b) : Ends (lanesSheets aes sh k b provers) fun l => ∀ s ∈ l, Roomy k.terms s := by
  have := H.share.group.row.f_le
  refine (Ends.plainly fun _ _ => trivial).bind fun _ _ => (Ends.plainly fun _ _ => trivial).bind fun ⟨s, _⟩ _ => Ends.test.bind fun _ _ =>
    Ends.test.bind fun _ _ => (Ends.rich (Served.chi_some O.2.2.1 ..) fun _ _ => trivial).bind fun χ _ =>
    sheets_ends (a := 1) (c := lanes sh.group.profile) O.1.words H.keys.1.valid hp ?_ (by rw [H.share.group.row.lanes]; simp; omega)
  simp only [List.mem_singleton, forall_eq, List.length_singleton, le_refl, true_and]
  intro j n s h hn
  generalize hl : laneSums _ _ _ = l
  have e : l.length = lanes sh.group.profile := by rw [← hl, laneSums, List.length_map, List.length_range]
  rw [← e] at hn ⊢
  exact plain_ends O.1.words H.keys.1.valid h hn (.inl ⟨_, vec_F (by omega)⟩)
theorem audit_sheets (b more) {A} (R : Recalls (degreeOf k.terms) A) : Ends (auditSheets aes sh k b more A provers) fun l => ∀ s ∈ l, Roomy k.terms s := by
  have W := O.1.words
  have ht := H.keys.1.valid
  refine (Ends.plainly fun _ e => (source_ok e).1).bind fun ⟨s, _⟩ hs => (Ends.plainly fun _ _ => trivial).bind fun _ _ =>
    (Ends.plainly fun _ => set_ok).bind fun set q => Ends.test.bind fun _ _ => (nonces_ends O H hs (by omega) q.2 _ R).bind fun x _ =>
    (Ends.mapM (R := fun _ r => r.length ≤ 4 ∧ ∀ e ∈ r, Adding k.terms 64 e) fun a _ => (Ends.rich (Served.blend_some O.2.2.1 ..) fun _ _ => trivial).bind
      fun w _ => .pure ⟨le_rfl, ?_⟩).bind fun rows hr => sheets_ends W ht hp (fun r m => (from_left hr m).choose_spec.2) ?_
  · simp only [auditRows, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl) j n s h hn
    · exact lowered_ends W ht h hn ..
    · exact lowered_ends W ht h hn ..
    · exact (plain_ends (c := 1) (ring := .F) W ht h (by omega) (.inl ⟨_, vec_F (l := [_]) (by simp)⟩)).mono fun _ q => q.mono (by omega)
    · exact (plain_ends (c := 1) (ring := .K) W ht h (by omega) (.inl ⟨_, vec_K (l := [_]) (by simp)⟩)).mono fun _ q => q.mono (by omega)
  · have := hr.length_eq
    simp only [List.length_zip] at this
    omega
theorem key_sheets (b) : Ends (keySheets aes sh k b provers) fun l => ∀ s ∈ l, Roomy k.terms s := by
  refine (Ends.plainly fun _ _ => trivial).bind fun ⟨s, _⟩ _ => (Ends.plainly fun _ => set_ok).bind fun set q => ?_
  generalize hl : pointsOf aes k s _ = l
  have : l.length ≤ 8 * 1056 := by
    rw [← hl, pointsOf, List.length_map]
    exact (flat_le (k := 1056) fun y _ => by
      have := Served.rising_le (siteOf sh.group.profile s y).members
      have := (Served.pairs_le (rising (siteOf sh.group.profile s y).members)).trans (Nat.mul_le_mul this this)
      simp only [Site.keys, List.length_append, List.length_map]; omega).trans (Nat.mul_le_mul_right _ q.1)
  refine sheets_ends (a := 1) (c := l.length) O.1.words H.keys.1.valid hp ?_ (by simp; omega)
  simp only [List.mem_singleton, forall_eq, List.length_singleton, le_refl, true_and]
  exact fun j n s h hn => plain_ends O.1.words H.keys.1.valid h hn (.inl ⟨_, vec_K (by omega)⟩)
theorem dead_sheets (b) : Ends (deadSheets aes sh k b provers) fun l => ∀ s ∈ l, Roomy k.terms s := by
  have W := O.1.words
  have ht := H.keys.1.valid
  refine (Ends.plainly fun _ e => (source_ok e).1).bind fun ⟨s, u⟩ hs => (layout_ends W H.share.group ht H.keys.2.1 hs).bind fun ⟨L, G⟩ ⟨_, B⟩ =>
    (lane_ok O B u).bind fun row ⟨q, lane⟩ => Ends.test.bind fun _ _ => Ends.test.bind fun _ _ => Ends.test.bind fun _ _ => ?_
  have rest (last x) (hx : Served.RowOk (degreeOf k.terms) row x) : Ends ((provers.mapM fun j => ask (Sheet.new k.terms (word j) (some k))) >>=
      fun all => all.mapM (basicRow (some k) s G last row x)) fun l => ∀ s ∈ l, Roomy k.terms s :=
    (all_new W hp).bind fun all h0 => (Ends.mapM (R := fun _ s => Roomy k.terms s) fun s m => let ⟨j, a, c⟩ := h0 s m
      (Served.row_ends' O B c (by omega) (fun _ e => by cases e; exact ⟨H.seeded, rfl⟩) _ hx).mono fun _ q =>
        ⟨j, a, .of (q.shadowed (c := 0) ht (by omega))⟩).mono fun _ q s m => (from_left q m).choose_spec.2
  cases row with
  | Join => exact Ends.bind (.pure nofun) (rest _)
  | Word r => exact Ends.bind (.pure ⟨q, nofun⟩) (rest _)
  | Carried r n => exact Ends.bind (.pure ⟨_, q⟩) (rest _)
  | Lane w i =>
    exact Ends.bind (.map ((runs_ends O B.ok.1 H.seeded B.ok.2.2.1.symm (by simp) (by simpa using lane w i rfl)).mono fun _ _ => trivial)) (rest _)
omit X O H hp in
theorem record_of {b x} (h : orElse Abort.Malformed (logOf b) = .ok x) : (∃ r : Record, logIn r = x.1) ∧ ∀ r : Record, logIn r = x.1 →
    r.views.val ≠ [] ∧ r.views.val.length ≤ 2 ^ 10 ∧ r.opened.val.length < 2 ^ 16 := by
  cases e : logOf b <;> rw [e] at h <;> cases h
  simp only [logOf, Option.ite_none_right_eq_some, Option.some.injEq] at e
  obtain ⟨⟨c1, c2, c3⟩, rfl⟩ := e
  have len := number_part 2 (b.drop 2)
  generalize number (b.take 2) = n at *
  generalize number ((b.drop 2).take 2) = m at *
  refine ⟨⟨⟨vec ((List.range n).map fun i => digestOf ((b.drop (4 + 64 * i)).take 64)), bytesOf ((b.drop (4 + 64 * n)).take m)⟩, ?_⟩, fun r q => ?_⟩
  · rw [logIn, toVec_val (by simp; omega), bytes_bytesOf (by simp; scalar_tac), List.map_map]
    refine congrArg (Log.mk · _) (List.map_congr_left fun i hi => bytes_digestOf ?_)
    have := List.mem_range.1 hi
    simp; omega
  · have v := congrArg (·.views.length) q
    have o := congrArg (·.opened.length) q
    simp only [logIn, List.length_map, List.length_range, List.length_take, bytes_length] at v o
    exact ⟨List.ne_nil_of_length_pos (by omega), by omega, by omega⟩
omit hp in
theorem check_rows (b more) {A} (R : Recalls (degreeOf k.terms) A) :
    Ends (checkRows aes sh k b more A provers) fun x => x.terms = k.terms ∧ Checking aes (some k) True 0 x := by
  have W := O.1.words
  have ht := H.keys.1.valid
  have d := (SeedEngine.Proof.degree_of ht).1
  have row := H.share.group.row
  refine (Ends.plainly fun _ e => (source_ok e).1).bind fun ⟨s, _⟩ hs => (Ends.plainly fun _ _ => trivial).bind fun _ _ =>
    (Ends.plainly fun _ => record_of).bind fun log hl => (opening_ends W H.share.group ht H.keys.2.1 hs).bind fun ⟨Q, G⟩ ⟨e, P⟩ =>
    Ends.test.bind fun _ _ => (tally_ends W P).bind fun _ _ => Ends.test.bind fun _ _ => Ends.test.bind fun _ _ =>
    (nonces_ends O H hs (by simpa using hs.body.1.1) (by simp) _ R).bind fun x hx => ?_
  have F := P.ok.1
  have M := SeedEngineFirm.Proof.firmMirrored_holds G F
  have c : checkBits G = 17 := by rw [checkBits, F.kind.2.2.2.1]; exact P.ok.2.2.2.2.2
  refine (Ends.ask (SeedEngineFirm.Proof.mirrors_holds W G M).1).bind fun m ⟨m1, m2, m3⟩ => (Ends.ask (P := (·.val = 17)) (spec_mono
    (Batch.Proof.Num.held_wide (m1.plan.1 ▸ Proof.Mirror.bent_drawable M.draws.1) _) fun y q => ?_)).bind fun y q =>
    (Ends.demand ⟨m1.plan.1 ▸ lays P _, by omega⟩).bind fun _ _ => ?_
  · rw [q, m1.plan.1, Batch.Proof.Num.foldBits, Glass.bent, Proof.Mirror.bent_bits, show checkBits (Glass.holder G).plan = 17 from c]
    split <;> simp
  have cut {n} {l : List ℕ} (h : l.length = n) : Bounded n (2 ^ 17) (l.map (· % 2 ^ y.val)) :=
    ⟨by simpa, fun v m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; rw [q]; exact Nat.mod_lt _ (by norm_num)⟩
  have rows := (programs_holds W sh.group k.terms s row hs).2.2.2.1 Q G e
  have κ := IsSource.slots hs row
  dsimp only at rows κ hx
  refine (give_ends W P m1 rfl fun i hi => ⟨?_, fun a ha => ⟨cut (hx.2 _ (bang_mem ?_)), cut ?_⟩⟩).bind fun m' ⟨g, a1, a2, a3, a4, a5⟩ =>
    (Ends.ask ((SeedEngineFirm.Proof.mirrors_holds W G M).2.2.2 m' _)).bind ?_
  · obtain ⟨l1, l2⟩ := H.share.vectors.ring.2 _ (bang_mem (i := i) (by rw [H.share.vectors.ring.1]; rw [rows] at hi; omega))
    rw [row.heldBits] at l2
    exact ⟨by rw [keyPlanes, nats_length, l1, H.keys.2.1.deg], fun v m => by obtain ⟨_, m', rfl⟩ := List.mem_map.1 m; exact l2 _ m'⟩
  · rw [hx.1, List.length_range]; exact Parts.of_its_slot (show i < s.slots.val by rw [rows] at hi; omega) ha
  · simp [minusR, negWide, planes, List.length_flatMap, Source.deg, ofBatch]
  rintro _ rfl
  refine (Ends.rich (P := fun r => logIn r = log.1) (by rw [dif_pos hl.1]; rfl) fun r q => ?_).bind fun r q => .pure ⟨rfl, s, Q, g, a2.1 ▸ P, rfl,
    ⟨a1.plan, a1.kept, a1.store⟩, a2.1 ▸ fun _ c => by cases c; exact ⟨H.seeded, P.ok.2.2.1.symm⟩, a2.2.2.2.1, fun _ p hp => ?_, a3,
    ⟨by rw [a1.plan.1]; simp [preparers, Nat.and_assoc], by simp⟩, by simp, hl.2 r q⟩
  · rw [dif_pos hl.1] at q; cases q; exact hl.1.choose_spec
  · rw [a2.1] at hp
    obtain ⟨p', lt, e'⟩ := P.replies.1 p hp
    obtain ⟨u, eu, rfl⟩ := Option.map_eq_some_iff.1 e'
    rw [a2.2.2.1]
    dsimp only [Glass.holder] at hp ⊢
    rw [if_pos ⟨hp, (F.fresh p' lt u eu).1⟩]
    exact ⟨(Batch.Vec.has_zero _ _).there, fun l => by cases (shown G u.val).ring <;> simp [Batch.Vec.zero]⟩
omit hp in
theorem held_ends (b more) {A} (R : Recalls (degreeOf k.terms) A) : Ends (heldSheets aes sh k b more provers A) fun S =>
    (∀ j ∈ provers, j < 32) ∧ Stocked aes k 0 S := by
  refine Ends.test.bind fun _ c => ?_
  have hp : ∀ j ∈ provers, j < 32 := fun j m => by have := c j m; have := H.keys.1.valid.2.2.1; omega
  have made {x : Calling (List Sheet)} (h : Ends x fun l => ∀ s ∈ l, Roomy k.terms s) : Ends ((case.Sheets.Made ∘ vec) <$> x)
      fun S => (∀ j ∈ provers, j < 32) ∧ Stocked aes k 0 S :=
    .map (h.mono fun l q => ⟨hp, fun s m => q s (vec_sub m)⟩)
  have due : Ends (case.Sheets.Due <$> checkRows aes sh k b.tail more A provers) fun S => (∀ j ∈ provers, j < 32) ∧ Stocked aes k 0 S :=
    .map ((check_rows O H _ _ R).mono fun _ q => ⟨hp, q⟩)
  have a1 := made (dispute_sheets O H hp b.tail)
  have a2 := made (lanes_sheets O H hp b.tail)
  have a3 := made (audit_sheets O H hp b.tail more R)
  have a4 := made (key_sheets O H hp b.tail)
  have a6 := made (dead_sheets O H hp b.tail)
  dsimp only
  split
  exacts [a1, a2, a3, a4, due, a6, .plainly fun _ c => by cases c]
omit H hp in
theorem last_spec (W : Words64) {n S} {j : Usize} (h : Stocked aes k n S) (hn : n < 2 ^ 10) (hj : j.val < 32) :
    lastSheet k S j ⦃ x => (∀ s, x.1 = .Ok s → Roomy k.terms s) ∧ Stocked aes k (n + 1) x.2 ⦄ := by
  cases S with
  | Made all =>
    refine (spec_ok _).2 ⟨fun s e => ?_, fun s m => h s (List.dropLast_subset _ (vec_sub m))⟩
    cases q : all.val.getLast? <;> rw [q] at e <;> cases e
    exact h _ (List.mem_of_getLast? q)
  | Due R =>
    refine spec_bind (rows_spec O h.2 hn j (SeedEngineFirm.Proof.sources_holds W).1.1 fun _ => trivial) fun x ⟨a, b, c⟩ =>
      (spec_ok _).2 ⟨fun s e => ⟨j.val, hj, h.1 ▸ a s e⟩, c.trans h.1, b⟩

end Refine.FrazilRobust.Proof.Sheets
