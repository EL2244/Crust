import Refine.Serac.Proof.Joined.KeygenReads
/-! # The turns and the pass of key generation meet no halt (a read or a give out of place) -/
noncomputable section
namespace Refine.Serac.Proof.Joined.KeyRun
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.SeedEngine.Batch.Proof.Safe
open Refine.NunatakCores (Given Disclosed)
open Refine.NunatakCores.Prep.Sound (Ok disclosed_there)
open serac.keygen (program.Layout compare.Tree)
open Refine.Serac.Keygen
open Turn
variable {α β γ : Type} {aes : Cipher} {r : run.Run} {x : Party} {w : Wire} {u : Public} {p : profile.Profile} {L : program.Layout}

theorem digitsP_length {good point opened n l} (h : digitPointsP good point opened n = .ok l) : l.length = n := by
  unfold digitPointsP at h; split_ifs at h; exact picks_length h
theorem digits_length {good point opened n l} (h : digitPoints good point opened n = .ok l) : l.length = n := by
  unfold digitPoints at h; split_ifs at h; exact picks_length h

/-! ## Trees -/
theorem leaves_wide {bits : List Fp} {bounds : List ℕ} {n} (h : bits.length = bounds.length * n) (h0 : 0 < bounds.length) :
    Wide (Keygen.leaves bits bounds) bounds.length n := by
  refine ⟨by simp [Keygen.leaves], fun l hl => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hl
  have : n * i + n ≤ bounds.length * n := by rw [Nat.mul_comm _ n, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  simp only [h, Nat.mul_div_cancel_left _ h0, List.length_mapIdx, List.length_take, List.length_drop]; omega
theorem couples_length {y : Nodes} {count n} (h : Wide y count n) : (couples y).length = count * (n / 2) := by
  rw [couples, List.length_flatMap, List.map_congr_left (g := fun _ => n / 2) fun l hl => by simp [h.2 l hl]]; simp [h.1]
theorem joinUp_wide {y : Nodes} {count n} (h : Wide y count n) (kept) : Wide (joinUp y kept) count ((n + 1) / 2) := by
  refine ⟨by simp [joinUp, h.1], fun l hl => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hl
  simp [h.2 _ (List.getElem_mem hi)]; omega
theorem widths_all : ∀ n ∈ [9, 49], (widths n)[0]! = n ∧ ∀ i < (widths n).length,
    ((widths n)[i]! + 1) / 2 = if i + 1 < (widths n).length then (widths n)[i + 1]! else 1 := by decide +kernel
theorem climb_goes {t : compare.Tree} {count bits first d : ℕ} {y : Nodes} (h : Sim aes r x) (hd : x.done = d) (C : Climbs x.plan t count bits first)
    (hb : bits ∈ [9, 49]) (h0 : d = first → Wide y count bits) (h1 : first < d → d ≤ first + (widths bits).length → Wide y count (widths bits)[d - first - 1]!) :
    Goes aes (climb t count bits y) r x fun a _ => (first ≤ d → d < first + (widths bits).length → Wide a.1 count (widths bits)[d - first]!) ∧
      ∀ roots ∈ a.2, d = first + (widths bits).length ∧ roots.length = count := by
  obtain ⟨ef, F⟩ := C
  obtain ⟨len, F⟩ := List.forall₂_iff_get.1 F
  rw [List.length_zipIdx] at len
  have at' (i) (hi : i < (widths bits).length) : let z := t.levels.val[i]!; let k := 2 * count * ((widths bits)[i]! / 2)
      (∀ w ∈ z.1.val, Given x.plan w .P k (first + i) 0) ∧ Got x.plan z.2 .P k (first + i + 1) := by
    simpa [getElem!_pos, hi, len ▸ hi] using F i (by simpa) (len ▸ hi)
  obtain ⟨w0, ws⟩ := widths_all bits hb
  unfold climb
  refine .after .done (fun _ e => ?_) h
  rw [e, done_eq h.runs, hd, ef, ← len]
  split
  · exact .pure h ⟨fun _ _ => by omega, nofun⟩
  refine .after (Q := fun z => Wide z count (if d - first < (widths bits).length then (widths bits)[d - first]! else 1)) ?_ (fun z hz => ?_) h
  · split
    · exact .pure (by rw [if_pos (by have := ws; cases e : widths bits <;> simp_all; omega), ‹d - first = 0›, w0]; exact h0 (by omega))
    · have a := h1 (by omega) (by omega)
      refine Finds.two (gotP (sees_now h) (at' (d - first - 1) (by omega)).2 (by omega)) fun kept e => .need ⟨a, ?_⟩ (.pure ?_)
      · rw [e, couples_length a, Nat.mul_assoc]
      · have := joinUp_wide a kept
        rwa [ws _ (by omega), show d - first - 1 + 1 = d - first by omega] at this
  split
  · rename_i e
    rw [if_neg (by omega)] at hz
    refine .pure h ⟨fun _ _ => by omega, ?_⟩
    rintro _ ⟨⟩
    refine ⟨by omega, ?_⟩
    rw [List.length_flatMap, List.map_congr_left (g := fun _ => 1) fun l hl => by simp [hz.2 l hl]]; simp [hz.1]
  · rw [if_pos (by omega)] at hz
    have g := (at' (d - first) (by omega)).1
    have c := couples_length hz
    have three := t.levels.val[d - first]!.1.property
    have may (i : ℕ) (hi : i < 3) {s z'} (a : Sim aes s z') (l : Later x z') {v : List Fp} (e : v.length = (couples z).length + (couples z).length) :
        z'.MayGive (t.levels.val[d - first]!.1.val[i]! : Wire).val .P v.length := by
      rw [e, c, ← Nat.two_mul, ← Nat.mul_assoc]
      exact may_give a l.plan (g _ (bang_mem (by simpa [three] using hi))) (by rw [l.done]; omega)
    refine .need hz ((givesP h (may 0 (by omega) h (.refl x) (by simp))).bind fun _ _ _ s1 l1 _ => ?_)
    refine (givesP s1 (may 1 (by omega) s1 l1 (by simp))).bind fun _ _ _ s2 l2 _ => ?_
    exact (givesP s2 (may 2 (by omega) s2 (l1.trans l2) (by simp))).bind fun _ _ _ s3 _ _ => .pure s3 ⟨fun _ _ => hz, nofun⟩

/-! ## Steps -/
section
variable {d : ℕ} (S : Sees r x d) (K : KeyLays p L x.plan)
include S K
theorem moved_finds (hd : 3 ≤ d) : Finds (moved L) r (·.length = 1280) :=
  .map ((joined_finds K.moves (fun _ _ a => toldP S a.2 hd) (runs_sum K.row.1 (by simp)).1).mono fun _ e => (List.length_map _).trans e)
theorem gamma_finds (hd : 3 ≤ d) : Finds (gamma L) r (·.length = 128) := Finds.two (gotP S K.key.2.1 hd) fun _ e => .need e (.pure e)
theorem sums_finds (hd : 7 ≤ d) : Finds (Keygen.sums L) r (·.length = 2) := Finds.two (toldP S K.tests.2.1.2 hd) fun _ e => .need e (.pure e)
theorem seed_finds (hd : 15 ≤ d) : Finds (seed L) r fun _ => True :=
  have a := said_small S.plain K.rho
  Finds.two (read_finds (told_finds S.runs a.1) fun _ v => clear_finds v (S.said K.rho hd) a.2.2) fun _ e => .need e (.pure trivial)
theorem candidates_finds (y : State) (hd : 1 ≤ d) : Finds (candidates L y) r fun y' => y'.bits.length = 188 ∧ Wide y'.nodes 12 9 :=
  Finds.two (pointP S K.bits.1.1.1 (S.drew K.bits.1 (by simp))) fun _ a => Finds.two (toldP S K.bits.2 hd) fun _ b => .need ⟨a, b⟩
    (Finds.bind (.refuses fun _ => digitsP_length) fun bits e =>
      .pure ⟨e, by simpa using leaves_wide (bits := bits.take 108) (bounds := List.replicate 12 329) (n := 9) (by simp [e]) (by simp)⟩)
theorem compare_finds {y : State} (hy : y.bits.length = 196) (hd : 7 ≤ d) : Finds (compareMasks L y) r fun y' => Wide y'.nodes 4 49 := by
  refine (sums_finds S K hd).bind fun D _ => .need hy (.pure ?_)
  generalize e : (List.range 2).flatMap (fun i => [D[i]!.val + 1, (D[i]! - cap i).val]) = bounds
  have l : bounds.length = 4 := by rw [← e]; simp [List.range_succ]
  exact l ▸ leaves_wide (by rw [hy, l]) (by omega)
end
section
variable (h : Sim aes r x) (K : KeyLays p L x.plan) (y : State)
include h K
theorem parts_goes (hd : x.done = 2) : Goes aes (keyParts L y) r x fun y' _ => y'.bits = y.bits ∧ y'.nodes = y.nodes := by
  have S := sees_now h
  have rs := fun n => runs_sum K.row.1 (n := n)
  unfold keyParts
  refine .after (joined_finds K.trits.1 (fun _ _ a => mapped _ (pointP S a.1.1.1 (S.drew a.1 (by simp)))) (rs _ (by simp)).1) (fun _ _ => ?_) h
  refine .after (joined_finds K.trits.1 (fun _ _ a => mapped _ (gotP S a.2.1 (by omega))) (rs _ (by simp)).1) (fun _ _ => ?_) h
  refine .after (joined_finds K.trits.1 (fun _ _ a => mapped _ (toldP S a.2.2 (by omega))) (rs _ (by simp)).1) (fun _ _ => ?_) h
  refine .after (.refuses (Q := fun _ => True) fun _ _ => trivial) (fun s _ => ?_) h
  refine (givesP h (by simpa [paired] using may_give h rfl K.key.1 hd.le)).bind fun _ r1 x1 h1 l1 _ => ?_
  have S1 := sees_now h1
  have K1 : KeyLays p L x1.plan := l1.plan ▸ K
  have d1 : x1.done = 2 := l1.done.trans hd
  refine Goes.two h1 (pointP S1 K1.mask.1.1 (S1.early K1.mask.1 (by simp) (by omega))) fun m e => ?_
  have mv : ∀ w ∈ L.moves.val.map (·.1), ∃ n ∈ runs p 1280, Given x1.plan w .P n 2 0 := fun w hw => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨len, F⟩ := List.forall₂_iff_get.1 K1.moves
    exact ⟨_, List.getElem_mem (len ▸ hi), (F i (len ▸ hi) hi).1⟩
  refine .need ⟨e, fun c => K1.mask.2.1 ?_, fun c => ?_⟩ ?_
  · rcases List.mem_cons.1 c with c | c
    · exact c ▸ K1.key.1.2
    · exact (mv _ c).choose_spec.2.2
  · obtain ⟨n, hn, g⟩ := mv _ c
    exact (rs 1280 (by simp)).2 ((g.1.1.2.2.symm.trans K1.key.1.1.1.2.2) ▸ hn)
  refine (inRuns_goes K1.moves (fun a b => givesP a b) h1 rfl d1.le (by simp [paired, e, (rs 1280 (by simp)).1])).bind fun _ r2 x2 h2 l2 _ => ?_
  have S2 := sees_now h2
  have K2 : KeyLays p L x2.plan := l2.plan ▸ K1
  have d2 : x2.done = 2 := l2.done.trans d1
  refine .after (joined_finds K2.trits.2 (fun _ _ a => mapped _ (pointQ S2 a.1.1.1 (S2.drew a.1 (by simp)))) (rs _ (by simp)).1) (fun _ _ => ?_) h2
  refine .after (joined_finds K2.trits.2 (fun _ _ a => mapped _ (pointQ S2 a.2.1.1.1 (S2.got a.2.1 (by simp) (by omega)))) (rs _ (by simp)).1) (fun _ _ => ?_) h2
  refine .after (joined_finds K2.trits.2 (fun _ _ a => mapped _ (toldQ S2 a.2.2 (by omega))) (rs _ (by simp)).1) (fun _ _ => ?_) h2
  refine .after (.refuses (Q := fun _ => True) fun _ _ => trivial) (fun s _ => ?_) h2
  refine Goes.bind (Q := fun _ _ => True) ?_ fun _ _ _ s _ _ => .pure s ⟨rfl, rfl⟩
  cases e : L.factor with
  | none => exact .pure h2 trivial
  | some w => exact (giveF_goes h2 (by simpa using may_give h2 rfl (K2.sigmas.1 w e) d2.le)).mono fun _ _ _ _ => trivial
theorem forms_goes (hd : x.done = 3) : Goes aes (otherForms L y) r x fun y' _ => y'.bits = y.bits ∧ y'.nodes = y.nodes := by
  have S := sees_now h
  refine .after (moved_finds S K hd.ge) (fun _ _ => Goes.two h (pointQ S K.mask.2.2.1.1 (S.early K.mask.2.2.1 (by simp) (by omega))) fun _ e => ?_) h
  refine .need e (.after (gamma_finds S K hd.ge) (fun g eg => ?_) h)
  exact (givesP h (by simpa [eg] using may_give h rfl K.key.2.2.1 hd.le)).bind fun _ _ _ s _ _ => .pure s ⟨rfl, rfl⟩
theorem masks_goes (hd : x.done = 6) (hy : y.bits.length = 188) : Goes aes (masks L y) r x fun y' _ => y'.bits.length = 196 := by
  have S := sees_now h
  refine Goes.two h (toldP S K.tests.1.2 hd.ge) fun under e => .need e ?_
  dsimp only
  split
  · exact .after (Q := fun _ => False) (.throw _) nofun h
  rename_i two
  have top {i} (hi : i < 2) : ((List.range 12).filter (under[·]! = 1))[i]! < 12 :=
    List.mem_range.1 (List.mem_of_mem_filter (bang_mem (by omega)))
  refine .after (gamma_finds S K (by omega)) (fun _ _ => Goes.two h (gotP S K.key.2.2.2 (by omega)) fun _ _ => .need hy ?_) h
  refine (givesP h (may_give h rfl K.tests.2.1.1 hd.le)).bind fun _ _ _ s _ _ => .pure s ?_
  have := top (i := 0) (by omega)
  have := top (i := 1) (by omega)
  simp only [List.length_append, List.length_take, List.length_drop, hy]; omega
theorem inside_goes {roots : List Fp} (hd : x.done = 13) (hr : roots.length = 4) : Goes aes (inside L roots) r x fun _ _ => True := by
  refine .after (sums_finds (sees_now h) K (by omega)) (fun D _ => .need hr ?_) h
  refine (Goes.forM (fun _ _ => True) h (fun _ _ _ _ _ => trivial) fun i hi s z hs l => givesP hs ?_).mono fun _ _ _ _ => trivial
  exact may_give hs l.plan (K.tests.2.2.1 _ (bang_mem (by simpa [L.inside.property] using hi))) (by rw [l.done, hd])
theorem public_goes (hd : x.done = 15) : Goes aes (publicKey L y) r x fun _ _ => True := by
  refine .after (seed_finds (sees_now h) K hd.ge) (fun _ _ => .after (.refuses (Q := fun _ => True) fun _ _ => trivial) (fun A _ => ?_) h) h
  exact inRuns_goes K.t (fun a b => (giveResidues_goes a b).mono fun _ _ _ _ => trivial) h rfl hd.le
    (by rw [(runs_sum K.row.1 (by simp)).1]; simp [NunatakCores.Keygen.image, List.length_flatMap])
end

/-- What the state holds before the work after reply n. -/
def Phase (y : State) (n : ℕ) : Prop := (2 ≤ n → n ≤ 6 → y.bits.length = 188) ∧ (n = 7 → y.bits.length = 196) ∧
  (2 ≤ n → n ≤ 5 → Wide y.nodes 12 (widths 9)[n - 2]!) ∧ (8 ≤ n → n ≤ 13 → Wide y.nodes 4 (widths 49)[n - 8]!)
theorem work_goes (h : Sim aes r x) (K : KeyLays p L x.plan) {y : State} (f : Phase y x.done) :
    Goes aes (work L y) r x fun y' _ => Phase y' (x.done + 1) := by
  obtain ⟨d, hd⟩ : ∃ d, x.done = d := ⟨_, rfl⟩
  have S := sees_now h
  obtain ⟨f1, f2, f3, f4⟩ := hd ▸ f
  have (w9 : (widths 9).length = 4) (w49 : (widths 49).length = 6) : Goes aes (work L y) r x fun y' _ => Phase y' (d + 1) := by
    unfold work
    refine .after .done (fun _ e => ?_) h
    rw [e, done_eq h.runs, hd]
    refine Goes.bind (Q := fun y' _ => (1 ≤ d → d ≤ 5 → y'.bits.length = 188) ∧ (d = 6 → y'.bits.length = 196) ∧ (d = 1 → Wide y'.nodes 12 9) ∧
      (d = 7 → Wide y'.nodes 4 49) ∧ (d ≠ 1 → d ≠ 7 → y'.nodes = y.nodes ∨ d = 6)) ?_ fun y' r1 x1 h1 l1 ⟨q1, q2, q3, q4, q5⟩ => ?_
    · split
      · refine (givesP h (by simpa using may_give h rfl K.zeros.1 hd.le)).bind fun _ _ _ s l _ => ?_
        exact (givesP s (may_give s l.plan K.zeros.2 (l.done.trans hd).le)).bind fun _ _ _ s _ _ => .pure s (by simp)
      · exact (Goes.read h (candidates_finds S K y hd.ge)).mono fun _ _ _ a => by simp [a.1]
      · exact (parts_goes h K y hd).mono fun _ _ _ a => by simp [a, f1]
      · exact (forms_goes h K y hd).mono fun _ _ _ a => by simp [a, f1]
      · exact (masks_goes h K y hd (f1 (by omega) (by omega))).mono fun _ _ _ a => by simp [a]
      · exact (Goes.read h (compare_finds S K (f2 rfl) hd.ge)).mono fun _ _ _ a => by simp [a.1]
      · refine Goes.two h (toldP S K.tests.2.2.2 hd.ge) fun _ _ => ?_
        split
        exacts [.pure h (by simp), .throw h _]
      · exact (public_goes h K y hd).bind fun _ _ _ s _ _ => .pure s (by simp)
      · refine .pure h ⟨fun a b => f1 ?_ (by omega), fun e => ?_, fun e => ?_, fun e => ?_, fun _ _ => .inl rfl⟩ <;> (simp_all; try omega)
    have K1 : KeyLays p L x1.plan := l1.plan ▸ K
    have d1 : x1.done = d := l1.done.trans hd
    refine Goes.bind (Q := fun a z => Later x1 z ∧ (1 ≤ d → d < 5 → Wide a.1 12 (widths 9)[d - 1]!) ∧ (7 ≤ d → d < 13 → Wide a.1 4 (widths 49)[d - 7]!) ∧
      ∀ roots ∈ a.2, d = 5 ∧ roots.length = 12 ∨ d = 13 ∧ roots.length = 4) ?_ fun a r2 x2 h2 l2 ⟨_, u1, u2, u3⟩ => ?_
    · split
      · refine (climb_goes h1 d1 K1.trees.1 (by simp) q3 fun a b => ?_).mono fun _ _ l a => ⟨l, by simpa [w9] using a.1, by omega, fun z hz => .inl (by simpa [w9] using a.2 z hz)⟩
        rcases q5 (by omega) (by omega) with e | e
        · exact e ▸ f3 (by omega) (by omega)
        · omega
      · refine (climb_goes h1 d1 K1.trees.2 (by simp) q4 fun a b => ?_).mono fun _ _ l a => ⟨l, by omega, by simpa [w49] using a.1, fun z hz => .inr (by simpa [w49] using a.2 z hz)⟩
        rcases q5 (by omega) (by omega) with e | e
        · exact e ▸ f4 (by omega) (by omega)
        · omega
    refine Goes.bind (Q := fun _ _ => True) ?_ fun _ _ _ s _ _ => .pure s ⟨fun a b => q1 (by omega) (by omega), fun e => q2 (by omega),
      fun a b => u1 (by omega) (by omega), fun a b => u2 (by omega) (by omega)⟩
    cases e : a.2 with
    | none => exact .pure h2 trivial
    | some roots =>
      show Goes aes (if d < 7 then _ else _) _ _ _
      rcases u3 roots e with ⟨rfl, e⟩ | ⟨rfl, e⟩
      · exact givesP h2 (e ▸ may_give h2 l2.plan K1.tests.1.1 (l2.done.trans d1).le)
      · exact inside_goes h2 (l2.plan ▸ K1) (l2.done.trans d1) e
  exact hd ▸ this (by decide) (by decide)

theorem made_finds (h : Past r x) (K : KeyLays p L x.plan) (hj : x.me < N p) : Finds (made p x.me L) r fun v => v.holders = x.plan.terms.holders := by
  have S := sees_past h 16
  have G := h.good.2
  rw [h.passed] at G
  have tg : ∀ a ∈ L.tags.val, Drew x.plan a.1 .F 256 ∧ Drew x.plan a.2 .K 24 := fun a ha => by
    obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem ha; exact ⟨(K.tags.2 v hv).1, (K.tags.2 v hv).2.1⟩
  have F {w k} (i : IsWire x.plan w.val .F k) (t) : Finds (point w >>= overF) r (·.length = k) :=
    read_finds (point_finds S.runs i) fun _ v => overF_finds v t (wire_small S.plain i).2
  have known {w ring k} (a : Drew x.plan w ring k) (e : (node x.plan w.val).known.val = 2 ^ x.me) : (x.mem.values w.val).There :=
    G.values _ a.1.2.2 (free_of a.1.2.1) (a.2.imp fun _ => .imp fun _ => .inl) (by simp [Knows, e])
  have own : ∀ a ∈ L.tags.val[x.me]?.toList, (x.mem.values a.1.val).There ∧ (x.mem.values a.2.val).There ∧ a ∈ L.tags.val := fun a ha => by
    obtain ⟨hv, rfl⟩ := List.getElem?_eq_some_iff.1 (Option.mem_toList.1 ha)
    have := K.tags.2 _ hv
    exact ⟨known this.1 this.2.2.1, known this.2.1 this.2.2.2, List.getElem_mem _⟩
  have one : L.tags.val[x.me]?.toList.length = min 1 (tagged p) := by
    have := K.tags.1
    unfold tagged at *
    split_ifs at * <;> simp_all <;> omega
  have m : deg x.plan = NunatakCores.deg p.cores := by
    obtain ⟨a, b, c⟩ := K.row.2
    simp only [deg, degreeOf, NunatakCores.deg, a, c]
  unfold made
  refine (seed_finds S K (by omega)).bind fun _ _ => ?_
  refine (joined_finds K.t (fun _ _ a => toldQ S a.2 le_rfl) (runs_sum K.row.1 (by simp)).1).bind fun _ _ => ?_
  refine Finds.bind (.refuses (Q := fun _ => True) fun _ _ => trivial) fun _ _ => ?_
  refine (joined_each (fun a ha => F (tg a ha).1.1.1 (S.drew (tg a ha).1 (by simp))) (by rw [K.tags.1])).bind fun _ _ => ?_
  refine (joined_each (k := 24) (fun a ha => read_finds (point_finds S.runs (tg a ha).2.1.1) fun _ v =>
    overK_finds v (S.drew (tg a ha).2 (by simp)) (by norm_num)) (by rw [K.tags.1])).bind fun _ _ => ?_
  refine (joined_each (fun a ha => F (K.sigmas.2.2 a ha).1.1 (S.got (K.sigmas.2.2 a ha) (by simp) (by omega))) (by rw [K.sigmas.2.1])).bind fun _ _ => ?_
  refine (moved_finds S K (by omega)).bind fun e _ => ?_
  refine (Finds.mapM (S := fun _ _ => True) fun a ha => ?_).bind fun ring hr => .need (hr.length_eq.symm.trans K.mask.2.2.2.1) ?_
  · have i := K.mask.2.2.2.2 a ha
    have : Finds (point a >>= ring (deg x.plan) 17) r (·.length = 1280) :=
      read_finds (point_finds S.runs i.1.1) fun _ v => ring_finds v (S.drew i (by simp)) (by norm_num) (by norm_num)
    rw [← m]
    exact Finds.two this fun _ e => .need e (.pure trivial)
  refine (joined_each (k := 256) (fun a ha => read_finds (value_finds S.runs (tg a (own a ha).2.2).1.1.1) fun _ v =>
    overF_finds v (own a ha).1 (by norm_num)) (by rw [one])).bind fun _ _ => ?_
  refine (joined_each (k := 24) (fun a ha => read_finds (value_finds S.runs (tg a (own a ha).2.2).2.1.1) fun _ v =>
    overK_finds v (own a ha).2.1 (by norm_num)) (by rw [one])).bind fun _ _ => ?_
  exact Finds.plan.bind fun _ e => (gamma_finds S K (by omega)).bind fun _ _ => .pure (by rw [e, plan_eq S.runs])

end Refine.Serac.Proof.Joined.KeyRun
