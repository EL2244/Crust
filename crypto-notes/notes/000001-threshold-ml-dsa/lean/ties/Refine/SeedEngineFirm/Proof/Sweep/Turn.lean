import Refine.SeedEngineFirm.Proof.Sweep.Visit
/-! # All jobs for one seed -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open seed_engine.firm.sweep (Sums Work Course Visit Range Fill)
open Common (Bytes)
open Refine.Mldsa (read)

/-- The lengths of the buffers of a pass. -/
structure Room (C : Course) (jobs tables most : ℕ) (k : Work) : Prop where
  reader : Reads k.reader C.long
  lengths : k.sums.val.length = jobs ∧ k.bytes.val.val.length = C.layout.all.val ∧ k.residues.x.val.val.length = 4 * C.layout.room.val + 64 ∧
    k.x.val.val.length = most ∧ k.weights.val.length = tables ∧ k.far.val.length = C.broad.val.length
/-- What stays fixed in a pass: job j has the step s j, and for seed i the weight w j i and the rows x j i. -/
structure Fixed (m : ℕ) (C : Course) (jobs : List Job) (tables most width : ℕ) (s : ℕ → Weights) : Prop where
  small : IsSmall C.e m ∧ IsLogs m C.logs
  once : C.once = true → C.long = .Aes
  layout : IsLayout jobs width C.layout
  job : ∀ j < jobs.length, Sized jobs[j]! ∧ jobs[j]!.table.val < tables ∧ IsUnits m jobs[j]!.step (s j) ∧ (∀ p V, jobs[j]!.family = .Known p V → p.val < 32) ∧
    (2 < jobs[j]!.«class».val → C.broad.val.length = tables ∧ len0 jobs[j]! ≤ most)
/-- Seed i has the key κ and the set U, which meets the set of the pass in t members. -/
structure Seed (aes : Cipher) (C : Course) (jobs : List Job) (s : ℕ → Weights) (w : ℕ → ℕ → Weights) (x : ℕ → ℕ → ℕ → ℕ → ℕ) (κ : Bytes) (U t i : ℕ)
    (wt : ℕ → Weights) (nz : ℕ → Prop) : Prop where
  job : ∀ j < jobs.length, w j i = wt jobs[j]!.table.val ∧ x j i = seedRow jobs[j]! t (unitAt aes C.long κ jobs[j]!.«class».val) ∧
    (jobs[j]!.«class».val = 0 → InFamily jobs[j]!.family U → (s j).k ≠ 0 ∧ nz jobs[j]!.table.val)
/-- The sums of the jobs in D that the set U serves hold seed i, and the others do not. -/
def Mid (m : ℕ) (jobs : List Job) (s : ℕ → Weights) (w : ℕ → ℕ → Weights) (x : ℕ → ℕ → ℕ → ℕ → ℕ) (I : ℕ → Finset ℕ) (n U i : ℕ) (D : List ℕ)
    (l : List Sums) : Prop := ∀ j < jobs.length, if j ∈ D ∧ InFamily jobs[j]!.family U then
      Acc m jobs[j]! (s j) (w j) (x j) (insert i (I j)) (n % spanOf jobs[j]! + 1) (n + 1) l[j]! else Acc m jobs[j]! (s j) (w j) (x j) (I j) (n % spanOf jobs[j]!) n l[j]!

variable [X : Ext] {aes : Cipher} {m tables most width n i : ℕ} {C : Course} {jobs : Slice Job} {s w x wt nz} {I : ℕ → Finset ℕ}
theorem before_le {l : List Range} {r : ℕ} (h : r < l.length) : blocksBefore l r + l[r]!.count.val ≤ blocksBefore l l.length := by
  rw [← before_succ h, blocksBefore, blocksBefore, pre_all (d := l.length) (by simp)]; exact pre_le ..
theorem pour_range (W : Words64) (A : Aes X aes) {n} (k : Work) (hk : Room C n tables most k) (rd : Bool) (R : Range) (cipher : Option ext.Cipher)
    (key : Array U8 64#usize) (hx : Ciphers C.long (bytes key.val) cipher) (h1 : R.first.val + R.count.val < 2 ^ 55) (h2 : R.count.val ≤ C.layout.all.val)
    (h3 : C.layout.all.val < 2 ^ 55) {a} (h : if rd then Loaded (longTape aes C.long (bytes key.val)) k.bytes a R.first.val R.count.val else a = 0) :
    Work.pour k rd R cipher key ⦃ k' => (∃ r b, k' = { k with reader := r, bytes := b }) ∧ Room C n tables most k' ∧ (rd = true → k' = k) ∧
      Loaded (longTape aes C.long (bytes key.val)) k'.bytes a R.first.val R.count.val ⦄ := by
  unfold Work.pour
  split <;> rename_i c
  · exact (spec_ok _).2 ⟨⟨_, _, rfl⟩, hk, fun _ => rfl, by simpa [c] using h⟩
  obtain rfl : a = 0 := by simpa [c] using h
  obtain ⟨l1, l2, l3⟩ := hk.lengths
  have h0 (t) : k.bytes.val.val.length = C.layout.all.val ∧ Loaded t k.bytes 0 R.first.val 0 := ⟨l2, by omega, by simp [Refine.Mldsa.read]⟩
  rcases cipher with _ | cp
  · exact spec_bind (pour_spec W A hk.reader key R.first R.count k.bytes (by omega) (h0 _) _ (fill_keeps W _ _ _ _ h2 (by omega))) fun ⟨r, f⟩ ⟨g1, g2, g3⟩ =>
      (spec_ok _).2 ⟨⟨_, _, rfl⟩, ⟨g1, l1, g2, l3⟩, fun d => absurd d c, g3⟩
  · have e : (UScalar.cast .U64 R.first).val = R.first.val := by scalar_tac
    simp only [lift, bind_tc_ok]
    have := fill_keeps W (counter aes (bytes cp.key)) R.first.val _ _ h2 (by omega)
    refine spec_bind (cipher_pour W A cp _ R.count k.bytes (by omega) (h0 (counter aes (bytes cp.key))) _ (e ▸ this)) fun f ⟨g2, g3⟩ =>
      (spec_ok _).2 ⟨⟨_, _, rfl⟩, ⟨hk.reader, l1, g2, l3⟩, fun d => absurd d c, ?_⟩
    rwa [hx.1, longTape, ← hx.2, ← e]
theorem range_turn (W : Words64) (A : Aes X aes) (F : Fixed m C jobs.val tables most width s) (set : U32) (t r : Usize) (ht : t.val < width)
    (hr : r.val < (C.layout.by_t.val[t.val]!).val.length) (cipher : Option ext.Cipher) (key : Array U8 64#usize) (hx : Ciphers C.long (bytes key.val) cipher)
    (S : Seed aes C jobs.val s w x (bytes key.val) set.val t.val i wt nz) (hi : ∀ j, i ∉ I j) (hn : n < 2 ^ 40) (k : Work) (hk : Room C jobs.val.length tables most k)
    (h1 : Cached aes C.long (bytes key.val) k) (h2 : Weighed m wt nz k) (h3 : C.once = true → let R := (C.layout.by_t.val[t.val]!).val[r.val]!
      Loaded (longTape aes C.long (bytes key.val)) k.bytes R.before.val R.first.val R.count.val)
    (h4 : Mid m jobs.val s w x I n set.val i (jobsOf ((C.layout.by_t.val[t.val]!).val.take r.val)) k.sums.val) :
    Work.range k C jobs (set, t, r) cipher key ⦃ k' => Room C jobs.val.length tables most k' ∧ Cached aes C.long (bytes key.val) k' ∧ Weighed m wt nz k' ∧
      (C.once = true → k'.bytes = k.bytes) ∧ Mid m jobs.val s w x I n set.val i (jobsOf ((C.layout.by_t.val[t.val]!).val.take (r.val + 1))) k'.sums.val ⦄ := by
  have := umax W
  obtain ⟨z1, z2, z3, z4⟩ := F.layout.sizes
  obtain ⟨y1, y2, y3, y4⟩ := F.layout.each _ ht
  unfold Work.range
  refine spec_bind (cell_spec _ t (by omega)) fun l el => spec_bind (cell_spec l r (el ▸ hr)) fun R eR => ?_
  rw [← el] at hr h3 h4 y1 y2 y4 ⊢
  rw [← eR] at h3
  have tk : jobsOf (l.val.take (r.val + 1)) = jobsOf (l.val.take r.val) ++ nats R.jobs.val := by
    rw [List.take_succ_eq_append_getElem hr, eR, getElem!_pos l.val _ hr, jobsOf, List.flatMap_append]; simp [jobsOf]
  have nd : (jobsOf (l.val.take r.val) ++ nats R.jobs.val).Nodup :=
    tk ▸ (y1.all.nodup_iff.2 (List.nodup_range.filter _)).sublist ((List.take_sublist ..).flatMap _)
  have mem : R ∈ l.val := by rw [eR, getElem!_pos l.val _ hr]; exact List.getElem_mem hr
  obtain ⟨q1, q2⟩ := y1.holds R mem
  have q3 := y4 R mem
  have q4 := before_le hr
  rw [← (y1.before _ hr).1, ← eR, ← y2.1] at q4
  refine spec_bind (Pₘ := fun a : Usize => a.val = 16 * if C.once then R.before.val else 0) ?_ fun skip ek => ?_
  · unfold Range.skip
    split
    · step*
    · simp
  unfold Work.range_loop
  refine index_loop _ (fun a (y : Work × Bool) => Room C jobs.val.length tables most y.1 ∧ Cached aes C.long (bytes key.val) y.1 ∧ Weighed m wt nz y.1 ∧
    (C.once = true → y.1.bytes = k.bytes ∧ y.2 = true) ∧ (if y.2 then Loaded (longTape aes C.long (bytes key.val)) y.1.bytes (if C.once then R.before.val else 0)
      R.first.val R.count.val else (if C.once then R.before.val else 0) = 0) ∧
    Mid m jobs.val s w x I n set.val i (jobsOf (l.val.take r.val) ++ (nats R.jobs.val).take a) y.1.sums.val) _ _ _ _ (by simp)
    ⟨hk, h1, h2, fun o => ⟨rfl, o⟩, by cases o : C.once <;> simp_all, by simpa using h4⟩ ?_ ?_
  · rintro a it it' ⟨y, rd⟩ ha nx ⟨g1, g2, g3, g4, g5, g6⟩
    have ha : a.val < R.jobs.val.length := ha
    dsimp only at *
    simp only [Work.range_loop.body, nx, bind_tc_ok]
    refine spec_bind (cell_spec R.jobs a ha) fun j ej => ?_
    have ha' : a.val < (nats R.jobs.val).length := by simpa using ha
    have ej : (nats R.jobs.val)[a.val] = j.val := by rw [← getElem!_pos _ a.val ha', Gr.nats_at, ej]
    have jm : j.val ∈ nats R.jobs.val := ej ▸ List.getElem_mem ha'
    obtain ⟨p1, p2, p3⟩ := q2 _ jm
    obtain ⟨f1, f2, f3, f4, f5⟩ := F.job _ p1
    obtain ⟨s1, s2, s3⟩ := S.job _ p1
    have tk' : jobsOf (l.val.take r.val) ++ (nats R.jobs.val).take (a.val + 1) = jobsOf (l.val.take r.val) ++ (nats R.jobs.val).take a.val ++ [j.val] := by
      rw [List.take_succ_eq_append_getElem ha', ej, List.append_assoc]
    have new : j.val ∉ jobsOf (l.val.take r.val) ++ (nats R.jobs.val).take a.val := fun d =>
      (List.nodup_append.1 (tk' ▸ nd.sublist ((List.take_sublist ..).append_left _))).2.2 _ d _ (by simp) rfl
    refine spec_bind (at_slice jobs j p1) fun J eJ => spec_bind (holds_spec J.family set (eJ ▸ f4)) fun b hb => ?_
    subst eJ
    split <;> rename_i c
    · refine spec_bind (pour_range W A y g1 rd _ cipher key hx q1 (by omega) z4 g5) ?_
      rintro _ ⟨⟨rr, bb, rfl⟩, u1, u2, u3⟩
      obtain ⟨l1, l2, l3, l4, l5, l6⟩ := u1.lengths
      have := g6 _ p1
      rw [if_neg (by tauto)] at this
      have busy : 0 < units jobs.val[j.val]! t.val := by
        have := y1.all.subset (List.mem_flatMap.2 ⟨R, mem, jm⟩)
        simpa [busy] using (List.mem_filter.1 this).2
      refine spec_bind (at_slice jobs j p1) ?_
      rintro _ rfl
      refine spec_bind (visit_spec (v := ⟨j, t, R.first, skip⟩) W A F.small.1 F.small.2 _ cipher key ⟨f1, busy, ek, ⟨p2, p3, by omega⟩, ⟨u3, by omega⟩,
        by dsimp only at *; omega, by omega, fun d => by have := f5 d; omega, fun d => by have := f5 (by omega); omega⟩ hx g2 g3 f3 (fun d => s3 d (hb.1 c)) s1 s2 (hi _)
        (Nat.mod_lt _ (by unfold spanOf; split_ifs <;> omega)) hn this) fun y' ⟨v1, S', ⟨m1, m2, m3, m4, m5, m6, m7⟩, v2⟩ => (spec_ok _).2
        ⟨_, rfl, ⟨m2 ▸ u1.reader, by simp [m1, l1], m3 ▸ l2, m7 ▸ l3, m6 ▸ l4, m4 ▸ l5, m5 ▸ l6⟩, v1, by simpa only [Weighed, m4, m5] using g3,
          fun o => ⟨by rw [m3, u2 (g4 o).2, (g4 o).1], rfl⟩, m3 ▸ u3, fun j' hj => ?_⟩
      dsimp only at m1 l1 ⊢
      rw [tk', m1, get_set _ (by omega)]
      by_cases d : j' = j.val
      · subst d; rw [if_pos ⟨by simp, hb.1 c⟩, if_pos rfl]; exact v2
      · simpa only [List.mem_append, List.mem_singleton, d, or_false, if_false] using g6 j' hj
    · refine (spec_ok _).2 ⟨_, rfl, g1, g2, g3, g4, g5, fun j' hj => ?_⟩
      rw [tk']
      by_cases d : j' = j.val
      · have := g6 j' hj
        subst d; rwa [if_neg fun e => c (hb.2 e.2)] at this ⊢
      · simpa only [List.mem_append, List.mem_singleton, d, or_false] using g6 j' hj
  · rintro it it' ⟨y, rd⟩ nx ⟨g1, g2, g3, g4, _, g6⟩
    simp only [Work.range_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, g2, g3, fun o => (g4 o).1, by rwa [List.take_of_length_le (l := nats _) (by simp), ← tk] at g6⟩

theorem flat_get (l : List (Array U8 16#usize)) {a : ℕ} (n : ℕ) (h : a + n ≤ l.length) {t : Tape} {first : ℕ}
    (e : ∀ b < n, bytes (l[a + b]!).val = read t (16 * (first + b)) 16) : ((bytes (l.flatMap (·.val))).drop (16 * a)).take (16 * n) = read t (16 * first) (16 * n) := by
  induction n with
  | zero => simp [Refine.Mldsa.read]
  | succ n ih =>
    rw [Nat.mul_succ, List.take_add, ih (by omega) fun b hb => e b (by omega), read_add, ← Nat.mul_add, ← e n (by omega), List.drop_drop, ← Nat.mul_add,
      ← bytes_drop, ← bytes_take, getElem!_pos l _ (by omega)]
    congr 2
    conv_lhs => rw [← List.take_append_drop (a + n) l, List.flatMap_append, List.drop_append_of_le_length (by rw [flat_length]; simp; omega),
      List.drop_of_length_le (by rw [flat_length]; simp), List.nil_append, List.drop_eq_getElem_cons (by omega), List.flatMap_cons]
    exact List.take_left' (by simp)
theorem encrypt_spec (A : Aes X aes) {form} (f : Fill) (once : Bool) (ho : once = true → form = .Aes) (cipher : Option ext.Cipher) {κ} (hx : Ciphers form κ cipher)
    (v : Slice (Array U8 16#usize)) (hv : v.val.length ≤ f.val.val.length) {l} (h : Numbers l v.val) : Fill.encrypt f once cipher v ⦃ f' =>
      f'.val.val.length = f.val.val.length ∧ (once = true → ∀ r < l.length, Loaded (longTape aes form κ) f' (blocksBefore l r) l[r]!.first.val l[r]!.count.val) ⦄ := by
  unfold Fill.encrypt
  rcases cipher with _ | c
  · exact (spec_ok _).2 ⟨rfl, fun o => by rw [ho o] at hx; cases hx⟩
  dsimp only
  split <;> rename_i o
  · rw [z_lend, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, back, _, lu, hb⟩
    have lu : u.val.length = v.val.length := lu
    refine spec_bind (A.encrypt c v u lu.symm) fun z hz => (spec_ok _).2 ⟨by simp [hb], fun _ r hr => ?_⟩
    have lz : z.val.length = v.val.length := by simpa using congrArg List.length hz
    have := before_le hr
    rw [← h.1] at this
    have lb : (back z).val.length = f.val.val.length := by simp [hb]
    refine ⟨by dsimp only; omega, flat_get _ _ (by dsimp only; omega) fun b hb' => ?_⟩
    have lt : blocksBefore l r + b < v.val.length := by omega
    have := congrArg (·[blocksBefore l r + b]?) hz
    simp only [List.getElem?_map, List.getElem?_eq_getElem (lz ▸ lt), List.getElem?_eq_getElem lt, Option.map_some, Option.some.injEq] at this
    rw [hb, get_put _ _ (by omega), if_pos (by omega), Nat.sub_zero, getElem!_pos z.val _ (by omega), this, hx.1, longTape, counter_block, hx.2,
      ← h.2 r hr b hb', getElem!_pos v.val _ lt]
  · exact (spec_ok _).2 ⟨rfl, fun d => absurd d o⟩
theorem ranges_turn (W : Words64) (A : Aes X aes) (F : Fixed m C jobs.val tables most width s) (set : U32) {t} (et : t = (members (set.val &&& C.meets.val)).card)
    (ht : t < width) (cipher : Option ext.Cipher) (key : Array U8 64#usize) (hx : Ciphers C.long (bytes key.val) cipher)
    (S : Seed aes C jobs.val s w x (bytes key.val) set.val t i wt nz) (hi : ∀ j, i ∉ I j) (hn : n < 2 ^ 40) (k : Work) (hk : Room C jobs.val.length tables most k)
    (h1 : Cached aes C.long (bytes key.val) k) (h2 : Weighed m wt nz k) (h4 : Mid m jobs.val s w x I n set.val i [] k.sums.val) :
    Work.ranges k C jobs set cipher key ⦃ k' => Room C jobs.val.length tables most k' ∧ ∀ j < jobs.val.length, Acc m jobs.val[j]! (s j) (w j) (x j)
      (if InFamily jobs.val[j]!.family set.val then insert i (I j) else I j) (n % spanOf jobs.val[j]! + 1) (n + 1) k'.sums.val[j]! ⦄ := by
  obtain ⟨z1, z2, z3, z4⟩ := F.layout.sizes
  obtain ⟨y1, y2, y3, y4⟩ := F.layout.each _ ht
  obtain ⟨l1, l2, l3⟩ := hk.lengths
  unfold Work.ranges
  simp only [lift, bind_tc_ok]
  refine spec_bind (count_members_spec _) fun c ec => ?_
  obtain rfl : t = (UScalar.cast .Usize c).val := by rw [et, ← UScalar.val_and, ← ec]; scalar_tac
  generalize UScalar.cast .Usize c = t at *
  refine spec_bind (cell_spec _ t (by omega)) fun v ev => spec_bind (encrypt_spec A k.bytes C.once F.once cipher hx v.deref (by rw [deref_val, ev]; omega)
    (l := (C.layout.by_t.val[t.val]!).val) (by rw [deref_val, ev]; exact y2)) fun f ⟨lf, gf⟩ => spec_bind (cell_spec _ t (by omega)) fun l el => ?_
  unfold Work.ranges_loop
  refine index_loop _ (fun r (y : Work) => Room C jobs.val.length tables most y ∧ Cached aes C.long (bytes key.val) y ∧ Weighed m wt nz y ∧
    (C.once = true → y.bytes = f) ∧ Mid m jobs.val s w x I n set.val i (jobsOf ((C.layout.by_t.val[t.val]!).val.take r)) y.sums.val) _ _ _ _ (by simp)
    ⟨⟨hk.reader, l1, lf.trans l2, l3⟩, h1, h2, fun _ => rfl, h4⟩ ?_ ?_
  · rintro r it it' y hr nx ⟨g1, g2, g3, g4, g5⟩
    replace hr : r.val < (C.layout.by_t.val[t.val]!).val.length := el ▸ hr
    simp only [Work.ranges_loop.body, nx, bind_tc_ok]
    exact spec_bind (range_turn W A F set t r ht hr cipher key hx S hi hn y g1 g2 g3 (fun o => by dsimp only; rw [g4 o, (y1.before _ hr).1]; exact gf o _ hr) g5)
      fun y' ⟨p1, p2, p3, p4, p5⟩ => (spec_ok _).2 ⟨_, rfl, p1, p2, p3, fun o => (p4 o).trans (g4 o), p5⟩
  · rintro it it' y nx ⟨g1, _, _, _, g5⟩
    simp only [Work.ranges_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, g1, fun j hj => ?_⟩
    have := g5 j hj
    rw [List.take_of_length_le (by simp [el])] at this
    by_cases d : InFamily jobs.val[j]!.family set.val
    · rw [if_pos d]
      split at this <;> rename_i z
      · exact this
      · refine (this.skip (hi j) fun a u => ?_).mono (by omega) (by omega)
        rw [(S.job j hj).2.1]
        refine seedRow_none _ (by_contra fun e => z ⟨y1.all.symm.subset (List.mem_filter.2 ⟨List.mem_range.2 hj, decide_eq_true (Nat.pos_of_ne_zero e)⟩), d⟩) a u
    · rw [if_neg d]
      rw [if_neg (by tauto)] at this
      exact this.mono (by omega) (by omega)

end Refine.SeedEngineFirm.Proof.Pass
