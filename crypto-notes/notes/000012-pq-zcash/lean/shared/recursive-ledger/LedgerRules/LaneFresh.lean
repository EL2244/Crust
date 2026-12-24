import LedgerRules.LaneScheduleNode
/-! The lane's duties (Paid) give what integrity asks of it (Fresh); the toy lane meets them; checkNode in closed form. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Lb : LaneB W} {R : ChainCircuits.Reads W} {Sg : Nat → W → Prop} {val iss : Nat → Nat}
  {ls : List Bytes} {ch : List (Blk W × List (Mt W))}
variable (o P) in
/-- what the lane was shown -/
def lblks (ls : List Bytes) (ch : List (Blk W × List (Mt W))) : List (LBlk W) := zipWith (fun lb b => (lb, b.1.heads o P, b.2)) ls ch
theorem LaneRun.run {l} (h : LaneRun o P Lb ls ch l) : Lb.Run (lblks o P ls ch) l ∧ ls.length = ch.length := by
  induction h with
  | nil => exact ⟨.nil, rfl⟩
  | cons _ a ih => exact ⟨.cons ih.1 (by simpa [lblks, ih.2] using a), congrArg (· + 1) ih.2⟩
theorem tie_sub {y : LBlk W} (t : R.tie o y) : ((y.2.1.map (·.id)).filter (· != 0)).Sublist (R.ins y) := by
  simp only [ChainCircuits.Reads.tie, Bool.and_eq_true, beq_iff_eq] at t
  replace t := And.intro t.1.1 t.2
  rw [ChainCircuits.Reads.ins, ChainCircuits.Reads.secs, flatMap_append]
  refine .trans ?_ (sublist_append_left ..)
  generalize (R.read y.1).1 = a at t; generalize y.2.1 = hs at t
  induction hs generalizing a with
  | nil => exact nil_sublist _
  | cons h hs ih => cases a with
    | nil => cases t.1
    | cons x a =>
      obtain ⟨n, t⟩ := t
      rw [zip_cons_cons, all_cons, Bool.and_eq_true] at t
      have ih := ih a ⟨Nat.succ.inj n, t.2⟩
      cases x with
      | none => have : h.id = 0 := by have := t.1; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.2
                simpa [this] using ih
      | some x =>
        have e : h.id = (R.ids x).headD 0 := eq_of_beq (Bool.and_eq_true _ _ ▸ t.1).2
        simp only [zip_cons_cons, filterMap_cons, Option.map_some, flatMap_cons, map_cons, filter_cons]
        cases g : R.ids x with
        | nil => simpa [e, g] using ih
        | cons i r =>
          split
          · rw [e, g]; exact .cons_cons _ (ih.trans (sublist_append_right ..))
          · exact ih.trans (sublist_append_right ..)
theorem lblks_facts (n : ls.length = ch.length) (t : ∀ y ∈ lblks o P ls ch, R.tie o y) :
    (((ch.flatMap (·.1.flatten.map (·.1.coin))).filter (· != 0)).Sublist ((lblks o P ls ch).flatMap R.ins) ∧
      (lblks o P ls ch).flatMap (·.2.2.map (·.1)) = ch.flatMap (·.2.map (·.1))) ∧ pooled (lblks o P ls ch) = counter ch := by
  induction ch generalizing ls with
  | nil => cases ls <;> simp [lblks, pooled, counter, mints, bodies]
  | cons b ch ih => cases ls with
    | nil => cases n
    | cons lb ls =>
      obtain ⟨⟨a, c⟩, d⟩ := ih (Nat.succ.inj n) fun y m => t y (.tail _ m)
      have s := tie_sub (t _ (.head _))
      have w : ∀ ms : List (Mt W), worth ms = ((ms.map (·.2.2.toNat)).sum : Nat) := fun ms => by
        unfold worth; induction ms <;> simp_all
      refine ⟨⟨?_, congrArg (_ ++ ·) c⟩, ?_⟩
      · rw [flatMap_cons, filter_append]
        exact .append (by simpa [Blk.heads, Function.comp_def] using s) a
      · simp only [lblks, pooled, counter, mints, bodies, LBlk.leaves, Blk.heads, w, zipWith_cons_cons, map_cons, sum_cons, reverse_cons,
          flatMap_append, flatMap_singleton, map_append, sum_append, map_map, Function.comp_def] at d ⊢
        omega
/-- Duties give fresh: no input id grounds two bundles, no mint id recurs; and the counter is not negative -/
theorem paid_fresh (n : ls.length = ch.length) (p : Paid o R Sg val iss (lblks o P ls ch)) : Fresh ch ∧ 0 ≤ counter ch := by
  obtain ⟨⟨a, c⟩, d⟩ := lblks_facts n p.tie
  refine ⟨⟨?_, ?_⟩, d ▸ ?_⟩
  · have q : ((bodies (ch.map (·.1))).map (·.coin)).Perm (ch.flatMap (·.1.flatten.map (·.1.coin))) := by
      rw [bodies, ← map_reverse, flatMap_map, map_flatMap]
      simpa only [map_map, Function.comp_def] using (reverse_perm ch).flatMap_right _
    refine (pairwise_map.1 (pairwise_filter.1 ((q.filter (· != 0)).symm.nodup (p.once.1.sublist a)))).imp ?_
    intro x y g z e
    exact g (by simpa using z) (by simpa [← e] using z) e
  · rw [mints, map_flatMap]; exact ((reverse_perm ch).flatMap_right _).symm.nodup (c ▸ p.once.2)
  · cases e : lblks o P ls ch with
    | nil => exact Int.le_refl _
    | cons y r =>
      have := (p.pool y r (e ▸ suffix_refl _)).1
      have : 0 ≤ worth y.2.2 := by unfold worth; generalize y.2.2 = ms; induction ms <;> simp_all; omega
      simp only [pooled, map_cons, sum_cons] at *; omega
/-- a recorded mint is named by a section whose inputs signed, and every named mint is recorded -/
theorem paid_mint {c : List (LBlk W)} (p : Paid o R Sg val iss c) {y} (h : y ∈ c) (m) :
    m ∈ y.2.2 ↔ ∃ x ∈ R.secs y, m ∈ R.mints x.2.1 x.2.2 x.1 ∧ ∀ i ∈ R.ids x.1, Sg i x.2.1 := by
  rw [p.owed y h, ChainCircuits.Reads.owed, mem_flatMap]
  exact ⟨fun ⟨x, a, b⟩ => ⟨x, a, b, p.sig y h x a⟩, fun ⟨x, a, b, _⟩ => ⟨x, a, b⟩⟩
/-- each body: no section and vbal = 0, or the signed digest is its section's, which covers what enters; a body with lane inputs
    has id other than 0 (so dNet binds each press) -/
theorem paid_head {c : List (LBlk W)} (p : Paid o R Sg val iss c) {y} (h : y ∈ c) {z} (m : z ∈ y.2.1) : (z.dig = zero o ∧ z.id = 0 ∧ z.vbal = 0) ∨
    ∃ x, z.dig = R.dig x ∧ R.out x + worth (R.mints z.txid z.vbal x) ≤ R.vin x + z.vbal ∧ (∀ i ∈ R.ids x, Sg i z.txid) ∧
      (z.id = 0 ↔ R.ids x = []) := by
  have t := p.tie y h; have f := p.fund y h
  simp only [ChainCircuits.Reads.tie, ChainCircuits.Reads.fund, Bool.and_eq_true, beq_iff_eq, all_eq_true] at t f
  rw [← map_fst_zip (l₁ := y.2.1) (Nat.le_of_eq t.1.1.symm)] at m
  obtain ⟨⟨z, a⟩, q, rfl⟩ := mem_map.1 m
  have n : 0 ∉ R.ins y := by simpa using t.1.2
  have t := t.2 _ q
  cases a with
  | none => simp only [Bool.and_eq_true, beq_iff_eq] at t; exact .inl ⟨t.1.1, t.1.2, t.2⟩
  | some x =>
    simp only [Bool.and_eq_true, beq_iff_eq] at t
    have s : (x, z.txid, z.vbal) ∈ R.secs y := mem_append_left _ (mem_filterMap.2 ⟨_, q, rfl⟩)
    refine .inr ⟨x, t.1, by simpa using f _ s, p.sig y h _ s, ?_⟩
    replace n : 0 ∉ R.ids x := fun e => n (mem_flatMap.2 ⟨_, s, e⟩)
    show z.id = 0 ↔ _
    rw [t.2]; generalize R.ids x = l at n
    cases l with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons i r => exact ⟨fun e => absurd (show i = 0 from e) fun e => n (e ▸ .head _), nofun⟩
variable (R val) in
/-- paid on the lane, less the inputs used -/
def laneValue (c : List (LBlk W)) : Int := (c.map fun y => ((((R.secs y).map (R.out ·.1)).sum : Nat) : Int) - (((R.ins y).map val).sum : Nat)).sum
/-- the premise of Words.total -/
theorem paid_total (n : ls.length = ch.length) (p : Paid o R Sg val iss (lblks o P ls ch)) :
    laneValue R val (lblks o P ls ch) + counter ch ≤ (((range ch.length).map iss).sum : Nat) := by
  rw [← (lblks_facts n p.tie).2, show ch.length = (lblks o P ls ch).length by simp [lblks, n]]
  have k := p.pool
  generalize lblks o P ls ch = c at k
  induction c with
  | nil => exact Int.le_refl _
  | cons y r ih =>
    have := ih fun z t e => k z t (e.trans (suffix_cons ..))
    have s := (k y r (suffix_refl _)).2
    simp only [ChainCircuits.Reads.src, Bool.and_eq_true, decide_eq_true_eq] at s
    have s := s.2
    simp only [laneValue, pooled, map_cons, sum_cons, length_cons, range_succ, map_append, sum_append, map_nil, sum_nil] at this ⊢
    omega
/-- an instance's theorem (Run gives Paid) is the premise of whole_N -/
theorem duty_fresh {l} (d : Lb.Run (lblks o P ls ch) l → Paid o R Sg val iss (lblks o P ls ch)) (h : LaneRun o P Lb ls ch l) : Fresh ch :=
  (paid_fresh h.run.2 (d h.run.1)).1
/-- the toy meets the premise of whole_N -/
theorem lane1_fresh {Q : Par} (on : ∀ c, Q.off c = false) {sg hw l} (h : LaneRun o P (lane1 o Q R sg val iss hw) ls ch l) :
    Paid o R (sg · · = true) val iss (lblks o P ls ch) ∧ Fresh ch ∧ 0 ≤ counter ch :=
  have p := (lane1_paid o Q R on h.run.1).1; ⟨p, paid_fresh h.run.2 p⟩
end
variable {o : Ops W4} {P : Par} {Hs : Hist} {L : Lim} {Check : List W4 → Bytes → Bool}
/-- the first test refuses nothing that checkBlock accepts -/
theorem block_root {Ln : Lane W4} {s hd x r} (g : checkBlock P o Hs L Ln Check s hd x = .ok r) : rootOf P o x = some hd.2 := by
  obtain ⟨h, rfl⟩ := (checkBlock_ok ..).1 g; clear g
  unfold checkBytes at h
  split at h; · cases h
  split at h; · cases h
  split at h; rotate_left; · cases h
  split at h; · cases h
  split at h; rotate_left; · cases h
  next _ ms a _ l c _ _ _ _ _ =>
    cases h; cases mapM_res c
    obtain ⟨k, rfl⟩ := Codec.enc_parse _ a
    have : (l.map (·.1)).zip (evs P ((blkC P).enc (l.map fun y => wire y.1 y.2, ms))) = l := by
      rw [evs, Codec.parse_enc _ k]; simp [wire, zip_map', Function.comp_def]
    rw [this]; exact rootOf_print P o _ k
theorem checkNode_iff {Lb : LaneB W4} {s hd lb x y} : checkNode P o Hs L Lb Check s hd lb x = .ok y ↔
    checkBlock P o Hs L lane_ Check (s.1, ()) hd.1 x = .ok ((y.1.1, ()), y.2) ∧ Lb.word lb = hd.2 ∧
    Lb.block s.2 s.1.n lb (y.2.1.heads o P) y.2.2 = .ok y.1.2 :=
  (withLane_ok ..).trans ⟨fun ⟨a, b, c⟩ => ⟨a, b.2, c⟩, fun ⟨a, b, c⟩ => ⟨a, ⟨block_root a, b⟩, c⟩⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.lane1_fresh
#print axioms LedgerRules.Safe.paid_head
#print axioms LedgerRules.Safe.paid_total
#print axioms LedgerRules.Safe.checkNode_iff
