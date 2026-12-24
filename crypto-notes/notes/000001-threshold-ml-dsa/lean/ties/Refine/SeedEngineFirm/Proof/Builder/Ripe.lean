import Refine.SeedEngineFirm.Proof.Builder.Sound
/-! # grow keeps a program sound -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (word vec snoc need word_val vec_val snoc_val need_refused)
open Full (Firm Own Core Rest Unclosed Ruled Turning Turns Even Wider Settles fixedOf mem_get settle place turned plainUse prefix_get Starts
  sum_take)
variable {c d s : Program} {n m : ℕ}

theorem fold_get (new done : List Region) : let out := new.foldl (fun done G => done ++ [turned done G]) done
    done <+: out ∧ ∀ j < new.length, out[done.length + j]! = turned (out.take (done.length + j)) new[j]! := by
  induction new generalizing done with
  | nil => exact ⟨List.prefix_rfl, nofun⟩
  | cons x new ih =>
    obtain ⟨a, b⟩ := ih (done ++ [turned done x])
    refine ⟨(List.prefix_append ..).trans a, fun j hj => ?_⟩
    cases j with
    | zero =>
      rw [List.foldl_cons, Nat.add_zero, prefix_get a (by simp), Build.getElem!_snoc,
        ← List.prefix_iff_eq_take.1 ((List.prefix_append ..).trans a)]; rfl
    | succ j => simpa [Nat.add_assoc, Nat.add_comm 1 j] using b j (by simpa using hj)
/-- The regions after place. -/
theorem place_region (h : Firm s n) : s.plan.regions.val.take s.growth.regions.val <+: (place s).plan.regions.val ∧
    ∀ r < s.plan.regions.val.length, let G := region s.plan r; let H := region (place s).plan r
      if r < s.growth.regions.val then H = G else H = { G with
        stream := if G.stream = .Mask then .RunMask else .RunBlind, apart := true, start := H.start } ∧
        ∀ i ∈ G.copy, H.start = (region (place s).plan i.val).start := by
  have g := h.grown.2.2.2.1
  have := h.small; have := h.regions_le
  have l : (s.plan.regions.val.take s.growth.regions.val).length = s.growth.regions.val := by simpa using g
  have b := (turned_all h h.laid).2
  have e : (place s).plan.regions.val = _ := vec_val (by rw [h.turnedAll.2]; omega)
  obtain ⟨p, q⟩ := fold_get (s.plan.regions.val.drop s.growth.regions.val) (s.plan.regions.val.take s.growth.regions.val)
  rw [← e] at p q
  refine ⟨p, fun r hr => ?_⟩
  dsimp only
  split <;> rename_i o
  · exact (prefix_get p (o.trans_eq l.symm)).trans (prefix_get (List.take_prefix ..) (o.trans_eq l.symm)).symm
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 o)
    have y := q j (by simp; omega)
    rw [l, show (s.plan.regions.val.drop s.growth.regions.val)[j]! = region s.plan (s.growth.regions.val + j) by simp [region]] at y
    replace y : region (place s).plan _ = _ := y
    refine ⟨by rw [y]; rfl, fun i hi => ?_⟩
    have lt := (h.regions _ hr).2.2.1 i hi
    rw [y, turned, show (region s.plan _).copy = some i from hi]
    show ((place s).plan.regions.val.take (s.growth.regions.val + j))[i.val]!.start = _
    rw [← prefix_get (List.take_prefix (s.growth.regions.val + j) (place s).plan.regions.val) (by rw [List.length_take]; omega)]; rfl
theorem widened_eq (c : Program) : widened c = { c with plan.firm := (widened c).plan.firm, refused := (widened c).refused } ∧
    ((widened c).refused = false → c.refused = false) ∧
    ((widened c).plan.firm = c.plan.firm ∧ (∀ x ∈ c.plan.nodes.val, ∀ k, x.ring ≠ .Z k ∧ x.ring ≠ .L k) ∨
      (widened c).plan.firm = c.plan.firm.map ({ · with wide := c.wide.getD 0#usize }) ∧
        ¬ ∀ x ∈ c.plan.nodes.val, ∀ k, x.ring ≠ .Z k ∧ x.ring ≠ .L k) := by
  unfold widened
  dsimp only
  split <;> rename_i o
  exacts [⟨rfl, id, .inl ⟨rfl, o⟩⟩, ⟨rfl, fun x => ((need_refused ..).1 x).1, .inr ⟨rfl, o⟩⟩]
/-- What grow changes of the program s, in which all lines have their names. -/
structure Grew (s d : Program) : Prop where
  same : d = { s with
    plan := { s.plan with regions := (place s).plan.regions, rounds := d.plan.rounds, firm := d.plan.firm }
    growth := { s.growth with steps := d.growth.steps, nodes := d.growth.nodes, regions := d.growth.regions }, refused := d.refused }
  firm : d.plan.firm = s.plan.firm ∧ (∀ x ∈ s.plan.nodes.val, ∀ k, x.ring ≠ .Z k ∧ x.ring ≠ .L k) ∨
    d.plan.firm = s.plan.firm.map ({ · with wide := s.wide.getD 0#usize }) ∧ ¬ ∀ x ∈ s.plan.nodes.val, ∀ k, x.ring ≠ .Z k ∧ x.ring ≠ .L k
  rounds : Batch.rounds s.plan ≤ Batch.rounds d.plan
  marks : d.refused = true ∧ d.growth.regions = s.growth.regions ∨ d.refused = false ∧ (place s).refused = false ∧ s.plan.run = true ∧
    d.growth.regions.val = s.plan.regions.val.length ∧ d.growth.nodes.val = s.plan.nodes.val.length ∧
    ∀ x ∈ s.plan.nodes.val.drop s.growth.nodes.val, (∀ U, x.op ≠ .OfSet U) ∧ (x.op = .Given → x.known.val = 0)
theorem grew (h : Firm c n) : Grew (settle c) (grow c).2 := by
  have f := firm_ripe h
  have hs := h.settle
  have l := (turned_all hs hs.laid).2
  have := h.small; have := hs.regions_le; have := hs.lengths.1
  obtain ⟨w1, w2, w3⟩ := widened_eq (place (settle c))
  rcases grow_cases c with ⟨o, e⟩ | ⟨o, e⟩ <;> rw [e] <;> unfold ripe tested at *
  · generalize widened (place (settle c)) = w at *
    exact ⟨by rw [w1]; rfl, w3, by rw [w1]; exact le_rfl, .inl ⟨o, by rw [w1]; rfl⟩⟩
  · obtain ⟨o1, o2, -, -, o3, -, o4⟩ := (need_refused ..).1 o
    have r := f.rounds.1
    generalize widened (place (settle c)) = w at *
    refine ⟨by unfold grown; rw [w1]; rfl, w3, ?_, .inr ⟨o, w2 o1, by rwa [w1] at o2, ?_, ?_,
      by rw [w1] at o3; exact fun x hx => ⟨(o3 x hx).1, (o3 x hx).2.1⟩⟩⟩
    · refine le_trans ?_ (filed_nats w.plan (R := lastRound w.plan) (by omega) (f.steps_le.trans_lt (by omega))).1.ge
      rw [w1] at r ⊢; exact r
    · rw [← l]; unfold grown; rw [w1]; exact word_val (n := (place (settle c)).plan.regions.val.length) (by omega)
    · unfold grown; rw [w1]; exact word_val (n := (settle c).plan.nodes.val.length) (by omega)
theorem Grew.parts (x : Grew s d) : fixedOf d.plan = fixedOf s.plan ∧ tallies d.plan = tallies s.plan ∧
    d.plan.firm.map (fun F => (F.bare, F.summed, F.appended)) = s.plan.firm.map fun F => (F.bare, F.summed, F.appended) := by
  unfold fixedOf tallies
  rcases x.firm with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> cases s.plan.firm <;> simp
theorem Grew.back (x : Grew s d) (ok : d.refused = false) : s.refused = false :=
  ((need_refused ..).1 (x.marks.resolve_left (by simp [ok])).2.1).1
/-- The plan settles that of s, once no new region is a source. -/
theorem Grew.settles (x : Grew s d) (S : Sound s n) (ok : d.refused = false) : Settles s d.plan ∧ ∀ r < s.plan.regions.val.length,
    (region d.plan r).stream = .RunMask ∨ (region d.plan r).stream = .RunBlind := by
  have t := S.turning (x.back ok)
  have src := ((need_refused ..).1 (x.marks.resolve_left (by simp [ok])).2.1).2
  have l := (turned_all S.firm S.firm.laid).2
  have er : d.plan.regions = (place s).plan.regions := by rw [x.same]
  have reg (r) (hr : r < s.plan.regions.val.length) : let a := region s.plan r; let b := region d.plan r
      b = { a with len := b.len, start := b.start, stream := b.stream, apart := b.apart } ∧ b.len = a.len ∧ plainUse b.stream = plainUse a.stream ∧
        (b.stream = .RunMask ∨ b.stream = .RunBlind) := by
    have y := (place_region S.firm).2 r hr
    have z := t.streams r hr
    rw [show region d.plan r = region (place s).plan r by rw [region, er]; rfl]
    dsimp only at y ⊢
    split at y <;> rename_i q
    · rw [if_pos q] at z; rw [y]; exact ⟨rfl, rfl, rfl, z⟩
    · rw [if_neg q] at z
      have ns := src (region s.plan r) (List.mem_iff_getElem?.2 ⟨r - s.growth.regions.val, by
        rw [List.getElem?_drop, show s.growth.regions.val + (r - s.growth.regions.val) = r by omega, region, getElem!_pos _ r hr,
          List.getElem?_eq_getElem]⟩)
      rw [y.1]
      refine ⟨rfl, rfl, ?_⟩
      rcases z with z | z | z
      · exact absurd z ns.1
      all_goals simp [z, plainUse]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, fun _ _ => ?_, ?_, ?_, (er ▸ l).ge, fun r hr => let y := reg r hr; ⟨y.1, (congrArg (·.val) y.2.1).ge, y.2.2.1⟩, x.parts.1⟩,
    ⟨?_, ?_, ?_, ?_, er ▸ l⟩, fun r hr => (reg r hr).2.1⟩, fun r hr => (reg r hr).2.2.2⟩ <;> rw [x.same]
  rfl
theorem Grew.closed (x : Grew s d) (S : Sound s n) : ∀ G ∈ d.plan.regions.val.take d.growth.regions.val, G.apart = true ∧
    (d.refused = false → G.family = .All ∧ G.also.val = 0) := by
  have er : d.plan.regions = (place s).plan.regions := by rw [x.same]
  obtain ⟨p, q⟩ := place_region S.firm
  have l := (turned_all S.firm S.firm.laid).2
  rcases x.marks with ⟨o, e⟩ | ⟨o, o1, -, e, -⟩
  · rw [take_shut S.firm e (er ▸ p)]
    exact fun G hG => ⟨S.shut G hG, by simp [o]⟩
  · intro G hG
    obtain ⟨r, hr, rfl⟩ := Full.Closed.region_mem (List.mem_of_mem_take hG)
    rw [er, l] at hr
    have y := q r hr
    rw [show region d.plan r = region (place s).plan r by rw [region, er]; rfl]
    dsimp only at y
    split at y <;> rename_i z
    · have m : region s.plan r ∈ s.plan.regions.val.take s.growth.regions.val := by
        rw [region, prefix_get (List.take_prefix s.growth.regions.val _) (by simp; omega)]; exact mem_get (by simp; omega)
      rw [y]; exact ⟨S.shut _ m, fun _ => (S.rest (x.back o)).settled _ m⟩
    · have ns := ((need_refused ..).1 o1).2 (region s.plan r) (List.mem_iff_getElem?.2 ⟨r - s.growth.regions.val, by
        rw [List.getElem?_drop, show s.growth.regions.val + (r - s.growth.regions.val) = r by omega, region, getElem!_pos _ r hr,
          List.getElem?_eq_getElem]⟩)
      rw [y.1]; exact ⟨rfl, fun _ => ns.2⟩
theorem Grew.ruled (x : Grew s d) (S : Sound s n) : Ruled d := fun ok => by
  obtain ⟨g, r, u⟩ := S.ruled (x.back ok)
  have hs := S.firm
  obtain ⟨y, -⟩ := x.settles S ok
  obtain ⟨-, -, run, e0, -⟩ := x.marks.resolve_left (by simp [ok])
  obtain ⟨f1, f2, f3, f4, f5⟩ := y.same
  have W := y.wider
  have no : ¬ s.plan.run = false := by simp [run]
  have tl : Batch.tallies d.plan = Batch.tallies s.plan := x.parts.2.1
  have ec : d.plan.checks = s.plan.checks := by rw [x.same]
  have er : region d.plan = region (place s).plan := by funext r; rw [x.same]; rfl
  have cl (i) (hi : i < d.plan.regions.val.length) := (x.closed S _ (by rw [e0, ← f5, List.take_length]; exact mem_get hi)).1
  refine ⟨g.wider (T := []) W (by simp [f2]) (by rw [x.same]; exact g.slot) (fun _ _ _ => by rw [f1] at *; omega) (f3 ▸ g.publics)
    (fun _ _ _ => by rw [f2] at *; omega) (by simp) ⟨fun i hi => ?_, fun i hi _ y => ?_, fun i hi => ?_, fun i hi y => ?_, fun i hi => ?_⟩
    (by rw [ec, f1]; exact g.checks) (fun y => absurd y no) (by rw [tl, f1]; exact g.tallied),
    r.keep hs W (fun _ => Full.has_same (by rw [f1]) f2 ec (by rw [tl])) (by rw [x.same]; exact ⟨le_rfl, fun _ _ => .refl _⟩) f4
      (fun _ y => .inl (f2 ▸ y)) (by rw [x.same]) (by rw [x.same]) (by rw [x.same]) (by rw [x.same]),
    by rw [x.same]; exact u.none, fun y => absurd (W.run ▸ y) no, fun w hw G a y => ?_, by rw [W.run, W.parties]; exact u.panel,
    fun w hw k y => tl ▸ u.inner w (f1 ▸ hw) k ((W.fields (f1 ▸ hw)).1.symm.trans y)⟩
  · rw [f5] at hi
    obtain ⟨y1, y2, y3, -⟩ := g.regions.regions i hi
    obtain ⟨-, z1, z2, z3, -, z4, -⟩ := W.parts hi
    simp only [z1, z2, z3, z4, W.terms]
    exact ⟨y1, y2, fun j hj => (W.parts (((hs.regions i hi).2.2.1 j hj).trans hi)).2.2.1.trans (y3 j hj), fun y => absurd (W.run ▸ y) no⟩
  · rw [show (region d.plan i).apart = true from cl i hi] at y; cases y
  · obtain ⟨w, hw, G, a, y1, y2, y3⟩ := g.regions.filled i (f5 ▸ hi)
    exact ⟨w, f1 ▸ hw, G, a, (W.op hw).trans y1, y2, by rw [W.pieces hw, y3, y.lens i (f5 ▸ hi)]⟩
  · rw [f5] at hi
    obtain ⟨-, z1, z2, -, -, z4, -⟩ := W.parts hi
    obtain ⟨a1, a2⟩ := g.regions.wide i hi (z2 ▸ y)
    refine ⟨z1.trans a1, fun j hj => ?_⟩
    have hj' := z4 ▸ hj
    obtain ⟨b1, b2, b3, b4⟩ := a2 j hj'
    have lt := (hs.regions i hi).2.2.1 j hj'
    have p := (place_region hs).2 i hi
    have q := (place_region hs).2 j.val (lt.trans hi)
    have st := S.turning (x.back ok)
    have s1 := st.streams i hi
    have s2 := st.streams j.val (lt.trans hi)
    have es : (region s.plan j.val).stream = (region s.plan i).stream := by rw [← b4]
    simp only [er] at *
    split at p <;> split at q <;> rename_i o1 o2
    · rw [p, q]; exact ⟨b1, b2, b3, b4⟩
    · omega
    · rw [if_neg o1] at s1; rw [if_pos o2, es] at s2
      rcases s1 with e | e | e <;> simp [e] at s2
    · rw [p.1, q.1, p.2 j hj', ← b4]
      exact ⟨b1, rfl, rfl, rfl⟩
  · obtain ⟨z0, -, -, -, -, z4, -, z5⟩ := W.parts (f5 ▸ hi)
    simp only [z0, z4, z5]
    exact g.regions.lone i (f5 ▸ hi)
  · rw [f1] at hw
    rw [f2, ec, tl]
    exact (u.uses w hw G a ((W.op hw).symm.trans y)).imp (W.from hw (g.nodes w hw)) id
theorem Grew.turning (x : Grew s d) (S : Sound s n) : Turning d := fun ok => by
  have t := S.turning (x.back ok)
  obtain ⟨y, st⟩ := x.settles S ok
  obtain ⟨-, -, -, e0, -⟩ := x.marks.resolve_left (by simp [ok])
  have l := y.same.2.2.2.2
  have lay : Full.Laid s.plan.regions.val Full.far := fun r hr => let y := S.firm.laid r hr
    ⟨y.1, (t.near.2 r hr).1, y.2.2.1, (t.near.2 r hr).2, y.2.2.2.2⟩
  obtain ⟨⟨-, tn⟩, tl⟩ := turned_all S.firm lay
  have e1 : d.plan.lines = s.plan.lines := by rw [x.same]
  refine ⟨fun r hr => by rw [if_pos (by omega)]; exact st r (l ▸ hr), ⟨by rw [x.same]; exact t.near.1, fun r hr => ?_⟩,
    fun L hL a ha => let z := t.wired L (e1 ▸ hL) a ha; ⟨y.same.1 ▸ z.1, z.2.wider y.wider z.1⟩, by rw [x.same]; exact t.placed⟩
  rw [l] at hr
  refine ⟨(y.wider.parts hr).2.2.2.2.2.2.1 ▸ (t.near.2 r hr).1, Starts.mono (by rw [x.same]; exact (tn r (tl ▸ hr)).2.2.2.2.2.2.2) le_rfl
    (le_of_eq ?_)⟩
  rw [sum_take _ _ _ hr.le, sum_take _ _ _ (l ▸ hr.le)]
  exact Finset.sum_congr rfl fun i hi => congrArg (·.val + 1) (y.lens i ((Finset.mem_range.1 hi).trans hr)).symm
theorem Sound.grow (S₀ : Sound c n) : Sound (grow c).2 n := by
  have S := S₀.settle
  have x := grew S₀.firm
  have f := firm_grow S₀.firm
  generalize Full.settle c = s at *
  generalize (Builder.grow c).2 = d at *
  obtain ⟨p1, p2, p3⟩ := x.parts
  obtain ⟨e1, e2, -⟩ := fixed_parts p1
  have en : d.plan.nodes = s.plan.nodes := by rw [x.same]
  refine ⟨f, S.small, x.ruled S, x.turning S, by rw [x.same]; exact S.even.same, by rw [e1, e2, x.same]; exact S.modes,
    fun G hG => (x.closed S G hG).1, fun y => ?_, fun ok => ?_⟩
  · rcases x.firm with ⟨e, z⟩ | ⟨-, z⟩
    · rw [firmBits, e]; exact S.unwide z
    · exact absurd (en ▸ y) z
  · have u := S.rest (x.back ok)
    have g := (S.ruled (x.back ok)).1
    have W := (x.settles S ok).1.wider
    obtain ⟨-, -, run, -, e3, e4⟩ := x.marks.resolve_left (by simp [ok])
    have E := edits_of p3
    have eb : bareTallies d.plan = bareTallies s.plan := congrArg (List.map _) p2
    have ea : allUnder d.plan = allUnder s.plan := by unfold allUnder; rw [eb]
    have ti : d.plan.ties = s.plan.ties ∧ d.plan.numbers = s.plan.numbers := by rw [x.same]; exact ⟨rfl, rfl⟩
    obtain ⟨F, eF⟩ := firm_some S.firm
    obtain ⟨G, eG⟩ := firm_some f
    simp only [eF, eG, Option.map_some, Option.some.injEq, Prod.mk.injEq] at p3
    refine ⟨u.kind.wider W, fun G hG => (x.closed S G hG).2 ok, fun w hw => ?_,
      fun p hp => (u.bare p (by simpa [IsBare, eF, eG, p3] using hp)).wider W,
      fun a ha => (u.summed a (by simpa [summed, eF, eG, p3] using ha)).wider W (ti.1 ▸ List.prefix_rfl) g.nodes,
      fun r => (by rw [W.run, run] at r; cases r), fun r => (by rw [W.run, run] at r; cases r), by rw [eb, e2]; exact u.tallies.audit,
      eb ▸ u.tallies.far, fun a b k hk => (u.tallies.pre (ti.1 ▸ a) (ti.2 ▸ b) k (eb ▸ hk)).mono W
        (by rw [x.same]; exact ⟨le_rfl, fun _ _ => .refl _⟩) (fun y hy => .inl (by rwa [x.same] at hy)) ti (fun _ _ _ => by rw [x.same]; rfl)
        fun _ => by rw [x.same], ea ▸ u.tallies.once, fun i => by rw [ea, x.same]; exact u.tallies.covered i⟩
    rw [e3] at hw
    rw [node, en]
    by_cases o : w < s.growth.nodes.val
    · exact u.taken w o
    · exact e4 _ (List.mem_iff_getElem?.2 ⟨w - s.growth.nodes.val, by
        rw [List.getElem?_drop, show s.growth.nodes.val + (w - s.growth.nodes.val) = w by omega, getElem!_pos _ w hw, List.getElem?_eq_getElem]⟩)

end Refine.SeedEngineFirm.Builder
