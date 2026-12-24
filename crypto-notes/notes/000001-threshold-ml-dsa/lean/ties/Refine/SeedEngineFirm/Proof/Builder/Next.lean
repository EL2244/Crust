import Refine.SeedEngineFirm.Proof.Builder.Under
/-! # Each call but grow, tally and named -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.audit (Taken)
open seed_engine.program.firm (Summed)
open Build (word vec snoc need wire head card told bare addNode addShown addStep word_val vec_val snoc_val vec_nil need_refused)
open Full (Firm Fine Held Formed Own Core Rest Unclosed Ruled Keeps' Marks Adds Even Wider From Packs Sendable fixedOf mem_get room lanesOf
  Appends Newer Plainly served_bit lineWires LineFits addRow get_left lone dotCost)
variable {c d : Program} {n m z : ℕ} {P Q : Plan}

/-- A bare place, and ties on a sum place. -/
def BareOk (P : Plan) (p : ℕ) : Prop := P.run = true ∧ p < P.steps.val.length ∧ let s := step P p
  s.kind = .Open ∧ s.ring = .Residue ∧ s.packed = none ∧ s.dot = none ∧ s.parts.val = [] ∧ P.terms.f.val < card s.senders ∧
    ∃ w, s.form = some (lone (some w))
def SumOk (P : Plan) (a : Summed) : Prop := let k := (step P a.place.val).count.val
  a.tie.val < P.ties.val.length ∧ IsPlace P a.place.val .Sum .Residue k ∧ IsWire P a.mu.val .Residue k ∧ From P a.mu.val .Source ∧
  (node P a.mu.val).slot.val = 0 ∧ ∃ w, sides P a.tie.val = [w] ∧ IsWire P w .Residue k ∧ (node P w).op = .Given ∧ (node P w).slot.val = 0 ∧
    (step P a.place.val).round.val ≤ (node P w).ready.val
theorem BareOk.wider {p} (x : BareOk P p) (W : Wider P Q) : BareOk Q p := by
  unfold BareOk at *
  rw [W.run, W.step x.2.1, W.terms]
  exact ⟨x.1, x.2.1.trans_le W.steps.length_le, x.2.2⟩
theorem SumOk.wider {a} (x : SumOk P a) (W : Wider P Q) (e : P.ties.val <+: Q.ties.val) (ok : ∀ w < P.nodes.val.length, NodeOk P w) : SumOk Q a := by
  obtain ⟨x1, x2, x3, x4, x5, w, x6, x7, x8, x9, x10⟩ := x
  unfold SumOk IsPlace
  rw [W.step x2.1, (W.fields x3.1).2.2.2.2.1]
  exact ⟨x1.trans_le e.length_le, ⟨x2.1.trans_le W.steps.length_le, x2.2⟩, W.isWire x3, W.from x3.1 (ok _ x3.1) x4, x5, w,
    by rw [← x6, sides, sides, Full.prefix_get e x1], W.isWire x7, (W.op x7.1).trans x8, (W.fields x7.1).2.2.2.2.1 ▸ x9, W.ready x7.1 ▸ x10⟩
/-- The new bare places, sums and appended bytes. -/
structure Edits (c d : Program) : Prop where
  bare : (∀ p, IsBare c.plan p → IsBare d.plan p) ∧
    ∀ p, IsBare d.plan p → IsBare c.plan p ∨ c.plan.steps.val.length ≤ p ∧ (d.refused = false → BareOk d.plan p)
  summed : ∀ a ∈ summed d.plan, a ∈ summed c.plan ∨ (d.refused = false → Ruled c → SumOk d.plan a)
  appended : d.refused = false → ∀ a ∈ d.plan.firm, ∀ b ∈ c.plan.firm,
    a.appended = b.appended ∨ b.appended = (0#usize, 0#usize) ∧ 0 < a.appended.1.val ∧ c.plan.run = true
theorem edits_of (e : d.plan.firm.map (fun F => (F.bare, F.summed, F.appended)) = c.plan.firm.map fun F => (F.bare, F.summed, F.appended)) :
    Edits c d := by
  cases x : d.plan.firm <;> cases y : c.plan.firm <;> simp only [x, y, Option.map_some, Option.map_none, Option.some.injEq, Prod.mk.injEq,
    reduceCtorEq] at e <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp +contextual [IsBare, summed, x, y, e]
theorem Quiet.edits (h : Quiet c d) : Edits c d := edits_of (by rw [h.firm])
/-- All that one such call gives. -/
def Made (z m : ℕ) (c d : Program) : Prop := Firm d m ∧ Turn z c d ∧ Edits c d ∧ d.wide = c.wide
theorem made_of (a : Firm d m) (b : Turn z c d) (q : Quiet c d) : Made z m c d := ⟨a, b, q.edits, q.wide⟩

variable (h : Firm c n) (hm : m < 2 ^ 31)
include h hm
theorem made_bare {w : Wire} (hw : Held c w.val) (U : U32) (after : Usize) (h1 : n + (2 * (node c.plan w.val).count.val + 3) ≤ m)
    (h2 : max n after.val + 1 ≤ m) : Made z m c (bareOpen w U after c).2 := by
  have f := lone_formed hw
  have h0 := (h.need (c.plan.run ∧ (wire c w).ring = .Residue)).packed false
  have h1' := h0.opened (m := m) (by omega) (f := lone (some w)) rfl f.2.1 (fun _ x => (f.wires x).lt) U after 1
    (by rw [head_lone]; simp [lone, wire]; omega) h2
  have t := ((((turn_need (z := z) h _).trans (turn_packed (h.need _) false)).trans (turn_opened h0 (by omega) U after 1 (by simp [lone, cap])
    (by omega) fun _ => Formed.sendable h0 f rfl (fun _ => nofun) _)).trans (turn_packed h1' c.packs)).trans
      (turn_onFirm (h1'.packed _) (fun F => { F with bare := snoc F.bare (word c.plan.steps.val.length) }) (fun _ => ⟨rfl, rfl, rfl⟩)
        fun _ => ⟨rfl, rfl⟩)
  obtain ⟨F, e⟩ := firm_some h
  have l := (h.extra F e).lengths
  have rm := h.room
  have v : (snoc F.bare (word c.plan.steps.val.length)).val = _ := snoc_val _ (by omega)
  have wv : (word c.plan.steps.val.length).val = _ := word_val (by omega)
  have e' : (bareOpen w U after c).2.plan.firm = some { F with bare := snoc F.bare (word c.plan.steps.val.length) } := congrArg (Option.map _) e
  refine ⟨firm_bare h (by omega) hw U after h1 h2, t, ⟨⟨by simp +contextual [IsBare, e, e', v, nats], fun p hp => ?_⟩,
    by simp +contextual [summed, e, e'], by simp [e, e']⟩, rfl⟩
  simp only [IsBare, e, e', Option.mem_def, Option.some.injEq, exists_eq_left', v, nats, List.map_append, List.mem_append, List.map_cons,
    List.map_nil, List.mem_singleton, wv] at hp ⊢
  refine hp.imp id fun o => ⟨o.ge, fun ok => ?_⟩
  obtain ⟨a, -, k⟩ := Full.told_appends (h0.need _) (Full.sends _ .Open (lone (some w)) U after)
  obtain ⟨k1, k2⟩ := (need_refused ..).1 (k.1 ok).1
  have k0 := ((need_refused ..).1 k1).2
  have st : step (bareOpen w U after c).2.plan c.plan.steps.val.length = _ := a.step_new 0
  have len : (bareOpen w U after c).2.plan.steps.val.length = _ := a.lengths.2.2.1
  refine ⟨k0.1, by rw [o, len]; simp, ?_⟩
  rw [o, st]
  exact ⟨rfl, (congrArg Node.ring (head_lone _ w)).trans k0.2, by simp [Full.toldStep, Full.sends, Full.sent], rfl, vec_nil,
    show c.plan.terms.f.val < card U by simpa [Build.Panel, lone] using k2.2.1, w, rfl⟩
theorem made_tieSum {side μ : Wire} {p : Place} (h1 : Held c side.val) (h2 : p.val < c.plan.steps.val.length) (h3 : Held c μ.val)
    (h4 : n + 1 ≤ m) : Made z m c (tieSum side p μ c).2 := by
  have k := firm_tieSum h (m := m) (μ := μ) (by omega) h1.lt h2 h4
  obtain ⟨F, e⟩ := firm_some h
  have l := (h.extra F e).lengths
  have ll := h.lengths
  have t : (word c.plan.ties.val.length).val = _ := word_val (by omega)
  have v (x) : (snoc F.summed x).val = F.summed.val ++ [x] := snoc_val _ (by omega)
  have vt (x) : (snoc c.plan.ties x).val = c.plan.ties.val ++ [x] := snoc_val _ (by omega)
  unfold tieSum at *
  dsimp only at *
  generalize hq : ((step c.plan p.val).kind = .Sum ∧ _) = q at *
  have h0 := h.need q
  have c1 : n + (Full.Call.first (.tie side)).cost (need c q) < 2 ^ 31 := by show n + 1 < _; omega
  have a := (turn_need (z := z) h q).trans (turn_call h0 (.first (.tie side)) h1 c1
    ⟨⟨rfl, rfl⟩, ⟨rfl, fun _ => rfl⟩, ⟨rfl, rfl⟩, vt _ ▸ List.prefix_append .., List.prefix_rfl⟩ nofun)
  refine ⟨k, a.trans (turn_onFirm (h0.call (.first (.tie side)) h1 c1) _ (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩),
    ⟨by simp +contextual [IsBare, onFirm, Build.tie, e], fun x hx => ?_, by simp [onFirm, Build.tie, e]⟩, rfl⟩
  simp only [summed, onFirm, Build.tie, Build.need_plan, e, Option.map_some, Option.elim_some, v, List.mem_append, List.mem_singleton] at hx ⊢
  refine hx.imp id fun o ok r => ?_
  obtain ⟨k1, k2, k3⟩ := (need_refused ..).1 ok
  obtain ⟨k0, y⟩ := (need_refused ..).1 k1
  obtain ⟨y1, y2, ⟨G, i, y3⟩, y4, y5, y6, y7, y8⟩ := hq ▸ y
  obtain ⟨g, -, u⟩ := r k0
  have sr : (step c.plan p.val).ring = .Residue := by
    obtain ⟨j, _, _, ep, -, x⟩ := g.stepOk h (mem_get h2)
    unfold StepOk at x
    rw [show step (Full.tuned c.plan _ _) j = step c.plan p.val from ep] at x
    have := x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [y1] at this
    exact this.1
  subst o
  refine ⟨by simp [t, vt], ⟨h2, y1, sr, rfl⟩, ⟨h3.lt, y4, congrArg (·.val) y6⟩,
    source_of h g u h3.1 y3 (by simp [show (node c.plan μ.val).ring = _ from y4]), y7, side.val, ?_, ⟨h1.lt, k2, congrArg (·.val) y5⟩, y2, k3, y8⟩
  simp [sides, t, vt, vec_val, nats]
omit hm in
theorem made_append (round bytes : Usize) (h1 : round.val ≤ n) (h2 : bytes.val ≤ n) : Made z n c (append round bytes c) := by
  obtain ⟨F, e⟩ := firm_some h
  refine ⟨firm_append h _ _ h1 h2, (turn_need h _).trans (turn_onFirm (h.need _) _ (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩),
    ⟨by simp +contextual [IsBare, append, onFirm, e], by simp +contextual [summed, append, onFirm, e], fun ok => ?_⟩, rfl⟩
  obtain ⟨-, y1, y2, -, y3⟩ := (need_refused ..).1 ok
  simpa [append, onFirm, e] using .inr ⟨y3 F e, y2, y1⟩
omit hm in
theorem made_tag (rule : U64) : Made z n c (tag rule c) := by
  have := h.small
  obtain ⟨g, t⟩ := tallies_tag h rule
  have fx : fixedOf (tag rule c).plan = fixedOf c.plan := fixed_onFirm (c := Full.tag rule c) fun _ => ⟨rfl, rfl, rfl⟩
  have q : Calm c (tag rule c) := ⟨⟨(congrArg (List.map _) t).trans (Full.map_mapIdx _ _ _ (by intros; rfl)), bits_onFirm (c := Full.tag rule c) fun _ => rfl⟩,
    ⟨rfl, fun _ => rfl⟩, ⟨rfl, rfl⟩, List.prefix_rfl, List.prefix_rfl⟩
  refine ⟨firm_tag h rule, turn_of (((Adds.refl h.under).tag rule (by omega)).same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl id)
    (((Marks.refl h.under).tag rule (by omega)).same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fx⟩ id) (fun _ g r _ => ?_) q
    fun v => (v.free (.tag rule) (by simp [Even.Wide]) nofun).same, edits_of (by unfold tag onFirm Full.tag; cases c.plan.firm <;> rfl), rfl⟩
  · have a := Full.keeps_tag h g r rule
    exact a.trans (Full.keeps_marks (h.tag rule) a.1 a.2.1 (d := tag rule c) rfl g.slot (Full.alike_all _) (Full.wires_all _)
      (fun y hy => .inl ⟨y, hy, _, _, rfl⟩) (fun _ => rfl) fx q.wires).1
theorem made_copy (ha : IsAudit c.plan → c.plan.run = true) {i : Usize} {t : Taken} (hx : (Call.copy P i t).Ok c)
    (h1 : (Call.copy P i t).cost c ≤ m) (h2 : n + (Call.copy P i t).adds c ≤ m) : let d := (importLine P i.val (c, t)).2
    Made z m c d.1 ∧ ((d.1.refused = false → Core d.1) → Copied P d.1 d.2) := by
  have k := firm_copy h (m := m) (by omega) hx h1 h2
  obtain ⟨hP, run, et, au, hi, st, cp⟩ := hx
  simp only [Call.cost, Call.adds] at h1 h2
  have := h.lengths
  obtain ⟨s, K, a, M, e⟩ := import_parts (P := P) i.val c t ⟨by simp only; omega, by simp only; omega⟩
  have hL := line_mem hi
  generalize line P i.val = L at *
  have rd := fun w hw => hP.read (w := w) hL hw
  have hS := fun w hw => And.intro (rd w hw).1 ((rd w hw).2 ▸ hP.small L hL)
  have f := a.firm h (m := m) (by omega) hP (by omega) fun x hx => ⟨(rd x hx).1, le_trans (List.single_le_sum (by simp) _
    (List.mem_map_of_mem (f := fun w => (node P w).count.val) hx)) (by omega)⟩
  obtain ⟨N, b, hN, rg⟩ := a.appends
  have fr := firm_ring (hP.rings.1.trans (by norm_num)) (hP.lines L hL).2.1
  have sm : s.1 = { c with plan.nodes := s.1.plan.nodes } := a.same.1
  have q0 : Quiet c s.1 := by rw [sm]; rfl
  have t0 : Turn z c s.1 := by
    refine turn_of (k := m) ?_
      (Full.marks_of b.nodes b.publics b.steps b.lines (by rw [sm]; exact Full.same8) h.under le_rfl (by simp) (by simp) b.refused)
      (fun _ g r _ => ⟨g.append b (fun w h1 h2 => ?_) (by simp) (fun _ _ _ => by have := b.lengths.2.2.1; simp at this; omega) (by simp)
        (g.regions.same b.wider rg) (by simp), r.plain h b (Full.newer_nil c) (by simp), fun u => u.plain g b (fun x hx => ?_) (by rw [rg])
          fun x hx => ?_⟩) q0.calm fun v => by rw [sm]; exact v.same
    · have u := f.under
      have p : c.plan.nodes.val <+: s.1.plan.nodes.val := b.nodes ▸ List.prefix_append ..
      rw [sm] at u p ⊢
      exact { Adds.refl h.under with under := u, lists := ⟨p, List.prefix_rfl, List.prefix_rfl, rfl⟩ }
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      obtain ⟨v, hv, y⟩ := hN _ (mem_get (i := j) (by have := b.lengths.1; omega))
      have o := hP.nodes v (rd v hv).1
      rw [← b.node_new] at y
      refine ⟨?_, by rw [y]; nofun, by rw [y]; nofun⟩
      unfold NodeOk; rw [y]
      exact ⟨o.1, o.2.1, o.2.2.1, b.wider.terms ▸ et ▸ o.2.2.2.1, trivial⟩
    · obtain ⟨_, -, rfl⟩ := hN x hx; nofun
    · obtain ⟨v, hv, rfl⟩ := hN x hx; exact (hS v hv).2
  have row (x : Program) (u) {U} (hx : Firm x m) (y : Appends c x N U [] []) (ex : x.plan.nodes = s.1.plan.nodes)
      (hu : (L.public = none → u = none) ∧ ∀ v ∈ u, Full.Answers x.plan K v) : Turn z x (addRow { K with «public» := u } x) := by
    have all := Full.addRow_appends hx { K with «public» := u }
    refine turn_of ((Adds.refl hx.under).addRow _ (by omega)) ((Marks.refl hx.under).addGiven _ (fun w hw => ?_) (by omega))
      (fun ok g r _ => ⟨g.addRow' _, r.append hx all (Full.newer_nil x) (fun l hl => List.mem_singleton.1 hl ▸ (copy_fits hP run hL st M
        (a.img h cp y ex (fun _ => g) hS) ok (y.wider.terms ▸ et) hu).mono (all.holds hx (Full.newer_nil x))) (by simp), fun u => u.addRow _⟩)
      ((Quiet.refl x).addRow _).calm fun v => v.addRow _
    obtain ⟨v, hv, o⟩ := forall₂_right M.wire (Option.mem_toList.2 hw)
    obtain ⟨l, a2, -, a3⟩ := a.wires
    have lt := a.lt (fun y hy => (cp.wires y hy).2.1.1) o
    refine ⟨ex ▸ lt, .inr ⟨?_, fun ⟨j, y⟩ => ?_, hx.mode⟩⟩
    · rw [node, ex]
      unfold Img at o
      refine (List.mem_append.1 (a2 ▸ o)).elim (fun o => ?_) fun o => congrArg Node.op (a3 (v, w) o).2.2.2
      exact (congrArg Node.op (b.node (cp.wires _ o).2.1.1)).trans (cp.wires _ o).2.2.2.2.2.1
    · rw [((hP.lines L hL).2.2.2.2 j (M.same.1 ▸ y)).1] at hv; cases hv
  have pubs : s.1.plan.publics = c.plan.publics := by rw [sm]
  rw [e] at k ⊢
  cases o : L.public <;> simp only [o] at k ⊢
  · have all := b.trans (Full.addRow_appends f { K with «public» := none })
    exact ⟨made_of k (t0.trans (row _ _ f b rfl ⟨fun _ => rfl, nofun⟩)) (q0.addRow _), fun g => ⟨a.img h cp all rfl g hS, fun y hy => by
      have := cp.publics y (a.same.2 ▸ hy)
      exact ⟨this.1, pubs ▸ this.2.1, (all.wider.shown this.2.1).trans this.2.2⟩⟩⟩
  · rename_i u
    have f' := f.addShown' (by rw [pubs]; omega) L.ring (count := L.count) (ready := 0#usize) true ⟨by omega, Nat.zero_le _⟩
    obtain ⟨b', v⟩ := Full.addShown_appends f L.ring L.count 0#usize true
    have sh : shown (addShown L.ring L.count 0#usize true s.1).2.plan (addShown L.ring L.count 0#usize true s.1).1.val = _ := v ▸ b'.shown_new 0
    have lt : (addShown L.ring L.count 0#usize true s.1).1.val < (addShown L.ring L.count 0#usize true s.1).2.plan.publics.val.length := by
      rw [v, b'.lengths.2.1]; simp
    have t1 : Turn z s.1 (addShown L.ring L.count 0#usize true s.1).2 := turn_of ((Adds.refl f.under).addShown _ _ _ _ (by omega))
      ((Marks.refl f.under).addShown _ _ _ _ (by omega)) (fun _ g r _ => Full.keeps_shown f g r fr ..) ((Quiet.refl _).addShown ..).calm
      fun v => v.addShown ..
    have y := b.trans b'
    rw [List.append_nil] at y
    have all := y.trans (Full.addRow_appends f' { K with «public» := some (addShown L.ring L.count 0#usize true s.1).1 })
    refine ⟨made_of k ((t0.trans t1).trans (row _ _ f' y rfl ⟨fun x => (nomatch o.symm.trans x), ?_⟩)) ((q0.addShown ..).addRow _), fun g =>
      ⟨a.img h cp all rfl g hS, fun x hx => ?_⟩⟩
    · rintro _ ⟨⟩
      unfold Full.Answers
      rw [sh]
      exact ⟨⟨lt, M.same.1.symm, congrArg (·.val) M.same.2.1.symm⟩, .inr ⟨rfl, y.wider.run.trans (ha au), rfl, rfl⟩⟩
    · rw [snoc_val _ (by rw [a.same.2]; simp only; omega), a.same.2] at hx
      rcases List.mem_append.1 hx with hx | hx
      · have := cp.publics x hx
        exact ⟨this.1, this.2.1.trans_le all.wider.publics.length_le, (all.wider.shown this.2.1).trans this.2.2⟩
      · obtain rfl := List.mem_singleton.1 hx
        have r := (hP.lines L hL).1.2.2.2
        split at r
        · obtain ⟨r1, r2, r3⟩ := r.2.2.2.2 u o
          exact ⟨r1, lt, sh.trans (by rw [← r2, ← UScalar.eq_of_val_eq r3]; rfl)⟩
        · cases o.symm.trans r.2.2.2.2.1

end Refine.SeedEngineFirm.Builder
