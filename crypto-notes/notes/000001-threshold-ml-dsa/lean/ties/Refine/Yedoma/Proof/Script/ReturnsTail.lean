import Refine.Yedoma.Proof.Script.ReturnsMark
/-! # Checks and the opening in pieces return -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Rust yedoma Function
open _root_.seed_engine.program (Wire Public Ring Check)
open Script
variable [X : Engine] {E : Sight} {s s' : Script} {n n' : Net} {st : Stage} {R : Marks} {y : Replies}
attribute [-simp] List.getElem!_eq_getElem?_getD

/-- The Verdict of the last check is still to be answered. -/
def Waits (s : Script) (n : Net) : Prop := ∃ c ∈ s.check, ∃ v ∈ n.check c, s.done < v
theorem checks_runs (B : Begins E) (h : Inv s n st R) {k} (hk : 1 ≤ k ∧ k ≤ 3) (hc : n.calls + 19 < 2 ^ 16) :
    Runs E s n (checks k) fun _ s' n' => Inv s' n' st R ∧ Grown 19 n n' ∧ s'.check ≠ s.check ∧ (Waits s' n' ∨ n'.refused) ∧
      ∃ q c, s' = { s with program := q, check := some c } := by
  have := h.sizes
  have lt := late_of h.toBasis
  unfold Script.checks
  refine Runs.get (Runs.need hk ((Runs.on (B.named n s.current (2 + k) (by unfold lanes; omega) (by omega)) (room_of (by omega))).bind ?_))
  rintro _ _ _ ⟨⟨q1, rfl⟩, rfl⟩
  refine (Runs.many 17 (B.check n.tick s.done h.net.1.1 (by omega)) (by simp [Net.tick]; omega) (by have := h.valid.2.2; omega)
    (by rintro _ _ ⟨_, -, -, rfl⟩; exact le_rfl)).bind ?_
  rintro c _ _ ⟨⟨q2, rfl⟩, v, h0, h1, rfl⟩
  set n2 : Net := { n.tick with calls := n.tick.calls + 17, check := update n.tick.check c (some v), refused := n.tick.refused ∨ v ≤ s.done }
  have g : Grown 18 n n2 := ⟨⟨rfl, rfl, rfl⟩, id, id, id, fun e => keep_update h0 e, by simp [n2, Net.tick]; omega, .inl, rfl, rfl, .refl _⟩
  have hv : n2.check c = some v := by simp [n2]
  have l : n.tick.last ≤ s.done + 1 := h.net.2.2.1
  have i := (h.grown (q := q2) g l).1
  have i2 : Inv { s with program := q2, check := some c } n2 st R :=
    ⟨⟨i.valid, i.sizes, i.spend, ⟨i.net.1, i.net.2.1, l, by rintro _ ⟨⟩; exact ⟨v, hv, by show v ≤ s.done + 65; omega⟩⟩, i.wants, i.tries⟩,
      i.ball, i.fair, i.laid⟩
  refine Runs.bind (P := fun _ t m => t = { s with program := q2, check := some c } ∧ m = n2) (Runs.modify rfl ⟨rfl, rfl⟩) ?_
  rintro _ _ _ ⟨rfl, rfl⟩
  refine (Runs.on (B.plain n2 true _).2.2 (room_of (by have := g.calls; omega))).mono ?_
  rintro _ _ _ ⟨⟨q3, rfl⟩, rfl⟩
  refine ⟨(i2.grown (grown_tick n2) l).1, g.trans (grown_tick n2), fun e => ?_, (Nat.lt_or_ge s.done v).imp (fun l => ⟨c, rfl, v, hv, l⟩) .inr, q3, c, rfl⟩
  obtain ⟨x, hx, _⟩ := h.net.2.2.2 c e.symm
  cases (show n.check c = none from h0).symm.trans hx

theorem begin_runs (B : Begins E) (h : Inv s n st R) (hs : st ≠ .low ∧ st ≠ .release) (hc : n.calls + 19 < 2 ^ 16) :
    Runs E s n begin fun b s' n' => (b = false ∧ s' = s ∧ n' = n) ∨ (b = true ∧ Inv s' n' st R ∧ Grown 19 n n' ∧ s'.check ≠ s.check ∧ (Waits s' n' ∨ n'.refused) ∧
      s.tries[s'.current]!.alive ∧ ∃ q c a, s' = { s with program := q, check := some c, current := a, begun := s.begun + 1 }) := by
  unfold Script.begin
  refine Runs.get ?_
  cases e : s.living 0 with
  | nil => exact Runs.pure (.inl ⟨rfl, rfl, rfl⟩)
  | cons x l =>
    obtain ⟨ha, hl, _⟩ := ((living_spec (s := s) (k := 0) (by omega)).2.2 x.1 x.2).1 (by simp [e])
    refine Runs.ite (fun _ => Runs.pure (.inl ⟨rfl, rfl, rfl⟩)) fun c => ?_
    have z := h.sizes
    have i : Inv { s with current := x.1, begun := s.begun + 1 } n st R :=
      ⟨⟨h.valid, ⟨z.1, z.2.1, z.2.2.1, z.2.2.2.1, by show s.begun + 1 ≤ s.gates; omega, ha⟩, ⟨by simp, h.spend.2⟩, h.net, h.wants, h.tries⟩,
        h.ball, fun w m => (h.fair w m).keep ⟨by simp, rfl, by simp⟩ ⟨rfl, by simp, rfl⟩ (.inr hs) fun _ _ => id, h.laid⟩
    refine Runs.need (by unfold lanes; omega) (Runs.bind (P := fun _ t m => t = { s with current := x.1, begun := s.begun + 1 } ∧ m = n)
      (Runs.set rfl ⟨rfl, rfl⟩) ?_)
    rintro _ _ _ ⟨rfl, rfl⟩
    refine (checks_runs B i (by omega) hc).bind ?_
    rintro _ _ n2 ⟨i2, g, ne, w, q, c, rfl⟩
    exact Runs.pure (.inr ⟨rfl, i2, g, ne, w, hl, q, c, _, rfl⟩)

theorem Runs.due {β} {f : Option ℕ → Grows β} {Q} (B : Begins E) (h : Basis s n) (k : Runs E s n (f (s.check.bind n.check)) Q) :
    Runs E s n (due >>= f) Q := fun e => by
  refine Runs.read (E := E) (n := n) ?_ k e
  simp only [Script.due, run_bind]
  refine ⟨s, s, rfl, ?_⟩
  cases hc : s.check with
  | none => rfl
  | some c =>
    obtain ⟨v, hv, le⟩ := h.net.2.2.2 c hc
    obtain ⟨_, hx, rfl⟩ := B.verdict _ _ _ _ _ e.choose_spec.2 hv (by have := h.valid.2.2; unfold late; omega)
    show (Script.on (Build.verdict c) >>= fun x => Pure.pure (some x)) s = some (n.check c, s)
    exact run_bind.2 ⟨_, s, by simp only [Script.on, hx]; rfl, by rw [show n.check c = _ from hv]; rfl⟩

omit X in
theorem cut_steps {total i t : ℕ} (h : i < t) : cut total i t ≤ cut total (i + 1) t ∧ cut total (i + 1) t ≤ total := by
  have a : total * i / t ≤ total * (i + 1) / t := Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
  have b : total * (i + 1) / t ≤ total := Nat.div_le_of_le_mul (by rw [Nat.mul_comm t]; exact Nat.mul_le_mul_left _ h)
  unfold cut
  rw [if_neg h.ne]
  split <;> omega
omit X in
theorem slots_spec {x : Facts} {p : Profile} (h : x.Fits p) (hp : 0 < p.slots) : x.slots ≠ [] ∧ x.slots.length ≤ 3 ∧ ∀ r ∈ x.slots, r < p.slots := by
  refine ⟨List.ne_nil_of_mem (a := 0) (by simp [Facts.slots]), ?_, fun r m => ?_⟩
  · refine (List.Nodup.subperm (l₂ := [0, x.long.1, x.long.2]) (List.nodup_range.filter _) fun r m => ?_).length_le
    simpa using (List.mem_filter.1 m).2
  · have := (List.mem_filter.1 m).2
    have := h.2.2.2.2
    simp at *; omega

/-- What a party gives for a piece. -/
def wanted (st : Stage) (a r first c : ℕ) : Want := match st with
  | .low => .low a r first c | .band => .band first c | _ => .release a r first c
theorem wanted_keep {a r f c} (h : (wanted st a r f c).Fair { s with stage := st }) (al : Akin s s')
    (e : s'.begun = s.begun ∧ s'.count = s.count ∧ s'.current = s.current) : (wanted st a r f c).Fair { s' with stage := st } := by
  cases st <;> simp only [wanted, Want.Fair, al.len, al.fixed.1, (al.tries _).2.2.1, (al.tries _).2.2.2.2, e.1, e.2.1, e.2.2] at h ⊢ <;> exact h
theorem opens_runs (B : Begins E) (h : Inv s n st R) {total} (ht : 0 < total ∧ total ≤ 1536) (hc : n.calls + 260 < 2 ^ 16)
    (fair : ∀ r < s.p.slots, ∀ first c, first + c ≤ total → (wanted st s.current r first c).Fair { s with stage := st }) :
    Runs E s n (opens st total) fun _ s' n' => Inv s' n' st R ∧ Frame { s with pieces := s'.pieces, stage := st } s' ∧ Grown 260 n n' ∧
      s'.Cut n' total ∧ s'.wants ≠ [] ∧ (n.sealing → ∀ u ∈ s'.pieces, (u, s.done + 1) ∈ n'.forced) := by
  have z := h.sizes
  have hs := h.slots
  have lt := late_of h.toBasis
  have t31 : 0 < s.p.t ∧ s.p.t ≤ 31 := by have := h.valid.1.sizes; omega
  have key : ∀ slots : List ℕ, slots ≠ [] ∧ slots.length ≤ 3 ∧ (∀ r ∈ slots, r < s.p.slots) → Runs E s n (do
      need (total < lanes)
      Script.on (Build.named s.current 6)
      modify ({ · with pieces := [] })
      (List.range s.p.t).forM fun i => do
        let first := cut total i s.p.t
        let c := cut total (i + 1) s.p.t - first
        let parts ← List.foldlM (init := []) (fun out r => do
          Script.on (Build.turnTo r)
          if c = 0 then pure out else (out ++ [·]) <$> want .Residue c (wanted st s.current r first c)) slots
        Script.on (Build.turnTo 0)
        if parts ≠ [] then do
          let senders := panel s.online i (s.p.f + 1)
          let u ← Script.on (if parts.length = 1 then Build.open [] parts.head? senders s.done else Build.openParts parts senders s.done)
          modify fun s : Script => { s with pieces := s.pieces ++ [u] }
      Script.on (Build.tag 0#u64)
      modify ({ · with stage := st }) : Grows Unit) fun _ s' n' => Inv s' n' st R ∧ Frame { s with pieces := s'.pieces, stage := st } s' ∧
        Grown 260 n n' ∧ s'.Cut n' total ∧ s'.wants ≠ [] ∧ (n.sealing → ∀ u ∈ s'.pieces, (u, s.done + 1) ∈ n'.forced) := by
    rintro slots ⟨s0, s3, sl⟩
    have repiece : ∀ {t : Script} {m} l, Inv t m st R → Inv { t with pieces := l } m st R := fun l i =>
      ⟨⟨i.valid, i.sizes, i.spend, i.net, i.wants, i.tries⟩, i.ball, i.fair, i.laid⟩
    refine Runs.need (by unfold lanes; omega) ((h.tick (by omega) (B.named n _ 6 (by unfold lanes; omega) (by omega))).bind ?_)
    rintro _ s1 n1 ⟨a1, _⟩
    refine Runs.bind (P := fun _ t m => t = { s1 with pieces := [] } ∧ m = n1) (Runs.modify rfl ⟨rfl, rfl⟩) ?_
    rintro _ _ _ ⟨rfl, rfl⟩
    refine (Runs.forM (fun i t m => Inv t m st R ∧ Frame { s with pieces := t.pieces } t ∧ Grown (1 + 8 * i) n m ∧ t.pieces.length ≤ i ∧
      ((0 < cut total i s.p.t → t.wants ≠ []) ∧ (n.sealing → ∀ u ∈ t.pieces, (u, s.done + 1) ∈ m.forced)) ∧ ∃ l : List ℕ, List.Forall₂ (Stands m · .Residue · (s.done + 1)) t.pieces l ∧ l.sum = cut total i s.p.t)
      ⟨repiece [] a1.1, ⟨⟨a1.2.1.1.1, a1.2.1.1.2, a1.2.1.1.3⟩, a1.2.1.2, by have := a1.2.1.3; simp_all, a1.2.1.4⟩, a1.2.2, by simp,
        ⟨by simp [cut, t31.1.ne], by simp⟩, [], .nil, by simp [cut, t31.1.ne]⟩ ?_).bind ?_
    · rintro i hi t m ⟨i1, f1, g1, p1, ⟨w1, fo⟩, l, l1, l2⟩
      simp only [List.length_range, List.getElem_range] at hi ⊢
      obtain ⟨m1, m2⟩ := cut_steps (total := total) hi
      have c1 := g1.calls
      generalize hc' : cut total (i + 1) s.p.t - cut total i s.p.t = c
      refine (Runs.foldlM (fun j out u k => After (2 * j) t m st R u k ∧ out.length = (if c = 0 then 0 else j) ∧ (out ≠ [] → u.wants ≠ []) ∧
        ∀ w ∈ out, k.node w = some ⟨.Residue, c, s.done, .given, .free, 0#u32, false⟩) ⟨i1.after, by simp, by simp, by simp⟩ ?_).bind ?_
      · rintro j hj out u k ⟨a2, o1, o2, o3⟩
        have c2 := a2.2.2.calls
        have fr := f1.trans a2.2.1
        have hr := sl _ (List.getElem_mem hj)
        refine (a2.1.tick (by omega) (B.turnTo k _ (by rw [a2.1.net.2.1, fr.fixed.1]; exact hr))).bind ?_
        rintro _ u3 k3 ⟨a3, _⟩
        have c3 := a3.2.2.calls
        have fr := fr.trans a3.2.1
        refine Runs.ite (fun e => Runs.pure ⟨(a2.trans a3).mono (by omega), by simp [o1, e], a3.2.1.wants ∘ o2, fun w x => a3.2.2.node (o3 w x)⟩) fun e => ?_
        rw [← bind_pure_comp]
        refine (a3.1.want B (by omega) (what := wanted st s.current slots[j] (cut total i s.p.t) c) (ring := .Residue) (c := c)
          (by cases st <;> exact ⟨rfl, rfl⟩) (by unfold lanes; omega) (wanted_keep (fair _ hr _ c (by omega)) ⟨fr.1.1, fr.1.2, fr.1.3⟩
            ⟨fr.rest.2.2.2.1, fr.rest.2.2.2.2.2.2.2.1, fr.rest.2.2.1⟩)).bind ?_
        rintro w u4 k4 ⟨a4, _, hw, w4⟩
        refine Runs.pure ⟨((a2.trans a3).trans a4).mono (by omega), by simp [o1, e], fun _ => w4, fun x hx => ?_⟩
        rcases List.mem_append.1 hx with hx | hx
        · exact a4.2.2.node (a3.2.2.node (o3 x hx))
        · rw [List.mem_singleton.1 hx, hw, fr.fixed.2.2.2.2.2]
      · rintro parts u k ⟨a2, o1, o2, o3⟩
        have c2 := a2.2.2.calls
        refine (a2.1.tick (by omega) (B.turnTo k 0 (by rw [a2.1.net.2.1, (f1.trans a2.2.1).fixed.1]; exact hs.1))).bind ?_
        rintro _ u3 k3 ⟨a3, _⟩
        have c3 := a3.2.2.calls
        have a3' := a2.trans a3
        have fr := f1.trans a3'.2.1
        have pc : u3.pieces = t.pieces := a3'.2.1.rest.2.2.2.2.1
        have l1' := l1.imp fun _ _ x => a3'.2.2.stands x le_rfl
        have ls : 0 < slots.length := List.length_pos_iff.2 s0
        refine Runs.ite (fun e => ?_) fun e => Runs.pure ?_
        · have o3 := fun w x => a3.2.2.node (o3 w x)
          obtain ⟨w, rest, rfl⟩ := List.exists_cons_of_ne_nil e
          have hw := o3 w (.head _)
          have rd : k3.ready (w :: rest) ≤ s.done := Net.ready_le.2 fun x m z e => by cases Option.mem_unique e (o3 x m); rfl
          have dn : u3.done = s.done := fr.fixed.2.2.2.2.2
          have law : E.Makes k3 (if (w :: rest).length = 1 then (k3.kept [] (some w)).price 1 else (w :: rest).length + 2 * k3.count w + s.done) (if (w :: rest).length = 1 then Build.open [] (w :: rest).head? (panel s.online i (s.p.f + 1)) s.done
              else Build.openParts (w :: rest) (panel s.online i (s.p.f + 1)) s.done) fun v k4 =>
              Grown 1 k3 k4 ∧ k4.last ≤ s.done + 1 ∧ (Stands k4 v .Residue c (s.done + 1) ∧ (k3.sealing → (v, s.done + 1) ∈ k4.forced)) ∧ k3.calls + 1 ≤ k4.calls := by
            have last := a3.1.net.2.2.1
            split <;> intro p z e c
            · obtain ⟨v, p', k4, h1, h2, h3⟩ := B.open k3 [] (some w) _ s.done ⟨by simp [Net.wires], by simp, by
                simpa [Net.wires] using Net.has_of hw⟩ (by omega) p z e c
              obtain ⟨g, la, sh⟩ := grown_shows h3
              have r1 : k3.ready [w] ≤ s.done := Net.ready_le.2 (by simp [hw])
              simp only [Net.kept, Net.wires, List.flatMap_nil, Option.toList_some, List.nil_append, List.head!_cons] at la sh
              exact ⟨v, p', k4, h1, h2, g, by omega, ⟨⟨_, sh, Net.ring_of hw, Net.count_of hw, rfl, by simp only; omega⟩,
                fun o => by rw [h3.2]; simp [Net.sends, o, Net.kept, Net.wires, r1]⟩, h3.2 ▸ le_rfl⟩
            · obtain ⟨v, p', k4, h1, h2, h3⟩ := B.openParts k3 (w :: rest) _ s.done (by simp) (by rw [o1]; unfold lanes; split <;> omega)
                (fun x m => Net.has_of (o3 x m)) (by omega) p z e c
              obtain ⟨g, la, sh⟩ := grown_shows h3
              exact ⟨v, p', k4, h1, h2, g, by omega, ⟨⟨_, sh, Net.ring_of hw, Net.count_of hw, rfl, by simp only; omega⟩,
                fun o => by rw [h3.2]; simp [Net.sends, o, rd]⟩, h3.2 ▸ le_rfl⟩
          refine (Runs.on law (room_of (by omega)) (by
            have := h.valid.2.2
            have : (w :: rest).length ≤ 3 := by rw [o1]; split <;> omega
            have e : (k3.kept [] (some w)).price 1 = 3 * c + 2 := by simp [Node.price, span, Net.kept, Net.wires, Net.count, Net.ring, hw]; omega
            rw [e, Net.count_of hw]
            have cb : c ≤ 1536 := by omega
            have y : (if (w :: rest).length = 1 then 3 * c + 2 else (w :: rest).length + 2 * c + s.done) ≤ 8192 := by split <;> omega
            exact (Nat.add_le_add_left y _).trans (by decide)) fun _ _ e => e.2.2.2).bind ?_
          rintro v _ k4 ⟨⟨q, rfl⟩, g4, l4, ⟨sv, fv⟩, -⟩
          have a4 := a3.1.grown (q := q) g4 (dn ▸ l4)
          refine Runs.modify rfl ⟨repiece _ a4.1, ⟨⟨fr.1.1, fr.1.2, fr.1.3⟩, fr.2, by have := fr.3; simp_all, fr.4⟩,
            ((g1.trans a3'.2.2).trans g4).mono (by omega), by simp [pc]; omega, ⟨fun _ => a3.2.1.wants (o2 e), fun o x m =>
              (List.mem_append.1 m).elim (fun m => g4.seals.2.2 (a3'.2.2.seals.2.2 (fo o x (pc ▸ m))))
                fun m => List.mem_singleton.1 m ▸ fv ((g1.trans a3'.2.2).seals.2.1 ▸ o)⟩, l ++ [c], ?_, by simp [l2]; omega⟩
          exact List.rel_append (pc ▸ l1'.imp fun _ _ x => g4.stands x le_rfl) (.cons sv .nil)
        · have c0 : c = 0 := by
            by_contra c0
            rw [not_not.1 e, if_neg c0] at o1
            exact ls.ne o1
          exact ⟨a3.1, ⟨⟨fr.1.1, fr.1.2, fr.1.3⟩, fr.2, by have := fr.3; simp_all, fr.4⟩, (g1.trans a3'.2.2).mono (by omega), by rw [pc]; omega,
            ⟨fun (x : 0 < cut total (i + 1) s.p.t) => a3'.2.1.wants (w1 (by subst c0; omega)), fun o x m => a3'.2.2.seals.2.2 (fo o x (pc ▸ m))⟩, l, pc ▸ l1', by subst c0; omega⟩
    · rintro _ t m ⟨i1, f1, g1, p1, ⟨w1, fo⟩, l, l1, l2⟩
      simp only [List.length_range, cut, if_true] at g1 p1 w1 l2
      have c1 := g1.calls
      refine (i1.tick (by omega) (B.plain m true _).2.2).bind ?_
      rintro _ u k ⟨a2, _⟩
      have fr := f1.trans a2.2.1
      have pc : u.pieces = t.pieces := a2.2.1.rest.2.2.2.2.1
      have i := a2.1
      refine Runs.modify rfl ⟨⟨⟨i.valid, i.sizes, i.spend, i.net, i.wants, i.tries⟩, i.ball, i.fair, i.laid⟩,
        ⟨⟨fr.1.1, fr.1.2, fr.1.3⟩, fr.2, by have := fr.3; simp_all, fr.4⟩, (g1.trans a2.2.2).mono (by omega),
        ⟨by show u.pieces.length ≤ 31; rw [pc]; omega, l, ?_, l2⟩, a2.2.1.wants (w1 ht.1), fun o x m => a2.2.2.seals.2.2 (fo o x (pc ▸ m))⟩
      show List.Forall₂ (fun v c => Stands k v .Residue c (u.done + 1)) u.pieces l
      rw [pc, show u.done = s.done from fr.fixed.2.2.2.2.2]
      exact l1.imp fun _ _ x => a2.2.2.stands x le_rfl
  unfold Script.opens
  refine Runs.get (Runs.ite (fun _ => key [0] ⟨by simp, by simp, by simp; omega⟩) fun _ => ?_)
  rw [← bind_pure_comp, bind_assoc]
  exact Runs.attempt z.2.2.2.2.2 (key _ (slots_spec (h.tries _ z.2.2.2.2.2).1 hs.1))

end Refine.Yedoma.Sign
