import ExactSeeds.Proof.ReduceTrueGo
import ExactSeeds.Proof.ReduceTrueLow
/-! # The true values, with each draw kept in a cell -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open scoped ENNReal
variable {X : Ctx} {L : Ledger X} {h : Held X.ρ} {y : Nonces} {T : Tab (Cell.V (X := X))}
  {b : ℕ} {r : BatchReq X.Γ.N} {z : X.ρ.Z} {n : ℕ → Vec 6 ℤ} {k : ℕ → Vec 3 ℤ} {f : ℕ → Vec 2 ℤ} {g : ℕ → Gate}

/-- A new batch leaves the wires of earlier attempts as they are. -/
theorem go_old (w : L.Wf) (s : Stored L h y T) (nb : L.batch b = none) (made ζ ω) {a : Name} (t : L.Att a) :
    (heldB (heldA h b r n k f g) b made ζ ω).nonce a = h.nonce a ∧ (heldB (heldA h b r n k f g) b made ζ ω).slots a = h.slots a := by
  have p : (heldB (heldA h b r n k f g) b made ζ ω).parts a = h.parts a := if_neg (t.ne nb)
  have c1 : (h.parts a).1.1 ≠ b := s.parts t ▸ (w.kept a t).1.ne nb
  have c2 : (h.parts a).2.1 ≠ b := s.parts t ▸ (w.fresh a t).1.ne nb
  constructor
  · rw [Held.nonce, p]
    exact congrArg₂ join (if_neg c1) (if_neg c2)
  · funext P
    cases P <;> simp only [Held.slots, p]
    exacts [congrFun (if_neg (t.ne nb)) _, congrFun (if_neg c1) _, congrFun (if_neg c2) _]
theorem go_rel (w : L.Wf) (s : Stored L h y T) (e : Echoes L h) (al : L.Allowed (.go b r z n)) {T' : Tab (Cell.V (X := X))}
    (x : Extends {c | c.home = b} T T') (d : DrawnIn T' b r k f g) {ω ζ}
    (hω : T' (.coins b z (madeA (heldA h b r n k f g) b r k f g)) = some ω) (hζ : MaskedIn T' b r ζ) :
    TrueRel (L.record (.go b r z n) ()) (heldB (heldA h b r n k f g) b (madeA (heldA h b r n k f g) b r k f g) ζ ω, ())
      (withBatch y b fun i : Fin r.attempts.length => (heldA h b r n k f g).nonce (b, i), T') := by
  have old := @go_old X L h y T b r n k f g w s al.1 (madeA (heldA h b r n k f g) b r k f g) ζ ω
  refine ⟨⟨fun b' r' z' n' q => ?_, fun a t => ?_, fun c q => ?_⟩, ?_⟩
  · by_cases c : b' = b
    · subst c
      cases (Ledger.go_batch_self L).symm.trans q
      exact ⟨_, ζ, ω, update_self .., d, hω, hζ, fun _ => if_pos rfl, fun _ => if_pos rfl, fun _ p => congrFun (if_pos rfl) p,
        fun _ => if_pos rfl, rfl, fun _ => if_pos rfl⟩
    · rw [Ledger.go_batch_ne L c] at q
      obtain ⟨made, ζ', ω', l⟩ := s.laid b' r' z' n' q
      refine ⟨made, ζ', ω', (update_of_ne c ..).trans l.spoils, l.drawn.within x.1, x.1 _ _ l.coins, l.masked.within x.1,
        fun i => (if_neg c).trans (l.kept i), fun i => (if_neg c).trans (l.fresh i),
        fun i p => (congrFun (if_neg c) p).trans (l.gate i p), fun i => (if_neg c).trans (l.parts i), l.nonces.trans ?_,
        fun i => (if_neg c).trans (l.slot i)⟩
      funext i
      split_ifs with o
      · exact (old (a := (b', i)) ⟨r', Ledger.req_eq_some.2 ⟨z', n', q⟩, o⟩).1.symm
      · rfl
  · rcases (Ledger.go_att L).1 t with c | ⟨c, t⟩
    · obtain ⟨_, i⟩ := a
      obtain ⟨rfl, c⟩ : _ = b ∧ i < r.attempts.length := c
      exact dif_pos ⟨rfl, c⟩
    · exact ((dif_neg fun o => c o.1).trans (s.nonce a t)).trans (old t).1.symm
  · have c' : c.home ≠ b := fun o => by rw [o, Ledger.go_batch_self] at q; cases q
    rw [Ledger.go_batch_ne L c'] at q
    exact (x.2 c c').trans (s.empty c q)
  · exact (e.held w (fun a t => old t) fun x m => if_neg (m.ne al.1)).grow w (al.le _) (fun _ _ _ => .inl)
      (fun _ _ _ _ _ => .inl) (fun _ _ _ _ _ _ => .inl) (fun _ _ _ => .inl) (fun _ _ _ => .inl) fun _ _ => .inl
theorem true_go (w : L.Wf) (s : Stored L h y T) (e : Echoes L h) (al : L.Allowed (.go b r z n)) :
    Coupled (fun q q' => q.1 = q'.1 ∧ TrueRel (L.record (.go b r z n) q.1) q.2 q'.2) 1 0
      (opOf X.truth noHost (.go b r z n) L (h, ())) (taped Cell.law ahead (.go b r z n) L (y, T)) := by
  have em (c : Cell X) (o : c.home = b) : T c = none := s.empty c (o ▸ al.1)
  refine Coupled.map ?_
  simp only [rawOp, truth_go, map_bind, map_pure, ahead]
  refine (lays_kept b r.kept).step (by rintro _ ⟨i, rfl⟩; exact em _ rfl) fun k T1 x1 p1 => ?_
  refine (lays_fresh b r.fresh).step (by rintro _ ⟨i, rfl⟩; exact (x1.2 _ (by simp)).trans (em _ rfl)) fun f T2 x2 p2 => ?_
  refine (lays_gates b r.gates).step
    (by rintro _ ⟨i, p, rfl⟩; exact (x2.2 _ (by simp)).trans ((x1.2 _ (by simp)).trans (em _ rfl))) fun g T3 x3 p3 => ?_
  have x13 := (x1.join x2).join x3
  have d : DrawnIn T3 b r k f g := by
    refine ⟨fun i => ?_, fun i => ?_, p3⟩
    · have := p1 i; split_ifs at this ⊢; exacts [x3.1 _ _ (x2.1 _ _ this), this]
    · have := p2 i; split_ifs at this ⊢; exacts [x3.1 _ _ this, this]
  rw [Gives.stepT (p := lazily (.go b r z n) L y) ((go_nonces w s al x13.1 d).map fun y' => ((), y')),
    Gives.stepT (d.gives (h := heldA h b r n k f g) (fun _ => if_pos rfl) (fun _ => if_pos rfl) (fun _ => if_pos rfl)
      fun i o => dif_pos ⟨rfl, o⟩)]
  refine (Lays.call (ν := Cell.law) (Cell.coins b z _)).step
    (by rintro _ rfl; exact (x13.2 _ (by simp)).trans (em _ rfl)) fun ω T4 x4 p4 => ?_
  refine (lays_masks b r).step
    (by rintro _ ⟨x, P, j, rfl, o⟩; exact ((x13.join x4).2 _ (by simp)).trans (em _ o)) fun ζ T5 x5 p5 => ?_
  refine Coupled.pure ⟨trivial, go_rel w s e al (((x13.join x4).join x5).wider ?_) (d.within (x4.join x5).1) (x5.1 _ _ p4) p5⟩
  rintro _ ((((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, p, rfl⟩) | rfl) | ⟨x, P, j, rfl, o⟩)
  exacts [rfl, rfl, rfl, rfl, o]
/-- Each admitted call keeps the relation, with one answer on both sides. -/
theorem true_call (x : VCall X) (L : Ledger X) (s : Held X.ρ × Unit) (t : Nonces × Tab (Cell.V (X := X))) (w : L.Wf)
    (al : L.Allowed x) (e : TrueRel L s t) : Coupled (fun q q' => q.1 = q'.1 ∧ TrueRel (L.record x q.1) q.2 q'.2) 1 0
      (opOf X.truth noHost x L s) (taped Cell.law ahead x L t) := by
  cases x
  exacts [true_go w e.1 e.2 al, true_spoil w e.1 e.2 al, true_settle w e.1 e.2 al, true_shift w e.1 e.2 al,
    true_mark w e.1 e.2 al, true_low w e.1 e.2 al, true_release w e.1 e.2 al]
theorem true_start (X : Ctx) : TrueRel (Ledger.empty X) (Held.empty X.ρ, ()) (0, fun _ => none) :=
  ⟨⟨fun _ _ _ _ q => (nomatch q), fun _ t => (t.batch rfl).elim, fun _ _ => rfl⟩,
    ⟨fun _ _ _ q => (nomatch q), fun _ _ _ _ _ q => (nomatch q), fun _ _ _ _ _ _ q => (nomatch q),
      fun _ _ _ _ _ _ q => (nomatch q), fun _ _ _ _ _ _ q => (nomatch q), fun _ _ _ _ q => (nomatch q)⟩⟩
theorem toTape_of (hK : Orderly) : ToTape := fun X => under_of_coupled hK TrueRel (true_start X) true_call
theorem trueStable_of (_ : Orderly) : TrueStable := fun X => by
  refine ⟨fun L s => ∃ t, TrueRel L s t, ⟨fun x L s w al ⟨t, e⟩ q hq => ?_, fun L s a m v _ ⟨_, e⟩ q => e.2.top a m v q,
    fun L s a side c δ v _ ⟨_, e⟩ q => ?_, fun L s a side v c u φ _ ⟨_, e⟩ q => ?_, fun L s a g v c P w ⟨_, e⟩ al q hq p V o => ?_,
    fun L s a g m v V mm _ ⟨_, e⟩ => e.2.band a g m v V mm, fun L s a m v z _ ⟨_, e⟩ q1 q2 => ?_⟩, _, true_start X⟩
  · obtain ⟨q', -, o⟩ := coupled_left (true_call x L s t w al e) q hq
    exact ⟨_, o⟩
  · rw [← e.2.shift a side c δ v q]; rfl
  · rw [← e.2.mark a side v c u φ q]; rfl
  · obtain ⟨⟨m, k, hc⟩, -, -, -, -, same, -⟩ := al
    obtain ⟨g', lg⟩ := Option.ne_none_iff_exists'.1 (w.shown a p (by rw [o]; exact Option.some_ne_none _))
    have : q = ((lowOf s.1 a g v c, s.1), s.2) := (PMF.mem_support_pure_iff _ _).1 hq
    rw [this, hc]
    exact e.2.low a g m v p V k (same g' lg ▸ lg) o
  · rw [← e.2.release a m v z q1 q2]; rfl
end ExactSeeds.Proof.Reduce
