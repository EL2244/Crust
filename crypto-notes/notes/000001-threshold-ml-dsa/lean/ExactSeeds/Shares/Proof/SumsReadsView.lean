import ExactSeeds.Shares.Proof.SumsReads
/-! True replies, lucky coins and the terms of a party read only what the run names. -/
noncomputable section
namespace ExactSeeds.Shares.Proof.Setup.Congr
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (step_tail spot)
variable {X : Setup} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a n : ℕ} {z : X.G.Spot} {k : Check} {c : Rg}
variable {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {V V' : X.Vals} {j : X.G.H} {p p' : X.G.Hand}

/-- The wires that a run reads for the attempt at position `a`. -/
def Reads (u : X.G.Sight) (a : ℕ) (c : Rg) (w : Wire c) : Prop := (Wire.batch c w = none ∨
  ∃ x ∈ (u.seen a).name :: (u.seen a).kept :: (u.seen a).fresh :: u.req.gates, Wire.batch c w = some x.1) ∧
  ∀ x, topName c w = some x → x = (u.seen a).name
/-- Two lists of values agree on all that a run reads. -/
def Alike (u : X.G.Sight) (V V' : X.Vals) : Prop := ∀ a < u.req.attempts.length,
  (∀ c w, Reads u a c w → V.val c w = V'.val c w) ∧ V.t.mask (u.seen a).tag = V'.t.mask (u.seen a).tag
/-- Two hands agree on all masks and on the wires that the run reads. -/
structure Same (u : X.G.Sight) (a : ℕ) (p p' : X.G.Hand) : Prop where
  mask : p.mask = p'.mask
  wire : ∀ c w, Reads u a c w → p.wire c w = p'.wire c w

theorem clock_lt (h : u.clock X.t = some (a, n)) : a < u.req.attempts.length := by
  unfold Sight.clock at h
  split at h
  · split_ifs at h with o
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    have := o.1
    simp only [Sight.one, beq_iff_eq] at this
    omega
  · rename_i a' g s
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨_, _, _, _, _, _, -, -, -, l, -⟩ := step_tail (a := a') (g := g) (congrArg spot s)
    exact l
  · cases h
theorem level_lt (h : u.level X.t c = some (a, n)) : c ≠ .long ∧ a < u.req.attempts.length := by
  obtain ⟨⟨a', n'⟩, q, w⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at w
  split_ifs at w with o
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj w)
  exact ⟨o.1, clock_lt q⟩
theorem holds_gate (h : X.Grown u) : ∀ {c : Rg} {x : Place X.Γ.σ c}, u.Holds X.t a (.plain c x) → Gated c x →
    (u.seen a).gate ∈ u.req.gates
  | .two, _, _, g => g.elim
  | .short, _, _, g => g.elim
  | .long, .release _, _, g => g.elim
  | .long, .low _, ⟨_, q⟩, _ => List.mem_of_getElem? (h.gate (.inl q))
  | .long, .band _, ⟨_, D, q, _⟩, _ => List.mem_of_getElem? (h.gate (.inr (.inl ⟨D, q⟩)))
theorem check_gate (h : X.Grown u) (q : u.check X.t = some (k, a)) (w : k = .second ∨ k = .third) :
    (u.seen a).gate ∈ u.req.gates := by
  unfold Sight.check at q
  split at q
  · rename_i s
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj q)
    rcases w with rfl | rfl
    · exact List.mem_of_getElem? (h.gate (.inr (.inr (.inl s))))
    · exact List.mem_of_getElem? (h.gate (.inr (.inr (.inr s))))
  · split_ifs at q
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj q)
    rcases w with w | w <;> cases w
  · cases q

namespace Same
variable (s : Same u a p p')
include s
theorem agree : Agree (u.seen a) p p' :=
  ⟨s.mask, fun c w r => s.wire c w
    ⟨r.1.imp_right fun ⟨x, l, b⟩ => ⟨x, by simp only [List.mem_cons, List.not_mem_nil] at l ⊢; tauto, b⟩, r.2⟩⟩
theorem gate (g : (u.seen a).gate ∈ u.req.gates) : Gate (u.seen a) p p' :=
  fun _ => s.wire _ _ ⟨.inr ⟨(u.seen a).gate, by simp [g], rfl⟩, fun _ e => by cases e⟩
theorem term (h : X.Grown u) (one : Bool) : ∀ {z : X.G.Spot}, u.Holds X.t a z →
    (u.seen a).term X.A p one z = (u.seen a).term X.A p' one z
  | .plain _ x, q => s.agree.term_plain x fun g => s.gate (holds_gate h q g)
  | .level _ t i, q => s.agree.term_level (level_lt q.1).1 t i
  | .opened _, q => s.agree.term_opened q.1
theorem tested (h : X.Grown u) (q : u.check X.t = some (k, a)) (one : Bool) (w i) :
    (u.seen a).tested X.A p one k w c i = (u.seen a).tested X.A p' one k w c i :=
  s.agree.tested (fun _ o g => s.gate (check_gate h q (gated_check o g))) w i
end Same

theorem Alike.same (s : Alike u V V') (l : a < u.req.attempts.length) : Same u a (V.hand (u.seen a)) (V'.hand (u.seen a)) where
  mask := by funext x; simp only [Vals.hand, hand, (s a l).2]
  wire c w r := congrArg (X.G.up c) ((s a l).1 c w r)
theorem Alike.after (s : Alike u V V') (h : X.After u v) : Alike v V V' := by
  intro a l
  obtain ⟨e₁, e₂, e₃, e₄⟩ := after_names h a
  simp only [Reads, e₁, e₂, e₃, e₄, after_req h] at l ⊢
  exact s a l

theorem truth_congr (h : X.Grown u) (s : Alike u V V') (q : u.Holds X.t a z) :
    V.truth (u.seen a) u.one z = V'.truth (u.seen a) u.one z :=
  congrArg z.pr ((s.same (h.holds_lt q).1).term h _ q)

section Luck
variable {s : X.G.Seen} (h : Agree s (V.hand s) (V'.hand s)) {one short : Bool}
include h
theorem rows_congr (g : ∀ x : Place X.Γ.σ c, Covers short k c x → Gated c x → Gate s (V.hand s) (V'.hand s)) :
    V.Rows s short k c ↔ V'.Rows s short k c := forall_congr' fun x => imp_congr_right fun o => by rw [h.row c x (g x o)]
theorem error_congr (l : c ≠ .long) (n) : V.error s one c n = V'.error s one c n := by simp only [Vals.error, h.folded l]
theorem kept_congr (l : c ≠ .long) (n) : V.Kept s one c n ↔ V'.Kept s one c n := by
  simp only [Vals.Kept, Vals.truth, h.term_level l]
end Luck

theorem luck_congr (h : X.Grown u) (t : X.Takes u e y) (s : Alike u V V') : V.Luck u e y ↔ V'.Luck u e y := by
  have f : X.Follows u (X.next u e y) := ⟨e, y, t, rfl⟩
  have hv : X.Grown (X.next u e y) := let ⟨u₀, i, w⟩ := h; ⟨u₀, i, w.tail f⟩
  have sv := s.after (.single f)
  refine exists_congr fun c => or_congr (exists_congr fun a => and_congr_right fun q => ?_)
    (or_congr (exists₂_congr fun k a => and_congr_right fun q => ?_) (exists₂_congr fun a n => and_congr_right fun q => ?_))
  · obtain ⟨l, b⟩ := level_lt q
    have g := (sv.same b).agree
    rw [rows_congr g fun x _ o => absurd o (not_gated l x), error_congr g l]
  · have g := sv.same (hv.check_lt q).1.1
    rw [rows_congr g.agree fun x o w => g.gate (check_gate hv q (gated_check o w)), Vals.tested, Vals.tested, g.tested hv q]
  · obtain ⟨l, b⟩ := level_lt q
    have g := (sv.same (by rwa [after_req (.single f)])).agree (a := a)
    simp only [error_congr g l, kept_congr g l]

theorem own_congr (h : X.Grown u) (s : Alike u (X.vals μ m st) (X.vals μ m' st'))
    (n : ∀ a < u.req.attempts.length, (∀ c w, Reads u a c w → ∀ l, m.named l c w = m'.named l c w) ∧
      m.streams.blind (u.seen a).tag = m'.streams.blind (u.seen a).tag)
    (p : m.streams.pad = m'.streams.pad ∧ m.streams.verdict = m'.streams.verdict) : X.own μ m st u j = X.own μ m' st' u j := by
  have same (a) (l : a < u.req.attempts.length) : Same u a (hand (X.points m st j) (X.bare μ m) (u.seen a).tag (some j))
      (hand (X.points m' st' j) (X.bare μ m') (u.seen a).tag (some j)) := by
    have e : (X.bare μ m).mask (u.seen a).tag = (X.bare μ m').mask (u.seen a).tag := (s a l).2
    refine ⟨by funext x; simp only [hand, e], fun c w r => ?_⟩
    have e' : Wire.value X.A X.s st.values c w = Wire.value X.A X.s st'.values c w := (s a l).1 c w r
    simp only [hand, points, wires, e', (n a l).1 c w r]
  have pad : (X.bare μ m).pad = (X.bare μ m').pad := by simp only [bare, Streams.mix, p.1]
  have ver : (X.bare μ m).verdict = (X.bare μ m').verdict := by simp only [bare, Streams.mix, p.2]
  have blind (a) (l : a < u.req.attempts.length) : (X.bare μ m).blind (u.seen a).tag = (X.bare μ m').blind (u.seen a).tag := by
    simp only [bare, Streams.mix, (n a l).2]
  rw [own, own, Own.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext a x
    simp only [message]
    split_ifs with o
    · have q : u.Holds X.t a x := by
        by_contra q
        unfold Sight.senders at o
        rw [if_neg q] at o
        exact notMem_empty _ o
      simp only [weighted, padding, pad, (same a (h.holds_lt q).1).term h _ q]
    · rfl
  · funext l c
    simp only [toward, sealing, ver]
    rcases q : u.check X.t with _ | ⟨k, a⟩
    · simp only [Option.map_none]
    · have b := (h.check_lt q).1.1
      simp only [Option.map_some, blinded, blind a b, (same a b).tested h q]
  · funext c i
    rcases q : u.check X.t with _ | ⟨k, a⟩
    · simp only [Option.map_none]
    · simp only [Option.map_some, (same a (h.check_lt q).1.1).tested h q]
end ExactSeeds.Shares.Proof.Setup.Congr
