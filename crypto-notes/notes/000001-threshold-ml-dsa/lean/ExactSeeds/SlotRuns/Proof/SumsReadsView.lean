import ExactSeeds.SlotRuns.Proof.SumsReads
/-! True replies, lucky coins and the messages of a party read only what the places of the run read. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup.Congr
open Classical Finset Function Common Engine Relation
variable {X : Setup} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a g n : ℕ} {z : X.G.Spot} {k : Check} {c : Rg}
variable {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {V V' : X.Vals} {j : X.G.H} {p p' : X.G.Hands}

/-! ## The gate and its slots -/

/-- The gate of the attempt and its slots are those of one position of the request. -/
def Noted (u : X.G.Sight) (a : ℕ) : Prop := ∃ g < u.req.gates.length,
  (u.seen a).gate = u.req.gates.getD g default ∧ (u.seen a).gateAt = u.plan.gates.getD g fun _ => X.G.base
theorem next_gateAt : ((X.next u e y).seen a).gateAt = match (X.next u e y).step X.t with
    | .low a' g => if a = a' then u.plan.gates.getD g fun _ => X.G.base else (u.seen a).gateAt
    | _ => (u.seen a).gateAt := rfl
/-- The gate and its slots are noted at Low. -/
theorem noted_of (h : X.Grown u) {w} (q : w <+: u.view) (p : Sched.stepOn u w = .low a g) : Noted u a := by
  refine Sched.grown_ind (I := fun u => w <+: u.view → Sched.stepOn u w = .low a g → Noted u a) h
    (fun u f q p => ?_) (fun u e y G t ih q p => ?_) q p
  · obtain rfl : w = [] := by simpa [Sched.first_view f] using q
    cases p
  · have old (n : (X.next u e y).step X.t ≠ .low a g) : Noted u a := by
      rcases Sched.prefix_next G t q with c | rfl | c
      · exact ih c (Sched.stepOn_after G (.single ⟨e, y, t, rfl⟩) c ▸ p)
      · exact (n p).elim
      · rw [p] at c; exact (c rfl).elim
    unfold Noted
    rw [Sched.next_gate, next_gateAt]
    generalize m : (X.next u e y).step X.t = s at old
    cases s with
    | low a' g' =>
      dsimp only
      split_ifs with i
      · obtain ⟨_, _, _, _, _, _, -, -, l, -⟩ := Sched.spot_shape (u := X.next u e y) (a := a') (g := g') (by rw [m]; rfl)
        exact ⟨g', l, rfl, rfl⟩
      · exact old fun n => i (Step.low.inj n).1.symm
    | _ => exact old nofun
theorem holds_noted (h : X.Grown u) : ∀ {c : Rg} {x : Place X.Γ.σ c}, u.Holds X.t a (.plain c x) → Gated c x → Noted u a
  | .two, _, _, g => g.elim
  | .short, _, _, g => g.elim
  | .long, .release _, _, g => g.elim
  | .long, .low _, ⟨_, q⟩, _ => noted_of h List.prefix_rfl q
  | .long, .band _, ⟨_, D, q, _⟩, _ => let ⟨_, _, _, e, l, _⟩ := ExactSeeds.Proof.step_band q; noted_of h (by simp [e]) l
theorem check_noted (h : X.Grown u) (q : u.check X.t = some (k, a)) (w : k = .second ∨ k = .third) : Noted u a := by
  rcases Sched.check_iff.1 q with ⟨g, s⟩ | ⟨-, -, rfl, -⟩
  · rcases w with rfl | rfl
    · obtain ⟨_, _, -, e, l, -⟩ := ExactSeeds.Proof.step_second s
      exact noted_of h (by simp [e]) l
    · obtain ⟨_, _, _, -, e, l, -⟩ := ExactSeeds.Proof.step_third s
      exact noted_of h (by simp [e]) l
  · rcases w with w | w <;> cases w
theorem level_lt (h : u.level X.t c = some (a, n)) : c ≠ .long ∧ a < u.req.attempts.length :=
  let ⟨l, _, q, _⟩ := Sched.level_iff.1 h; ⟨l, (Sched.clock_active q).1⟩

/-! ## Terms and tested wires -/

/-- The hands agree on all masks and on what each place reads. Places that read the gate count once it is noted. -/
structure Same (u : X.G.Sight) (a : ℕ) (p p' : X.G.Hands) : Prop where
  mask : ∀ t, (p t).mask = (p' t).mask
  wire : ∀ c x w, (Gated c x → Noted u a) → (u.seen a).Touches c x w →
    (p ((u.seen a).slot c x c w)).wire c w = (p' ((u.seen a).slot c x c w)).wire c w
namespace Same
variable (s : Same u a p p')
include s
theorem place {x} (g : Gated c x → Noted u a) : At (u.seen a) p p' c x := ⟨s.mask, fun w => s.wire c x w g⟩
theorem ring (l : c ≠ .long) (x) : At (u.seen a) p p' c x := s.place fun g => absurd g (not_gated l x)
theorem term (h : X.Grown u) (one : Bool) : ∀ {z : X.G.Spot}, u.Holds X.t a z →
    (u.seen a).term X.A p one z = (u.seen a).term X.A p' one z
  | .plain .., q => funext (s.place (holds_noted h q)).part
  | .level _ t i, q => term_level s.mask (s.ring (level_lt q.1).1) t i
  | .opened _ t, q => term_opened s.mask (s.ring q.1) t
theorem covered (h : X.Grown u) (q : u.check X.t = some (k, a)) {short x} (o : Covers short k c x) : At (u.seen a) p p' c x :=
  s.place fun g => check_noted h q (gated_check o g)
theorem tested (h : X.Grown u) (q : u.check X.t = some (k, a)) (one : Bool) (w i) :
    (u.seen a).tested X.A p one k w c i = (u.seen a).tested X.A p' one k w c i :=
  tested_congr s.mask (fun x o => o.elim (s.ring · x) (s.covered h q)) w i
end Same

/-! ## Messages -/

section Messages
variable {w w' : X.G.Wires} {t t' : X.G.Streams} (h : X.Grown u)
  (s : ∀ a < u.req.attempts.length, Same u a (hand w t (u.seen a).tag (some j)) (hand w' t' (u.seen a).tag (some j)))
include h s
theorem round_congr (pad : t.pad = t'.pad) : (message X.A X.t w t u j).1 = (message X.A X.t w' t' u j).1 := by
  funext a x
  simp only [message]
  split_ifs with o
  · have q : u.Holds X.t a x := by
      by_contra q
      have o := o.1
      unfold Sight.senders at o
      rw [if_neg q] at o
      exact notMem_empty _ o
    simp only [weighted, padding, pad, (s a (h.holds_lt q).1).term h _ q]
  · rfl
theorem toward_congr (ver : t.verdict = t'.verdict)
    (blind : ∀ a < u.req.attempts.length, t.blind (u.seen a).tag = t'.blind (u.seen a).tag) (l) :
    toward X.A X.t w t u l j = toward X.A X.t w' t' u l j := by
  funext c
  simp only [toward, sealing, ver]
  rcases q : u.check X.t with _ | ⟨k, a⟩
  · simp only [Option.map_none]
  · have b := (h.check_lt q).1.1
    simp only [Option.map_some, blinded, blind a b, (s a b).tested h q]
theorem packet_congr (cover : t.cover = t'.cover) : packet X.A X.t w t u j = packet X.A X.t w' t' u j := by
  funext c n
  simp only [packet, cover, Sight.joined]
  refine congrArg (· + _) (sum_congr rfl fun i _ => congrArg _ (sum_congr rfl fun x hx => congrArg _ ?_))
  have q := (mem_filter.1 (mem_filter.1 (mem_filter.1 hx).1).1).2.1
  exact ((s x.1 (h.holds_lt q).1).place (holds_noted h q)).part i
end Messages

/-! ## What a run names -/

/-- The wires that a run reads for the attempt at position `a`. -/
def Reads (u : X.G.Sight) (a : ℕ) (c : Rg) (w : Wire c) : Prop := (Wire.batch c w = none ∨
  ∃ x ∈ (u.seen a).name :: (u.seen a).kept :: (u.seen a).fresh :: u.req.gates, Wire.batch c w = some x.1) ∧
  ∀ x, topName c w = some x → x = (u.seen a).name
/-- Two lists of values agree on all that a run reads. -/
def Alike (u : X.G.Sight) (V V' : X.Vals) : Prop := ∀ a < u.req.attempts.length,
  (∀ c w, Reads u a c w → V.val c w = V'.val c w) ∧ V.t.mask (u.seen a).tag = V'.t.mask (u.seen a).tag
theorem reads_owner (P : Part) {w : Wire c} (h : Wire.batch c w = some ((u.seen a).owner P).1) (n : topName c w = none) : Reads u a c w :=
  ⟨.inr ⟨(u.seen a).owner P, by cases P <;> simp [Seen.owner], h⟩, fun x e => by rw [n] at e; cases e⟩
theorem reads_key {w : Wire c} (h : Wire.batch c w = none) (n : topName c w = none) : Reads u a c w :=
  ⟨.inl h, fun x e => by rw [n] at e; cases e⟩
theorem reads_fetches {x : Seat X.Γ.σ} {w} (r : (u.seen a).Fetches x w) : Reads u a .short w := by
  rcases r with ⟨i, -, rfl⟩ | r
  · exact reads_owner _ rfl rfl
  · split_ifs at r <;> obtain ⟨k, rfl⟩ := r <;> exact reads_key rfl rfl
theorem reads_nonce (i) : Reads u a .long ((u.seen a).nonceWire i) := by
  unfold Seen.nonceWire
  split_ifs
  exacts [reads_owner .kept rfl rfl, reads_owner .fresh rfl rfl]
theorem reads_gate (g : Noted u a) (i) : Reads u a .long (.gate (u.seen a).gate i) := by
  obtain ⟨g, l, e, -⟩ := g
  exact ⟨.inr ⟨(u.seen a).gate, by simp [e, l], rfl⟩, nofun⟩
theorem reads_of : ∀ c x w, (Gated c x → Noted u a) → (u.seen a).Touches c x w → Reads u a c w
  | .two, .top .., _, _, rfl => ⟨.inr ⟨(u.seen a).name, by simp, rfl⟩, fun _ e => (Option.some.inj e).symm⟩
  | .two, .mark _, _, _, .inl rfl | .two, .mark _, _, _, .inr (.inl ⟨_, _, rfl⟩) | .two, .mark _, _, _, .inr (.inr ⟨_, _, rfl⟩) =>
    reads_owner _ rfl rfl
  | .short, .fetch .., _, _, r | .short, .shift _, _, _, .inr (.inr r) => reads_fetches r
  | .short, .shift _, _, _, .inl rfl | .short, .shift _, _, _, .inr (.inl ⟨_, _, rfl⟩) => reads_owner _ rfl rfl
  | .long, .low _, _, _, .inl r => by
    split_ifs at r
    · exact r ▸ ⟨.inr ⟨(u.seen a).name, by simp, rfl⟩, fun _ e => (Option.some.inj e).symm⟩
    · exact let ⟨i, r⟩ := r; r ▸ reads_nonce i
  | .long, .low _, _, g, .inr (.inl rfl) | .long, .band _, _, g, rfl => reads_gate (g trivial) _
  | .long, .low _, _, _, .inr (.inr ⟨_, _, rfl⟩) | .long, .release _, _, _, .inr ⟨_, _, rfl⟩ => reads_key rfl rfl
  | .long, .release _, _, _, .inl rfl => reads_nonce _

theorem Alike.same (s : Alike u V V') (l : a < u.req.attempts.length) : Same u a (V.hand (u.seen a)) (V'.hand (u.seen a)) where
  mask t := by funext x; simp only [Vals.hand, hand, (s a l).2]
  wire c x w g r := congrArg (X.G.up c) ((s a l).1 c w (reads_of c x w g r))
theorem Alike.after (s : Alike u V V') (h : X.After u v) : Alike v V V' := by
  intro a l
  obtain ⟨e₁, e₂, e₃, e₄⟩ := after_names h a
  simp only [Reads, e₁, e₂, e₃, e₄, after_req h] at l ⊢
  exact s a l

theorem truth_congr (h : X.Grown u) (s : Alike u V V') (q : u.Holds X.t a z) :
    V.truth (u.seen a) u.one z = V'.truth (u.seen a) u.one z := by
  simp only [Vals.truth, (s.same (h.holds_lt q).1).term h _ q]

section Luck
variable {s : X.G.Seen} {one short : Bool}
theorem rows_congr (g : ∀ x : Place X.Γ.σ c, Covers short k c x → At s (V.hand s) (V'.hand s) c x) :
    V.Rows s short k c ↔ V'.Rows s short k c := forall_congr' fun x => imp_congr_right fun o => by simp only [(g x o).row]
variable (h : Same u a (V.hand (u.seen a)) (V'.hand (u.seen a))) (l : c ≠ .long)
include h l
theorem error_congr (n) : V.error (u.seen a) one c n = V'.error (u.seen a) one c n := by
  simp only [Vals.error, folded_congr h.mask (h.ring l)]
theorem kept_congr (n) : V.Kept (u.seen a) one c n ↔ V'.Kept (u.seen a) one c n := by
  simp only [Vals.Kept, Vals.truth, term_level h.mask (h.ring l)]
end Luck

theorem luck_congr (h : X.Grown u) (t : X.Takes u e y) (s : Alike u V V') : V.Luck u e y ↔ V'.Luck u e y := by
  have f : X.Follows u (X.next u e y) := ⟨e, y, t, rfl⟩
  have hv : X.Grown (X.next u e y) := let ⟨u₀, i, w⟩ := h; ⟨u₀, i, w.tail f⟩
  have sv := s.after (.single f)
  refine exists_congr fun c => or_congr (exists_congr fun a => and_congr_right fun q => ?_)
    (or_congr (exists₂_congr fun k a => and_congr_right fun q => ?_) (exists₂_congr fun a n => and_congr_right fun q => ?_))
  · obtain ⟨l, b⟩ := level_lt q
    have g := sv.same b
    rw [rows_congr fun x _ => g.ring l x, error_congr g l]
  · have g := sv.same (hv.check_lt q).1.1
    rw [rows_congr fun x o => g.covered hv q o, Vals.tested, Vals.tested, g.tested hv q]
  · obtain ⟨l, b⟩ := level_lt q
    have g := sv.same (a := a) (by rwa [after_req (.single f)])
    simp only [error_congr g l, kept_congr g l]

theorem own_congr (h : X.Grown u) (s : Alike u (X.vals μ m st) (X.vals μ m' st'))
    (n : ∀ a < u.req.attempts.length, (∀ c w, Reads u a c w → ∀ l, m.named l c w = m'.named l c w) ∧
      m.streams.blind (u.seen a).tag = m'.streams.blind (u.seen a).tag)
    (p : m.streams.pad = m'.streams.pad ∧ m.streams.verdict = m'.streams.verdict ∧ m.streams.cover = m'.streams.cover) :
    X.own μ m st u j = X.own μ m' st' u j := by
  have same (a) (l : a < u.req.attempts.length) : Same u a (hand (X.points m st j) (X.bare μ m) (u.seen a).tag (some j))
      (hand (X.points m' st' j) (X.bare μ m') (u.seen a).tag (some j)) := by
    have e : (X.bare μ m).mask (u.seen a).tag = (X.bare μ m').mask (u.seen a).tag := (s a l).2
    refine ⟨fun t => by funext x; simp only [hand, e], fun c x w g r => ?_⟩
    have r := reads_of c x w g r
    have e' : Wire.value X.A X.s st.values c w = Wire.value X.A X.s st'.values c w := (s a l).1 c w r
    simp only [hand, points, wires, e', (n a l).1 c w r]
  rw [own, own, Own.mk.injEq]
  refine ⟨round_congr h same (by simp only [bare, Streams.mix, p.1]), funext (toward_congr h same
    (by simp only [bare, Streams.mix, p.2.1]) fun a l => by simp only [bare, Streams.mix, (n a l).2]), ?_,
    packet_congr h same (by simp only [bare, Streams.mix, p.2.2])⟩
  funext c i
  rcases q : u.check X.t with _ | ⟨k, a⟩
  · simp only [Option.map_none]
  · simp only [Option.map_some, (same a (h.check_lt q).1.1).tested h q]
end ExactSeeds.SlotRuns.Proof.Setup.Congr
