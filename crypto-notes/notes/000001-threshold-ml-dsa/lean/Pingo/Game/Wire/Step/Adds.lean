import Pingo.Game.Wire.Steps
import Pingo.Game.Inner.Ledger.Lookup

/-! # Pingo: what a call of Commit or Score leaves true -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}

/-- The pool, block and place of a call of Commit or Score. -/
def spot : Inner Γ → Option (Dig × Serial × Place Γ)
  | .commit pid b j | .cells pid b _ j _ | .score pid b _ j _ => some (pid, b, j)
  | _ => none

namespace Spot
variable {l : Ledger Γ} {x y : Inner Γ} {a : x.Ans} {w : Dig × Serial × Place Γ} (hx : spot x = some w)
include hx
theorem layout : Ledger.layout (⟨x, a⟩ :: l) = l.layout := by cases x <;> first | rfl | cases hx
theorem listed : Ledger.listed (⟨x, a⟩ :: l) = l.listed := by cases x <;> first | rfl | cases hx
theorem place : Ledger.place (⟨x, a⟩ :: l) = l.place := by cases x <;> first | rfl | cases hx
theorem scene : Ledger.scene (⟨x, a⟩ :: l) = l.scene := by cases x <;> first | rfl | cases hx
theorem tossed : Ledger.tossed (⟨x, a⟩ :: l) = l.tossed := by cases x <;> first | rfl | cases hx
theorem proved : Ledger.proved (⟨x, a⟩ :: l) = l.proved := by cases x <;> first | rfl | cases hx
theorem weighed : Ledger.weighed (⟨x, a⟩ :: l) = l.weighed := by cases x <;> first | rfl | cases hx
theorem folded : Ledger.folded (⟨x, a⟩ :: l) = l.folded := by cases x <;> first | rfl | cases hx
theorem ne (hy : spot y ≠ some w) : y ≠ x := fun e => hy (e ▸ hx)
theorem has (hy : spot y ≠ some w) : Ledger.Has (⟨x, a⟩ :: l) y ↔ l.Has y := by simp [ne hx hy]
theorem got (hy : spot y ≠ some w) : Ledger.got (⟨x, a⟩ :: l) y = l.got y := Ledger.got_skip (ne hx hy)
theorem mem (hy : spot y ≠ some w) {b : y.Ans} : (⟨y, b⟩ : Σ x : Inner Γ, x.Ans) ∈ ⟨x, a⟩ :: l ↔ ⟨y, b⟩ ∈ l :=
  List.mem_cons.trans (or_iff_right fun e => ne hx hy (congrArg Sigma.fst e))
theorem about : Ledger.about (⟨x, a⟩ :: l) = Ledger.about l := by
  funext y; cases y <;> simp only [Ledger.about, listed hx, place hx, scene hx]
theorem about_self : Ledger.about l x = some (w.1, w.2.2) := by cases x <;> cases hx <;> rfl
theorem twist {pid b k j} (h : (pid, b, j) ≠ w) : Ledger.twist (⟨x, a⟩ :: l) pid b k j = l.twist pid b k j := by
  cases x <;> cases hx <;> first | rfl | (rw [Ledger.twist_hit, if_neg]; rintro ⟨⟩; exact h rfl)
theorem scored {pid b k j} (h : (pid, b, j) ≠ w) : Ledger.scored (⟨x, a⟩ :: l) pid b k j = l.scored pid b k j := by
  cases x <;> cases hx <;> first | rfl | (rw [Ledger.scored_hit, if_neg]; rintro ⟨⟩; exact h rfl)
theorem opened : Ledger.Opened (⟨x, a⟩ :: l) = l.Opened := by
  funext pid b j; simp only [Ledger.Opened, place hx, has hx (y := .opens _ _ _) (by simp [spot])]
theorem tossed' {C} : Ledger.Tossed C (⟨x, a⟩ :: l) = l.Tossed C := by
  funext lst; simp only [Ledger.Tossed, listed hx, layout hx, has hx (y := .point _ _) (by simp [spot])]
variable {C T pick} (ok : l.Allows C T pick x)
include ok
theorem twist_keeps {pid b k j u} (h : l.twist pid b k j = some u) : Ledger.twist (⟨x, a⟩ :: l) pid b k j = some u := by
  cases x <;> cases hx <;> first | exact h | (rw [Ledger.twist_hit, if_neg, h]; rintro ⟨⟩; exact absurd (ok.1.symm.trans h) (by simp))
theorem scored_keeps {pid b k j u} (h : l.scored pid b k j = some u) : Ledger.scored (⟨x, a⟩ :: l) pid b k j = some u := by
  cases x <;> cases hx <;> first | exact h | (rw [Ledger.scored_hit, if_neg, h]; rintro ⟨⟩; exact absurd (ok.1.symm.trans h) (by simp))
theorem own {pid b ct k j z} (h : l.Own pid b ct k j z) : Ledger.Own (⟨x, a⟩ :: l) pid b ct k j z := by
  obtain ⟨⟨u, o, h1, h2, h3⟩, h4⟩ := h
  refine ⟨⟨u, o, twist_keeps hx ok h1, scored_keeps hx ok h2, h3⟩, ?_⟩
  rwa [got hx (by simp [spot]), proved hx, weighed hx, folded hx]
end Spot

/-- The state after an allowed call of Commit or Score at `w`, with the changes of book and secrets that follow it. -/
structure Adds (C : Finset (Party Γ)) (s s' : Mir Γ) (x : Inner Γ) (a : x.Ans) (w : Dig × Serial × Place Γ) : Prop where
  spots : spot x = some w
  ok : s.ledger.Allows C s.truth.tapes s.truth.pick x
  ledger : s'.ledger = ⟨x, a⟩ :: s.ledger
  book : s'.book = { s.book with calls := s'.book.calls, cm := s'.book.cm, padded := s'.book.padded }
  foul : s'.foul = s.foul
  truth : s'.truth = { s.truth with att := s'.truth.att, sd := s'.truth.sd, pad := s'.truth.pad }
  cm : ∀ pid b j, x ≠ .commit pid b j → s'.book.cm pid b j = s.book.cm pid b j ∧ s'.truth.sd pid b j = s.truth.sd pid b j
  att : ∀ pid b k j, (s'.truth.att pid b k j).map (fun a => (a.leaf, a.salt)) = (s.truth.att pid b k j).map fun a => (a.leaf, a.salt)
  far : ∀ pid b k j, (pid, b, j) ≠ w → s'.truth.att pid b k j = s.truth.att pid b k j
/-- What a score stands on. -/
def Stands (g : Table Γ) (key : KeyOnly.Public) (s : Mir Γ) (L : Rec Γ) (pid : Dig) (b k : Serial) (j : Place Γ) (c : Challenge) : Prop :=
  ∃ ct tr mu cm x sum sd, ∃ Y ∈ s.ledger.layout pid,
    s.ledger.place ct = some (pid, b, Y) ∧ s.book.opened ct j ∧ L.Gave (.content tr b mu cm x) ct ∧ L.Gave (.sum pid b sum) x ∧
    (∀ a, L.Gave (.commit pid b (Y.S (Γ.seat j b a)) (sd a)) (cm a)) ∧
    (pickOn g key mu (openedOn g Y j pid b k sd sum)).map (·.c) = some c

namespace Adds
variable {g : Table Γ} {C : Finset (Party Γ)} {key : KeyOnly.Public} {s s' : Mir Γ} {L : Rec Γ} {h : Ghost Γ} {x : Inner Γ} {a : x.Ans}
  {w : Dig × Serial × Place Γ} (A : Adds C s s' x a w)
include A
theorem att_to {pid b k j u} (e : s.truth.att pid b k j = some u) :
    ∃ u', s'.truth.att pid b k j = some u' ∧ u'.leaf = u.leaf ∧ u'.salt = u.salt := by
  have := A.att pid b k j; rw [e] at this; simpa using this
theorem att_of {pid b k j u'} (e : s'.truth.att pid b k j = some u') :
    ∃ u, s.truth.att pid b k j = some u ∧ u.leaf = u'.leaf ∧ u.salt = u'.salt := by
  have := (A.att pid b k j).symm; rw [e] at this; simpa using this
theorem names (N : Names g C key s L h) (own : h.owner w.1 w.2.2 ≠ none) (rdy : h.ready w.1 w.2.2 ≠ none)
    (free : ∀ pid b j, x = .commit pid b j → ∀ ct Y, s.ledger.place ct = some (pid, b, Y) → ¬ s.ledger.Has (.bind ct j))
    (sc : ∀ pid b k j c, x = .score pid b k j c → Stands g key s L pid b k j c) : Names g C key s' L h := by
  have hx := A.spots; have ok := A.ok; have cm := A.cm; have att := @A.att_to
  obtain ⟨bk, led, foul, tru⟩ := s'
  obtain ⟨-, -, e1, e2, e3, e4, -⟩ := A
  dsimp only at e1 e2 e3 e4 cm att
  subst e1 e3
  obtain ⟨calls, cm', padded, rfl⟩ : ∃ calls cm padded, bk = { s.book with calls, cm, padded } := ⟨_, _, _, e2⟩
  obtain ⟨att', sd', pad', rfl⟩ : ∃ att sd pad, tru = { s.truth with att, sd, pad } := ⟨_, _, _, e4⟩
  have has (y : Inner Γ) (hy : spot y = none) := Spot.has (l := s.ledger) (a := a) (y := y) hx (by simp [hy])
  have got (y : Inner Γ) (hy : spot y = none) := Spot.got (l := s.ledger) (a := a) (y := y) hx (by simp [hy])
  refine ⟨N.clean, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, N.msgs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Spot.layout hx] using N.started
  · simpa only [Spot.layout hx] using N.layout
  · simpa only [Spot.layout hx] using N.owner
  · simp only [Spot.about hx, List.forall_mem_cons]
    exact ⟨fun y hy => by rw [Spot.about_self hx] at hy; cases hy; exact own, N.about⟩
  · simpa only [Spot.layout hx] using N.passed
  · simpa only [Spot.layout hx, Spot.mem hx (y := .coins _) (by simp [spot])] using N.coins
  · simpa only [got (.coins _) rfl] using N.held
  · simpa only [Spot.layout hx, Spot.listed hx] using N.listed
  · simpa only [Spot.layout hx, Spot.listed hx, has (.point ..) rfl] using N.point
  · simpa only [Spot.layout hx, Spot.listed hx, has (.point ..) rfl] using N.ready
  · simpa only [Spot.layout hx] using N.late
  · simpa only [Spot.layout hx, Spot.listed hx, has (.point ..) rfl, Spot.tossed hx] using N.live
  · simpa only [Spot.layout hx, Spot.tossed hx] using N.tossed
  · intro pid b j e
    rcases Ledger.has_cons.1 e with rfl | e
    · cases hx; exact rdy
    · exact N.quiet pid b j e
  · simpa only [Spot.place hx] using N.content
  · simpa only [Spot.place hx, has (.bind ..) rfl] using N.bound
  · simpa only [has (.gate ..) rfl] using N.gated
  · intro ct j
    simp only [Spot.place hx, has (.bind ..) rfl, has (.reply ..) rfl]
    refine ⟨(N.replied ct j).1, fun r => ?_⟩
    obtain ⟨b1, y, hy, r⟩ := (N.replied ct j).2 r
    rw [← (cm _ _ _ fun e => free _ _ _ e ct _ hy b1).1] at r
    exact ⟨b1, y, hy, r⟩
  · simpa only [Spot.place hx, has (.bind ..) rfl, has (.opens ..) rfl] using N.opened
  · simpa only [Spot.place hx, has (.opens ..) rfl] using N.closed
  · simpa only [Spot.place hx, has (.opens ..) rfl] using N.picks
  · intro pid b k j c o e
    simp only [Spot.place hx, Spot.layout hx]
    by_cases q : ∃ pid b k j c, x = .score pid b k j c
    · obtain ⟨pid', b', k', j', c', rfl⟩ := q
      dsimp only at e; rw [Ledger.scored_hit] at e; split_ifs at e with q
      · cases q; cases e; exact sc _ _ _ _ _ rfl
      · exact N.scored pid b k j c o e
    · exact N.scored pid b k j c o (by rwa [Ledger.scored_skip _ _ _ _ fun e => q ⟨_, _, _, _, _, e⟩] at e)
  · simpa only [Spot.place hx, Spot.scene hx, got (.coins _) rfl] using N.viewed
  · intro vw j e
    simp only [Spot.place hx, Spot.scene hx, has (.respond ..) rfl] at e ⊢
    obtain ⟨z, hz, y, hy, p, hp, o⟩ := N.respond vw j e
    exact ⟨z, hz, y, hy, p, hp, Spot.own hx ok o⟩
  · simpa only [Spot.place hx, Spot.scene hx, has (.bind ..) rfl, has (.part ..) rfl, has (.respond ..) rfl] using N.part
  · intro e l hl
    rcases List.suffix_cons_iff.1 hl with q | q
    · cases q; exact ⟨_, ok⟩
    · exact N.lawful e l q
  · intro ct j k y e z hz
    simp only [Spot.place hx, Spot.proved hx] at e hz
    obtain ⟨u, hu, e1, e2⟩ := N.vals ct j k y e z hz
    obtain ⟨u', hu', e3, e4⟩ := att hu
    exact ⟨u', hu', e4.trans e1, e2.trans (by unfold maskedLeaf; rw [e3])⟩
end Adds

namespace Adds
variable {g : Table Γ} {C : Finset (Party Γ)} {key : KeyOnly.Public} {s s' : Mir Γ} {L : Rec Γ} {h : Ghost Γ} {x : Inner Γ} {a : x.Ans}
  {w : Dig × Serial × Place Γ} (A : Adds C s s' x a w)
include A
theorem has {y : Inner Γ} (hy : spot y ≠ some w) : s'.ledger.Has y ↔ s.ledger.Has y := by rw [A.ledger, Spot.has A.spots hy]
theorem has' (y : Inner Γ) (hy : spot y = none) : s'.ledger.Has y ↔ s.ledger.Has y := A.has (by simp [hy])
theorem layout : s'.ledger.layout = s.ledger.layout := by rw [A.ledger, Spot.layout A.spots]
theorem listed : s'.ledger.listed = s.ledger.listed := by rw [A.ledger, Spot.listed A.spots]
theorem place : s'.ledger.place = s.ledger.place := by rw [A.ledger, Spot.place A.spots]
theorem scene : s'.ledger.scene = s.ledger.scene := by rw [A.ledger, Spot.scene A.spots]
theorem proved : s'.ledger.proved = s.ledger.proved := by rw [A.ledger, Spot.proved A.spots]
theorem tapes : s'.truth.tapes = s.truth.tapes := by rw [A.truth]
theorem table : s'.book.table = s.book.table := by rw [A.book]
theorem leaf : s'.book.leaf = s.book.leaf := by rw [A.book]
theorem desk : s'.book.desk = s.book.desk := by rw [A.book]
theorem bad : s'.truth.bad = s.truth.bad := by rw [A.truth]
theorem shut (H : Shut C s) : Shut C s' := by
  have := A.book; unfold Shut; rw [A.place, this]; exact H
theorem leaves {Y j pid b u} : Leaves s' Y j pid b u ↔ Leaves s Y j pid b u := by
  simp only [Leaves, A.has' (.leaf ..) rfl, A.leaf]
theorem unbound {Y j pid b} : Unbound s' Y j pid b ↔ Unbound s Y j pid b := by
  simp only [Unbound, A.has' (.bind ..) rfl, A.place]
theorem bound {Y j pid b ct} : Bound s' Y j pid b ct ↔ Bound s Y j pid b ct := by
  simp only [Bound, A.has' (.bind ..) rfl, A.place]
theorem silent {j ct} : Mute s' j ct ↔ Mute s j ct := by
  simp only [Mute, A.has' (.respond ..) rfl, A.has' (.part ..) rfl, A.scene]
theorem twisted {Y j pid tr b} (H : Twisted s L Y j pid tr b) : Twisted s' L Y j pid tr b := by
  refine ⟨A.ledger ▸ H.1.cons, fun k hk => (H.2 k hk).imp fun u e => ⟨?_, e.2⟩⟩
  rw [A.ledger]; exact Spot.twist_keeps A.spots A.ok e.1
theorem block {Y j pid tr b u} (far : (pid, b, j) ≠ w) (H : BlockOk g s L Y j pid tr b u) : BlockOk g s' L Y j pid tr b u := by
  have c : s'.ledger.Has (.commit pid b j) ↔ _ := A.has (by simpa [spot] using far)
  have cm := (A.cm pid b j fun e => far (by have := A.spots; subst e; cases this; rfl)).1
  have sc (k) : s'.ledger.scored pid b k j = s.ledger.scored pid b k j := by rw [A.ledger, Spot.scored A.spots far]
  have rp : s'.book.replied = s.book.replied := by rw [A.book]
  cases u <;> simp only [BlockOk, A.leaves, A.unbound, A.bound, A.silent, c, cm, sc, rp, A.has' (.prove ..) rfl, A.proved] at H ⊢
  · exact H
  · exact H
  · exact H
  · exact ⟨H.1, A.twisted H.2.1, H.2.2⟩
  · exact ⟨H.1, A.twisted H.2.1, H.2.2⟩
  · exact ⟨H.1, A.twisted H.2.1, H.2.2⟩
  · rw [A.ledger, Spot.weighed A.spots, Spot.folded A.spots]; exact ⟨H.1, A.twisted H.2.1, H.2.2⟩
theorem kappas {pid j m} : Kappas s' pid j m ↔ Kappas s pid j m := by
  simp only [Kappas, A.ledger, Spot.got A.spots (y := .kappa ..) (by simp [spot])]
theorem stage {n Y j u} (far : ∀ pid ∈ pidOf u, (pid, j) ≠ (w.1, w.2.2)) (H : StageOk g s L h n Y j u) : StageOk g s' L h n Y j u := by
  have bl {pid tr b v} (e : pidOf u = some pid) : BlockOk g s L Y j pid tr b v → BlockOk g s' L Y j pid tr b v :=
    A.block fun q => far pid e (by rw [← q])
  cases u <;> simp only [StageOk, A.layout, A.listed, A.kappas, A.desk, A.tapes, A.has' (.point ..) rfl] at H ⊢
  · exact H
  · refine ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, ?_⟩
    simp only [A.ledger, Spot.about A.spots, List.forall_mem_cons]
    exact ⟨fun e => far _ rfl (by rw [Spot.about_self A.spots] at e; exact (Option.some.inj e).symm), H.2.2.2.2⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, H⟩ := H
    exact ⟨a1, a2, a3, a4, a5, a6, fun b hb => ⟨bl rfl (H b hb).1, (H b hb).2⟩⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, H⟩ := H
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, fun b hb => ⟨bl rfl (H b hb).1, (H b hb).2⟩⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, H⟩ := H
    exact ⟨a1, a2, a3, a4, a5, a6, a7, fun b hb => bl rfl (H b hb)⟩
theorem vault {r v} (far : ∀ u ∈ r, ∀ pid ∈ pidOf u.stage, (pid, u.j) ≠ (w.1, w.2.2)) (H : VaultOk s r v) : VaultOk s' r v := by
  have key (u : Run Γ) (e : r = some u) (pid) (hp : pid ∈ pidOf u.stage)
      (H : (∀ b k, v.att b k = s.truth.att pid b k u.j) ∧ ∀ b, s.ledger.Has (.commit pid b u.j) → v.sd b = s.truth.sd pid b u.j) :
      (∀ b k, v.att b k = s'.truth.att pid b k u.j) ∧ ∀ b, s'.ledger.Has (.commit pid b u.j) → v.sd b = s'.truth.sd pid b u.j := by
    have ne (b) : (pid, b, u.j) ≠ w := fun q => far u e pid hp (by rw [← q])
    refine ⟨fun b k => (H.1 b k).trans (A.far _ _ _ _ (ne b)).symm, fun b c => ?_⟩
    rw [A.has (by simpa [spot] using ne b)] at c
    exact (H.2 b c).trans (A.cm pid b u.j fun e => ne b (by have := A.spots; subst e; cases this; rfl)).2.symm
  rcases r with _ | ⟨Y, j, u⟩
  · exact H
  cases u <;> first | exact H | exact fun pid hp => key _ rfl pid hp (H pid hp)
theorem released : s'.Released C = s.Released C := by
  funext vw p; simp only [Mir.Released, A.scene, A.place, A.tapes, A.has' (.part ..) rfl]
theorem waits : s'.Waits C = s.Waits C := by
  have : s'.truth.lock = s.truth.lock := by rw [A.truth]
  funext y; cases y <;> simp only [Mir.Waits, A.scene, A.place, A.tapes, A.released, this]
theorem made {y} (H : s.Made y) : s'.Made y := by
  have c {y} (e : s.ledger.Has y) : s'.ledger.Has y := A.ledger ▸ e.cons
  rcases y with ⟨p⟩ | _ | _ | _ | _ | _
  · cases p <;> simp only [Mir.Made, A.layout, A.listed] at H ⊢ <;> first | exact H | (obtain ⟨Y, e, j, e', q⟩ := H; exact ⟨Y, e, j, e', c q⟩)
  all_goals simp only [Mir.Made, A.layout, A.place, A.scene] at H ⊢
  all_goals first | exact H | (obtain ⟨Y, e, j, e', q⟩ := H; exact ⟨Y, e, j, e', c q⟩)
/-- The test on a guess at `sd`. -/
theorem hitSd {pid b i sd} : s'.Hit C (.digest (.commit pid b i sd)) ↔ s.Hit C (.digest (.commit pid b i sd)) ∨
    ∃ Y ∈ s.ledger.layout pid, ∃ j, Y.S j = i ∧ x = .commit pid b j ∧ s'.truth.sd pid b j = sd ∧ ¬ s.ledger.Opened pid b j := by
  simp only [Mir.Hit, A.layout, A.ledger, Spot.opened A.spots, Ledger.has_cons, Spot.layout A.spots]
  constructor
  · rintro ⟨Y, e, j, e1, q, e2, o⟩
    by_cases c : x = .commit pid b j
    · exact .inr ⟨Y, e, j, e1, c, e2, o⟩
    · exact .inl ⟨Y, e, j, e1, q.resolve_left (Ne.symm c), (A.cm _ _ _ c).2 ▸ e2, o⟩
  · rintro (⟨Y, e, j, e1, q, e2, o⟩ | ⟨Y, e, j, e1, c, e2, o⟩)
    · refine ⟨Y, e, j, e1, .inr q, (A.cm _ _ _ ?_).2.trans e2, o⟩
      rintro rfl; exact A.ok.1 q
    · exact ⟨Y, e, j, e1, .inl c.symm, e2, o⟩
theorem hit {y} (hy : (∀ pid b i sd, y ≠ .digest (.commit pid b i sd)) ∧ ∀ pid b i sd k, y ≠ .pad pid b i sd k) :
    s'.Hit C y ↔ s.Hit C y := by
  have at' (pid b k j salt) : (∃ a, s'.truth.att pid b k j = some a ∧ a.salt = salt) ↔ ∃ a, s.truth.att pid b k j = some a ∧ a.salt = salt :=
    ⟨fun ⟨u, e, q⟩ => let ⟨u', e', _, q'⟩ := A.att_of e; ⟨u', e', q'.trans q⟩,
      fun ⟨u, e, q⟩ => let ⟨u', e', _, q'⟩ := A.att_to e; ⟨u', e', q'.trans q⟩⟩
  rcases y with ⟨p⟩ | _ | _ | _ | _ | _
  · cases p <;> first | exact (hy.1 _ _ _ _ rfl).elim | rfl | skip
    · simp only [Mir.Hit, A.layout, A.place, A.proved, Option.mem_def, at']
    · simp only [Mir.Hit, A.layout, A.listed, A.tapes, A.ledger, Spot.tossed' A.spots, Spot.layout A.spots, Spot.listed A.spots]
  all_goals first | exact (hy.2 _ _ _ _ _ rfl).elim | rfl |
    simp only [Mir.Hit, A.place, A.scene, A.tapes, A.released, A.has' (.gate ..) rfl]
end Adds

theorem Rec.has_cons {L : Rec Γ} {z z' : Ora Γ} {a : z.Ans} {a' : z'.Ans} :
    Rec.Has (⟨.mint z, a⟩ :: L) z' a' ↔ (∃ e : z' = z, e ▸ a' = a) ∨ L.Has z' a' := by
  refine List.mem_cons.trans (or_congr_left ⟨fun e => ?_, ?_⟩)
  · cases e; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl
theorem Rec.once_cons {L : Rec Γ} {z : Ora Γ} {a : z.Ans} (o : L.Once) (new : ∀ u, ¬ L.Has z u) : Rec.Once (⟨.mint z, a⟩ :: L) := by
  refine List.nodup_cons.2 ⟨fun m => ?_, o⟩
  obtain ⟨⟨c, u⟩, m, e⟩ := List.mem_filterMap.1 m
  cases c <;> cases e
  exact new u m
namespace Adds
variable {g : Table Γ} {C : Finset (Party Γ)} {key : KeyOnly.Public} {s s' : Mir Γ} {L : Rec Γ} {h : Ghost Γ} {x : Inner Γ} {a : x.Ans}
  {w : Dig × Serial × Place Γ} (A : Adds C s s' x a w)
include A
theorem hit_to {y} (H : s.Hit C y) : s'.Hit C y := by
  by_cases c : (∀ pid b i sd, y ≠ .digest (.commit pid b i sd)) ∧ ∀ pid b i sd k, y ≠ .pad pid b i sd k
  · exact (A.hit c).2 H
  simp only [not_and_or, not_forall, not_not] at c
  rcases c with ⟨pid, b, i, sd, rfl⟩ | ⟨pid, b, i, sd, k, rfl⟩ <;> exact A.hitSd.2 (.inl H)
theorem twist_to {pid b k j} (H : s.ledger.twist pid b k j ≠ none) : s'.ledger.twist pid b k j ≠ none := by
  obtain ⟨u, e⟩ := Option.ne_none_iff_exists'.1 H
  rw [A.ledger, Spot.twist_keeps A.spots A.ok e]; simp
theorem tabs (T : Tabs g C key s L) {L' : Rec Γ}
    (rec : L' = L ∨ ∃ y, L' = ⟨.mint (.other y), g (.other y)⟩ :: L ∧ s'.Hit C y ∧ (∀ u, ¬ L.Has (.other y) u) ∧
      ((∃ pid b i sd, y = .digest (.commit pid b i sd)) ∨ ∃ pid b k j sd, ∃ Y ∈ s.ledger.layout pid,
        y = .pad pid b (Y.S j) sd k ∧ s'.ledger.twist pid b k j ≠ none))
    (miss : ∀ y, s'.Hit C y → s.Hit C y ∨ s.book.table (.other y) = none)
    (calls : ∀ y ∈ s.book.calls, y ∈ s'.book.calls ∨ s'.Made y)
    (cm : ∀ pid b j, x = .commit pid b j → ∀ Y ∈ s.ledger.layout pid,
      L'.Gave (.commit pid b (Y.S j) (s'.truth.sd pid b j)) (s'.book.cm pid b j))
    (old : ∀ pid b k j, s.ledger.twist pid b k j ≠ none → s'.truth.sd pid b j = s.truth.sd pid b j ∧
      s'.truth.pad pid b j k = s.truth.pad pid b j k ∧ s'.book.padded pid b j k = s.book.padded pid b j k ∧
      (s'.truth.att pid b k j).map (·.nonce) = (s.truth.att pid b k j).map (·.nonce))
    (new : ∀ pid b k j u, x = .cells pid b k j u → ∀ Y ∈ s.ledger.layout pid,
      L'.Has (.other (.pad pid b (Y.S j) (s'.truth.sd pid b j) k)) (s'.truth.pad pid b j k) ∧ ∀ a ∈ s'.truth.att pid b k j,
      s'.book.padded pid b j k = JointTest.cells (image key.1.2 (JointTest.parts a.nonce)) + s'.truth.pad pid b j k) :
    Tabs g C key s' L' := by
  have up {z u} (e : L.Has z u) : L'.Has z u := by
    rcases rec with rfl | ⟨y, rfl, -⟩
    exacts [e, List.mem_cons_of_mem _ e]
  have down {z u} (e : L'.Has z u) : L.Has z u ∨ u = g z ∧ ∃ y, z = .other y ∧ s'.Hit C y ∧
      ((∃ pid b i sd, y = .digest (.commit pid b i sd)) ∨ ∃ pid b k j sd, ∃ Y ∈ s.ledger.layout pid,
        y = .pad pid b (Y.S j) sd k ∧ s'.ledger.twist pid b k j ≠ none) := by
    rcases rec with rfl | ⟨y, rfl, q, -, q'⟩
    · exact .inl e
    · exact (Rec.has_cons.1 e).symm.imp_right fun ⟨e, e'⟩ => by subst e; exact ⟨e', y, rfl, q, q'⟩
  have down' {y u} (e : L'.Has (.other y) u)
      (hy : (∀ pid b i sd, y ≠ .digest (.commit pid b i sd)) ∧ ∀ pid b i sd k, y ≠ .pad pid b i sd k) : L.Has (.other y) u :=
    (down e).resolve_right fun ⟨_, y', e, _, q⟩ => by
      cases e; rcases q with ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, e, _⟩
      exacts [hy.1 _ _ _ _ e, hy.2 _ _ _ _ _ e]
  have cov : s'.truth.cover = s.truth.cover := by rw [A.truth]
  have loc : s'.truth.lock = s.truth.lock := by rw [A.truth]
  refine ⟨fun z u e => (down e).elim (T.mints z u) (·.1), ?_, ?_, fun z u e => up (T.table z u (A.table ▸ e)), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases rec with rfl | ⟨y, rfl, -⟩
    exacts [T.hashes, fun y u e => T.hashes y u (by simpa using e)]
  · rcases rec with rfl | ⟨y, rfl, -, q, -⟩
    exacts [T.once, Rec.once_cons T.once q]
  · intro z u e
    rw [A.table, A.waits]
    rcases down e with e | ⟨-, y, e, q, -⟩
    · exact (T.covered z u e).imp_right fun ⟨y, e, q⟩ => ⟨y, e, q.imp_left A.hit_to⟩
    · exact .inr ⟨y, e, .inl q⟩
  · intro y q; rw [A.table]; exact (miss y q).elim (T.missed y) id
  · intro y q; rw [A.table] at q; exact (T.calls y q).elim (calls y) fun m => .inr (A.made m)
  · intro pid b k j
    rw [A.has' _ rfl, ← T.att, ← Option.isSome_iff_ne_none, ← Option.isSome_iff_ne_none]
    have := congrArg Option.isSome (A.att pid b k j); simp only [Option.isSome_map] at this; rw [this]
  · intro pid b k j Y hY u hu
    obtain ⟨u', hu', e1, e2⟩ := A.att_of hu
    have := T.leaf pid b k j Y (A.layout ▸ hY) u' hu'
    rw [A.tapes, A.leaf, ← e2]; unfold maskedLeaf at this ⊢; rw [← e1]; exact up this
  · intro pid b k i salt v d e q
    obtain ⟨Y, hY, j, e1, u, hu, e2⟩ := T.leafOnly pid b k i salt v d (down' e (by simp)) ((A.hit (by simp)).1 q)
    obtain ⟨u', hu', e3, -⟩ := A.att_to hu
    exact ⟨Y, A.layout ▸ hY, j, e1, u', hu', by rw [A.tapes, e2]; unfold maskedLeaf; rw [e3]⟩
  · intro pid b j Y hY q
    rw [A.layout] at hY
    by_cases c : x = .commit pid b j
    · exact cm pid b j c Y hY
    · rw [(A.cm _ _ _ c).1, (A.cm _ _ _ c).2]
      exact up (T.cm pid b j Y hY ((Ledger.has_cons.1 (A.ledger ▸ q)).resolve_left (Ne.symm c)))
  · intro pid b k j Y hY q
    rw [A.layout] at hY
    by_cases c : s.ledger.twist pid b k j = none
    · by_cases c' : ∃ u, x = .cells pid b k j u
      · exact c'.elim fun u c' => new pid b k j u c' Y hY
      · rw [A.ledger, Ne, Ledger.twist_eq_none] at q
        exact (q fun u m => (Ledger.has_cons.1 m).elim (fun e => c' ⟨u, e.symm⟩) (Ledger.twist_eq_none.1 c u)).elim
    · obtain ⟨e1, e2, e3, e4⟩ := old pid b k j c
      obtain ⟨p1, p2⟩ := T.pad pid b k j Y hY c
      rw [e1, e2, e3]
      refine ⟨up p1, fun u hu => ?_⟩
      rw [Option.mem_def.1 hu] at e4
      obtain ⟨u', hu', e⟩ := Option.map_eq_some_iff.1 e4.symm
      exact (show u'.nonce = u.nonce from e) ▸ p2 u' hu'
  · intro pid b k i sd u e q
    rw [A.layout]
    rcases down e with e | ⟨-, y, e', -, ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, j, _, Y, hY, rfl, t⟩⟩
    · rcases miss _ q with q | q
      · obtain ⟨Y, hY, j, e1, t⟩ := T.padOnly pid b k i sd u e q
        exact ⟨Y, hY, j, e1, A.twist_to t⟩
      · rcases T.covered _ _ e with c | ⟨y, c, q' | q'⟩
        · rw [q] at c; cases c
        · cases c
          obtain ⟨Y, hY, j, e1, t⟩ := T.padOnly pid b k i sd u e q'
          exact ⟨Y, hY, j, e1, A.twist_to t⟩
        · cases c; exact q'.elim
    · cases e'
    · cases e'; exact ⟨Y, hY, j, rfl, t⟩
  · intro ct j i u e
    rw [A.place, A.tapes]
    exact (T.cover ct j i u (cov ▸ e)).imp fun y q => ⟨q.1, up q.2⟩
  · intro ct j i y u e q
    rw [A.place, cov]
    exact T.coverOnly ct j i y u (down' e (by simp)) ((A.hit (by simp)).1 q)
  · intro ct j i e
    rw [cov]; exact T.gate ct j i ((A.has' _ rfl).1 e)
  · intro vw j u e
    rw [A.place, A.tapes, A.scene, A.has' _ rfl]
    obtain ⟨q, y, hy, z, hz, q'⟩ := T.lock vw j u (loc ▸ e)
    exact ⟨q, y, hy, z, hz, fun k => up (q' k)⟩
  · intro vw i y u e q
    rw [A.place, A.scene, loc]
    exact T.lockOnly vw i y u (down' e (by simp)) ((A.hit (by simp)).1 q)
  · intro lst y d u tr e q
    exact T.turnOnly lst y d u tr (down' e (by simp)) ((A.hit (by simp)).1 q)
end Adds
end Pingo.Game
