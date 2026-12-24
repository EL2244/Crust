import Refine.StatelessKeygen.Statement.Filed
import Refine.StatelessKeygen.Proof.Coord.Top
import Refine.StatelessKeygen.Proof.RoundTrip
/-! # A reply is kept under its own party alone -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP
open Refine.Stateless (str8 Words64)

theorem G_length (C : Calls) (p x) : (C.G p x).length = 64 := List.length_ofFn
theorem named_head {y d r} (h : (both (take 64) Reply.read).all y = some (d, r)) : d = y.take 64 := by
  unfold Reads.all at h
  obtain ⟨⟨⟨d', r'⟩, t⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  swap
  · cases h
  cases h
  unfold both at e
  obtain ⟨⟨a, t1⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨b, t2⟩, e2, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  unfold take at e1
  split at e1
  · cases e1; rfl
  · cases e1
theorem n4_inj {i j : ℕ} (hi : i < 4) (hj : j < 4) (h : n4 i = n4 j) : i = j := by
  interval_cases i <;> interval_cases j <;> first | rfl | exact absurd h (by decide)
theorem other_dropped [Outside] {E : Setting} {c c' d c'' : Coordinator} {l} (S : Steers E.toCalls c) (S' : Steers E.toCalls d)
    (hs : d.sent = c'.sent) (ha : d.asked = c'.asked)
    (e : Coordinator.requests c = ok (l, c')) {x} (hx : x ∈ l.val) (hπ : bytes c'.pi.val = E.π) {p : Party} {rq} {b : alloc.vec.Vec U8}
    (hb : (E.answer p rq).1 = .ok (bytes b.val)) (hme : p.disk.me < 4) (ne : p.disk.me ≠ x.1.val ∨ rq ≠ bytes x.2.val)
    (t : Coordinator.take d x.1 (.Ok b) = ok c'') :
    c''.replies.val.map (·.map toReply) = d.replies.val.map (·.map toReply) ∨
      E.Collide "keygen-answers" (E.π ++ n4 p.disk.me ++ str8 rq) (E.π ++ n4 x.1.val ++ str8 (bytes x.2.val)) := by
  obtain ⟨hj, -, -, sent, -⟩ := (of_ok S.requests e).1 x hx
  rw [← hs, Calls.names] at sent
  have tk := (of_ok (S'.take _ _) t).2
  dsimp only at tk
  split at tk
  swap
  · exact .inl tk
  rename_i y r hd
  split at tk
  swap
  · exact .inl tk
  rename_i hc
  refine .inr ⟨fun h => ?_, ?_⟩
  · rw [List.append_assoc, List.append_assoc] at h
    obtain ⟨a, b⟩ := List.append_inj (List.append_cancel_left h) (by simp)
    exact ne.elim (· (n4_inj hme hj a)) (· (List.append_inj b (by simp)).2)
  · rw [← hπ, ← sent, ← hc.2.2, named_head hd, hπ]
    unfold Setting.answer at hb
    split at hb
    · cases hb
    dsimp only at hb
    generalize (E.request p _).1 = y at hb
    cases y with
    | error a => cases hb
    | ok z =>
      have : E.G "keygen-answers" (E.π ++ n4 p.disk.me ++ str8 rq) ++ z.bytes = bytes b.val := Except.ok.inj hb
      rw [← this, List.take_left' (G_length _ _ _)]
theorem own_kept [Outside] {E : Setting} {c c' d c'' : Coordinator} {l} (S : Steers E.toCalls c) (S' : Steers E.toCalls d)
    (hs : d.sent = c'.sent) (ha : d.asked = c'.asked)
    (e : Coordinator.requests c = ok (l, c')) {x} (hx : x ∈ l.val) (hπ : bytes c'.pi.val = E.π) {p : Party} {r z} {b : alloc.vec.Vec U8}
    (rd : Request.read (bytes x.2.val) = some r) (hz : (E.request p r).1 = .ok z) (wz : z.Whole)
    (hb : (E.answer p (bytes x.2.val)).1 = .ok (bytes b.val)) (me : p.disk.me = x.1.val)
    (t : Coordinator.take d x.1 (.Ok b) = ok c'') :
    c''.replies.val.map (·.map toReply) = (d.replies.val.map (·.map toReply)).set x.1.val (some z) := by
  obtain ⟨hj, -, -, sent, -⟩ := (of_ok S.requests e).1 x hx
  rw [← hs, Calls.names] at sent
  have ask := ((of_ok S.requests e).2.2.1 x.1.val hj).2 (List.mem_map.2 ⟨x, hx, rfl⟩)
  rw [← ha] at ask
  have tk := (of_ok (S'.take _ _) t).2
  simp only [Setting.answer, rd, hz, Except.map] at hb
  have eb : bytes b.val = bytes (d.sent.val[x.1.val]!).val ++ z.bytes := by rw [sent, hπ, ← me]; exact (Except.ok.inj hb).symm
  have l64 : (bytes (d.sent.val[x.1.val]!).val).length = 64 := by rw [sent]; exact G_length _ _ _
  have back := roundTrips_hold.reply z wz []
  rw [List.append_nil] at back
  have rd2 : (both (take 64) Reply.read).all (bytes b.val) = some (bytes (d.sent.val[x.1.val]!).val, z) := by
    have tk1 : take 64 (bytes b.val) = some (bytes (d.sent.val[x.1.val]!).val, z.bytes) := by
      rw [eb, take, if_pos (by simp [l64]), List.take_left' l64, List.drop_left' l64]
    unfold Reads.all both
    show Option.bind (Option.bind (take 64 (bytes b.val)) _) _ = _
    rw [tk1]
    show Option.bind (Option.bind (Reply.read z.bytes) _) _ = _
    rw [back]; rfl
  dsimp only at tk
  rw [rd2] at tk
  dsimp only at tk
  rwa [if_pos ⟨hj, ask, rfl⟩] at tk
theorem takes_keep [Outside] (w : Words64) {C : Calls} (law : Laws C) {n c m d} (s : Steered n c) (t : Takes c m d) (hn : n + m < 2 ^ 20) :
    Steered (n + m) d ∧ d.sent = c.sent ∧ d.asked = c.asked := by
  induction t with
  | zero => exact ⟨s, rfl, rfl⟩
  | more t e ih =>
    obtain ⟨s1, a, b⟩ := ih (by omega)
    have := (of_ok (((coordinates_hold w C law).2 _ _ (by omega) s1).take _ _) e).1
    exact ⟨.take s1 e, by rw [this]; exact a, by rw [this]; exact b⟩
theorem filed : Filed := fun w _ E law n c l c' _ d _ _ _ hn st e hπ tk _ hx t =>
  have S := (coordinates_hold w E.toCalls law).2 n c (by omega) st
  have ⟨sd, hs, ha⟩ := takes_keep w law (.requests st e) tk hn
  have S' := (coordinates_hold w E.toCalls law).2 _ d hn sd
  ⟨fun _ hb me ne => other_dropped S S' hs ha e hx hπ hb me ne t, fun _ _ rd hz wz hb me => own_kept S S' hs ha e hx hπ rd hz wz hb me t⟩

/-- The fresh bytes and π stay, and the count does not fall. -/
def Rises (c d : Coordinator) : Prop := d.stamps.fresh = c.stamps.fresh ∧ d.pi = c.pi ∧ c.stamps.count.val ≤ d.stamps.count.val
theorem Rises.trans {a b c} (h : Rises a b) (g : Rises b c) : Rises a c := ⟨g.1.trans h.1, g.2.1.trans h.2.1, h.2.2.trans g.2.2⟩
theorem Leaves.rises {c d} (h : Leaves c d) : Rises c d :=
  have z : d.stamps = c.stamps := congrArg (·.2) h.2.2.2.2.2.2.1
  ⟨by rw [z], h.2.2.2.2.2.1, by rw [z]⟩
theorem posts [Outside] {C : Calls} {c l d} (S : Steers C c) (h : Posts c l d) : (∃ P, Stamped C P c l.val d) ∧ d.pi = c.pi :=
  h.elim (fun e => have g := of_ok S.requests e; ⟨⟨_, g.2.1.1⟩, g.2.2.2.2.2.1⟩)
    fun e => have g := of_ok S.deliveries e; ⟨⟨_, g.2.1⟩, by rw [g.1]⟩
theorem posts_rise [Outside] {C : Calls} {c l d} (S : Steers C c) (h : Posts c l d) : Rises c d :=
  have ⟨⟨_, g⟩, p⟩ := posts S h
  ⟨g.1, p, g.2.1 ▸ Nat.le_add_right ..⟩
theorem posts_steered [Outside] {n c l d} (s : Steered n c) (h : Posts c l d) : Steered (n + 1) d :=
  h.elim (.requests s) (.deliveries s)
theorem later [Outside] (w : Words64) {C : Calls} (law : Laws C) {n c m d} (s : Steered n c) (t : Later c m d) (hn : n + m < 2 ^ 20) :
    Steered (n + m) d ∧ Rises c d := by
  have S := (coordinates_hold w C law).2
  induction t with
  | zero => exact ⟨s, rfl, rfl, le_rfl⟩
  | sends _ e ih => exact have ⟨a, b⟩ := ih (by omega); ⟨posts_steered a e, b.trans (posts_rise (S _ _ (by omega) a) e)⟩
  | take _ e ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    have := (of_ok ((S _ _ (by omega) a).take _ _) e).1
    exact ⟨.take a e, b.trans (by rw [this]; exact ⟨rfl, rfl, le_rfl⟩)⟩
  | delivered _ e ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    have := of_ok ((S _ _ (by omega) a).delivered _ _ _) e
    refine ⟨.delivered a e, b.trans ?_⟩
    split at this
    · exact (Leaves.rises this :)
    · rw [this]; exact ⟨rfl, rfl, le_rfl⟩
  | resume _ e ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    have := of_ok (S _ _ (by omega) a).others.1 e
    exact ⟨.resume a e, b.trans (Leaves.rises this)⟩
  | repair _ e ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    have := of_ok ((S _ _ (by omega) a).others.2 _) e
    exact ⟨.repair a e, b.trans (Leaves.rises this)⟩
theorem unrepeated : Unrepeated := fun w _ C law n c l c' m d k d' hn st e t e' x hx y hy => by
  have S := (coordinates_hold w C law).2
  obtain ⟨⟨_, f, cnt, g⟩, p⟩ := posts (S _ _ (by omega) st) e
  obtain ⟨sd, f', p', up⟩ := later w law (posts_steered st e) t hn
  obtain ⟨⟨_, -, -, g'⟩, -⟩ := posts (S _ _ hn sd) e'
  have most := (steered_shape law w (posts_steered sd e') (by omega)).2
  have cnt' := (posts (S _ _ hn sd) e').1.choose_spec.2.1
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  obtain ⟨a, -, ea⟩ := g (l.val[i], i) (List.mem_zipIdx_iff_getElem?.2 (by simp [hi]))
  obtain ⟨b, -, eb⟩ := g' (k.val[j], j) (List.mem_zipIdx_iff_getElem?.2 (by simp [hj]))
  refine or_iff_not_imp_left.2 fun same => ⟨c.stamps.count.val + i, d.stamps.count.val + j, by omega, by omega, ?_⟩
  rw [not_not, ea, eb, f', f, p', p, stamped, stamped, List.append_assoc, List.append_assoc] at same
  exact (List.append_inj (List.append_cancel_left same) (by rw [stamp_length, stamp_length])).1

end Refine.StatelessKeygen.Coord
