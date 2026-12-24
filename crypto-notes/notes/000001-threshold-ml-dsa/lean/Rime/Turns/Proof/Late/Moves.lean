import Rime.Turns.Proof.Late.Rel
/-! # Rime in turns: the steps that both layers share keep the tie -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common
open scoped ENNReal
open Rime.Masked (setting Wraps Session Values)
variable {ρ : Row} {W : World ρ.n} {T : ℕ} {t : Lo ρ W} {ts : Si ρ W T} {L : Place ρ → Link ρ W T} {a a' : Above ρ W T} {d : DS ρ W}
  {x : Place ρ} {g : Group (setting ρ W)} {k : Fin ρ.n → Key} {C' : PieceSet (setting ρ W)}
theorem link_eq {l l' : Masked.Link ρ W} (h : l.offer = l'.offer) (h' : l.other = l'.other) : l = l' := by
  cases l; cases l'; simp_all
/-- A step that keeps the list of waiting states, at a place that does not wait. -/
theorem Base.calm (h : Base t ts L a d) (x : Place ρ) {l : Link ρ W T} {sl : Slot ρ W T} {dl : Masked.Link ρ W}
    {ns ns' : List (Note (setting ρ W))} (same : a.Same a') (slots : a'.slots = update a.slots x sl) (log : a'.log = ns.map (x.1, ·) ++ a.log)
    (w : a'.waiting = a.waiting) (offers : ns'.countP isOffer = ns.countP isOffer) (commits : ns'.countP isCommit = ns.countP isCommit)
    (sub : ∀ n ∈ ns', n ∈ ns) (low : ∀ ct pts, .answer ct pts ∈ ns' → ∀ y ∈ pts, y.1 < ρ.K) (few : #(ids a'.log) ≤ W.qS)
    (free : x ∉ a.waiting.map (·.1)) (slot : SlotOk t ts d a'.log False x.1 l sl dl) : Base t ts (update L x l) a' (d.after x dl ns') :=
  h.put x same slots log offers commits (fun n hn => log ▸ List.mem_append_left _ (List.mem_map_of_mem (sub n hn))) low few
    (slot.mono (fun _ _ => id) (fun _ => id) (by rw [w]; exact iff_false_intro free)) (fun _ _ => by rw [w]) (fun _ hw _ => w ▸ hw)
    (fun y hy e => (free (List.mem_map.2 ⟨y, w ▸ hy, e⟩)).elim) (w ▸ h.once)
theorem Base.offer (h : Base t ts L a d) (x : Place ρ) (u : Dig) (same : a.Same a') (slots : a'.slots = a.slots)
    (log : a'.log = (x.1, .offer) :: a.log) (w : a'.waiting = a.waiting) :
    Base t ts (update L x { L x with base := { (L x).base with offer := some u } }) a'
      (d.after x { d.links x with offer := some u } [.offer]) := by
  have m : ∀ e ∈ a.log, e ∈ a'.log := fun e he => log ▸ List.mem_cons_of_mem _ he
  have s := (h.slot x).mono (d' := d) (wt' := x ∈ a'.waiting.map (·.1)) (fun _ _ => id) m (by rw [w])
  exact h.put x (ns := [.offer]) same (by rw [slots, update_eq_self]) log rfl rfl (by simp [log]) (by simp)
    (by rw [log]; exact (congrArg card (ids_same (ns := [.offer]) x.1 (by simp))).trans_le h.few) ⟨rfl, s.used, s.fresh, s.made, s.held, s.none⟩
    (fun _ _ => by rw [w]) (fun _ hw _ => w ▸ hw) (fun y hy e => ((e ▸ h.wait y (w ▸ hy) :)).mono (fun _ _ => id) m) (w ▸ h.once)
theorem Base.unused (h : Base t ts L a d) (n : ¬ (a.slots x).used) : d.links x = (L x).base ∧ (d.links x).other = none :=
  have f := (h.slot x).fresh n; ⟨link_eq (h.slot x).offer (f.1.trans ((h.slot x).none f.2.1 f.2.2).symm), f.1⟩
theorem Base.commit (h : Base t ts L a d) (st : Seat d g x.1 k) (n : ¬ (a.slots x).used) {ks E room u salt r}
    (hr : r ∈ (rimeAt t g ⟨x.1, ks, E⟩ k room (.commit u salt) (d.links x)).support) (same : a.Same a')
    (slots : a'.slots = update a.slots x ⟨!r.2.2.isEmpty, r.1.map fun y => (u, y.1), none⟩) (log : a'.log = r.2.2.map (x.1, ·) ++ a.log)
    (w : a'.waiting = a.waiting) :
    Base t ts (update L x { L x with base := r.2.1, used := !r.2.2.isEmpty }) a' (d.after x r.2.1 r.2.2) := by
  have o := (h.unused n).2
  have go (nb : ∀ S ct msg, .bind S ct msg ∉ r.2.2) (na : ∀ ct pts, .answer ct pts ∉ r.2.2) := h.calm x
    (l := { L x with base := r.2.1, used := !r.2.2.isEmpty }) (dl := r.2.1) (ns' := r.2.2) same slots log w rfl rfl (fun _ => id)
    (fun ct pts m => (na ct pts m).elim) (by rw [log, ids_same _ nb]; exact h.few) (h.not_waiting (.inl n))
  rcases rime_commit _ _ _ _ _ _ _ _ r hr with rfl | rfl | ⟨y, rfl, e⟩
  · exact go (by simp) (by simp) ⟨rfl, rfl, fun _ => ⟨o, rfl, rfl⟩, by simp, by simp, fun _ _ => o⟩
  · exact go (by simp) (by simp) ⟨rfl, rfl, fun _ => ⟨o, rfl, rfl⟩, by simp, by simp, fun _ _ => o⟩
  · refine go (by simp) (by simp) ⟨rfl, rfl, by simp, fun u' cm q => ⟨rfl, g, k, salt, st, ?_⟩, by simp, by simp⟩
    cases q; exact ⟨rfl, rfl, e⟩
theorem Base.drop (h : Base t ts L a d) (x : Place ρ) (n : (a.slots x).made ≠ none ∨ (a.slots x).held ≠ none) (same : a.Same a')
    (slots : a'.slots = update a.slots x ⟨true, none, none⟩) (log : a'.log = a.log) (w : a'.waiting = a.waiting) :
    Base t ts (update L x { L x with base := { (L x).base with other := none } }) a' d := by
  have u : (a.slots x).used := by_contra fun q => n.elim (· ((h.slot x).fresh q).2.1) (· ((h.slot x).fresh q).2.2)
  have := h.put (a' := a') x (l := { L x with base := { (L x).base with other := none } }) (dl := d.links x) (ns := []) (ns' := []) same
    slots log rfl rfl (by simp) (by simp) (log ▸ h.few) ⟨(h.slot x).offer, (h.slot x).used.trans u, by simp, by simp, by simp, fun _ _ => rfl⟩
    (fun _ _ => by rw [w]) (fun _ hw _ => w ▸ hw) (fun y hy e => by
      obtain ⟨g, k, salt, p, q, r, -, -, -, z⟩ := h.wait y (w ▸ hy)
      exact ⟨g, k, salt, e ▸ p, e ▸ q, e ▸ r, rfl, rfl, by simp, log ▸ e ▸ z⟩) (w ▸ h.once)
  rwa [DS.after_self] at this
theorem Good.note {i b salt} (q : Good t ts g i k b salt) : b.x.i = i ∧ b.x.gid = g.gid ∧ b.x.mu = muAt t g (format b.ctx b.M) ∧
    b.x.ssid = t (.s (.session g.gid b.x.mu b.x.Wk (b.cms ·) b.sum)) ∧ b.ap = ts (.ap g.gid b.x.mu) ∧
    ∀ p, b.x.keys p = if p.1 ∈ W.C then known W k p p b.ap else 0 := by
  obtain ⟨u, S, Wk, cms, sum, ctx, M, rfl⟩ : ∃ u S Wk cms sum ctx M, b = heldAt t ts g i k u S Wk cms sum ctx M := ⟨_, _, _, _, _, _, _, q.eq⟩
  simp only [heldAt, apAt, and_self, implies_true]
theorem run_opened {b : Held ρ W T} {salt} (st : Seat d g x.1 k) (q : Good t ts g x.1 k b salt) (o : (d.links x).other = some ((b.u, salt), none))
    (r : (roomAt d.log g.gid true).bind b.x.ssid) (S : Sh ρ W T) : lawWith (semR C' t ts) (opened x b) (d, S) = .pure ((vals t g x.1 k b.u salt).sd,
      d.after x { d.links x with other := some ((b.u, salt), some b.session) } [b.note], S) := by
  obtain ⟨hg, E, hs⟩ := st
  obtain ⟨-, -, mu, ct, -⟩ := q.note
  refine law_then_map (a := (some (vals t g x.1 k b.u salt).sd, [b.note])) ((run_request (u := (d, S)) hg hs ..).trans ?_) _
  erw [rime_reveal _ _ _ _ _ o]
  rw [if_pos ⟨rfl, q.mem, q.short⟩]
  dsimp only
  rw [← mu, ← ct, if_pos ⟨q.cm, r⟩]
  exact PMF.pure_map ..
theorem Base.opens (h : Base t ts L a d) (st : Seat d g x.1 k) {b : Held ρ W T} {salt cm} (q : Good t ts g x.1 k b salt)
    (m : (a.slots x).made = some (b.u, cm)) (o : (L x).base.other = some ((b.u, salt), none)) (r : (roomAt a.log g.gid true).bind b.x.ssid)
    (same : a.Same a') (slots : a'.slots = update a.slots x ⟨true, none, some b⟩) (log : a'.log = (x.1, b.note) :: a.log)
    (w : a'.waiting = a.waiting) : (d.links x).other = some ((b.u, salt), none) ∧ (roomAt d.log g.gid true).bind b.x.ssid ∧
    Base t ts (update L x { L x with base := { (L x).base with other := some ((b.u, salt), some b.session) }, S := some b.x.S }) a'
      (d.after x { d.links x with other := some ((b.u, salt), some b.session) } [b.note]) := by
  obtain ⟨-, g', k', salt', -, o', e, -⟩ := (h.slot x).made _ _ m
  have u : (a.slots x).used := by_contra fun q => by rw [((h.slot x).fresh q).2.1] at m; cases m
  have f : #(ids a'.log) ≤ W.qS := log ▸ ids_bind h.few r ..
  refine ⟨e.trans (o'.symm.trans o), bind_below (fun e he => log ▸ List.mem_cons_of_mem _ (h.sub e he)) f (log ▸ List.mem_cons_self) .., ?_⟩
  exact h.calm x (ns := [b.note]) same slots log w rfl rfl (fun _ => id) (by simp [Held.note]) f (h.not_waiting (.inr (by simp [m])))
    ⟨(h.slot x).offer, (h.slot x).used.trans u, by simp, by simp, fun b' e => by
      cases e; exact ⟨rfl, g, k, salt, st, q, rfl, rfl, log ▸ List.mem_cons_self, by simp⟩, by simp⟩
theorem Base.waits (h : Base t ts L a d) (st : Seat d g x.1 k) {b : Held ρ W T} {salt cm r₀} (q : Good t ts g x.1 k b salt)
    (m : (a.slots x).made = some (b.u, cm)) (o : (L x).base.other = some ((b.u, salt), none)) (r : (roomAt a.log g.gid true).bind b.x.ssid)
    (same : a.Same a') (slots : a'.slots = update a.slots x ⟨true, none, some b⟩) (log : a'.log = (x.1, b.note) :: a.log)
    (w : a'.waiting = (x, b, r₀) :: a.waiting) :
    Base t ts (update L x { L x with base := { (L x).base with other := some ((b.u, salt), some b.session) }, S := some b.x.S }) a' d := by
  obtain ⟨-, g', k', salt', -, o', e, -⟩ := (h.slot x).made _ _ m
  replace e := e.trans (o'.symm.trans o)
  have u : (a.slots x).used := by_contra fun q => by rw [((h.slot x).fresh q).2.1] at m; cases m
  have n := h.not_waiting (x := x) (.inr (by simp [m]))
  have := h.put (a' := a') x (l := { L x with base := { (L x).base with other := some ((b.u, salt), some b.session) }, S := some b.x.S })
    (dl := d.links x) (ns := [b.note]) (ns' := []) same slots log rfl rfl (by simp) (by simp) (log ▸ ids_bind h.few r ..)
    ⟨(h.slot x).offer, (h.slot x).used.trans u, by simp, by simp, fun b' q' => by
      cases q'; exact ⟨rfl, g, k, salt, st, q, rfl, rfl, log ▸ List.mem_cons_self, by simp [w, e]⟩, by simp⟩
    (fun y hy => by simp [w, hy]) (fun y hy ne => by
      rw [w] at hy; exact (List.mem_cons.1 hy).resolve_left fun z => ne (by rw [z])) (fun y hy z => by
      rw [w] at hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨g, k, salt, st, q, e, rfl, rfl, by simp, log ▸ List.mem_cons_self⟩
      · exact (n (List.mem_map.2 ⟨y, hy, z⟩)).elim) (by rw [w]; exact List.nodup_cons.2 ⟨n, h.once⟩)
  rwa [DS.after_self] at this
theorem Base.live (h : Base t ts L a d) {b} (m : (a.slots x).held = some b) (n : x ∉ a.waiting.map (·.1)) : d.links x = (L x).base := by
  obtain ⟨-, g, k, salt, -, -, o, -, -, e⟩ := (h.slot x).held b m
  exact link_eq (h.slot x).offer (by rw [e, o, if_neg n])
theorem Base.sign (h : Base t ts L a d) {b} (m : (a.slots x).held = some b) (n : x ∉ a.waiting.map (·.1)) {ks E room sd r}
    (hr : r ∈ (rimeAt t g ⟨x.1, ks, E⟩ k room (.sign b.u sd) (d.links x)).support) (same : a.Same a')
    (slots : a'.slots = update a.slots x ⟨true, none, none⟩) (log : a'.log = r.2.2.map (x.1, ·) ++ a.log) (w : a'.waiting = a.waiting) :
    (r.2.2 = [] ∨ ∃ pts, r.2.2 = [.answer b.x.ssid pts]) ∧ Base t ts (update L x { L x with base := r.2.1 }) a' (d.after x r.2.1 r.2.2) := by
  obtain ⟨-, -, -, salt, -, -, -, -, -, e⟩ := (h.slot x).held b m
  rw [if_neg n] at e
  have u : (a.slots x).used := by_contra fun q => by rw [((h.slot x).fresh q).2.2] at m; cases m
  obtain ⟨l, ns⟩ := rime_sign _ _ _ _ _ e sd r hr
  refine ⟨ns.imp_right fun ⟨pts, p, _⟩ => ⟨pts, p⟩, h.calm x same slots log w rfl rfl (fun _ => id) (fun ct pts p => ?_) ?_ n
    ⟨rfl, (h.slot x).used.trans u, by simp, by simp, by simp, fun _ _ => by rw [l]⟩⟩
  · rcases ns with z | ⟨pts', z, lo⟩ <;> rw [z] at p
    · cases p
    · cases List.mem_singleton.1 p; exact lo
  · rw [log, ids_same]; exact h.few
    rcases ns with z | ⟨_, z, -⟩ <;> simp [z]
theorem Base.release (h : Base t ts L a d) {pre ws w} (e : a.waiting = pre ++ w :: ws) (same : a.Same a') (slots : a'.slots = a.slots)
    (log : a'.log = a.log) (hw : a'.waiting = pre ++ ws) : ∃ g k salt, Seat d g w.1.1 k ∧ Good t ts g w.1.1 k w.2.1 salt ∧
    (d.links w.1).other = some ((w.2.1.u, salt), none) ∧ (w.1.1, w.2.1.note) ∈ a.log ∧ (roomAt d.log g.gid true).bind w.2.1.x.ssid ∧
    Base t ts L a' (d.after w.1 { d.links w.1 with other := some ((w.2.1.u, salt), some w.2.1.session) } [w.2.1.note]) := by
  obtain ⟨g, k, salt, st, q, o, u, m, hb, z⟩ := h.wait w (by simp [e])
  have once := h.once
  rw [e, List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons, ← List.map_append, ← hw] at once
  refine ⟨g, k, salt, st, q, o, z, bind_below h.sub h.few z .., ?_⟩
  have := h.put (a' := a') w.1 (l := L w.1) (sl := a.slots w.1) (ns := []) (ns' := [w.2.1.note])
    (dl := { d.links w.1 with other := some ((w.2.1.u, salt), some w.2.1.session) }) same (by rw [slots, update_eq_self]) log rfl rfl
    (by simp [log, z]) (by simp [Held.note]) (log ▸ h.few)
    ⟨(h.slot _).offer, (h.slot _).used, fun n => (n u).elim, by simp [m], fun b p => by
      obtain ⟨-, g', k', salt', st', q', o₁, o₂, o₃, o₄⟩ := (h.slot _).held b p
      obtain rfl := hb b p
      rw [o] at o₄; cases (Prod.mk.inj (Prod.mk.inj (Option.some.inj o₄)).1).2
      exact ⟨m, g', k', salt, st', q', o₁, o₂, log ▸ o₃, by rw [if_neg once.1]⟩, (h.slot _).none⟩
    (fun y hy => by simp [hw, e, hy]) (fun y hy _ => by rw [hw] at hy; rw [e]; simp at hy ⊢; tauto)
    (fun y hy p => (once.1 (List.mem_map.2 ⟨y, hy, p⟩)).elim) once.2
  rwa [update_eq_self] at this
end Rime.Turns
