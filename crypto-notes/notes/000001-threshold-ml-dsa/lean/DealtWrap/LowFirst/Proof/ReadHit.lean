import DealtWrap.LowFirst.Proof.ReadTag
import DealtWrap.LowFirst.Proof.ReadInv
/-! # A read meets a hidden value rarely -/
noncomputable section
namespace DealtWrap.LowFirst
open Common Finset Classical Function DealtWrap.Protocol
open scoped ENNReal
set_option synthInstance.maxSize 4096
attribute [local irreducible] lock check Passes Test
variable {S : Setting} {g : Ctx S} {N n : ℕ} {j : Ideal S}

/-- The read meets a value that the dealer has read and the table does not hold. -/
def Hit (g : Ctx S) (j : Ideal S) (h : Hid S) (z : Oracle S) : Prop := ∃ v, j.dealt g h z = some v ∧ j.1.table z ≠ some v
theorem spot_some {a G x} (e : j.1.sets a.1 = some G) (e' : j.1.stores a = some x) (h : Hid S) : j.spot h a =
    some ⟨⟨G, j.1.log.vector a.1, h.1 a.1⟩, x, j.1.log.records a, (j.2.2 a).getD (h.2 a).1.2, h.2 a⟩ := by
  simp only [Ideal.spot, Ideal.ring, e, e', Option.map_some, Option.bind_some]
theorem spot_cases (j : Ideal S) (a : Slot S) : (∀ h, j.spot h a = none) ∨ ∃ G x, j.1.sets a.1 = some G ∧ j.1.stores a = some x := by
  rcases e : j.1.sets a.1 with _ | G
  · exact .inl fun h => by simp only [Ideal.spot, Ideal.ring, e, Option.map_none, Option.bind_none]
  rcases e' : j.1.stores a with _ | x
  · exact .inl fun h => by simp only [Ideal.spot, Ideal.ring, e, e', Option.map_none, Option.map_some, Option.bind_some]
  · exact .inr ⟨G, x, rfl, rfl⟩
theorem early_none {z} (e : j.1.Early z) (h) : j.dealt g h z = none := by
  have s {a} (e : j.1.stores a = none) : j.spot h a = none := by
    simp only [Ideal.spot, e, Option.map_none]
    cases j.ring h a.1 <;> rfl
  cases z <;> try exact e.elim
  case tag => simp only [Ideal.dealt, Ideal.ring, show j.1.sets _ = none from e, Option.map_none, Option.bind_none]
  all_goals simp only [Ideal.dealt, s e, Option.bind_none]

/-- The key of the texts is known and its points are in the table, or it is uniform. -/
theorem kw_rare (i : Inv g N n j) (a : Slot S) (k : Bits) (E : Hid S → Prop)
    (hE : ∀ h, E h → ∃ p ∈ j.spot h a, k = p.kw ∧ ¬ (j.1.table (.padW a k) = some (p.x.ctW - p.w.textW g.A) ∧
      (¬ p.ring.G.lowFirst → j.1.table (.padV a k) = some (p.x.ctV - p.w.textV g.A)) ∧ j.1.table (.dig a k p.x.ctW p.x.dgV) = some p.x.dg)) :
    mean (unif (Hid S)) (fun h => ind (E h)) ≤ guess S := by
  rcases spot_cases j a with e | ⟨G, x, e, e'⟩
  · refine never fun h c => ?_
    obtain ⟨p, hp, -⟩ := hE h c
    rw [e] at hp; cases hp
  have f := i.tries a G e x e'
  by_cases all : j.1.log.All (honest G.members) a fun _ => True
  · refine never fun h c => ?_
    obtain ⟨p, hp, hk, no⟩ := hE h c
    rw [spot_some e e'] at hp; cases hp
    obtain ⟨w, hw, o1, o2, o3⟩ := f.opened all
    have : k = x.outside.1.1 + ∑ l ∈ honest G.members, x.key l := hk.trans (congrArg (x.outside.1.1 + ·) (sum_congr rfl fun l hl => by
      obtain ⟨y, hy, -⟩ := all l hl
      exact if_pos (Option.isSome_iff_exists.2 ⟨y, hy⟩)))
    subst this
    simp only [show j.2.2 a = some w from hw, Option.getD_some] at no
    exact no ⟨o1, o2, (o3 _ _ _).2 ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨l, hl, un⟩ : ∃ l ∈ honest G.members, j.1.log.records a l = none := by
    by_contra c
    push Not at c
    exact all fun l hl => (Option.ne_none_iff_exists'.1 (c l hl)).imp fun y hy => ⟨hy, trivial⟩
  let P (m : Party S) (y : Bits × K) : Bits := if (j.1.log.records a m).isSome then x.key m else y.1
  let kw (u : TryHid S) : Bits := x.outside.1.1 + ∑ m ∈ honest G.members, P m (u.2 m)
  refine le_trans (mean_ind_mono _ (E' := fun h : Hid S => kw (h.2 a) = k) fun h _ c => ?_)
    ((mean_try a fun u => ind (kw u = k)).trans_le (le_trans ?_ bits_le_guess))
  · obtain ⟨p, hp, hk, -⟩ := hE h c
    rw [spot_some e e'] at hp; cases hp
    exact hk.symm
  refine mean_moved kw (fun δ => (0, Pi.single l (δ, 0))) (one_ne_zero (α := ZMod 2)) (fun u δ => ?_) k
  rw [one_smul, add_assoc]
  refine congrArg (x.outside.1.1 + ·) (sum_moved hl P (fun m hm => ?_) ?_)
  · simp only [Prod.snd_add, Pi.add_apply, Pi.single_eq_of_ne hm, add_zero]
  · simp only [P, un, Option.isSome_none, Bool.false_eq_true, if_false, Prod.snd_add, Pi.add_apply, Pi.single_eq_same, Prod.fst_add]

theorem Inv.vector_is (i : Inv g N n j) {a : Slot S} {G} (e : j.1.sets a.1 = some G) {l} (h : j.1.log.records a l ≠ none) :
    j.1.log.vector a.1 l = G.vector := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨hl, r⟩ := (i.records a l y hy).2.2.2.1 G e
  unfold Group.vector
  split_ifs with c
  · by_contra x
    obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 x
    obtain ⟨-, G', hG, -, no⟩ := i.vectors _ _ D hD
    cases e.symm.trans hG
    exact no c
  · obtain ⟨G', hG, -, -, ld⟩ := i.ready _ _ (r.resolve_left c)
    cases e.symm.trans hG
    exact ld l hl
theorem Inv.fits (i : Inv g N n j) {a : Slot S} {G} (e : j.1.sets a.1 = some G) {l} (h : j.1.log.records a l ≠ none) (v hs) :
    Fits G.holds g.s (Ring.total g ⟨G, v, hs⟩).1 G.vector := by
  have := i.vector_is e h
  unfold Fits
  unfold Group.vector at this ⊢
  split_ifs at this ⊢
  · rfl
  · exact ⟨_, rfl, (i.vectors _ _ _ this).1, rfl⟩
theorem signed_shows (k msg w) : (signedAt g k msg w).1.1 =
    (w.drawn g.A).view k g.s (cOf g.H (muOf g.H g.a₀ g.t msg) (w.drawn g.A).w1) := by
  unfold signedAt
  dsimp only
  split_ifs <;> rfl
theorem Inv.known (i : Inv g N n j) {a : Slot S} {G x} (e : j.1.sets a.1 = some G) (e' : j.1.stores a = some x) (w₀ hs ht) :
    Spot.Known g ⟨⟨G, j.1.log.vector a.1, hs⟩, x, j.1.log.records a, (j.2.2 a).getD w₀, ht⟩ where
  star := (i.sets _ G e).star
  vector _ h := i.vector_is e h
  fits h _ := i.fits e h _ _
  true' r rq c psi h := by
    have f := i.tries a G e x e'
    rcases st : x.settled with _ | y | ⟨m, y⟩
    · cases ((f.waiting st).2 _ h).2
    · obtain ⟨msg, w, hw, -, rfl, z⟩ := f.signed y st
      obtain ⟨rfl, z, -⟩ := (z _ h).2 c psi rfl
      simp only [show j.2.2 a = some w from hw, Option.getD_some]
      rw [z, signed_shows]; rfl
    · obtain ⟨-, -, -, w, hw, -, z⟩ := f.spoiled m y st
      simp only [show j.2.2 a = some w from hw, Option.getD_some]
      exact (z _ h).2 c (.inr ⟨psi, rfl⟩)
  balls l y hy c psi st := (i.records a l y hy).2.2.2.2 c (.inr ⟨psi, st⟩)
  apart l l' y hy y' hy' q := Oracle.request.inj (i.apart (.request y.req) (.request y'.req) y.rq trivial trivial
    (i.records a l y hy).2.2.1 (q ▸ (i.records a l' y' hy').2.2.1))
/-- If all locks are sent on the true view, the attempt was signed, and in the first form it passed. -/
theorem Inv.done (i : Inv g N n j) {a : Slot S} {G x r rq c} (e : j.1.sets a.1 = some G) (e' : j.1.stores a = some x)
    (d : Done G x (j.1.log.records a) r rq c) (hd : r.dg = x.dg) : ∃ w ∈ j.2.2 a, ∃ y, x.settled = some (.signed y) ∧
      (¬ G.lowFirst → y.2 = some w.masks.1) := by
  have f := i.tries a G e x e'
  have h := d _ (i.sets _ G e).star
  rcases st : x.settled with _ | y | ⟨m, y⟩
  · cases ((f.waiting st).2 _ h).2
  · obtain ⟨msg, w, hw, -, rfl, z⟩ := f.signed y st
    obtain ⟨rfl, z, t⟩ := (z _ h).2 c x.psi rfl
    refine ⟨w, hw, _, rfl, fun u => ?_⟩
    rw [z, signed_shows, Guard, if_neg u] at t
    rw [Bool.not_eq_true] at u
    rw [u] at t ⊢
    unfold signedAt
    dsimp only
    rw [if_pos (by unfold Passes; exact t)]
  · refine ((f.spoiled m y st).2.1 r.msg fun l hl => ⟨_, d l hl, ?_⟩).elim
    have := (i.records a _ _ h).2.1
    obtain ⟨msg, sl, dg⟩ := r
    cases this; cases hd; rfl
/-- The key under the locks is uniform, unless all locks are sent on the true view. -/
theorem lock_rare (good : g.Good) (i : Inv g N n j) (a : Slot S) (κ : K) (E : Hid S → Prop) (hE : ∀ h, E h → ∃ p ∈ j.spot h a, κ = p.key g)
    (known : ∀ G x r rq c w y, j.1.sets a.1 = some G → j.1.stores a = some x → Done G x (j.1.log.records a) r rq c → j.2.2 a = some w →
      x.settled = some (.signed y) → (¬ G.lowFirst → y.2 = some w.masks.1) → κ = lockSum G x r rq c →
      mean (unif (Hid S)) (fun h => ind (E h)) ≤ guess S) : mean (unif (Hid S)) (fun h => ind (E h)) ≤ guess S := by
  rcases spot_cases j a with e | ⟨G, x, e, e'⟩
  · exact never fun h c => by obtain ⟨p, hp, -⟩ := hE h c; rw [e] at hp; cases hp
  have f := i.tries a G e x e'
  by_cases d : ∃ r rq c, Done G x (j.1.log.records a) r rq c ∧ r.dg = x.dg
  · obtain ⟨r, rq, c, d, hd⟩ := d
    obtain ⟨w, hw, y, st, ps⟩ := i.done e e' d hd
    by_cases q : κ = lockSum G x r rq c
    · exact known G x r rq c w y e e' d hw st ps q
    refine never fun h u => ?_
    obtain ⟨p, hp, hk⟩ := hE h u
    rw [spot_some e e'] at hp; cases hp
    exact q (hk.trans (Spot.key_done good (i.known e e' _ _ _) d hd))
  let p : Spot S := ⟨⟨G, j.1.log.vector a.1, 0⟩, x, j.1.log.records a, (j.2.2 a).getD 0, 0⟩
  refine le_trans (mean_ind_mono _ (E' := fun h : Hid S => (p.at' (h.1 a.1, h.2 a)).key g = κ) fun h _ u => ?_)
    ((mean_parts a.1 a fun u => ind ((p.at' u).key g = κ)).trans_le
      ((Spot.key_rare good (i.known e e' 0 0 0) (fun r rq c dn hd => d ⟨r, rq, c, dn, hd⟩) κ).trans key_le_guess))
  obtain ⟨p', hp, hk⟩ := hE h u
  rw [spot_some e e'] at hp; cases hp
  refine Eq.trans ?_ hk.symm
  rcases gh : j.2.2 a with _ | w
  · have st : x.settled = none := by
      rcases st : x.settled with _ | y | ⟨m, y⟩
      · rfl
      · obtain ⟨-, w, hw, -⟩ := f.signed y st; cases gh.symm.trans hw
      · obtain ⟨-, -, -, w, hw, -⟩ := f.spoiled m y st; cases gh.symm.trans hw
    rcases rc : j.1.log.records a G.star with _ | ⟨r, rq, step⟩
    · simp only [Spot.key, p, rc]
    · cases ((f.waiting st).2 _ rc).2
      simp only [Spot.key, p, rc]
  · simp only [p, gh, Option.getD_some]
/-- The key of a check is known and its point is in the table, or it is uniform. -/
theorem tag_rare (good : g.Good) (i : Inv g N n j) {m G} (e : j.1.sets m = some G) (no : ¬ G.holds) (κ : Nine) :
    mean (unif (Hid S)) (fun h => ind (Hit g j h (.tag m κ))) ≤ ((q : ℝ≥0∞) ^ 9)⁻¹ := by
  have s := i.sets m G e
  have ring (h : Hid S) : j.ring h m = some ⟨G, j.1.log.vector m, h.1 m⟩ := by simp only [Ideal.ring, e, Option.map_some]
  by_cases ld : Loaded j.1.log m G
  · refine never fun h ⟨v, x, y⟩ => ?_
    obtain ⟨p, hp, ⟨-, c⟩, rfl⟩ := bind_ite x
    rw [ring] at hp; cases hp
    rw [Ring.key_loaded (p := ⟨G, j.1.log.vector m, h.1 m⟩) good s.star ld] at c
    subst c
    exact y (s.set no ld)
  let p : Ring S := ⟨G, j.1.log.vector m, 0⟩
  refine le_trans (mean_ind_mono _ (E' := fun h : Hid S => (p.at' (h.1 m)).key g = κ) fun h _ ⟨v, x, _⟩ => ?_)
    ((mean_set m fun u => ind ((p.at' u).key g = κ)).trans_le
      ((Ring.key_rare (p := p) good (s.loads.resolve_left no) ld κ).trans_eq (by rw [card_Nine, Nat.cast_pow])))
  obtain ⟨p', hp, ⟨-, c⟩, -⟩ := bind_ite x
  rw [ring] at hp; cases hp
  exact c.symm
/-- A read meets a hidden value, or the digest of the key of a check, with chance at most `guess`, and never if it comes early. -/
theorem hit_le (good : g.Good) (i : Inv g N n j) (z : Oracle S) :
    mean (unif (Hid S)) (fun h => ind (Hit g j h z)) + mean z.law (fun v => ind (TagClash j z v)) ≤
      if j.1.Early z then 0 else guess S := by
  have zero (h : ∀ v, ¬ TagClash j z v) : mean z.law (fun v => ind (TagClash j z v)) = 0 :=
    nonpos_iff_eq_zero.1 (mean_le _ fun v _ => (ind_neg (h v)).le)
  have none (h : ∀ u, j.dealt g u z = none) {b} : mean (unif (Hid S)) (fun h => ind (Hit g j h z)) ≤ b :=
    never fun u ⟨v, e, _⟩ => nomatch (h u).symm.trans e
  split_ifs with c
  · rw [zero fun v x => ?_, add_zero]
    · exact none (early_none c)
    · cases z <;> try exact x
      obtain ⟨G, hG, -⟩ := x
      cases c.symm.trans hG
  rcases z with ⟨a, k⟩ | ⟨a, k⟩ | _ | ⟨a, k, ct, d⟩ | ⟨a, κ⟩ | _ | ⟨m, κ⟩ | ⟨a, κ⟩ | ⟨a, κ, ct⟩ | ⟨a, κ, κ'⟩
  · rw [zero fun _ => id, add_zero]
    refine kw_rare i a k _ fun h ⟨v, e, no⟩ => ?_
    obtain ⟨p, hp, c, rfl⟩ := bind_ite e
    exact ⟨p, hp, c, fun w => no w.1⟩
  · rw [zero fun _ => id, add_zero]
    refine kw_rare i a k _ fun h ⟨v, e, no⟩ => ?_
    obtain ⟨p, hp, c, rfl⟩ := bind_ite e
    exact ⟨p, hp, c.1, fun w => no (w.2.1 c.2)⟩
  · rw [zero fun _ => id, add_zero]; exact none fun _ => rfl
  · rw [zero fun _ => id, add_zero]
    refine kw_rare i a k _ fun h ⟨v, e, no⟩ => ?_
    obtain ⟨p, hp, ⟨c1, c2, c3⟩, rfl⟩ := bind_ite e
    exact ⟨p, hp, c1, fun w => no (c2 ▸ c3 ▸ w.2.2)⟩
  · rw [zero fun _ => id, add_zero]
    refine lock_rare good i a κ _ (fun h ⟨v, e, _⟩ => (bind_ite e).imp fun p u => ⟨u.1, u.2.1.1⟩)
      fun G x r rq c w y e e' d hw st ps q => never fun h ⟨v, u, no⟩ => ?_
    obtain ⟨p, hp, k, rfl⟩ := bind_ite u
    rw [spot_some e e'] at hp; cases hp
    simp only [hw, Option.getD_some] at no
    exact no (q ▸ (i.tries a G e x e').released k.2 r rq c y.1 _ d (by rw [st, ← ps k.2]))
  · rw [zero fun _ => id, add_zero]; exact none fun _ => rfl
  rotate_left
  · rw [zero fun _ => id, add_zero]
    refine lock_rare good i a κ _ (fun h ⟨v, e, _⟩ => (bind_ite e).imp fun p u => ⟨u.1, u.2.1.1⟩)
      fun G x r rq c w y e e' d hw st ps q => never fun h ⟨v, u, no⟩ => ?_
    obtain ⟨p, hp, k, rfl⟩ := bind_ite u
    rw [spot_some e e'] at hp; cases hp
    simp only [hw, Option.getD_some] at no
    exact no (q ▸ ((i.tries a G e x e').unlocked k.2 r rq c y d st w hw).1)
  · rw [zero fun _ => id, add_zero]
    refine lock_rare good i a κ _ (fun h ⟨v, e, _⟩ => (bind_ite e).imp fun p u => ⟨u.1, u.2.1.1.1⟩)
      fun G x r rq c w y e e' d hw st ps q => never fun h ⟨v, u, no⟩ => ?_
    obtain ⟨p, hp, k, rfl⟩ := bind_ite u
    rw [spot_some e e'] at hp; cases hp
    exact no ((((i.tries a G e x e').unlocked k.1.2 r rq c y d st w hw).2 _ _).2 ⟨q, k.2⟩)
  · rw [zero fun _ => id, add_zero]
    refine lock_rare good i a κ _ (fun h ⟨v, e, _⟩ => (bind_ite e).imp fun p u => ⟨u.1, u.2.1.1.1⟩)
      fun G x r rq c w y e e' d hw st ps q => ?_
    have star := (i.sets _ G e).star
    by_cases op : x.opened
    · refine never fun h ⟨v, u, no⟩ => ?_
      obtain ⟨p, hp, k, rfl⟩ := bind_ite u
      rw [spot_some e e'] at hp; cases hp
      obtain ⟨r', rq', c', d', o⟩ := (i.tries a G e x e').freed op y st
      cases (d _ star).symm.trans (d' _ star)
      have kk : κ' = x.more.2 + ∑ l ∈ honest G.members, (x.mores l).2 :=
        k.2.trans (congrArg (x.more.2 + ·) (sum_congr rfl fun l _ => if_neg fun c => c.2 op))
      simp only [hw, Option.getD_some] at no
      exact no (q ▸ kk ▸ o w hw)
    let P (l : Party S) (u : Bits × K) : K := if l = G.star ∧ ¬ x.opened then u.2 else (x.mores l).2
    let f (u : TryHid S) : K := x.more.2 + ∑ l ∈ honest G.members, P l (u.2 l)
    refine le_trans (mean_ind_mono _ (E' := fun h : Hid S => f (h.2 a) = κ') fun h _ ⟨v, u, _⟩ => ?_)
      ((mean_try a fun u => ind (f u = κ')).trans_le (le_trans ?_ key_le_guess))
    · obtain ⟨p, hp, k, -⟩ := bind_ite u
      rw [spot_some e e'] at hp; cases hp
      exact k.2.symm
    refine mean_moved f (fun δ => (0, Pi.single G.star (0, δ))) (one_ne_zero (α := ZMod M)) (fun u δ => ?_) κ'
    rw [one_smul, add_assoc]
    refine congrArg (x.more.2 + ·) (sum_moved star P (fun m hm => ?_) ?_)
    · simp only [Prod.snd_add, Pi.add_apply, Pi.single_eq_of_ne hm, add_zero]
    · simp only [P, op, true_and, Bool.false_eq_true, not_false_eq_true, if_true, Prod.snd_add, Pi.add_apply, Pi.single_eq_same]
  obtain ⟨G, e⟩ := Option.ne_none_iff_exists'.1 c
  by_cases no : G.holds
  · rw [zero fun v ⟨G', hG, x, _⟩ => x (Option.some.inj (e.symm.trans hG) ▸ no), add_zero]
    exact none fun u => by simp only [Ideal.dealt, Ideal.ring, e, Option.map_some, Option.bind_some, no, not_true, false_and, if_false]
  rw [guess, if_pos ((i.sets m G e).loads.resolve_left no), add_comm]
  refine add_le_add ?_ (tag_rare good i e no κ)
  refine (mean_ind_mono _ (E' := (· = G.dg)) fun v _ ⟨G', hG, _, x⟩ => Option.some.inj (e.symm.trans hG) ▸ x).trans ?_
  exact (mean_ind_eq _ _).trans_le ((unif_apply _).trans inv_Bits).le
end DealtWrap.LowFirst
