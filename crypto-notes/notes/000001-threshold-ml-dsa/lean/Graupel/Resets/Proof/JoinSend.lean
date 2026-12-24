import Graupel.Resets.Proof.JoinTotals
/-! # The join under copies: padded messages -/
noncomputable section
namespace Graupel.Resets.Wide.Scene
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law run_value)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls
open Graupel.Falls.Wide.Scene (Low Tossed)
variable {E : Evaluator} {G : Scene E} {m m' M : Memory E} {w : Left E} {s : Store E} {t : Low} {x : Input E} {j : Party}

theorem left_alone {read : Edge → Above Pads} (n j) : G.L.run (Up.among read n (insert j ∅) j) 0 :=
  G.L.same (G.L.map _ (G.L.each (v := fun _ => 0) fun k => by rw [if_neg (by simp)]; exact G.L.ret 0)) (by simp [Up.signed])
/-- The record after j sent on x. -/
abbrev sent (G : Scene E) (b : Book (Input E)) (x : Input E) (j : Party) := b.send (Falls.Wide.Input.name G.P) G.P.among x j
theorem touch_none {b : Book (Input E)} (h : b.marked = ∅) (h' : ∀ x, b.out x = ∅) (x y) :
    (b.touch (Falls.Wide.Input.name G.P) G.P.among x).out y = ∅ := by rw [Book.touch_out, h, h', empty_inter, ite_self]
theorem J.send {π : Ideal E} {v : Party → Pads} {t₁ : Low} (e0 : π.1.marked = ∅) (e1 : ∀ x, π.1.out x = ∅)
    (e2 : π.1.sent x = M.book.sent x) (last : M.Last G.P x j → j ∈ G.P.among x ∧
      (∀ k ∈ (G.P.among x).erase j, s.inner x k = v k + π.2.2 x k) ∧ lawWith G.right (total G.P M x) t = .pure (∑ k ∈ G.P.among x, v k, t₁)) :
    G.J t (padding G.P (.pad x j) π) (s.send G.P M x j) fun a b t' => ∃ y, b.1 = v j + (a.1 + G.P.toward x j) ∧
      a.2 = (G.sent π.1 x j, π.2.1, update π.2.2 x (update (π.2.2 x) j y)) ∧
      b.2 = { s with inner := update s.inner x (update (s.inner x) j (v j + y)) } ∧ t' = if M.Last G.P x j then t₁ else t := by
  have h0 := touch_none (G := G) e0 e1 x x
  have h1 : (π.1.touch (Falls.Wide.Input.name G.P) G.P.among x).honest G.P.among x = G.P.among x := by rw [Book.honest, h0, sdiff_empty]
  have h2 : (π.1.touch (Falls.Wide.Input.name G.P) G.P.among x).Last G.P.among x j ↔ M.Last G.P x j := by
    rw [Book.Last, h1, Book.touch_sent, e2]; rfl
  refine J.mapLeft ?_
  simp only [Pad.idealHost, Store.send, h0, h1, h2]
  by_cases c : M.Last G.P x j
  · obtain ⟨l, inner, law⟩ := last c
    simp only [if_pos c]
    refine .left (G.L.ret _) (.right (b := v j + -∑ k ∈ (G.P.among x).erase j, π.2.2 x k) (w' := t₁) ?_
      (.both (G.L.map _ (left_alone ..)) ((G.R _).ret _) ⟨_, by simp only [add_zero, add_assoc], rfl, rfl, rfl⟩))
    rw [lawWith_map, law, PMF.pure_map, ← add_sum_erase _ _ l, sum_congr rfl inner, sum_add_distrib]
    exact congrArg (fun v => PMF.pure (v, t₁)) (by rw [← sub_sub, add_sub_cancel_right, sub_eq_add_neg])
  · simp only [if_neg c]
    exact .shift (Equiv.addLeft (v j)) fun y => .both (G.L.map _ (left_alone ..)) ((G.R _).ret _)
      ⟨y, by simp only [add_zero, add_assoc, Equiv.coe_addLeft], rfl, rfl, rfl⟩
/-- The relation on inner pads after a message. -/
theorem inner_send {I I' v : Input E → Party → Pads} {b : Book (Input E)} {y}
    (old : ∀ z : Input E, z.masked ≠ .w → ∀ k ∈ b.sent z, I z k = v z k + I' z k) :
    ∀ z : Input E, z.masked ≠ .w → ∀ k ∈ (G.sent b x j).sent z,
      update I x (update (I x) j (v x j + y)) z k = v z k + update I' x (update (I' x) j y) z k := by
  intro z n k u
  by_cases c : z = x ∧ k = j
  · obtain ⟨rfl, rfl⟩ := c; simp
  have u' : k ∈ b.sent z := by
    rw [Book.send_sent] at u; split_ifs at u with d
    exacts [d ▸ (mem_insert.1 u).resolve_left fun e => c ⟨d, e⟩, u]
  have := old z n k u'
  by_cases d : z = x
  · subst d; simpa [update_of_ne fun e => c ⟨rfl, e⟩] using this
  · simpa [update_of_ne d] using this
/-- The parts of the invariant that a message leaves alone. -/
theorem Inv.pads (z : G.Inv m w s t) (st : Step G.P m m') {π I t'} (e1 : m'.slot = m.slot) (e2 : ∀ j B a, m'.at' j B a = m.at' j B a)
    (e3 : m'.opened = m.opened) (e4 : m'.opener = m.opener) (e5 : m'.settled = m.settled) (e6 : m'.listed = m.listed)
    (e7 : m'.steered = m.steered) (e8 : m'.asked = m.asked) (e9 : m'.born = m.born) (book : π.1 = m'.book)
    (inner : ∀ x : Input E, x.masked ≠ .w → ∀ k ∈ m'.book.sent x, I x k = G.worth m' x k + π.2.2 x k)
    (b : t'.1.blocks = t.1.blocks) (k : t'.1.kept = t.1.kept) (f : G.Flags m' s.tossed t') :
    G.Inv m' { w with pads := π } { s with inner := I } t' := by
  have r := z.good.grows st
  exact ⟨z.good.step st, z.shows.step z.good st, z.sealed.calm r e1 (fun _ _ _ _ h => e2 .. ▸ h) e3 e4 e5 e6,
    { z.tied with book := book, inner := inner }, b ▸ z.blocks.grows r fun _ h => .inl (e9 ▸ h),
    k ▸ z.picks.grows z.good r e5 (fun _ _ _ _ _ _ => id) e7 fun h => .inl (e8 ▸ h), f⟩
theorem closed_send {b : Book (Input E)} {z} (n : z ≠ x) (e : m'.book = G.sent b x j) (c : m'.Closed G.P z) :
    z ∈ b.seen ∧ G.P.among z ⊆ b.sent z := by
  obtain ⟨c1, c2⟩ := c
  rw [e] at c1 c2
  rw [Book.send_sent, if_neg n] at c2
  exact ⟨((Book.send_seen ..).1 c1).resolve_left n, c2⟩
theorem last_closed {b : Book (Input E)} (e : m'.book = G.sent b x j) : m'.Closed G.P x ↔ (G.P.among x).erase j ⊆ b.sent x := by
  rw [Memory.Closed, e, Book.send_sent, if_pos rfl, subset_insert_iff]
  exact and_iff_right ((Book.send_seen ..).2 (.inl rfl))

/-! ## An input closes -/
/-- The state below after a sum. -/
def After (G : Scene E) (m' : Memory E) (c : Tossed) (t t' : Low) : Prop := t'.1.blocks = t.1.blocks ∧ t'.1.kept = t.1.kept ∧ G.Flags m' c t'
/-- No sum of the kind of x was given under its name, if x closes in this step. -/
theorem not_given (g : Good G.P m') (r : Grows m m') (cl : m'.Closed G.P x) (n : ¬ m.Closed G.P x) :
    ¬ ∃ y : Input E, y.masked = x.masked ∧ G.name x.batch x.attempt = G.name y.batch y.attempt ∧ m.Closed G.P y :=
  fun ⟨_, k, e, c⟩ => n (closed_eq g cl (closed_grows c r) k.symm e ▸ c)
theorem closed_ne (g : Good G.P m) (cl : m.Closed G.P x) : (G.P.among x).Nonempty :=
  let ⟨k, l⟩ := g.pads.used _ cl.1; ⟨k, (g.pads.sent _ k l).1⟩
variable {W : Content E} {o : Seeds} {a : Attempt} {ct : Ciphertext} {v' : ByAttempt (Fin P4)}
theorem closing_value (z : G.Inv m w s t) (g : Good G.P m') (r : Grows m m') (lv : ∀ z, m'.live z = m.live z) (e : m'.count = m.count)
    (cl : m'.Closed G.P (.value W o a ct)) (n : ¬ m.Closed G.P (.value W o a ct))
    (new : ∀ x : Input E, x.masked = .response → m'.Closed G.P x → m.Closed G.P x) : ∃ t₁, G.After m' s.tossed t t₁ ∧
    lawWith G.right (total G.P M (.value W o a ct)) t = .pure (∑ k ∈ G.hon W.toFixed, G.worth m (.value W o a ct) k, t₁) := by
  have sent (k) (q : k ∈ G.hon W.toFixed) : ∃ y, m.live ⟨k, W, o, a⟩ = some y ∧ y.onValue G.P = .value W o a ct :=
    let ⟨y, d, e, _⟩ := (g.pads.sent _ k (cl.2 q)).2; ⟨y, (lv _).symm.trans d, e⟩
  obtain ⟨h, Y, u⟩ := z.shared (closed_ne g cl) fun k q => let ⟨_, d, _⟩ := sent k q; Option.isSome_of_mem d
  obtain ⟨L, hL, law⟩ := total_value (M := M) g r z.flags u (closed_ne g cl)
    (fun k q => by obtain ⟨y, d, e⟩ := sent k q; cases d.symm.trans (u.live k q); exact e) cl.1
    fun q => not_given g r cl n (z.flags.told _ q)
  refine ⟨_, ?_, law⟩
  exact ⟨rfl, rfl, z.flags.tell r e new (x := .value W o a ct) hL rfl cl⟩
theorem closing_response (z : G.Inv m w s t) (g : Good G.P m') (r : Grows m m') (lv : ∀ z, m'.live z = m.live z) (e : m'.count = m.count)
    (cl : m'.Closed G.P (.response W o v' a ct)) (n : ¬ m.Closed G.P (.response W o v' a ct))
    (new : ∀ x : Input E, x.masked = .response → m'.Closed G.P x → x = .response W o v' a ct ∨ m.Closed G.P x)
    (hM : G.keys M W o v' a = G.keys m W o v' a) : ∃ t₁, G.After m' s.tossed t t₁ ∧ t₁.1.locked = t.1.locked ∧
    lawWith G.right (total G.P M (.response W o v' a ct)) t = .pure (∑ k ∈ G.hon W.toFixed, G.worth m (.response W o v' a ct) k, t₁) := by
  have sent (k) (q : k ∈ G.hon W.toFixed) : ∃ y, m.live ⟨k, W, o, a⟩ = some y ∧ y.onResponse G.P v' = .response W o v' a ct ∧
      y.onLock G.P v' ((v' a).getD 0) ∈ m'.book.seen := by
    obtain ⟨y, d, e, c⟩ := (g.pads.sent _ k (cl.2 q)).2
    obtain ⟨l', hl⟩ := Option.isSome_iff_exists.1 (g.chain.closed c).2
    exact ⟨y, (lv _).symm.trans d, e, by rw [show v' a = some l' from hl]; exact g.pads.seen (g.pads.closed c d hl).1⟩
  have all (k) (q : k ∈ G.hon W.toFixed) : (m.live ⟨k, W, o, a⟩).isSome := let ⟨_, d, _⟩ := sent k q; Option.isSome_of_mem d
  obtain ⟨h, Y, u⟩ := z.shared (closed_ne g cl) all
  have both (k) (q : k ∈ G.hon W.toFixed) : (Y k).onResponse G.P v' = .response W o v' a ct ∧
      (Y k).onLock G.P v' ((v' a).getD 0) ∈ m'.book.seen := by obtain ⟨y, d, e⟩ := sent k q; cases d.symm.trans (u.live k q); exact e
  obtain ⟨L, hL, law⟩ := total_response (M := M) g r z.flags u (fun k q => (both k q).1) cl.1 (fun k q => (both k q).2)
    (Option.not_isSome_iff_eq_none.1 fun q => let ⟨_, q⟩ := Option.isSome_iff_exists.1 q
      let ⟨W', o', v'', a', ct', a1, a2, _⟩ := z.flags.sealed _ _ q; not_given g r cl n ⟨.response W' o' v'' a' ct', rfl, a1, a2⟩) hM
  refine ⟨_, ?_, ?_, law⟩
  exacts [⟨rfl, rfl, z.flags.seal r e new hL cl all⟩, rfl]
/-- The lock closes, in a memory m that holds all steps so far, and with the facts on picks from the state t₀. -/
theorem closing_lock {t₀ hs m₀} (z : G.Inv m₀ w s t₀) (g : Good G.P m) (r : Grows m₀ m) (lv : ∀ z, m.live z = m₀.live z)
    (f : G.After m s.tossed t₀ t) (cl : m.Closed G.P (.lock W o v' a ct hs)) (nt : ¬ t.1.locked (G.name W.toFixed a))
    (fr : (∀ k ∈ G.hon W.toFixed, ∃ y ∈ m.live ⟨k, W, o, a⟩, frees G.P G.dealt y ((v' a).getD 0)) → W.μ ∈ m.freed) :
    ∃ t₁, G.After m s.tossed t₀ t₁ ∧
    lawWith G.right (total G.P M (.lock W o v' a ct hs)) t = .pure (∑ k ∈ G.hon W.toFixed, G.worth m (.lock W o v' a ct hs) k, t₁) := by
  have ne : (G.hon W.toFixed).Nonempty := closed_ne g cl
  have sent (k) (q : k ∈ G.hon W.toFixed) : ∃ y, m.live ⟨k, W, o, a⟩ = some y ∧ y.onLock G.P v' ((v' a).getD 0) = .lock W o v' a ct hs ∧
      k ∈ m.book.sent (y.onResponse G.P v') := by
    obtain ⟨y, d, l', hl, e, c⟩ := (g.pads.sent _ k (cl.2 q)).2
    exact ⟨y, d, by rw [show v' a = some l' from hl]; exact e, (g.pads.closed c d hl).2⟩
  obtain ⟨h, Y, u₀⟩ := z.shared ne fun k q => let ⟨_, d, _⟩ := sent k q; Option.isSome_of_mem ((lv _).symm.trans d)
  have u : Shared G m t W o a h Y :=
    ⟨f.2.1 ▸ u₀.kept, u₀.set, by rw [f.2.2.fallen, ← z.flags.fallen, u₀.honest], u₀.τ,
      u₀.sum.trans (sum_congr rfl fun k q => (first_grows r (let ⟨_, _, d, _⟩ := Memory.live_eq.1 (u₀.live k q); Option.isSome_of_mem d)).symm),
      u₀.mu, fun k q => (lv _).trans (u₀.live k q), u₀.data⟩
  have one (k) (q : k ∈ G.hon W.toFixed) : (Y k).onLock G.P v' ((v' a).getD 0) = .lock W o v' a ct hs ∧
      k ∈ m.book.sent (.response W o v' a (G.P.T.ctResponse h.c)) := by
    obtain ⟨y, d, e, c⟩ := sent k q
    cases d.symm.trans (u.live k q)
    obtain ⟨-, -, d3, -, -, d6, d7, d8⟩ := u.data k q
    rw [Falls.Wide.Live.onResponse, d3, d6, d7, d8] at c
    exact ⟨e, c⟩
  have cz : m.Closed G.P (.response W o v' a (G.P.T.ctResponse h.c)) :=
    ⟨let ⟨j, l⟩ := ne; g.pads.seen (one j l).2, fun k q => (one k q).2⟩
  obtain ⟨K, sealed⟩ := Option.isSome_iff_exists.1 (f.2.2.closed _ rfl cz)
  obtain ⟨W', o', v'', a', ct', e', cl', hk⟩ := f.2.2.sealed _ _ sealed
  cases closed_eq g cz cl' rfl e'
  obtain ⟨L, hL, law⟩ := total_lock (M := M) g f.2.2 u ne (fun k q => (one k q).1) cl.1 nt sealed fun k q => by
    obtain ⟨y, d1, d2⟩ := hk k q
    cases d1.symm.trans (u.live k q)
    rw [d2, (one k q).1]
  refine ⟨_, ?_, law⟩
  refine ⟨f.1, f.2.1, f.2.2.lock (x := .lock W o v' a ct hs) hL rfl cl ?_⟩
  split_ifs with q; exacts [List.cons_subset.2 ⟨fr fun k l => ⟨_, u.live k l, q k l⟩, f.2.2.freed⟩, f.2.2.freed]

theorem goal_tell (p) : G.Goal (.tell p) := fun m w s t l z => by
  simp only [Code.serve, freed_live]
  split
  · exact z.no _
  swap; · exact z.no _
  rename_i y n e
  refine J.ite Iff.rfl (fun _ => z.spoiled _) fun g => ?_
  obtain ⟨d1, d2, d3, d4, d5, -⟩ := live_data e
  obtain ⟨⟨j, str, B, a, b⟩, W, o, c⟩ := y
  obtain ⟨j', W', o', a'⟩ := p
  dsimp only at d1 d2 d3 d4 d5; subst d1 d2 d3 d4 d5
  set y : Live E := ⟨⟨j, str, W.toFixed, a, b⟩, W, o, c⟩
  set x := y.onValue G.P
  let next (v : ValueShare) : Memory E := { m.send G.P x j with told := update m.told ⟨j, W, o, a⟩ (some v) }
  have st (v) : Step G.P m (next v) := .tell v n e g
  have r := z.good.grows (st 0); have g' := z.good.step (st 0)
  have jH : j ∈ G.P.among x := z.good.honest e
  have new (x) (k : x.masked = .response) (c : (next 0).Closed G.P x) : m.Closed G.P x := closed_send (by rintro rfl; cases k) rfl c
  obtain ⟨t₁, law, k⟩ : ∃ t₁, (m.Last G.P x j → lawWith G.right (total G.P { m with freed := l } x) t =
      .pure (∑ k ∈ G.P.among x, G.worth m x k, t₁)) ∧ G.After (next 0) s.tossed t (if m.Last G.P x j then t₁ else t) := by
    by_cases c : m.Last G.P x j
    swap; · exact ⟨t, (absurd · c), by rw [if_neg c]; exact ⟨rfl, rfl, z.flags.grows r (fun _ _ => id) rfl new⟩⟩
    obtain ⟨t₁, a1, a2⟩ := closing_value (M := { m with freed := l }) z g' r (fun _ => rfl) rfl ((last_closed rfl).2 c)
      (fun q => (Book.send_bad g'.pads.calm).2.2.2.1 (q.2 jH)) new
    exact ⟨t₁, fun _ => a2, by rwa [if_pos c]⟩
  refine J.map (mid := fun a b t' => a.1 = b.1 ∧ ∀ v, G.Inv (next v) a.2 b.2 t') (J.left (run_value (fun z _ => G.left_read z) rfl)
    (J.map (J.send (M := { m with freed := l }) (v := G.worth m x) (z.tied.book ▸ z.good.pads.marked) (z.tied.book ▸ z.good.pads.out)
      (by rw [z.tied.book]) fun c => ⟨jH, fun k q => z.tied.inner x nofun k (c q), law c⟩) ?_))
    fun _ _ _ q => .inr ⟨by rw [q.1], ⟨l, by rw [q.1]; rfl⟩, q.2 _⟩
  rintro ⟨p, _⟩ ⟨_, _⟩ _ ⟨u, rfl, rfl, rfl, rfl⟩
  refine ⟨by simp only [worth, x, Falls.Wide.Live.onValue, y, e]; rfl, fun v => ?_⟩
  exact z.pads (st v) rfl (fun _ _ _ => rfl) rfl rfl rfl rfl rfl rfl rfl (by rw [z.tied.book]; rfl)
    (inner_send (v := G.worth m) z.tied.inner) k.1 k.2.1 { k.2.2 with }
end Graupel.Resets.Wide.Scene
