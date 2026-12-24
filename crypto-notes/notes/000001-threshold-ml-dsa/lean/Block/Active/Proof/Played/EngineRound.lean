import Block.Active.Proof.Played.EngineLayer
/-! # One round of the relay -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire.Played
open MoulinUnaided.EngineWire
open Moulin.Engine (distM)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function MoulinUnaided.Played
open MoulinBlock.Engine.Witness.Enter (Hops landed tagged sentOf crew echoAt echoAt_one echoAt_spec Deaf common_congr)
open Witness (echoOf view' entryFor entryFor_map bodies tagsFor sumFor)
variable {G : Setup} {F : Face G} {Γ : Suite G} (W : Way F Γ) (w₀ : Spot Γ) (ts : Set (Task G)) (t : Task G)
attribute [local irreducible] ZMod

abbrev Spot.len (x : Spot Γ) : ℕ := x.h.runs.length
def listedOf (y : Option (Message Γ)) : List ℕ := y.elim [] (·.listed)
/-- Run `c` of the session, at party `j`, holds the replies `cs`, stopped at `r` and listed `x`. -/
def Placed (cs : List (Common G)) (giv : Dealt) (r : Stop G) (x : List ℕ) (st : Spot Γ) (c : ℕ) (j : Party G) : Prop :=
  (∃ a, st.h.runs[w₀.len + c]? = some (landed a r) ∧ a.party = j ∧ a.dg = (t, cs) ∧ a.given = giv) ∧
    st.D.nonces (w₀.len + c) = some (nonces t w₀.len) ∧ (outEcho t j r = some .one → st.h.own (w₀.len + c) = (sentOf r).dealing j) ∧
    st.D.listed (w₀.len + c) = x ∧ st.b.runs[w₀.len + c]? = some (j, t) ∧
    (j ∈ t.old → st.b.ready.lookup (w₀.len + c) = if cs = [] then some (nonces t w₀.len, x) else none)
/-- The session added `k` runs, of which `k'` got their nonces, and left the earlier runs alone. -/
structure Grown (k k' : ℕ) (st : Spot Γ) : Prop where
  len : st.len = w₀.len + k
  low : ∀ c < w₀.len, st.h.runs[c]? = w₀.h.runs[c]?
  passed : st.h.passed = w₀.h.passed
  book : st.b.runs.length = w₀.len + k
  named : st.b.named = N₀
  high : ∀ c ≥ w₀.len + k', st.b.ready.lookup c = none ∧ st.D.nonces c = none
def Past (n : ℕ) (h : Party G) (k : ℕ) (e : Echo) : Prop := ∃ i < k, echoAt t n h i = some e
structure Board (n : ℕ) (h : Party G) (giv : Party G → Dealt) (r : Party G → Stop G) (z : Stage Γ) (st : Spot Γ) : Prop where
  grown : Grown w₀ (crowd t).length (crowd t).length st
  flat : Flat st.u fun s _ => s.1.1 ∈ ts ∨ s.1.1 = t ∧ Past t n h z.cs.length s.2
  zero : Zero (t, z.cs)
  name : z.cs ≠ [] → nameOf (t, z.cs) = (t, nonces t w₀.len)
  first : z.cs = [] → ∀ j, listedOf (z.y j) = if j ∈ t.old ∪ t.new then List.replicate 8 0 else []
  said : ∀ j ∈ t.old ∪ t.new, z.y j = some (expected W (t, z.cs) j (r j) (listedOf (z.y j))) ∧
    (outEcho t j (r j) = some .final → listedOf (z.y j) = [])
  own : ∀ j, z.own j = if j ∈ (t.old ∪ t.new) ∩ G.C then r j else .inl none
  seat : ∀ c j, (crowd t)[c]? = some j → Placed w₀ t z.cs (giv j) (r j) (listedOf (z.y j)) st c j
  seed : Past t n h z.cs.length .two → ∀ ρ ∈ t.to, st.D.seeded (ρ, earlier (view' w₀.h) + 1) = some 0
/-- The common part of the relay's reply. -/
def reply (Ly : Layout G) (z : Stage Γ) : Common G :=
  Γ.fill t ⟨Engine.Witness.common t Ly (bodies z.y), nonces t w₀.len, fun j => listedOf (z.y j), 0⟩
/-- The reply of the honest coordinator, with the cells `H`, and with no points for a party that receives none. -/
def got (x : Got G) (H : Fin 728 → Cell → Moulin.Fp) (j : Party G) : Got G := { x with held := H, given := if j ∈ t.new then x.given else 0 }
variable {W w₀ ts t}
theorem Placed.keep {cs giv r x c j} {st st' : Spot Γ} (h : Placed w₀ t cs giv r x st c j)
    (h1 : st'.h.runs[w₀.len + c]? = st.h.runs[w₀.len + c]?) (h2 : st'.D.nonces (w₀.len + c) = st.D.nonces (w₀.len + c))
    (h3 : st'.h.own (w₀.len + c) = st.h.own (w₀.len + c)) (h4 : st'.D.listed (w₀.len + c) = st.D.listed (w₀.len + c))
    (h5 : st'.b.runs[w₀.len + c]? = st.b.runs[w₀.len + c]?) (h6 : st'.b.ready.lookup (w₀.len + c) = st.b.ready.lookup (w₀.len + c)) :
    Placed w₀ t cs giv r x st' c j := by unfold Placed; rwa [h1, h2, h3, h4, h5, h6]
theorem mem_honest {S : Finset (Party G)} {j} : j ∈ honest S ↔ j ∈ S \ G.C := mem_sort _
theorem mem_crowd {j} : j ∈ crowd t ↔ j ∈ (t.old ∪ t.new) \ G.C := by
  simp only [crowd, List.mem_append, mem_honest, mem_sdiff, mem_union]; tauto
theorem crowd_nodup : (crowd t).Nodup := List.nodup_append.2 ⟨sort_nodup .., sort_nodup .., fun _ a _ b e =>
  (mem_sdiff.1 (mem_sdiff.1 (mem_honest.1 b)).1).2 (e ▸ (mem_sdiff.1 (mem_honest.1 a)).1)⟩
theorem crowd_head {h} (hh : (honest t.old).head? = some h) : (crowd t)[0]? = some h := by
  rw [← List.head?_eq_getElem?, crowd, List.head?_append, hh]; rfl
theorem head_old {h} (hh : (honest t.old).head? = some h) : h ∈ t.old := (mem_sdiff.1 (mem_honest.1 (List.mem_of_mem_head? hh))).1
theorem mem_bought {j} : j ∈ bought t ↔ j ∈ (t.old ∪ t.new) ∩ G.C := mem_sort _
theorem echo_head {n} {i h : Party G} (ho : h ∈ t.old) {k e} (he : echoAt t n i k = some e) : echoAt t n h k = some e := by
  unfold echoAt at he ⊢; split_ifs at he ⊢ <;> simp_all
theorem echo_once {n} {h : Party G} {i k e} (h1 : echoAt t n h i = some e) (h2 : echoAt t n h k = some e) : i = k := by
  unfold echoAt at h1 h2
  split_ifs at h1 h2 <;> cases h1 <;> cases h2 <;> omega
theorem expected_body (d j r x) : (expected W d j r x).body = (sentOf r).body ∧ (expected W d j r x).listed = x := by
  unfold expected; split <;> exact ⟨rfl, rfl⟩
theorem Board.tags {n h giv r z st} (B : Board W w₀ ts t n h giv r z st) {i j e} (hi : i ∈ t.old ∪ t.new) (hj : j ∈ (t.old ∪ t.new).erase i)
    (he : outEcho t j (r j) = some e) : tagsFor t z.y i j = (fl W (.inl (e, j, i, between j i (t, z.cs), listedOf (z.y j)))).1 ∧
      (e = .one → j ∈ t.old → i ∈ t.new → (z.y j).elim 0 (fun m => entryFor t.new j i m.sealed 0) =
        (sentOf (r j)).dealing i + (fl W (.inr (nameOf (t, z.cs), j, i))).2) := by
  have e' := (B.said j (mem_of_mem_erase hj)).1
  have ne := (ne_of_mem_erase hj).symm
  generalize listedOf (z.y j) = x at e' ⊢
  simp only [tagsFor, e', Option.elim_some, expected, he]
  exact ⟨entryFor_map (mem_erase.2 ⟨ne, hi⟩) _ _, fun q o n => by rw [if_pos ⟨q, o⟩]; exact entryFor_map (mem_erase.2 ⟨ne, n⟩) _ _⟩
theorem lookup_filter {β : Type} (l : List (ℕ × β)) (c c' : ℕ) :
    (l.filter (·.1 ≠ c)).lookup c' = if c' = c then none else l.lookup c' := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨a, y⟩ := x
    by_cases q : a = c <;> by_cases q' : c' = a <;> simp_all [List.lookup_cons, beq_false_of_ne]
    exact fun _ _ _ h e => h e.symm
theorem Grown.take {k k' st} (g : Grown w₀ k k' st) : st.h.runs.take w₀.len = w₀.h.runs := List.ext_getElem? fun i => by
  rw [List.getElem?_take]
  split_ifs with hi
  exacts [g.low i hi, (List.getElem?_eq_none (not_lt.1 hi)).symm]
variable (W t) in
def Keys (o : ℕ) : Prop := ∀ i ∈ (t.old ∪ t.new) \ G.C, ∀ j ∈ (t.old ∪ t.new) \ G.C, i < j → W.ok (keyOf (t, nonces t o) i j, i, j)
theorem fine {o} (hok : Keys W t o) {cs} (hn : nameOf (t, cs) = (t, nonces t o)) : Fine W (t, cs) := fun i hi j hj ne => by
  rw [hn]
  rcases lt_or_gt_of_ne ne with l | l
  · rw [min_eq_left l.le, max_eq_right l.le]; exact hok i hi j hj l
  · rw [min_eq_right l.le, max_eq_left l.le, keyOf_comm]; exact hok j hj i hi l
theorem Go_ite {β γ : Type} {c : Prop} [Decidable c] {p q : Player F Γ β} {f : β → Player F Γ γ} {a b a' y y'}
    (g : Mv W (if c then p else q) a y a') (g' : Mv W (f y) a' y' b) : Mv W (if c then p >>= f else q >>= f) a y' b := by
  split_ifs at g ⊢ <;> exact g.bind g'
theorem play_round {Ly n h giv r r' z st} {H : Party G → Fin 728 → Cell → Moulin.Fp} (new : t ∉ ts) (hS : #(t.old ∪ t.new) ≤ 256)
    (hh : (honest t.old).head? = some h) (hok : Keys W t w₀.len) (B : Board W w₀ ts t n h giv r z st)
    (hH : ∀ j ∈ t.old ∪ t.new, H j = if z.cs = [] ∧ j ∈ t.old then cells (share W (t, [bare (reply w₀ t Ly z)]) j)
      else Engine.Witness.held t Ly (bodies z.y) j)
    (hr : ∀ j ∈ t.old ∪ t.new, ∃ m q, r j = .inr (m, q) ∧ m.echo = echoAt t n j z.cs.length ∧ Deaf (j ∈ t.old) m.echo q ∧
      Hops (q (got t (Engine.Witness.relay t Ly 0 (fun i => sentOf (r i)) j) (H j) j)) (r' j) ∧ r' j ≠ .inl none) (i₀) :
    ∃ z' st', Mv W (round W.Φ t w₀.len F Ly z i₀) st z' st' ∧ z'.cs = reply w₀ t Ly z :: z.cs ∧
      z'.signs = (if z.cs.length = 1 then (Engine.Witness.relay t Ly 0 (fun i => sentOf (r i)) h).coin.1.2 else z.signs) ∧ Board W w₀ ts t n h (fun j =>
      if z.cs.length = 1 then (got t (Engine.Witness.relay t Ly 0 (fun i => sentOf (r i)) j) (H j) j).given else giv j) r' z' st' := by
  obtain ⟨cs, y, own, sg⟩ := z
  dsimp only at hH hr ⊢
  have ho := head_old hh
  have hb : ∀ j ∈ t.old ∪ t.new, bodies y j = (sentOf (r j)).body := fun j hj => by
    rw [bodies, show y j = _ from (B.said j hj).1]; exact (expected_body ..).1
  let v : Coins G × Coin := (((t.old.sort (· ≤ ·)).head?.bind fun i => (sentOf (r i)).coin).getD (0, 0, 1, 0), 0)
  let P (s : Name G × Echo) (v' : Coins G × Coin) : Prop :=
    s.1.1 ∈ ts ∨ s.1.1 = t ∧ (Past t n h cs.length s.2 ∨ echoAt t n h cs.length = some s.2 ∧ v' = v)
  set b := reply w₀ t Ly ⟨cs, y, own, sg⟩ with eb
  set R := Engine.Witness.relay t Ly 0 fun i => sentOf (r i) with eR
  have nm : nameOf (t, b :: cs) = (t, nonces t w₀.len) := by
    rcases cs with _ | ⟨c₀, cs⟩; exacts [rfl, B.name nofun]
  have eo {i e} (he : echoAt t n i cs.length = some e) (j) (hj : j ∈ e.senders t) : outEcho t j (r j) = some e := by
    obtain ⟨m', k', e', hm', -⟩ := hr j (sender_mem hj)
    rw [e', outEcho, hm', echoAt_spec he j hj]; exact if_pos (decide_eq_true hj)
  have hv {i} (e) (he : echoAt t n i cs.length = some e) : (∀ v', P (nameOf (t, cs), e) v' → v' = v) ∧ P (nameOf (t, cs), e) v :=
    ⟨fun v' q => q.elim (fun q => (new q).elim) fun q => q.2.elim (fun ⟨i, hi, q⟩ => absurd (echo_once q (echo_head ho he)) hi.ne) (·.2),
      .inr ⟨rfl, .inr ⟨echo_head ho he, rfl⟩⟩⟩
  have hop (j) (hj : j ∈ t.old ∪ t.new) {m q} (e : r j = .inr (m, q)) (x c) (hx : m.echo = some .one → x = (got t (R j) (H j) j).given)
      (hc : j ∈ t.old → m.echo ≠ none → m.echo ≠ some .four → c = v.1) :
      Hops (q ⟨b.body, H j, x, c, if m.echo = some .four then v.2 else 0, none⟩) (r' j) := by
    obtain ⟨m', q', e', -, hd, hk, -⟩ := hr j hj
    cases e.symm.trans e'
    rw [← hd.apply (got t (R j) (H j) j) (c := c) hx fun h1 h2 h3 => by
      obtain ⟨e', he⟩ := Option.ne_none_iff_exists'.1 h2
      rw [hc h1 h2 h3]; simp [got, eR, Engine.Witness.relay, e, he, v, show (sentOf (.inr (m, q))).echo = m.echo from rfl]] at hk
    refine (congrArg (fun x => Hops (q x) (r' j)) ?_).mpr hk
    rw [Got.mk.injEq]
    exact ⟨common_congr hb, rfl, rfl, rfl, by simp [got, eR, Engine.Witness.relay, v], rfl⟩
  have sums {j} (hj : j ∈ t.old ∪ t.new) (n' : j ∈ t.new) (q : echoAt t n j cs.length = some .one) :
      sumFor t y j = ∑ i ∈ t.old.erase j, ((sentOf (r i)).dealing j + (fl W (.inr (nameOf (t, cs), i, j))).2) :=
    sum_congr rfl fun i hi => have o := mem_union_left t.new (mem_of_mem_erase hi)
      (B.tags hj (mem_erase.2 ⟨ne_of_mem_erase hi, o⟩) (eo q i o)).2 rfl (mem_of_mem_erase hi) n'
  have whole (j) {x : Dealt} (hx : j ∈ t.old → x = (sentOf (r j)).dealing j) :
      ∑ i ∈ t.old.erase j, (sentOf (r i)).dealing j + (if j ∈ t.old then x else 0) = (R j).given := by
    split_ifs with o
    · rw [hx o, sum_erase_add _ _ o]; rfl
    · rw [erase_eq_of_notMem o, add_zero]; rfl
  refine Exists.elim (play_turn (W := W) (l := crowd t) crowd_nodup none (fun c i => move (.reply (w₀.len + c) b
      (Engine.Witness.held t Ly (bodies y) i) (sumFor t y i) (tagsFor t y i)))
    (fun c st' => Grown w₀ (crowd t).length (crowd t).length st' ∧ Flat st'.u P ∧
      (∀ c' ≥ c, ∀ j, (crowd t)[c']? = some j → Placed w₀ t cs (giv j) (r j) (listedOf (y j)) st' c' j) ∧
      (Past t n h cs.length .two ∨ 0 < c ∧ echoAt t n h cs.length = some .two → ∀ ρ ∈ t.to, st'.D.seeded (ρ, earlier (view' w₀.h) + 1) = some 0))
    (fun c y' st' => ∀ j, (crowd t)[c]? = some j → (y' = some (expected W (t, b :: cs) j (r' j) (listedOf y')) ∧
      (outEcho t j (r' j) = some .final → listedOf y' = [])) ∧
      Placed w₀ t (b :: cs) (if cs.length = 1 then (got t (R j) (H j) j).given else giv j) (r' j) (listedOf y') st' c j)
    (st := st) ?_ ⟨B.grown, B.flat.mono fun s _ q => q.imp_right fun q => ⟨q.1, .inl q.2⟩, fun c _ => B.seat c,
      fun q => B.seed (q.resolve_right fun q => q.1.false)⟩) ?_
  · rintro c j ⟨bk, D, p, u⟩ hc ⟨i1, i2, i3, i4⟩
    have hj' := mem_crowd.1 (List.mem_of_getElem? hc)
    have hj := (mem_sdiff.1 hj').1
    obtain ⟨m, q, e, hm, -, -, hne⟩ := hr j hj
    obtain ⟨⟨a, ha, rfl, hdg, hgiv⟩, hn, hown, hx, hbk, hrd⟩ := i3 c le_rfl _ hc
    dsimp only at ha hn hown hx hbk hrd
    rw [e] at ha
    have lt := (List.getElem?_eq_some_iff.1 ha).1
    have cl := (List.getElem?_eq_some_iff.1 hc).1
    obtain ⟨x', D', y₁, u', p1, p2, p3, p4, p5, p6, p7, p8⟩ := play_reply (W := W) (D := D) (h := p) (r := b) (cs := cs) (held := H a.party)
      (sum := sumFor t y a.party) (tags := tagsFor t y a.party) (r' := r' a.party)
      (giv := if cs.length = 1 then (got t (R a.party) (H a.party) a.party).given else giv a.party) i2 hS ha rfl hdg hj'
      (fun c => fine hok (B.name (by rintro rfl; exact c (hm.trans (by simp [echoAt]))))) (fine hok nm) hn rfl rfl hx.symm
      (fun i => (sentOf (r i)).dealing a.party) v
      (fun e' he i hi => (B.tags hj (mem_erase.2 ⟨ne_of_mem_erase hi, sender_mem (mem_of_mem_erase hi)⟩) (eo (hm ▸ he) i (mem_of_mem_erase hi))).1)
      (fun q n => sums hj n (hm ▸ q)) B.zero (fun e' he => hv e' (hm ▸ he))
      (by
        simp only [landed, hm, echoAt_one, hgiv, got]
        exact ite_congr rfl (fun q => ite_congr rfl (fun _ => (whole _ fun _ => hown (eo (echoAt_one.2 q : echoAt t n h _ = _) _ hj)).symm)
          fun _ => rfl) fun _ => rfl)
      (hop _ hj e _ _ (fun q => if_pos (echoAt_one.1 (hm ▸ q))) fun h1 h2 h3 => by
        obtain ⟨e', he⟩ := Option.ne_none_iff_exists'.1 h2
        have : e' ≠ .final := by rintro rfl; rw [hm, echoAt] at he; split_ifs at he <;> cases he
        exact if_pos ⟨h1, by rw [he] at h3 ⊢; revert this h3; cases e' <;> simp⟩) hne
    let bk' : Book Γ := { bk with ready := if cs = [] ∧ a.party ∈ t.old then bk.ready.filter (·.1 ≠ w₀.len + c) else bk.ready }
    have rd (c') (ne : c' ≠ w₀.len + c) : bk'.ready.lookup c' = bk.ready.lookup c' := by
      simp only [bk']; split_ifs; exacts [(lookup_filter ..).trans (if_neg ne), rfl]
    let a' : Run G := { landed a (.inr (m, q)) with
      dg := (t, b :: cs), given := if cs.length = 1 then (got t (R a.party) (H a.party) a.party).given else giv a.party }
    refine ⟨some (expected W (t, b :: cs) a.party (r' a.party) x'), ⟨bk', D', ⟨p.runs.set (w₀.len + c) (landed a' (r' a.party)), p.passed,
      update p.own (w₀.len + c) y₁⟩, u'⟩, mv_move ?_, ⟨⟨(List.length_set ..).trans i1.len, fun c' hc' => (List.getElem?_set_ne (i := w₀.len + c) (by omega)).trans (i1.low c' hc'),
        i1.passed, i1.book, i1.named, fun c' hc' => ⟨by rw [rd _ (by omega)]; exact (i1.high c' hc').1, p2 ▸ (i1.high c' hc').2⟩⟩, p4,
        fun c' hc' i hi => (i3 c' (by omega) i hi).keep ?_ (by rw [p2]) ?_ ?_ rfl ?_, fun q ρ hρ => ?_⟩, fun j hj' => ?_,
      fun c' hc' y' hq j hj => ⟨(hq j hj).1, (hq j hj).2.keep ?_ (by rw [p2]) ?_ ?_ rfl ?_⟩⟩
    any_goals first | exact List.getElem?_set_ne (by omega) | exact update_of_ne (by omega) .. | exact rd _ (by omega) |
      exact (congrFun p3 _).trans (update_of_ne (by omega) ..)
    · rw [hH _ hj] at p8
      simp only [padding, hbk, bk']
      by_cases q : cs = [] ∧ a.party ∈ t.old
      · obtain ⟨rfl, o⟩ := q
        rw [if_pos ⟨rfl, o⟩] at p8
        simp only [hrd o, if_true, true_and, if_pos o]
        rw [if_pos ⟨o, rfl, hS⟩, show bk.named = N₀ from i1.named]
        exact (pd_share (d := (t, [bare b])) (fine hok rfl) (mem_sdiff.2 ⟨o, (mem_sdiff.1 hj').2⟩)).bind ((pd_pass (b := ⟨_, D', _, u'⟩) p8).map _)
      · rw [if_neg q] at p8
        simp only [if_neg q]
        rcases l : bk.ready.lookup (w₀.len + c) with _ | ⟨ns, x⟩
        · exact (pd_pass (b := ⟨_, D', _, u'⟩) p8).map _
        · dsimp only
          have no : a.party ∉ t.old := fun o => q ⟨by_contra fun ne => Option.some_ne_none _ (l.symm.trans ((hrd o).trans (if_neg ne))), o⟩
          rw [if_neg fun o => no o.1]
          exact (pd_pass (b := ⟨_, D', _, u'⟩) p8).map _
    · by_cases s : Past t n h cs.length .two ∨ 0 < c ∧ echoAt t n h cs.length = some .two
      · exact p6 _ (i4 s ρ hρ)
      · have two := (q.resolve_left fun q => s (.inl q)).2
        obtain rfl : c = 0 := Nat.eq_zero_of_not_pos fun l => s (.inr ⟨l, two⟩)
        obtain rfl : h = a.party := Option.some.inj ((crowd_head hh).symm.trans hc)
        have := p7 (hm.trans two) hh ρ hρ
        rwa [view', ← List.map_take, show p.runs.take (w₀.len + 0) = _ from i1.take] at this
    · obtain rfl := Option.some.inj (hc.symm.trans hj')
      simp only [listedOf, Option.elim_some, (expected_body ..).2]
      refine ⟨⟨trivial, p1⟩, ⟨_, List.getElem?_set_self lt, rfl, rfl, rfl⟩, p2 ▸ hn, fun q => (update_self ..).trans (p5 q),
        (congrFun p3 _).trans (update_self ..), hbk, fun o => ?_⟩
      refine Eq.trans ?_ (if_neg (List.cons_ne_nil _ _)).symm
      by_cases q : cs = []
      exacts [by simp only [bk', if_pos (And.intro q o)]; exact (lookup_filter ..).trans (if_pos rfl),
        by simp only [bk', q, false_and, if_false]; exact (hrd o).trans (if_neg q)]
  rintro y' ⟨st₁, g1, ⟨i1, i2, -, i4⟩, q1, -⟩
  refine Exists.elim (play_turn (W := W) (l := bought t) (sort_nodup ..) (.inl none) (fun _ j => match own j with
    | .inr (m, κ) => do
      let v ← m.echo.elim (pure Value.none.1) fun e => tossed e (t, cs) b
      let given := if j ∈ t.new then sumFor t y j - ∑ i ∈ t.old.erase j, (known (Γ := Γ) (.inr (nameOf (t, cs), i, j))).2 +
        if j ∈ t.old then m.dealing j else 0 else 0
      onward (κ ⟨b.body, if cs = [] ∧ j ∈ t.old then cells (ownPad W.Φ j (t, [bare b])) else Engine.Witness.held t Ly (bodies y) j, given, v.1,
        if m.echo = some .four then v.2 else 0, none⟩)
    | done => pure done) (fun _ st' => ∃ u, st' = { st₁ with u := u } ∧ Flat u P)
    (fun c x _ => ∀ j, (bought t)[c]? = some j → x = r' j) (st := st₁) ?_ ⟨_, rfl, i2⟩) ?_
  · rintro c j _ hc ⟨u, rfl, f⟩
    have hj' := mem_bought.1 (List.mem_of_getElem? hc)
    obtain ⟨hj, hC⟩ := mem_inter.1 hj'
    obtain ⟨m, q, e, hm, -⟩ := hr j hj
    obtain ⟨v', u', g, f', ev⟩ : ∃ v' u', Mv W (m.echo.elim (pure Value.none.1) fun e => tossed e (t, cs) b) { st₁ with u := u } v'
        { st₁ with u := u' } ∧ Flat u' P ∧ (m.echo ≠ none → v' = v) := by
      rcases ee : m.echo with _ | e'
      · exact ⟨_, u, .pure _ _, f, fun c => absurd rfl c⟩
      · obtain ⟨u', g, f'⟩ := mv_tossed (W := W) (a := { st₁ with u := u }) f e' (t, cs) b v (hv e' (hm ▸ ee)).1 (hv e' (hm ▸ ee)).2
        exact ⟨v, u', g, f', fun _ => rfl⟩
    refine ⟨r' j, _, ?_, ⟨u', rfl, f'⟩, fun j' hj' => Option.some.inj (hc.symm.trans hj') ▸ rfl, fun _ _ _ => id⟩
    rw [show own j = _ from (B.own j).trans (if_pos hj'), e]
    refine g.bind (mv_onward ?_)
    rw [ownPad_eq hC, ← hH j hj, show (if m.echo = some .four then v'.2 else 0) = if m.echo = some .four then v.2 else 0 by
      split_ifs with c; exacts [by rw [ev (by simp [c])], rfl]]
    refine hop j hj e _ _ (fun c => ite_congr rfl (fun n => ?_) fun _ => rfl) fun _ c _ => by rw [ev c]
    rw [sums hj n (hm ▸ c), sum_add_distrib,
      sum_congr rfl fun i _ => congrArg Prod.snd (show fl W (.inr (nameOf (t, cs), i, j)) = known _ from if_pos (.inr hC)), add_sub_cancel_right]
    exact whole j fun _ => by rw [e]; rfl
  rintro own' ⟨_, g2, ⟨u, rfl, f⟩, q2, q3⟩
  have eo' (j) : own' j = if j ∈ (t.old ∪ t.new) ∩ G.C then r' j else .inl none := by
    split_ifs with c
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (mem_bought.2 c); exact q2 i j hi j hi
    · exact q3 j fun m => c (mem_bought.1 m)
  obtain ⟨g, u, g3, f, eg⟩ : ∃ g u', Mv W (if cs.length = 1 then (·.1.1.2) <$> tossed .one (t, cs) b else pure sg) { st₁ with u := u } g
      { st₁ with u := u' } ∧ Flat u' P ∧ g = if cs.length = 1 then (R h).coin.1.2 else sg := by
    split_ifs with c
    · have he : echoAt t n h cs.length = some .one := echoAt_one.2 c
      obtain ⟨u', g, f'⟩ := mv_tossed (W := W) (a := { st₁ with u := u }) f .one (t, cs) b v (hv _ he).1 (hv _ he).2
      obtain ⟨m, q, e, hm, -⟩ := hr h (mem_union_left _ ho)
      refine ⟨_, u', g.map _, f', ?_⟩
      simp [eR, Engine.Witness.relay, e, v, show (sentOf (.inr (m, q))).echo = m.echo from rfl, hm, he]
    · exact ⟨_, u, .pure _ _, f, rfl⟩
  refine ⟨⟨_, _, _, g⟩, _, g1.bind (g2.bind (Go_ite g3 (.pure _ _))), rfl, eg, ⟨i1.len, i1.low, i1.passed, i1.book, i1.named, i1.high⟩, f.mono fun s _ q => q.imp_right fun q => ⟨q.1, ?_⟩,
    fun j i => ?_, fun _ => nm, nofun, fun j hj => ?_, eo', fun c j hc => ?_, fun ⟨i, hi, e⟩ => i4 ?_⟩
  · rcases q.2 with ⟨i, hi, e⟩ | ⟨e, -⟩
    exacts [⟨i, by simp; omega, e⟩, ⟨_, by simp, e⟩]
  · rcases cs with _ | ⟨c₀, cs⟩
    · show (listedOf (y j)).getD i 0 = 0
      rw [B.first rfl j]; split_ifs; swap; · rfl
      rw [List.getD, List.getElem?_replicate]; split_ifs <;> rfl
    · simpa [List.getLast?_cons_cons] using B.zero j i
  · dsimp only
    by_cases c : j ∈ G.C
    · obtain ⟨x, hx, e⟩ := speak_eq (W := W) (d := (t, b :: cs)) c hj (r' j)
      rw [if_pos c, eo' j, if_pos (mem_inter.2 ⟨hj, c⟩)]
      show some (speak j (t, b :: cs) _) = some (expected W (t, b :: cs) j _ (speak j (t, b :: cs) _).listed) ∧ (_ → (speak j (t, b :: cs) _).listed = [])
      rw [e, (expected_body ..).2]
      exact ⟨rfl, hx⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (mem_crowd.2 (mem_sdiff.2 ⟨hj, c⟩))
      rw [if_neg c]; exact (q1 i j hi j hi).1
  · dsimp only
    rw [if_neg (mem_sdiff.1 (mem_crowd.1 (List.mem_of_getElem? hc))).2]
    exact (q1 c j hc j hc).2
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with l | rfl
    exacts [.inl ⟨i, l, e⟩, .inr ⟨(List.getElem?_eq_some_iff.1 (crowd_head hh)).1, e⟩]
end MoulinBlock.EngineWire.Played
