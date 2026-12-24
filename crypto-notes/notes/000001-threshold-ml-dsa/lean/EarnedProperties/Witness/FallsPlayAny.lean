import EarnedProperties.Witness.FallsAny
/-! # Any signer set: a session of honest signers with tags and masks among all of them -/
noncomputable section
namespace EarnedProperties.Wit.Many
open Classical Finset Function Common RimeCapped Row Sets
open RimeEarned (Price Purse Answer)
open RimeCapped.Any (Party PieceSet Signers Masked Tag Key Checks Keyed nearest)
open RimeEarned.AnySet (Request Purses turned after)
open RimeCapped.Wit (Can Is can_bind can_map can_pure test_bind padded_some)
open RimeCapped.Any.Wit (Ora Steady is_ask is_take is_gone is_digest is_challengeOf is_codeTag is_mask at_injective at_mem)
variable {G : Sharing} {pr : Price} {D : Any.Draws G} {late : Bool} {a : Rho × Mat} {key : Key G} {ch : Checks G} {g : (z : _) → Val D z} {s s' : Sets.State G}
  {t : Vec 6 Fq} {gid : Dig} {k : ℕ} {β : Type} {S : Signers G} {O : Ora D} {i : Party G} {v : Any.State G} {p : Purses G Bytes}

def Named (t : Vec 6 Fq) (gid : Dig) (s : Sets.State G) : Prop := s.key = some t ∧ s.gid = some gid ∧ s.fallen = ∅
/-- The party i has one state u, of the caller with the empty name. -/
structure Held (i : Party G) (u : Any.Session G) (cr : ℕ) (v : Any.State G) (p : Purses G Bytes) : Prop where
  (sessions : v.sessions = [(i, u)]) (owner : p.owner = [(i, [])]) (credit : p.credit (i, []) = cr) (sent : p.sent = fun _ => ∅)
theorem round {m : Fin G.ρ.T → Request G Bytes} {A : Fin G.ρ.T → Any.State G → Purses G Bytes → Prop} {B : Fin G.ρ.T → β → Any.State G → Purses G Bytes → Prop}
    {φ : ∀ n, (m n).Reply D → β} (b : ∀ n, target (m n) = S.at n)
    (step : ∀ n (v : Any.State G) p r v' p', v.key = some t → v.gid = some gid → A n v p →
      Can (ora g).rel (Sets.party pr D late a key ch (m n) (v, p)) (r, v', p') → B n (φ n r) v' p')
    (up : ∀ n v p x y, A n v p → A n { v with key := x, gid := y } p) {r} (h0 : Named t gid s) (h : ∀ n, A n (s.seats (S.at n)).state (s.seats (S.at n)).purse)
    (c : Goes pr late a key ch g (each _ fun n => φ n <$> call (Sets.Move.ask (m n))) s r s') :
    Named t gid s' ∧ ∀ n, B n (r n) (s'.seats (S.at n)).state (s'.seats (S.at n)).purse :=
  c.each (P := fun n s => A n (s.seats (S.at n)).state (s.seats (S.at n)).purse) (E := fun n r s => B n r (s.seats (S.at n)).state (s.seats (S.at n)).purse)
    (fun n s r s' h0 h c => by
      obtain ⟨r, c', rfl⟩ := c.map
      obtain ⟨v, p, k, d, rfl⟩ := goes_ask c'
      rw [b] at d ⊢
      refine ⟨h0, ?_, fun n' e => by simp only [update_of_ne ((at_injective S).ne e)]; exact ⟨id, fun _ => id⟩⟩
      simp only [update_self]
      exact step n _ _ _ _ _ h0.1 h0.2.1 (up n _ _ _ _ h) (can_ora d)) h0 h
variable {u : Any.Session G} {cr : ℕ}
theorem Held.up {x y} (h : Held i u cr v p) : Held i u cr { v with key := x, gid := y } p := ⟨h.sessions, h.owner, h.credit, h.sent⟩
theorem Held.has (h : Held i u cr v p) (k1 : v.key = some t) (k2 : v.gid = some gid) : Any.Wit.Has v t gid 0 i u (v.books i) := ⟨k1, k2, by rw [h.sessions]; rfl, rfl⟩
theorem Held.owns (h : Held i u cr v p) : p.Owns 0 (i, []) := by rw [Purse.Owns, h.owner]; rfl
theorem Held.moved (h : Held i u cr v p) {u' b ap fl} : Held i u' cr (v.moved 0 i ⟨u', b, ap, fl⟩) p :=
  ⟨by simp only [Any.State.moved, Any.State.put, h.sessions]; rfl, h.owner, h.credit, h.sent⟩
theorem base {m r w} (c : Can O.rel (Sets.party pr D late a key ch (.base (i, []) m) (v, p)) r) (e : turned D p (i, []) m = none)
    (k : Is O.rel (step D late a key ch m v) w) : r = (w.1, w.2, after pr D p (i, []) m w.1) := by
  rw [Sets.party, e] at c
  obtain ⟨_, d, rfl⟩ := can_map.1 c
  rw [k.eq _ d]

/-! ## The steps with all tags and masks -/
def sentAll (O : Ora D) (i : Party G) (S : Signers G) (vw : Dig) (l : Party G) : Tag := if l ∈ S.1.erase i then O.tagOf vw i l else 0
def masksAll (O : Ora D) (i : Party G) (S : Signers G) (label : Dig) : Masked := ∑ l, if i < l then (if l ∈ S.1.erase i then O.mask (min i l) (max i l) label else 0)
  else -(if l ∈ S.1.erase i then O.mask (min i l) (max i l) label else 0)
variable {b : Books G.ρ} {h : ℕ}
theorem is_reveal {u} (H : Any.Wit.Has v t gid h i (.refined u) b) (msg) {live} (e : ∀ j, (live j).isSome → (u.kept j).isSome) :
    let mu := O.mu (.of a t) msg; let vw := O.C (.view3 u.vw mu live)
    Is O.rel (step D late a key ch (.reveal h msg live) v) (some (u.sd', sentAll O i u.S vw), v.moved h i ⟨.revealed ⟨{ u with vw := vw }, mu, live⟩, b, [msg], []⟩) := by
  intro mu vw
  obtain rfl := H.books
  rw [step_reveal]
  refine is_take O H ?_
  refine (.sbind H.key (.congr (.obind (.obind (.test _) fun _ _ => (is_digest O _ _).lbind ((is_ask O _).lbind
    (Is.lbind (.each (v := sentAll O i u.S vw) fun l => ?_) (.opure _)))) fun _ _ => .opure _) ?_))
  · unfold sentAll; split_ifs
    exacts [is_codeTag O .., .pure _]
  · rw [if_pos e]; rfl
theorem is_tested {u : Any.Revealed G} {tags : Party G → Tag} : Is O.rel (discard (each _ fun l => if l ∈ u.S.1.erase i then do test (tags l = (← Any.Code.tag D u.vw l i))
    else pure ()) : Any.Step D Unit).run (if ∀ l ∈ u.S.1.erase i, tags l = O.tagOf u.vw l i then some () else none) := by
  refine .congr (.obind (f := fun _ => pure ()) (u := fun _ => some ()) (.oeach (v := fun l => if l ∈ u.S.1.erase i → tags l = O.tagOf u.vw l i then some () else none)
    fun l => ?_) fun _ _ => .opure _) ?_
  · by_cases c : l ∈ u.S.1.erase i <;> simp only [c, ↓reduceIte, forall_true_left, IsEmpty.forall_iff]
    exacts [(is_codeTag O ..).lbind ((Is.test _).congr (by congr)), .opure _]
  · split_ifs with c
    · rw [every_eq_some.2 (funext fun l => if_pos (c l))]; rfl
    · obtain ⟨l, c⟩ := not_forall.1 c
      rw [every_eq_none.2 ⟨l, if_neg c⟩]; rfl
theorem is_sign {u} (H : Any.Wit.Has v t gid h i (.revealed u) b) {sds pads} (tags) (e : O.highs gid u.S u.list sds = some pads) :
    let r := O.ready i a.2 key u pads; let ok := ∀ l ∈ u.S.1.erase i, tags l = O.tagOf u.vw l i
    Is O.rel (step D late a key ch (.sign h sds tags) v) (if ok then some fun j => (r j).isSome else none,
      v.moved h i (if ok then ⟨.flagged u.toOpened r, b, [], []⟩ else ⟨.gone, b.closed (Any.Session.revealed u).slots, [], []⟩)) := by
  obtain rfl := H.books
  intro r ok
  rw [step_sign]
  rw [Ora.highs] at e
  by_cases c : ok <;> simp only [c, ↓reduceIte] <;> [refine is_take O H ?_; refine is_gone O H ?_] <;>
    refine (.sbind H.gid (.congr (.obind (.obind (.oeach fun _ => (is_ask O _).lbind (.obind (.test _) fun _ _ => .need _)) fun _ _ =>
      .obind is_tested fun _ _ => Is.lift (.each fun _ => .obind (.need _) fun _ _ => .obind (.need _) fun _ _ => (is_challengeOf O _ _).lbind
        ((is_ask O _).lbind (.obind (.test _) fun _ _ => .opure _)))) fun _ _ => .opure _) ?_)) <;> rw [e]
  · rw [Option.bind_some, if_pos c]; rfl
  · rw [Option.bind_some, if_neg c]; rfl
theorem is_give {u : Any.Opened G} {ready j y} (e : ready j = some y) : Is O.rel (give D key h i u ready j v).run
    (some (Any.Wit.plain key i u.S y.1 + masksAll O i u.S (O.C (.mask u.vw j y.2 y.1.c)),
      v.put h i (.flagged u ready) ((v.books i).answered (u.first + j) y.1.I y.1.c))) := by
  refine .sbind e (Is.lbind ((is_ask O _).bind (Is.bind (.each (v := fun l => if l ∈ u.S.1.erase i then O.mask (min i l) (max i l) _ else 0) fun l => ?_) (.pure _)))
    (.opure _))
  split_ifs
  exacts [is_mask O .., .pure _]

/-! ## The session -/
/-- After Sign: each signer has passed with the attempt j flagged on one label, or was refused for its tags. -/
theorem goes_session (St : Steady D k) (f : ∀ z, g z ∈ (lawOf D z).support) {msg e j spoil r} (cap : 1 ≤ pr.cap) (due : pr.D ≤ min pr.C G.ρ.K)
    (c : Goes pr late a key ch g (session D gid S msg e j spoil) (Sets.start ∅) r s) : s.fallen = ∅ ∧ ∃ label, ∀ n,
      if ∀ l ∈ S.1.erase (S.at n), spoil n l = 0 then ∃ y, r.2 n = .sent [y + masksAll (ora g) (S.at n) S label] ∧
        ((s.seats (S.at n)).state.sessions[0]?).bind (Any.Wit.clear key j) = some y else r.1 n = none ∧ r.2 n = .refused := by
  have F := fits f
  obtain ⟨cm, s1, c1, c⟩ := (goes_named c).bind
  generalize ∑ U, images a key U + 0 = t at c1
  obtain ⟨n1, h1⟩ := round (S := S) (t := t) (gid := gid) (m := fun n => .base (S.at n, []) (.commit (S.at n))) (A := fun _ v p => v.sessions = [] ∧ p = .empty)
    (B := fun n r v p => ∃ tk u, (ora g).commit (S.at n) a.2 gid tk = some (r, u) ∧ Held (S.at n) (.committed u) 0 v p) (fun _ => rfl)
    (fun n v p r v' p' _ hg ⟨a1, a2⟩ d => by
      simp only [Sets.party, RimeEarned.AnySet.turned, step, hg, ↓reduceIte, Option.elim_none, Option.elim_some, can_map] at d
      obtain ⟨_, ⟨_, d, rfl⟩, e⟩ := d
      obtain ⟨tk, rfl⟩ := Any.Wit.can_commit d
      obtain ⟨⟨b, u⟩, kk⟩ := Option.ne_none_iff_exists'.1 (St.commit F (S.at n) a.2 gid tk)
      rw [kk] at e; cases e; subst a2
      exact ⟨tk, u, kk, by simp [a1], rfl, rfl, rfl⟩) (fun _ _ _ _ _ h => h) ⟨rfl, rfl, rfl⟩ (fun _ => ⟨rfl, rfl⟩) c1
  choose tk u kk h1 using h1
  have z (n) : (cm n).1 = (u n).cm ∧ (cm n).2.1 = (u n).cm' ∧ (u n).cm = ((ora g).C (.low gid (S.at n) (u n).sd)).1 ∧
      (u n).cm' = ((ora g).C (.high gid (S.at n) (u n).sd')).1 := by
    have := kk n
    generalize cm n = x, u n = y at this ⊢
    simp only [Ora.commit, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨_, -, _, -, _, -, rfl, rfl⟩ := this
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨sd, s2, c2, c⟩ := c.bind
  generalize hl : (fun n => ((cm n).1, (cm n).2.1)) = list at c2
  generalize ∑ n, (cm n).2.2 = sums at c2
  have own (n) : list n = ((u n).cm, (u n).cm') := by rw [← hl]; exact Prod.ext (z n).1 (z n).2.1
  generalize hv : (ora g).C (.view gid S list sums) = vw
  obtain ⟨n2, h2⟩ := round (S := S) (m := fun n => .base (S.at n, []) (.open 0 S list sums)) (A := fun n => Held (S.at n) (.committed (u n)) 0)
    (B := fun n r v p => r = (u n).sd ∧ ∃ first, Held (S.at n) (.opened ⟨u n, first, S, list, sums, vw⟩) (min pr.C G.ρ.K) v p) (fun _ => rfl)
    (fun n v p r v' p' ht hg H d => by
      cases base d (if_pos H.owns) (w := (some (u n).sd, v.moved 0 (S.at n) ⟨.opened ⟨u n, (v.books (S.at n)).next, S, list, sums, vw⟩,
          ((v.books (S.at n)).opened G.ρ.ns).drawn G.ρ.K, [], []⟩)) (by
        rw [step_open, ← hv]
        exact is_take _ (H.has ht hg) (.sbind hg (.sbind (if_pos ⟨⟨n, rfl, own n⟩, fun _ => St.tests.2.2.1 ..⟩) ((is_ask _ _).lbind (.opure _)))))
      exact ⟨rfl, _, H.moved.sessions, H.owner, (earn_self ..).trans (by rw [H.credit, zero_add]), H.sent⟩) (fun _ _ _ _ _ => Held.up) n1 h1 c2
  obtain rfl : sd = fun n => (u n).sd := funext fun n => (h2 n).1
  choose first h2 using fun n => (h2 n).2
  obtain ⟨lows, lo⟩ := Option.isSome_iff_exists.1 (show ((ora g).lows gid S list fun n => (u n).sd).isSome from isSome_every.2 fun n => by
    rw [test_bind (by rw [own]; exact (z n).2.2.1.symm)]; exact padded_some (St.draws.2.2.1 ▸ F (.low ..)))
  choose I hI using fun j => Option.isSome_iff_exists.1 (St.tests.2.2.2 a.2 (Row.low (sums j) - ∑ n, lows n j) ((ora g).C (.order vw (fun n => (u n).sd) j)) e)
  obtain ⟨kept, s3, c3, c⟩ := c.bind
  generalize hv2 : (ora g).C (.view2 vw (fun n => (u n).sd) fun _ => some e) = vw2
  obtain ⟨n3, h3⟩ := round (S := S) (φ := fun _ => id) (m := fun n => .base (S.at n, []) (.refine 0 (fun n => (u n).sd) fun _ => some e))
    (A := fun n => Held (S.at n) (.opened ⟨u n, first n, S, list, sums, vw⟩) (min pr.C G.ρ.K))
    (B := fun n _ v p => ∃ kp, (∀ j, ∃ y, kp j = some ⟨e, I j, y⟩) ∧ Held (S.at n) (.refined ⟨⟨u n, first n, S, list, sums, vw2⟩, lows, kp⟩) (min pr.C G.ρ.K) v p)
    (fun _ => rfl) (fun n v p r v' p' ht hg H d => by
      cases base d (if_pos H.owns) (Any.Wit.is_refine _ a key (H.has ht hg) _ lo)
      subst hv2
      refine ⟨_, fun j => ?_, H.moved⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (St.draws.2.1 a.2 ((u n).y j) (I j) ((ora g).C (.draw (u n).tk 1 j)))
      simp only [Ora.kept, Option.bind_some, hI, hy, Option.map_some]
      exact ⟨_, rfl⟩) (fun _ _ _ _ _ => Held.up) n2 h2 c3.unmapped
  choose kp hk h3 using h3
  obtain ⟨x, s4, c4, c⟩ := c.bind
  obtain ⟨live, hw⟩ : ∃ live : Fin G.ρ.K → G.ρ.Fine, (fun j => some (∑ n, ((kept n).bind (· j)).getD 0)) = fun j => some (live j) := ⟨_, rfl⟩
  erw [hw] at c4
  generalize hm : (ora g).mu (.of a t) msg = mu
  generalize hv3 : (ora g).C (.view3 vw2 mu fun j => some (live j)) = vw3
  obtain ⟨n4, h4⟩ := round (S := S) (m := fun n => .base (S.at n, []) (.reveal 0 msg fun j => some (live j)))
    (A := fun n => Held (S.at n) (.refined ⟨⟨u n, first n, S, list, sums, vw2⟩, lows, kp n⟩) (min pr.C G.ρ.K))
    (B := fun n r v p => r = ((u n).sd', sentAll (ora g) (S.at n) S vw3) ∧
      Held (S.at n) (.revealed ⟨⟨⟨u n, first n, S, list, sums, vw3⟩, lows, kp n⟩, mu, fun j => some (live j)⟩) (min pr.C G.ρ.K) v p)
    (fun _ => rfl) (fun n v p r v' p' ht hg H d => by
      cases base d (if_pos H.owns) (is_reveal (H.has ht hg) msg fun j _ => by obtain ⟨y, hy⟩ := hk n j; simp only [hy, Option.isSome_some])
      subst hm hv3
      exact ⟨rfl, H.moved⟩) (fun _ _ _ _ _ => Held.up) n3 h3 c4
  obtain rfl : x = fun n => ((u n).sd', sentAll (ora g) (S.at n) S vw3) := funext fun n => (h4 n).1
  obtain ⟨pads, pa⟩ := Option.isSome_iff_exists.1 (show ((ora g).highs gid S list fun n => (u n).sd').isSome from isSome_every.2 fun n => by
    rw [test_bind (by rw [own]; exact (z n).2.2.2.symm)]; exact padded_some (St.draws.2.2.2 ▸ F (.high ..)))
  have ok (n) : (∀ l ∈ S.1.erase (S.at n), ∑ m with S.at m = l, sentAll (ora g) (S.at m) S vw3 (S.at n) + spoil n l = (ora g).tagOf vw3 l (S.at n)) ↔
      ∀ l ∈ S.1.erase (S.at n), spoil n l = 0 := forall₂_congr fun l hl => by
    obtain ⟨m, rfl⟩ := Any.Wit.exists_at (mem_of_mem_erase hl)
    rw [sum_eq_single_of_mem m (by simp) fun m' h n => (n (at_injective S (mem_filter.1 h).2)).elim, sentAll,
      if_pos (mem_erase.2 ⟨(ne_of_mem_erase hl).symm, at_mem S n⟩), add_eq_left]
  generalize hW : highs a.2 e (I j) (sums j - ∑ n, pad (lows n j) (pads n j).1) (live j - ∑ n, (pads n j).2) = w
  obtain ⟨flags, s5, c5, c⟩ := c.bind
  obtain ⟨n5, h5⟩ := round (S := S) (φ := fun _ => id) (m := fun n => .base (S.at n, []) (.sign 0 (fun n => (u n).sd') fun l =>
      ∑ m with S.at m = l, sentAll (ora g) (S.at m) S vw3 (S.at n) + spoil n l))
    (A := fun n => Held (S.at n) (.revealed ⟨⟨⟨u n, first n, S, list, sums, vw3⟩, lows, kp n⟩, mu, fun j => some (live j)⟩) (min pr.C G.ρ.K))
    (B := fun n r v p => if ∀ l ∈ S.1.erase (S.at n), spoil n l = 0 then ∃ ready y, ready j = some y ∧ y.2 = (ora g).ct mu w ∧ y.1.c = (ora g).ch mu w ∧
      Held (S.at n) (.flagged ⟨u n, first n, S, list, sums, vw3⟩ ready) (min pr.C G.ρ.K) v p else r = none ∧ Held (S.at n) .gone (min pr.C G.ρ.K) v p)
    (fun _ => rfl) (fun n v p r v' p' ht hg H d => by
      have e' := base d (if_pos H.owns) (is_sign (H.has ht hg) _ pa)
      simp only [ok] at e'
      split_ifs at e' ⊢ <;> cases e'
      · obtain ⟨y, hy⟩ := hk n j
        refine ⟨_, (⟨I j, y, mu ++ w1Encode w, (ora g).ch mu w⟩, (ora g).ct mu w), ?_, by dsimp only, by dsimp only, H.moved⟩
        simp only [Ora.ready, hy, Option.bind_some, hW]
        rw [test_bind ⟨(St.tests.2.1 _ _).1, St.tests.1 _ _⟩]
      · exact ⟨rfl, H.moved⟩) (fun _ _ _ _ _ => Held.up) n4 (fun n => (h4 n).2) c5.unmapped
  obtain ⟨out, s6, c6, c⟩ := c.bind
  obtain ⟨rfl, rfl⟩ := c.pure
  obtain ⟨n6, h6⟩ := round (S := S) (φ := fun _ => id) (m := fun n => .respond (S.at n, []) 0 [j])
    (A := fun n v p => if ∀ l ∈ S.1.erase (S.at n), spoil n l = 0 then ∃ ready y, ready j = some y ∧ y.2 = (ora g).ct mu w ∧ y.1.c = (ora g).ch mu w ∧
      Held (S.at n) (.flagged ⟨u n, first n, S, list, sums, vw3⟩ ready) (min pr.C G.ρ.K) v p else Held (S.at n) .gone (min pr.C G.ρ.K) v p)
    (B := fun n r v _ => if ∀ l ∈ S.1.erase (S.at n), spoil n l = 0 then ∃ y, r = .sent [y + masksAll (ora g) (S.at n) S
      ((ora g).C (.mask vw3 j ((ora g).ct mu w) ((ora g).ch mu w)))] ∧ (v.sessions[0]?).bind (Any.Wit.clear key j) = some y else r = .refused)
    (fun _ => rfl) (fun n v p r v' p' ht hg H d => by
      have go {u'} (H : Held (S.at n) u' (min pr.C G.ρ.K) v p) : ∃ w, Can (ora g).rel (v.take D 0 (onRespond D key v 0 (p.Room pr 0 [j]) [j])) w ∧
          (r, v', p') = w.1.elim (.refused, w.2, p) fun z => (.sent z, w.2, p.pay pr 0 (S.at n, []) [j]) := by
        rw [party_respond, if_neg (not_not.2 H.owns), if_neg (by rw [Purse.Short, H.credit, List.length_singleton, one_mul]; exact not_lt.2 due)] at d
        exact can_map.1 d
      split_ifs at H ⊢
      · obtain ⟨ready, y, hy, e1, e2, H⟩ := H
        obtain ⟨_, d, e⟩ := go H
        obtain rfl := (is_take _ (H.has ht hg) (.sbind (if_pos ⟨⟨by simp, by simp, by simpa [H.sent] using cap, by simp [H.sent]⟩, by simp [hy]⟩) (by
          simp only [List.mapM_cons, List.mapM_nil, StateT.run_bind, StateT.run_pure, pure_bind]
          exact Is.obind (p := give D key 0 (S.at n) _ ready j v) (u := fun z => some ([z.1], z.2)) (is_give hy) fun _ _ => .opure _))).eq _ d
        cases e
        exact ⟨_, by rw [← e1, ← e2]; rfl, by simp only [Any.State.put, H.sessions, List.set_cons_zero, List.getElem?_cons_zero, Option.bind_some, Any.Wit.clear, hy]; rfl⟩
      · obtain ⟨_, d, e⟩ := go H
        obtain rfl := (is_gone _ (H.has ht hg) (.pure _)).eq _ d
        cases e; rfl)
    (fun n v p x y H => by
      split_ifs at H ⊢
      · obtain ⟨ready, y, hy, e1, e2, H⟩ := H; exact ⟨ready, y, hy, e1, e2, H.up⟩
      · exact H.up) n5 (fun n => by have := h5 n; split_ifs at this ⊢; exacts [this, this.2]) c6.unmapped
  refine ⟨n6.2.2, (ora g).C (.mask vw3 j ((ora g).ct mu w) ((ora g).ch mu w)), fun n => ?_⟩
  have a5 := h5 n; have a6 := h6 n
  split_ifs at a5 a6 ⊢
  exacts [a6, ⟨a5.1, a6⟩]
theorem fallsPlayAny : FallsPlayAny := by
  refine ⟨fun G pr D late k gid S msg e j St cap due => ⟨sees_one fun a key ch g f r s c => ?_, fun spoil n m ne sp => sees_one fun a key ch g f r s c => ?_⟩,
    fun C => ⟨Any.Wit.toy_steady C, rfl, ⟨⟨({0, 1} : Finset (Fin 3)), show #({0, 1} : Finset (Fin 3)) = 2 by decide⟩⟩⟩⟩
  · obtain ⟨n, label, h⟩ := goes_session St f cap due c
    simp only [Pi.zero_apply, implies_true, if_true] at h
    choose y h1 h2 using h
    refine ⟨n, _, y, fun n => ⟨h1 n, h2 n⟩, ?_⟩
    rw [sum_add_distrib, Any.Wit.sum_at S fun i => masksAll (ora g) i S label]
    exact add_eq_left.2 (Any.Wit.masks_cancel S.1 fun i l => (ora g).mask i l label)
  · obtain ⟨-, label, h⟩ := goes_session St f cap due c
    exact (if_neg fun z => sp (z _ (mem_erase.2 ⟨(at_injective S).ne ne, at_mem S m⟩))).mp (h n)
end EarnedProperties.Wit.Many
