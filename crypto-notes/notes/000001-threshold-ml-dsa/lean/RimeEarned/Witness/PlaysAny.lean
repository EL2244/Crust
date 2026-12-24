import RimeEarned.Witness.Plays
import RimeCapped.Witness.Any.Begun
import RimeCapped.Witness.Any.Toy
/-! # A response is earned by sessions, for any signer set -/
noncomputable section
namespace RimeEarned.Wit.Holder
open Classical Finset Function Common RimeCapped Row
open RimeEarned.AnySet (Purses)
open RimeCapped.Wit (Can Is can_bind can_map can_pure can_sample test_bind padded_some)
open RimeCapped.Any.Wit (Ora Has Steady Lead)
variable {G : Sharing} {α β : Type} {pr : Price} {D : Any.Draws G} {O : Ora D} {late : Bool} {a : Rho × Mat} {key : Any.Key G} {ch : Any.Checks G}
  {i : Any.Party G}

abbrev Both (G : Sharing) := Any.State G × Purses G Bool
variable (pr late a key ch i) in
def host (m : Any.Move G) (s : Both G) : Any.Code D (m.Reply D × Both G) := AnySet.party pr D late a key ch (.base (i, true) m) s
variable (pr O late a key ch i) in
def Goes (p : Lead D α) (u : Both G) (v : α) (u' : Both G) : Prop := Can O.rel (p.serve (host pr late a key ch i) u) (v, u')
variable {u u' : Both G}
theorem Goes.bind {p : Lead D α} {f : α → Lead D β} {v} (c : Goes pr O late a key ch i (p >>= f) u v u') :
    ∃ b w, Goes pr O late a key ch i p u b w ∧ Goes pr O late a key ch i (f b) w v u' := by
  rw [Goes, serve_seq] at c
  obtain ⟨w, c, c'⟩ := can_bind.1 c
  exact ⟨w.1, w.2, c, c'⟩
theorem Goes.pure {b v : α} (c : Goes pr O late a key ch i (pure b) u v u') : v = b ∧ u' = u := Prod.mk.inj c
theorem Goes.discard {p : Lead D α} {v} (c : Goes pr O late a key ch i (discard p) u v u') : ∃ b, Goes pr O late a key ch i p u b u' := by
  obtain ⟨b, w, c, c'⟩ := Goes.bind (f := fun _ => Pure.pure ()) c
  exact ⟨b, c'.pure.2 ▸ c⟩
theorem Goes.call {m : Any.Move G} {v} (c : Goes pr O late a key ch i (call m) u v u') (t : AnySet.turned D u.2 (i, true) m = none) :
    Can O.rel (AnySet.step D late a key ch m u.1) (v, u'.1) ∧ u'.2 = AnySet.after pr D u.2 (i, true) m v := by
  rw [Goes, serve_call, host, AnySet.party, t] at c
  obtain ⟨w, d, e⟩ := can_map.1 c
  cases e; exact ⟨d, rfl⟩
theorem Goes.step {m : Any.Move G} {v w} (c : Goes pr O late a key ch i (Common.call m) u v u') (t : AnySet.turned D u.2 (i, true) m = none)
    (k : Is O.rel (AnySet.step D late a key ch m u.1) w) : v = w.1 ∧ u' = (w.2, AnySet.after pr D u.2 (i, true) m w.1) := by
  obtain ⟨d, e⟩ := c.call t
  obtain rfl := k.eq _ d
  exact ⟨rfl, Prod.ext rfl e⟩
theorem Goes.ask {z v} (c : Goes pr O late a key ch i (Any.Wit.ask D z) u v u') : v = O.C z ∧ u' = u :=
  Goes.step (m := .ask z) c rfl ((Any.Wit.is_ask O z).map (·, u.1))
theorem Goes.each {n} {f : Fin n → Lead D α} {x : Fin n → α} (k : ∀ l u v u', Goes pr O late a key ch i (f l) u v u' → v = x l ∧ u' = u) {v}
    (c : Goes pr O late a key ch i (each n f) u v u') : v = x ∧ u' = u := by
  induction n generalizing u u' with
  | zero => exact ⟨Subsingleton.elim _ _, (Goes.pure c).2⟩
  | succ n ih =>
    obtain ⟨_, _, c1, c2⟩ := Goes.bind c
    obtain ⟨_, _, c3, c4⟩ := Goes.bind c2
    obtain ⟨rfl, rfl⟩ := k _ _ _ _ c1
    obtain ⟨rfl, rfl⟩ := ih (fun l => k l.succ) c3
    obtain ⟨rfl, rfl⟩ := Goes.pure c4
    exact ⟨Fin.cons_self_tail x, rfl⟩

variable (i) in
structure Mid (t : Vec 6 Fq) (gid : Dig) (n cr : ℕ) (u : Both G) : Prop where
  (key : u.1.key = some t) (gid : u.1.gid = some gid) (len : u.1.sessions.length = n) (owner : u.2.owner = List.replicate n (i, true))
  (credit : u.2.credit (i, true) = cr) (sent : u.2.sent = fun _ => ∅)
variable {t : Vec 6 Fq} {gid : Dig} {n k cr : ℕ} {S : Any.Signers G} {l : Fin G.ρ.T}
theorem has_moved {s : Any.State G} {x b} (H : Has s t gid n i x b) (y : Any.Wit.Next G) : Has (s.moved n i y) t gid n i y.u y.b :=
  ⟨H.key, H.gid, by simp [Any.State.moved, Any.State.put, (List.getElem?_eq_some_iff.1 H.session).1], by simp [Any.State.moved, Any.State.put]⟩
theorem Mid.moved (M : Mid i t gid n cr u) (h y) : Mid i t gid n cr (u.1.moved h i y, u.2) :=
  ⟨M.key, M.gid, by simpa [Any.State.moved, Any.State.put] using M.len, M.owner, M.credit, M.sent⟩
theorem Goes.moved {m : Any.Move G} {v r x b y n'} (c : Goes pr O late a key ch i (Common.call m) u v u') (M : Mid i t gid n' cr u)
    (H : Has u.1 t gid n i x b) (e : AnySet.turned D u.2 (i, true) m = none) (k : Is O.rel (AnySet.step D late a key ch m u.1) (r, u.1.moved n i y))
    (same : AnySet.after pr D u.2 (i, true) m r = u.2) : v = r ∧ Mid i t gid n' cr u' ∧ Has u'.1 t gid n i y.u y.b := by
  obtain ⟨rfl, rfl⟩ := c.step e k
  exact ⟨rfl, same.symm ▸ M.moved n y, has_moved H y⟩
variable (O gid S l) in
def listed (v : Committed G.ρ) : Fin G.ρ.T → Dig × Dig :=
  update (fun n => ((O.C (.low gid (S.at n) 0)).1, (O.C (.high gid (S.at n) 0)).1)) l (v.cm, v.cm')
theorem Goes.begin (St : Steady D k) (f : O.Fits) (hi : S.at l ∉ G.C.1) (M : Mid (S.at l) t gid n cr u) {o}
    (c : Goes pr O late a key ch (S.at l) (beginAny D gid S l n).run u o u') : Mid (S.at l) t gid (n + 1) (min pr.C (cr + G.ρ.K)) u' ∧
      ∃ v : Committed G.ρ, (v.cm = (O.C (.low gid (S.at l) v.sd)).1 ∧ v.cm' = (O.C (.high gid (S.at l) v.sd')).1) ∧ o = some v.sd ∧ ∃ first b,
        Has u'.1 t gid n (S.at l) (.opened ⟨v, first, S, listed O gid S l v, 0, O.C (.view gid S (listed O gid S l v) 0)⟩) b := by
  obtain ⟨r, w, c1, c2⟩ := Goes.bind c
  obtain ⟨d, e⟩ := Goes.call (m := .commit (S.at l)) c1 (if_pos rfl)
  have d' : Can O.rel (Any.answer D a key (.commit (S.at l)) u.1) (r, w.1) := d
  simp only [Any.answer, M.gid, Option.filter, hi, not_false_eq_true, decide_true, if_true, Option.elim, can_map] at d'
  obtain ⟨_, d', c4⟩ := d'
  obtain ⟨tk, rfl⟩ := Any.Wit.can_commit d'
  obtain ⟨⟨b, v⟩, kk⟩ := Option.ne_none_iff_exists'.1 (St.commit f (S.at l) a.2 gid tk)
  rw [kk] at c4
  obtain ⟨rfl, c₂⟩ := Prod.mk.inj c4
  obtain ⟨_, w', c5, c6⟩ := Goes.bind c2
  obtain ⟨_, _, c5, c5'⟩ := Goes.bind (f := fun b => Pure.pure (some b)) c5
  obtain ⟨rfl, rfl⟩ := Goes.pure c5'
  obtain ⟨rfl, rfl⟩ := Goes.each (x := fun n => ((O.C (.low gid (S.at n) 0)).1, (O.C (.high gid (S.at n) 0)).1)) (fun n _ _ _ c => by
    obtain ⟨_, _, e1, d1⟩ := Goes.bind c
    obtain ⟨_, _, e2, d2⟩ := Goes.bind d1
    obtain ⟨rfl, rfl⟩ := e1.ask
    obtain ⟨rfl, rfl⟩ := e2.ask
    exact d2.pure) c5
  have z : b.1 = v.cm ∧ b.2.1 = v.cm' ∧ v.cm = (O.C (.low gid (S.at l) v.sd)).1 ∧ v.cm' = (O.C (.high gid (S.at l) v.sd')).1 := by
    simp only [Ora.commit, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at kk
    obtain ⟨y, -, p, -, p', -, rfl, rfl⟩ := kk
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨b1, b2, b3⟩ := b
  obtain ⟨rfl, rfl, z⟩ : b1 = v.cm ∧ b2 = v.cm' ∧ _ := z
  have ow : w'.2.owner = List.replicate (n + 1) (S.at l, true) := by rw [e, List.replicate_succ', ← M.owner]; rfl
  have H : Has w'.1 t gid n (S.at l) (.committed v) (w'.1.books (S.at l)) := ⟨by rw [c₂]; exact M.key, by rw [c₂], by simp [c₂, ← M.len], rfl⟩
  have M1 : Mid (S.at l) t gid (n + 1) cr w' := ⟨H.key, H.gid, by simp [c₂, M.len], ow, by rw [e]; exact M.credit, by rw [e]; exact M.sent⟩
  obtain ⟨rfl, rfl⟩ := Goes.step (m := .open n S (listed O gid S l v) 0) (w := (some v.sd, w'.1.moved n (S.at l) ⟨.opened ⟨v, (w'.1.books (S.at l)).next, S,
      listed O gid S l v, 0, O.C (.view gid S (listed O gid S l v) 0)⟩, ((w'.1.books (S.at l)).opened G.ρ.ns).drawn G.ρ.K, [], []⟩)) c6
    (if_pos (owns_last ow)) (by
      rw [AnySet.step]
      refine Any.Wit.is_take O H ?_
      exact .sbind H.gid (.sbind (if_pos ⟨⟨l, rfl, update_self ..⟩, fun _ => St.tests.2.2.1 ..⟩) ((Any.Wit.is_ask O _).lbind (.opure _))))
  have M2 := M1.moved n ⟨.opened ⟨v, (w'.1.books (S.at l)).next, S, listed O gid S l v, 0, O.C (.view gid S (listed O gid S l v) 0)⟩,
    ((w'.1.books (S.at l)).opened G.ρ.ns).drawn G.ρ.K, [], []⟩
  exact ⟨⟨M2.key, M2.gid, M2.len, ow, by simp only [AnySet.after, Option.isSome_some, if_true, Purse.earn, update_self, M1.credit], M1.sent⟩,
    v, z, rfl, _, _, has_moved H _⟩
theorem Goes.spare (St : Steady D k) (f : O.Fits) (hi : S.at l ∉ G.C.1) (M : Mid (S.at l) t gid 0 0 u) {v}
    (c : Goes pr O late a key ch (S.at l) ((List.range n).forM fun h => Functor.discard (beginAny D gid S l h).run) u v u') :
    Mid (S.at l) t gid n (min pr.C (n * G.ρ.K)) u' := by
  induction n generalizing u' with
  | zero => obtain ⟨-, rfl⟩ := Goes.pure c; simpa using M
  | succ n ih =>
    rw [List.range_succ, List.forM_eq_forM, List.forM_append] at c
    obtain ⟨_, w, c1, c2⟩ := Goes.bind c
    obtain ⟨_, w', c3, c4⟩ := Goes.bind c2
    obtain ⟨-, rfl⟩ := Goes.pure c4
    obtain ⟨_, c5⟩ := c3.discard
    exact earn_step pr.C G.ρ.K n ▸ (c5.begin St f hi (ih c1)).1
theorem Goes.signed (St : Steady D k) (f : O.Fits) (one : S.honest = {S.at l}) (M : Mid (S.at l) t gid n cr u) {msg e o}
    (c : Goes pr O late a key ch (S.at l) (signedAny D gid S l n msg e).run u o u') : Mid (S.at l) t gid (n + 1) (min pr.C (cr + G.ρ.K)) u' ∧
      ∃ v ready b, Has u'.1 t gid n (S.at l) (.flagged v ready) b ∧ ∀ j, (ready j).isSome := by
  obtain ⟨_, w1, c1, c2⟩ := Goes.bind c
  obtain ⟨M1, v, z, rfl, first, b, H⟩ := c1.begin St f (Any.Wit.mem_honest.1 (one ▸ mem_singleton_self _)) M
  have own := owns_last M1.owner
  obtain ⟨lows, lo⟩ : ∃ lows, O.lows gid S (listed O gid S l v) (update 0 l v.sd) = some lows :=
    Option.isSome_iff_exists.1 (isSome_every.2 fun m => by
      rw [test_bind (by
        by_cases c : m = l
        · subst c; rw [listed, update_self, update_self, z.1]
        · rw [listed, update_of_ne c, update_of_ne c]; rfl)]; exact padded_some (St.draws.2.2.1 ▸ f (.low ..)))
  obtain ⟨pads, hi⟩ : ∃ pads, O.highs gid S (listed O gid S l v) (update 0 l v.sd') = some pads :=
    Option.isSome_iff_exists.1 (isSome_every.2 fun m => by
      rw [test_bind (by
        by_cases c : m = l
        · subst c; rw [listed, update_self, update_self, z.2]
        · rw [listed, update_of_ne c, update_of_ne c]; rfl)]; exact padded_some (St.draws.2.2.2 ▸ f (.high ..)))
  obtain ⟨_, w2, c3, c4⟩ := Goes.bind c2
  obtain ⟨rfl, M2, H2⟩ := Goes.moved (m := .refine ..) c3 M1 H (if_pos own) (Any.Wit.is_refine O a key H _ lo) rfl
  obtain ⟨_, w3, c5, c6⟩ := Goes.bind c4
  obtain ⟨rfl, M3, H3⟩ := Goes.moved (m := .reveal ..) c5 M2 H2 (if_pos (owns_last M2.owner)) (Any.Wit.is_reveal O a key H2 msg (by simp)) rfl
  obtain ⟨_, w4, c7, c8⟩ := Goes.bind c6
  obtain ⟨rfl, M4, H4⟩ := Goes.moved (m := .sign n (update 0 l v.sd') 0) c7 M3 H3 (if_pos (owns_last M3.owner))
    (Any.Wit.is_sign O a key H3 (pads := pads) (by exact hi) fun m hm => absurd hm (by simp [one])) rfl
  obtain ⟨-, rfl⟩ := Goes.pure c8
  refine ⟨M4, _, _, _, H4, fun j => ?_⟩
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (St.tests.2.2.2 a.2 (Row.low ((0 : Fin G.ρ.K → G.ρ.Index) j) - ∑ l, lows l j)
    (O.C (.order (O.C (.view gid S (listed O gid S l v) 0)) (update 0 l v.sd) j)) e)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (St.draws.2.1 a.2 (v.y j) I (O.C (.draw v.tk 1 j)))
  simp only [Ora.ready, Ora.kept, Option.bind_some, hI, hy, Option.map_some]
  rw [test_bind ⟨(St.tests.2.1 _ _).1, St.tests.1 _ _⟩]; rfl

theorem _root_.RimeEarned.Wit.playsAny : PlaysAny := by
  refine ⟨fun G pr D late k n gid S l msg e j St one cap => Any.Wit.pr_one fun O f b c => ?_, fun C => ⟨Any.Wit.toy_steady C, ?_⟩⟩
  · obtain ⟨a, -, c⟩ := can_bind.1 c
    obtain ⟨key, -, c⟩ := can_bind.1 c
    obtain ⟨ch, -, c⟩ := can_bind.1 c
    obtain ⟨⟨r, w⟩, c0, rfl⟩ := can_map.1 c
    rw [askerAny, serve_seq, serve_via] at c0
    obtain ⟨⟨_, u⟩, c1, c0⟩ := can_bind.1 c0
    simp only [serve_seq, serve_call, serve_pure, can_bind, can_pure] at c0
    obtain ⟨⟨r1, u1⟩, c2, ⟨r2, u2⟩, c3, e⟩ := c0
    obtain ⟨rfl, -⟩ := Prod.mk.inj e
    conv at c1 => enter [2, 1]; simp only [serve_call]
    obtain ⟨_, w1, d1, d⟩ := Goes.bind (pr := pr) (i := S.at l) c1
    obtain ⟨_, d1⟩ := d1.discard
    obtain ⟨-, rfl⟩ := Goes.step (m := .deal 0) d1 rfl (.pure _)
    obtain ⟨_, w2, d2, d⟩ := Goes.bind d
    obtain ⟨-, rfl⟩ := Goes.step (m := .name gid) d2 rfl (.pure _)
    obtain ⟨_, w3, d3, d⟩ := Goes.bind d
    obtain ⟨_, d4⟩ := d.discard
    have M := d3.spare (t := image a.2 (Any.nearest (key.piece G.C)) + 0) (gid := gid) St f (Any.Wit.mem_honest.1 (one ▸ mem_singleton_self _))
      ⟨rfl, by simp [AnySet.start], by simp [AnySet.start], rfl, rfl, rfl⟩
    obtain ⟨M', v, ready, bk, H, all⟩ := d4.signed St f one M
    rw [earn_step] at M'
    obtain ⟨s, P⟩ := u
    have own := owns_last M'.owner
    have other : ¬ P.Owns n (S.at l, false) := fun h => by have := own.symm.trans h; simp at this
    rw [AnySet.party, if_pos other] at c2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (can_pure.1 c2)
    have short : P.Short pr (S.at l, true) [j] ↔ min pr.C ((n + 1) * G.ρ.K) < pr.D := by rw [← M'.credit]; simp [Purse.Short]
    refine ⟨rfl, ?_⟩
    rw [AnySet.party, if_neg (not_not.2 own)] at c3
    by_cases h : min pr.C ((n + 1) * G.ρ.K) < pr.D
    · rw [if_pos (short.2 h)] at c3
      exact (if_pos h).mpr (Prod.mk.inj (can_pure.1 c3)).1
    · rw [if_neg (mt short.1 h)] at c3
      obtain ⟨_, d, e⟩ := can_map.1 c3
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (all j)
      have room : P.Room pr n [j] ∧ ∀ j' ∈ [j], (ready j').isSome :=
        ⟨⟨by simp, by simp, by simpa [show P.sent = _ from M'.sent] using cap, by simp [show P.sent = _ from M'.sent]⟩, fun _ _ => all _⟩
      rw [Any.State.take, H.session] at d
      obtain ⟨o, d0, rfl⟩ := can_map.1 d
      clear d
      rcases RimeCapped.Wit.can_obind.1 d0 with ⟨d, -⟩ | ⟨_, -, d⟩
      · exact absurd ((RimeCapped.Wit.can_test.1 d).trans (if_pos room)) nofun
      simp only [List.mapM_cons, List.mapM_nil, StateT.run_bind, StateT.run_pure, pure_bind] at d
      rcases RimeCapped.Wit.can_obind.1 d with ⟨d, -⟩ | ⟨z, -, d⟩
      · rcases RimeCapped.Wit.can_obind.1 d with ⟨d, -⟩ | ⟨_, -, d⟩
        · exact absurd (hy.symm.trans (Eq.symm d)) nofun
        · obtain ⟨_, -, d⟩ := RimeCapped.Wit.can_lbind.1 d
          cases d
      · obtain rfl : o = _ := d
        exact (if_neg h).mpr ⟨_, (Prod.mk.inj e).1⟩
  · obtain ⟨i, hi⟩ : ∃ i, i ∉ C.1 := by
      by_contra h
      have := C.2
      rw [eq_univ_iff_forall.2 fun i => not_not.1 fun k => h ⟨i, k⟩] at this
      simp at this
    obtain ⟨l, e⟩ := Any.Wit.exists_at (S := Any.Wit.alone (G := Any.Wit.toy C) one_le_two ⟨i, hi⟩) (mem_insert_self ..)
    exact ⟨_, l, e ▸ Any.Wit.honest_alone _ _⟩
end RimeEarned.Wit.Holder
