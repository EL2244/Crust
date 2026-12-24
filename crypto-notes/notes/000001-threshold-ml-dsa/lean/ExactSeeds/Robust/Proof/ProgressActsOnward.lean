import ExactSeeds.Robust.Proof.ProgressActsSpoken
import ExactSeeds.Robust.Proof.ProgressActsFrame
import ExactSeeds.Robust.Proof.ProgressActsOne
/-! Progress: all honest members take a reply. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
variable {Y : Scene} {J : Turn Y} {m : Y.X.Mem} {w w' : Desk Y} {u : Y.G.Sight} {e : Y.G.Msg} {y : Y.G.Dg × Y.G.Coins}
  {o o' : Y.G.H → Y.G.Answer Y.ρ} {h h' : Pledge Y} {j : Y.G.H} {root : Option Y.G.Dg} {list : Option (Y.G.H → Y.G.Shown)}
theorem Turn.name_zero (J : Turn Y) : J.r.name 0 = (J.b, 0) := by rw [Request.name, J.attempts]; rfl
theorem Turn.Gives.follows (g : J.Gives m u e y) : Y.X.Follows u (Y.X.next u e y) := ⟨e, y, g.1, rfl⟩
theorem Turn.At.online (A : J.At m u o h w) : u.O = J.r.O := (A.course.facts A.named).1
theorem Turn.At.grown (A : J.At m u o h w) : Y.X.Grown u := Leads.grown (A.course.leads A.named)
theorem Turn.At.member (A : J.At m u o h w) : (u.O \ Y.X.C).Nonempty := Setup.honest (A.course.facts A.named).2.1
theorem reply_base {au n z} (b : Base m w) (a : Asks (.reply j au n e root list) w z w') : Base m w' :=
  act_base (j := j) (x := .reply j au n e root list) rfl b (fun _ _ k => nomatch k) a
theorem reply_apart {au n z} (a : Asks (.reply j au n e root list) w z w') : Apart {j} w w' :=
  act_apart (j := j) (x := .reply j au n e root list) rfl a
/-- Each honest member holds the view, and the list passes. -/
theorem Turn.At.holding (A : J.At m u o h w) (go : u.Goes Y.X.t) (r : Replies u o h h' root list) (hj : j ∈ u.O \ Y.X.C) :
    Holding (newest m u.au j) u list j (w.own j) := by
  have S := A.spoken j (A.online ▸ hj)
  refine ⟨A.grown, by rw [S.task, if_pos go], fun q k => ?_, fun q => ?_⟩
  · obtain ⟨live, a, b⟩ := S.run q k
    obtain rfl : live = true := b.2 go
    exact a
  · obtain ⟨E, hl, op, zero⟩ := r.pass q
    obtain ⟨z, s, ρ, ez, hs, fp, rings, es, rt, nl, ng, tr, -, -⟩ := S.reveal q
    obtain ⟨_, _, -, -, -, -, out⟩ := A.back q
    obtain rfl : z = E j := by
      have := ez.symm.trans (op j (mem_sdiff.1 hj).1).1
      exact Answer.revealed.inj this
    refine ⟨E, hl, s, ⟨hs, by rw [rt]; nofun, nl, ng, es⟩, ?_, fun c hc => fp ▸ zero c ((rings c).1 hc)⟩
    rw [rt, ← tr]
    congr 3
    funext l
    rw [fp]
    split_ifs with k
    exacts [(op l k).2.1, (out l k).symm]
/-- A reveal follows a commit. -/
theorem Turn.At.before (A : J.At m u o h w) (g : J.Gives (m.note u o) u e y) (q : (Y.X.next u e y).Reveals Y.X.t) :
    ∃ x, u.check Y.X.t = some x ∧ ¬ u.Reveals Y.X.t := by
  obtain ⟨k, a, g', q⟩ := q
  have c := before_reveal A.grown g.follows q
  exact ⟨_, c, fun k => by simp [(reveals_silent k).1] at c⟩
/-- The next reveal or commit is open to each honest member. -/
theorem Turn.At.may (A : J.At m u o h w) (g : J.Gives (m.note u o) u e y) (hj : j ∈ u.O \ Y.X.C) :
    MaySpeak (Y.X.next u e y) j (w.own j) := by
  have P := A.paused
  have af : Y.X.After u (Y.X.next u e y) := .single g.follows
  have cv := P.course.next g
  have lv := cv.leads P.named
  refine ⟨fun q => ?_, fun x c => ⟨?_, (after_key af).2.1 ▸ hj, ((Leads.grown lv).check c).1⟩⟩
  · obtain ⟨x, c, nq⟩ := A.before g q
    obtain ⟨_, _, -, k⟩ := (A.spoken j (A.online ▸ hj)).send nq
    obtain ⟨s, hs, -, a, -, b, -⟩ := k x c
    exact ⟨s, next_g.2 ▸ hs, a, b⟩
  · by_contra k
    have M := P.mirror j (mem_sdiff.1 hj).2
    obtain ⟨z, hz, ez⟩ := M.seats _ k
    obtain ⟨lz, -, -, cl⟩ := P.noted.views j z (M.trail ▸ hz)
    have same := Leads.unique P.base.tidy lz lv ez
    rw [same, (cv.facts P.named).2.2.2.1] at cl
    rcases cl with cl | ⟨-, -, cl, -⟩
    · exact lt_irrefl _ cl
    · have := after_round (cl (after_key af).2.2.2.2.1)
      rw [follows_round g.follows] at this
      omega
theorem Turn.At.sent (A : J.At m u o h w) (k : u.key = .inl J.r) {w₁} (a : Apart univ w w₁) : Sent Y.X.C w₁.st J.r [] := fun l hl hc => by
  obtain ⟨live, ru, -⟩ := (A.spoken l (mem_sdiff.2 ⟨hl, hc⟩)).run _ k
  obtain ⟨x, hx, e⟩ := a.runs l J.r ⟨_, List.mem_of_getElem? ru, rfl⟩
  exact ⟨x, hx, e, List.nil_prefix⟩

section Onward
variable (A : J.At m u o h w) (g : J.Gives (m.note u o) u e y) (r : Replies u o h h' root list)
  (run : Runs (toAll Y.H Y.E u.O fun j => .reply j u.au (((m.note u o).tasks u.au j).length - 1) e root list) w o' w')
include A g r run
theorem onward_at' (n : (Y.X.next u e y).step Y.X.t ≠ .stop) : J.At (m.note u o) (Y.X.next u e y) o' h' w' ∧ Apart univ w w' := by
  have P := A.paused
  have af : Y.X.After u (Y.X.next u e y) := .single g.follows
  obtain ⟨ek, eO, -, -, eau, -⟩ := after_key af
  have cv := P.course.next g
  have rt (q : (Y.X.next u e y).Reveals Y.X.t) : root ≠ none ∧ ¬ u.Reveals Y.X.t := by
    obtain ⟨x, c, nq⟩ := A.before g q
    obtain ⟨-, -, ρ, k, -⟩ := r.root (by simp [c])
    exact ⟨by simp [k], nq⟩
  obtain ⟨base, ap, K, given⟩ := toAll_last (Base (m.note u o))
    (fun w₂ => (Y.X.next u e y).step Y.X.t = .release 0 → (J.r.msg, assemble Y.X.A Y.X.t ((Y.X.next u e y).seen 0).tops
      ((Y.X.next u e y).seen 0).ct ((Y.X.next u e y).seen 0).c
      (modq (w.st.values.nonce (J.b, 0)) + scale ((Y.X.next u e y).seen 0).c (modq Y.s.1))) ∈ w₂.st.given)
    (fun j z p' => ∃ p, Took (newest m u.au j) u (Y.X.next u e y) (w.own j) p ∧ Speaks (newest m u.au j) (Y.X.next u e y) (root.getD y.1) z j p p')
    (fun j hj w₁ z w₂ b a eq ask => by
      obtain ⟨p, tk, sp, gv⟩ := reply_goes (n := newest m u.au j) (eq ▸ A.holding g.1.1 r hj)
        (fun au q => n ((A.course.audit_stop A.named au A.goes).2 q)) g.1 g.2.1 n rt (eq ▸ A.may g hj) ask
      refine ⟨reply_base b ask, reply_apart ask, ⟨p, eq ▸ tk, sp⟩, fun q => ?_⟩
      have k := ((A.course.facts A.named).2.2.2.2.2.2.1 (eau ▸ (cv.release P.named q).2.1)).2.1
      have := gv _ 0 k q (A.sent k a)
      rwa [J.name_zero, a.values] at this) P.base run A.member
  refine ⟨⟨base, P.named, P.made, P.len, P.planned.apart ap, cv, pinned_level ap.level (pinned_next A.pinned), n,
    ⟨fun j z hz => ?_, fun j => ?_, P.noted.keyed, P.noted.ordered⟩,
    fun j hc => ?_, fun j hj => ?_, fun q => ?_, ap.values ▸ given⟩, ap.mono (subset_univ _)⟩
  · obtain ⟨a, b, c, d⟩ := P.noted.views j z hz
    refine ⟨a, pinned_level ap.level b, c, d.imp_right fun ⟨d₁, d₂, d₃, d₄⟩ => ⟨d₁, d₂, fun k => ?_, fun k => eau.trans (d₄ k)⟩⟩
    exact TransGen.tail' (d₃ (k.trans eau)) g.follows
  · have := P.noted.count j
    rw [follows_round g.follows, spent, eau, eO]
    exact this
  · rw [eau]
    by_cases hj : j ∈ u.O
    · obtain ⟨p, tk, sp⟩ := K j (mem_sdiff.2 ⟨hj, hc⟩)
      exact sp.mirror ((A.mirror j hc).still tk.still) (by rw [eau]; rfl) (eO ▸ hj)
    · rw [ap.others j fun k => hj (mem_sdiff.1 k).1]
      exact (A.mirror j hc).note_out (eO ▸ hj)
  · have hj' : j ∈ u.O \ Y.X.C := A.online ▸ hj
    obtain ⟨p, tk, sp⟩ := K j hj'
    have S := A.spoken j hj
    rw [eau]
    refine sp.spoken ?_ (fun q k => tk.run q (ek ▸ k)) (fun l k => tk.still.opened ▸ S.list l (ek ▸ k)) fun q s hs => ?_
    · rw [eau, tk.still.tasks]
      exact (List.getElem?_eq_some_iff.1 S.task).1
    · obtain ⟨x, c, nq⟩ := A.before g q
      obtain ⟨k, d, ed, sd⟩ := S.send nq
      obtain ⟨s', hs', fr, -, nl, ng, dn, cm⟩ := sd x c
      obtain ⟨-, hd, ρ, er, tr⟩ := r.root (by simp [c])
      rw [tk.seat nq, next_g.2, hs'] at hs
      obtain rfl := Option.some.inj hs
      rw [next_g.2, er, hd j hj' k d ed, r.test, c, fr, eO]
      exact ⟨rfl, fun c => by simp [Sight.frame], nl, ng, tr, dn, cm⟩
  · obtain ⟨x, c, -⟩ := A.before g q
    exact ⟨u, x, P.course, ⟨e, y, g, rfl⟩, c, r.test.trans c, eO ▸ (r.root (by simp [c])).1⟩
theorem onward_shut' (a : u.au = false) (n : (Y.X.next u e y).step Y.X.t = .stop) :
    J.Shut (m.note u o) (Y.X.next u e y) w' ∧ Apart univ w w' := by
  have P := A.paused
  have af : Y.X.After u (Y.X.next u e y) := .single g.follows
  obtain ⟨-, key, ran⟩ := (P.course.facts P.named).2.2.2.2.2.2.1 a
  have sh := ran.shuts P.named g n
  obtain ⟨base, ap, K, -⟩ := toAll_last (Base (m.note u o)) (fun _ => True)
    (fun j _ p' => Still (w.own j) p' ∧ p'.ended = J.shut (Y.X.next u e y) :: (w.own j).ended ∧ (J.shut (Y.X.next u e y)).1 ∈ p'.party.refused)
    (fun j hj w₁ z w₂ b _ eq ask => ⟨reply_base b ask, reply_apart ask,
      eq ▸ reply_stops (n := newest m u.au j) (eq ▸ A.holding g.1.1 r hj) key (by rw [J.attempts]; rfl) g.1 g.2.1 n sh ask, trivial⟩)
    P.base run A.member
  refine ⟨⟨base, P.named, P.made, P.len, P.planned.apart ap, ⟨u, e, y, ran, g, rfl, sh⟩, pinned_level ap.level (pinned_next A.pinned),
    ⟨fun j z hz => ?_, fun j => ?_, P.noted.keyed, P.noted.ordered⟩, fun j hc => ?_, fun j hj => ?_⟩, ap.mono (subset_univ _)⟩
  · obtain ⟨a, b, c, d⟩ := P.noted.views j z hz
    exact ⟨a, pinned_level ap.level b, c, d.imp_right fun ⟨d₁, d₂, _, d₄⟩ =>
      ⟨d₁, d₂, fun _ => trivial, fun k => (after_key af).2.2.2.2.1.trans (d₄ k)⟩⟩
  · have := P.noted.count j
    have l := A.course.round_le A.named A.goes
    simp only [spent, a, Bool.false_eq_true, if_false] at this l
    omega
  · have M := A.mirror j hc
    simp only [a, Bool.false_eq_true, if_false] at M
    by_cases hj : j ∈ u.O
    · exact M.still (K j (mem_sdiff.2 ⟨hj, hc⟩)).1
    · rwa [ap.others j fun k => hj (mem_sdiff.1 k).1]
  · obtain ⟨-, k, k'⟩ := K j (A.online ▸ hj)
    exact ⟨by rw [k]; exact List.find?_cons_of_pos (decide_eq_true J.name_zero), k'⟩
theorem onward_passed' (a : u.au = true) (n : u.Reveals Y.X.t) : Rest (m.note u o) w' ∧ (J.b, 0) ∈ w'.L.passed ∧ Apart univ w w' := by
  have R := A.paused.rest
  obtain ⟨s, -, key, name⟩ := (A.course.facts A.named).2.2.2.2.2.2.2 a
  obtain ⟨base, ap, K, M⟩ := toAll_last (Base (m.note u o)) (fun w₂ => (J.b, 0) ∈ w₂.L.passed) (fun j _ p' => Still (w.own j) p')
    (fun j hj w₁ z w₂ b _ eq ask => by
      obtain ⟨st, ps⟩ := reply_passed (n := newest m u.au j) (eq ▸ A.holding g.1.1 r hj) a n ask
      refine ⟨reply_base b ask, reply_apart ask, eq ▸ st, ps ?_⟩
      rw [eq, List.getD_eq_getElem?_getD, (A.spoken j (A.online ▸ hj)).list _ key]
      simp [name]) R.base run A.member
  refine ⟨⟨base, fun j hc => ?_, fun j z hz => ?_⟩, M, ap.mono (subset_univ _)⟩
  · by_cases hj : j ∈ u.O
    · exact (R.mirror j hc).still (K j (mem_sdiff.2 ⟨hj, hc⟩))
    · rw [ap.others j fun k => hj (mem_sdiff.1 k).1]
      exact R.mirror j hc
  · obtain ⟨a, b, c⟩ := R.views j z hz
    exact ⟨a, pinned_level ap.level b, c⟩
end Onward
end ExactSeeds.Robust.Proof.Progress
