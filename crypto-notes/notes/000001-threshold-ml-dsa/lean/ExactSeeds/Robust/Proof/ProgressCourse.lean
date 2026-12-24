import ExactSeeds.Robust.Proof.ProgressCourseBase
/-! Progress: the views on the course of one message. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
variable {Y : Scene} {J : Turn Y} {m m' : Y.X.Mem} {w w' : Desk Y} {u u' v : Y.G.Sight} {e : Y.G.Msg} {y : Y.G.Dg × Y.G.Coins}
  {o o' : Y.G.H → Y.G.Answer Y.ρ} {h h' : Pledge Y} {x : Y.G.Test} {j : Y.G.H}
theorem pinned_next (p : Acc.Pinned m u) : Acc.Pinned m (Y.X.next u e y) := fun a h => p a h
theorem pinned_audit {g} (c : J.Ran m u) (n : Y.X.Named m J.r) (p : Acc.Pinned m' (Y.X.next u e y)) :
    Acc.Pinned m' (auditing Y.X.t (J.shut (Y.X.next u e y)) [] g) := fun a h => by
  obtain rfl : a = 0 := Nat.lt_one_iff.1 h
  have q : (Y.X.next u e y).key = .inl J.r := c.key
  obtain ⟨p₁, p₂⟩ := p 0 (by rw [Sched.run_count q, J.attempts]; exact Nat.one_pos)
  refine ⟨fun c w r => p₁ c w ?_, p₂⟩
  unfold Setup.Reads Setup.gates at r ⊢
  rw [q]
  exact r
/-- A run on one attempt has at most 17 rounds beside its levels, and an audit at most 3. -/
theorem Turn.Course.round_le (c : J.Course m u) (n : Y.X.Named m J.r) (g : u.step Y.X.t ≠ .stop) :
    u.round + 1 ≤ if u.au then Y.G.levels #J.r.O .audit + 3 else Y.G.levels #J.r.O .one + 17 := by
  obtain ⟨o, -, -, -, -, md, run, aud⟩ := c.facts n
  have gr := (c.leads n).grown
  have lv : u.levels = Y.G.levels #J.r.O (if u.au then .audit else .one) := by rw [Sight.levels, o, ← md]
  cases a : u.au
  · rw [a] at lv
    exact (Steps.run_round_le gr (run a).2.1 (by rw [J.attempts]; rfl) g).trans (by rw [lv]; rfl)
  · rw [a] at lv
    obtain ⟨s, -, q, -⟩ := aud a
    exact (Steps.audit_round_le gr q g).trans (by rw [lv]; rfl)
/-- A run stops only at a refusal. -/
theorem Turn.Ran.shuts (c : J.Ran m u) (n : Y.X.Named m J.r) (g : J.Gives m u e y) (s : (Y.X.next u e y).step Y.X.t = .stop) :
    Y.X.Shuts u e y (J.shut (Y.X.next u e y)) := by
  obtain ⟨d, vw, ref⟩ := Steps.stop_refuses (Leads.grown (.inl (c.inRun n))) c.key (by rw [J.attempts]; rfl) (by rw [J.gates]; rfl) J.slots g.1 s
  exact ⟨J.r, 0, c.key, by rw [J.attempts]; exact Nat.one_pos, d, ref, by rw [← vw]; rfl⟩
/-- An audit stops after its reveal, and only there. -/
theorem Turn.Course.audit_stop (c : J.Course m u) (n : Y.X.Named m J.r) (a : u.au = true) (g : u.step Y.X.t ≠ .stop) :
    (Y.X.next u e y).step Y.X.t = .stop ↔ u.Reveals Y.X.t :=
  let ⟨_, _, q, _⟩ := (c.facts n).2.2.2.2.2.2.2 a; Steps.audit_stop (c.leads n).grown q g
theorem Turn.Course.release (c : J.Course m u) (n : Y.X.Named m J.r) {a} (s : u.step Y.X.t = .release a) : a = 0 ∧ u.au = false ∧
    (u.seen 0).c = sampleInBall (Y.H (u.seen 0).ct) ∧ ∀ i, u.Sends Y.X.t (.bare (.release i) : Y.G.Elem .long) := by
  obtain ⟨r, q, st⟩ := Sched.step_own s trivial
  have au := Sched.run_au q
  cases ((c.facts n).2.2.2.2.2.2.1 au).2.1.symm.trans q
  obtain ⟨_, w, _, _, _, _, _, vw, -, lt, -⟩ := step_tail_release st
  have l₀ : a = 0 := by rw [J.attempts] at lt; simpa using lt
  subst l₀
  have ch := (c.leads n).grown.chal q 0
  rw [vw, List.head?_cons, chalOf] at ch
  simp only [if_pos lt, Prod.mk.injEq] at ch
  refine ⟨rfl, au, by rw [ch.2, ch.1], fun i => ⟨(⟨0, Y.most⟩, .release i), ?_⟩⟩
  unfold Sight.places
  dsimp only
  rw [if_pos rfl]
  exact mem_filter.2 ⟨mem_univ _, s, rfl⟩
theorem Mirror.mono {b b' p} (h : Mirror m b j p) (l : b ≤ b') : Mirror m b' j p :=
  { h with audits := fun a ha y hy => (h.audits a ha y hy).trans_le l }
theorem pinned_level (k : Acc.Level m m') (p : Acc.Pinned m u) : Acc.Pinned m' u := by
  obtain ⟨-, -, e₁, -, e₂, -, e₃⟩ := k
  have : m'.Out = m.Out := by
    funext c w
    unfold Mem.Out
    split <;> simp only [e₁, e₃]
  unfold Acc.Pinned
  rwa [this, e₂]
theorem Turn.Planned.apart {D} (p : J.Planned m w) (a : Apart D w w') : J.Planned m w' := by
  unfold Turn.Planned
  simp only [(a.held _).2.2]
  exact p
theorem Turn.Noted.apart {D R k} (p : J.Noted m w R u k) (a : Apart D w w') : J.Noted m w' R u k :=
  ⟨fun j z hz => let ⟨b, c, d⟩ := p.views j z hz; ⟨b, pinned_level a.level c, d⟩, p.count, p.keyed, p.ordered⟩
theorem Turn.At.paused (A : J.At m u o h w) : J.Paused (m.note u o) u w where
  base := A.base.mono keeps_note
  named := A.named
  made := A.made
  len := A.len
  planned := A.planned
  course := A.course.mono keeps_note
  goes := A.goes
  noted := ⟨fun j z hz => by
      obtain ⟨z₀, h₀, e, e'⟩ | ⟨e, e'⟩ := mem_note hz
      · obtain ⟨a, b, c, d⟩ := A.noted.views j z₀ h₀
        rw [e, e']
        exact ⟨leads_mono a keeps_note, b, c, d.imp_right fun ⟨d₁, d₂, d₃, d₄⟩ => ⟨d₁, d₂, fun k => (d₃ k).to_reflTransGen, d₄⟩⟩
      · obtain ⟨-, -, c, d, -⟩ := A.course.facts A.named
        rw [e, e']
        exact ⟨leads_mono (A.course.leads A.named) keeps_note, A.pinned, c, .inr ⟨d, rfl, fun _ => .refl, id⟩⟩,
    fun j => (count_note fun u => J.b ≤ (u.seen 0).name.1).trans (Nat.add_le_add_right (A.noted.count j) 1), fun j z hz k => by
      obtain ⟨z₀, h₀, e, -⟩ | ⟨e, -⟩ := mem_note hz <;> rw [e] at k ⊢
      exacts [A.noted.keyed j z₀ h₀ k, A.course.keyed], fun j => pairwise_note (A.noted.ordered j) fun z hz nz _ =>
      ((A.noted.views j z hz).2.2.2.resolve_left (by rw [nz]; exact lt_irrefl _)).2.2.1⟩
  mirror j hj := (A.mirror j hj).mono (by split_ifs <;> omega)
theorem Turn.Paused.apart (P : J.Paused m u w) (a : Apart ∅ w w') (b : Base m w') : J.Paused m u w' :=
  { P with
    base := b
    planned := P.planned.apart a
    noted := P.noted.apart a
    mirror := fun j hj => a.others j (notMem_empty j) ▸ P.mirror j hj }
theorem Turn.Noted.below {R k} (p : J.Noted m w R u k) (l : m.reqs.length = J.b + 2) (j) :
    ∀ z ∈ m.trail j, Y.X.Leads m Y.T z.u ∧ Acc.Pinned w.m z.u ∧ z.u.count = 1 ∧ (z.u.seen 0).name.1 < m.reqs.length := fun z hz =>
  let ⟨a, b, c, d⟩ := p.views j z hz; ⟨a, b, c, d.elim (by omega) fun d => by rw [d.1]; dsimp only; omega⟩
theorem Turn.Paused.rest (P : J.Paused m u w) : Rest m w :=
  ⟨P.base, fun j hj => (P.mirror j hj).mono (by rw [P.len]; omega), P.noted.below P.len⟩
theorem Turn.Shut.rest (S : J.Shut m v w) : Rest m w :=
  ⟨S.base, fun j hj => (S.mirror j hj).mono (by rw [S.len]; omega), S.noted.below S.len⟩
/-- A noted round with an item under the test of this message belongs to this message. -/
theorem Turn.Paused.under (P : J.Paused m u w) (c' : J.Course m u') (q : u'.check Y.X.t = some x) {z} (hz : z ∈ m.trail j) {asked c i}
    (d : Under Y.X.pk x asked z.u c i) : (z.u.seen 0).name = (J.b, 0) := by
  obtain ⟨lz, -, cz, -⟩ := P.noted.views j z hz
  obtain ⟨-, -, cu, nu, -⟩ := c'.facts P.named
  have lu := c'.leads P.named
  obtain ⟨k, ex⟩ := Steps.check_zero lu.grown cu q
  have x0 : x.seen 0 = u'.seen 0 := ex ▸ Steps.test_zero k
  have tags (e : (z.u.seen 0).tag = (u'.seen 0).tag) := (tag_inj P.base.tidy lz lu (by omega) (by omega) e).trans nu
  have fold {s} (p : ∃ a, z.u.Holds Y.X.t a s) (n : ∀ c x, s ≠ .plain c x) : (z.u.folding Y.X.t).seen 0 = z.u.seen 0 := by
    obtain ⟨a, p⟩ := p
    obtain rfl : a = 0 := by have := (lz.grown.holds_lt p).1; omega
    rw [folding_eq p n, Steps.test_zero]
  have plain {e : Y.G.Elem c} (d : ∃ y ∈ z.u.places Y.X.t e, ∃ i, x.covers i c y.2 ∧ (x.seen i).tag = (z.u.seen y.1).tag) :
      (z.u.seen 0).name = (J.b, 0) := by
    obtain ⟨y, hy, i, cov, e⟩ := d
    have y0 : y.1.val = 0 := by have := (lz.grown.holds_lt (Steps.holds_of_mem hy)).1; omega
    subst ex
    obtain ⟨b, lt, sb, -⟩ := test_seen lu.grown (by omega) cov
    obtain rfl : b = 0 := by omega
    exact tags (by rw [← y0, ← e, sb, y0])
  rcases i with _ | e
  · obtain ⟨k', ez⟩ := Steps.check_zero lz.grown cz d.1
    rw [← Steps.test_zero k', ← ez, x0, nu]
  · cases e
    case level => exact tags (by rw [← fold d.1 nofun, d.2.2.2, x0])
    case opened => exact tags (by rw [← fold d.1 nofun, d.2.2.2, x0])
    all_goals exact plain d.2.2
/-- At a reveal, each round whose commit is on the same test holds the entry that its member has revealed. -/
theorem Turn.At.entry (A : J.At m u o h w) (r : u.Reveals Y.X.t) (q : h.1 = some x) (hj : j ∈ u.O) {s} (e : o j = .revealed s) :
    (∃ z ∈ (m.note u o).trail j, z.u.check Y.X.t = some x) ∧
    ∀ z ∈ (m.note u o).trail j, z.u.check Y.X.t = some x → z.entry = some s.1 ∧ J.Hop m z.u u := by
  obtain ⟨u', x', c', hop, ck, hx, -⟩ := A.back r
  cases q.symm.trans hx
  have lu := c'.leads A.named
  obtain ⟨-, -, cu, nu, -⟩ := c'.facts A.named
  have af : Y.X.After u' u := .single hop.follows
  rw [note_revealed hj e]
  constructor
  · obtain ⟨d, y, g, -⟩ := hop
    obtain ⟨k, -, hk⟩ := g.2.2 fun rv => by rw [(reveals_silent rv).1] at ck; cases ck
    have nd : J.needed u' = u'.O := by
      unfold Turn.needed
      obtain ⟨_, _, _, s, -⟩ | ⟨s, -⟩ := Sched.check_iff.1 ck <;> rw [s]
    obtain ⟨z, hz, ez, -⟩ := hk j (by rw [nd, ← (after_key af).2.1]; exact hj)
    exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hz), by rw [marked_eq.1, ez, ck]⟩
  intro z hz cz
  rcases List.mem_append.1 hz with hz | hz
  swap
  · rw [List.mem_singleton.1 hz, (reveals_silent r).1] at cz; cases cz
  obtain ⟨z, hz₀, rfl⟩ := List.mem_map.1 hz
  rw [marked_eq.1] at cz ⊢
  obtain ⟨lz, -, one, cur⟩ := A.noted.views j z hz₀
  obtain ⟨k, ex⟩ := Steps.check_zero lu.grown cu ck
  obtain ⟨k', ez⟩ := Steps.check_zero lz.grown one cz
  have nz : (z.u.seen 0).name = (J.b, 0) := by rw [← Steps.test_zero k', ← ez, ex, Steps.test_zero, nu]
  have au : z.u.au = u.au := by
    rw [(after_key af).2.2.2.2.1, Bool.eq_iff_iff, ← use_audit cz, ← use_audit ck]
  obtain ⟨-, zn, path, -⟩ := cur.resolve_left (by rw [nz]; exact lt_irrefl _)
  obtain ⟨p, zp, pu⟩ := TransGen.tail'_iff.1 (path au)
  obtain ⟨kk, a, g, su⟩ := r
  have gp := Sched.grown_after lz.grown zp
  have cp := before_reveal gp pu su
  have cu' := before_reveal lu.grown hop.follows su
  obtain rfl : x = u'.test kk a := Option.some.inj (ck.symm.trans cu')
  have tk : p.task = u'.task := (after_task (.single pu)).symm.trans (after_task af)
  obtain ⟨k₂, e₂⟩ := Steps.check_zero gp ((after_key zp).2.2.2.2.2.trans one) cp
  obtain rfl : z.u = p := check_once lz.grown zp cz cp ⟨by rw [e₂, ez, Steps.test_zero, Steps.test_zero, (after_names zp 0).1], by
    unfold Sight.test; rw [tk]; cases u'.task <;> rfl⟩
  have eg : z.u.g = u'.g := by
    obtain ⟨_, _, -, e₁⟩ := pu
    obtain ⟨_, _, -, e₂⟩ := hop
    exact (next_g.2.symm.trans (congrArg Sight.prev e₁).symm).trans ((congrArg Sight.prev e₂).trans next_g.2)
  refine ⟨?_, Leads.unique A.base.tidy lz lu eg ▸ hop⟩
  unfold marked
  rw [if_pos ⟨au ▸ zn, au, (follows_round pu).symm⟩]
end ExactSeeds.Robust.Proof.Progress
