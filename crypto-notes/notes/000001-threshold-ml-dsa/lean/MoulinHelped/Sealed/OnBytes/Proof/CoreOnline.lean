import MoulinHelped.Sealed.OnBytes.Proof.CoreOnlineProc
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i : Party G} {run p : ℕ}

theorem speaking_eq {a : Proc G} {k c v th} (e₁ : a.memory.phases (k + 1) = some c) (e₂ : a.phase k = (v, th)) (x) : (speaking i a k x : Act D _) =
    get >>= fun e => let J (_ : Unit) : Act D (Word G) := do
        let b ← get
        let y ← (b.said.lookup (th, i)).elim (bodyOf <$> (move (.online (.next ((b.phases.lookup (v, i)).getD 0) x.1 ⟨fun _ => none, x.2, ∅⟩)) : Calls G _)) pure
        pure (.clear y (← tagged i th (faceAt c) y))
      if (e.phases.lookup (v, i)).isNone then beginning a v (c.transcript.past.getD 1 {}).request >>= J else J () := by
  unfold speaking; rw [e₁, e₂]
namespace Both
/-- The books with other runs of the game. -/
def reopened (w : Both D) (bs : List ((Dig × Party G) × Base G)) (ps : List ((Dig × Party G) × ℕ)) (z : GameState G) (f : Dig × Party G → List (Party G → Vals)) : Both D :=
  { w with B := { w.B with base := bs, phases := ps }, z := z, fedX := f }
/-- The phase begins in the game unless it has begun. -/
theorem Inv.open_phase (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (A : Apart w.s.seen) {g v₀ t x th H a ts msg X} (b : w.Began i false v₀ t x th H a ts msg)
    (hg : g ∈ t.signers \ G.corrupt) (ln : w.Line g x.rid) (fx : X ≠ [] → w.Begun v₀ i ∧ X <:+ w.fedX (v₀, i))
    (all : X = [] → ∀ k ∈ t.holders \ G.corrupt, (w.B.said.lookup (v₀, k)).isSome) {c : Proc G} {q} (ct : c.t = t) (cr : c.rid = x.rid) (cp : c.past = H.map (·.1))
    (cq : X = [] → q = (ts, msg)) : ∃ bs ps z f, (∀ (J : Unit → Act D (Word G)) (e : Books D), e.base = w.B.base → e.phases = w.B.phases →
      acts w.g (if (e.phases.lookup (v₀, i)).isNone then beginning c v₀ q >>= J else J ()) e (w.z, w.u) = acts w.g (J ()) { e with base := bs, phases := ps } (z, w.u)) ∧
    (w.reopened bs ps z f).Inv m ∧ (w.reopened bs ps z f).Begun v₀ i ∧ X <:+ f (v₀, i) := by
  by_cases bn : w.Begun v₀ i
  · refine ⟨w.B.base, w.B.phases, w.z, w.fedX, fun J e e₁ e₂ => ?_, h.mono (Nat.le_succ m), bn, by by_cases c : X = []; exacts [c ▸ List.nil_suffix, (fx c).2]⟩
    rw [if_neg (by rw [e₂, Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none, not_not]; exact bn), ← e₁, ← e₂]
  obtain rfl : X = [] := by_contra fun c => bn (fx c).1
  obtain ⟨bs, ps, z, e, I, bn', -⟩ := h.begin hG sd A b (all rfl) hg ln bn cr cp
  refine ⟨bs, ps, z, _, fun J c' e₁ e₂ => ?_, I, bn', List.nil_suffix⟩
  rw [if_pos (by rw [e₂, Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none]; exact bn), beginning_eq, cq rfl, ct]
  exact acts_then _ ((acts_then _ (e c' e₁ e₂)).trans (acts_pure ..))
theorem acts_tagged (h : w.Inv m) {c : Books D} (sh : c.shown = w.B.shown) (v) (S : Face G) (y σ) : acts w.g (tagged i v S y) c σ =
    .pure ((tagsOn D w.g w.K i v S y, { c with said := ((v, i), y) :: c.said, made := tagList D i v S y ++ c.made }), σ) := by
  have ec (j e) : rights w.g (c.echo i j v e) σ = .pure (echo w.g w.K i j v e, σ) := by
    have := h.echo i j v e σ
    rwa [Books.echo, Books.key, ← sh] at this
  refine (acts_then _ (acts_get ..)).trans ?_
  unfold tagsOn tagList
  split_ifs
  · exact (acts_then _ (acts_lift _ (rights_each fun j => ec j _))).trans ((acts_then _ (acts_set ..)).trans (acts_pure ..))
  · exact (acts_then _ (acts_pure ..)).trans ((acts_then _ (acts_set ..)).trans (acts_pure ..))
end Both
open Both
/-- A reply in an online phase. -/
theorem step_online (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (k x tags) : w.Steps i run (.inr (.give p (.online k x tags))) m := by
  by_cases aw : ∃ a ∈ (w.S.desk i).procs p, Awaits a k
  swap
  · refine Both.steps_none h (Nat.le_succ m) hi fun a a' hl _ ok => ⟨[], ?_, nofun, fun _ => ?_⟩
    · rw [online_none fun u => aw ⟨a, hl, u⟩]; rfl
    · rw [online_none fun u => aw ⟨a, hl, (ok.1.mended _).awaits.1 u⟩]; rfl
  obtain ⟨a, hl, aw⟩ := aw
  obtain ⟨u, -⟩ | ⟨a₀, a', u, hr, ok⟩ := h.procs i hi p
  · cases u.symm.trans hl
  cases hl.symm.trans u
  obtain ⟨H, b, spent, ts, msg, X, y₀, bg, past, -, bt, ph₀, -, sv, ph, sy₀, ld, sp, fx, own, sb, gone, once⟩ := ok.awaits aw
  have lo := bg.shape.1
  obtain ⟨wt, -, -, scr, s, hd, es, -⟩ := phase_stage lo ⟨y₀, sy₀⟩
  obtain rfl : s.2 = y₀ := Response.sent.inj (es.symm.trans sy₀)
  obtain ⟨κ, wt⟩ := Option.isSome_iff_exists.1 wt
  obtain ⟨e₀, fe, ne⟩ : ∃ e₀, shape D (w.P a.t b ts msg X).2 s.1 (only a.t.holders x) = shape D (w.P a.t b ts msg X).2 s.1 e₀ ∧ e₀ = only a.t.holders e₀ ∧ (X = [] → e₀ = 0) := by
    by_cases c : X = []
    · subst c
      obtain ⟨-, s', hs', -, l₁, l₂, -⟩ := phase_nil (D := D) (o := ora w.g) (ts := ts) (msg := msg) lo
      cases hd.symm.trans hs'
      exact ⟨0, by simp only [shape, l₁, l₂]; rfl, funext fun j => by simp [only], fun _ => rfl⟩
    · exact ⟨_, rfl, funext fun j => by simp only [only]; split_ifs <;> rfl, fun u => (c u).elim⟩
  generalize ev : (a.phase k).2 = v at ld sp
  generalize ev₀ : (a.phase k).1 = v₀ at bg sv ld fx once
  let v' := base w.g (.hash (Hashed.next v (shape D (w.P a.t b ts msg X).2 s.1 e₀).1).raw)
  let new : Seen G := [(.inl (.next v (shape D (w.P a.t b ts msg X).2 s.1 e₀).1), v')]
  let okL := passing D w.g w.K w.s.made i v (faceOf a.memory (k + 1))
  let inp : Command (types G V) ⊕ In G := .inr (.reply (shape D (w.P a.t b ts msg X).2 s.1 e₀).1 (shape D (w.P a.t b ts msg X).2 s.1 e₀).2 tags)
  let y := Hop.eval (answers (ora w.g) (streams w.g w.K i a.rid) (fun _ _ => 0) okL) (Sessions.step (V := V) D.level i (mine w.S.recs i) 0 a.memory (k + 1) inp)
  have L : lefts w.g i (a.take i D (mine w.S.recs i) (w.S.desk i).armed (.online k x tags)) w.s = (some (spoken (retag D w.g w.K i v' (k + 1) y).1,
      { a with memory := y.2, phase := update a.phase k (v₀, v') }), { w.s with seen := new ++ w.s.seen, made := madeBy D i v' (k + 1) y ++ w.s.made }) := by
    rw [online_some aw.1 ph wt hd, fe, ev, ev₀]
    refine (runs_bind ..).trans ?_
    rw [runs_want, does_hash]
    refine (runs_bind ..).trans ?_
    rw [show runs w.g true true true i _ _ = _ from lefts_inner a ..]; rfl
  refine steps_shell h hl hr L fun A bu => ?_
  -- the shadow
  obtain ⟨m'', q'', em, sh, hq⟩ : ∃ m'' q'', w.B.mended i a' = { a with memory := m'', quick := q'' } ∧ Shade a.memory m'' ∧ ∀ k, (q'' k).isSome = (a.quick k).isSome :=
    ⟨_, _, (ok.1.mended _).1, (ok.1.mended _).2⟩
  obtain ⟨c', pc, lk, hc⟩ : ∃ c', m''.phases (k + 1) = some c' ∧ Like (w.P a.t b ts msg X).2 c' ∧ c'.log.head? = some s := by
    obtain ⟨u, -⟩ | ⟨c, c₀, u, u', lk⟩ := ok.1.2.1.phases (k + 1)
    · cases u.symm.trans ph
    cases ph.symm.trans u
    have e₁ : m''.phases (k + 1) = some (told (some s.2) c₀) := by
      have := congrArg (·.memory.phases (k + 1)) em
      simp only [Books.mended, u', Option.map_some, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at this
      rw [← this, show a'.phase = a.phase by rw [ok.1.1], ev, sp]
    obtain ⟨u, -⟩ | ⟨c, c₁, u, u'', lk'⟩ := sh.phases (k + 1)
    · cases u.symm.trans ph
    cases ph.symm.trans u; cases e₁.symm.trans u''
    refine ⟨_, e₁, lk', ?_⟩
    have := lk.head
    rw [hd] at this
    rcases e : c₀.log with _ | ⟨⟨s₁, y₁⟩, l⟩
    · rw [e] at this; cases this
    · rw [e] at this; cases this; simp only [told, e]; rfl
  have A₀ : Apart w.s.seen := Heard.Apart.mono A (List.subset_append_right ..)
  let okR := passing D w.g w.K w.B.made i v (faceOf m'' (k + 1))
  have shp : shape D c' s.1 (only a.t.holders x) = shape D (w.P a.t b ts msg X).2 s.1 e₀ := by rw [← fe]; simp only [shape, lk.face]
  have mades {j e} : (j, i, v, e) ∈ w.s.made ↔ (j, i, v, e) ∈ w.B.made := ⟨fun u => (h.tags.mine _ _ _ _ u).resolve_right fun ⟨_, _, _, a₁, _⟩ =>
    Led.ne_tied A₀ bg.2.2.2.2.2.2.2.2 ld a₁.2.2.2, (h.tags.theirs ·)⟩
  let y' := Hop.eval (answers (ora w.g) 0 (fun _ _ => 0) okR) (Sessions.step (V := V) D.level i w.shares 0 m'' (k + 1) inp)
  obtain ⟨kin, sh'⟩ : Kin y.1.1 y'.1.1 ∧ Shade y.2 y'.2 := shade_step sh h.shares_pub (fun r hh tg e => ⟨by simp only [lastOf, pc, ph, hc, Option.mem_def.1 hd],
    fun j _ e => by simp only [okL, okR, passing, sh.face, mades]⟩) own
  have R : rights w.g (((w.B.mended i a').take i D w.shares (w.S.desk i).armed (.online k x tags)).via (w.B.mock i)) (w.z, w.u) =
      .pure (some (spoken (y'.1.1, 0), { a with memory := y'.2, phase := update a.phase k (v₀, v'), quick := q'' }), w.z, w.u) := by
    rw [em, online_some (a := { a with memory := m'', quick := q'' }) ⟨aw.1.1, by rw [← Option.not_isSome, hq k, Option.not_isSome]; exact aw.1.2⟩ pc (lk.wait.trans wt) hc]
    dsimp only
    rw [shp, ev, ev₀, Common.via_bind]
    refine (rights_then _ (rights_cell ..)).trans ?_
    rw [Common.via_bind]
    exact (rights_then _ (rights_inner hi w.B h.static.shown { a with memory := m'', quick := q'' } ..)).trans (rights_pure ..)
  -- the memory after the step
  have bt' : ∀ c ∈ a.memory.batch, c.transcript.task = a.t := bt ▸ batch_task bg.1.admit
  have out : y.2.batch = a.memory.batch ∧ (∀ k' ≠ k + 1, y.2.phases k' = a.memory.phases k') ∧
      (((y.1.1 = .quiet ∨ ∃ j, y.1.1 = .complaint j) ∧ ∃ c, y.2.phases (k + 1) = some c ∧ c.wait = none ∧ c.party = i) ∨
        Passes' a.memory (k + 1) i (shape D (w.P a.t b ts msg X).2 s.1 e₀).1 (shape D (w.P a.t b ts msg X).2 s.1 e₀).2 tags okL ∧ ∃ y₁, y.1.1 = .sent y₁ ∧ (w.P a.t b ts msg (e₀ :: X)).1.1 = .sent y₁ ∧
          y.2.phases (k + 1) = some (w.P a.t b ts msg (e₀ :: X)).2) := by
    have ow := owned_step (D := D) (o := ora w.g) (κ := streams w.g w.K i a.rid) (τ := fun _ _ => 0) (ok := okL) (l := mine w.S.recs i) (c := 0)
      (k := k + 1) (y := inp) own
    by_cases ps : Passes' a.memory (k + 1) i (shape D (w.P a.t b ts msg X).2 s.1 e₀).1 (shape D (w.P a.t b ts msg X).2 s.1 e₀).2 tags okL
    · obtain ⟨r₁, r₂, -⟩ := reply_pass (D := D) (o := ora w.g) (κ := streams w.g w.K i a.rid) (τ := fun _ _ => 0) (l := mine w.S.recs i) (c := 0) own ps
      obtain ⟨t₁, t₂⟩ := online_true (D := D) (i := i) (κ := streams w.g w.K i a.rid) (l := mine w.S.recs i) (c := 0) (e := e₀) bt' sb ph hd
      have e₂ : y.2 = _ := r₂.trans t₂
      have e₁ : y.1.1 = _ := r₁.trans t₁
      refine ⟨by rw [e₂], fun k' c => by rw [e₂]; exact update_of_ne c .., ?_⟩
      have here : y.2.phases (k + 1) = some (w.P a.t b ts msg (e₀ :: X)).2 := by rw [e₂]; exact update_self ..
      by_cases sd' : Said (w.P a.t b ts msg (e₀ :: X))
      · obtain ⟨y₁, s₁⟩ := sd'
        exact .inr ⟨ps, y₁, e₁.trans s₁, s₁, here⟩
      · obtain ⟨q₁, q₂⟩ := phase_end lo ⟨_, sy₀⟩ sd'
        exact .inl ⟨.inl (e₁.trans q₁), _, here, q₂, ow.2.1 _ _ here⟩
    · obtain ⟨r₁, -, r₃, r₄, r₅⟩ := reply_fail (D := D) (o := ora w.g) (κ := streams w.g w.K i a.rid) (τ := fun _ _ => 0) (l := mine w.S.recs i) (c := 0) own ps
      refine ⟨r₃ (by omega), r₄, .inl ⟨r₁, ?_⟩⟩
      obtain ⟨c, pc⟩ : ∃ c, y.2.phases (k + 1) = some c := by
        obtain ⟨c₀, e₀⟩ := Option.isSome_iff_exists.1 sb
        simp only [y, inp, eval_reply, e₀, ph, formed_quiet, ne_eq, not_true, if_false, eval_after]
        split
        exacts [⟨_, ph⟩, ⟨_, update_self ..⟩, ⟨_, update_self ..⟩]
      exact ⟨c, pc, r₅ (formed_quiet ..) c pc, ow.2.1 _ _ pc⟩
  obtain ⟨o₁, o₂, out⟩ := out
  have sb' : y'.2.batch.isSome := by
    obtain ⟨u, -⟩ | ⟨_, _, -, u, -⟩ := sh'.batch
    · rw [← o₁, u] at sb; cases sb
    · rw [u]; rfl
  have d₁ : ({ a with memory := y.2, phase := update a.phase k (v₀, v') } : Proc G).depth ≠ 0 := by simp [Proc.depth, o₁, sb]
  have d₂ : ({ a with memory := y'.2, phase := update a.phase k (v₀, v'), quick := q'' } : Proc G).depth ≠ 0 := by simp [Proc.depth, sb']
  have d₀ : a.depth ≠ 0 := by simp [Proc.depth, sb]
  simp only [stamp, aged, if_neg d₁, em] at bu ⊢
  refine ⟨spoken (y'.1.1, 0), { a with memory := y'.2, phase := update a.phase k (v₀, v'), quick := q'' }, ?_⟩
  simp only [if_neg d₂]
  let ev' : Event (layered D) := .step i run (.inr (.give p (.online k x tags))) (spoken (retag D w.g w.K i v' (k + 1) y).1, some (a.t, a.rid, a.age)) []
  have tr : True' w.g new := fun _ u => by cases List.mem_singleton.1 u; rfl
  have h₀ : (w.kept i new ev').Inv (m + 1) := h.keep tr A
  have line := h.line_next (run := run) (x := .inr (.give p (.online k x tags))) (y := spoken (retag D w.g w.K i v' (k + 1) y).1) (t₀ := a.t) (dS := w.S.desk)
    (dB := (w.kept i new ev').B.desk) hl A aw.1.1 d₀
  have told := h.told_step (run := run) (x := .inr (.give p (.online k x tags))) (y := spoken (retag D w.g w.K i v' (k + 1) y).1) (t₀ := a.t) (dS := w.S.desk)
    (dB := (w.kept i new ev').B.desk) hl A aw.1.1 d₀
  have st (n) : (update a.phase k (v₀, v') n).1 = (a.phase n).1 := by
    by_cases e : n = k
    · rw [e, update_self, ev₀]
    · rw [update_of_ne e]
  have once' (n) (u : (y.2.phases (n + 1)).isSome) (e : (update a.phase k (v₀, v') n).1 = v₀) : n = k :=
    by_contra fun d => d (once n (by rwa [o₂ _ (by omega)] at u) ((st n).symm.trans e))
  have far {v₁ d th₁ ts₁ m₁} (o : (.inl (.opening th₁ true ts₁ m₁), v₁) ∈ new ++ w.s.seen) (u : Beyond a v₁ d) :
      Beyond { a with memory := y.2, phase := update a.phase k (v₀, v'), age := a.age + 1 } v₁ d := by
    obtain ⟨n, e₁, c, e₂, e₃⟩ := u
    have d' : n ≠ k := by
      rintro rfl
      cases (opening_eq A o (List.mem_append_right _ (e₁.symm.trans ev₀ ▸ bg.seen))).2.1
    exact ⟨n, (st n).trans e₁, c, (o₂ _ (by omega)).trans e₂, e₃⟩
  have qk : (a.quick k).isSome = false := by rw [← Option.not_isNone, aw.1.2]; rfl
  have sp' {τ} (u : Spent a τ) : Spent { a with memory := y.2, phase := update a.phase k (v₀, v'), age := a.age + 1 } τ := by
    simp only [Spent, o₂ 0 (by omega)]; exact u
  have rd' (u : ready a.memory) : ready y.2 := by simp only [ready, o₂ 0 (by omega)]; exact u
  have ag : a.age ∈ ages (w.S.log.add ev') i a.rid := by rw [ages_step]; exact .head _
  rcases out with ⟨q, c, q₁, q₂⟩ | ⟨ps, y₁, e₁, s₁, here⟩
  · obtain ⟨e₁, -⟩ | ⟨_, _, e₁, -⟩ | ⟨_, _, _, _, e₁, -⟩ := kin
    rotate_left
    iterate 2 rcases q with q | ⟨_, q⟩ <;> cases q.symm.trans e₁
    have wd : spoken (y'.1.1, (0 : Party G → Mac)) = spoken (retag D w.g w.K i v' (k + 1) y).1 := by
      rcases q with q | ⟨_, q⟩ <;> simp only [spoken, retag, ← e₁, q]
    have md : madeBy D i v' (k + 1) y = [] := by rcases q with q | ⟨_, q⟩ <;> simp only [madeBy, q]
    refine ⟨w.B, w.z, w.u, w.fedX, w.opened, w.fedY, w.told, em ▸ R, trivial, fun d l => ?_, ?_⟩
    · rw [wd]; rcases q with q | ⟨_, q⟩ <;> simp only [spoken, retag, q] <;> exact acts_pure ..
    have := (h₀.mono (Nat.le_succ m)).seat (p := p) hi (ProcOk.stepped (v' := v') (ok.ext A) aw sh' hq o₁ o₂ ag fun H' b' pb at' => .inr ⟨c, false, ts, msg, q₁, by
      simp only [update_self, ev₀]; exact seen_sub bg.seen, by simp only [update_self, ev₀]; exact sv, qk, nofun, fun τ u => sp' (gone τ u),
      by simp only [update_self, ev₀]; exact once', .inl q₂⟩)
      (fun f v₁ t x₁ th H b ts msg b₁ s₁ l₁ _ _ e lt => let ⟨r₁, r₂, r₃⟩ := line f v₁ t x₁ th H b ts msg b₁ s₁ l₁ e lt; ⟨r₁, rd' r₂, fun τ u => sp' (r₃ τ u)⟩)
      fun v v₁ t x₁ th H b ts msg Y s₁ b₁ sm l₁ _ _ e lt => by simpa only [ev₀] using far b₁.seen (told v v₁ t x₁ th H b ts msg Y s₁ b₁ sm l₁ e lt)
    simp only [seated, kept, Both.ext, update_self, update_idem, ev₀] at this
    rw [md]; exact this
  obtain ⟨e₂, q⟩ | ⟨_, y₂, -, e₂⟩ | ⟨_, _, _, _, e₂, -⟩ := kin
  · rcases q with q | ⟨_, q⟩ <;> cases q.symm.trans e₁
  swap; · cases e₂.symm.trans e₁
  obtain ⟨g, hg, ln⟩ := good_signer (by rw [h.static.log]; exact h.static.bad) bu
  obtain ⟨-, -, -, scr₁, s₂, hs₂, -⟩ := phase_stage lo ⟨y₁, s₁⟩
  have tests := ps (s.1.echo, s.1.lists, s.1.spread, s.2) (by simp only [lastOf, ph, Option.mem_def.1 hd]; rfl)
  have tests' : let l := if s.1.spread then (shape D (w.P a.t b ts msg X).2 s.1 e₀).2 false else (shape D (w.P a.t b ts msg X).2 s.1 e₀).1.list
      (s.1.lists → l i = s.2.entry i) ∧ ∀ j ∈ s.1.echo.erase i, j ∉ G.corrupt → (j, i, v, D.wire.said (faceOf a.memory (k + 1)) j (l j)) ∈ w.B.made :=
    ⟨tests.1, fun k mk hk => mades.1 ((of_decide_eq_true (tests.2 k mk)).1.resolve_left hk)⟩
  obtain ⟨c₂, pc₂, lk₂⟩ : ∃ c₂, y'.2.phases (k + 1) = some c₂ ∧ Like (w.P a.t b ts msg (e₀ :: X)).2 c₂ := by
    obtain ⟨u, -⟩ | ⟨_, c₂, u, u', lk⟩ := sh'.phases (k + 1)
    · cases u.symm.trans here
    · cases here.symm.trans u; exact ⟨c₂, u', lk⟩
  have bg₀ : (w.kept i new ev').Began i false v₀ a.t (a.sown i) a.th H b ts msg := bg.ext A
  obtain ⟨bs, ps', z₁, f, e₃, h₁, bn, fx₁⟩ := Inv.open_phase (w := w.kept i new ev') hG sd h₀ A bg₀ hg ln fx (fun c k hk => by
      subst c
      by_cases e : k = i
      · exact e ▸ sv
      obtain ⟨-, s', hs', ec, -⟩ := phase_nil (D := D) (o := ora w.g) (ts := ts) (msg := msg) lo
      cases hd.symm.trans hs'
      cases Led.same h.static.seen.fun ld .first
      obtain ⟨_, u, -⟩ := h.tags.said _ _ _ _ (tests'.2 k (mem_erase.2 ⟨e, ec ▸ (mem_sdiff.1 hk).1⟩) (mem_sdiff.1 hk).2)
      exact Option.isSome_iff_exists.2 ⟨_, u⟩)
    (c := { a with memory := y'.2, phase := update a.phase k (v₀, v'), age := a.age + 1, quick := q'' }) (q := (c₂.transcript.past.getD 1 {}).request) rfl rfl past
    (fun c => by subst c; rw [lk₂.transcript, scr₁]; rfl)
  have ec : echoIn y.2 (k + 1) = s₂.1.echo := by simp only [echoIn, lastOf, here, Option.mem_def.1 hs₂]; rfl
  let fm := faceOf y.2 (k + 1)
  have ef : fm.echo = s₂.1.echo := (face_echo ..).trans ec
  obtain ⟨z₂, F, e₄, h₂, fx₂⟩ := h₁.feed (v := v) (v' := v') (S := fm) hG A bg₀ bn hd fx₁ (ld.mono (List.subset_append_right ..)) sp (.head _) s₁ ne tests'
    fun s' u => by cases hs₂.symm.trans u; exact ef.symm
  refine ⟨{ w.B with base := bs, phases := ps', said := ((v', i), y₁) :: w.B.said, made := Both.tagList D i v' fm y₁ ++ w.B.made }, z₂, w.u,
    update f (v₀, i) F, w.opened, w.fedY, w.told, em ▸ R, trivial, fun d l => ?_, ?_⟩
  · have ec₂ : faceAt c₂ = fm := by rw [lk₂.face]; simp only [fm, faceOf, here]
    simp only [spoken, retag, e₁, e₂, truly, pc, Option.elim_some, formed_eq D hc, shp]
    rw [speaking_eq (v := v₀) (th := v') pc₂ (update_self ..), ec₂]
    refine (acts_then _ (acts_get ..)).trans ?_
    refine (e₃ _ (shell w.B d l) rfl rfl).trans ?_
    refine (acts_then _ (acts_get ..)).trans ?_
    refine (acts_then _ (e₄ { shell w.B d l with base := bs, phases := ps' } rfl rfl)).trans ?_
    exact (acts_then _ (acts_tagged h (c := { shell w.B d l with base := bs, phases := ps' }) rfl ..)).trans (acts_pure ..)
  obtain ⟨u, -⟩ | ⟨a₁, a₂, u, -, ok₂⟩ := h₂.procs i hi p
  · cases u.symm.trans hl
  cases hl.symm.trans u
  have := h₂.seat (p := p) hi (ProcOk.stepped (v' := v') ok₂ aw sh' hq o₁ o₂ ag fun H' b' pb at' => by
      obtain ⟨-, -, rfl⟩ := At.same A bg₀.1 at'
      cases bg.2.2.2.2.1.symm.trans pb
      refine .inr ⟨_, false, ts, msg, here, ?_⟩
      simp only [update_self, ev₀]
      obtain ⟨f₃, _, _, _, _, _, _, _, b₃, s₃⟩ := h₂.begun_began bn
      cases (opening_eq A b₃.seen bg₀.seen).2.1
      refine ⟨seen_sub (e := ev') (dS := w.S.desk) (dB := w.B.desk) bg.seen, s₃, qk, nofun, fun τ u => sp' (gone τ u), once',
        .inr (.inr ⟨nofun, e₀ :: X, y₁, rfl, s₁, ?_, List.lookup_cons_self, fun _ => ⟨bn, by simp only [spoken', update_self]; exact fx₂⟩⟩)⟩
      show Led (new ++ w.s.seen) v₀ v' (commons D (ora w.g) a.t b ts msg (e₀ :: X))
      rw [commons_cons hd]; exact (ld.mono (List.subset_append_right new _)).next _ _ (.head _))
    (fun f₁ v₁ t x₁ th H b ts msg b₁ s₁ l₁ _ _ e lt => by
      have s₁' : w.Opened f₁ v₁ i := by
        cases f₁
        swap; · exact s₁
        refine (congrArg Option.isSome ?_).trans s₁
        refine (List.lookup_cons.trans ?_).symm
        rw [beq_false_of_ne fun c => by cases c; have := Heard.Apart.eq A b₁.2.2.2.2.2.2.2.2 (.head _); cases this]; rfl
      obtain ⟨t', x', H', b', b₂⟩ := h₀.began_at A b₁.2.2.2.2.2.2.2.2 s₁'
      obtain ⟨rfl, rfl, rfl⟩ := At.same (w := w.kept i new ev') A b₂.1 b₁.1
      obtain ⟨r₁, r₂, r₃⟩ := line f₁ v₁ _ _ th _ b' ts msg b₂ s₁' l₁ e lt
      exact ⟨r₁, rd' r₂, fun τ u => sp' (r₃ τ u)⟩)
    fun v₂ v₁ t x₁ th H b ts msg Y s₁ b₁ sm l₁ _ _ e lt => by
      simpa only [ev₀] using far b₁.seen (told v₂ v₁ t x₁ th H b ts msg Y s₁ (h₀.began_gave A b₁ b₁.1 b₁.2.2.2.2.2.2.1 b₁.2.2.2.2.1 b₁.2.2.2.2.2.1 b₁.seen) sm l₁ e lt)
  have md : madeBy D i v' (k + 1) y = (Both.tagList D i v' fm y₁).reverse := by simp only [madeBy, e₁, ec, ef, Both.tagList]; split_ifs <;> rfl
  simp only [seated, spoken', reopened, kept, Both.ext, update_self, update_idem, ev₀] at this
  rw [md]; exact this
end MoulinHelped.Sealed.OnBytes.Core
