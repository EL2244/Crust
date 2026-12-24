import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreOnlineProc
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf lastOf Loaded Heard' Plain lockAt scriptOf
  phase_stage phase_nil phase_fixed phase_echo phase_end commons_length commons_cons suffix_cons_of online_honest echoIn Passes' Kin formed_quiet shape formed_eq face_echo back_said)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Sealed.OnBytes.Core (Awaits online_none online_some shade_step owned_step reply_pass reply_fail online_true eval_reply eval_after madeBy)
variable {w : Both W} {m : ℕ} {i : Party G} {run p : ℕ}

theorem speaking_eq {a : Seat G} {k c v th} (e₁ : a.proc.memory.phases (k + 1) = some c) (e₂ : a.proc.phase k = (v, th)) (x) : (speaking i a k x : Act W _) =
    get >>= fun e => let J (_ : Unit) : Act W (Word G) := do
        let b ← get
        let y ← (b.said.lookup (th, i)).elim (bodyOf <$> (deed (.next ((b.phases.lookup (v, i)).getD 0) x.1 x.2) : Deeds G _)) pure
        pure (.clear y (← tagged i a.ring th (faceAt c) y))
      if (e.phases.lookup (v, i)).isNone then beginning a.proc v (c.transcript.past.getD 1 {}).request >>= J else J () := by
  obtain ⟨rfl, rfl⟩ : (a.proc.phase k).1 = v ∧ (a.proc.phase k).2 = th := by rw [e₂]; exact ⟨rfl, rfl⟩
  unfold speaking; dsimp only; rw [e₁]
namespace Both
/-- The books with other runs of the game. -/
def reopened (w : Both W) (bs : List ((Dig × Party G) × Base G)) (ps : List ((Dig × Party G) × ℕ)) (z : GameState G) (f : Dig × Party G → List (Party G → Vals)) : Both W :=
  { w with B := { w.B with base := bs, phases := ps }, z := z, fedX := f }
/-- The phase begins in the game unless it has begun. -/
theorem Inv.open_phase (hG : G.Ok) (h : w.Inv (m + 1)) (A : w.s.seen.Apart) {g v₀ o th H a ts msg X} (b : w.Began i false v₀ o th H a ts msg)
    (hg : g ∈ o.t.signers \ G.corrupt) (ln : w.Line g o.x.rid) (fx : X ≠ [] → w.Begun v₀ i ∧ X <:+ w.fedX (v₀, i))
    (all : X = [] → ∀ k ∈ o.t.holders \ G.corrupt, (w.B.said.lookup (v₀, k)).isSome) {c : Proc G} {q} (ct : c.t = o.t) (cr : c.rid = o.x.rid) (cp : c.past = H.map (·.1))
    (cq : X = [] → q = (ts, msg)) : ∃ bs ps z f, (∀ (J : Unit → Act W (Word G)) (e : Books W), e.base = w.B.base → e.phases = w.B.phases →
      acts w.g (if (e.phases.lookup (v₀, i)).isNone then beginning c v₀ q >>= J else J ()) e w.σ =
        acts w.g (J ()) { e with base := bs, phases := ps } (w.d, z, w.u, w.used)) ∧
    (w.reopened bs ps z f).Inv m ∧ (w.reopened bs ps z f).Begun v₀ i ∧ X <:+ f (v₀, i) := by
  by_cases bn : w.Begun v₀ i
  · refine ⟨w.B.base, w.B.phases, w.z, w.fedX, fun J e e₁ e₂ => ?_, h.mono (Nat.le_succ m), bn, by by_cases c : X = []; exacts [c ▸ List.nil_suffix, (fx c).2]⟩
    rw [if_neg (by rw [e₂, Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none, not_not]; exact bn), ← e₁, ← e₂]
  obtain rfl : X = [] := by_contra fun c => bn (fx c).1
  obtain ⟨bs, ps, z, e, I, bn', -⟩ := h.begin hG A b (all rfl) hg ln bn cr cp
  refine ⟨bs, ps, z, _, fun J c' e₁ e₂ => ?_, I, bn', List.nil_suffix⟩
  rw [if_pos (by rw [e₂, Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none]; exact bn), beginning_eq, cq rfl, ct]
  exact acts_then _ ((acts_then _ (e c' e₁ e₂)).trans (acts_pure ..))
theorem acts_tags (h : w.Inv m) {c : Books W} (sh : c.shown = w.B.shown) (κ v) (S : Face G) (y σ) : acts w.g (tagged i κ v S y) c σ =
    .pure ((tagsOn W w.g w.K i κ v S y, { c with said := ((v, i), y) :: c.said, made := tagList W i κ v S y ++ c.made }), σ) := by
  have ec (j e) : rights w.g (c.echo i κ j true v e) σ = .pure (echo w.g w.K i κ j true v e, σ) := rights_echoAt (sh ▸ h.static.shown) ..
  refine (acts_then _ (acts_get ..)).trans ?_
  unfold tagsOn tagList
  split_ifs
  · exact (acts_then _ (acts_lift _ (rights_each fun j => ec j _))).trans ((acts_then _ (acts_set ..)).trans (acts_pure ..))
  · exact (acts_then _ (acts_pure ..)).trans ((acts_then _ (acts_set ..)).trans (acts_pure ..))
end Both
open Both in
/-- A reply in an online phase. -/
theorem step_online (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (k x tags) :
    w.Steps i run (.inr (.give p (.layer (.online k x tags)))) m := by
  by_cases aw : ∃ a ∈ (w.S.desk i).procs p, Awaits a.proc k
  swap
  · refine Both.steps_none h (Nat.le_succ m) hi fun a a' hl _ ok => ⟨[], ?_, ⟨nofun, nofun⟩, nofun, fun _ => ?_⟩
    · rw [idle_online fun u => aw ⟨a, hl, u⟩]; rfl
    · dsimp only; rw [idle_online fun u => aw ⟨a, hl, (ok.1.mended _).2.2.awaits.1 u⟩]; exact rights_pure ..
  obtain ⟨c, hl, aw⟩ := aw
  obtain ⟨u, -⟩ | ⟨a₀, a', u, hr, ok⟩ := h.procs i hi p
  · cases u.symm.trans hl
  cases hl.symm.trans u
  obtain ⟨o, H, b, spent, ts, msg, X, y₀, fl, -, bg, past, -, bt, ph₀, -, sv, ph, sy₀, ld, sp, fx, own, sb, gone, once⟩ := ok.awaits aw
  obtain ⟨a, κ', sh₀, st₀, ab₀⟩ := c
  obtain ⟨et, ex, rfl⟩ : a.t = o.t ∧ a.sown i = o.x ∧ κ' = o.ring := fl
  dsimp only at *
  have er : a.rid = o.x.rid := by rw [← ex]; rfl
  rw [et] at ph sy₀ ld
  have lo := bg.form.1
  have bb : isBatch a.t := et ▸ bg.2.2.1
  obtain ⟨wt, -, -, scr, s, hd, es, -⟩ := phase_stage lo ⟨y₀, sy₀⟩
  obtain rfl : s.2 = y₀ := Response.sent.inj (es.symm.trans sy₀)
  obtain ⟨κ, wt⟩ := Option.isSome_iff_exists.1 wt
  obtain ⟨e₀, fe, ne⟩ : ∃ e₀, shape (formOf W) (w.P o.t b ts msg X).2 s.1 (only a.t.holders x) = shape (formOf W) (w.P o.t b ts msg X).2 s.1 e₀ ∧ e₀ = only o.t.holders e₀ ∧ (X = [] → e₀ = 0) := by
    by_cases c : X = []
    · subst c
      obtain ⟨-, s', hs', -, l₁, l₂, -⟩ := phase_nil (D := formOf W) (o := ora w.g) (ts := ts) (msg := msg) lo
      cases hd.symm.trans hs'
      exact ⟨0, by simp only [shape, l₁, l₂]; rfl, funext fun j => by simp [only], fun _ => rfl⟩
    · exact ⟨_, rfl, funext fun j => by simp only [only, et]; split_ifs <;> rfl, fun u => (c u).elim⟩
  generalize ev : (a.phase k).2 = v at ld sp
  generalize ev₀ : (a.phase k).1 = v₀ at bg sv ld fx once
  let c : Seat G := ⟨a, o.ring, sh₀, st₀, ab₀⟩
  let v' := base w.g (.hash (Hashed.next v (shape (formOf W) (w.P o.t b ts msg X).2 s.1 e₀).1).raw)
  let new : Seen G := [(.inl (.next v (shape (formOf W) (w.P o.t b ts msg X).2 s.1 e₀).1), v')]
  let okL := passing W w.g w.K w.s.made i o.ring v (faceOf a.memory (k + 1))
  let τ (_ : Party G) (_ : Vals) : Mac := 0
  let inp : Command (types G Unit) ⊕ In G := .inr (.reply (shape (formOf W) (w.P o.t b ts msg X).2 s.1 e₀).1 (shape (formOf W) (w.P o.t b ts msg X).2 s.1 e₀).2 tags)
  let y := Hop.eval (answers (ora w.g) 0 τ okL) (Sessions.step (formOf W).level i (sharesOf i c) 0 a.memory (k + 1) inp)
  have L : lefts w.g i (c.take i W (w.S.desk i).armed (.layer (.online k x tags))) w.s = (some (spoken (retag W w.g w.K i o.ring v' (k + 1) y).1,
      { c with proc := { a with memory := y.2, phase := update a.phase k (v₀, v') } }, none),
      { w.s with seen := new ++ w.s.seen, made := madeOn W i o.ring v' (k + 1) y ++ w.s.made }) := by
    rw [take_online, if_pos bb, online_some aw.1 ph wt hd, fe, ev, ev₀]
    simp only [lefts, runs_map, old_bind, old_want, runs_bind, runs_wish, does_hash]
    rw [show runs w.g true true true true i _ _ = _ from lefts_inner a 0 _ _ _ _ _ _ sb _]; rfl
  refine Both.steps_shell h hl hr L fun A₁ bu _ => ?_
  have A : Seen.Apart (new ++ w.s.seen) := A₁.1
  -- the shadow
  obtain ⟨m'', q'', sh', em, sh, hq⟩ : ∃ m'' q'' sh', w.B.mended i a' = ⟨{ a with memory := m'', quick := q'' }, o.ring, sh', st₀, ab₀⟩ ∧ Shade a.memory m'' ∧
      ∀ k, (q'' k).isSome = (a.quick k).isSome := by
    obtain ⟨r₁, r₂, r₃, r₄⟩ := ok.1.mended w.B (i := i)
    generalize w.B.mended i a' = q at *
    obtain ⟨q₁, q₂, q₃, q₄, q₅⟩ := q
    exact ⟨q₁.memory, q₁.quick, q₃, by cases r₁; cases r₂; exact congrArg (Seat.mk · _ _ _ _) r₃, r₄⟩
  obtain ⟨c', pc, lk, hc⟩ : ∃ c', m''.phases (k + 1) = some c' ∧ Like (w.P o.t b ts msg X).2 c' ∧ c'.log.head? = some s := by
    obtain ⟨u, -⟩ | ⟨c, c₀, u, u', lk⟩ := ok.1.2.2.2.1.phases (k + 1)
    · cases u.symm.trans ph
    cases ph.symm.trans u
    have e₁ : m''.phases (k + 1) = some (told (some s.2) c₀) := by
      have := congrArg (·.proc.memory.phases (k + 1)) em
      simp only [Books.mended, u', Option.map_some, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at this
      rw [← this, show a'.proc.phase = a.phase by rw [ok.1.2.2.1], ev, sp]
    obtain ⟨u, -⟩ | ⟨c, c₁, u, u'', lk'⟩ := sh.phases (k + 1)
    · cases u.symm.trans ph
    cases ph.symm.trans u; cases e₁.symm.trans u''
    refine ⟨_, e₁, lk', ?_⟩
    have := lk.head
    rw [hd] at this
    rcases e : c₀.log with _ | ⟨⟨s₁, y₁⟩, l⟩
    · rw [e] at this; cases this
    · rw [e] at this; cases this; simp only [told, e]; rfl
  have A₀ : w.s.seen.Apart := A.mono (List.subset_append_right ..)
  let c₀ : Seat G := ⟨{ a with memory := m'', quick := q'' }, o.ring, sh', st₀, ab₀⟩
  let okR := passing W w.g w.K w.B.made i o.ring v (faceOf m'' (k + 1))
  have shp : shape (formOf W) c' s.1 (only a.t.holders x) = (shape (formOf W) (w.P o.t b ts msg X).2 s.1 e₀) := by rw [← fe]; simp only [shape, lk.face]
  have mades {n j e} : (n, j, i, v, e) ∈ w.s.made ↔ (n, j, i, v, e) ∈ w.B.made := ⟨fun u => (h.tags.mine _ _ _ _ _ u).resolve_right fun ⟨_, _, a₁, _⟩ =>
    a₁.ne_led A₀ bg.op ld, (h.tags.theirs ·)⟩
  let y' := Hop.eval (answers (ora w.g) 0 (fun _ _ => 0) okR) (Sessions.step (formOf W).level i (sharesOf i c₀) 0 m'' (k + 1) inp)
  obtain ⟨kin, sh₁⟩ : Kin y.1.1 y'.1.1 ∧ Shade y.2 y'.2 := shade_step (D := formOf W) sh (by simp only [List.map_map]; rfl)
    (fun r hh tg e => ⟨by simp only [lastOf, pc, ph, hc, Option.mem_def.1 hd], fun j _ e => by simp only [okL, okR, passing, sh.face, mades]⟩) own
  have R (t n) : rights w.g ((c₀.take i W (w.S.desk i).armed (.layer (.online k x tags))).via (w.B.mock i t n)) w.σ =
      .pure (some (spoken (y'.1.1, 0), { c₀ with proc := { a with memory := y'.2, phase := update a.phase k (v₀, v'), quick := q'' } }, none), w.σ) := by
    rw [take_online, if_pos bb, online_some (a := { a with memory := m'', quick := q'' }) ⟨aw.1.1, by rw [← Option.not_isSome, hq k, Option.not_isSome]; exact aw.1.2⟩ pc (lk.wait.trans wt) hc]
    dsimp only
    rw [shp, ev, ev₀, Hop.via_map, old_bind, Hop.via_bind]
    refine rights_map (a := some (spoken (y'.1.1, 0), { a with memory := y'.2, phase := update a.phase k (v₀, v'), quick := q'' })) _
      ((rights_then (a := v') (σ' := w.σ) _ ((rights_then (p := cell (.base (.hash (Hashed.next v (shape (formOf W) (w.P o.t b ts msg X).2 s.1 e₀).1).raw))) pure (rights_cell ..)).trans (rights_pure ..))).trans ?_)
    rw [old_bind, Hop.via_bind]
    exact (rights_then _ (rights_inner h.static.shown { a with memory := m'', quick := q'' } ..)).trans (rights_pure ..)
  -- the memory after the step
  have bt' : ∀ c ∈ a.memory.batch, c.transcript.task = o.t := by
    rw [bt, Both.A, Core.run_batch bg.2.2.1]; exact OnBytes.Core.batch_task bg.batch.2
  have out : y.2.batch = a.memory.batch ∧ (∀ k' ≠ k + 1, y.2.phases k' = a.memory.phases k') ∧
      (((y.1.1 = .quiet ∨ ∃ j, y.1.1 = .complaint j) ∧ ∃ c, y.2.phases (k + 1) = some c ∧ c.wait = none ∧ c.party = i) ∨
        Passes' a.memory (k + 1) i (shape (formOf W) (w.P o.t b ts msg X).2 s.1 e₀).1 (shape (formOf W) (w.P o.t b ts msg X).2 s.1 e₀).2 tags okL ∧ ∃ y₁, y.1.1 = .sent y₁ ∧ (w.P o.t b ts msg (e₀ :: X)).1.1 = .sent y₁ ∧
          y.2.phases (k + 1) = some (w.P o.t b ts msg (e₀ :: X)).2) := by
    have ow := owned_step (D := formOf W) (o := ora w.g) (κ := 0) (τ := τ) (ok := okL) (l := sharesOf i c) (c := 0) (k := k + 1) (y := inp) own
    by_cases ps : Passes' a.memory (k + 1) i (shape (formOf W) (w.P o.t b ts msg X).2 s.1 e₀).1 (shape (formOf W) (w.P o.t b ts msg X).2 s.1 e₀).2 tags okL
    · obtain ⟨r₁, r₂, -⟩ := reply_pass (D := formOf W) (o := ora w.g) (κ := 0) (τ := τ) (l := sharesOf i c) (c := 0) own ps
      obtain ⟨t₁, t₂⟩ := online_true (D := formOf W) (i := i) (κ := 0) (l := sharesOf i c) (c := 0) (e := e₀) bt' sb ph hd
      have e₂ : y.2 = _ := r₂.trans t₂
      have e₁ : y.1.1 = _ := r₁.trans t₁
      refine ⟨by rw [e₂], fun k' c => by rw [e₂]; exact update_of_ne c .., ?_⟩
      have here : y.2.phases (k + 1) = some (w.P o.t b ts msg (e₀ :: X)).2 := by rw [e₂]; exact update_self ..
      by_cases sd' : OnBytes.Core.Said (w.P o.t b ts msg (e₀ :: X))
      · obtain ⟨y₁, s₁⟩ := sd'
        exact .inr ⟨ps, y₁, e₁.trans s₁, s₁, here⟩
      · obtain ⟨q₁, q₂⟩ := phase_end lo ⟨_, sy₀⟩ sd'
        exact .inl ⟨.inl (e₁.trans q₁), _, here, q₂, ow.2.1 _ _ here⟩
    · obtain ⟨r₁, -, r₃, r₄, r₅⟩ := reply_fail (D := formOf W) (o := ora w.g) (κ := 0) (τ := τ) (l := sharesOf i c) (c := 0) own ps
      refine ⟨r₃ (by omega), r₄, .inl ⟨r₁, ?_⟩⟩
      obtain ⟨c, pc⟩ : ∃ c, y.2.phases (k + 1) = some c := by
        obtain ⟨c₀, e₀⟩ := Option.isSome_iff_exists.1 sb
        simp only [y, inp, eval_reply, e₀, ph, formed_quiet, ne_eq, not_true, if_false, eval_after]
        split
        exacts [⟨_, ph⟩, ⟨_, update_self ..⟩, ⟨_, update_self ..⟩]
      exact ⟨c, pc, r₅ (formed_quiet ..) c pc, ow.2.1 _ _ pc⟩
  obtain ⟨o₁, o₂, out⟩ := out
  have sb' : y'.2.batch.isSome := by
    obtain ⟨u, -⟩ | ⟨_, _, -, u, -⟩ := sh₁.batch
    · rw [← o₁, u] at sb; cases sb
    · rw [u]; rfl
  have d₁ : ({ a with memory := y.2, phase := update a.phase k (v₀, v') } : Proc G).depth ≠ 0 := by simp [Proc.depth, o₁, sb]
  have d₂ : ({ a with memory := y'.2, phase := update a.phase k (v₀, v'), quick := q'' } : Proc G).depth ≠ 0 := by simp [Proc.depth, sb']
  have d₀ : a.depth ≠ 0 := by simp [Proc.depth, sb]
  simp only [spoke', stamp, aged, c, if_neg d₁, em, Option.map_none] at bu ⊢
  refine ⟨spoken (y'.1.1, 0), { c₀ with proc := { a with memory := y'.2, phase := update a.phase k (v₀, v'), quick := q'' } }, none, ?_⟩
  simp only [c₀, if_neg d₂]
  let ev' : Event (layered W) := .step i run (.inr (.give p (.layer (.online k x tags)))) ⟨spoken (retag W w.g w.K i o.ring v' (k + 1) y).1, [], some (a.t, a.rid, a.age), none, [], none, []⟩ []
  have tr : True' w.g new [] := ⟨fun _ u => by cases List.mem_singleton.1 u; rfl, nofun⟩
  obtain ⟨Vw, h₀⟩ : w.Wider (hashed w.s new) (w.S.log.add ev') _ ∧ (w.staying i new ev').Inv (m + 1) := h.stay A tr (fun _ _ u => by cases List.mem_singleton.1 u) rfl
  have line := h.line_next (a := c) (dB := (w.staying i new ev').B.desk) (dr := w.B.drawn) hl aw.1.1 d₀ Vw
  have told := h.told_step (a := c) (dB := (w.staying i new ev').B.desk) (dr := w.B.drawn) hl aw.1.1 d₀ Vw
  have st (n) : (update a.phase k (v₀, v') n).1 = (a.phase n).1 := by
    by_cases e : n = k
    · rw [e, update_self, ev₀]
    · rw [update_of_ne e]
  have once' (n) (u : (y.2.phases (n + 1)).isSome) (e : (update a.phase k (v₀, v') n).1 = v₀) : n = k :=
    by_contra fun d => d (once n (by rwa [o₂ _ (by omega)] at u) ((st n).symm.trans e))
  have far {v₁ d th₁ ts₁ m₁} (op₁ : (.inl (.opening th₁ true ts₁ m₁), v₁) ∈ new ++ w.s.seen) (u : Beyond a v₁ d) :
      Beyond { a with memory := y.2, phase := update a.phase k (v₀, v'), age := a.age + 1 } v₁ d := by
    obtain ⟨n, e₁, c, e₂, e₃⟩ := u
    have d' : n ≠ k := by
      rintro rfl
      cases (opens_eq A op₁ (List.mem_append_right _ (e₁.symm.trans ev₀ ▸ bg.op))).2.1
    exact ⟨n, (st n).trans e₁, c, (o₂ _ (by omega)).trans e₂, e₃⟩
  have qk : (a.quick k).isSome = false := by rw [← Option.not_isNone, aw.1.2]; rfl
  have sp' {n} (u : Spent c n) : Spent (stepped c k y.2 v' (a.age + 1)) n := by
    simp only [Spent, o₂ 0 (by omega)]; exact u
  have rd' (u : ready a.memory) : ready y.2 := by simp only [ready, o₂ 0 (by omega)]; exact u
  have ag : a.age ∈ ages (w.S.log.add ev') i a.rid := by rw [ages_step]; exact .head _
  have lg := h.static.log
  rcases out with ⟨q, d, q₁, q₂⟩ | ⟨ps, y₁, e₁, s₁, here⟩
  · obtain ⟨e₁, -⟩ | ⟨_, _, e₁, -⟩ | ⟨_, _, _, _, e₁, -⟩ := kin
    rotate_left
    iterate 2 rcases q with q | ⟨_, q⟩ <;> cases q.symm.trans e₁
    have wd : spoken (y'.1.1, (0 : Party G → Mac)) = spoken (retag W w.g w.K i o.ring v' (k + 1) y).1 := by
      rcases q with q | ⟨_, q⟩ <;> simp only [spoken, retag, ← e₁, q]
    have md : madeOn W i o.ring v' (k + 1) y = [] := by rcases q with q | ⟨_, q⟩ <;> simp only [madeOn, madeBy, q, List.map_nil]
    refine ⟨w.B, w.d, w.z, w.u, w.used, w.fedX, w.opened, w.fedY, w.told, R _ _, trivial, ⟨rfl, rfl⟩, fun d l => ?_, ?_⟩
    · rw [wd]; rcases q with q | ⟨_, q⟩ <;> simp only [spoken, retag, q] <;> exact acts_pure ..
    have := (h₀.mono (Nat.le_succ m)).seat (p := p) A hi (ProcOk.stepped (v' := v') (x := sh') (ok.ext Vw) aw sh₁ hq o₁ o₂ ag fun o' H' b' pb at' => .inr ⟨d, false, ts, msg, q₁, by
      simp only [c, update_self, ev₀]; exact Vw.seen bg.op, by simp only [c, update_self, ev₀]; exact sv, qk, nofun, fun τ u => sp' (gone τ u),
      by simp only [c, update_self, ev₀]; exact once', .inl q₂⟩)
      ⟨fun f v₁ x₁ th H b ts msg b₁ s₁ l₁ _ _ e lt => let ⟨r₁, r₂, r₃⟩ := line f v₁ x₁ th H b ts msg b₁ s₁ l₁ e lt; ⟨r₁, rd' r₂, fun τ u => sp' (r₃ τ u)⟩,
      fun v v₁ x₁ th H b ts msg Y s₁ b₁ sm l₁ _ _ e lt => by simpa only [c, ev₀] using far b₁.op (told v v₁ x₁ th H b ts msg Y s₁ b₁ sm l₁ e lt)⟩
    simp only [seated, Both.ext, update_self, update_idem, Both.stepped, ev₀, c] at this
    simp only [md, Both.placed, titled, Option.map_none, Option.toList_none, List.append_nil, List.nil_append, ← lg]; exact this
  obtain ⟨e₂, q⟩ | ⟨_, y₂, -, e₂⟩ | ⟨_, _, _, _, e₂, -⟩ := kin
  · rcases q with q | ⟨_, q⟩ <;> cases q.symm.trans e₁
  swap; · cases e₂.symm.trans e₁
  obtain ⟨g, hg, ln⟩ := good_party (t := a.t) (rid := a.rid) (L := w.S.log.add ev') h₀.static.bad bu (ran_step rfl)
  rw [show eligible a.t = o.t.signers from by rw [← et]; exact if_pos (isBatch_iff.symm.trans bb)] at hg
  obtain ⟨-, -, -, scr₁, s₂, hs₂, -⟩ := phase_stage lo ⟨y₁, s₁⟩
  have tests := ps (s.1.echo, s.1.lists, s.1.spread, s.2) (by simp only [lastOf, ph, Option.mem_def.1 hd]; rfl)
  have tests' : let l := if s.1.spread then (shape (formOf W) (w.P o.t b ts msg X).2 s.1 e₀).2 false else (shape (formOf W) (w.P o.t b ts msg X).2 s.1 e₀).1.list
      (s.1.lists → l i = s.2.entry i) ∧ ∀ j ∈ s.1.echo.erase i, j ∉ G.corrupt → (o.ring j, j, i, v, W.said (faceOf a.memory (k + 1)) j (l j)) ∈ w.B.made :=
    ⟨tests.1, fun k mk hk => mades.1 ((of_decide_eq_true (tests.2 k mk)).1.resolve_left hk)⟩
  obtain ⟨c₂, pc₂, lk₂⟩ : ∃ c₂, y'.2.phases (k + 1) = some c₂ ∧ Like (w.P o.t b ts msg (e₀ :: X)).2 c₂ := by
    obtain ⟨u, -⟩ | ⟨_, c₂, u, u', lk⟩ := sh₁.phases (k + 1)
    · cases u.symm.trans here
    · cases here.symm.trans u; exact ⟨c₂, u', lk⟩
  have bg₀ : (w.staying i new ev').Began i false v₀ o a.th H b ts msg := bg.ext Vw
  obtain ⟨bs, ps', z₁, f, e₃, h₁, bn, fx₁⟩ := Inv.open_phase (w := w.staying i new ev') hG h₀ A bg₀ hg (er ▸ ln) fx (fun c k hk => by
      subst c
      by_cases e : k = i
      · exact e ▸ sv
      obtain ⟨-, s', hs', ec, -⟩ := phase_nil (D := formOf W) (o := ora w.g) (ts := ts) (msg := msg) lo
      cases hd.symm.trans hs'
      cases Led.same h.static.seen.fun ld .first
      obtain ⟨_, u, -⟩ := (h.tags.said _ _ _ _ _ (tests'.2 k (mem_erase.2 ⟨e, ec ▸ (mem_sdiff.1 hk).1⟩) (mem_sdiff.1 hk).2)).resolve_right
        fun ⟨_, _, a₃, _⟩ => a₃.ne_led A₀ bg.op .first
      exact Option.isSome_iff_exists.2 ⟨_, u⟩)
    (c := { a with memory := y'.2, phase := update a.phase k (v₀, v'), age := a.age + 1, quick := q'' }) (q := (c₂.transcript.past.getD 1 {}).request) et er past
    (fun c => by subst c; rw [lk₂.transcript, scr₁]; rfl)
  have ec : echoIn y.2 (k + 1) = s₂.1.echo := by simp only [echoIn, lastOf, here, Option.mem_def.1 hs₂]; rfl
  let fm := faceOf y.2 (k + 1)
  have ef : fm.echo = s₂.1.echo := (face_echo ..).trans ec
  obtain ⟨z₂, F, e₄, h₂, fx₂⟩ := h₁.feed (v := v) (v' := v') (S := fm) hG A bg₀ bn hd fx₁ (ld.mono (List.subset_append_right ..)) sp (.head _) s₁ ne tests'
    fun s' u => by cases hs₂.symm.trans u; exact ef.symm
  refine ⟨{ w.B with base := bs, phases := ps', said := ((v', i), y₁) :: w.B.said, made := Both.tagList W i o.ring v' fm y₁ ++ w.B.made }, w.d, z₂, w.u, w.used,
    update f (v₀, i) F, w.opened, w.fedY, w.told, R _ _, trivial, ⟨rfl, rfl⟩, fun d l => ?_, ?_⟩
  · have ec₂ : faceAt c₂ = fm := by rw [lk₂.face]; simp only [fm, faceOf, here]
    simp only [spoken, retag, e₁, e₂, truly, pc, Option.elim_some, formed_eq (formOf W) hc, shp]
    rw [speaking_eq (v := v₀) (th := v') pc₂ (update_self ..), ec₂]
    refine (acts_then _ (acts_get ..)).trans ?_
    refine (e₃ _ (shell w.B d l) rfl rfl).trans ?_
    refine (acts_then _ (acts_get ..)).trans ?_
    refine (acts_then _ (e₄ { shell w.B d l with base := bs, phases := ps' } rfl rfl)).trans ?_
    exact (acts_then _ (acts_tags h (c := { shell w.B d l with base := bs, phases := ps' }) rfl ..)).trans (acts_pure ..)
  obtain ⟨u, -⟩ | ⟨a₁, a₂, u, -, ok₂⟩ := h₂.procs i hi p
  · cases hl.symm.trans ((congrArg (·.procs p) (update_self i _ w.S.desk)).symm.trans u)
  cases hl.symm.trans ((congrArg (·.procs p) (update_self i _ w.S.desk)).symm.trans u)
  have := h₂.seat (p := p) A hi (ProcOk.stepped (v' := v') (x := sh') ok₂ aw sh₁ hq o₁ o₂ ag fun o' H' b' pb at' => by
      obtain ⟨rfl, rfl⟩ := At.same A Vw.true bg₀.1 at'
      cases bg.arm.symm.trans pb
      refine .inr ⟨_, false, ts, msg, here, ?_⟩
      simp only [update_self, ev₀, et]
      obtain ⟨f₃, _, _, _, _, _, _, b₃, s₃⟩ := h₂.begun_began bn
      cases (opens_eq A b₃.op bg₀.op).2.1
      refine ⟨Vw.seen bg.op, s₃, qk, nofun, fun τ u => sp' (gone τ u), once',
        .inr (.inr ⟨nofun, e₀ :: X, y₁, rfl, s₁, ?_, List.lookup_cons_self, fun _ => ⟨bn, by simp only [spoken', update_self]; exact fx₂⟩⟩)⟩
      show Led (new ++ w.s.seen) v₀ v' (commons (formOf W) (ora w.g) o.t b ts msg (e₀ :: X))
      rw [commons_cons hd]; exact (ld.mono (List.subset_append_right new _)).next _ _ (.head _))
    ⟨fun f₁ v₁ x₁ th H b ts msg b₁ s₁ l₁ _ _ e lt => by
      have s₁' : w.Opened f₁ v₁ i := by
        cases f₁
        swap; · exact s₁
        refine (congrArg Option.isSome ?_).trans s₁
        refine (List.lookup_cons.trans ?_).symm
        rw [beq_false_of_ne fun c => by cases c; have := A.eq b₁.op (.head _); cases this]; rfl
      obtain ⟨x', H', b', b₂⟩ := h₀.began_on A b₁.op s₁'
      obtain ⟨rfl, rfl⟩ := At.same (w := w.staying i new ev') A Vw.true b₂.1 b₁.1
      obtain ⟨r₁, r₂, r₃⟩ := line f₁ v₁ _ th _ b' ts msg b₂ s₁' l₁ e lt
      exact ⟨r₁, rd' r₂, fun τ u => sp' (r₃ τ u)⟩,
    fun v₂ v₁ x₁ th H b ts msg Y s₁ b₁ sm l₁ _ _ e lt => by
      simpa only [ev₀] using far b₁.op (told v₂ v₁ x₁ th H b ts msg Y s₁ (h₀.began_gave A b₁ b₁.1 b₁.gv b₁.arm b₁.rd b₁.op) sm l₁ e lt)⟩
  have md : madeOn W i o.ring v' (k + 1) y = (Both.tagList W i o.ring v' fm y₁).reverse := by
    simp only [madeOn, madeBy, e₁, ec, ef, Both.tagList]; split_ifs
    exacts [by rw [List.map_reverse, List.map_map]; rfl, rfl]
  simp only [seated, spoken', reopened, Both.ext, update_self, update_idem, Both.stepped, ev₀] at this
  simp only [md, Both.placed, titled, Option.map_none, Option.toList_none, List.append_nil, ← lg]; exact this
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
