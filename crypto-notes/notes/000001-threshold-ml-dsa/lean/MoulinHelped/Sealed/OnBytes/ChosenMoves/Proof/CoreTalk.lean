import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreSumming
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreSignA
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf lastOf echoAt quickAt stepOf bodyAt Same ownOf Brief quick_brief
  lookup_at lookup_ne lookup_mem)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Sealed.OnBytes.Core (Loaded)
variable {w : Both W} {m run p k : ℕ} {i : Party G} {a a' c c' : Seat G} {o : Origin G} {H : Path G} {b q : Phase G} {spent spent' : ℕ → Prop}
namespace Both
/-- A live process on a ready batch. -/
structure Poised (w : Both W) (i : Party G) (a : Seat G) (o : Origin G) (H : Path G) (b : Phase G) (spent : ℕ → Prop) : Prop where
  (live : a.proc.live) (follows : Follows i o a) (share : a.share = o.share) (bt : isBatch o.t) (at' : w.At i o a.proc.th H) (passed : w.Passed i o H)
  (known : w.Known o) (past : a.proc.past = H.map (·.1)) (aged : w.Aged i a.proc.rid a.proc.age) (holder : i ∈ o.t.holders) (ready : ready (w.A o H).2)
  (gave : w.B.Gave .view a.proc.th i) (batch : a.proc.memory.batch = (w.A o H).2.batch) (load : ((w.A o H).2.phases 0).map (armed w.g w.K o) = some b)
  (held : a.proc.memory.phases 0 = some (spend spent b)) (phases : ∀ k, w.PhaseOk i a.proc b k)
theorem ProcOk.poised (ok : w.ProcOk i a a') (lv : a.proc.live) (rd : (a.proc.memory.phases 0).any (·.result.join.isSome)) : ∃ o H b spent, w.Poised i a o H b spent := by
  obtain ⟨fresh, -⟩ | ⟨o, H, fo, esh, -, at', ps, kn, past, ag, st⟩ := ok.2.2.2.2.2 lv
  · rw [fresh] at rd; cases rd
  obtain ⟨e, s, -⟩ | ⟨bt, sg, rd', gv, eb, b, spent, e₀, e₁, phs⟩ := st
  · exact ((Sent.stage at'.2.2.1 at'.mem s).2.2.2.1 (e ▸ rd)).elim
  exact ⟨o, H, b, spent, lv, fo, esh, fo.1 ▸ bt, at', ps, kn, past, ag, fo.1 ▸ sg, rd', gv, eb, e₀, e₁, phs⟩
theorem Poised.rid (h : w.Poised i a o H b spent) : o.x.rid = a.proc.rid := by rw [← h.follows.2.1]; rfl
theorem Poised.loaded (h : w.Poised i a o H b spent) : Loaded o.t i b := (loaded_of h.at' h.passed h.bt h.holder h.load h.ready).1
theorem Poised.begun (h : w.Poised i a o H b spent) : a.proc.memory.batch.isSome := by
  have ow : OnBytes.Core.Owned o.x.i (w.A o H).2 := owned_at h.at'.2.2.1 h.at'.mem
  have e₀ := h.load
  rw [h.batch]; exact Option.isSome_iff_ne_none.2 fun u => by rw [ow.2.2 u 0] at e₀; cases e₀
theorem Carried.at' {w' : Both W} {v v₀ j u} (car : w.Carried w' i v v₀) (h : w.At j o u H) : w'.At j o u H := by
  unfold At Flagged at h ⊢; rw [car.g, car.S, car.seen, car.sends, car.truth, car.offs]; exact h
theorem spent_iff {pl} (e : c.proc.memory.phases 0 = some (spend spent b)) (res : b.result = some (some pl)) (τ) : Spent c τ ↔ spent τ ∨ pl.image τ = none := by
  simp only [Spent, e, Option.mem_def, Option.some.injEq, forall_eq', spend, res, Option.map_some, Option.join_some, ite_eq_left_iff]
  tauto
/-- After a step of a, the process c stands on the desk. Its phase k is new or has moved. -/
theorem seat_after {x new} {y : Said G} {w' : Both W} (h : w.Inv m) (hi : i ∉ G.corrupt) (hl : (w.S.desk i).procs p = some a) (ok : w.ProcOk i a a') (po : w.Poised i a o H b spent)
    (st : y.mark = some (a.proc.t, a.proc.rid, a.proc.age))
    (V : w.Wider (hashed w.s new) (w.S.log.add (.step i run x y [])) (update w.S.desk i (placed (w.S.desk i) p none))) {v v₀}
    (car : (w.grown i p (hashed w.s new) (.step i run x y [])).Carried w' i v v₀) (I : w'.Inv m)
    (ec : c = { a with proc := { a.proc with memory := c.proc.memory, phase := c.proc.phase, quick := c.proc.quick, age := a.proc.age + 1 } }) (sh : Shadow c c') (eb : c.proc.memory.batch = a.proc.memory.batch)
    (e₀ : c.proc.memory.phases 0 = some (spend spent' b)) (more : ∀ τ, spent τ → spent' τ)
    (rest : ∀ n ≠ k, c.proc.memory.phases (n + 1) = a.proc.memory.phases (n + 1) ∧ c.proc.phase n = a.proc.phase n ∧ c.proc.quick n = a.proc.quick n)
    (off : ∀ n ≠ k, (a.proc.memory.phases (n + 1)).isSome → (a.proc.phase n).1 ≠ (c.proc.phase k).1) (here : w'.PhaseOk i c.proc b k)
    (grow : ∀ q₀ ∈ a.proc.memory.phases (k + 1), (c.proc.phase k).1 = (a.proc.phase k).1 ∧ ∃ q ∈ c.proc.memory.phases (k + 1), q₀.log.length ≤ q.log.length)
    (mine₁ : ∀ f ts msg th, (.inl (.opening th f ts msg), v) ∈ new ++ w.s.seen → th = a.proc.th ∧ ∀ τ ∈ ts, Spent c τ)
    (mine₂ : ∀ v₁ Y th ts msg, (.inl (.opening th true ts msg), v₁) ∈ new ++ w.s.seen → Summed (new ++ w.s.seen) v₁ v Y → Beyond c.proc v₁ Y.length) :
    (w'.seated i p c c').Inv m := by
  have A : Seen.Apart (new ++ w.s.seen) := V.apart
  let e : Event (layered W) := .step i run x y []
  let w₁ := w.grown i p (hashed w.s new) e
  have ages' : ages w₁.S.log i a.proc.rid = a.proc.age :: ages w.S.log i a.proc.rid := by
    show ages (w.S.log.add e) _ _ = _
    obtain ⟨_, _, _, _, _⟩ := y; cases st; exact ages_step ..
  have dup (l : w₁.Line i a.proc.rid) : a.proc.age ∉ ages w.S.log i a.proc.rid := by
    rw [Both.Line, ages'] at l; exact (List.nodup_cons.1 l).1
  have agW : w₁.Aged i a.proc.rid (a.proc.age + 1) := fun n u => by
    rw [ages']; exact (Nat.lt_succ_iff_lt_or_eq.1 u).elim (fun u => .tail _ (po.aged n u)) fun u => u ▸ .head _
  have dp : a.proc.depth ≠ 0 := by simp [Proc.depth, po.begun]
  obtain ⟨pl, res⟩ := po.loaded.2.2.2.2.2
  have sp (τ) (u : Spent a τ) : Spent c τ := (spent_iff e₀ res τ).2 (((spent_iff po.held res τ).1 u).imp_left (more τ))
  have line' {rid} (l : w'.Line i rid) : w₁.Line i rid := by unfold Both.Line at l ⊢; rwa [car.S] at l
  have ok' := car.procs i _ _ (ok.ext V)
  obtain ⟨o', H', b', spent₁, po'⟩ := ok'.poised po.live (by simp [po.held, spend, res])
  have seen : w'.s.seen = new ++ w.s.seen := car.seen
  obtain ⟨rfl, rfl⟩ := At.same (seen ▸ A) I.static.seen po'.at' (car.at' (po.at'.ext V))
  obtain rfl : b' = b := by
    have l₁ := po'.load
    simp only [Both.A, Both.K, car.g, car.keys] at l₁
    exact Option.some.inj (l₁.symm.trans po.load)
  have rc : c.proc.rid = a.proc.rid ∧ c.proc.t = a.proc.t ∧ c.proc.th = a.proc.th ∧ c.proc.age = a.proc.age + 1 ∧ c.proc.sown i = a.proc.sown i ∧ c.proc.past = a.proc.past ∧ c.proc.source = a.proc.source ∧ c.proc.nonce = a.proc.nonce ∧
      c.ring = a.ring ∧ c.share = a.share ∧ c.sent = a.sent := by
    rw [ec]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉, r₁₀, r₁₁⟩ := rc
  have rdc : ready c.proc.memory := by simp [ready, e₀, spend, res]
  refine I.seat (seen ▸ A) hi ⟨sh, r₂ ▸ ok'.2.1, r₂ ▸ ok'.2.2.1, r₇ ▸ r₈ ▸ ok'.2.2.2.1, trivial, fun _ => .inr ⟨o', H',
    ⟨r₂.trans po.follows.1, r₅.trans po.follows.2.1, r₉.trans po.follows.2.2⟩, r₁₀.trans po.share, fun u => (u po.bt).elim, ?_⟩⟩
    ⟨fun f v₁ o₁ th H₁ b₁ ts msg bg op l _ _ e₅ lt => ?_, fun u v₁ o₁ th H₁ b₁ ts msg Y s bg sm l _ _ e₅ lt => ?_⟩
  · rw [r₁, r₂, r₃, r₄, r₆]
    refine ⟨po'.at', po'.passed, po'.known, po'.past, by unfold Both.Aged; rw [car.S]; exact agW,
      .inr ⟨po.follows.1 ▸ po.bt, po.follows.1 ▸ po'.holder, po'.ready, po'.gave, eb.trans po'.batch, b', spent', po'.load, e₀, fun n => ?_⟩⟩
    by_cases d : n = k
    · exact d ▸ here
    obtain ⟨s₁, s₂, s₃⟩ := rest n d
    unfold PhaseOk
    rw [s₁, s₂, s₃, r₂, r₃]
    refine (po'.phases n).imp_right fun ⟨q, f, ts, msg, t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈⟩ => ⟨q, f, ts, msg, t₁, t₂, t₃, t₄, t₅, fun τ u => sp τ (t₆ τ u), fun k' u e => ?_, t₈⟩
    by_cases d' : k' = k
    · exact (off n d (by rw [t₁]; rfl) (d' ▸ e.symm)).elim
    · exact t₇ k' ((rest k' d').1 ▸ u) ((rest k' d').2.1 ▸ e)
  · by_cases d : v₁ = v
    · have := mine₁ f ts msg th (seen ▸ d ▸ bg.seen)
      exact ⟨r₃.trans this.1.symm, rdc, this.2⟩
    obtain ⟨op', eo⟩ := car.opened f v₁ d op
    have e₆ : o₁.x.rid = a.proc.rid := e₅.symm.trans r₁
    obtain ⟨-, -, -, -, -, -, q₇, q₈⟩ := h.phases.opened i f v₁ o₁ th H₁ b₁ ts msg (h.began_old V op' (car.began _ _ _ _ _ _ _ _ _ bg)) op'
    have lt : w.opened (v₁, i) < a.proc.age := not_le.1 fun u => dup (e₆ ▸ line' l) (e₆ ▸ q₇ _ (Nat.lt_succ_of_le u))
    have := (q₈ (Both.Line.ext V (line' l))).1 p a hl po.live dp e₆.symm lt
    exact ⟨r₃.trans this.1, rdc, fun τ u => sp τ (this.2.2 τ u)⟩
  · by_cases d : u = v
    · exact mine₂ v₁ Y th ts msg (seen ▸ bg.seen) (seen ▸ d ▸ sm)
    obtain ⟨s', et⟩ := car.told u d s
    have e₆ : o₁.x.rid = a.proc.rid := e₅.symm.trans r₁
    have A₀ : w.s.seen.Apart := A.mono (List.subset_append_right ..)
    have bg' := car.began _ _ _ _ _ _ _ _ _ bg
    have sm' := h.summed_old V bg'.seen s' (seen ▸ sm)
    obtain ⟨ag, ln⟩ := h.told_line A₀ s' (h.spoke_old V s' bg' (seen ▸ sm)) sm'
    have lt : w.told (u, i) < a.proc.age := not_le.1 fun u => dup (e₆ ▸ line' l) (e₆ ▸ ag _ (Nat.lt_succ_of_le u))
    obtain ⟨n, e₁, q₀, e₂, e₃⟩ := ln (Both.Line.ext V (line' l)) p a hl po.live dp e₆.symm lt
    by_cases d : n = k
    · subst d
      obtain ⟨g₁, q, g₂, g₃⟩ := grow q₀ e₂
      exact ⟨n, g₁.trans e₁, q, g₂, e₃.trans_le g₃⟩
    · exact ⟨n, (rest n d).2.1 ▸ e₁, q₀, (rest n d).1 ▸ e₂, e₃⟩
/-- A process sends a message of four rounds. -/
theorem talks (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (hl : (w.S.desk i).procs p = some a) (hr : (w.B.desk i).procs p = some a')
    (ok : w.ProcOk i a a') (po : w.Poised i a o H b spent) {x new ln v v₀ prev ts msg Y} {M : Memory G} (tr : True' w.g new [])
    (nc : ∀ c u, (.inr (.inr c), u) ∉ new) (sg : i ∈ o.t.signers)
    (hln : ∀ y ∈ ln, y ∈ w.s.lanes ∨ ∃ j, j ≠ i ∧ y = ((y.1.1, pairOf i j), o.ring j) ∧ w.Context y.1.1 o a.proc.th)
    (ec : c = { a with proc := { a.proc with memory := M, phase := update a.proc.phase k (v₀, v), quick := update a.proc.quick k (some (bodyAt q)) } })
    (L : let out := does w.g true true true true i (.old o.ring (.padded v o.t.signers (sizeOf o.t ts (stepOf q)) (ownOf q) (bodyAt q))) { w.s with seen := new ++ w.s.seen, lanes := ln }
      lefts w.g i (a.take i W (w.S.desk i).armed x) w.s = (some (.summed out.1, c, none), out.2))
    (R : Seen.Apart (new ++ w.s.seen) → rights w.g (((w.B.mended i a').take i W (w.S.desk i).armed x).via (mockFor w.B i (w.B.mended i a') x)) w.σ =
      .pure (some (.summed 0, c', none), w.σ))
    (sh : Shadow c c') (T : ∀ y, (truly i (w.B.mended i a') y none x (.summed 0) : Act W _) = summing i y k prev)
    (eb : M.batch = a.proc.memory.batch) (e₀ : M.phases 0 = some (spend spent' b)) (e₁ : M.phases (k + 1) = some q) (rest : ∀ n ≠ k, M.phases (n + 1) = a.proc.memory.phases (n + 1))
    (more : ∀ τ, spent τ → spent' τ) (gone : ∀ τ ∈ ts, Spent c τ) (ne : ts ≠ [])
    (op : (.inl (.opening a.proc.th true ts msg), v₀) ∈ new ++ w.s.seen) (sm : Summed (new ++ w.s.seen) v₀ v Y) (qu : w.Q b ts msg Y = some q)
    (before : ∀ y Y', Y = y :: Y' → (.inl (.context prev (stepOf q) (maskedOf b) y (w.toldAt o.t b ts msg Y' q y)), v) ∈ new ++ w.s.seen ∧ (w.B.spoke.lookup (prev, i)).isSome ∧
      ∀ b₀ ∈ w.Q b ts msg Y', y = cut (sizeOf o.t ts (stepOf b₀)) y ∧ (stepOf q matches .release _ → w.s.Closed prev o.t.signers ∧
        ∀ k, Owns o.t.signers (sizeOf o.t ts (stepOf b₀)) i k → (y k).2 + (((w.first prev i).1 + w.s.owed prev o.t.signers i : Vals) k).2 = 0))
    (start : Y = [] → a.proc.memory.phases (k + 1) = none ∧ (∀ τ ∈ ts, ¬ Spent a τ) ∧ ts.length ≤ 32 ∧ ts.Pairwise (· < ·) ∧
      ∀ S key k, o.t.afterCommit = .batch S key k → w.Did i (asks (W := W) key o.t.signers msg ts))
    (go : Y ≠ [] → w.Opened true v₀ i ∧ (a.proc.phase k).1 = v₀ ∧ ∃ q₀ ∈ a.proc.memory.phases (k + 1), q₀.log.length = Y.length) :
    w.Steps' i run (.inr (.give p x)) m := by
  have dp : a.proc.depth ≠ 0 := by simp [Proc.depth, po.begun]
  have dc : c.proc.depth ≠ 0 := by simp [Proc.depth, ec, eb, po.begun]
  have st : stamp a c = some (a.proc.t, a.proc.rid, a.proc.age) := by rw [stamp, if_neg dc, ec]
  have shm := ok.1.mended (i := i) w.B
  have agc : aged a c = { c with proc.age := a.proc.age + 1 } := by rw [aged, if_neg dc]
  have agc' : aged (w.B.mended i a') c' = { c' with proc.age := a.proc.age + 1 } := by rw [aged, if_neg (sh.public.1 ▸ dc), shm.2.2.1]
  obtain ⟨pl, res⟩ := po.loaded.2.2.2.2.2
  obtain ⟨f₀, k₀, B₀⟩ := quick_brief qu
  dsimp only at L
  generalize eo : does w.g true true true true i (.old o.ring (.padded v o.t.signers (sizeOf o.t ts (stepOf q)) (ownOf q) (bodyAt q))) { w.s with seen := new ++ w.s.seen, lanes := ln } = out at L
  have seen : out.2.seen = new ++ w.s.seen := by
    rw [← eo, does_padded]; split
    · rfl
    · unfold Mid.paddedAt; dsimp only; split <;> rfl
  refine steps_some' h hl hr L fun Ap bu cp => ?_
  have A : Seen.Apart (new ++ w.s.seen) := seen ▸ Ap.1
  refine ⟨.summed 0, c', none, R A, by rw [st, stamp, if_neg (sh.public.1 ▸ dc), sh.2.2.1, shm.2.2.1, ec], ⟨rfl, rfl⟩, ?_⟩
  let e : Event (layered W) := .step i run (.inr (.give p x)) (spoke' i (.summed out.1) a c none) []
  let w₁ := w.grown i p (hashed w.s new) e
  obtain ⟨V, hW⟩ : _ ∧ w₁.Inv (m + 1) := h.grow_hashed (p := p) A tr (fun _ => nc _) rfl
  have er := po.rid
  have A₀ : w.s.seen.Apart := A.mono (List.subset_append_right ..)
  have ages' : ages w₁.S.log i a.proc.rid = a.proc.age :: ages w.S.log i a.proc.rid := by
    show ages (w.S.log.add e) _ _ = _
    simp only [e, spoke', st]; exact ages_step ..
  have dup (l : w₁.Line i a.proc.rid) : a.proc.age ∉ ages w.S.log i a.proc.rid := by
    rw [Both.Line, ages'] at l; exact (List.nodup_cons.1 l).1
  have agW : w₁.Aged i a.proc.rid (a.proc.age + 1) := fun n u => by
    rw [ages']; exact (Nat.lt_succ_iff_lt_or_eq.1 u).elim (fun u => .tail _ (po.aged n u)) fun u => u ▸ .head _
  have bg : w₁.Began i true v₀ o a.proc.th H b ts msg := ⟨po.at'.ext V, po.passed, po.bt, po.holder, po.known, po.load, po.ready, po.gave, fun _ => sg, op⟩
  have off (n) (d : n ≠ k) (u : (a.proc.memory.phases (n + 1)).isSome) : (a.proc.phase n).1 ≠ v₀ := fun ev => by
    obtain ⟨u', -⟩ | ⟨q₁, f', ts', m', -, r₂, -, -, -, r₆, r₇, -⟩ := po.phases n
    · rw [u'] at u; cases u
    by_cases y₀ : Y = []
    · cases A.eq (List.mem_append_right _ (ev ▸ r₂)) op
      obtain ⟨τ, u⟩ := List.exists_mem_of_ne_nil _ ne
      exact (start y₀).2.1 τ u (r₆ τ u)
    · obtain ⟨-, g₂, q₀, g₃, -⟩ := go y₀
      exact d (r₇ k (by rw [g₃]; rfl) (g₂.trans ev.symm)).symm
  obtain ⟨b', eb', lk₀, pc', -⟩ := OnBytes.Core.Both.pool_shade (b := spend spent' b) (pl := { pl with image := fun n => if spent' n then none else pl.image n }) sh.2.2.2.1 (by rw [ec]; exact e₀) (by simp [spend, res])
  have sp : w₁.Speaks i v v₀ o a.proc.th H b ts msg Y q { c' with proc.age := a.proc.age + 1 } k prev a.proc.age := by
    refine ⟨bg, sm, qu, ⟨by rw [sh.2.2.1, ec]; exact po.follows.1, by rw [sh.2.2.1, ec]; exact po.follows.2.1, sh.1.trans (by rw [ec]; exact po.follows.2.2)⟩,
      by rw [sh.2.2.1, ec]; exact po.past, by rw [sh.2.2.1, ec]; exact update_self .., ?_,
      ⟨_, pc', pl, by rw [res]; rfl, by rw [lk₀.transcript]; rfl, rfl, rfl⟩, before, er ▸ agW, fun y₀ => ⟨fun S key k u => ((start y₀).2.2.2.2 S key k u).ext V, (start y₀).2.2.1,
        (start y₀).2.2.2.1, fun pl' u τ mτ n => ?_⟩, ne, fun y₀ => (go y₀).1, fun l q c₀ u lv₀ d₀ r₀ lt => ?_, fun l y₀ f' v' o' th' H' b' ts' m' b₀ s₀ e₅ => ?_,
      fun l v' Y' s₀ o₀ el => ?_⟩
    · obtain ⟨u, -⟩ | ⟨y, y', u, u', lk⟩ := sh.2.2.2.1.2 (k + 1) <;> rw [ec] at u
      · cases e₁.symm.trans u
      · cases e₁.symm.trans u; exact ⟨y', u', lk, lk.len.trans B₀.len⟩
    · rw [res] at u; cases u; exact (start y₀).2.1 τ mτ ((spent_iff po.held res τ).2 (.inr n))
    · have : q ≠ p := by rintro rfl; simp [w₁, Both.grown, Both.ext] at u
      simp only [w₁, Both.grown, Both.ext, update_self, update_of_ne this] at u
      obtain ⟨n, -⟩ | ⟨_, _, n, -, ok₀⟩ := h.procs i hi q <;> cases u.symm.trans n
      obtain ⟨fr, -⟩ | ⟨_, _, -, -, -, -, -, -, -, ag₀, -⟩ := ok₀.2.2.2.2.2 lv₀
      · rw [fr] at d₀; exact d₀ rfl
      · exact dup (er ▸ l) ((show c₀.proc.rid = a.proc.rid from r₀.trans er) ▸ ag₀ _ lt)
    · obtain ⟨-, -, -, -, -, -, q₇, q₈⟩ := h.phases.opened i f' v' o' th' H' b' ts' m' (h.began_old V s₀ b₀) s₀
      have e₆ : o'.x.rid = a.proc.rid := e₅.trans er
      have lt : w.opened (v', i) < a.proc.age := not_le.1 fun u => dup (er ▸ l) (e₆ ▸ q₇ _ (Nat.lt_succ_of_le u))
      have := (q₈ (e₅ ▸ Both.Line.ext V l)).1 p a hl po.live dp e₆.symm lt
      exact ⟨this.1.symm, fun τ u u' => (start y₀).2.1 τ u (this.2.2 τ u')⟩
    · obtain ⟨ag, ln⟩ := h.told_line A₀ o₀ (h.spoke_old V o₀ bg s₀) (h.summed_old V op o₀ s₀)
      have lt : w.told (v', i) < a.proc.age := not_le.1 fun u => dup (er ▸ l) (er ▸ ag _ (Nat.lt_succ_of_le u))
      obtain ⟨n, n₁, q₁, n₂, n₃⟩ := ln (Both.Line.ext V l) p a hl po.live dp er.symm lt
      by_cases d : n = k
      swap; · exact off n d (by rw [n₂]; rfl) n₁
      subst d
      by_cases y₀ : Y = []
      · cases (start y₀).1.symm.trans n₂
      · obtain ⟨-, -, q₀, g₃, g₄⟩ := go y₀
        cases (Option.mem_def.1 g₃).symm.trans n₂; omega
  obtain ⟨g, hg, lg⟩ := good_party (L := w.S.log.add e) (fun j => ⟨fun u => (h.static.bad j).1 (h.static.log ▸ (later_step ..).2 j u), fun u => by
    have := h.static.log ▸ (h.static.bad j).2 u; exact List.mem_cons_of_mem _ this⟩) bu (ran_step st)
  replace hg : g ∈ o.t.signers \ G.corrupt := by
    obtain ⟨S, key, K, e⟩ := batch_iff.1 po.bt
    rw [po.follows.1, e] at hg; rw [e]; exact hg
  have cx : w₁.Context v o a.proc.th := .inr ⟨v₀, ts, msg, Y, op, sm⟩
  let w₂ := w₁.laid w₁.s.uses w₁.s.named ln
  have h₂ : w₂.Inv (m + 1) := hW.lay (List.Subset.refl _) (fun _ => .inl) (fun _ _ => .inl) fun y u => (hln y u).imp_right fun ⟨j, n, e, c⟩ =>
    ⟨i, j, o, _, H, bg.1, po.bt, n, e, c.imp (fun ⟨_, c⟩ => ⟨_, V.seen c⟩) fun ⟨_, _, _, _, c, c'⟩ => ⟨_, _, _, _, V.seen c, c'.mono V.seen⟩⟩
  let w₃ := w₂.laid w₁.s.uses w₁.s.named (w₂.s.lay i o.ring v o.t.signers).lanes
  have h₃ : w₃.Inv (m + 1) := h₂.lay (List.Subset.refl _) (fun _ => .inl) (fun _ _ => .inl) fun y u => (List.mem_append.1 u).imp_right fun u => by
    obtain ⟨j, mj, rfl⟩ := List.mem_map.1 u
    exact ⟨i, j, o, _, H, bg.1, po.bt, (OnBytes.Core.mem_others.1 mj).2, rfl, cx⟩
  have sv := hW.serves A bg sm qu ne fun y Y' e => ⟨_, _, _, (before y Y' e).1⟩
  rw [does_padded, if_neg fun u => u.2.elim (· sv) (· (Both.At.unmoved bg.1 po.bt))] at eo
  intro r mr
  rw [show (none : Option (Record G)).map (·.1) = none from rfl, T, agc'] at mr
  obtain ⟨e₂, w', e₃, e₄, e₅, I, car⟩ := Inv.summing (w := w₃) hG sd h₃ A { sp with } hg (er ▸ lg)
    (fun j mj => h₂.lay_lookup A bg.1 po.bt cx mj) (w.booked i p { c' with proc.age := a.proc.age + 1 }).desk w.B.log r mr
  refine ⟨by rw [e₂, ← eo]; rfl, w'.fedX, w'.opened, w'.fedY, w'.told, ?_⟩
  have ph : ({ c with proc.age := a.proc.age + 1 } : Seat G).proc.phase k = (v₀, v) := by rw [ec]; exact update_self ..
  have J := seat_after (c := { c with proc.age := a.proc.age + 1 }) (c' := { c' with proc.age := a.proc.age + 1 }) (k := k) (spent' := spent') (h.mono (Nat.le_succ m)) hi hl ok po st V { car with } I
    (by rw [ec]) ⟨sh.1, sh.2.1, by rw [sh.2.2.1], sh.2.2.2⟩ (by rw [ec]; exact eb) (by rw [ec]; exact e₀) more
    (fun n d => by rw [ec]; exact ⟨rest n d, update_of_ne d .., update_of_ne d ..⟩) (fun n d u => by rw [ph]; exact off n d u) ?_ (fun q₀ u => ?_) (fun f ts' m' th' u => ?_)
    fun v₁ Y₁ th' ts' m' u s => ?_
  · have eS : w'.S = w₁.S := car.S
    have eg : w'.g = w.g := car.g
    have : (w'.seated i p { c with proc.age := a.proc.age + 1 } { c' with proc.age := a.proc.age + 1 }) = ⟨w.g, ⟨w.S.log.add e, update w.S.desk i (placed (w.S.desk i) p (some { c with proc.age := a.proc.age + 1 }))⟩,
        out.2, { r.1.2 with log := w.B.log.add e }, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, w'.fedX, w'.opened, w'.fedY, w'.told⟩ := by
      have d₁ : w'.B.desk = w₁.B.desk := car.desk
      have d₂ : w'.B.log = w.B.log.add e := car.log.trans (h.static.log ▸ rfl)
      rw [e₄, e₅, ← eo]
      simp only [Both.seated, eS, eg, e₃, d₁, ← d₂, w₁, Both.grown, Both.ext, update_self, update_idem]
      rfl
    rw [agc]; rw [this] at J; exact J
  · have sn : w'.s.seen = new ++ w.s.seen := car.seen
    refine .inr ⟨q, true, ts, msg, by rw [ec]; exact e₁, by rw [ph, sn, ec]; exact op, by rw [ph]; exact car.start, by rw [ec]; simp, fun _ => by rw [ec]; exact po.follows.1 ▸ sg, gone,
      fun k' u e => by_contra fun d => off k' d ?_ ?_, .inr (.inl ⟨rfl, Y, by unfold Both.Q; rw [car.g]; exact qu, by rw [ec]; exact update_self .., by rw [ph, sn]; exact sm,
        by rw [ph]; exact car.here⟩)⟩
    · rw [ec] at u; exact rest k' d ▸ u
    · rw [ph, ec] at e; exact (congrArg Prod.fst (update_of_ne d ..)).symm.trans e
  · by_cases y₀ : Y = []
    · cases (start y₀).1.symm.trans u
    obtain ⟨-, g₂, q₁, g₃, g₄⟩ := go y₀
    cases (Option.mem_def.1 g₃).symm.trans u
    exact ⟨by rw [ph, g₂], q, by rw [ec]; exact e₁, by rw [g₄, B₀.len]; omega⟩
  · obtain ⟨rfl, -⟩ := Summed.sole A op u sm .first
    cases A.eq op u; exact ⟨rfl, gone⟩
  · obtain ⟨rfl, rfl⟩ := Summed.sole A op u sm s
    exact ⟨k, by rw [ph], q, by rw [ec]; exact e₁, by rw [B₀.len]; omega⟩
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
