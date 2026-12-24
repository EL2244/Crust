import MoulinHelped.Sealed.OnBytes.Proof.CoreSumming
import MoulinHelped.Sealed.OnBytes.Proof.CoreSignA
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m run p k : ℕ} {i : Party G} {a a' c c' : Proc G} {H : Hist G} {b q : Phase G} {spent spent' : ℕ → Prop}
namespace Both
/-- A live process on a ready batch. -/
structure Poised (w : Both D) (i : Party G) (a : Proc G) (H : Hist G) (b : Phase G) (spent : ℕ → Prop) : Prop where
  (live : a.live) (at' : w.At i a.t (a.sown i) a.th H) (passed : w.Passed i a.t (a.sown i) a.th H) (known : w.Known a.t (a.sown i)) (past : a.past = H.map (·.1))
  (aged : w.Aged i a.rid a.age) (holder : i ∈ a.t.holders) (ready : ready (w.A a.t (a.sown i) H).2) (gave : w.B.Gave .view a.th i)
  (batch : a.memory.batch = (w.A a.t (a.sown i) H).2.batch) (load : ((w.A a.t (a.sown i) H).2.phases 0).map (armed w.g w.K a.t i a.rid) = some b)
  (held : a.memory.phases 0 = some (spend spent b)) (phases : ∀ k, w.PhaseOk i a b k)
theorem ProcOk.poised (ok : w.ProcOk i a a') (lv : a.live) (rd : (a.memory.phases 0).any (·.result.join.isSome)) : ∃ H b spent, w.Poised i a H b spent := by
  obtain fresh | ⟨H, at', ps, kn, past, ag, st⟩ := ok.2.2.2 lv
  · rw [fresh] at rd; cases rd
  have ad : Admits (a.sown i).i (mine w.S.recs (a.sown i).i) a.t := ok.2.1
  obtain ⟨e, s, -⟩ | ⟨sg, rd', gv, eb, b, spent, e₀, e₁, phs⟩ := st
  · exact ((Core.Sent.stage ad s).2.2.2.1 (e ▸ rd)).elim
  exact ⟨H, b, spent, lv, at', ps, kn, past, ag, sg, rd', gv, eb, e₀, e₁, phs⟩
theorem Poised.loaded (h : w.Poised i a H b spent) : Loaded a.t i b := (loaded_of h.at' h.passed h.holder h.load h.ready).1
theorem Poised.begun (h : w.Poised i a H b spent) : a.memory.batch.isSome := by
  have ow := owned_at (D := D) (g := w.g) (K := w.K) (H := H) (x := a.sown i) h.at'.2.2.1
  have e₀ := h.load
  rw [h.batch]; exact Option.isSome_iff_ne_none.2 fun u => by rw [ow.2.2 u 0] at e₀; cases e₀
theorem spent_iff {pl} (e : c.memory.phases 0 = some (spend spent b)) (res : b.result = some (some pl)) (τ) : Spent c τ ↔ spent τ ∨ pl.image τ = none := by
  simp only [Spent, e, Option.mem_def, Option.some.injEq, forall_eq', spend, res, Option.map_some, Option.join_some, ite_eq_left_iff]
  tauto
/-- After a step of a, the process c stands on the desk. Its phase k is new or has moved. -/
theorem seat_after {x wd new} {w' : Both D} (h : w.Inv m) (hi : i ∉ G.corrupt) (hl : (w.S.desk i).procs p = some a) (ok : w.ProcOk i a a') (po : w.Poised i a H b spent)
    (A : Apart (new ++ w.s.seen)) {v v₀} (car : (w.grown i p new (.step i run x (wd, some (a.t, a.rid, a.age)) [])).Carried w' i v v₀) (I : w'.Inv m)
    (ec : c = { a with memory := c.memory, phase := c.phase, quick := c.quick, age := a.age + 1 }) (sh : Shadow c c') (eb : c.memory.batch = a.memory.batch)
    (e₀ : c.memory.phases 0 = some (spend spent' b)) (more : ∀ τ, spent τ → spent' τ)
    (rest : ∀ n ≠ k, c.memory.phases (n + 1) = a.memory.phases (n + 1) ∧ c.phase n = a.phase n ∧ c.quick n = a.quick n)
    (off : ∀ n ≠ k, (a.memory.phases (n + 1)).isSome → (a.phase n).1 ≠ (c.phase k).1) (here : w'.PhaseOk i c b k)
    (grow : ∀ q₀ ∈ a.memory.phases (k + 1), (c.phase k).1 = (a.phase k).1 ∧ ∃ q ∈ c.memory.phases (k + 1), q₀.log.length ≤ q.log.length)
    (mine₁ : ∀ f ts msg th, (.inl (.opening th f ts msg), v) ∈ new ++ w.s.seen → th = a.th ∧ ∀ τ ∈ ts, Spent c τ)
    (mine₂ : ∀ v₁ Y th ts msg, (.inl (.opening th true ts msg), v₁) ∈ new ++ w.s.seen → Summed (new ++ w.s.seen) v₁ v Y → Beyond c v₁ Y.length) :
    (w'.seated i p c c').Inv m := by
  let e : Event (layered D) := .step i run x (wd, some (a.t, a.rid, a.age)) []
  let W := w.grown i p new e
  have ages' : ages W.S.log i a.rid = a.age :: ages w.S.log i a.rid := by simp [W, Both.grown, e, ages, Log.add]
  have dup (l : W.Line i a.rid) : a.age ∉ ages w.S.log i a.rid := by
    rw [Both.Line, ages'] at l; exact (List.nodup_cons.1 l).1
  have agW : W.Aged i a.rid (a.age + 1) := fun n u => by
    rw [ages']; exact (Nat.lt_succ_iff_lt_or_eq.1 u).elim (fun u => .tail _ (po.aged n u)) fun u => u ▸ .head _
  have dp : a.depth ≠ 0 := by simp [Proc.depth, po.begun]
  obtain ⟨pl, res⟩ := po.loaded.2.2.2.2.2
  have sp (τ) (u : Spent a τ) : Spent c τ := (spent_iff e₀ res τ).2 (((spent_iff po.held res τ).1 u).imp_left (more τ))
  have line' {rid} (l : w'.Line i rid) : W.Line i rid := by unfold Both.Line at l ⊢; rwa [car.S] at l
  have ok' := car.procs i _ _ (ok.grow h hi A (p := p) (e := e))
  obtain ⟨H', b', spent₁, po'⟩ := ok'.poised po.live (by simp [po.held, spend, res])
  have seen : w'.s.seen = new ++ w.s.seen := car.seen
  have eb' : b' = b ∧ spend spent₁ b' = spend spent b := by
    refine ⟨?_, Option.some.inj (po'.held.symm.trans po.held)⟩
    obtain ⟨-, -, rfl⟩ := po'.at'.2.2.2.same (seen ▸ A) (seen ▸ po.at'.2.2.2.mono (List.subset_append_right ..)) rfl
    have l₁ := po'.load
    simp only [Both.A, Both.K, car.g, car.S, car.keys] at l₁
    exact Option.some.inj (l₁.symm.trans po.load)
  obtain ⟨rfl, -⟩ := eb'
  have rc : c.rid = a.rid ∧ c.t = a.t ∧ c.th = a.th ∧ c.age = a.age + 1 ∧ c.sown i = a.sown i ∧ c.past = a.past ∧ c.source = a.source ∧ c.nonce = a.nonce := by
    rw [ec]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈⟩ := rc
  have rdc : ready c.memory := by simp [ready, e₀, spend, res]
  refine I.seat hi ⟨sh, r₂ ▸ ok'.2.1, r₇ ▸ r₈ ▸ ok'.2.2.1, fun _ => .inr ⟨H', ?_⟩⟩ (fun f v₁ t x th H₁ b₁ ts msg bg o l _ _ e₅ lt => ?_)
    fun u v₁ t x th H₁ b₁ ts msg Y s bg sm l _ _ e₅ lt => ?_
  · rw [r₁, r₂, r₃, r₄, r₅, r₆]
    refine ⟨po'.at', po'.passed, po'.known, po'.past, by unfold Both.Aged; rw [car.S]; exact agW,
      .inr ⟨po'.holder, po'.ready, po'.gave, eb.trans po'.batch, b', spent', po'.load, e₀, fun n => ?_⟩⟩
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
    obtain ⟨o', eo⟩ := car.opened f v₁ d o
    have e₆ : x.rid = a.rid := e₅.symm.trans r₁
    obtain ⟨-, -, -, -, -, -, q₇, q₈⟩ := h.phases.opened i f v₁ t x th H₁ b₁ ts msg (h.began_old A o' (car.began _ _ _ _ _ _ _ _ _ _ bg)) o'
    have lt : w.opened (v₁, i) < a.age := not_le.1 fun u => dup (e₆ ▸ line' l) (e₆ ▸ q₇ _ (Nat.lt_succ_of_le u))
    have := (q₈ (Both.Line.ext (line' l))).1 p a hl po.live dp e₆.symm lt
    exact ⟨r₃.trans this.1, rdc, fun τ u => sp τ (this.2.2 τ u)⟩
  · by_cases d : u = v
    · exact mine₂ v₁ Y th ts msg (seen ▸ bg.seen) (seen ▸ d ▸ sm)
    obtain ⟨s', et⟩ := car.told u d s
    have e₆ : x.rid = a.rid := e₅.symm.trans r₁
    have A₀ : Apart w.s.seen := fun a u b u' => A a (List.mem_append_right _ u) b (List.mem_append_right _ u')
    have bg' := car.began _ _ _ _ _ _ _ _ _ _ bg
    have sm' := h.summed_old A bg'.seen s' (seen ▸ sm)
    have op : w.Opened true v₁ i := by
      obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 s'
      obtain ⟨v₂, _, _, _, _, _, _, _, Y₂, _, b₂, o₂, sm₂, -⟩ := h.pads.record u i f ef
      obtain ⟨rfl, -⟩ := Summed.one A (List.mem_append_right _ b₂.seen) bg'.seen (sm₂.grow (List.subset_append_right ..)) (seen ▸ sm)
      exact o₂
    obtain ⟨ag, ln⟩ := h.told_line A₀ s' (h.began_old A op bg') sm'
    have lt : w.told (u, i) < a.age := not_le.1 fun u => dup (e₆ ▸ line' l) (e₆ ▸ ag _ (Nat.lt_succ_of_le u))
    obtain ⟨n, e₁, q₀, e₂, e₃⟩ := ln (Both.Line.ext (line' l)) p a hl po.live dp e₆.symm lt
    by_cases d : n = k
    · subst d
      obtain ⟨g₁, q, g₂, g₃⟩ := grow q₀ e₂
      exact ⟨n, g₁.trans e₁, q, g₂, e₃.trans_le g₃⟩
    · exact ⟨n, (rest n d).2.1 ▸ e₁, q₀, (rest n d).1 ▸ e₂, e₃⟩
theorem pool_shade {M M' : Memory G} (sh : Shade M M') {pl} (e : M.phases 0 = some b) (res : b.result = some (some pl)) :
    ∃ b', M'.phases 0 = some b' ∧ Like b b' ∧ pool M' = some (b', pl) ∧ pool M = some (b, pl) := by
  obtain ⟨u, -⟩ | ⟨x, x', u, u', lk⟩ := sh.2 0
  · cases e.symm.trans u
  cases e.symm.trans u
  exact ⟨x', u', lk, by simp [pool, u', lk.result, res], by simp [pool, e, res]⟩
/-- A process sends a message of four rounds. -/
theorem talks (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (hl : (w.S.desk i).procs p = some a) (hr : (w.B.desk i).procs p = some a')
    (ok : w.ProcOk i a a') (po : w.Poised i a H b spent) {x new v v₀ prev ts msg Y} {M : Memory G} (tr : True' w.g new) (sg : i ∈ a.t.signers)
    (ec : c = { a with memory := M, phase := update a.phase k (v₀, v), quick := update a.quick k (some (bodyAt q)) })
    (L : let out := does w.g true true true i (.padded v a.t.signers (sizeOf a.t ts (stepOf q)) (ownOf q) (bodyAt q)) { w.s with seen := new ++ w.s.seen }
      lefts w.g i (a.take i D (mine w.S.recs i) (w.S.desk i).armed x) w.s = (some (.summed out.1, c), out.2))
    (R : Apart (new ++ w.s.seen) → rights w.g (((w.B.mended i a').take i D w.shares (w.S.desk i).armed x).via (w.B.mock i)) (w.z, w.u) = .pure (some (.summed 0, c'), w.z, w.u))
    (sh : Shadow c c') (T : ∀ y, (truly i (w.B.mended i a') y x (.summed 0) : Act D _) = summing i y k prev)
    (eb : M.batch = a.memory.batch) (e₀ : M.phases 0 = some (spend spent' b)) (e₁ : M.phases (k + 1) = some q) (rest : ∀ n ≠ k, M.phases (n + 1) = a.memory.phases (n + 1))
    (more : ∀ τ, spent τ → spent' τ) (gone : ∀ τ ∈ ts, Spent c τ) (ne : ts ≠ [])
    (o : (.inl (.opening a.th true ts msg), v₀) ∈ new ++ w.s.seen) (sm : Summed (new ++ w.s.seen) v₀ v Y) (qu : w.Q b ts msg Y = some q)
    (before : ∀ y Y', Y = y :: Y' → (.inl (.context prev (stepOf q) (maskedOf b) y (w.toldAt a.t b ts msg Y' q y)), v) ∈ new ++ w.s.seen ∧ (w.B.spoke.lookup (prev, i)).isSome ∧
      ∀ b₀ ∈ w.Q b ts msg Y', y = cut (sizeOf a.t ts (stepOf b₀)) y ∧ (stepOf q matches .release _ → w.s.Closed prev a.t.signers ∧
        ∀ k, Owns a.t.signers (sizeOf a.t ts (stepOf b₀)) i k → (y k).2 + (((w.first prev i).1 + w.s.owed prev a.t.signers i : Vals) k).2 = 0))
    (start : Y = [] → a.memory.phases (k + 1) = none ∧ (∀ τ ∈ ts, ¬ Spent a τ) ∧ ts.length ≤ 32 ∧ ts.Pairwise (· < ·) ∧
      ∀ S key k, a.t.afterCommit = .batch S key k → w.Did i ⟨holding G V D.level (w.B.kept.map (·.2)) key, a.t.signers, msg, .attempts ts⟩)
    (go : Y ≠ [] → w.Opened true v₀ i ∧ (a.phase k).1 = v₀ ∧ ∃ q₀ ∈ a.memory.phases (k + 1), q₀.log.length = Y.length) :
    w.Steps' i run (.inr (.give p x)) m := by
  have dp : a.depth ≠ 0 := by simp [Proc.depth, po.begun]
  have dc : c.depth ≠ 0 := by simp [Proc.depth, ec, eb, po.begun]
  have st : stamp a c = some (a.t, a.rid, a.age) := by rw [stamp, if_neg dc, ec]
  have shm := ok.1.mended (i := i) w.B
  have agc : aged a c = { c with age := a.age + 1 } := by rw [aged, if_neg dc]
  have agc' : aged (w.B.mended i a') c' = { c' with age := a.age + 1 } := by rw [aged, if_neg (sh.public.1 ▸ dc), shm.1]
  obtain ⟨pl, res⟩ := po.loaded.2.2.2.2.2
  obtain ⟨f₀, k₀, B₀⟩ := quick_brief qu
  dsimp only at L
  generalize eo : does w.g true true true i (.padded v a.t.signers (sizeOf a.t ts (stepOf q)) (ownOf q) (bodyAt q)) { w.s with seen := new ++ w.s.seen } = out at L
  have seen : out.2.seen = new ++ w.s.seen := by
    rw [← eo, does_padded]; split
    · rfl
    · unfold Mid.paddedAt; dsimp only; split <;> rfl
  refine steps_some' h hl hr L fun A bu => ?_
  rw [seen] at A
  refine ⟨.summed 0, c', R A, by rw [st, stamp, if_neg (sh.public.1 ▸ dc), sh.1, shm.1, ec], ?_⟩
  rw [st] at bu ⊢
  let e : Event (layered D) := .step i run (.inr (.give p x)) (.summed out.1, some (a.t, a.rid, a.age)) []
  let W := w.grown i p new e
  have hW : W.Inv (m + 1) := h.grow tr A
  have A₀ : Apart w.s.seen := fun a u b u' => A a (List.mem_append_right _ u) b (List.mem_append_right _ u')
  have ages' : ages W.S.log i a.rid = a.age :: ages w.S.log i a.rid := by simp [W, Both.grown, e, ages, Log.add]
  have dup (l : W.Line i a.rid) : a.age ∉ ages w.S.log i a.rid := by
    rw [Both.Line, ages'] at l; exact (List.nodup_cons.1 l).1
  have agW : W.Aged i a.rid (a.age + 1) := fun n u => by
    rw [ages']; exact (Nat.lt_succ_iff_lt_or_eq.1 u).elim (fun u => .tail _ (po.aged n u)) fun u => u ▸ .head _
  have bg : W.Began i true v₀ a.t (a.sown i) a.th H b ts msg := ⟨po.at'.ext, po.passed.ext A po.at', po.holder, po.known, po.load, po.ready, po.gave, fun _ => sg, o⟩
  have off (n) (d : n ≠ k) (u : (a.memory.phases (n + 1)).isSome) : (a.phase n).1 ≠ v₀ := fun ev => by
    obtain ⟨u', -⟩ | ⟨q₁, f', ts', m', -, r₂, -, -, -, r₆, r₇, -⟩ := po.phases n
    · rw [u'] at u; cases u
    by_cases y₀ : Y = []
    · cases A.eq (List.mem_append_right _ (ev ▸ r₂)) o
      obtain ⟨τ, u⟩ := List.exists_mem_of_ne_nil _ ne
      exact (start y₀).2.1 τ u (r₆ τ u)
    · obtain ⟨-, g₂, q₀, g₃, -⟩ := go y₀
      exact d (r₇ k (by rw [g₃]; rfl) (g₂.trans ev.symm)).symm
  obtain ⟨b', eb', lk₀, pc', -⟩ := pool_shade (b := spend spent' b) (pl := { pl with image := fun n => if spent' n then none else pl.image n }) sh.2.1 (by rw [ec]; exact e₀) (by simp [spend, res])
  have sp : W.Speaks i v v₀ a.t (a.sown i) a.th H b ts msg Y q { c' with age := a.age + 1 } k prev a.age := by
    refine ⟨bg, sm, qu, by rw [sh.1, ec], by rw [sh.1, ec]; rfl, by rw [sh.1, ec]; exact po.past, by rw [sh.1, ec]; exact update_self .., ?_,
      ⟨_, pc', pl, by rw [res]; rfl, by rw [lk₀.transcript]; rfl, rfl, rfl⟩, before, agW, fun y₀ => ⟨fun S key k u => ((start y₀).2.2.2.2 S key k u).ext, (start y₀).2.2.1,
        (start y₀).2.2.2.1, fun pl' u τ mτ n => ?_⟩, ne, fun y₀ => (go y₀).1, fun l q c₀ u lv₀ d₀ r₀ lt => ?_, fun l y₀ f' v' t' x' th' H' b' ts' m' b₀ s₀ e₅ => ?_,
      fun l v' Y' s₀ o₀ el => ?_⟩
    · obtain ⟨u, -⟩ | ⟨y, y', u, u', lk⟩ := sh.2.1.2 (k + 1) <;> rw [ec] at u
      · cases e₁.symm.trans u
      · cases e₁.symm.trans u; exact ⟨y', u', lk, lk.len.trans B₀.len⟩
    · rw [res] at u; cases u; exact (start y₀).2.1 τ mτ ((spent_iff po.held res τ).2 (.inr n))
    · have : q ≠ p := by rintro rfl; simp [W, Both.grown] at u
      simp only [W, Both.grown, update_self, update_of_ne this] at u
      obtain ⟨n, -⟩ | ⟨_, _, n, -, ok₀⟩ := h.procs i hi q <;> cases u.symm.trans n
      obtain fr | ⟨_, -, -, -, -, ag₀, -⟩ := ok₀.2.2.2 lv₀
      · rw [fr] at d₀; exact d₀ rfl
      · exact dup l ((show c₀.rid = a.rid from r₀) ▸ ag₀ _ lt)
    · obtain ⟨-, -, -, -, -, -, q₇, q₈⟩ := h.phases.opened i f' v' t' x' th' H' b' ts' m' (h.began_old A s₀ b₀) s₀
      have e₆ : x'.rid = a.rid := e₅
      have lt : w.opened (v', i) < a.age := not_le.1 fun u => dup l (e₆ ▸ q₇ _ (Nat.lt_succ_of_le u))
      have := (q₈ (e₆ ▸ Both.Line.ext l)).1 p a hl po.live dp e₆.symm lt
      exact ⟨this.1.symm, fun τ u u' => (start y₀).2.1 τ u (this.2.2 τ u')⟩
    · have s₁ := h.summed_old A o o₀ s₀
      obtain ⟨ag, ln⟩ := h.told_line A₀ o₀ (h.began_old A (by
        obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 o₀
        obtain ⟨v₂, _, _, _, _, _, _, _, Y₂, _, b₂, o₂, sm₂, -⟩ := h.pads.record v' i f ef
        obtain ⟨rfl, -⟩ := Summed.one A (List.mem_append_right _ b₂.seen) o (sm₂.grow (List.subset_append_right ..)) s₀
        exact o₂) bg) s₁
      have lt : w.told (v', i) < a.age := not_le.1 fun u => dup l (ag _ (Nat.lt_succ_of_le u))
      obtain ⟨n, n₁, q₁, n₂, n₃⟩ := ln (Both.Line.ext l) p a hl po.live dp rfl lt
      by_cases d : n = k
      swap; · exact off n d (by rw [n₂]; rfl) n₁
      subst d
      by_cases y₀ : Y = []
      · cases (start y₀).1.symm.trans n₂
      · obtain ⟨-, -, q₀, g₃, g₄⟩ := go y₀
        cases (Option.mem_def.1 g₃).symm.trans n₂; omega
  obtain ⟨g, hg, ln⟩ := good_signer (h.static.log ▸ h.static.bad) bu
  have sv := hW.serves A bg sm qu ne fun y Y' e => ⟨_, _, _, (before y Y' e).1⟩
  rw [does_padded, if_neg fun u => u.2 sv] at eo
  intro r mr
  rw [T, agc'] at mr
  obtain ⟨e₂, w', e₃, e₄, e₅, I, car⟩ := Inv.summing (w := W) hG sd hW A sp hg ln (w.booked i p { c' with age := a.age + 1 }).desk w.B.log r mr
  refine ⟨by rw [e₂, ← eo]; rfl, w'.fedX, w'.opened, w'.fedY, w'.told, ?_⟩
  have ph : ({ c with age := a.age + 1 } : Proc G).phase k = (v₀, v) := by rw [ec]; exact update_self ..
  have J := seat_after (c := { c with age := a.age + 1 }) (c' := { c' with age := a.age + 1 }) (k := k) (spent' := spent') (h.mono (Nat.le_succ m)) hi hl ok po A car I
    (by rw [ec]) ⟨by rw [sh.1], sh.2⟩ (by rw [ec]; exact eb) (by rw [ec]; exact e₀) more
    (fun n d => by rw [ec]; exact ⟨rest n d, update_of_ne d .., update_of_ne d ..⟩) (fun n d u => by rw [ph]; exact off n d u) ?_ (fun q₀ u => ?_) (fun f ts' m' th' u => ?_)
    fun v₁ Y₁ th' ts' m' u s => ?_
  · have eS : w'.S = W.S := car.S
    have eg : w'.g = w.g := car.g
    have : (w'.seated i p { c with age := a.age + 1 } { c' with age := a.age + 1 }) = ⟨w.g, ⟨w.S.log.add e, w.S.recs, update w.S.desk i (placed (w.S.desk i) p { c with age := a.age + 1 })⟩,
        out.2, { r.1.2 with log := w.B.log.add e }, r.2.1, r.2.2, w'.fedX, w'.opened, w'.fedY, w'.told⟩ := by
      have d₁ : w'.B.desk = W.B.desk := car.desk
      have d₂ : w'.B.log = w.B.log.add e := car.log
      rw [e₄, e₅, ← eo]
      simp only [Both.seated, eS, eg, e₃, d₁, ← d₂, W, Both.grown, update_self, update_idem]
    rw [agc, ← this]; exact J
  · have sn : w'.s.seen = new ++ w.s.seen := car.seen
    refine .inr ⟨q, true, ts, msg, by rw [ec]; exact e₁, by rw [ph, sn, ec]; exact o, by rw [ph]; exact car.start, by rw [ec]; simp, fun _ => by rw [ec]; exact sg, gone,
      fun k' u e => by_contra fun d => off k' d ?_ ?_, .inr (.inl ⟨rfl, Y, by unfold Both.Q; rw [car.g]; exact qu, by rw [ec]; exact update_self .., by rw [ph, sn]; exact sm,
        by rw [ph]; exact car.here⟩)⟩
    · rw [ec] at u; exact rest k' d ▸ u
    · rw [ph, ec] at e; exact (congrArg Prod.fst (update_of_ne d ..)).symm.trans e
  · by_cases y₀ : Y = []
    · cases (start y₀).1.symm.trans u
    obtain ⟨-, g₂, q₁, g₃, g₄⟩ := go y₀
    cases (Option.mem_def.1 g₃).symm.trans u
    exact ⟨by rw [ph, g₂], q, by rw [ec]; exact e₁, by rw [g₄, B₀.len]; omega⟩
  · obtain ⟨rfl, -⟩ := Summed.one A o u sm .first
    cases A.eq o u; exact ⟨rfl, gone⟩
  · obtain ⟨rfl, rfl⟩ := Summed.one A o u sm s
    exact ⟨k, by rw [ph], q, by rw [ec]; exact e₁, by rw [B₀.len]; omega⟩
end Both
end MoulinHelped.Sealed.OnBytes.Core
