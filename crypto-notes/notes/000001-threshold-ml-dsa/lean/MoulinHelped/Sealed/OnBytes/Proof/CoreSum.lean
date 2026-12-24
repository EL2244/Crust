import MoulinHelped.Sealed.OnBytes.Proof.CoreFast
import MoulinHelped.Sealed.OnBytes.Proof.CoreBrief
import MoulinHelped.Sealed.OnBytes.Proof.CoreTopStart
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m run p k : ℕ} {i : Party G} {a a' : Proc G} {H : Hist G} {b q q₀ : Phase G} {spent : ℕ → Prop} {ts : List ℕ} {msg : Bytes} {Y : List Vals} {y : Vals}
  {v v₀ th : Dig} {t : Task G} {x : Sown G}
theorem stage_accept {s : Step} : (s matches .accept _) = true ↔ stageOf s = 2 := by cases s <;> simp [stageOf]
theorem stage_release {s : Step} : (s matches .release _) = true ↔ stageOf s = 3 := by cases s <;> simp [stageOf]
theorem stage_open {s : Step} : (!s matches .commit) = true ∨ stageOf s = 4 := by cases s <;> simp [stageOf]
theorem size_later (s : Step) : sizeOf t.afterCommit ts s = sizeOf t ts s := by cases s <;> simp only [sizeOf, after_signers]
namespace Both
/-- A signer speaks on one context for given sums. -/
theorem Inv.one_context (h : w.Inv m) (A : Apart w.s.seen) (bg : w.Began i true v₀ t x th H b ts msg) {u u' Y} (a : Summed w.s.seen v₀ u Y) (a' : Summed w.s.seen v₀ u' Y)
    (c : (w.B.spoke.lookup (u, i)).isSome) (c' : (w.B.spoke.lookup (u', i)).isSome) : u = u' := by
  induction Y generalizing u u' with
  | nil => rw [a.nil, a'.nil]
  | cons y Y ih =>
    have one {u} (a : Summed w.s.seen v₀ u (y :: Y)) (c : (w.B.spoke.lookup (u, i)).isSome) : ∃ q z, w.Q b ts msg (y :: Y) = some q ∧ Summed w.s.seen v₀ z Y ∧
        (w.B.spoke.lookup (z, i)).isSome ∧ (.inl (.context z (stepOf q) (maskedOf b) y (w.toldAt t b ts msg Y q y)), u) ∈ w.s.seen := by
      obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 c
      obtain ⟨_, _, _, _, _, _, _, _, _, q, bg₁, -, sm₁, q₁, -, -, -, -, -, -, -, -, -, bf, -⟩ := h.pads.record u i f ef
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, rfl, -, e₉⟩ := agree A bg a bg₁ sm₁
      obtain ⟨rfl, rfl, rfl⟩ := e₉ rfl
      obtain ⟨g₁, g₂, -⟩ := bf y Y rfl
      obtain ⟨z, _, _, g₆, _, g₇⟩ := a.tail
      have := A.eq g₁ g₇
      simp only [Hashed.context.injEq] at this
      exact ⟨q, _, q₁, this.1 ▸ g₆, g₂, g₁⟩
    obtain ⟨q, z, q₁, s₁, c₁, m₁⟩ := one a c
    obtain ⟨q', z', q₂, s₂, c₂, m₂⟩ := one a' c'
    cases q₁.symm.trans q₂; cases ih s₁ s₂ c₁ c₂
    exact h.static.seen.fun _ m₁ _ m₂ rfl
/-- The books give the verdict of the machines. -/
theorem Inv.verdict (h : w.Inv m) (A : Apart w.s.seen) (bg : w.Began i true v₀ t x th H b ts msg) (sm : Summed w.s.seen v₀ v Y) (q₁ : w.Q b ts msg Y = some q₀)
    (len : Y.length = 2) (q₂ : w.Q b ts msg (y :: Y) = some q) (sp : (w.B.spoke.lookup (v, i)).isSome) (z) :
    let ok := w.s.Closed v t.signers ∧ ∀ c, Owns t.signers (sizeOf t ts (stepOf q₀)) i c → (y c).2 + (((w.first v i).1 + w.s.owed v t.signers i : Vals) c).2 = 0
    does w.g true true true i (.verdict v t.signers (sizeOf t ts (stepOf q₀)) (bodyAt q₀) y) w.s = (decide ok, w.s) ∧
      rights w.g (w.B.mock i (.verdict v t.signers (sizeOf t ts (stepOf q₀)) z y)) (w.z, w.u) = .pure (decide ok, w.z, w.u) := by
  intro ok
  have hi := bg.signer
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 sp
  obtain ⟨v₁, t₁, x₁, th₁, H₁, a₁, ts₁, m₁, Y₁, b₁, bg₁, o, sm₁, q₃, r₁, -, r₃, r₄, -, -, r₇, -, -, bf, -⟩ := h.pads.record v i f ef
  obtain ⟨rfl, rfl, -, rfl, rfl, rfl, rfl, -, e₉⟩ := agree A bg sm bg₁ sm₁
  obtain ⟨rfl, rfl, rfl⟩ := e₉ rfl
  cases q₁.symm.trans q₃
  obtain ⟨f₀, k₀, B₀⟩ := quick_brief q₁
  have ne := (h.phases.opened _ _ _ _ _ _ _ _ _ _ bg o).2.1
  have own : ownOf q₀ = true := by
    have := B₀.stage; rw [len] at this
    simp only [ownOf, stepOf, B₀.head, Option.elim_some]
    exact stage_accept.2 this
  have sv := h.serves A bg sm q₁ ne fun y Y' e => ⟨_, _, _, (bf y Y' e).1⟩
  rw [own] at sv
  refine ⟨(does_verdict ..).trans (Prod.ext (decide_eq_decide.2 ?_) rfl), ?_⟩
  · rw [padAt_eq (mem_sdiff.1 hi).2, if_pos rfl]
    simp only [sv, (h.pads.spoke _).2 sp, and_self, not_true, and_false, false_or, true_and, not_not, ok, r₁]
  by_cases cl : w.s.Closed v t₁.signers
  swap
  · have : w.B.gap.lookup v = none := Option.not_isSome_iff_eq_none.1 fun u => by
      obtain ⟨j, f', e', cl'⟩ := (h.pads.gap v).1 u
      obtain ⟨_, _, _, _, _, _, _, _, _, _, bg₂, -, sm₂, -, -, -, -, r₄', -⟩ := h.pads.record v j f' e'
      obtain ⟨-, -, -, -, -, -, e₇, -⟩ := agree A bg sm bg₂ sm₂
      exact cl (e₇ ▸ r₄' ▸ cl')
    simp only [Books.mock, this, ok, cl, false_and, decide_false]; exact rights_pure ..
  obtain ⟨d, ed⟩ := Option.isSome_iff_exists.1 ((h.pads.gap v).2 ⟨i, f, ef, r₄ ▸ cl⟩)
  obtain ⟨n, en⟩ := Option.isSome_iff_exists.1 (show (w.B.phases.lookup (v₁, i)).isSome from by have := h.pads.closed v i f ef (r₄ ▸ cl); rwa [r₇] at this)
  obtain ⟨-, g, t₂, x₂, th₂, H₂, a₂, ts₂, m₂, root, bg₂, -, -, Q⟩ := h.phases.begun v₁ i n en
  obtain ⟨-, -, rfl, rfl, rfl, rfl, rfl, -, e₉⟩ := agree A bg .first bg₂ .first
  obtain ⟨rfl, rfl, rfl⟩ := e₉ rfl
  obtain ⟨⟨u, b', s₁, s₂, s₃, s₄, s₅, s₆⟩, Q₂, Q₃⟩ := Q
  have same {u u' Y} (a : Summed w.s.seen v₁ u Y) (a' : Summed w.s.seen v₁ u' Y) (c : w.s.Closed u t₂.signers) (c' : w.s.Closed u' t₂.signers) : u = u' :=
    h.one_context A bg a a' ((h.pads.spoke _).1 (c i hi)) ((h.pads.spoke _).1 (c' i hi))
  have owed : w.s.owed v t₂.signers i = ∑ j ∈ (t₂.signers \ G.corrupt).erase i, ((w.first v j).1 - (w.first v j).2) := sum_congr rfl fun j hj => by
    obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 (cl j (mem_of_mem_erase hj))
    rw [first, ez]; rfl
  obtain ⟨pre, e⟩ := Q₃ v Y₁ sm cl
  rcases List.eq_nil_or_concat pre with rfl | ⟨pre, z', rfl⟩
  · rw [List.nil_append] at e
    rw [← e] at s₁ s₂ s₆
    cases same s₁ sm s₃ cl
    cases q₁.symm.trans s₂
    obtain ⟨π, z₀, wt, gp, low⟩ := s₆ len.le
    cases ed.symm.trans gp
    obtain ⟨f₁, k₁, f', k', k₂, hk, hd, -, e', -, st, -, hold⟩ := quick_verdict q₁ len q₂ (y' := y + _) fun n => by
      rw [Pi.add_apply, Prod.fst_add, (low _ ed).1 n, add_zero]
    simp only [Books.mock, ed, s₄, s₅]
    refine (rights_map _ (game_peek wt fun k u => by cases (Option.mem_def.1 hk).symm.trans u; exact e')).trans (congrArg (fun b => PMF.pure (b, w.z, w.u)) ?_)
    obtain ⟨f₂, k₃, B₂⟩ := quick_brief q₂
    have st' : stageOf f'.step = 3 := by
      cases (B₂.head.symm.trans hd); rw [st, B₂.stage, List.length_cons, len]
    have ld := bg.loaded.1
    have eq : f'.holds ((w.first v i).1 + π i) ↔ ok := by
      rw [hold, ld.2.1, after_signers, ld.1, size_later]
      refine ⟨fun u => ⟨cl, fun c o => ?_⟩, fun u c o => ?_⟩
      · have := gap_own sdiff_subset hi (fun j => (w.first v j).1) π (fun j => (w.first v j).2) z₀ o
        rw [owed, ← this, ← add_assoc, ← own]; exact u c o
      · have := gap_own sdiff_subset hi (fun j => (w.first v j).1) π (fun j => (w.first v j).2) z₀ o
        have u := u.2 c o
        rw [owed, ← this, ← add_assoc, ← own] at u; exact u
    by_cases c : ok
    · rw [if_pos (eq.2 c), decide_eq_true c]; exact stage_open.resolve_right (by omega)
    · rw [if_neg (mt eq.1 c), decide_eq_false c]; rfl
  · have sf : z' :: Y₁ <:+ w.fedY v₁ := ⟨pre, by rw [← e]; simp⟩
    obtain ⟨u', c₁, c₂, c₃⟩ := Q₂ z' Y₁ sf
    cases same c₁ sm c₂ cl
    obtain ⟨f₃, k₃, B₃⟩ := quick_brief s₂
    have e₃ : z' :: Y₁ = w.fedY v₁ := sf.eq_of_length_le (by have := B₃.le; rw [List.length_cons]; omega)
    obtain ⟨f₄, e₄⟩ := Option.isSome_iff_exists.1 ((h.pads.spoke _).1 (s₃ i hi))
    obtain ⟨_, _, _, _, _, _, _, _, _, b₄, bg₄, -, sm₄, q₄, -, -, -, -, -, -, -, -, -, bf₄, -⟩ := h.pads.record u i f₄ e₄
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl, rfl, -, e₉⟩ := agree A bg s₁ bg₄ sm₄
    obtain ⟨rfl, rfl, rfl⟩ := e₉ rfl
    cases s₂.symm.trans q₄
    obtain ⟨g₁, -, g₃⟩ := bf₄ z' Y₁ e₃.symm
    have rel : stepOf b' matches .release _ := by
      have := B₃.stage; rw [← e₃, List.length_cons, len] at this
      simp only [stepOf, B₃.head, Option.elim_some]
      exact stage_release.2 this
    obtain ⟨g₄, g₅⟩ := (g₃ q₀ q₁).2 rel
    obtain ⟨u₀, _, _, g₆, _, g₇⟩ := (e₃ ▸ s₁).tail
    have : f₄.2.2.1 = v := by
      have := A.eq g₁ g₇
      simp only [Hashed.context.injEq] at this
      exact same (this.1 ▸ g₆) sm g₄ cl
    rw [this] at g₅
    simp only [Books.mock, ed, c₃]
    refine congrArg (fun b => PMF.pure (b, w.z, w.u)) (decide_eq_decide.2 ⟨fun u => ⟨cl, fun c o => (u c o).symm ▸ g₅ c o⟩, fun u c o => ?_⟩)
    exact add_right_cancel ((u.2 c o).trans (g₅ c o).symm)
/-- The process after its four-round phase has ended on the sum y. -/
def endedOn (a : Proc G) (k : ℕ) (q : Phase G) (y : Vals) : Proc G := { a with
  memory.phases := update a.memory.phases (k + 1) (some { q with transcript := ⟨q.transcript.task, { sum := y } :: q.transcript.past⟩, wait := none }) }
theorem ends (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (hl : (w.S.desk i).procs p = some a) (hr : (w.B.desk i).procs p = some a') (ok : w.ProcOk i a a')
    (po : w.Poised i a H b spent) {q' z wd} (e : a.memory.phases (k + 1) = some q₀) (lk : Like q₀ q') (wd₀ : wd = .nothing ∨ wd = .summed 0)
    (o : (.inl (.opening a.th true ts msg), (a.phase k).1) ∈ w.s.seen) (sm : Summed w.s.seen (a.phase k).1 (a.phase k).2 Y) (qu : w.Q b ts msg Y = some q₀)
    (sp : (w.B.spoke.lookup ((a.phase k).2, i)).isSome)
    (L : lefts w.g i (a.take i D (mine w.S.recs i) (w.S.desk i).armed (.sum k z)) w.s = (some (wd, endedOn a k q₀ y), w.s))
    (R : rights w.g (((w.B.mended i a').take i D w.shares (w.S.desk i).armed (.sum k z)).via (w.B.mock i)) (w.z, w.u) =
      .pure (some (wd, endedOn (w.B.mended i a') k q' y), w.z, w.u)) : w.Steps' i run (.inr (.give p (.sum k z))) m := by
  have shm := ok.1.mended (i := i) w.B
  have sh : Shadow (endedOn a k q₀ y) (endedOn (w.B.mended i a') k q' y) :=
    ⟨by simp only [endedOn]; rw [shm.1], shm.2.1.late ⟨lk.1, by rw [lk.2], rfl, lk.4, lk.5, lk.6⟩, shm.2.2⟩
  have dc : (endedOn a k q₀ y).depth ≠ 0 := by simp [Proc.depth, endedOn, po.begun]
  have st : stamp a (endedOn a k q₀ y) = some (a.t, a.rid, a.age) := if_neg dc
  have agc : aged a (endedOn a k q₀ y) = { endedOn a k q₀ y with age := a.age + 1 } := by rw [aged, if_neg dc]
  have agc' : aged (w.B.mended i a') (endedOn (w.B.mended i a') k q' y) = { endedOn (w.B.mended i a') k q' y with age := a.age + 1 } := by
    rw [aged, if_neg (sh.public.1 ▸ dc), shm.1]
  obtain ⟨f₀, k₀, B₀⟩ := quick_brief qu
  obtain ⟨u, -⟩ | ⟨q₁, g, ts', m', r₁, r₂, r₃, r₄, r₅, r₆, r₇, -⟩ := po.phases k
  · cases e.symm.trans u
  refine (steps_shell h hl hr L fun A bu => ⟨wd, _, w.B, w.z, w.u, w.fedX, w.opened, w.fedY, w.told, R, by rw [st, stamp, if_neg (sh.public.1 ▸ dc), sh.1, shm.1]; rfl,
    fun d l => ?_, ?_⟩).all
  · rcases wd₀ with rfl | rfl
    · exact acts_pure ..
    · rw [agc']; simp only [truly, summing, endedOn, update_self]; exact acts_pure ..
  cases A.eq o r₂
  rw [st, agc, agc']
  let ev : Event (layered D) := .step i run (.inr (.give p (.sum k z))) (wd, some (a.t, a.rid, a.age)) []
  have J := seat_after (new := []) (w' := w.grown i p [] ev) (c := { endedOn a k q₀ y with age := a.age + 1 }) (c' := { endedOn (w.B.mended i a') k q' y with age := a.age + 1 })
    (k := k) (spent' := spent) (h.mono (Nat.le_succ m)) hi hl ok po A (v := (a.phase k).2) (v₀ := (a.phase k).1)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ u => u, fun _ _ _ _ _ _ _ _ _ _ u => u, fun _ _ _ u => ⟨u, rfl⟩, fun _ _ u => ⟨u, rfl⟩, sp, r₃⟩
    ((h.mono (Nat.le_succ m)).grow nofun A) rfl ⟨by rw [sh.1], sh.2⟩ rfl po.held (fun _ u => u) (fun n d => ⟨by simp [endedOn, d], rfl, rfl⟩)
    (fun n d u e => d (r₇ n u e)) (.inr ⟨_, true, ts, msg, update_self .., o, r₃, r₄, r₅, r₆, fun k' u e => by_contra fun d => d (r₇ k' (by simpa [endedOn, d] using u) e),
      .inl ⟨rfl, B₀.party.trans po.loaded.1⟩⟩) (fun q₂ u => by cases e.symm.trans u; exact ⟨rfl, _, update_self .., le_rfl⟩) (fun f ts' m' th' u => ?_) fun v₁ Y₁ th' ts' m' u s => ?_
  · rw [seated_grown] at J; exact J
  · obtain ⟨e₁, -⟩ := Summed.one A o u sm .first
    cases A.eq o (e₁ ▸ u); exact ⟨rfl, r₆⟩
  · obtain ⟨rfl, rfl⟩ := Summed.one A o u sm s
    exact ⟨k, rfl, _, update_self .., by rw [B₀.len]; omega⟩
end Both
/-- Phase k of the process waits for a sum. -/
def Hears (a : Proc G) (k : ℕ) : Prop := a.live ∧ (a.quick k).isSome ∧ (pool a.memory).isSome ∧ ∃ q ∈ a.memory.phases (k + 1), q.wait.isSome ∧ q.log.head?.isSome
theorem deaf {l armed} (n : ¬ Hears a k) : a.take i D l armed (.sum k y) = pure none := by
  unfold Proc.take; dsimp only
  split_ifs with c
  swap; · rfl
  unfold Proc.sum; split
  · rename_i e; simp only [Prod.mk.injEq] at e
    split
    · rename_i e'; simp only [Prod.mk.injEq] at e'
      exact (n ⟨c, by rw [e.2.1]; rfl, by rw [e.2.2]; rfl, _, e.1, by rw [e'.1]; rfl, by rw [e'.2]; rfl⟩).elim
    · rfl
  · rfl
theorem Shadow.hears (sh : Shadow a a') (h : Hears a' k) : Hears a k := by
  obtain ⟨c₁, c₂, c₃, q', e, c₄, c₅⟩ := h
  obtain ⟨-, u⟩ | ⟨q, _, u, u', lk⟩ := sh.2.1.2 (k + 1)
  · cases u.symm.trans e
  cases u'.symm.trans e
  refine ⟨by rw [sh.1] at c₁; exact c₁, sh.2.2 k ▸ c₂, ?_, q, u, lk.wait ▸ c₄, by have := congrArg Option.isSome lk.head; simpa [c₅] using this.symm⟩
  obtain ⟨-, v⟩ | ⟨b, b', v, v', lk⟩ := sh.2.1.2 0
  · simp [pool, v] at c₃
  · simpa only [pool, v, v', Option.bind_some, lk.result, Option.isSome_map] using c₃
def tested (f : Outgoing G OutputShares) (v : Dig) (S : Finset (Party G)) (n : ℕ × ℕ) (m y : Vals) : Steps G Bool :=
  if f.step matches .release _ then want (.verdict v S n m y) else pure true
def afterSum (a : Proc G) (i : Party G) (k : ℕ) (q : Phase G) (v : Dig) (S : Finset (Party G)) (n : ℕ × ℕ) (m : Vals) (masked : ℕ → Moulin.Fp) (y : Vals)
    (tell : Step → Told) :
    PostCommit G (Option ReadyBatch) → Steps G (Option (Word G × Proc G))
  | .send f next => tested f v S n m y >>= fun ok => if ¬ ok then pure (some (.summed 0, Both.endedOn a k q y)) else
      want (.hash (.context v f.step masked y (tell f.step))) >>= fun v' =>
        a.padded i k { q with transcript := ⟨q.transcript.task, { sum := y } :: q.transcript.past⟩, wait := none } v' f next
  | _ => pure (some (.nothing, Both.endedOn a k q y))
theorem sum_eq {z b₀ pl next s y₀} (e : a.memory.phases (k + 1) = some q) (e₁ : a.quick k = some z) (e₂ : pool a.memory = some (b₀, pl)) (e₃ : q.wait = some next)
    (e₄ : q.log.head? = some (s, y₀)) : a.sum i D k y = (Sessions.asked (next { sum := cut (sizeOf a.t (attemptsOf q) s.step) y } 0)).via (want <| .ora ·) >>=
      afterSum a i k q (a.phase k).2 a.t.signers (sizeOf a.t (attemptsOf q) s.step) z pl.maskedKey (cut (sizeOf a.t (attemptsOf q) s.step) y)
        fun f => toldOf D a.t (attemptsOf q) (sizeOf a.t (attemptsOf q) s.step) f pl.maskedKey (cut (sizeOf a.t (attemptsOf q) s.step) y) := by
  simp only [Proc.sum, e, e₁, e₂, e₃, e₄]
  refine congrArg _ (funext fun c => ?_)
  rcases c with _ | _ | ⟨f, nx⟩ | _
  any_goals rfl
  simp only [afterSum, tested]
  cases f.step <;> rfl
theorem step_sum (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (k y) : w.Steps' i run (.inr (.give p (.sum k y))) m := by
  by_cases go : ∃ a ∈ (w.S.desk i).procs p, Hears a k
  swap
  · refine (Both.steps_none h (Nat.le_succ m) hi fun a a' hl _ ok => ⟨[], ?_, nofun, fun _ => ?_⟩).all
    · rw [deaf fun u => go ⟨a, hl, u⟩]; rfl
    · rw [deaf fun u => go ⟨a, hl, (ok.1.mended w.B).hears u⟩]; exact rights_pure ..
  obtain ⟨a, hl, lv, qk, pl₀, q₀, e, wt, -⟩ := go
  obtain ⟨n, -⟩ | ⟨_, a', n, hr, ok⟩ := h.procs i hi p <;> cases (Option.mem_def.1 hl).symm.trans n
  obtain ⟨H, b, spent, po⟩ := ok.poised lv (by
    obtain ⟨_, hp⟩ := Option.isSome_iff_exists.1 pl₀
    simp only [pool, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
    obtain ⟨_, e, _, u, -⟩ := hp; simp [e, u])
  obtain ⟨u, -⟩ | ⟨q₁, g, ts, msg, r₁, o, r₃, r₄, r₅, r₆, r₇, r₈⟩ := po.phases k
  · cases (Option.mem_def.1 e).symm.trans u
  cases (Option.mem_def.1 e).symm.trans r₁
  obtain rfl : g = true := r₄.symm.trans qk
  obtain ⟨u, -⟩ | ⟨-, Y, qu, qm, sm, sp⟩ | ⟨u, -⟩ := r₈
  · rw [u] at wt; cases wt
  swap; · exact (u rfl).elim
  have ld := po.loaded
  obtain ⟨pl, res⟩ := ld.2.2.2.2.2
  have sh := ok.1.mended (i := i) w.B
  obtain ⟨b', eb', lk₀, pc', pc⟩ := Both.pool_shade (pl := { pl with image := fun n => if spent n then none else pl.image n }) sh.2.1 po.held (by simp [spend, res])
  obtain ⟨f₀, k₀, B₀⟩ := quick_brief qu
  have bg : w.Began i true (a.phase k).1 a.t (a.sown i) a.th H b ts msg := ⟨po.at', po.passed, po.holder, po.known, po.load, po.ready, po.gave, r₅, o⟩
  have ne := (h.phases.opened _ _ _ _ _ _ _ _ _ _ bg r₃).2.1
  obtain ⟨u, -⟩ | ⟨_, q', u, e', lk⟩ := sh.2.1.2 (k + 1) <;> cases r₁.symm.trans u
  obtain ⟨m', qm'⟩ := Option.isSome_iff_exists.1 ((sh.2.2 k).trans qk)
  obtain ⟨y₀, hd'⟩ : ∃ y₀, q'.log.head? = some (f₀, y₀) := by
    have := lk.head; rw [B₀.head] at this
    obtain ⟨⟨f₁, y₁⟩, e₁, e₂⟩ := Option.map_eq_some_iff.1 this
    cases e₂; exact ⟨_, e₁⟩
  have st : stepOf q₀ = f₀.step := by simp only [stepOf, B₀.head, Option.elim_some]
  generalize ey : cut (sizeOf a.t ts (stepOf q₀)) y = y'
  have take (c : Proc G) (l) (e₁ : c.live = a.live) : c.take i D l (w.S.desk i).armed (.sum k y) = c.sum i D k y := by
    unfold Proc.take; rw [e₁, if_neg (not_not.2 lv)]
  have et : (w.B.mended i a').t = a.t := by rw [sh.1]
  have ep : (w.B.mended i a').phase = a.phase := by rw [sh.1]
  have L := take a (mine w.S.recs i) rfl
  have R := take (w.B.mended i a') w.shares (by rw [sh.1])
  rw [sum_eq r₁ qm pc B₀.wait B₀.head, B₀.attempts ne, ← st, ey] at L
  rw [sum_eq e' qm' pc' (lk.wait.trans B₀.wait) hd', Both.att_like lk, B₀.attempts ne, ← st, et, ep, ey] at R
  have L₁ := congrArg (lefts w.g i · w.s) L
  have R₁ := congrArg (fun c => rights w.g (Prog.via (w.B.mock i) c) (w.z, w.u)) R
  simp only [lefts, runs_bind, lefts_asked (Sessions.still_asked _)] at L₁
  simp only [Common.via_bind] at R₁
  rw [rights_then _ (rights_asked (Sessions.still_asked _) ..)] at R₁
  have nx : w.Q b ts msg (y' :: Y) = match Hop.eval (ora w.g) (Sessions.asked (k₀ { sum := y' } 0)) with
      | .send f k' => some { q₀ with transcript := ⟨q₀.transcript.task, { sum := y' } :: q₀.transcript.past⟩, wait := some k', log := (f, {}) :: q₀.log }
      | _ => none := by
    have qu' : quickAt (ora w.g) b ts msg Y = some q₀ := qu
    simp only [Both.Q, quickAt, qu', Option.bind_some, B₀.wait]; rfl
  generalize Hop.eval (ora w.g) (Sessions.asked (k₀ { sum := y' } 0)) = c at L₁ R₁ nx
  rcases c with _ | _ | ⟨f, next⟩ | _
  · exact Both.ends (y := y') h hi hl hr ok po r₁ lk (.inl rfl) o sm qu sp L₁ (R₁.trans (rights_pure ..))
  · exact Both.ends (y := y') h hi hl hr ok po r₁ lk (.inl rfl) o sm qu sp L₁ (R₁.trans (rights_pure ..))
  swap; · exact Both.ends (y := y') h hi hl hr ok po r₁ lk (.inl rfl) o sm qu sp L₁ (R₁.trans (rights_pure ..))
  dsimp only at nx
  obtain ⟨f₁, k₁, B₁⟩ := quick_brief nx
  obtain rfl : f₁ = f := (Prod.mk.inj (Option.some.inj (B₁.head.symm.trans rfl))).1
  let OK := f₁.step matches .release _ → w.s.Closed (a.phase k).2 a.t.signers ∧ ∀ c, Owns a.t.signers (sizeOf a.t ts (stepOf q₀)) i c →
    (y' c).2 + (((w.first (a.phase k).2 i).1 + w.s.owed (a.phase k).2 a.t.signers i : Vals) c).2 = 0
  refine fun A => (?_ : w.Steps' i run _ m) A
  have A₀ : Apart w.s.seen := Heard.Apart.mono A (seen_runs ..)
  have V : runs w.g true true true i (tested f₁ (a.phase k).2 a.t.signers (sizeOf a.t ts (stepOf q₀)) (bodyAt q₀) y') w.s = (decide OK, w.s) ∧
      rights w.g (Prog.via (w.B.mock i) (tested f₁ (a.phase k).2 a.t.signers (sizeOf a.t ts (stepOf q₀)) m' y')) (w.z, w.u) = .pure (decide OK, w.z, w.u) := by
    unfold tested
    split_ifs with c
    · have := h.verdict A₀ bg sm qu (by have := B₁.stage; rw [stage_release.1 c, List.length_cons] at this; omega) nx sp m'
      simp only [OK, c, true_implies]
      exact ⟨(runs_want ..).trans this.1, (congrArg (rights w.g · _) (bind_pure _)).trans this.2⟩
    · simp only [OK, c, Bool.false_eq_true, false_implies, decide_true]; exact ⟨rfl, rights_pure ..⟩
  rw [afterSum, runs_bind, V.1] at L₁
  rw [afterSum, Common.via_bind, rights_then _ V.2] at R₁
  by_cases c : OK
  swap
  · simp only [c, decide_false, Bool.false_eq_true, not_false_eq_true, if_true] at L₁ R₁
    exact Both.ends (y := y') h hi hl hr ok po r₁ lk (.inr rfl) o sm qu sp L₁ (R₁.trans (rights_pure ..))
  simp only [c, decide_true, not_true, if_false] at L₁ R₁
  let tl := toldOf D a.t ts (sizeOf a.t ts (stepOf q₀)) f₁.step pl.maskedKey y'
  let v := base w.g (.hash (.context (a.phase k).2 tl))
  rw [runs_bind, runs_want, does_hash, lefts_padded] at L₁
  rw [Common.via_bind, rights_then (a := v) _ ((rights_then (f := pure) (rights_cell ..)).trans (rights_pure ..)), rights_padded] at R₁
  have att := B₁.attempts ne
  have pa : q₀.party = i := B₀.party.trans ld.1
  have mk : maskedOf b = pl.maskedKey := by simp only [maskedOf, res, Option.join_some, Option.elim_some]
  refine Both.talks (k := k) (spent' := spent) (new := [(.inl (.context (a.phase k).2 f₁.step pl.maskedKey y' tl), v)]) (v := v) (v₀ := (a.phase k).1) (prev := (a.phase k).2)
    (Y := y' :: Y) (M := { a.memory with phases := update a.memory.phases (k + 1) (some _) }) hG sd h hi hl hr ok po (fun _ u => by cases List.mem_singleton.1 u; rfl) (r₅ rfl) rfl
    ?_ (fun _ => R₁) ⟨?_, ?_, fun n => ?_⟩ (fun _ => by simp only [truly, ep]) rfl po.held (update_self ..) (fun n d => by simp [d]) (fun _ u => u) r₆ ne (.tail _ o)
    (.next _ _ _ _ (sm.grow (List.subset_cons_self ..)) (.head _)) nx (fun z Y' e => ?_) nofun fun _ => ⟨r₃, rfl, q₀, r₁, B₀.len⟩
  · refine L₁.trans ?_
    erw [att]
    have : i = q₀.party := pa.symm
    subst this
    rfl
  · simp only [sentOn]; rw [sh.1]
  · exact sh.2.1.late ⟨lk.1, by rw [lk.2], rfl, lk.4, rfl, congrArg (· + 1) lk.6⟩
  · by_cases d : n = k
    · simp [sentOn, d]
    · simp only [sentOn, update_of_ne d]; exact sh.2.2 n
  · cases e
    refine ⟨by simp only [Both.toldAt, qu, Option.elim_some, mk]; exact .head _, sp, fun b₀ u => ?_⟩
    cases qu.symm.trans u
    refine ⟨?_, c⟩
    rw [← ey]; funext n; simp only [cut]; split_ifs <;> rfl
end MoulinHelped.Sealed.OnBytes.Core
