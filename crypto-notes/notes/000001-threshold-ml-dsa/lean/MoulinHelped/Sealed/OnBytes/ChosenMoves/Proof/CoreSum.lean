import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreFast
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreBrief
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreJoinStart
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
open MoulinHelped.Sealed.OnBytes.Core (sentOn stage_accept stage_release stage_open size_later quick_verdict gap_own Hears deaf afterSum sum_eq)
open MoulinHelped.Sealed.OnBytes.Core.Both (endedOn)
variable {w : Both W} {m run p k : ℕ} {i : Party G} {a a' : Seat G} {H : Path G} {b q q₀ : Phase G} {spent : ℕ → Prop} {ts : List ℕ} {msg : Bytes} {Y : List Vals} {y : Vals}
  {v v₀ th : Dig} {o : Origin G}
namespace Both
/-- A signer speaks on one context for given sums. -/
theorem Inv.one_context (h : w.Inv m) (A : w.s.seen.Apart) (bg : w.Began i true v₀ o th H b ts msg) {u u' Y} (a : Summed w.s.seen v₀ u Y) (a' : Summed w.s.seen v₀ u' Y)
    (c : (w.B.spoke.lookup (u, i)).isSome) (c' : (w.B.spoke.lookup (u', i)).isSome) : u = u' := by
  induction Y generalizing u u' with
  | nil => rw [a.nil, a'.nil]
  | cons y Y ih =>
    have one {u} (a : Summed w.s.seen v₀ u (y :: Y)) (c : (w.B.spoke.lookup (u, i)).isSome) : ∃ q z, w.Q b ts msg (y :: Y) = some q ∧ Summed w.s.seen v₀ z Y ∧
        (w.B.spoke.lookup (z, i)).isSome ∧ (.inl (.context z (stepOf q) (maskedOf b) y (w.toldAt o.t b ts msg Y q y)), u) ∈ w.s.seen := by
      obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 c
      obtain ⟨_, _, _, _, _, _, _, _, q, bg₁, -, sm₁, q₁, -, -, -, -, -, -, -, -, bf, -⟩ := h.pads.record u i f ef
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -, -, e₉⟩ := agree A h.static.seen bg a bg₁ sm₁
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
theorem Inv.verdict (h : w.Inv m) (A : w.s.seen.Apart) (bg : w.Began i true v₀ o th H b ts msg) (sm : Summed w.s.seen v₀ v Y) (q₁ : w.Q b ts msg Y = some q₀)
    (len : Y.length = 2) (q₂ : w.Q b ts msg (y :: Y) = some q) (sp : (w.B.spoke.lookup (v, i)).isSome) (z t n) :
    let ok := w.s.Closed v o.t.signers ∧ ∀ c, Owns o.t.signers (sizeOf o.t ts (stepOf q₀)) i c → (y c).2 + (((w.first v i).1 + w.s.owed v o.t.signers i : Vals) c).2 = 0
    does w.g true true true true i (.old o.ring (.verdict v o.t.signers (sizeOf o.t ts (stepOf q₀)) (bodyAt q₀) y)) w.s = (decide ok, w.s.lay i o.ring v o.t.signers) ∧
      rights w.g (w.B.mock i t n (.old o.ring (.verdict v o.t.signers (sizeOf o.t ts (stepOf q₀)) z y))) w.σ = .pure (decide ok, w.σ) := by
  intro ok
  have hi := bg.signer
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 sp
  obtain ⟨v₁, o₁, th₁, H₁, a₁, ts₁, m₁, Y₁, b₁, bg₁, op, sm₁, q₃, r₁, -, r₃, ⟨r₄, -⟩, -, r₇, -, -, bf, -⟩ := h.pads.record v i f ef
  obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -, -, e₉⟩ := agree A h.static.seen bg sm bg₁ sm₁
  obtain ⟨rfl, rfl, rfl⟩ := e₉ rfl
  cases q₁.symm.trans q₃
  obtain ⟨f₀, k₀, B₀⟩ := quick_brief q₁
  have ne := (h.phases.opened _ _ _ _ _ _ _ _ _ bg op).2.1
  have own : ownOf q₀ = true := by
    have := B₀.stage; rw [len] at this
    simp only [ownOf, stepOf, B₀.head, Option.elim_some]
    exact stage_accept.2 this
  have sv := h.serves A bg sm q₁ ne fun y Y' e => ⟨_, _, _, (bf y Y' e).1⟩
  rw [own] at sv
  refine ⟨(does_verdict ..).trans ((if_neg fun u => u.2.elim (· ⟨sv, (h.pads.spoke _).2 sp⟩) (· (Both.At.unmoved bg.1 bg.2.2.1))).trans (Prod.ext (decide_eq_decide.2 ?_) rfl)), ?_⟩
  · rw [pad_laid bg.1.1 (Both.At.unmoved bg.1 bg.2.2.1) fun j mj => h.lay_lookup A bg.1 bg.2.2.1 (.inr ⟨_, _, _, _, bg.seen, sm⟩) mj, if_pos rfl]
    simp only [true_and, not_not, ok, r₁]; rfl
  by_cases cl : w.s.Closed v o₁.t.signers
  swap
  · have : w.B.gap.lookup v = none := Option.not_isSome_iff_eq_none.1 fun u => by
      obtain ⟨j, f', e', cl'⟩ := (h.pads.gap v).1 u
      obtain ⟨_, _, _, _, _, _, _, _, _, bg₂, -, sm₂, -, -, -, -, ⟨r₄', -⟩, -⟩ := h.pads.record v j f' e'
      obtain ⟨-, -, -, -, -, -, e₇, -⟩ := agree A h.static.seen bg sm bg₂ sm₂
      exact cl (e₇ ▸ r₄' ▸ cl')
    simp only [Books.mock, this, ok, cl, false_and, decide_false]; exact rights_pure ..
  obtain ⟨d, ed⟩ := Option.isSome_iff_exists.1 ((h.pads.gap v).2 ⟨i, f, ef, r₄ ▸ cl⟩)
  obtain ⟨n', en⟩ := Option.isSome_iff_exists.1 (show (w.B.phases.lookup (v₁, i)).isSome from by have := h.pads.closed v i f ef (r₄ ▸ cl); rwa [r₇] at this)
  obtain ⟨-, g, o₂, th₂, H₂, a₂, ts₂, m₂, root, bg₂, -, -, Q⟩ := h.phases.begun v₁ i n' en
  obtain ⟨-, -, rfl, rfl, rfl, rfl, -, -, e₉⟩ := agree A h.static.seen bg .first bg₂ .first
  obtain ⟨rfl, rfl, rfl⟩ := e₉ rfl
  obtain ⟨⟨u, b', s₁, s₂, s₃, s₄, s₅, s₆⟩, Q₂, Q₃⟩ := Q
  have same {u u' Y} (a : Summed w.s.seen v₁ u Y) (a' : Summed w.s.seen v₁ u' Y) (c : w.s.Closed u o₂.t.signers) (c' : w.s.Closed u' o₂.t.signers) : u = u' :=
    h.one_context A bg a a' ((h.pads.spoke _).1 (c i hi)) ((h.pads.spoke _).1 (c' i hi))
  have owed : w.s.owed v o₂.t.signers i = ∑ j ∈ (o₂.t.signers \ G.corrupt).erase i, ((w.first v j).1 - (w.first v j).2) := sum_congr rfl fun j hj => by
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
    refine (game_test wt fun k u => by cases (Option.mem_def.1 hk).symm.trans u; exact e').trans (congrArg (fun b => PMF.pure (b, w.σ)) ?_)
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
    obtain ⟨_, _, _, _, _, _, _, _, b₄, bg₄, -, sm₄, q₄, -, -, -, -, -, -, -, -, bf₄, -⟩ := h.pads.record u i f₄ e₄
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -, -, e₉⟩ := agree A h.static.seen bg s₁ bg₄ sm₄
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
    refine (rights_pure ..).trans (congrArg (fun b => PMF.pure (b, w.σ)) (decide_eq_decide.2 ⟨fun u => ⟨cl, fun c o => (u c o).symm ▸ g₅ c o⟩, fun u c o => ?_⟩))
    exact add_right_cancel ((u.2 c o).trans (g₅ c o).symm)
theorem ends (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (hl : (w.S.desk i).procs p = some a) (hr : (w.B.desk i).procs p = some a') (ok : w.ProcOk i a a')
    (po : w.Poised i a o H b spent) {q' z wd ln} (e : a.proc.memory.phases (k + 1) = some q₀) (lk : Like q₀ q') (wd₀ : wd = .nothing ∨ wd = .summed 0)
    (op : (.inl (.opening a.proc.th true ts msg), (a.proc.phase k).1) ∈ w.s.seen) (sm : Summed w.s.seen (a.proc.phase k).1 (a.proc.phase k).2 Y)
    (qu : w.Q b ts msg Y = some q₀) (sp : (w.B.spoke.lookup ((a.proc.phase k).2, i)).isSome)
    (hln : ∀ y ∈ ln, y ∈ w.s.lanes ∨ ∃ j, j ≠ i ∧ y = ((y.1.1, pairOf i j), o.ring j) ∧ w.Context y.1.1 o a.proc.th)
    (L : lefts w.g i (a.take i W (w.S.desk i).armed (.layer (.sum k z))) w.s = (some (wd, { a with proc := endedOn a.proc k q₀ y }, none), { w.s with lanes := ln }))
    (R : rights w.g (((w.B.mended i a').take i W (w.S.desk i).armed (.layer (.sum k z))).via (mockFor w.B i (w.B.mended i a') (.layer (.sum k z)))) w.σ =
      .pure (some (wd, { w.B.mended i a' with proc := endedOn (w.B.mended i a').proc k q' y }, none), w.σ)) : w.Steps' i run (.inr (.give p (.layer (.sum k z)))) m := by
  have shm := ok.1.mended (i := i) w.B
  let c : Seat G := { a with proc := endedOn a.proc k q₀ y }
  let c' : Seat G := { w.B.mended i a' with proc := endedOn (w.B.mended i a').proc k q' y }
  have sh : Shadow c c' := ⟨shm.1, shm.2.1, by simp only [c, c', endedOn]; rw [shm.2.2.1], shm.2.2.2.1.late ⟨lk.1, by rw [lk.2], rfl, lk.4, lk.5, lk.6⟩, shm.2.2.2.2⟩
  have dc : c.proc.depth ≠ 0 := by simp [c, Proc.depth, endedOn, po.begun]
  have st : stamp a c = some (a.proc.t, a.proc.rid, a.proc.age) := if_neg dc
  have agc : aged a c = { c with proc.age := a.proc.age + 1 } := by rw [aged, if_neg dc]
  have agc' : aged (w.B.mended i a') c' = { c' with proc.age := a.proc.age + 1 } := by rw [aged, if_neg (sh.public.1 ▸ dc), shm.2.2.1]
  obtain ⟨f₀, k₀, B₀⟩ := quick_brief qu
  obtain ⟨u, -⟩ | ⟨q₁, g, ts', m', r₁, r₂, r₃, r₄, r₅, r₆, r₇, -⟩ := po.phases k
  · cases e.symm.trans u
  refine (steps_shell h hl hr L fun Ap bu cp => ⟨wd, c', none, w.B, w.d, w.z, w.u, w.used, w.fedX, w.opened, w.fedY, w.told, R,
    by rw [st, stamp, if_neg (sh.public.1 ▸ dc), sh.2.2.1, shm.2.2.1]; rfl, ⟨rfl, rfl⟩, fun d l => ?_, ?_⟩).all
  · rcases wd₀ with rfl | rfl
    · exact acts_pure ..
    · rw [agc']; simp only [truly, summing, c', endedOn, update_self]; exact acts_pure ..
  have A : w.s.seen.Apart := Ap.1
  cases A.eq op r₂
  let ev : Event (layered W) := .step i run (.inr (.give p (.layer (.sum k z)))) (spoke' i wd a c none) []
  let w₁ := w.grown i p (hashed w.s []) ev
  obtain ⟨V, hW⟩ : _ ∧ w₁.Inv m := (h.mono (Nat.le_succ m)).grow_hashed (p := p) (new := []) A ⟨nofun, nofun⟩ nofun rfl
  let w₂ := w₁.laid w₁.s.uses w₁.s.named ln
  have h₂ : w₂.Inv m := hW.lay (List.Subset.refl _) (fun _ => .inl) (fun _ _ => .inl) fun y u => (hln y u).imp_right fun ⟨j, n, e, c⟩ =>
    ⟨i, j, o, _, H, po.at'.ext V, po.bt, n, e, c⟩
  have J := seat_after (new := []) (w' := w₂) (c := { c with proc.age := a.proc.age + 1 }) (c' := { c' with proc.age := a.proc.age + 1 })
    (k := k) (spent' := spent) (h.mono (Nat.le_succ m)) hi hl ok po st V (v := (a.proc.phase k).2) (v₀ := (a.proc.phase k).1)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ u => u, fun _ _ _ _ _ _ _ _ _ u => u, fun _ _ _ u => ⟨u, rfl⟩, fun _ _ u => ⟨u, rfl⟩, sp, r₃⟩
    h₂ rfl ⟨sh.1, sh.2.1, by rw [sh.2.2.1], sh.2.2.2⟩ rfl po.held (fun _ u => u) (fun n d => ⟨by simp [c, endedOn, d], rfl, rfl⟩)
    (fun n d u e => d (r₇ n u e)) (.inr ⟨_, true, ts, msg, update_self .., op, r₃, r₄, r₅, r₆, fun k' u e => by_contra fun d => d (r₇ k' (by simpa [c, endedOn, d] using u) e),
      .inl ⟨rfl, B₀.party.trans po.loaded.1⟩⟩) (fun q₂ u => by cases e.symm.trans u; exact ⟨rfl, _, update_self .., le_rfl⟩) (fun f ts' m' th' u => ?_) fun v₁ Y₁ th' ts' m' u s => ?_
  · rw [agc, agc']
    simp only [Both.seated, w₂, w₁, Both.grown, Both.ext, update_self, update_idem, h.static.log] at J ⊢
    exact J
  · obtain ⟨e₁, -⟩ := Summed.sole A op u sm .first
    cases A.eq op (e₁ ▸ u); exact ⟨rfl, r₆⟩
  · obtain ⟨rfl, rfl⟩ := Summed.sole A op u sm s
    exact ⟨k, rfl, _, update_self .., by rw [B₀.len]; omega⟩
end Both
theorem rights_under {g : Fix G} {p : Deeds G α} {a σ σ'} {γ : Type} (F : β → γ) (f : α → Deeds G β) (h : rights g p σ = .pure (a, σ')) :
    rights g (F <$> (p >>= f)) σ = rights g (F <$> f a) σ' := by rw [_root_.map_bind]; exact rights_then _ h
theorem deaf' {armed} (n : ¬ (isBatch a.proc.t ∧ Hears a.proc k)) : a.take i W armed (.layer (.sum k y)) = pure none := by
  by_cases c₀ : isBatch a.proc.t
  swap; · exact if_neg fun u => c₀ (isBatch_iff.trans u)
  rw [take_layer a c₀, deaf fun u => n ⟨c₀, u⟩]; rfl
theorem step_sum (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (k y) : w.Steps' i run (.inr (.give p (.layer (.sum k y)))) m := by
  by_cases go : ∃ a ∈ (w.S.desk i).procs p, isBatch a.proc.t ∧ Hears a.proc k
  swap
  · refine (Both.steps_none h (Nat.le_succ m) hi fun a a' hl _ ok => ⟨[], ?_, ⟨nofun, nofun⟩, nofun, fun _ => ?_⟩).all
    · rw [deaf' fun u => go ⟨a, hl, u⟩]; rfl
    · intro a''
      have sh := ok.1.mended (i := i) w.B
      rw [deaf' fun u => go ⟨a, hl, by rw [sh.2.2.1] at u; exact u.1, sh.2.2.hears u.2⟩]; exact rights_pure ..
  obtain ⟨a, hl, bt, lv, qk, pl₀, q₀, e, wt, -⟩ := go
  obtain ⟨n, -⟩ | ⟨_, a', n, hr, ok⟩ := h.procs i hi p <;> cases (Option.mem_def.1 hl).symm.trans n
  obtain ⟨o, H, b, spent, po⟩ := ok.poised lv (by
    obtain ⟨_, hp⟩ := Option.isSome_iff_exists.1 pl₀
    simp only [pool, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
    obtain ⟨_, e, _, u, -⟩ := hp; simp [e, u])
  obtain ⟨u, -⟩ | ⟨q₁, g, ts, msg, r₁, op, r₃, r₄, r₅, r₆, r₇, r₈⟩ := po.phases k
  · cases (Option.mem_def.1 e).symm.trans u
  cases (Option.mem_def.1 e).symm.trans r₁
  obtain rfl : g = true := r₄.symm.trans qk
  obtain ⟨u, -⟩ | ⟨-, Y, qu, qm, sm, sp⟩ | ⟨u, -⟩ := r₈
  · rw [u] at wt; cases wt
  swap; · exact (u rfl).elim
  obtain ⟨t, x, κ, sr, su, pt⟩ := o
  obtain ⟨rfl, -, rfl⟩ : a.proc.t = t ∧ _ ∧ a.ring = κ := po.follows
  set o : Origin G := ⟨a.proc.t, x, a.ring, sr, su, pt⟩
  have ld := po.loaded
  obtain ⟨pl, res⟩ := ld.2.2.2.2.2
  have sh := ok.1.mended (i := i) w.B
  have eo := po.follows.1
  have er := po.follows.2.2
  obtain ⟨b', eb', lk₀, pc', pc⟩ := OnBytes.Core.Both.pool_shade (pl := { pl with image := fun n => if spent n then none else pl.image n }) sh.2.2.2.1 po.held (by simp [spend, res])
  obtain ⟨f₀, k₀, B₀⟩ := quick_brief qu
  have bg : w.Began i true (a.proc.phase k).1 o a.proc.th H b ts msg := ⟨po.at', po.passed, po.bt, po.holder, po.known, po.load, po.ready, po.gave, eo ▸ r₅, op⟩
  have ne := (h.phases.opened _ _ _ _ _ _ _ _ _ bg r₃).2.1
  obtain ⟨u, -⟩ | ⟨_, q', u, e', lk⟩ := sh.2.2.2.1.2 (k + 1) <;> cases r₁.symm.trans u
  obtain ⟨m', qm'⟩ := Option.isSome_iff_exists.1 ((sh.2.2.2.2 k).trans qk)
  obtain ⟨y₀, hd'⟩ : ∃ y₀, q'.log.head? = some (f₀, y₀) := by
    have := lk.head; rw [B₀.head] at this
    obtain ⟨⟨f₁, y₁⟩, e₁, e₂⟩ := Option.map_eq_some_iff.1 this
    cases e₂; exact ⟨_, e₁⟩
  have st : stepOf q₀ = f₀.step := by simp only [stepOf, B₀.head, Option.elim_some]
  generalize ey : cut (sizeOf o.t ts (stepOf q₀)) y = y'
  have take (c : Proc G) (l) (e₁ : c.live = a.proc.live) : c.take i (formOf W) l (w.S.desk i).armed (.sum k y) = c.sum i (formOf W) k y := by
    unfold Proc.take; rw [e₁, if_neg (not_not.2 lv)]
  have et : (w.B.mended i a').proc.t = a.proc.t := by rw [sh.2.2.1]
  have ep : (w.B.mended i a').proc.phase = a.proc.phase := by rw [sh.2.2.1]
  have L := take_layer (W := W) (i := i) a bt (w.S.desk i).armed (.sum k y)
  have R := take_layer (W := W) (i := i) (w.B.mended i a') (et ▸ bt) (w.S.desk i).armed (.sum k y)
  rw [take _ _ rfl, sum_eq r₁ qm pc B₀.wait B₀.head, B₀.attempts ne, ← st, eo, ey, er] at L
  rw [take _ _ (by rw [sh.2.2.1]), sum_eq e' qm' pc' (lk.wait.trans B₀.wait) hd', OnBytes.Core.Both.att_like lk, B₀.attempts ne, ← st, et, ep, eo, ey, sh.1, er] at R
  have L₁ := congrArg (lefts w.g i · w.s) L
  have R₁ := congrArg (fun c => rights w.g (Prog.via (mockFor w.B i (w.B.mended i a') (.layer (.sum k y))) c) w.σ) R
  simp only [lefts, runs_map, old_bind, runs_bind, lefts_asked (Sessions.still_asked _)] at L₁
  rw [Hop.via_map, old_bind, Common.via_bind, rights_under _ _ (rights_asked (Sessions.still_asked _) ..)] at R₁
  have nx : w.Q b ts msg (y' :: Y) = match Hop.eval (ora w.g) (Sessions.asked (k₀ { sum := y' } 0)) with
      | .send f k' => some { q₀ with transcript := ⟨q₀.transcript.task, { sum := y' } :: q₀.transcript.past⟩, wait := some k', log := (f, {}) :: q₀.log }
      | _ => none := by
    have qu' : quickAt (ora w.g) b ts msg Y = some q₀ := qu
    simp only [Both.Q, quickAt, qu', Option.bind_some, B₀.wait]; rfl
  have fin {wd} {z : Steps G (Option (Word G × Proc G))} {F : Option (Word G × Proc G) → Result G} (e : z = pure wd) :
      rights w.g (F <$> Prog.via (mockFor w.B i (w.B.mended i a') (.layer (.sum k y))) (old o.ring z)) w.σ = .pure (F wd, w.σ) := by
    subst e; exact rights_pure ..
  generalize Hop.eval (ora w.g) (Sessions.asked (k₀ { sum := y' } 0)) = c at L₁ R₁ nx
  rcases c with _ | _ | ⟨f, next⟩ | _
  · exact Both.ends (y := y') h hi hl hr ok po r₁ lk (.inl rfl) op sm qu sp (fun _ => .inl) L₁ (R₁.trans ((fin rfl).trans (by rw [← er, ← sh.1]; rfl)))
  · exact Both.ends (y := y') h hi hl hr ok po r₁ lk (.inl rfl) op sm qu sp (fun _ => .inl) L₁ (R₁.trans ((fin rfl).trans (by rw [← er, ← sh.1]; rfl)))
  swap; · exact Both.ends (y := y') h hi hl hr ok po r₁ lk (.inl rfl) op sm qu sp (fun _ => .inl) L₁ (R₁.trans ((fin rfl).trans (by rw [← er, ← sh.1]; rfl)))
  dsimp only at nx
  obtain ⟨f₁, k₁, B₁⟩ := quick_brief nx
  obtain rfl : f₁ = f := (Prod.mk.inj (Option.some.inj (B₁.head.symm.trans rfl))).1
  let OK := f₁.step matches .release _ → w.s.Closed (a.proc.phase k).2 o.t.signers ∧ ∀ c, Owns o.t.signers (sizeOf o.t ts (stepOf q₀)) i c →
    (y' c).2 + (((w.first (a.proc.phase k).2 i).1 + w.s.owed (a.proc.phase k).2 o.t.signers i : Vals) c).2 = 0
  refine fun A => (?_ : w.Steps' i run _ m) A
  have A₀ : w.s.seen.Apart := (apart_runs _ _ _ A).1
  obtain ⟨ln, hln, V⟩ : ∃ ln, (∀ y ∈ ln, y ∈ w.s.lanes ∨ ∃ j, j ≠ i ∧ y = ((y.1.1, pairOf i j), o.ring j) ∧ w.Context y.1.1 o a.proc.th) ∧
      runs w.g true true true true i (old o.ring (OnBytes.Core.tested f₁ (a.proc.phase k).2 o.t.signers (sizeOf o.t ts (stepOf q₀)) (bodyAt q₀) y')) w.s =
        (decide OK, { w.s with lanes := ln }) ∧
      rights w.g (Prog.via (mockFor w.B i (w.B.mended i a') (.layer (.sum k y))) (old o.ring (OnBytes.Core.tested f₁ (a.proc.phase k).2 o.t.signers (sizeOf o.t ts (stepOf q₀)) m' y'))) w.σ =
        .pure (decide OK, w.σ) := by
    unfold OnBytes.Core.tested
    split_ifs with c
    · have := h.verdict A₀ bg sm qu (by have := B₁.stage; rw [stage_release.1 c, List.length_cons] at this; omega) nx sp m' (.keygen 0, []) 0
      rw [show decide OK = _ from decide_eq_decide.2 ⟨fun u => u c, fun u _ => u⟩]
      refine ⟨_, fun y u => (List.mem_append.1 u).imp_right fun u => ?_, (runs_wish ..).trans this.1, (congrArg (rights w.g · _) (bind_pure _)).trans this.2⟩
      obtain ⟨j, mj, rfl⟩ := List.mem_map.1 u
      exact ⟨j, (OnBytes.Core.mem_others.1 mj).2, rfl, .inr ⟨_, _, _, _, op, sm⟩⟩
    · rw [show decide OK = true from decide_eq_true fun u => (c u).elim]; exact ⟨_, fun _ => .inl, rfl, rights_pure ..⟩
  rw [afterSum, old_bind, runs_bind, V.1] at L₁
  rw [afterSum, old_bind, Common.via_bind, rights_under _ _ V.2] at R₁
  by_cases c : OK
  swap
  · simp only [c, decide_false, Bool.false_eq_true, not_false_eq_true, if_true] at L₁ R₁
    exact Both.ends (y := y') h hi hl hr ok po r₁ lk (.inr rfl) op sm qu sp hln L₁ (R₁.trans ((fin rfl).trans (by rw [← er, ← sh.1]; rfl)))
  simp only [c, decide_true, not_true, if_false] at L₁ R₁
  let tl := toldOf (formOf W) o.t ts (sizeOf o.t ts (stepOf q₀)) f₁.step pl.maskedKey y'
  let v := base w.g (.hash (.context (a.proc.phase k).2 tl))
  rw [old_bind, runs_bind, old_want, runs_wish, does_hash, lefts_padded] at L₁
  rw [old_bind, Common.via_bind, rights_under (a := v) _ _ ((rights_then (f := pure) (rights_cell ..)).trans (rights_pure ..)),
    rights_map _ (rights_padded ..)] at R₁
  have att := B₁.attempts ne
  have pa : q₀.party = i := B₀.party.trans ld.1
  have mk : maskedOf b = pl.maskedKey := by simp only [OnBytes.Core.maskedOf, res, Option.join_some, Option.elim_some]
  refine Both.talks (k := k) (spent' := spent) (new := [(.inl (.context (a.proc.phase k).2 f₁.step pl.maskedKey y' tl), v)]) (v := v) (v₀ := (a.proc.phase k).1)
    (prev := (a.proc.phase k).2) (Y := y' :: Y) (M := { a.proc.memory with phases := update a.proc.memory.phases (k + 1) (some _) }) hG sd h hi hl hr ok po
    ⟨fun _ u => by cases List.mem_singleton.1 u; rfl, nofun⟩ (fun _ _ u => by cases List.mem_singleton.1 u) (eo ▸ r₅ rfl) hln rfl
    ?_ (fun _ => R₁) ⟨er.symm, sh.2.1, ?_, ?_, fun n => ?_⟩ (fun _ => by simp only [truly, ep]) rfl po.held (update_self ..) (fun n d => by simp [d]) (fun _ u => u) r₆ ne
    (.tail _ op) (.next _ _ _ _ (sm.mono (List.subset_cons_self ..)) (.head _)) nx (fun z Y' e => ?_) nofun fun _ => ⟨r₃, rfl, q₀, r₁, B₀.len⟩
  · refine L₁.trans ?_
    erw [att]
    have : i = q₀.party := pa.symm
    subst this
    rfl
  · simp only [sentOn]; rw [sh.2.2.1]
  · exact sh.2.2.2.1.late ⟨lk.1, by rw [lk.2], rfl, lk.4, rfl, congrArg (· + 1) lk.6⟩
  · by_cases d : n = k
    · simp [sentOn, d]
    · simp only [sentOn, update_of_ne d]; exact sh.2.2.2.2 n
  · cases e
    refine ⟨by simp only [Both.toldAt, qu, Option.elim_some, mk]; exact .head _, sp, fun b₀ u => ?_⟩
    cases qu.symm.trans u
    refine ⟨?_, c⟩
    rw [← ey]; funext n; simp only [cut]; split_ifs <;> rfl
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
