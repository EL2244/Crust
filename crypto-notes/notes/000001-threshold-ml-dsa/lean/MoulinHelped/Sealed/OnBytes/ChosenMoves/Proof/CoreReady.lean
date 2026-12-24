import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreFeedA
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreFrame
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf echoAt quickAt stepOf bodyAt Same)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {w : Both W} {m : ℕ} {i j : Party G} {o : Origin G} {v : Dig} {r : Broadcast G} {H : Path G} {f : Formed G} {E : Party G → Prop}

open MoulinHelped.Sealed.OnBytes.Core (lookup_mem lookup_at lookup_ne lockAt Heard')
namespace Both
theorem Half.gave_at (h : w.Half m v i E) {g u} (a : w.At j o u H) (q : w.B.Gave .view u g) :
    ∃ o' H', w.At g o' u H' ∧ o'.x.rid = o.x.rid ∧ H'.length = H.length := by
  obtain ⟨f, q⟩ := Option.isSome_iff_exists.1 q
  obtain ⟨o₀, r, H₀, a₀, -⟩ := h.view u g f q
  obtain ⟨-, e₂, -, -, e₄, -⟩ := a₀.across h.apart.1 a
  exact ⟨o₀, _, a₀, e₂, e₄⟩
/-- The relation is the case in which no message opens. -/
theorem Inv.half (h : w.Inv m) (A : w.s.Good) : w.Half m v i fun _ => False := by
  obtain ⟨st, nm, so, sl, rc, tg, ph, rn, pd, pr⟩ := id h
  refine ⟨st, nm, so, tg, ph, pd, A, fun pads hp => { sl with pads := hp }, h.out, sl.gave, fun v' j f u => ?_, rc.fail, rc.line, rc.failed, fun rid j p u => ?_,
    rn.dealt, rn.roots, rn.sids, rn.once, pr⟩
  · obtain ⟨o', r', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈⟩ := rc.view v' j f u
    exact ⟨o', r', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, fun _ => q₆, q₇, fun n => by rwa [if_neg n] at q₈, fun y _ => by rwa [if_pos y] at q₈,
      fun _ _ e => e.elim⟩
  · obtain ⟨o', root, v', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇⟩ := rn.base rid j p u
    exact ⟨o', root, v', H', p₁, p₂, p₃, p₄, p₅, p₆, fun nf => let ⟨q₁, q₂, q₃, q₄, q₅⟩ := p₇ nf; ⟨q₁, q₂, q₃, fun v₂ o₂ H₂ _ => q₄ v₂ o₂ H₂, q₅⟩⟩
theorem Half.inv (h : w.Half m v i fun _ => False) (sl : w.Seals) (new : ¬ w.B.Gave .view v i) : w.Inv m := by
  refine ⟨h.static, h.names, h.stores, sl, ⟨fun v' j f u => ?_, h.fail, h.line, h.failed⟩, h.tags, h.phases, ⟨fun rid j p u => ?_, h.dealt, h.roots, h.sids, h.once⟩,
    h.pads, h.procs⟩
  · obtain ⟨o', r', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉, -⟩ := h.view v' j f u
    refine ⟨o', r', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, q₆ fun e => new (by cases e; rw [Books.Gave, u]; rfl), q₇, ?_⟩
    split_ifs with op
    exacts [q₉ op fun e => e.2, q₈ op]
  · obtain ⟨o', root, v', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇⟩ := h.base rid j p u
    exact ⟨o', root, v', H', p₁, p₂, p₃, p₄, p₅, p₆, fun nf => let ⟨q₁, q₂, q₃, q₄, q₅⟩ := p₇ nf; ⟨q₁, q₂, q₃, fun v₂ o₂ H₂ => q₄ v₂ o₂ H₂ fun e => e.2, q₅⟩⟩
/-- The state after a load has taken its last reply. -/
abbrev rebased (w : Both W) (base : List ((Dig × Party G) × Base G)) (d : Dict G) (z : GameState G) : Both W :=
  w.fed' w.B.said w.B.made w.B.dealt base (d, z, w.u, w.used)
/-- The attempts that phases on the hash th have spent in the game. -/
def SpentAt (w : Both W) (th : Dig) (j : Party G) (τ : ℕ) : Prop := ∃ f v₀ ts m, w.Begun v₀ j ∧ (.inl (.opening th f ts m), v₀) ∈ w.s.seen ∧ τ ∈ ts
/-- The load of j takes its last reply, if it has not yet. -/
theorem Half.readies (hG : G.Ok) (sd : Sound w.g) (h : w.Half m v i E) {th e} (a : w.At j o th (e :: H)) (ps : w.Passed j o (e :: H)) (kn : w.Known o)
    (bt : isBatch o.t) (rd : ready (w.A o (e :: H)).2) (all : ∀ k ∈ o.t.signers \ G.corrupt, w.B.Gave .view th k)
    (good : ∃ g ∈ o.t.signers \ G.corrupt, w.Line g o.x.rid) (hE : E j → v = th) : ∃ base d z p c root,
    (∀ (a' : Proc G) (B : Books W), a'.rid = o.x.rid → a'.past.headD {} = e.1 → B.base = w.B.base →
      acts w.g (readying j a') B w.σ = .pure ((some (c, p.term), { B with base := base }), d, z, w.u, w.used)) ∧
    base.lookup (o.x.rid, j) = some p ∧ p.ready ∧ p.load = some c ∧ (∀ k, k ≠ (o.x.rid, j) → base.lookup k = w.B.base.lookup k) ∧
    w.B.roots.lookup o.x.rid = some (o.t, root) ∧ w.B.failed.lookup (o.x.rid, j) = none ∧
    Mirror z (firstOf root o.x.rid) o.t (lined w.g w.K o) (w.SpentAt th j) p (w.A o (e :: H)).2 ∧
    (∀ o' v' H', w.At j o' v' H' → o'.x.rid = o.x.rid → w.Open j o' v' H' → ∀ r th', ready (w.A o' ((r, 0, th') :: H')).2 → w.Sent o' H' → o = o' ∧ H = H') ∧
    Moved none (some c) w.z z ∧ z.2.attemptsSpent = w.z.2.attemptsSpent ∧ (w.rebased base d z).Half m v i E := by
  have A : w.s.seen.Apart := h.apart.1
  have T := h.static.seen
  obtain ⟨g, hg, ln⟩ := good
  obtain ⟨mj, q, sn, op, -⟩ := ps e H rfl
  obtain ⟨len, nsn, flat, -, -, -, c₀, pool, -, -, -, ec₀, -⟩ := ready_stage a.2.2.1 a.mem sn rd
  have rd₀ : ready (w.A o ((e.1, 0, th) :: H)).2 := by rw [show w.A o ((e.1, 0, th) :: H) = _ from flat th]; exact rd
  have mem {d} : g ∈ tagging o.t d \ G.corrupt := mem_sdiff.2 ⟨tagging_batch bt d ▸ OnBytes.Core.Both.signers_taggers (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩
  have lock₁ : 16 ≤ lockAt o.t := by unfold lockAt; split <;> omega
  have short {o' H'} {u k} (a' : w.At k o' u H') (et : o'.t = o.t) (s : w.Sent o' H') : H'.length + 1 ≤ lockAt o.t + 2 := by
    have := (Core.Sent.stage a'.2.2.1 a'.mem s).2.2.1 (et ▸ bt); rwa [lock, et, if_pos bt] at this
  obtain ⟨og, Hg, ag, eg, lg⟩ := h.gave_at a (all g hg)
  have nf : w.B.failed.lookup (o.x.rid, j) = none := Option.eq_none_iff_forall_ne_some.2 fun κ u => by
    obtain ⟨o₀, a₀, -, r₀, -, wf⟩ := h.failed _ j κ u
    have t₀ : o₀.t = o.t := (a₀.rid A a r₀).1
    obtain ⟨y, u, -⟩ := wf g (mem_sdiff.2 ⟨t₀ ▸ signers_sub (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩)
    obtain ⟨o₂, v₂, H₂, a₂, -, r₂, -, s₂, p₂, -, -, -, -, bd, -⟩ := h.fail _ g y u
    have t₂ : o₂.t = o.t := (a₂.rid A a r₂).1
    have le := bd ln th og Hg (all g hg) ag eg
    have n₁ : ¬ lockAt o.t < H₂.length + 1 := fun c => by
      have := (Core.Sent.stage a₂.2.2.1 a₂.mem s₂).1.2 (by rwa [lock, t₂, if_pos bt]); rw [show (runAt W w.g w.K o₂ H₂).2.phases 0 = none from p₂] at this; cases this
    rw [lg, List.length_cons] at le; omega
  obtain ⟨au, -, list, bu⟩ := a.tail
  generalize before o (e :: H) = u at op au bu
  have ne : H ≠ [] := fun c => by rw [c] at len; simp at len
  have one : ∀ o' v' H', w.At j o' v' H' → o'.x.rid = o.x.rid → w.Open j o' v' H' → ∀ r th', ready (w.A o' ((r, 0, th') :: H')).2 → w.Sent o' H' →
      v' = u := fun o' v' H' a' e' op' r' th' rd' s' => by
    have et : o'.t = o.t := (a'.rid A a e').1
    have l' := (ready_stage a'.2.2.1 a'.mem s' rd').1
    rw [et] at l'
    have g₁ := op.gave ne mem
    have g₂ := op'.gave (fun c => by rw [c] at l'; simp at l') (g := g) (et ▸ mem)
    obtain ⟨o₁, H₁, a₁, e₁, l₁⟩ := h.gave_at au g₁
    obtain ⟨o₂, H₂, a₂, e₂, l₂⟩ := h.gave_at a' g₂
    exact h.line g u o₁ H₁ v' o₂ H₂ (e₁ ▸ ln) g₁ g₂ a₁ a₂ (by rw [e₁, e₂, e']) (by omega)
  have tp : ∀ o' v' H', w.At j o' v' H' → o'.x.rid = o.x.rid → w.Open j o' v' H' → ∀ r th', ready (w.A o' ((r, 0, th') :: H')).2 → w.Sent o' H' →
      o = o' ∧ H = H' := fun o' v' H' a' e' op' r' th' rd' s' => by
    obtain rfl := one o' v' H' a' e' op' r' th' rd' s'
    exact At.same A T au a'
  obtain ⟨p, bp⟩ := Option.isSome_iff_exists.1 ((h.dealt _).1 (kn.1 (everyone_batch bt ▸ a.mem)))
  rw [a.1] at bp
  obtain ⟨o₀, root, v₀, H₀, rt, rn, a₀, e₀, dl, rs, rest⟩ := h.base _ j p bp
  obtain ⟨op₀, s₀, dry₀, mx, br⟩ := rest nf
  have t₀ : o₀.t = o.t := (a₀.rid A a e₀).1
  rw [if_neg (not_not.2 (t₀ ▸ bt))] at br
  have loaded {z spent p} (mi : Mirror z (firstOf root o.x.rid) o.t (lined w.g w.K o) spent p (w.A o (e :: H)).2) : ∃ c, p.load = some c := by
    unfold Mirror OnBytes.Core.Mirror at mi; rw [show (w.A o (e :: H)).2.phases 0 = _ from ec₀] at mi
    exact ⟨_, mi.choose_spec.1⟩
  by_cases rp : p.ready
  · rw [if_pos rp] at br
    obtain ⟨r', list', th', s₁, s₂, s₃, -, mi⟩ := br
    obtain ⟨rfl, rfl⟩ := tp _ _ _ a₀ e₀ op₀ r' th' s₂ s₀
    obtain rfl := one _ _ _ a₀ rfl op₀ r' th' s₂ s₀
    obtain ⟨y, q'⟩ := Option.isSome_iff_exists.1 (s₃ g hg)
    obtain ⟨o₁, r₁, H₁, a₁, -⟩ := h.view th' g y q'
    obtain ⟨au₁, -, _, b₁⟩ := a₁.tail
    rw [(Hashed.view.inj (A.eq b₁ s₁)).1] at au₁
    obtain ⟨-, e₁, -, -, e₄, -⟩ := au₁.across A au
    obtain rfl : th' = th := h.line g th og Hg th' o₁ _ (eg ▸ ln) (all g hg) (s₃ g hg) ag a₁ (e₁.trans eg.symm)
      (by rw [lg, List.length_cons, List.length_cons, e₄])
    have er : e.1 = _ := (Hashed.view.inj (A.eq bu s₁)).2.1
    rw [← er, show w.A o ((e.1, 0, th') :: H) = _ from flat th'] at mi
    obtain ⟨c, ld⟩ := loaded mi
    refine ⟨w.B.base, w.d, w.z, p, c, root, fun a' B e₁ _ e₃ => ?_, bp, rp, ld, fun _ _ => rfl, rt, nf, mi, tp, .refl, rfl, h⟩
    unfold readying
    refine (acts_then _ (acts_get ..)).trans ?_
    simp only [e₁, e₃, bp, ld, rp, if_true]
    rw [← e₃]; exact acts_pure ..
  rw [if_neg rp] at br
  obtain ⟨sf, rfl⟩ := mx u o H (fun ⟨e₁, e₂⟩ => by
    obtain rfl := e₁.trans (hE e₂)
    have := congrArg List.length (At.same A T au a).2; simp at this) au rfl ne op (wrote_batch bt)
  rw [gist_batch bt, gist_batch bt] at sf
  obtain rfl : H = H₀ := (sf.resolve_right fun u => rp u.1).eq_of_length_le (by have := short a₀ rfl s₀; omega)
  obtain ⟨c, ld⟩ : ∃ c, p.load = some c := by
    have mi := br.2
    obtain ⟨c₁, e₁⟩ := Option.isSome_iff_exists.1 ((Core.Sent.stage a.2.2.1 a.mem sn).1.2 (by rw [lock, if_pos bt]; omega))
    unfold Mirror OnBytes.Core.Mirror at mi; rw [show (w.A o H).2.phases 0 = _ from e₁] at mi
    exact ⟨_, mi.choose_spec.1⟩
  have hd : Heard' w.z (firstOf root o.x.rid) (w.A o H).2 o.x.i e.1 0 := fun y my => by
    have := (gist_batch (H := H) bt ▸ h.heard a ps (fun kb => (kb bt).elim) nf rt :) y my
    cases (last_load a.2.2.1 a.mem sn rd).1.symm.trans my
    simpa only [Bool.false_eq_true, if_false] using this
  obtain ⟨y, z, mvr, mv, td, e₁, pl, ln', sto, mi⟩ := game_ready (W := W) (u := w.u) (used := w.used) hG h.static.tidy a.seated bt ld br.2 sn rd₀ (q bt) hd
  rw [flat th] at mi
  let p' : Base G := { p with ready := true, term := (bodyOf y).sum }
  have sp : w.SpentAt th j = fun _ => False := funext fun τ => eq_false fun ⟨k, v₁, ts, msg, bg, op₁, _⟩ => by
    obtain ⟨k', o', th', H', b, ts', msg', b₀, -⟩ := opened_of h.phases bg
    obtain ⟨rfl, -⟩ := opening_eq A b₀.hash op₁
    exact br.1 _ _ _ _ _ _ _ _ b₀ bg (by rw [(At.same A T b₀.1 a).1])
  have other {k : Dig × Party G} (n : k ≠ (o.x.rid, j)) : (((o.x.rid, j), p') :: w.B.base).lookup k = w.B.base.lookup k := lookup_ne n
  refine ⟨((o.x.rid, j), p') :: w.B.base, w.d, z, p', c, root, fun a' B e₁ e₂ e₃ => ?_, lookup_at, rfl, ld, fun _ => other, rt, nf, sp ▸ mi, tp, mv, pl.1, ?_⟩
  · unfold readying
    refine (acts_then _ (acts_get ..)).trans ?_
    simp only [e₁, e₂, e₃, bp, ld, rp, Bool.false_eq_true, if_false]
    rw [← e₂] at mvr
    refine (acts_then _ (acts_lift _ mvr)).trans ?_
    unfold setBase
    refine (acts_then _ (acts_modify ..)).trans ((acts_pure ..).trans ?_)
    simp only [e₃, p', ld]
  have wd : w.Fuller v j w.B.said w.B.made w.B.dealt (w.d, z, w.u, w.used) := ⟨fun _ _ u => u, fun _ _ u => .inr u, List.Subset.refl _, fun _ _ u => u, fun _ u => u⟩
  refine Half.change (o := o) (H := []) wd h (fun _ u => u) (fun _ _ u => u) (fun _ _ _ _ u => u) h.static.sown (fun _ u => .inl u) (fun _ u => .inl u) mv nofun
    (fun n u => ⟨p, bp, by cases u; exact ld⟩) pl td sto h.sids (fun rid t root' q => ?_) (fun k n => ⟨other n, rfl⟩) (by rw [lookup_at, dl]; rfl) (fun _ => rfl)
    (fun p₁ n q l => by cases lookup_at.symm.trans q; exact .inl ⟨p, bp, l⟩) (fun _ u => .inl u) (fun o' e' H' a' x₁ x₂ x₃ => ⟨x₁, x₂, fun out ej => ?_⟩) fun p₁ q => ?_
  · have := (h.roots _ _ _ q).2.2.2.2.2
    unfold Tabled at this ⊢; rwa [show (w.d, z, w.u, w.used).2.1.1 = _ from e₁]
  · obtain ⟨u₁, u₂, u₃, -⟩ := x₃ out ej
    refine ⟨u₁, u₂, u₃, fun _ s' => ?_⟩
    obtain rfl := hE ej
    obtain ⟨rfl, eH⟩ := At.same A T a a'
    cases eH
    exact (nsn e s').elim
  cases lookup_at.symm.trans q
  obtain rfl := one _ _ _ a₀ rfl op₀ e.1 th rd₀ s₀
  refine ⟨o, root, v₀, H, rt, rn, a₀, rfl, dl, rs, fun _ => ⟨op₀, s₀, dry₀, fun v' o' H' n a' e' ne op' dry =>
    (mx v' o' H' n a' e' ne op' dry).imp_left fun u => .inl (u.resolve_right fun u => rp u.1), ?_⟩⟩
  rw [if_neg (not_not.2 bt), if_pos rfl]
  exact ⟨e.1, list, th, bu, rd₀, all, fun k v₁ o' th' H' b ts msg bg be er => (br.1 k v₁ o' th' H' b ts msg bg be er).elim,
    by rw [show Both.A _ o ((e.1, 0, th) :: H) = _ from flat th]; exact (sp ▸ mi : Mirror z _ o.t _ (w.SpentAt th j) p' _)⟩
/-- The same between two steps. -/
theorem Inv.ready (hG : G.Ok) (sd : Sound w.g) (h : w.Inv m) (A : w.s.Good) {th e} (a : w.At j o th (e :: H)) (ps : w.Passed j o (e :: H)) (kn : w.Known o)
    (bt : isBatch o.t) (rd : ready (w.A o (e :: H)).2) (all : ∀ k ∈ o.t.signers \ G.corrupt, w.B.Gave .view th k)
    (good : ∃ g ∈ o.t.signers \ G.corrupt, w.Line g o.x.rid) : ∃ base d z p c root,
    (∀ (a' : Proc G) (B : Books W), a'.rid = o.x.rid → a'.past.headD {} = e.1 → B.base = w.B.base →
      acts w.g (readying j a') B w.σ = .pure ((some (c, p.term), { B with base := base }), d, z, w.u, w.used)) ∧
    base.lookup (o.x.rid, j) = some p ∧ p.ready ∧ p.load = some c ∧ (∀ k, k ≠ (o.x.rid, j) → base.lookup k = w.B.base.lookup k) ∧
    w.B.roots.lookup o.x.rid = some (o.t, root) ∧ w.B.failed.lookup (o.x.rid, j) = none ∧
    Mirror z (firstOf root o.x.rid) o.t (lined w.g w.K o) (w.SpentAt th j) p (w.A o (e :: H)).2 ∧
    Moved none (some c) w.z z ∧ z.2.attemptsSpent = w.z.2.attemptsSpent ∧ (w.rebased base d z).Inv m := by
  obtain ⟨base, d, z, p, c, root, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, -, p₉, q₀, q⟩ := (h.half (v := o.x.rid) (i := j) A).readies hG sd a ps kn bt rd all good nofun
  refine ⟨base, d, z, p, c, root, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₀, q.inv { h.seals with } fun u => ?_⟩
  obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 u
  obtain ⟨_, _, _, a', -⟩ := h.records.view _ _ y u
  obtain ⟨_, _, -, r, -⟩ := a.named
  exact a'.ne_rid A.1 r
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
