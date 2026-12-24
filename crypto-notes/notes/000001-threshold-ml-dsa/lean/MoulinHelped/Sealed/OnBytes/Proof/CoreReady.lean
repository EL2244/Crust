import MoulinHelped.Sealed.OnBytes.Proof.CoreFeedAfter
import MoulinHelped.Sealed.OnBytes.Proof.CoreSplit
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i j : Party G} {t : Task G} {x : Sown G} {v : Dig} {r : Broadcast G} {H : Hist G} {f : Formed G} {E : Party G → Prop}
theorem tagAt.across {z : GameState G} {r₁ k y} {a b : Memory G} (h : tagAt z r₁ a k y) (e : scriptOf a = scriptOf b) (e' : (a.phases 0).isSome ↔ (b.phases 0).isSome) :
    tagAt z r₁ b k y := by
  unfold tagAt scriptOf at *
  cases ha : a.phases 0 <;> cases hb : b.phases 0 <;> cases ha' : a.batch <;> cases hb' : b.batch <;> simp_all
namespace Both
theorem Half.all (h : w.Half m v i E) {k u} (a : w.At j t x u H) (f : (w.B.failed.lookup (x.rid, k)).isSome) (hk : k ∉ G.corrupt) :
    (w.B.failed.lookup (x.rid, j)).isSome := by
  obtain ⟨κ, e⟩ := Option.isSome_iff_exists.1 f
  obtain ⟨-, t', n', rec, -, -, mk, wh⟩ := h.failed _ _ _ e
  obtain ⟨n, -, rec', -⟩ := a.2.2.2.named
  cases Heard.Apart.eq h.apart rec rec'
  obtain ⟨f', e'⟩ := Option.isSome_iff_exists.1 (wh k (mem_sdiff.2 ⟨mk, hk⟩))
  obtain ⟨t', x', v', H', a', er, -, -, -, -, -, -, -, -, -, all⟩ := h.fail _ _ _ e'
  obtain ⟨rfl, -⟩ := a'.2.2.2.rid h.apart a.2.2.2 er
  exact all wh j (mem_sdiff.2 ⟨a.2.2.1.2.2.1, a.2.1⟩)
theorem At.admitted (a : w.At j t x v H) : Admits x.i (mine w.S.recs x.i) t := a.1.symm ▸ a.2.2.1
theorem Half.heard (h : w.Half m v i E) {e root v'} (a : w.At j t x v' (e :: H)) (ps : w.Passed j t x v' (e :: H)) (nf : w.B.failed.lookup (x.rid, j) = none)
    (rt : w.B.roots.lookup x.rid = some (t, root)) : Heard' w.z (firstReply root x.rid) (w.A t x H).2 x.i e.1 e.2 := by
  obtain ⟨u, list, tu, ru⟩ := a.2.2.2.tail
  obtain ⟨-, -, sn, p⟩ := ps e H rfl
  intro y my
  obtain ⟨p₁, p₂⟩ := (p u ⟨_, _, ru⟩).2 y my
  rw [a.1]
  refine ⟨p₁, fun k mk hk => ?_⟩
  have md := p₂ k mk hk
  obtain ⟨b, s, eb⟩ := h.tags.said _ _ _ _ md
  rcases h.tags.true _ _ _ s with ⟨t', x', H', a', -, sn', -, tg⟩ | ⟨v₀, t', x', th, H', _, ts, msg, X, bg, -, ld, -⟩
  swap; · exact (Led.ne_tied h.apart bg.seen ld tu).elim
  obtain ⟨rfl, er, -, eH⟩ := a'.2.2.2.across h.apart tu
  have sn' : w.Sent t' x' H' := sn'.resolve_right fun rd => by have := h.tags.echo _ _ _ _ md _ _ _ a'; rw [echoAt, if_pos rd] at this; cases this
  obtain ⟨root', rt', tg⟩ := tg (Option.not_isSome_iff_eq_none.1 fun c => by
    have := h.all a (er ▸ c) hk; rw [nf] at this; cases this) (h.tags.echo _ _ _ _ md _ _ _ a')
  rw [er] at rt' tg
  cases rt.symm.trans rt'
  refine ⟨b, tg.across (script_eq a.admitted a'.admitted eH (.inl sn) (.inl sn')) ?_, eb.symm.trans (back_said ..)⟩
  have len : H'.length = H.length := by simpa using congrArg List.length eH
  rw [(Core.Sent.stage a'.admitted sn').1, (Core.Sent.stage a.admitted sn).1, len]
/-- The state after a load has taken its last reply. -/
abbrev rebased (w : Both D) (base : List ((Dig × Party G) × Base G)) (z : GameState G) : Both D := { w with B := { w.B with base := base }, z := z }
/-- The attempts that phases on the hash th have spent in the game. -/
def SpentAt (w : Both D) (th : Dig) (j : Party G) (τ : ℕ) : Prop := ∃ f v₀ ts m, w.Begun v₀ j ∧ (.inl (.opening th f ts m), v₀) ∈ w.s.seen ∧ τ ∈ ts
/-- The load of j takes its last reply, if it has not yet. -/
theorem Half.readies (hG : G.Ok) (sd : Sound w.g) (h : w.Half m v i E) {th e} (a : w.At j t x th (e :: H)) (ps : w.Passed j t x th (e :: H)) (kn : w.Known t x)
    (rd : ready (w.A t x (e :: H)).2) (all : ∀ k ∈ t.signers \ G.corrupt, w.B.Gave .view th k) (good : ∃ g ∈ t.signers \ G.corrupt, w.Line g x.rid)
    (hE : E j → v = th) : ∃ base z p c root,
    (∀ (a' : Proc G) (B : Books D), a'.rid = x.rid → a'.past.headD {} = e.1 → B.base = w.B.base →
      acts w.g (readying j a') B (w.z, w.u) = .pure ((some (c, p.term), { B with base := base }), z, w.u)) ∧
    base.lookup (x.rid, j) = some p ∧ p.ready ∧ p.load = some c ∧ (∀ k, k ≠ (x.rid, j) → base.lookup k = w.B.base.lookup k) ∧
    w.B.roots.lookup x.rid = some (t, root) ∧ w.B.failed.lookup (x.rid, j) = none ∧
    Mirror z (firstReply root x.rid) t (lined w.g w.K j x.rid) (w.SpentAt th j) p (w.A t x (e :: H)).2 ∧
    (∀ t' x' v' H', w.At j t' x' v' H' → x'.rid = x.rid → w.Open t' v' H' → ∀ r, OnBytes.ready (w.A t' x' ((r, 0) :: H')).2 → w.Sent t' x' H' → x = x' ∧ H = H') ∧
    Moved none (some c) w.z z ∧ z.2.attemptsSpent = w.z.2.attemptsSpent ∧ (w.rebased base z).Half m v i E := by
  have A := h.apart
  obtain ⟨g, hg, ln⟩ := good
  obtain ⟨mj, q, sn, pv⟩ := ps e H rfl
  obtain ⟨len, nsn, flat, -, -, c₀, pool, -, -, -, ec₀, -⟩ := ready_stage a.admits sn rd
  have rd₀ : ready (w.A t x ((e.1, 0) :: H)).2 := by rw [show w.A t x ((e.1, 0) :: H) = _ from flat]; exact rd
  have mem {d} : g ∈ taggers t d \ G.corrupt := mem_sdiff.2 ⟨signers_taggers (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩
  have lock : 16 ≤ lockAt t := by unfold lockAt; split <;> omega
  obtain ⟨xg, Hg, ag, eg, lg⟩ := h.gave_at a (all g hg)
  have nf : w.B.failed.lookup (x.rid, j) = none := Option.eq_none_iff_forall_ne_some.2 fun κ u => by
    obtain ⟨-, t₀, nonces, r₀, -, -, -, wf⟩ := h.failed _ j κ u
    obtain ⟨_, -, r₁, -⟩ := a.2.2.2.named
    obtain rfl : t₀ = t := (Hashed.rid.inj (A.eq r₀ r₁)).1
    obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 (wf g (mem_sdiff.2 ⟨signers_sub (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩))
    obtain ⟨t₁, x₀, v₀, H₀, a₀, e₀, -, s₀, p₀, -, -, -, -, -, bd, -⟩ := h.fail _ g y u
    obtain ⟨rfl, -⟩ := a.2.2.2.rid A a₀.2.2.2 e₀.symm
    have le := bd ln th _ xg Hg (all g hg) ag eg
    have n₁ : ¬ lockAt t₀ < H₀.length + 1 := fun c => by have := (Core.Sent.stage a₀.admits s₀).1.2 c; rw [p₀] at this; cases this
    rw [lg, List.length_cons] at le; omega
  obtain ⟨u, au, bu⟩ := a.tail
  have ne : H ≠ [] := fun c => by rw [c] at len; simp at len
  have wu := (pv u bu).1.resolve_left ne
  have one : ∀ t' x' v' H', w.At j t' x' v' H' → x'.rid = x.rid → w.Open t' v' H' → ∀ r, OnBytes.ready (w.A t' x' ((r, 0) :: H')).2 → w.Sent t' x' H' →
      v' = u := fun t' x' v' H' a' e' o' r' rd' s' => by
    obtain ⟨rfl, -⟩ := a.2.2.2.rid A a'.2.2.2 e'.symm
    have l' := (ready_stage a'.admits s' rd').1
    have w' := o'.resolve_left fun c => by rw [c] at l'; simp at l'
    obtain ⟨x₁, H₁, a₁, e₁, l₁⟩ := h.gave_at au (wu g mem)
    obtain ⟨x₂, H₂, a₂, e₂, l₂⟩ := h.gave_at a' (w' g mem)
    exact h.line g u t x₁ H₁ v' t x₂ H₂ (e₁ ▸ ln) (wu g mem) (w' g mem) a₁ a₂ (by rw [e₁, e₂, e']) (by omega)
  have tp : ∀ t' x' v' H', w.At j t' x' v' H' → x'.rid = x.rid → w.Open t' v' H' → ∀ r, OnBytes.ready (w.A t' x' ((r, 0) :: H')).2 → w.Sent t' x' H' →
      x = x' ∧ H = H' := fun t' x' v' H' a' e' o' r' rd' s' => by
    obtain rfl := one t' x' v' H' a' e' o' r' rd' s'
    exact (At.same A au a').2
  obtain ⟨p, bp⟩ := Option.isSome_iff_exists.1 ((h.dealt _).1 kn.1)
  rw [a.1] at bp
  obtain ⟨t₀, root, x₀, v₀, H₀, rt, rn, a₀, e₀, dl, rest⟩ := h.base _ j p bp
  obtain ⟨op₀, s₀, mx, br⟩ := rest nf
  obtain ⟨rfl, -⟩ := a.2.2.2.rid A a₀.2.2.2 e₀.symm
  have loaded {z spent p} (mi : Mirror z (firstReply root x.rid) t (lined w.g w.K j x.rid) spent p (w.A t x (e :: H)).2) : ∃ c, p.load = some c := by
    unfold Mirror at mi; rw [show (w.A t x (e :: H)).2.phases 0 = _ from ec₀] at mi
    exact ⟨_, mi.choose_spec.1⟩
  have still {c} : Moved none c w.z w.z := ⟨⟨h.static.good, rfl, rfl, le_rfl, fun _ _ => rfl, fun _ _ _ => rfl, le_rfl, List.Subset.refl _, List.Subset.refl _, fun _ _ u => u⟩, rfl⟩
  by_cases rp : p.ready
  · rw [if_pos rp] at br
    obtain ⟨r', list, th', s₁, s₂, s₃, -, mi⟩ := br
    obtain ⟨rfl, rfl⟩ := tp _ _ _ _ a₀ e₀ op₀ r' s₂ s₀
    obtain rfl := one _ _ _ _ a₀ rfl op₀ r' s₂ s₀
    obtain ⟨y, q'⟩ := Option.isSome_iff_exists.1 (s₃ g hg)
    obtain ⟨t₁, x₁, r₁, H₁, a₁, -⟩ := h.view th' g y q'
    obtain ⟨u₁, au₁, _, _, b₁⟩ := a₁.tail
    cases Heard.Apart.eq A b₁ s₁
    obtain ⟨rfl, e₁, -, e₄⟩ := au₁.2.2.2.across A au.2.2.2
    obtain rfl : th' = th := h.line g th t₁ xg Hg th' t₁ x₁ _ (eg ▸ ln) (all g hg) (s₃ g hg) ag a₁ (e₁.trans eg.symm)
      (by have := congrArg List.length e₄; simp only [List.length_map] at this; rw [lg, List.length_cons, List.length_cons, this])
    obtain ⟨_, list', -, b₂⟩ := a.2.2.2.tail
    have er : e.1 = _ := (Hashed.view.inj (Heard.Apart.eq A b₂ s₁)).2.1
    rw [← er, show w.A t₁ x ((e.1, 0) :: H) = _ from flat] at mi
    obtain ⟨c, ld⟩ := loaded mi
    refine ⟨w.B.base, w.z, p, c, root, fun a' B e₁ _ e₃ => ?_, bp, rp, ld, fun _ _ => rfl, rt, nf, mi, tp,
      still, rfl, h⟩
    unfold readying
    refine (acts_then _ (acts_get ..)).trans ?_
    simp only [e₁, e₃, bp, ld, rp, if_true]
    rw [← e₃]; exact acts_pure ..
  rw [if_neg rp] at br
  obtain ⟨rfl, sf⟩ := mx u t x H (fun ⟨e₁, e₂⟩ => by
    obtain rfl := e₁.trans (hE e₂)
    have := congrArg List.length (At.same A au a).2.2; simp at this) au rfl ne mj wu
  obtain rfl : H = H₀ := (sf.resolve_right fun u => rp u.1).eq_of_length_le (by have := Core.Sent.short a₀.admits s₀; omega)
  obtain ⟨c, ld⟩ : ∃ c, p.load = some c := by
    have mi := br.2
    obtain ⟨c₁, e₁⟩ := Option.isSome_iff_exists.1 ((Core.Sent.stage a.admits sn).1.2 (by omega))
    unfold Mirror at mi; rw [show (w.A t x H).2.phases 0 = _ from e₁] at mi
    exact ⟨_, mi.choose_spec.1⟩
  have hd : Heard' w.z (firstReply root x.rid) (w.A t x H).2 x.i e.1 0 := fun y my => by
    have := h.heard a ps nf rt y my
    simpa only [ready_flat a.admits sn rd y my, Bool.false_eq_true, if_false] using this
  obtain ⟨y, z, mvr, mv, e₁, pl, ln', mi⟩ := game_ready (u := w.u) hG sd h.static.good h.static.keep a.admits (a.1.symm ▸ a.2.1) ld (a.1 ▸ br.2) sn rd₀ q hd
  rw [a.1, flat] at mi
  let p' : Base G := { p with ready := true, term := (bodyOf y).sum }
  have sp : w.SpentAt th j = fun _ => False := funext fun τ => eq_false fun ⟨k, v₁, ts, msg, bg, o, _⟩ => by
    obtain ⟨k', t', x', th', H', b, ts', msg', b₀, -⟩ := begun_opened h.phases bg
    cases Heard.Apart.eq A b₀.seen o
    exact br.1 _ _ _ _ _ _ _ _ _ b₀ bg (congrArg (·.rid) (At.same A b₀.1 a).2.1)
  have other {k : Dig × Party G} (n : k ≠ (x.rid, j)) : (((x.rid, j), p') :: w.B.base).lookup k = w.B.base.lookup k := lookup_ne n
  have old {k p₁} (u : (((x.rid, j), p') :: w.B.base).lookup k = some p₁) : ∃ p₀, w.B.base.lookup k = some p₀ ∧ p₁.load = p₀.load := by
    by_cases n : k = (x.rid, j)
    · subst n; cases lookup_at.symm.trans u; exact ⟨p, bp, rfl⟩
    · exact ⟨p₁, (other n).symm.trans u, rfl⟩
  have kept {rid k p₁ r₁ t κ spent mm} (n : (rid, k) ≠ (x.rid, j)) (u : w.B.base.lookup (rid, k) = some p₁) (mi : Mirror w.z r₁ t κ spent p₁ mm) : Mirror z r₁ t κ spent p₁ mm :=
    mi.moved mv (fun _ => nofun) fun l ml q => n ((h.phases.loads _ _ _ bp ld).2.2 _ _ u (Option.some.inj q ▸ ml))
  refine ⟨((x.rid, j), p') :: w.B.base, z, p', c, root, fun a' B e₁ e₂ e₃ => ?_, lookup_at, rfl, ld, fun _ => other, rt, nf, sp ▸ mi, tp, mv, pl.1, ?_⟩
  · unfold readying
    refine (acts_then _ (acts_get ..)).trans ?_
    simp only [e₁, e₂, e₃, bp, ld, rp, Bool.false_eq_true, if_false]
    rw [← e₂] at mvr
    refine (acts_then _ (acts_lift _ mvr)).trans ?_
    unfold setBase
    refine (acts_then _ (acts_modify ..)).trans ((acts_pure ..).trans ?_)
    simp only [e₃, p', ld]
  obtain ⟨st, tg, ph, pd, -, sl, gv, vw, fl, li, fa, bs, dt, ro, oc, pr⟩ := id h
  refine ⟨{ st with keep := by rw [show (w.rebased _ z).z.2.stored = _ from mv.stored]; exact st.keep
                    good := mv.good, room := ?_, signed := fun τ mτ S key k ts msg c past q ne => ?_
                    pads := by rw [show (w.rebased _ z).z.2.fast = _ from mv.fast]; exact st.pads
                    waits := fun q mq => (st.waits q (by rwa [show (w.rebased _ z).z.2.fast = _ from mv.fast] at mq)).trans_le mv.grow },
    { tg with true := fun v' k y' s => ?_ }, ⟨ph.opened, fun v₁ k n q => ?_, ph.apart, fun k p₁ n q l₁ => ?_⟩, { pd with }, A,
    fun pads q => { sl pads q with }, gv, fun v' k f' q => ?_, fl, li, fa, fun rid k p₁ q => ?_, fun k => (dt k).trans ?_, fun rid t' root q => ?_, oc, pr⟩
  · have := st.room; have := mv.len; have := mv.leads; have := pl.1
    dsimp only at *; omega
  · refine (pl.2 τ mτ).elim (fun u => st.signed τ u S key k ts msg c past q ne) fun u => (ne ?_).elim
    exact u ⟨S, key, k, by rw [q]⟩ _ (by rw [q]; rfl)
  · exact (tg.true v' k y' s).imp_left fun ⟨t, x, H, p₁, p₂, p₃, p₄, p₅⟩ => ⟨t, x, H, p₁, p₂, p₃, p₄, fun q ec =>
      let ⟨root, u, u'⟩ := p₅ q ec; ⟨root, u, u'.moved mv⟩⟩
  · obtain ⟨p₀, fs, t', x', th', H', b, ts, msg, root', p₁, p₂, p₃, p₄⟩ := ph.begun v₁ k n q
    have ne : some n ≠ some c := fun u => (ph.loads _ _ _ bp ld).2.1 _ (Option.some.inj u ▸ q)
    refine ⟨p₀.trans_le mv.grow, fs, t', x', th', H', b, ts, msg, root', p₁, p₂, p₃, ?_⟩
    cases fs
    swap; · exact Quick.moved p₄ mv p₀ ne rfl rfl rfl rfl
    obtain ⟨⟨a', ha, p₄⟩, p₅⟩ := p₄
    refine ⟨⟨a', (mv.late n p₀ ne).trans ha, p₄⟩, fun X s => ?_⟩
    obtain ⟨v₂, y₁, q₁, q₂, q₃, q₄, q₅⟩ := p₅ X s
    exact ⟨v₂, y₁, q₁, q₂, q₃, fun s ms ec => mv.tags' (q₄ s ms ec), q₅⟩
  · obtain ⟨p₀, q₀, l₀⟩ := old q
    obtain ⟨r₁, r₂, r₃⟩ := ph.loads _ _ _ q₀ (l₀ ▸ l₁)
    exact ⟨r₁.trans_le mv.grow, r₂, fun k' p₂ q' l' => let ⟨p₃, q₃, l₃⟩ := old q'; r₃ _ _ q₃ (l₃ ▸ l')⟩
  · obtain ⟨t', x', r', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, q₆⟩ := vw v' k f' q
    refine ⟨t', x', r', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, fun wh ev ek => ?_⟩
    obtain ⟨u₁, u₂, u₃⟩ := q₆ wh ev ek
    refine ⟨u₁, u₂, fun nf' sn' p₀ b₀ => ?_⟩
    have nk : (x'.rid, k) ≠ (x.rid, j) := fun u => by
      obtain rfl : k = j := (Prod.mk.inj u).2
      obtain rfl := ev.trans (hE ek)
      obtain ⟨rfl, rfl, eH⟩ := At.same A a p₁
      exact nsn e (eH ▸ sn' :)
    have b₁ := (other nk).symm.trans b₀
    obtain ⟨root, s₁, s₂, s₃, s₄⟩ := u₃ nf' sn' p₀ b₁
    exact ⟨root, s₁, s₂, kept nk b₁ s₃, s₄⟩
  · by_cases nk : (rid, k) = (x.rid, j)
    · cases nk
      cases lookup_at.symm.trans q
      obtain ⟨u', list, tu, b₂⟩ := a.2.2.2.tail
      obtain rfl : v₀ = u' := (one _ _ _ _ a₀ rfl op₀ e.1 rd₀ s₀).trans (Before.unique A bu ⟨_, _, b₂⟩)
      refine ⟨t, root, x, v₀, H, rt, rn, a₀, rfl, dl, fun _ => ⟨op₀, s₀, fun v' t' x' H' n a' e' ne mt wh =>
        (mx v' t' x' H' n a' e' ne mt wh).imp_right fun u => .inl (u.resolve_right fun u => rp u.1), ?_⟩⟩
      rw [if_pos rfl]
      exact ⟨e.1, list, th, b₂, rd₀, all, fun k v₁ t' x' th' H' b ts msg bg be er => (br.1 k v₁ t' x' th' H' b ts msg bg be er).elim,
        by rw [show Both.A _ t x ((e.1, 0) :: H) = _ from flat]; exact (sp ▸ mi : Mirror z _ t _ (w.SpentAt th j) p' _)⟩
    have q' := (other nk).symm.trans q
    obtain ⟨t', root', x', v', H', p₁, p₂, p₃, p₄, p₅, p₆⟩ := bs _ _ _ q'
    refine ⟨t', root', x', v', H', p₁, p₂, p₃, p₄, p₅, fun nf => ?_⟩
    obtain ⟨q₁, q₂, q₃, q₄⟩ := p₆ nf
    refine ⟨q₁, q₂, q₃, ?_⟩
    split_ifs at q₄ ⊢
    · obtain ⟨r', list, th', s₁, s₂, s₀, s₃, s₄⟩ := q₄
      exact ⟨r', list, th', s₁, s₂, s₀, s₃, kept nk q' s₄⟩
    · exact ⟨q₄.1, kept nk q' q₄.2⟩
  · by_cases n : k = (x.rid, j)
    · subst n; rw [bp, show List.lookup (x.rid, j) (w.rebased (((x.rid, j), p') :: w.B.base) z).B.base = some p' from lookup_at]; rfl
    · rw [show List.lookup k (w.rebased (((x.rid, j), p') :: w.B.base) z).B.base = _ from other n]
  · obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆⟩ := ro rid t' root q
    exact ⟨p₁, p₂, p₃, by rw [show (w.rebased _ z).z.1 = _ from e₁]; exact p₄,
      fun k mk sh => by rw [show (w.rebased _ z).z.1 = _ from e₁]; exact p₅ k mk (by simpa only [State.share, mv.stored] using sh),
      by rw [show (w.rebased _ z).z.1 = _ from e₁]; exact p₆⟩
/-- The same between two steps. -/
theorem Inv.ready (hG : G.Ok) (sd : Sound w.g) (h : w.Inv m) (A : Apart w.s.seen) {th e} (a : w.At j t x th (e :: H)) (ps : w.Passed j t x th (e :: H)) (kn : w.Known t x)
    (rd : ready (w.A t x (e :: H)).2) (all : ∀ k ∈ t.signers \ G.corrupt, w.B.Gave .view th k) (good : ∃ g ∈ t.signers \ G.corrupt, w.Line g x.rid) :
    ∃ base z p c root, (∀ (a' : Proc G) (B : Books D), a'.rid = x.rid → a'.past.headD {} = e.1 → B.base = w.B.base →
      acts w.g (readying j a') B (w.z, w.u) = .pure ((some (c, p.term), { B with base := base }), z, w.u)) ∧
    base.lookup (x.rid, j) = some p ∧ p.ready ∧ p.load = some c ∧ (∀ k, k ≠ (x.rid, j) → base.lookup k = w.B.base.lookup k) ∧
    w.B.roots.lookup x.rid = some (t, root) ∧ w.B.failed.lookup (x.rid, j) = none ∧
    Mirror z (firstReply root x.rid) t (lined w.g w.K j x.rid) (w.SpentAt th j) p (w.A t x (e :: H)).2 ∧
    Moved none (some c) w.z z ∧ z.2.attemptsSpent = w.z.2.attemptsSpent ∧ (w.rebased base z).Inv m := by
  obtain ⟨base, z, p, c, root, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, -, p₉, q₀, q⟩ := (h.half (v := x.rid) (i := j) A).readies hG sd a ps kn rd all good nofun
  refine ⟨base, z, p, c, root, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₀, q.inv { h.seals with } fun u => ?_⟩
  obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 u
  obtain ⟨_, _, _, _, a', -⟩ := h.records.view _ _ y u
  obtain ⟨_, -, r, -⟩ := a.2.2.2.named
  exact a'.2.2.2.ne_rid A r
end Both
end MoulinHelped.Sealed.OnBytes.Core
