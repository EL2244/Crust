import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreHalf
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreTied
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreMoves
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
variable {w : Both W} {m : ℕ} {i j : Party G} {o : Origin G} {v : Dig} {r : Broadcast G} {H : Path G} {f : Formed G} {N E : Dig → Party G → Prop}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (Plain)
namespace Both
/-! # A change in the runs of one party while messages open -/
variable {said : List ((Dig × Party G) × Message G)} {made : Mades G} {dealt : List ((Dig × Party G) × Message G)} {base : List ((Dig × Party G) × Base G)}
  {σ : Under G}
/-- The books only grow, and a new message is that of j on v. -/
structure Fuller (w : Both W) (v : Dig) (j : Party G) (said : List ((Dig × Party G) × Message G)) (made : Mades G) (dealt : List ((Dig × Party G) × Message G))
    (σ : Under G) : Prop where
  (said' : ∀ c y, w.B.said.lookup c = some y → said.lookup c = some y) (back : ∀ c y, said.lookup c = some y → c = (v, j) ∨ w.B.said.lookup c = some y)
  (made' : w.B.made ⊆ made) (dealt' : ∀ c y, w.B.dealt.lookup c = some y → dealt.lookup c = some y)
  sown : ∀ x, (w.u.sown.lookup x).isSome → (σ.2.2.1.sown.lookup x).isSome
variable (wd : w.Fuller v j said made dealt σ)
include wd
theorem Fuller.has {c} (h : (w.B.said.lookup c).isSome) : (said.lookup c).isSome := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 h; rw [wd.said' _ _ e]; rfl
theorem Fuller.deal {c} (h : (w.B.dealt.lookup c).isSome) : (dealt.lookup c).isSome := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 h; rw [wd.dealt' _ _ e]; rfl
theorem Fuller.none {c} (n : c ≠ (v, j)) (h : w.B.said.lookup c = none) : said.lookup c = none :=
  Option.eq_none_iff_forall_ne_some.2 fun y e => (wd.back _ _ e).elim n fun u => by rw [h] at u; cases u
theorem Fuller.spoke {v' k y} (h : w.Spoke v' k y) : (w.fed' said made dealt base σ).Spoke v' k y := wd.said' _ _ h
theorem Fuller.passed {k o H} (h : w.Passed k o H) : (w.fed' said made dealt base σ).Passed k o H := fun e H' q =>
  let ⟨p₁, p₂, p₃, p₄, p₅⟩ := h e H' q
  ⟨p₁, p₂, p₃, p₄, fun s ms => ⟨(p₅ s ms).1, fun k mk hk => wd.made' ((p₅ s ms).2 k mk hk)⟩⟩
theorem Fuller.known {o} (h : w.Known o) : (w.fed' said made dealt base σ).Known o := ⟨fun c => wd.deal (h.1 c), fun b c => wd.sown _ (h.2 b c)⟩
theorem Fuller.began {k v₀ o th H a ts msg} (h : w.Began k v₀ o th H a ts msg) : (w.fed' said made dealt base σ).Began k v₀ o th H a ts msg :=
  ⟨h.1, wd.passed h.2.1, h.2.2.1, h.2.2.2.1, wd.known h.2.2.2.2.1, h.2.2.2.2.2⟩
theorem Fuller.began_back (h : w.Wide m N E) (a : w.At j o v H) {k v₀ o' th H' b ts msg} (g : (w.fed' said made dealt base σ).Began k v₀ o' th H' b ts msg)
    (s : (said.lookup (v₀, k)).isSome) : (w.B.said.lookup (v₀, k)).isSome ∧ w.Began k v₀ o' th H' b ts msg := by
  have A := h.apart.1
  have op : (.inl (.opening th ts msg), v₀) ∈ w.s.seen := g.2.2.2.2.2.2.2
  obtain ⟨y', s⟩ := Option.isSome_iff_exists.1 s
  rcases wd.back _ _ s with e | s
  · cases e; exact (a.ne_led A op .first).elim
  refine ⟨Option.isSome_iff_exists.2 ⟨_, s⟩, ?_⟩
  rcases h.tags.true v₀ k y' g.1.2.1 s with ⟨o₀, H₀, a₀, -⟩ | ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
  · exact (a₀.ne_led A op .first).elim
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := Led.unique A b₀.2.2.2.2.2.2.2 op ld .first
  obtain ⟨rfl, rfl⟩ := At.same A h.static.seen b₀.1 g.1
  cases b₀.2.2.2.2.2.1.symm.trans g.2.2.2.2.2.1
  exact b₀
theorem Fuller.procOk {k a a'} (h : w.ProcOk k a a') : (w.fed' said made dealt base σ).ProcOk k a a' := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun l => (h.2.2.2.2.2 l).imp_right fun ⟨o, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉⟩ =>
    ⟨o, H, p₁, p₂, p₃, p₄, wd.passed p₅, wd.known p₆, p₇, p₈, p₉.imp (fun ⟨q₁, q₂, q₃, q₄, q₅⟩ => ⟨q₁, q₂, q₃, fun e => wd.spoke (q₄ e), q₅⟩)
      fun ⟨q₀, q₁, q₂, q₃, b, spent, q₄, q₅, q₆⟩ => ⟨q₀, q₁, q₂, q₃, b, spent, q₄, q₅, fun k => ?_⟩⟩⟩
  exact (q₆ k).imp_right fun ⟨c, ts, msg, r₁, r₂, r₃, r₄⟩ => ⟨c, ts, msg, r₁, r₂, wd.has r₃,
    r₄.imp_right fun ⟨X, y, s₁, s₂, s₃, s₄, s₅⟩ => ⟨X, y, s₁, s₂, s₃, wd.spoke s₄, s₅⟩⟩
omit wd in
theorem Wide.begun_said (h : w.Wide m N E) {v₀ k} (hk : k ∉ G.corrupt) (b : w.Begun v₀ k) : (w.B.said.lookup (v₀, k)).isSome := by
  obtain ⟨n, u⟩ := Option.isSome_iff_exists.1 b
  obtain ⟨o, th, H, a, ts, msg, root, bg, -, all, -⟩ := h.phases.begun v₀ k n hk u
  exact (all k (mem_sdiff.2 ⟨bg.2.2.2.1, bg.1.2.1⟩)).2
/-- All that does not concern the message of j on v, or its runs in the game, is kept. -/
theorem Wide.change (h : w.Wide m N E) (a : w.At j o v H) (gj : w.B.Gave .view v j) (op : w.B.Out .view v (tagging o.t (H.length + 1)) j o.ring)
    {E' : Dig → Party G → Prop} (ev₀ : E v j) (sub : ∀ v' k, E' v' k → E v' k) (keep : ∀ v' k, (v', k) ≠ (v, j) → E v' k → E' v' k) {c c'}
    (calm : w.wrote o H = none ∨ base = w.B.base ∧ σ.2.1 = w.z) (gr : OnBytes.Core.Grown (narrow w.g) w.u σ.2.2.1)
    (su : ∀ y ∈ σ.2.2.1.sown, y.2 = seeds w.g y.1 ∧ ∃ κ₀ o, o.x = y.1 ∧ isBatch o.t ∧ Tied w.g w.s.seen w.s.sends κ₀ o y.1.th [])
    (new : ∀ y ∈ made, y ∈ w.B.made ∨ ∃ k, y = (o.ring k, j, k, v, W.said (faceOf (w.A o H).2 0) j ((w.msg o H).entry k)) ∧ j ∈ echoOf (w.A o H).2 ∧ said.lookup (v, j) = some (w.msg o H))
    (told : ∀ y, said.lookup (v, j) = some y → (w.fed' said made dealt base σ).SaidRec v j y)
    (mv : Moved c c' w.z σ.2.1) (hc : ∀ n ∈ c, ∃ root, w.B.roots.lookup o.x.rid = some (o.t, root) ∧ root j = .inl n)
    (hc' : ∀ n ∈ c', ∃ p, w.B.base.lookup (o.x.rid, j) = some p ∧ p.load = some n) (pl : Plain w.z σ.2.1) (td : Tidy σ.1 σ.2.1)
    (sto : σ.2.1.2.stored = w.z.2.stored) (sids : ∀ rid, σ.1.sids.lookup rid = w.B.roots.lookup rid)
    (other : ∀ k ≠ (o.x.rid, j), base.lookup k = w.B.base.lookup k ∧ dealt.lookup k = w.B.dealt.lookup k)
    (dl : (dealt.lookup (o.x.rid, j)).isSome ↔ (base.lookup (o.x.rid, j)).isSome) (fresh : dealt.lookup (o.x.rid, j) = none → c = none)
    (loads : ∀ p n, base.lookup (o.x.rid, j) = some p → p.load = some n → (∃ p₀, w.B.base.lookup (o.x.rid, j) = some p₀ ∧ p₀.load = some n) ∨
      n = w.z.2.runs.length ∧ n < σ.2.1.2.runs.length)
    (used : ∀ y ∈ σ.2.2.2, y ∈ w.used ∨ (∃ t nonces, (.inl (.rid t nonces), y.2.2) ∈ w.s.seen) ∨ (said.lookup (y.2.2, y.1)).isSome)
    (done : ¬ E' v j → said.lookup (v, j) = some (w.msg o H) ∧ (j ∈ echoOf (w.A o H).2 → ∀ k, (o.ring k, j, k, v, W.said (faceOf (w.A o H).2 0) j ((w.msg o H).entry k)) ∈ made) ∧
      (dealt.lookup (o.x.rid, j)).isSome)
    (tip : E' v j → ∀ e H₀, H = e :: H₀ → (w.fed' said made dealt base σ).Tip j o v e H₀)
    (based : ∀ p, base.lookup (o.x.rid, j) = some p → (w.fed' said made dealt base σ).BaseHalf E' o.x.rid j p) :
    (w.fed' said made dealt base σ).Wide m N E' := by
  have A := h.apart.1
  have T := h.static.seen
  have apart {rid k p} (n : (rid, k) ≠ (o.x.rid, j)) (u : w.B.base.lookup (rid, k) = some p) : some p.no ≠ c ∧ ∀ l ∈ p.load, some l ≠ c' := by
    refine ⟨fun q => ?_, fun l ml q => ?_⟩
    · obtain ⟨root₀, s₁, s₂⟩ := hc _ q.symm
      obtain ⟨t₁, root₁, r₁, r₂⟩ := h.based _ _ _ u
      obtain ⟨e₁, e₂⟩ := h.once _ _ _ _ _ _ _ _ _ r₁ s₁ r₂ s₂
      exact n (by rw [e₁, e₂])
    · obtain ⟨p₀, u₀, e₀⟩ := hc' _ q.symm
      exact n ((h.phases.loads _ _ _ u₀ e₀).2.2 _ _ u ml)
  have kept {rid k p r₁ spent mm} (n : (rid, k) ≠ (o.x.rid, j)) (u : w.B.base.lookup (rid, k) = some p) (mi : Mirror w.z r₁ spent p mm) :
      Mirror σ.2.1 r₁ spent p mm := mi.moved mv (fun _ => (apart n u).1) (apart n u).2
  have kept' {rid k p o' root} (n : (rid, k) ≠ (o.x.rid, j)) (u : w.B.base.lookup (rid, k) = some p) (mi : Dealt w.g w.K o' w.z root p) :
      Dealt w.g w.K o' σ.2.1 root p := mi.moved mv (apart n u).1 (apart n u).2
  have lt {k n} (u : w.B.phases.lookup k = some n) : n < w.z.2.runs.length := h.phases.below k n u
  obtain ⟨st, nm, sr, tg, ph, ap, cl, sl, ou, gv, vw, fl, ln, fa, hs, sp, bs, dl₀, rt, -, oc, bd, ul, sg, one, pr⟩ := id h
  refine ⟨{ st with tidy := td, room := ?_, caps := ⟨(mv.leads 0).trans st.caps.1, (mv.leads 2).trans st.caps.2⟩, sown := su, stock := st.stock.grown gr,
                    signed := fun τ mτ S key k ts msg past q ne => ?_ },
    { nm with used := fun y my => (used y my).elim (fun u => (nm.used y u).imp_right wd.has) id },
    ⟨sr.shadow, fun k hk y my => let ⟨p₀, o', v', H', p₁, p₂, p₃⟩ := sr.made k hk y my; ⟨p₀, o', v', H', p₁, wd.passed p₂, p₃⟩,
      fun k run x y notes key u e => by have := sr.logged k run x y notes key u e; rwa [← sto] at this,
      fun k hk y my => by have := sr.game k hk y my; rwa [← sto] at this, sr.rings, fun y my => by have := sr.once y (sto ▸ my); rwa [← sto] at this, sr.began⟩,
    ⟨fun x k l v' e' hk q => (tg.mine x k l v' e' hk q).imp_left (wd.made' ·), fun q mq => ?_, fun x k l v' e' hk q => ?_, fun v' k y' hk s => ?_,
      fun x k l v' e' q o' H' a' => ?_, tg.given⟩,
    ⟨fun k v₀ o' th H' b ts msg g s => ?_, fun v₀ k n hk q => ?_, fun k v₀ o' th H' b ts msg X v' y s g ld sp hd x l e' q => ?_, ph.apart, fun k p n q ld => ?_, fun k n q => (lt q).trans_le mv.grow⟩, ap, cl,
    fun pads q => { sl pads q with }, ou, gv, fun v' k f' hk q => ?_, fun rid k f' hk q => ?_, ln, fa, hs, sp, fun rid k p hk q => ?_, fun k => ?_,
    fun rid t' root q => ?_, sids, oc, fun rid k p q => ?_, fun rid q => gr.listed ▸ ul rid q, sg,
    fun v₁ k₁ o₁ H₁ v₂ k₂ o₂ H₂ e₁ e₂ => one v₁ k₁ o₁ H₁ v₂ k₂ o₂ H₂ (sub _ _ e₁) (sub _ _ e₂), fun k hk p => (pr k hk p).imp_right fun ⟨b, b', q₁, q₂, q₃⟩ => ⟨b, b', q₁, q₂, wd.procOk q₃⟩⟩
  · have := st.room; have := mv.len; have := mv.leads 1; have := pl.spent
    dsimp only at *; omega
  · refine (pl.2 τ mτ).elim (fun u => st.signed τ u S key k ts msg past q ne) fun u => (ne ?_).elim
    exact u ⟨S, key, k, by rw [q]⟩ _ (by rw [q]; rfl)
  · refine (new q mq).elim (tg.theirs ·) fun ⟨k, e, ec, _⟩ => ?_
    rw [e]; exact tg.given _ _ _ _ a gj ec k
  · refine (new _ q).elim (fun u => (tg.said x k l v' e' hk u).imp_left fun ⟨y', s, e⟩ => ⟨y', wd.spoke s, e⟩) fun ⟨k', e, _, s⟩ => ?_
    cases e; exact .inl ⟨_, s, OnBytes.Core.back_said ..⟩
  · rcases wd.back _ _ s with q | s
    · cases q; exact told _ s
    · exact (tg.true v' k y' hk s).imp (fun ⟨o, H, p₁, p₂, p₃, p₄, p₅⟩ => ⟨o, H, p₁, p₂, p₃, p₄, fun q ec dry =>
          let ⟨root, u, u'⟩ := p₅ q ec dry; ⟨root, u, u'.moved mv⟩⟩)
        fun ⟨v₀, o, th, H, a, ts, msg, X, p₁, p₂, p₃⟩ => ⟨v₀, o, th, H, a, ts, msg, X, wd.began p₁, wd.has p₂, p₃⟩
  · refine (new _ q).elim (fun u => tg.echo x k l v' e' u o' H' a') fun ⟨k', e, ec, _⟩ => ?_
    cases e
    obtain ⟨rfl, rfl⟩ := At.same A T a a'
    exact ⟨ec, rfl⟩
  · obtain ⟨s, g⟩ := wd.began_back h a g s
    obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := ph.opened k v₀ o' th H' b ts msg g s
    exact ⟨p₁, p₂, p₃, p₄, p₅, fun l => wd.made' (p₆ l), p₇, fun l => ⟨(p₈ l).1, fun v₀' o' th' H' a' ts' m' b' s' =>
      (p₈ l).2 v₀' o' th' H' a' ts' m' (wd.began_back h a b' s').2 (wd.began_back h a b' s').1⟩⟩
  · obtain ⟨o', th, H', b, ts, msg, root, p₁, p₂, p₃, ⟨a', ha, p₄⟩, p₅⟩ := ph.begun v₀ k n hk q
    refine ⟨o', th, H', b, ts, msg, root, wd.began p₁, p₂, fun l ml => ⟨(p₃ l ml).1, wd.has (p₃ l ml).2⟩, ⟨a', (mv.late n (lt q) fun u => ?_).trans ha, p₄⟩,
      fun X s => ?_⟩
    · obtain ⟨p₀, u₀, e₀⟩ := hc' _ u.symm
      exact (ph.loads _ _ _ u₀ e₀).2.1 _ q
    · obtain ⟨v₁, y₁, q₁, q₂, q₃, q₄, q₅⟩ := p₅ X s
      exact ⟨v₁, y₁, q₁, wd.spoke q₂, q₃, fun s ms ec => mv.tags' (q₄ s ms ec), fun e' s' => ⟨(q₅ e' s').1, (q₅ e' s').2.1, fun ne l ml =>
        let ⟨y', u, u'⟩ := (q₅ e' s').2.2 ne l ml; ⟨y', wd.spoke u, u'⟩⟩⟩
  · have op₀ : (.inl (.opening th ts msg), v₀) ∈ w.s.seen := g.2.2.2.2.2.2.2
    have sp' : w.Spoke v' k y := (wd.back _ _ sp).resolve_left fun u => by cases u; exact a.ne_led A op₀ ld
    have q' : (x, k, l, v', e') ∈ w.B.made := (new _ q).resolve_right fun ⟨k', u, _⟩ => by cases u; exact a.ne_led A op₀ ld
    rcases tg.true v' k y g.1.2.1 sp' with ⟨o₀, H₀, a₀, -⟩ | ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, X₀, b₀, s₀, ld₀, -⟩
    · exact (a₀.ne_led A op₀ ld).elim
    obtain ⟨rfl, -⟩ := Led.unique A b₀.2.2.2.2.2.2.2 op₀ ld₀ ld
    exact ph.tagged k _ o' th H' b ts msg X v' y s (wd.began_back h a g (wd.has s₀)).2 ld sp' hd x l e' q'
  · have old {k p n} (q : base.lookup k = some p) (ld : p.load = some n) : (∃ p₀, w.B.base.lookup k = some p₀ ∧ p₀.load = some n) ∨
        k = (o.x.rid, j) ∧ n = w.z.2.runs.length ∧ n < σ.2.1.2.runs.length := by
      by_cases nk : k = (o.x.rid, j)
      · subst nk; exact (loads p n q ld).imp_right fun u => ⟨rfl, u⟩
      · exact .inl ⟨p, (other k nk).1.symm.trans q, ld⟩
    rcases old q ld with ⟨p₀, q₀, l₀⟩ | ⟨nk, rfl, l⟩
    · obtain ⟨r₁, r₂, r₃⟩ := ph.loads _ _ _ q₀ l₀
      refine ⟨r₁.trans_le mv.grow, r₂, fun k' p' q' l' => ?_⟩
      rcases old q' l' with ⟨p₁, q₁, l₁⟩ | ⟨-, u, -⟩
      exacts [r₃ _ _ q₁ l₁, (r₁.ne u).elim]
    · refine ⟨l, fun k' u => (lt u).ne rfl, fun k' p' q' l' => ?_⟩
      rcases old q' l' with ⟨p₁, q₁, l₁⟩ | ⟨u, -⟩
      exacts [((ph.loads _ _ _ q₁ l₁).1.ne rfl).elim, u.trans nk.symm]
  · obtain ⟨o', r', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉, q₀⟩ := vw v' k f' hk q
    refine ⟨o', r', H', p₁, wd.passed p₂, wd.known p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, q₆, fun b e l => wd.made' (q₇ b e l), ?_⟩
    by_cases c : (v', k) = (v, j)
    · cases c
      obtain ⟨rfl, eH⟩ := At.same A T a p₁
      subst eH
      exact ⟨fun n => (n op).elim, fun _ n => done n, fun _ u => tip u _ _ rfl⟩
    refine ⟨fun n => wd.none c (q₈ n), fun wh n => ?_, fun wh ek => ?_⟩
    · obtain ⟨u, u', u''⟩ := q₉ wh fun ek => n (keep _ _ c ek)
      exact ⟨wd.spoke u, fun ec l => wd.made' (u' ec l), wd.deal u''⟩
    · obtain ⟨u₁, u₂, u₃, u₄⟩ := q₀ wh (sub _ _ ek)
      refine ⟨wd.none c u₁, u₂, fun b => wd.deal (u₃ b), fun nf dry => ?_⟩
      obtain ⟨s₀, root, s₁, s₂, s₃⟩ := u₄ nf dry
      refine ⟨s₀, root, s₁, s₂, fun p bp => ?_⟩
      rcases calm with calm | ⟨eb, ez⟩
      swap
      · have := s₃ p (eb ▸ bp)
        rw [← ez] at this; exact this
      have nk' : (o'.x.rid, k) ≠ (o.x.rid, j) := fun u =>
        c (by rw [one v j o H v' k o' _ ev₀ (sub _ _ ek) a p₁ (Prod.mk.inj u).1 calm dry, (Prod.mk.inj u).2])
      have bp' := (other _ nk').1.symm.trans bp
      refine ⟨(s₃ p bp').1, ?_⟩
      have := (s₃ p bp').2
      split_ifs at this ⊢
      exacts [kept' nk' bp' this, kept nk' bp' this]
  · obtain ⟨o', v', H', p₁, p₂, p₃, p₄, p₅⟩ := fl rid k f' hk q
    exact ⟨o', v', H', p₁, p₂, p₃, wd.known p₄, p₅⟩
  · by_cases nk : (rid, k) = (o.x.rid, j)
    · cases nk; exact based p q
    have back {v₀ o' th' H' b ts msg} (g : (w.fed' said made dealt base σ).Began k v₀ o' th' H' b ts msg) (bg : w.Begun v₀ k) :
        w.Began k v₀ o' th' H' b ts msg := (wd.began_back h a g (wd.has (h.begun_said hk bg))).2
    have q' := (other _ nk).1.symm.trans q
    obtain ⟨o', root, v', H', p₁, p₂, p₃, p₄, p₅, p₀, p₆⟩ := bs _ _ _ hk q'
    refine ⟨o', root, v', H', p₁, p₂, p₃, p₄, wd.dealt' _ _ p₅, p₀, fun nf => ?_⟩
    obtain ⟨q₁, q₂, q₀, q₃, q₄⟩ := p₆ nf
    refine ⟨q₁, q₂, q₀, fun v'' o'' H'' n a'' e₁ => q₃ v'' o'' H'' (fun ek => n (keep _ _ (fun ej => nk ?_) ek)) a'' e₁, ?_⟩
    · cases ej
      obtain ⟨rfl, -⟩ := At.same A T a a''
      rw [e₁]
    · split_ifs at q₄ ⊢
      · obtain ⟨r', list, th, s₁, s₂, s₃, s₄, s₅⟩ := q₄
        exact ⟨r', list, th, s₁, s₂, fun v₀ o' th' H' b ts msg g bg => s₃ v₀ o' th' H' b ts msg (back g bg) bg, kept nk q' s₄, s₅⟩
      · exact ⟨fun v₀ o' th' H' b ts msg g bg => q₄.1 v₀ o' th' H' b ts msg (back g bg) bg, kept nk q' q₄.2⟩
      · exact ⟨q₄.1, kept' nk q' q₄.2⟩
      · obtain ⟨s₀, r', v'', y, s₁, s₂, s₃, s₄⟩ := q₄
        exact ⟨s₀, r', v'', y, s₁, sto ▸ s₂, fun l ml => let ⟨b, u, u'⟩ := s₃ l ml; ⟨b, wd.spoke u, u'⟩, kept nk q' s₄⟩
      · exact ⟨q₄.1, kept nk q' q₄.2⟩
  · by_cases nk : k = (o.x.rid, j)
    · subst nk; exact dl
    · show (dealt.lookup k).isSome ↔ (base.lookup k).isSome
      rw [(other k nk).1, (other k nk).2]; exact dl₀ k
  · obtain ⟨p₁, p₂, p₃, p₄, p₅, ⟨T₀, tb, tb'⟩, S₀, l₁, l₂⟩ := rt rid t' root q
    refine ⟨p₁, p₂, p₃, fun k n u => (p₄ k n u).trans_eq mv.len.symm, fun k mk => ?_, ⟨T₀, mv.tables _ _ tb, fun a b u => tb' a b (gr.lists.1 u)⟩, S₀, gr.listed ▸ l₁, l₂⟩
    obtain ⟨n, s₁, s₂⟩ := p₅ k mk
    refine ⟨n, s₁, fun nd => (mv.early n fun u => ?_).trans (s₂ (Option.eq_none_iff_forall_ne_some.2 fun y e => ?_))⟩
    · obtain ⟨root₀, r₁, r₂⟩ := hc _ u.symm
      obtain ⟨rfl, rfl⟩ := oc _ _ _ _ _ _ _ _ _ q r₁ s₁ r₂
      cases u.trans (fresh nd)
    · cases (wd.dealt' _ _ e).symm.trans nd
  · by_cases nk : (rid, k) = (o.x.rid, j)
    · cases nk
      obtain ⟨o', root, -, -, p₁, p₂, -⟩ := based p q
      exact ⟨_, root, p₁, p₂⟩
    · exact bd rid k p ((other _ nk).1.symm.trans q)
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
