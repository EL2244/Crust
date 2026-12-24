import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreOnlineAhead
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
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted lastOf Loaded Heard' Plain lockAt scriptOf
  phase_stage phase_nil phase_fixed phase_echo phase_end commons_length commons_cons suffix_cons_of online_honest echoIn Passes' Kin formed_quiet shape formed_eq face_echo back_said)
variable {G : Setup} {α β : Type} {W : Gear G}
variable {w : Both W} {m : ℕ} {i j g : Party G} {o : Origin G} {v₀ th : Dig} {H : Path G} {a : Phase G} {ts : List ℕ} {msg : Bytes}

namespace Both
/-- The phase with the first hash v₀ has begun in the game. -/
def commenced (w : Both W) (v₀ : Dig) (bs : List ((Dig × Party G) × Base G)) (ps : List ((Dig × Party G) × ℕ)) (N : List (Party G)) (z : GameState G) : Both W :=
  { w with B := { w.B with base := bs, phases := ps }, d := { w.d with later := N }, z := z, fedX := fun c => if c.1 = v₀ then [] else w.fedX c }
theorem Inv.stored_at (h : w.Inv m) {v S key k} (a : w.At j o v H) (b : isBatch o.t) (mj : j ∈ o.t.parties) (e : o.t.afterCommit = .batch S key k) :
    Stored w.S.log key := by
  obtain ⟨κ, hd, -⟩ := a.2.2.2.2.1
  obtain ⟨t, x, r, sh, su, pt⟩ := o
  cases t with
  | batch S₀ key₀ k₀ =>
    obtain rfl : key₀ = key := by rcases k₀ with ⟨_, _ | _, _⟩ <;> cases e <;> rfl
    obtain ⟨y, my, -⟩ := heldIn_mem hd mj rfl
    obtain ⟨z, mz, e⟩ := List.mem_map.1 my
    have := (h.stores.made j a.2.1 z mz).1
    rwa [e] at this
  | _ => cases b
theorem Inv.begin (hG : G.Ok) (h : w.Inv (m + 1)) (A : w.s.seen.Apart) (b : w.Began i v₀ o th H a ts msg)
    (all : ∀ k ∈ o.t.signers \ G.corrupt, (w.B.said.lookup (v₀, k)).isSome) (hg : g ∈ o.t.signers \ G.corrupt) (ln : w.Line g o.x.rid) (nb : ¬ w.Begun v₀ i) :
    ∃ bs ps N z, (∀ c : Books W, c.base = w.B.base → c.phases = w.B.phases →
      acts w.g (forIn (honest o.t.signers) PUnit.unit (beginOne W o.x.rid v₀ ((H.map (·.1)).headD {}) (ts, msg))) c w.σ =
        .pure ((⟨⟩, { c with base := bs, phases := ps }), { w.d with later := N }, z, w.u, w.used)) ∧ (w.commenced v₀ bs ps N z).Inv m ∧ (w.commenced v₀ bs ps N z).Begun v₀ i ∧
      ∀ v k, k ∉ G.corrupt → w.Begun v k → (w.commenced v₀ bs ps N z).Begun v k ∧ v ≠ v₀ := by
  have hi : i ∈ o.t.signers \ G.corrupt := mem_sdiff.2 ⟨b.2.2.2.1, b.1.2.1⟩
  have op := b.opens
  have T := h.static.seen
  obtain ⟨root, rt⟩ : ∃ root, w.B.roots.lookup o.x.rid = some (o.t, root) := by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 (b.1.1 ▸ b.2.2.2.2.1.1 (b.1.1.symm ▸ signers_sub b.2.2.2.1)))
    obtain ⟨o₂, root, v₂, H₂, r₁, -, r₃, r₄, -⟩ := h.runs.base _ i p b.1.2.1 hp
    exact ⟨root, by rw [r₁, (r₃.rid A b.1 r₄).1]⟩
  generalize er : (H.map (·.1)).headD {} = r
  have ah (k) (hk : k ∈ honest o.t.signers) : ∃ y : Base G × ℕ × Phase G × (ℕ → Prop), w.Ahead o.t root o.x.rid v₀ th r ts msg k y.1 y.2.1 y.2.2.1 y.2.2.2 :=
    let ⟨p, c, a, s, u⟩ := h.ahead A b all hg ln nb rt (online_honest.1 hk); ⟨(p, c, a, s), er ▸ u⟩
  obtain ⟨y₀, -⟩ := ah i (online_honest.2 hi)
  let f (k : Party G) := if hk : k ∈ honest o.t.signers then (ah k hk).choose else y₀
  have hf (k) (hk : k ∈ honest o.t.signers) : w.Ahead o.t root o.x.rid v₀ th r ts msg k (f k).1 (f k).2.1 (f k).2.2.1 (f k).2.2.2 := by
    simp only [f, dif_pos hk]; exact (ah k hk).choose_spec
  clear_value f
  obtain ⟨-, ne, le, up, -⟩ := h.phases.opened i v₀ _ _ _ _ _ _ b (all i hi)
  have rq : r.request.1 = [] := by
    obtain ⟨-, -, -, e, H₀, rfl, -⟩ := b.form
    rw [← er]; exact (b.2.1 e H₀ rfl).2.1 b.2.2.1
  obtain ⟨st, nm, so, sl, rc, tg, ph, rn, pr⟩ := id h
  have ldk (k) (hk : k ∈ honest o.t.signers) := ph.loads _ _ _ (hf k hk).1 (hf k hk).2.1.load
  obtain ⟨bs, ps, N, z, e, lp⟩ := begin_all (W := W) (u := w.u) (us := w.used) (v := v₀) (msg := msg) (p := fun k => (f k).1) (c := fun k => (f k).2.1) (a := fun k => (f k).2.2.1)
    (spent := fun k => (f k).2.2.2) hG rq ne up (honest o.t.signers) (sort_nodup ..)
    (fun k hk k' hk' e => (Prod.mk.inj ((ldk k' hk').2.2 _ _ (hf k hk).1 (by rw [← e]; exact (hf k hk).2.1.load))).2) st.tidy
    (fun k hk => ⟨(hf k hk).1, (hf k hk).2.1⟩)
  have nb' := h.none_begun A b nb
  have pold {c : Dig × Party G} (n : c.1 ≠ v₀) : ps.lookup c = w.B.phases.lookup c := lp.phase' c fun k _ e => n (by rw [e])
  have pnew {c n} (u : ps.lookup c = some n) : w.B.phases.lookup c = some n ∧ (c.2 ∉ G.corrupt → c.1 ≠ v₀) ∨ ∃ k ∈ honest o.t.signers, c = (v₀, k) ∧ w.z.2.runs.length ≤ n := by
    by_cases e : ∃ k ∈ honest o.t.signers, c = (v₀, k)
    · obtain ⟨k, hk, rfl⟩ := e
      obtain ⟨n', u', le, -⟩ := lp.phase k hk
      cases u.symm.trans u'; exact .inr ⟨k, hk, rfl, le⟩
    · have u' := (lp.phase' c fun k hk e' => e ⟨k, hk, e'⟩).symm.trans u
      exact .inl ⟨u', fun hc e' => nb' c.2 hc (by rw [Begun, ← e', u']; rfl)⟩
  have bold {v k} (hk : k ∉ G.corrupt) (u : w.Begun v k) : (w.commenced v₀ bs ps N z).Begun v k ∧ v ≠ v₀ :=
    have n : v ≠ v₀ := fun e => nb' k hk (e ▸ u); ⟨(congrArg Option.isSome (pold (c := (v, k)) n)).trans u, n⟩
  have bnew {v k} (u : (w.commenced v₀ bs ps N z).Begun v k) : w.Begun v k ∨ v = v₀ ∧ k ∈ honest o.t.signers := by
    obtain ⟨n, u⟩ := Option.isSome_iff_exists.1 u
    rcases pnew u with ⟨u, -⟩ | ⟨k', hk, e, -⟩
    · exact .inl (by rw [Begun, u]; rfl)
    · cases e; exact .inr ⟨rfl, hk⟩
  have here (k) (hk : k ∈ honest o.t.signers) : (w.commenced v₀ bs ps N z).Begun v₀ k := let ⟨n, u, _⟩ := lp.phase k hk; by rw [Begun]; exact u ▸ rfl
  have fed {v k X} (hk : k ∉ G.corrupt) (u : X ≠ [] → w.Begun v k ∧ X <:+ w.fedX (v, k)) : X ≠ [] → (w.commenced v₀ bs ps N z).Begun v k ∧ X <:+ (w.commenced v₀ bs ps N z).fedX (v, k) :=
    fun n => ⟨(bold hk (u n).1).1, by simp only [commenced, if_neg (bold hk (u n).1).2]; exact (u n).2⟩
  have back {c p} (u : bs.lookup c = some p) : w.B.base.lookup c = some p ∧ (∀ k ∈ honest o.t.signers, c ≠ (o.x.rid, k)) ∨
      ∃ k ∈ honest o.t.signers, c = (o.x.rid, k) ∧ p = { (f k).1 with ready := true } := by
    by_cases e : ∃ k ∈ honest o.t.signers, c = (o.x.rid, k)
    · obtain ⟨k, hk, rfl⟩ := e
      exact .inr ⟨k, hk, rfl, Option.some.inj (u.symm.trans (lp.base k hk).1)⟩
    · exact .inl ⟨(lp.base' c fun k hk e' => e ⟨k, hk, e'⟩).symm.trans u, fun k hk e' => e ⟨k, hk, e'⟩⟩
  have back' {c p} (u : bs.lookup c = some p) : ∃ p₀, w.B.base.lookup c = some p₀ ∧ p₀.load = p.load :=
    (back u).elim (fun u => ⟨p, u.1, rfl⟩) fun ⟨k, hk, e, e'⟩ => ⟨_, e ▸ (hf k hk).1, by rw [e']⟩
  have lt {c n} (u : w.B.phases.lookup c = some n) : n < w.z.2.runs.length := ph.below c n u
  have scr (k) (hk : k ∈ honest o.t.signers) : (phaseAt (formOf W) (ora w.g) o.t (f k).2.2.1 ts msg []).2.transcript =
      ⟨o.t.afterCommit, { request := (ts, msg) } :: (f k).2.2.1.transcript.past⟩ := by
    have ld := (hf k hk).2.1.loaded
    rw [(phase_stage ld ⟨_, (phase_nil ld).1⟩).2.2.2.1, ld.2.1]; rfl
  refine ⟨bs, ps, N, z, e, ⟨{ st with tidy := lp.good, room := ?_, caps := ?_, signed := fun τ mτ S key k ts' m' past e ne' => ?_ }, { nm with },
    { so with logged := ?_, game := ?_, once := ?_ }, { sl with }, { rc with }, { tg with true := fun v j y hj u => ?_ },
    { ph with begun := fun v j n hj u => ?_, apart := fun c c' n u u' => ?_, loads := fun c p n u ld => ?_, below := fun c n u => ?_ },
    { rn with base := fun rid j p hj u => ?_, dealt := fun c => ?_, roots := fun rid t root u => ?_, based := fun rid j p u => ?_ }, fun j hj q => ?_⟩, here i (online_honest.2 hi), fun _ _ => bold⟩
  · have := st.room; have : min G.n 256 * m ≤ min G.n 256 * (m + 1) := Nat.mul_le_mul_left _ (Nat.le_succ m)
    have : OnBytes.Core.spent z.2 ≤ OnBytes.Core.spent w.z.2 + 32 := Finset.sup_le fun F _ => (lp.met F).trans
      (Nat.add_le_add (Finset.le_sup (f := fun F => OnBytes.Core.spentBy F w.z.2) (mem_univ F)) (by split_ifs <;> omega))
    show z.1.runs.length + _ ≤ _ ∧ leaders z.1 1 + _ ≤ _ ∧ OnBytes.Core.spent z.2 + _ ≤ _
    rw [lp.early]; omega
  · show leaders z.1 0 ≤ _ ∧ leaders z.1 2 ≤ _
    rw [lp.early]; exact st.caps
  · rcases lp.new τ mτ with u | u | ⟨k, hk, rfl⟩
    · exact st.signed τ u S key k ts' m' past e ne'
    · exact (ne' (u ⟨S, key, k, by rw [e]⟩ _ (by rw [e]; rfl))).elim
    · obtain ⟨-, st', -, xk, hd, Hk, -, -, bk, et, -⟩ := hf k hk
      obtain ⟨q, eq⟩ := st'.rooted
      have e' : (⟨o.t.afterCommit, { request := (ts, msg) } :: (q ++ [firstOf root o.x.rid])⟩ : Transcript G) = _ := Eq.trans (by
        simp only [opener, scr k hk, rooted, eq, ← List.cons_append, List.dropLast_concat]) e
      obtain ⟨e₁, e₂⟩ := Transcript.mk.inj e'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Broadcast.request (List.cons.inj e₂).1)
      rw [← et] at e₁
      exact ⟨h.stored_at bk.1 bk.2.2.1 (signers_sub bk.2.2.2.1) e₁, (ph.opened k v₀ _ _ _ _ _ _ bk (all k (online_honest.1 hk))).1 _ _ _ e₁⟩
  · have := so.logged
    simp only [commenced, lp.stored]; exact this
  · have := so.game
    simp only [commenced, lp.stored]; exact this
  · have := so.once
    simp only [commenced, lp.stored]; exact this
  · exact (tg.true v j y hj u).imp (fun ⟨x, H, p₁, p₂, p₃, p₄, p₅⟩ => ⟨x, H, p₁, p₂, p₃, p₄, fun a b c => let ⟨root, q₁, q₂⟩ := p₅ a b c
      ⟨root, q₁, OnBytes.Core.tagAt.mono q₂ (by rewrite [show (commenced ..).z = z from rfl, lp.early]; exact List.Subset.refl _) lp.tags⟩⟩) fun ⟨v₁, x, th, H, a, ts, msg, X, p₁, p₂, p₃, p₄, p₅⟩ =>
      ⟨v₁, x, th, H, a, ts, msg, X, p₁, p₂, p₃, p₄, fed hj p₅⟩
  · rcases pnew u with ⟨u', n'⟩ | ⟨k, hk, e', -⟩
    · obtain ⟨x, th, H, a, ts, msg, root, p₁, p₂, p₃, ⟨a', p₄, p₅⟩, p₆⟩ := ph.begun v j n hj u'
      have ef : (w.commenced v₀ bs ps N z).fedX (v, j) = w.fedX (v, j) := if_neg (n' hj)
      refine ⟨x, th, H, a, ts, msg, root, p₁, p₂, fun k hk => ⟨(bold (mem_sdiff.1 hk).2 (p₃ k hk).1).1, (p₃ k hk).2⟩, ⟨a', ?_, by rw [ef]; exact p₅⟩, fun X s => ?_⟩
      · exact (lp.late n (lt u') fun k hk e => (ldk k hk).2.1 _ (e ▸ u')).trans p₄
      · rw [ef] at s ⊢
        obtain ⟨v', y, q₁, q₂, q₃, q₄, q₅⟩ := p₆ X s
        exact ⟨v', y, q₁, q₂, q₃, fun s ms e => lp.tags (q₄ s ms e), q₅⟩
    · cases e'
      obtain ⟨-, st', -, xk, hd, Hk, -, -, bk, et, ek, -⟩ := hf j hk
      obtain ⟨n', u', -, lt', tg'⟩ := lp.phase j hk
      cases u.symm.trans u'
      have ef : (w.commenced v₀ bs ps N z).fedX (v₀, j) = [] := if_pos rfl
      refine ⟨xk, th, _, _, ts, msg, root, bk, by rw [ek, et]; exact rt, fun k hk => ⟨here k (online_honest.2 (et ▸ hk)), all k (et ▸ hk)⟩,
        by rw [ef, ek, P, et]; exact lt', fun X s => ?_⟩
      rw [ef] at s ⊢
      obtain rfl := List.suffix_nil.1 s
      obtain ⟨y, sy⟩ := Option.isSome_iff_exists.1 (all j (online_honest.1 hk))
      have ey : y = {} := by
        rcases tg.true v₀ j y hj sy with ⟨x₀, H₀, a₀, -⟩ | ⟨v₁, x₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, s₀, -⟩
        · exact (a₀.ne_led A op .first).elim
        obtain ⟨rfl, rfl, rfl, rfl, e₅⟩ := Led.unique A b₀.opens op ld .first
        obtain rfl : X = [] := List.length_eq_zero_iff.1 ((commons_length ..).symm.trans (congrArg List.length e₅))
        exact Response.sent.inj (s₀.symm.trans (phase_nil b₀.form.1).1)
      subst ey
      exact ⟨v₀, {}, .first, sy, (phase_nil bk.form.1).1, fun _ _ _ => by rw [ek, P, et]; exact tg', fun e s => by simp at s⟩
  · rcases pnew u with ⟨v, -⟩ | ⟨k, hk, rfl, le⟩ <;> rcases pnew u' with ⟨v', -⟩ | ⟨k', hk', rfl, le'⟩
    exacts [ph.apart _ _ _ v v', ((lt v).not_ge le').elim, ((lt v').not_ge le).elim, by rw [lp.apart k hk k' hk' (u.trans u'.symm)]]
  · obtain ⟨p₀, u₀, e₀⟩ := back' u
    obtain ⟨l₁, l₂, l₃⟩ := ph.loads c p₀ n u₀ (e₀.trans ld)
    refine ⟨l₁.trans_le lp.grow, fun c' v => (pnew v).elim (fun v => l₂ c' v.1) fun ⟨_, _, _, le⟩ => l₁.not_ge le, fun c' p' v v' => ?_⟩
    obtain ⟨p₁, u₁, e₁⟩ := back' v
    exact l₃ c' p₁ u₁ (e₁.trans v')
  · rcases pnew u with ⟨v, -⟩ | ⟨k, hk, rfl, -⟩
    · exact (lt v).trans_le lp.grow
    · obtain ⟨n', u', -, ⟨_, l, -⟩, -⟩ := lp.phase k hk
      cases u.symm.trans u'; exact (List.getElem?_eq_some_iff.1 l).1
  · rcases back u with ⟨u', off⟩ | ⟨k, hk, e', rfl⟩
    · obtain ⟨x', root', v', H', p₁, p₂, p₃, p₄, p₅, p₅', p₆⟩ := rn.base rid j p hj u'
      refine ⟨x', root', v', H', p₁, p₂, p₃, p₄, p₅, p₅', fun f => ?_⟩
      obtain ⟨q₁, q₂, q₂', q₃, q₄⟩ := p₆ f
      have other {v₁ x₁ th₁ H₁ a₁ ts₁ m₁} (b₁ : w.Began j v₁ x₁ th₁ H₁ a₁ ts₁ m₁) (bn : (w.commenced v₀ bs ps N z).Begun v₁ j) (e : x₁.x.rid = rid) : w.Begun v₁ j :=
        (bnew bn).resolve_right fun ⟨e₁, hk⟩ => off j hk (by subst e₁; exact congrArg (·, j) (‹x₁.x.rid = rid›.symm.trans (b.alike A T b₁).2.2.2.2.1))
      have mir {r₁ sp mm} (mi : Mirror w.z r₁ sp p mm) : Mirror z r₁ sp p mm := OnBytes.Core.Mirror.same mi lp.early fun c hc =>
        lp.late c (ph.loads _ _ _ u' hc).1 fun k hk e => off k hk ((ldk k hk).2.2 _ _ u' (e ▸ hc))
      refine ⟨q₁, q₂, q₂', q₃, ?_⟩
      by_cases bt : ¬ isBatch x'.t
      · rw [if_pos bt] at q₄ ⊢
        refine ⟨q₄.1, ?_⟩
        have q₅ := q₄.2
        by_cases c₁ : H' = []
        · rw [if_pos c₁] at q₅ ⊢
          exact mir q₅
        rw [if_neg c₁] at q₅ ⊢
        by_cases c₂ : rid ∈ w.B.stored ∧ Writes x'.t j
        · rw [if_pos c₂] at q₅
          obtain ⟨r', v₂, y, s₁, s₂, s₃, s₄⟩ := q₅
          exact (if_pos c₂).mpr ⟨r', v₂, y, s₁, by rw [show (commenced ..).z = z from rfl, lp.stored]; exact s₂, s₃, mir s₄⟩
        · rw [if_neg c₂] at q₅; exact (if_neg c₂).mpr (mir q₅)
      rw [if_neg bt] at q₄ ⊢
      split_ifs at q₄ ⊢
      · obtain ⟨r', list, th', s₁, s₂, s₃, s₄, v₅, ts₅, m₅, s₅, s₆⟩ := q₄
        refine ⟨r', list, th', s₁, s₂, fun v₁ x₁ th₁ H₁ a₁ ts₁ m₁ b₁ bn e => s₃ _ _ _ _ _ _ _ b₁ (other b₁ bn e) e, ?_, v₅, ts₅, m₅, (bold hj s₅).1, s₆⟩
        refine (congrArg (Mirror z _ · p _) (funext fun τ => propext ⟨fun ⟨v₁, ts₁, m₁, y₁, y₂, y₃⟩ => ⟨v₁, ts₁, m₁, ?_, y₂, y₃⟩,
          fun ⟨v₁, ts₁, m₁, y₁, y₂⟩ => ⟨v₁, ts₁, m₁, (bold hj y₁).1, y₂⟩⟩)).mpr (mir s₄)
        refine (bnew y₁).resolve_right fun ⟨e₁, hk⟩ => off j hk ?_
        subst e₁
        obtain rfl : th' = th := by have := A.eq y₂ op; cases this; rfl
        obtain ⟨-, -, -, e, H₀, rfl, -⟩ := b.form
        obtain ⟨td, -, l₀, vw⟩ := b.1.tail
        rw [(Hashed.view.inj (A.eq vw s₁)).1] at td
        rw [← p₄, (p₃.across A td).2.1]
      · exact ⟨fun v₁ x₁ th₁ H₁ a₁ ts₁ m₁ b₁ bn e => q₄.1 _ _ _ _ _ _ _ b₁ (other b₁ bn e) e, mir q₄.2⟩
    · cases e'
      obtain ⟨-, st', sp, xk, hd, Hk, vk, list, bk, et, ek, s₁, s₂, s₃, s₃', s₄, s₅, s₆, s₇, s₈, s₉⟩ := hf j hk
      refine ⟨xk, root, vk, Hk, et ▸ rt, s₁, s₂, ek, s₃, s₃', fun _ => ⟨s₄, s₅, wrote_batch bk.2.2.1, s₈, ?_⟩⟩
      rw [if_neg (not_not.2 bk.2.2.1), if_pos rfl]
      have ph' : (w.A xk ((r, 0, th) :: Hk)).2.phases 0 = some (f j).2.2.1 := (congrArg (·.2.phases 0) s₇).trans bk.2.2.2.2.2.1
      refine ⟨r, list, th, s₆, (congrArg (ready ·.2) s₇).trans bk.2.2.2.2.2.2.1, fun v₁ x₁ th₁ H₁ a₁ ts₁ m₁ b₁ bn e =>
        (bnew bn).elim (fun bn => s₉ _ _ _ _ _ _ _ b₁ bn e) fun ⟨e₁, _⟩ => by subst e₁; exact (b.alike A T b₁).1, ?_, v₀, ts, msg, here j hk, op⟩
      obtain ⟨-, a', l₁, l₂⟩ := lp.base j hk
      have : Mirror z (firstOf root o.x.rid) (fun n => (f j).2.2.2 n ∨ n ∈ ts) { (f j).1 with ready := true } (w.A xk ((r, 0, th) :: Hk)).2 := by
        simp only [OnBytes.Core.Mirror, ph']; exact ⟨_, st'.load, a', l₁, l₂⟩
      refine (congrArg (Mirror z _ · _ _) (funext fun τ => propext ⟨fun u => ?_, fun u => ?_⟩)).mpr this
      · obtain ⟨v₁, ts₁, m₁, y₁, y₂, y₃⟩ := u
        refine (bnew y₁).imp (fun y₁ => (sp τ).2 ⟨v₁, ts₁, m₁, y₁, y₂, y₃⟩) fun ⟨e₁, _⟩ => ?_
        subst e₁
        have := A.eq y₂ op; cases this; exact y₃
      · exact u.elim (fun u => let ⟨v₁, ts₁, m₁, y₁, y₂⟩ := (sp τ).1 u; ⟨v₁, ts₁, m₁, (bold hj y₁).1, y₂⟩) fun u => ⟨v₀, ts, msg, here j hk, op, u⟩
  · refine (rn.dealt c).trans ?_
    show _ ↔ (bs.lookup c).isSome
    by_cases e : ∃ k ∈ honest o.t.signers, c = (o.x.rid, k)
    · obtain ⟨k, hk, rfl⟩ := e
      rw [(hf k hk).1, (lp.base k hk).1]; exact Iff.rfl
    · rw [lp.base' c fun k hk e' => e ⟨k, hk, e'⟩]
  · have := rn.roots rid t root u
    simp only [Rooted, Tabled, commenced, lp.early] at this ⊢; exact this
  · rcases back u with ⟨u', -⟩ | ⟨k, hk, e', rfl⟩
    · exact rn.based rid j p u'
    · cases e'; exact rn.based _ _ (f j).1 (hf j hk).1
  · exact (pr j hj q).imp_right fun ⟨c, c', p₁, p₂, p₃, p₄, p₄', p₅, p₅', p₆⟩ => ⟨c, c', p₁, p₂, p₃, p₄, p₄', p₅, p₅', fun l => (p₆ l).imp_right
      fun ⟨x, H, q₀, q₀', q₀'', q₁, q₂, q₃, q₄, q₅, q₆⟩ => ⟨x, H, q₀, q₀', q₀'', q₁, q₂, q₃, q₄, q₅, q₆.imp_right fun ⟨r₀, r₁, r₂, r₃, b, spent, r₄, r₅, r₆⟩ =>
        ⟨r₀, r₁, r₂, r₃, b, spent, r₄, r₅, fun k => (r₆ k).imp_right fun ⟨c, ts, msg, s₁, s₂, s₃, s₄⟩ =>
          ⟨c, ts, msg, s₁, s₂, s₃, s₄.imp_right fun ⟨X, y, u₁, u₂, u₃, u₄, u₅⟩ => ⟨X, y, u₁, u₂, u₃, u₄, fed hj u₅⟩⟩⟩⟩⟩
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
