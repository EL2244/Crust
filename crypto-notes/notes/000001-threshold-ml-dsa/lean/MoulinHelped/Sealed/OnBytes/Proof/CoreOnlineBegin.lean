import MoulinHelped.Sealed.OnBytes.Proof.CoreOnlineAhead
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i j g : Party G} {t : Task G} {x : Sown G} {v₀ th : Dig} {H : Hist G} {a : Phase G} {ts : List ℕ} {msg : Bytes}

theorem online_honest {s : Finset (Party G)} : j ∈ honest s ↔ j ∈ s \ G.corrupt := mem_sort _
theorem Mirror.same {z z' : GameState G} {r₁ κ spent p} {m : Memory G} (h : Mirror z r₁ t κ spent p m) (e : z'.1 = z.1)
    (e' : ∀ c ∈ p.load, z'.2.runs[c]? = z.2.runs[c]?) : Mirror z' r₁ t κ spent p m := by
  unfold Mirror at h ⊢
  split at h
  · rwa [e]
  · obtain ⟨c, hc, a', h₁, h₂⟩ := h; exact ⟨c, hc, a', by rw [Option.mem_def, e' c hc]; exact h₁, h₂⟩
  · exact h
theorem Waits.same {z z' : GameState G} {r₁ b n d y} (h : Waits z r₁ b n d y) (e : z'.2.runs[n]? = z.2.runs[n]?) (e' : z'.2.fast = z.2.fast) : Waits z' r₁ b n d y := by
  unfold Waits at h ⊢; rwa [e, e']
namespace Both
theorem Quick.same {z : GameState G} {root n} (h : w.Quick v₀ j t x a ts msg root n) (e : z.2.runs[n]? = w.z.2.runs[n]?) (e' : z.2.fast = w.z.2.fast) :
    ({ w with z := z } : Both D).Quick v₀ j t x a ts msg root n :=
  let ⟨⟨v, b, q₁, q₂, q₃, q₄, q₅, q₆⟩, q₇⟩ := h
  ⟨⟨v, b, q₁, q₂, q₃, q₄, q₅, fun l => let ⟨π, r₁, r₂, r₃⟩ := q₆ l; ⟨π, r₁, r₂.same e e', r₃⟩⟩, q₇⟩
/-- The phase with the first hash v₀ has begun in the game. -/
def commenced (w : Both D) (v₀ : Dig) (bs : List ((Dig × Party G) × Base G)) (ps : List ((Dig × Party G) × ℕ)) (z : GameState G) : Both D :=
  { w with B := { w.B with base := bs, phases := ps }, z := z, fedX := fun c => if c.1 = v₀ then [] else w.fedX c }
theorem Inv.begin (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (A : Apart w.s.seen) (b : w.Began i false v₀ t x th H a ts msg)
    (all : ∀ k ∈ t.holders \ G.corrupt, (w.B.said.lookup (v₀, k)).isSome) (hg : g ∈ t.signers \ G.corrupt) (ln : w.Line g x.rid) (nb : ¬ w.Begun v₀ i)
    {pc : Proc G} (c₁ : pc.rid = x.rid) (c₂ : pc.past = H.map (·.1)) :
    ∃ bs ps z, (∀ c : Books D, c.base = w.B.base → c.phases = w.B.phases →
      acts w.g (forIn (honest t.holders) PUnit.unit (beginOne D pc v₀ (ts, msg))) c (w.z, w.u) =
        .pure ((⟨⟩, { c with base := bs, phases := ps }), z, w.u)) ∧ (w.commenced v₀ bs ps z).Inv m ∧ (w.commenced v₀ bs ps z).Begun v₀ i ∧
      ∀ v k, w.Begun v k → (w.commenced v₀ bs ps z).Begun v k ∧ v ≠ v₀ := by
  have hi : i ∈ t.holders \ G.corrupt := mem_sdiff.2 ⟨b.2.2.1, b.1.2.1⟩
  have o := b.2.2.2.2.2.2.2.2
  obtain ⟨root, rt⟩ : ∃ root, w.B.roots.lookup x.rid = some (t, root) := by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 (b.1.1 ▸ b.2.2.2.1.1))
    obtain ⟨t₂, root, x₂, v₂, H₂, r₁, -, r₃, r₄, -⟩ := h.runs.base _ i p hp
    exact ⟨root, by rw [r₁, (r₃.2.2.2.rid A b.1.2.2.2 r₄).1]⟩
  generalize er : (H.map Prod.fst).headD {} = r
  have ah (k) (hk : k ∈ honest t.holders) : ∃ y : Base G × ℕ × Phase G × (ℕ → Prop), w.Ahead false t root x.rid v₀ th r ts msg k y.1 y.2.1 y.2.2.1 y.2.2.2 :=
    let ⟨p, c, a, s, u⟩ := h.ahead A b all hg ln nb rt (online_honest.1 hk); ⟨(p, c, a, s), er ▸ u⟩
  obtain ⟨y₀, -⟩ := ah i (online_honest.2 hi)
  let f (k : Party G) := if hk : k ∈ honest t.holders then (ah k hk).choose else y₀
  have hf (k) (hk : k ∈ honest t.holders) : w.Ahead false t root x.rid v₀ th r ts msg k (f k).1 (f k).2.1 (f k).2.2.1 (f k).2.2.2 := by
    simp only [f, dif_pos hk]; exact (ah k hk).choose_spec
  clear_value f
  obtain ⟨-, ne, le, up, -⟩ := h.phases.opened i false v₀ _ _ _ _ _ _ _ b (all i hi)
  have rq : r.request.1 = [] := by
    obtain ⟨-, -, -, e, H₀, rfl, -⟩ := b.shape
    rw [← er]; exact (b.2.1 e H₀ rfl).2.1
  obtain ⟨st, sl, rc, tg, ph, rn, pd, pr⟩ := id h
  have ldk (k) (hk : k ∈ honest t.holders) := ph.loads _ _ _ (hf k hk).1 (hf k hk).2.1.load
  obtain ⟨bs, ps, z, e, lp⟩ := begin_all (D := D) (u := w.u) (v := v₀) (msg := msg) (p := fun k => (f k).1) (c := fun k => (f k).2.1) (a := fun k => (f k).2.2.1)
    (spent := fun k => (f k).2.2.2) hG sd rq ne up c₁ (by rw [c₂]; exact er) (honest t.holders) (sort_nodup ..)
    (fun k hk k' hk' e => (Prod.mk.inj ((ldk k' hk').2.2 _ _ (hf k hk).1 (by rw [← e]; exact (hf k hk).2.1.load))).2) st.good st.keep
    (fun k hk => ⟨(hf k hk).1, (hf k hk).2.1⟩) (by have := st.room.2.2; split_ifs <;> omega)
  have nb' := h.none_begun A b nb
  have pold {c : Dig × Party G} (n : c.1 ≠ v₀) : ps.lookup c = w.B.phases.lookup c := lp.phase' c fun k _ e => n (by rw [e])
  have pnew {c n} (u : ps.lookup c = some n) : w.B.phases.lookup c = some n ∧ c.1 ≠ v₀ ∨ ∃ k ∈ honest t.holders, c = (v₀, k) ∧ w.z.2.runs.length ≤ n := by
    by_cases e : ∃ k ∈ honest t.holders, c = (v₀, k)
    · obtain ⟨k, hk, rfl⟩ := e
      obtain ⟨n', u', le, -⟩ := lp.phase k hk
      cases u.symm.trans u'; exact .inr ⟨k, hk, rfl, le⟩
    · have u' := (lp.phase' c fun k hk e' => e ⟨k, hk, e'⟩).symm.trans u
      exact .inl ⟨u', fun e' => nb' c.2 (by rw [Begun, ← e', u']; rfl)⟩
  have bold {v k} (u : w.Begun v k) : (w.commenced v₀ bs ps z).Begun v k ∧ v ≠ v₀ :=
    have n : v ≠ v₀ := fun e => nb' k (e ▸ u); ⟨(congrArg Option.isSome (pold (c := (v, k)) n)).trans u, n⟩
  have bnew {v k} (u : (w.commenced v₀ bs ps z).Begun v k) : w.Begun v k ∨ v = v₀ ∧ k ∈ honest t.holders := by
    obtain ⟨n, u⟩ := Option.isSome_iff_exists.1 u
    rcases pnew u with ⟨u, -⟩ | ⟨k', hk, e, -⟩
    · exact .inl (by rw [Begun, u]; rfl)
    · cases e; exact .inr ⟨rfl, hk⟩
  have here (k) (hk : k ∈ honest t.holders) : (w.commenced v₀ bs ps z).Begun v₀ k := let ⟨n, u, _⟩ := lp.phase k hk; by rw [Begun]; exact u ▸ rfl
  have fed {v k X} (u : X ≠ [] → w.Begun v k ∧ X <:+ w.fedX (v, k)) : X ≠ [] → (w.commenced v₀ bs ps z).Begun v k ∧ X <:+ (w.commenced v₀ bs ps z).fedX (v, k) :=
    fun n => ⟨(bold (u n).1).1, by simp only [commenced, if_neg (bold (u n).1).2]; exact (u n).2⟩
  have back {c p} (u : bs.lookup c = some p) : w.B.base.lookup c = some p ∧ (∀ k ∈ honest t.holders, c ≠ (x.rid, k)) ∨
      ∃ k ∈ honest t.holders, c = (x.rid, k) ∧ ∃ T, p = { (f k).1 with ready := true, term := T } := by
    by_cases e : ∃ k ∈ honest t.holders, c = (x.rid, k)
    · obtain ⟨k, hk, rfl⟩ := e
      exact let ⟨T, e, _⟩ := lp.base k hk; .inr ⟨k, hk, rfl, T, Option.some.inj (u.symm.trans e)⟩
    · exact .inl ⟨(lp.base' c fun k hk e' => e ⟨k, hk, e'⟩).symm.trans u, fun k hk e' => e ⟨k, hk, e'⟩⟩
  have back' {c p} (u : bs.lookup c = some p) : ∃ p₀, w.B.base.lookup c = some p₀ ∧ p₀.load = p.load :=
    (back u).elim (fun u => ⟨p, u.1, rfl⟩) fun ⟨k, hk, e, _, e'⟩ => ⟨_, e ▸ (hf k hk).1, by rw [e']⟩
  have lt {c n} (u : w.B.phases.lookup c = some n) : n < w.z.2.runs.length := (ph.begun c.1 c.2 n u).1
  have scr (k) (hk : k ∈ honest t.holders) : (phaseAt D (ora w.g) t (armed w.g w.K t k x.rid (f k).2.2.1) ts msg []).2.transcript =
      ⟨t.afterCommit, { request := (ts, msg) } :: (f k).2.2.1.transcript.past⟩ := by
    have ld := (hf k hk).2.1.loaded
    rw [(phase_stage ld ⟨_, (phase_nil ld).1⟩).2.2.2.1, ld.2.1]; rfl
  refine ⟨bs, ps, z, e, ⟨⟨st.1, st.2, st.3, st.4, st.5, lp.stored ▸ st.6, lp.good, ?_, st.9, st.10, st.11, st.12, fun τ mτ S key k ts' m' f' past e ne' => ?_,
      lp.fast ▸ st.pads, fun y u => (st.waits y (lp.fast ▸ u)).trans_le lp.grow⟩,
    { sl with }, { rc with }, { tg with true := fun v j y u => ?_ }, { ph with begun := fun v j n u => ?_, apart := fun c c' n u u' => ?_, loads := fun c p n u ld => ?_ },
    ⟨fun rid j p u => ?_, fun c => ?_, fun rid t root u => ?_, rn.once⟩, { pd with closed := fun v j y u c => (bold (pd.closed v j y u c)).1 }, fun j hj q => ?_⟩, here i (online_honest.2 hi), fun _ _ => bold⟩
  · have := st.room; have := lp.met; have : min G.n 128 * m ≤ min G.n 128 * (m + 1) := Nat.mul_le_mul_left _ (Nat.le_succ m)
    show z.1.runs.length + _ ≤ _ ∧ leads z.1 + _ ≤ _ ∧ z.2.attemptsSpent + _ ≤ _
    rw [lp.early]; split_ifs at * <;> omega
  · rcases lp.new τ mτ with u | u | ⟨k, hk, rfl⟩
    · exact st.signed τ u S key k ts' m' f' past e ne'
    · exact (ne' (u ⟨S, key, k, by rw [e]⟩ _ (by rw [e]; rfl))).elim
    · obtain ⟨-, st', -, xk, hd, Hk, -, -, bk, -⟩ := hf k hk
      obtain ⟨q, eq⟩ := st'.rooted
      have e' : (⟨t.afterCommit, { request := (ts, msg) } :: (q ++ [firstReply root x.rid])⟩ : Transcript G) = _ := Eq.trans (by
        simp only [opener, scr k hk, rooted, eq, ← List.cons_append, List.dropLast_concat]) e
      obtain ⟨e₁, e₂⟩ := Transcript.mk.inj e'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Broadcast.request (List.cons.inj e₂).1)
      refine ⟨st.kept ▸ kept_of bk.1.2.2.1 e₁, ?_⟩
      rw [e]; dsimp only; rw [← e₁, after_signers]
      exact fun sg => (ph.opened k false v₀ _ _ _ _ _ _ _ bk (all k (online_honest.1 hk))).1 sg _ _ _ e₁
  · exact (tg.true v j y u).imp (fun ⟨t, x, H, p₁, p₂, p₃, p₄, p₅⟩ => ⟨t, x, H, p₁, p₂, p₃, p₄, fun a b => let ⟨root, q₁, q₂⟩ := p₅ a b
      ⟨root, q₁, q₂.mono (by rewrite [show (commenced ..).z = z from rfl, lp.early]; exact List.Subset.refl _) lp.tags⟩⟩) fun ⟨v₁, t, x, th, H, a, ts, msg, X, p₁, p₂, p₃, p₄, p₅⟩ =>
      ⟨v₁, t, x, th, H, a, ts, msg, X, p₁, p₂, p₃, p₄, fed p₅⟩
  · rcases pnew u with ⟨u', n'⟩ | ⟨k, hk, e', -⟩
    · obtain ⟨p₀, f₁, t, x, th, H, a, ts, msg, root, p₁, p₂, p₃, p₄⟩ := ph.begun v j n u'
      have ef : (w.commenced v₀ bs ps z).fedX (v, j) = w.fedX (v, j) := if_neg n'
      have en := lp.late n (lt u') fun k hk e => (ldk k hk).2.1 _ (e ▸ u')
      refine ⟨p₀.trans_le lp.grow, f₁, t, x, th, H, a, ts, msg, root, p₁, p₂, fun k hk => ⟨(bold (p₃ k hk).1).1, (p₃ k hk).2⟩, ?_⟩
      cases f₁
      swap; · exact Quick.same p₄ en lp.fast
      obtain ⟨⟨a', p₄, p₅⟩, p₆⟩ := p₄
      refine ⟨⟨a', ?_, by rw [ef]; exact p₅⟩, fun X s => ?_⟩
      · exact en.trans p₄
      · rw [ef] at s ⊢
        obtain ⟨v', y, q₁, q₂, q₃, q₄, q₅⟩ := p₆ X s
        exact ⟨v', y, q₁, q₂, q₃, fun s ms e => lp.tags (q₄ s ms e), q₅⟩
    · cases e'
      obtain ⟨-, st', -, xk, hd, Hk, -, -, bk, ek, -⟩ := hf j hk
      obtain ⟨n', u', -, lt', tg', ln'⟩ := lp.phase j hk
      cases u.symm.trans u'
      have ef : (w.commenced v₀ bs ps z).fedX (v₀, j) = [] := if_pos rfl
      refine ⟨ln', false, t, xk, th, _, _, ts, msg, root, bk, ek ▸ rt, fun k hk => ⟨here k (online_honest.2 hk), all k hk⟩, by rw [ef, ek]; exact lt', fun X s => ?_⟩
      rw [ef] at s ⊢
      obtain rfl := List.suffix_nil.1 s
      obtain ⟨y, sy⟩ := Option.isSome_iff_exists.1 (all j (online_honest.1 hk))
      have ey : y = {} := by
        rcases tg.true v₀ j y sy with ⟨t₀, x₀, H₀, a₀, -⟩ | ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, s₀, -⟩
        · exact (Led.ne_tied A o .first a₀.2.2.2).elim
        obtain ⟨rfl, rfl, rfl, rfl, e₅⟩ := Led.unique A b₀.2.2.2.2.2.2.2.2 o ld .first
        obtain rfl : X = [] := List.length_eq_zero_iff.1 ((commons_length ..).symm.trans (congrArg List.length e₅))
        exact Response.sent.inj (s₀.symm.trans (phase_nil b₀.shape.1).1)
      subst ey
      exact ⟨v₀, {}, .first, sy, (phase_nil st'.loaded).1, fun _ _ _ => by rw [ek]; exact tg', fun e s => by simp at s⟩
  · rcases pnew u with ⟨v, -⟩ | ⟨k, hk, rfl, le⟩ <;> rcases pnew u' with ⟨v', -⟩ | ⟨k', hk', rfl, le'⟩
    exacts [ph.apart _ _ _ v v', ((lt v).not_ge le').elim, ((lt v').not_ge le).elim, by rw [lp.apart k hk k' hk' (u.trans u'.symm)]]
  · obtain ⟨p₀, u₀, e₀⟩ := back' u
    obtain ⟨l₁, l₂, l₃⟩ := ph.loads c p₀ n u₀ (e₀.trans ld)
    refine ⟨l₁.trans_le lp.grow, fun c' v => (pnew v).elim (fun v => l₂ c' v.1) fun ⟨_, _, _, le⟩ => l₁.not_ge le, fun c' p' v v' => ?_⟩
    obtain ⟨p₁, u₁, e₁⟩ := back' v
    exact l₃ c' p₁ u₁ (e₁.trans v')
  · rcases back u with ⟨u', off⟩ | ⟨k, hk, e', T, rfl⟩
    · obtain ⟨t', root', x', v', H', p₁, p₂, p₃, p₄, p₅, p₆⟩ := rn.base rid j p u'
      refine ⟨t', root', x', v', H', p₁, p₂, p₃, p₄, p₅, fun f => ?_⟩
      obtain ⟨q₁, q₂, q₃, q₄⟩ := p₆ f
      have other {f₁ v₁ t₁ x₁ th₁ H₁ a₁ ts₁ m₁} (b₁ : w.Began j f₁ v₁ t₁ x₁ th₁ H₁ a₁ ts₁ m₁) (bn : (w.commenced v₀ bs ps z).Begun v₁ j) (e : x₁.rid = rid) : w.Begun v₁ j :=
        (bnew bn).resolve_right fun ⟨e₁, hk⟩ => off j hk (by subst e₁; exact congrArg (·, j) (‹x₁.rid = rid›.symm.trans (b.same A b₁).2.2.2.2.1))
      have mir {κ sp mm} (mi : Mirror w.z (firstReply root' rid) t' κ sp p mm) : Mirror z (firstReply root' rid) t' κ sp p mm := mi.same lp.early fun c hc =>
        lp.late c (ph.loads _ _ _ u' hc).1 fun k hk e => off k hk ((ldk k hk).2.2 _ _ u' (e ▸ hc))
      refine ⟨q₁, q₂, q₃, ?_⟩
      split_ifs at q₄ ⊢
      · obtain ⟨r', list, th', s₁, s₂, s₀, s₃, s₄⟩ := q₄
        refine ⟨r', list, th', s₁, s₂, s₀, fun f₁ v₁ t₁ x₁ th₁ H₁ a₁ ts₁ m₁ b₁ bn e => s₃ _ _ _ _ _ _ _ _ _ b₁ (other b₁ bn e) e, ?_⟩
        refine (congrArg (Mirror z _ _ _ · p _) (funext fun τ => propext ⟨fun ⟨f₁, v₁, ts₁, m₁, y₁, y₂, y₃⟩ => ⟨f₁, v₁, ts₁, m₁, ?_, y₂, y₃⟩,
          fun ⟨f₁, v₁, ts₁, m₁, y₁, y₂⟩ => ⟨f₁, v₁, ts₁, m₁, (bold y₁).1, y₂⟩⟩)).mpr (mir s₄)
        refine (bnew y₁).resolve_right fun ⟨e₁, hk⟩ => off j hk ?_
        subst e₁
        obtain rfl : th' = th := by have := Heard.Apart.eq A y₂ o; cases this; rfl
        obtain ⟨-, -, -, e, H₀, rfl, -⟩ := b.shape
        obtain ⟨u₀, l₀, td, vw⟩ := b.1.2.2.2.tail
        cases Before.unique A ⟨_, _, vw⟩ ⟨_, _, s₁⟩
        rw [← p₄, (p₃.2.2.2.across A td).2.1]
      · exact ⟨fun f₁ v₁ t₁ x₁ th₁ H₁ a₁ ts₁ m₁ b₁ bn e => q₄.1 _ _ _ _ _ _ _ _ _ b₁ (other b₁ bn e) e, mir q₄.2⟩
    · cases e'
      obtain ⟨-, st', sp, xk, hd, Hk, vk, list, bk, ek, s₁, s₂, s₃, s₄, s₅, s₆, s₇, ph', s₈, s₉⟩ := hf j hk
      have whole {v' t' x' H'} (a₁ : w.At j t' x' v' H') (e₁ : x'.rid = x.rid) (n₁ : H' ≠ []) (g₁ : j ∈ taggers t' (H'.length + 1))
          (w₁ : w.B.Whole .view v' (taggers t' (H'.length + 1))) : x' = xk ∧ (H' <:+ Hk ∨ true = true ∧ H'.tail = Hk) :=
        (s₈ v' t' x' H' a₁ e₁ n₁ g₁ w₁).imp_right (·.imp_right fun u => ⟨rfl, u.2⟩)
      refine ⟨t, root, xk, vk, Hk, rt, s₁, s₂, ek, s₃, fun _ => ⟨s₄, s₅, fun _ _ _ _ => whole, ?_⟩⟩
      rw [if_pos rfl]
      refine ⟨r, list, th, s₆, (congrArg (ready ·.2) s₇).trans bk.2.2.2.2.2.1, fun k hk => ?_, fun f₁ v₁ t₁ x₁ th₁ H₁ a₁ ts₁ m₁ b₁ bn e =>
        (bnew bn).elim (fun bn => s₉ _ _ _ _ _ _ _ _ _ b₁ bn e) fun ⟨e₁, _⟩ => by subst e₁; exact (b.same A b₁).1, ?_⟩
      · obtain ⟨_, _, _, _, b₁⟩ := h.began_at (f := false) A o (all k (seat_of (f := false) hk))
        exact b₁.2.2.2.2.2.2.1
      obtain ⟨T', l₀, l₁⟩ := lp.base j hk
      cases u.symm.trans l₀
      have : Mirror z (firstReply root x.rid) t (lined w.g w.K j x.rid) (fun n => (f j).2.2.2 n ∨ n ∈ ts) { (f j).1 with ready := true, term := T } (w.A t xk ((r, 0) :: Hk)).2 := by
        simp only [Mirror, ph']; exact ⟨_, st'.load, l₁⟩
      refine (congrArg (Mirror z _ _ _ · _ _) (funext fun τ => propext ⟨fun u => ?_, fun u => ?_⟩)).mpr this
      · obtain ⟨f₁, v₁, ts₁, m₁, y₁, y₂, y₃⟩ := u
        refine (bnew y₁).imp (fun y₁ => (sp τ).2 ⟨f₁, v₁, ts₁, m₁, y₁, y₂, y₃⟩) fun ⟨e₁, _⟩ => ?_
        subst e₁
        have := Heard.Apart.eq A y₂ o; cases this; exact y₃
      · exact u.elim (fun u => let ⟨f₁, v₁, ts₁, m₁, y₁, y₂⟩ := (sp τ).1 u; ⟨f₁, v₁, ts₁, m₁, (bold y₁).1, y₂⟩) fun u => ⟨false, v₀, ts, msg, here j hk, o, u⟩
  · refine (rn.dealt c).trans ?_
    show _ ↔ (bs.lookup c).isSome
    by_cases e : ∃ k ∈ honest t.holders, c = (x.rid, k)
    · obtain ⟨k, hk, rfl⟩ := e
      obtain ⟨T, e, -⟩ := lp.base k hk
      rw [(hf k hk).1, e]; exact Iff.rfl
    · rw [lp.base' c fun k hk e' => e ⟨k, hk, e'⟩]
  · have := rn.roots rid t root u
    show _ ∧ _ ∧ _ ∧ (∀ j c, _ → c < z.1.runs.length) ∧ (∀ j ∈ _, (z.2.share t j).isSome → ∃ c, _ ∧ (_ → z.1.runs[c]? = _)) ∧ ∀ T ∈ z.1.tables.lookup _, _
    simp only [State.share, lp.early, lp.stored]; exact this
  · exact (pr j hj q).imp_right fun ⟨c, c', p₁, p₂, p₃, p₄, p₅, p₆⟩ => ⟨c, c', p₁, p₂, p₃, p₄, p₅, fun l => (p₆ l).imp_right fun ⟨H, q₁, q₂, q₃, q₄, q₅, q₆⟩ =>
      ⟨H, q₁, q₂, q₃, q₄, q₅, q₆.imp_right fun ⟨r₁, r₂, r₀, r₃, b, spent, r₄, r₅, r₆⟩ => ⟨r₁, r₂, r₀, r₃, b, spent, r₄, r₅, fun k => (r₆ k).imp_right
        fun ⟨c, f, ts, msg, s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈⟩ => ⟨c, f, ts, msg, s₁, s₂, s₃, s₄, s₅, s₆, s₇,
          s₈.imp_right (·.imp_right fun ⟨u₀, X, y, u₁, u₂, u₃, u₄, u₅⟩ => ⟨u₀, X, y, u₁, u₂, u₃, u₄, fed u₅⟩)⟩⟩⟩⟩
end Both
end MoulinHelped.Sealed.OnBytes.Core
