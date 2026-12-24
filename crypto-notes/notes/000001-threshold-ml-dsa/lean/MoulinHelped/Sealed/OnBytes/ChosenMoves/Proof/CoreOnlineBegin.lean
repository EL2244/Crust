import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreOnlineAhead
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
variable {w : Both W} {m : ℕ} {i j g : Party G} {o : Origin G} {v₀ th : Dig} {H : Path G} {a : Phase G} {ts : List ℕ} {msg : Bytes}

theorem copy_same {z z' : GameState G} {r₁ p} {m : Memory G} (h : Copy z r₁ p m) (e : z'.1 = z.1)
    (e' : ∀ c ∈ p.load, z'.2.runs[c]? = z.2.runs[c]?) : Copy z' r₁ p m := by
  unfold Copy at h ⊢
  split at h
  · rwa [e]
  · obtain ⟨c, hc, a', h₁, h₂⟩ := h; exact ⟨c, hc, a', by rw [Option.mem_def, e' c hc]; exact h₁, h₂⟩
  · exact h
namespace Both
theorem Quick.still {z : GameState G} {root n} (h : w.Quick v₀ j o a ts msg root n) (e : z.2.runs[n]? = w.z.2.runs[n]?) (e' : z.2.fast = w.z.2.fast) :
    ({ w with z := z } : Both W).Quick v₀ j o a ts msg root n :=
  let ⟨⟨v, b, q₁, q₂, q₃, q₄, q₅, q₆⟩, q₇⟩ := h
  ⟨⟨v, b, q₁, q₂, q₃, q₄, q₅, fun l => let ⟨π, r₁, r₂, r₃⟩ := q₆ l; ⟨π, r₁, OnBytes.Core.Waits.same r₂ e e', r₃⟩⟩, q₇⟩
/-- The phase with the first hash v₀ has begun in the game. -/
def commenced (w : Both W) (v₀ : Dig) (bs : List ((Dig × Party G) × Base G)) (ps : List ((Dig × Party G) × ℕ)) (z : GameState G) : Both W :=
  { w with B := { w.B with base := bs, phases := ps }, z := z, fedX := fun c => if c.1 = v₀ then [] else w.fedX c }
theorem Inv.stored_at (h : w.Inv m) {v S key k} (a : w.At j o v H) (b : isBatch o.t) (mj : j ∈ o.t.parties) (e : o.t.afterCommit = .batch S key k) :
    Stored w.S.log key := by
  obtain ⟨κ, hd, -⟩ := a.2.2.2.2.1
  obtain ⟨t, x, r, sh, su, pt⟩ := o
  cases t with
  | batch S₀ key₀ k₀ =>
    obtain rfl : key₀ = key := by rcases k₀ with ⟨_, _ | _, _, _⟩ <;> cases e <;> rfl
    obtain ⟨y, my, -⟩ := heldIn_mem hd mj rfl
    obtain ⟨z, mz, e⟩ := List.mem_map.1 my
    have := (h.stores.made j a.2.1 z mz).1
    rwa [e] at this
  | _ => cases b
theorem Inv.begin (hG : G.Ok) (h : w.Inv (m + 1)) (A : w.s.seen.Apart) (b : w.Began i false v₀ o th H a ts msg)
    (all : ∀ k ∈ o.t.holders \ G.corrupt, (w.B.said.lookup (v₀, k)).isSome) (hg : g ∈ o.t.signers \ G.corrupt) (ln : w.Line g o.x.rid) (nb : ¬ w.Begun v₀ i)
    {pc : Proc G} (c₁ : pc.rid = o.x.rid) (c₂ : pc.past = H.map (·.1)) :
    ∃ bs ps z, (∀ c : Books W, c.base = w.B.base → c.phases = w.B.phases →
      acts w.g (forIn (honest o.t.holders) PUnit.unit (beginOne W pc v₀ (ts, msg))) c w.σ =
        .pure ((⟨⟩, { c with base := bs, phases := ps }), w.d, z, w.u, w.used)) ∧ (w.commenced v₀ bs ps z).Inv m ∧ (w.commenced v₀ bs ps z).Begun v₀ i ∧
      ∀ v k, w.Begun v k → (w.commenced v₀ bs ps z).Begun v k ∧ v ≠ v₀ := by
  have hi : i ∈ o.t.holders \ G.corrupt := mem_sdiff.2 ⟨b.2.2.2.1, b.1.2.1⟩
  have op := b.op
  have T := h.static.seen
  obtain ⟨root, rt⟩ : ∃ root, w.B.roots.lookup o.x.rid = some (o.t, root) := by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 (b.1.1 ▸ b.2.2.2.2.1.1 (b.1.1.symm ▸ holders_sub b.2.2.2.1)))
    obtain ⟨o₂, root, v₂, H₂, r₁, -, r₃, r₄, -⟩ := h.runs.base _ i p hp
    exact ⟨root, by rw [r₁, (r₃.rid A b.1 r₄).1]⟩
  generalize er : (H.map (·.1)).headD {} = r
  have ah (k) (hk : k ∈ honest o.t.holders) : ∃ y : Base G × ℕ × Phase G × (ℕ → Prop) × Origin G, w.Ahead false o.t root o.x.rid v₀ th r ts msg k y.2.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2.1 :=
    let ⟨o₁, p, c, a, s, u⟩ := h.ahead A b all hg ln nb rt (online_honest.1 hk); ⟨(p, c, a, s, o₁), er ▸ u⟩
  obtain ⟨y₀, -⟩ := ah i (online_honest.2 hi)
  let f (k : Party G) := if hk : k ∈ honest o.t.holders then (ah k hk).choose else y₀
  have hf (k) (hk : k ∈ honest o.t.holders) : w.Ahead false o.t root o.x.rid v₀ th r ts msg k (f k).2.2.2.2 (f k).1 (f k).2.1 (f k).2.2.1 (f k).2.2.2.1 := by
    simp only [f, dif_pos hk]; exact (ah k hk).choose_spec
  clear_value f
  obtain ⟨-, ne, le, up, -⟩ := h.phases.opened i false v₀ _ _ _ _ _ _ b (all i hi)
  have rq : r.request.1 = [] := by
    obtain ⟨-, -, -, e, H₀, rfl, -⟩ := b.form
    rw [← er]; exact (b.2.1 e H₀ rfl).2.1 b.2.2.1
  obtain ⟨st, nm, so, sl, rc, tg, ph, rn, pd, pr⟩ := id h
  have ldk (k) (hk : k ∈ honest o.t.holders) := ph.loads _ _ _ (hf k hk).1 (hf k hk).2.1.load
  obtain ⟨bs, ps, z, e, lp⟩ := begin_all (W := W) (u := w.u) (us := w.used) (v := v₀) (msg := msg) (o := fun k => (f k).2.2.2.2) (p := fun k => (f k).1) (c := fun k => (f k).2.1) (a := fun k => (f k).2.2.1)
    (spent := fun k => (f k).2.2.2.1) hG rq ne up c₁ (by rw [c₂]; exact er) (honest o.t.holders) (sort_nodup ..)
    (fun k hk k' hk' e => (Prod.mk.inj ((ldk k' hk').2.2 _ _ (hf k hk).1 (by rw [← e]; exact (hf k hk).2.1.load))).2) st.tidy
    (fun k hk => ⟨(hf k hk).1, (hf k hk).2.1⟩) (by have := st.room.2.2; split_ifs <;> omega)
  have nb' := h.none_begun A b nb
  have pold {c : Dig × Party G} (n : c.1 ≠ v₀) : ps.lookup c = w.B.phases.lookup c := lp.phase' c fun k _ e => n (by rw [e])
  have pnew {c n} (u : ps.lookup c = some n) : w.B.phases.lookup c = some n ∧ c.1 ≠ v₀ ∨ ∃ k ∈ honest o.t.holders, c = (v₀, k) ∧ w.z.2.runs.length ≤ n := by
    by_cases e : ∃ k ∈ honest o.t.holders, c = (v₀, k)
    · obtain ⟨k, hk, rfl⟩ := e
      obtain ⟨n', u', le, -⟩ := lp.phase k hk
      cases u.symm.trans u'; exact .inr ⟨k, hk, rfl, le⟩
    · have u' := (lp.phase' c fun k hk e' => e ⟨k, hk, e'⟩).symm.trans u
      exact .inl ⟨u', fun e' => nb' c.2 (by rw [Begun, ← e', u']; rfl)⟩
  have bold {v k} (u : w.Begun v k) : (w.commenced v₀ bs ps z).Begun v k ∧ v ≠ v₀ :=
    have n : v ≠ v₀ := fun e => nb' k (e ▸ u); ⟨(congrArg Option.isSome (pold (c := (v, k)) n)).trans u, n⟩
  have bnew {v k} (u : (w.commenced v₀ bs ps z).Begun v k) : w.Begun v k ∨ v = v₀ ∧ k ∈ honest o.t.holders := by
    obtain ⟨n, u⟩ := Option.isSome_iff_exists.1 u
    rcases pnew u with ⟨u, -⟩ | ⟨k', hk, e, -⟩
    · exact .inl (by rw [Begun, u]; rfl)
    · cases e; exact .inr ⟨rfl, hk⟩
  have here (k) (hk : k ∈ honest o.t.holders) : (w.commenced v₀ bs ps z).Begun v₀ k := let ⟨n, u, _⟩ := lp.phase k hk; by rw [Begun]; exact u ▸ rfl
  have fed {v k X} (u : X ≠ [] → w.Begun v k ∧ X <:+ w.fedX (v, k)) : X ≠ [] → (w.commenced v₀ bs ps z).Begun v k ∧ X <:+ (w.commenced v₀ bs ps z).fedX (v, k) :=
    fun n => ⟨(bold (u n).1).1, by simp only [commenced, if_neg (bold (u n).1).2]; exact (u n).2⟩
  have back {c p} (u : bs.lookup c = some p) : w.B.base.lookup c = some p ∧ (∀ k ∈ honest o.t.holders, c ≠ (o.x.rid, k)) ∨
      ∃ k ∈ honest o.t.holders, c = (o.x.rid, k) ∧ ∃ T, p = { (f k).1 with ready := true, term := T } := by
    by_cases e : ∃ k ∈ honest o.t.holders, c = (o.x.rid, k)
    · obtain ⟨k, hk, rfl⟩ := e
      exact let ⟨T, e, _⟩ := lp.base k hk; .inr ⟨k, hk, rfl, T, Option.some.inj (u.symm.trans e)⟩
    · exact .inl ⟨(lp.base' c fun k hk e' => e ⟨k, hk, e'⟩).symm.trans u, fun k hk e' => e ⟨k, hk, e'⟩⟩
  have back' {c p} (u : bs.lookup c = some p) : ∃ p₀, w.B.base.lookup c = some p₀ ∧ p₀.load = p.load :=
    (back u).elim (fun u => ⟨p, u.1, rfl⟩) fun ⟨k, hk, e, _, e'⟩ => ⟨_, e ▸ (hf k hk).1, by rw [e']⟩
  have lt {c n} (u : w.B.phases.lookup c = some n) : n < w.z.2.runs.length := (ph.begun c.1 c.2 n u).1
  have scr (k) (hk : k ∈ honest o.t.holders) : (phaseAt (formOf W) (ora w.g) o.t (armed w.g w.K (f k).2.2.2.2 (f k).2.2.1) ts msg []).2.transcript =
      ⟨o.t.afterCommit, { request := (ts, msg) } :: (f k).2.2.1.transcript.past⟩ := by
    have ld := (hf k hk).2.1.loaded
    rw [(phase_stage ld ⟨_, (phase_nil ld).1⟩).2.2.2.1, ld.2.1]; rfl
  refine ⟨bs, ps, z, e, ⟨{ st with
      tidy := lp.good, room := ?_, caps := ?_, signed := fun τ mτ S key k ts' m' f' past e ne' => ?_
      pads := lp.fast ▸ st.pads, waits := fun y u => (st.waits y (lp.fast ▸ u)).trans_le lp.grow }, { nm with },
    { so with game := ?_, once := ?_ }, { sl with }, { rc with }, { tg with true := fun v j y u => ?_ }, { ph with begun := fun v j n u => ?_, apart := fun c c' n u u' => ?_, loads := fun c p n u ld => ?_ },
    ⟨fun rid j p u => ?_, fun c => ?_, fun rid t root u => ?_, rn.sids, rn.once⟩, { pd with closed := fun v j y u c => (bold (pd.closed v j y u c)).1 }, fun j hj q => ?_⟩, here i (online_honest.2 hi), fun _ _ => bold⟩
  · have := st.room; have := lp.met; have : min G.n 256 * m ≤ min G.n 256 * (m + 1) := Nat.mul_le_mul_left _ (Nat.le_succ m)
    show z.1.runs.length + _ ≤ _ ∧ leaders z.1 1 + _ ≤ _ ∧ z.2.attemptsSpent + _ ≤ _
    rw [lp.early]; split_ifs at * <;> omega
  · show leaders z.1 0 ≤ _ ∧ leaders z.1 2 ≤ _
    rw [lp.early]; exact st.caps
  · rcases lp.new τ mτ with u | u | ⟨k, hk, rfl⟩
    · exact st.signed τ u S key k ts' m' f' past e ne'
    · exact (ne' (u ⟨S, key, k, by rw [e]⟩ _ (by rw [e]; rfl))).elim
    · obtain ⟨-, st', -, hd, Hk, -, -, bk, et, -⟩ := hf k hk
      obtain ⟨q, eq⟩ := st'.rooted
      have e' : (⟨o.t.afterCommit, { request := (ts, msg) } :: (q ++ [firstOf root o.x.rid])⟩ : Transcript G) = _ := Eq.trans (by
        simp only [opener, scr k hk, rooted, eq, ← List.cons_append, List.dropLast_concat]) e
      obtain ⟨e₁, e₂⟩ := Transcript.mk.inj e'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Broadcast.request (List.cons.inj e₂).1)
      refine ⟨h.stored_at bk.1 bk.2.2.1 (holders_sub bk.2.2.2.1) (et ▸ e₁), ?_⟩
      rw [e]; dsimp only; rw [← e₁, after_signers, ← et]
      exact fun sg => (ph.opened k false v₀ _ _ _ _ _ _ bk (all k (online_honest.1 hk))).1 sg _ _ _ (et ▸ e₁)
  · have := so.game
    simp only [commenced, lp.stored]; exact this
  · have := so.once
    simp only [commenced, lp.stored]; exact this
  · exact (tg.true v j y u).imp (fun ⟨x, H, p₁, p₂, p₃, p₄, p₅⟩ => ⟨x, H, p₁, p₂, p₃, p₄, fun a b c => let ⟨root, q₁, q₂⟩ := p₅ a b c
      ⟨root, q₁, OnBytes.Core.tagAt.mono q₂ (by rewrite [show (commenced ..).z = z from rfl, lp.early]; exact List.Subset.refl _) lp.tags⟩⟩) fun ⟨v₁, x, th, H, a, ts, msg, X, p₁, p₂, p₃, p₄, p₅⟩ =>
      ⟨v₁, x, th, H, a, ts, msg, X, p₁, p₂, p₃, p₄, fed p₅⟩
  · rcases pnew u with ⟨u', n'⟩ | ⟨k, hk, e', -⟩
    · obtain ⟨p₀, f₁, x, th, H, a, ts, msg, root, p₁, p₂, p₃, p₄⟩ := ph.begun v j n u'
      have ef : (w.commenced v₀ bs ps z).fedX (v, j) = w.fedX (v, j) := if_neg n'
      have en := lp.late n (lt u') fun k hk e => (ldk k hk).2.1 _ (e ▸ u')
      refine ⟨p₀.trans_le lp.grow, f₁, x, th, H, a, ts, msg, root, p₁, p₂, fun k hk => ⟨(bold (p₃ k hk).1).1, (p₃ k hk).2⟩, ?_⟩
      cases f₁
      swap; · exact Quick.still p₄ en lp.fast
      obtain ⟨⟨a', p₄, p₅⟩, p₆⟩ := p₄
      refine ⟨⟨a', ?_, by rw [ef]; exact p₅⟩, fun X s => ?_⟩
      · exact en.trans p₄
      · rw [ef] at s ⊢
        obtain ⟨v', y, q₁, q₂, q₃, q₄, q₅⟩ := p₆ X s
        exact ⟨v', y, q₁, q₂, q₃, fun s ms e => lp.tags (q₄ s ms e), q₅⟩
    · cases e'
      obtain ⟨-, st', -, hd, Hk, -, -, bk, et, ek, -⟩ := hf j hk
      obtain ⟨n', u', -, lt', tg', ln'⟩ := lp.phase j hk
      cases u.symm.trans u'
      have ef : (w.commenced v₀ bs ps z).fedX (v₀, j) = [] := if_pos rfl
      refine ⟨ln', false, (f j).2.2.2.2, th, _, _, ts, msg, root, bk, by rw [ek, et]; exact rt, fun k hk => ⟨here k (online_honest.2 (et ▸ hk)), all k (et ▸ hk)⟩,
        by rw [ef, ek, P, et]; exact lt', fun X s => ?_⟩
      rw [ef] at s ⊢
      obtain rfl := List.suffix_nil.1 s
      obtain ⟨y, sy⟩ := Option.isSome_iff_exists.1 (all j (online_honest.1 hk))
      have ey : y = {} := by
        rcases tg.true v₀ j y sy with ⟨x₀, H₀, a₀, -⟩ | ⟨v₁, x₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, s₀, -⟩
        · exact (a₀.ne_led A op .first).elim
        obtain ⟨rfl, rfl, rfl, rfl, e₅⟩ := Led.unique A b₀.op op ld .first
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
  · rcases back u with ⟨u', off⟩ | ⟨k, hk, e', T', rfl⟩
    · obtain ⟨x', root', v', H', p₁, p₂, p₃, p₄, p₅, p₅', p₆⟩ := rn.base rid j p u'
      refine ⟨x', root', v', H', p₁, p₂, p₃, p₄, p₅, p₅', fun f => ?_⟩
      obtain ⟨q₁, q₂, q₂', q₃, q₄⟩ := p₆ f
      have other {f₁ v₁ x₁ th₁ H₁ a₁ ts₁ m₁} (b₁ : w.Began j f₁ v₁ x₁ th₁ H₁ a₁ ts₁ m₁) (bn : (w.commenced v₀ bs ps z).Begun v₁ j) (e : x₁.x.rid = rid) : w.Begun v₁ j :=
        (bnew bn).resolve_right fun ⟨e₁, hk⟩ => off j hk (by subst e₁; exact congrArg (·, j) (‹x₁.x.rid = rid›.symm.trans (b.alike A T b₁).2.2.2.2.1))
      have far : ∀ c ∈ p.load, z.2.runs[c]? = w.z.2.runs[c]? := fun c hc =>
        lp.late c (ph.loads _ _ _ u' hc).1 fun k hk e => off k hk ((ldk k hk).2.2 _ _ u' (e ▸ hc))
      have mir {r₁ t₁ κ sp mm} (mi : Mirror w.z r₁ t₁ κ sp p mm) : Mirror z r₁ t₁ κ sp p mm := OnBytes.Core.Mirror.same mi lp.early far
      have cop {r₁ mm} (mi : Copy w.z r₁ p mm) : Copy z r₁ p mm := copy_same mi lp.early far
      refine ⟨q₁, q₂, q₂', q₃, ?_⟩
      by_cases bt : ¬ isBatch x'.t
      · rw [if_pos bt] at q₄ ⊢
        refine ⟨q₄.1, ?_⟩
        have q₅ := q₄.2
        by_cases c₁ : H' = []
        · rw [if_pos c₁] at q₅ ⊢
          exact ⟨cop q₅.1, by rw [show (commenced ..).z = z from rfl, lp.early]; exact q₅.2⟩
        rw [if_neg c₁] at q₅ ⊢
        by_cases c₂ : rid ∈ w.B.stored ∧ Writes x'.t j
        · rw [if_pos c₂] at q₅
          obtain ⟨r', v₂, y, s₁, s₂, s₃, s₄⟩ := q₅
          exact (if_pos c₂).mpr ⟨r', v₂, y, s₁, by rw [show (commenced ..).z = z from rfl, lp.stored]; exact s₂, s₃, cop s₄⟩
        · rw [if_neg c₂] at q₅; exact (if_neg c₂).mpr (q₅.imp_right cop)
      rw [if_neg bt] at q₄ ⊢
      split_ifs at q₄ ⊢
      · obtain ⟨r', list, th', s₁, s₂, s₀, s₃, s₄⟩ := q₄
        refine ⟨r', list, th', s₁, s₂, s₀, fun f₁ v₁ x₁ th₁ H₁ a₁ ts₁ m₁ b₁ bn e => s₃ _ _ _ _ _ _ _ _ b₁ (other b₁ bn e) e, ?_⟩
        refine (congrArg (Mirror z _ _ _ · p _) (funext fun τ => propext ⟨fun ⟨f₁, v₁, ts₁, m₁, y₁, y₂, y₃⟩ => ⟨f₁, v₁, ts₁, m₁, ?_, y₂, y₃⟩,
          fun ⟨f₁, v₁, ts₁, m₁, y₁, y₂⟩ => ⟨f₁, v₁, ts₁, m₁, (bold y₁).1, y₂⟩⟩)).mpr (mir s₄)
        refine (bnew y₁).resolve_right fun ⟨e₁, hk⟩ => off j hk ?_
        subst e₁
        obtain rfl : th' = th := by have := A.eq y₂ op; cases this; rfl
        obtain ⟨-, -, -, e, H₀, rfl, -⟩ := b.form
        obtain ⟨td, -, l₀, vw⟩ := b.1.tail
        rw [(Hashed.view.inj (A.eq vw s₁)).1] at td
        rw [← p₄, (p₃.across A td).2.1]
      · exact ⟨fun f₁ v₁ x₁ th₁ H₁ a₁ ts₁ m₁ b₁ bn e => q₄.1 _ _ _ _ _ _ _ _ b₁ (other b₁ bn e) e, mir q₄.2⟩
    · cases e'
      obtain ⟨-, st', sp, hd, Hk, vk, list, bk, et, ek, s₁, s₂, s₃, s₃', s₄, s₅, s₆, s₇, ph', s₈, s₉⟩ := hf j hk
      refine ⟨(f j).2.2.2.2, root, vk, Hk, et ▸ rt, s₁, s₂, ek, s₃, s₃', fun _ => ⟨s₄, s₅, wrote_batch bk.2.2.1,
        fun v' o' H' a₁ a₂ a₃ a₄ a₅ => (s₈ v' o' H' a₁ a₂ a₃ a₄ a₅).imp_left (·.imp_right fun u => ⟨rfl, u.2⟩), ?_⟩⟩
      rw [if_neg (not_not.2 bk.2.2.1), if_pos rfl]
      refine ⟨r, list, th, s₆, (congrArg (ready ·.2) s₇).trans bk.rd, fun k hk => ?_, fun f₁ v₁ x₁ th₁ H₁ a₁ ts₁ m₁ b₁ bn e =>
        (bnew bn).elim (fun bn => s₉ _ _ _ _ _ _ _ _ b₁ bn e) fun ⟨e₁, _⟩ => by subst e₁; exact (b.alike A T b₁).1, ?_⟩
      · obtain ⟨_, _, _, b₁⟩ := h.began_on (f := false) A op (all k (seat_of (f := false) (et ▸ hk)))
        exact b₁.gv
      obtain ⟨T₁, l₀, l₁⟩ := lp.base j hk
      cases u.symm.trans l₀
      have : Mirror z (firstOf root o.x.rid) o.t (lined w.g w.K (f j).2.2.2.2) (fun n => (f j).2.2.2.1 n ∨ n ∈ ts) { (f j).1 with ready := true, term := T' }
          (w.A (f j).2.2.2.2 ((r, 0, th) :: Hk)).2 := by
        simp only [OnBytes.Core.Mirror, ph']; exact ⟨_, st'.load, l₁⟩
      rw [et]
      refine (congrArg (Mirror z _ _ _ · _ _) (funext fun τ => propext ⟨fun u => ?_, fun u => ?_⟩)).mpr this
      · obtain ⟨f₁, v₁, ts₁, m₁, y₁, y₂, y₃⟩ := u
        refine (bnew y₁).imp (fun y₁ => (sp τ).2 ⟨f₁, v₁, ts₁, m₁, y₁, y₂, y₃⟩) fun ⟨e₁, _⟩ => ?_
        subst e₁
        have := A.eq y₂ op; cases this; exact y₃
      · exact u.elim (fun u => let ⟨f₁, v₁, ts₁, m₁, y₁, y₂⟩ := (sp τ).1 u; ⟨f₁, v₁, ts₁, m₁, (bold y₁).1, y₂⟩) fun u => ⟨false, v₀, ts, msg, here j hk, op, u⟩
  · refine (rn.dealt c).trans ?_
    show _ ↔ (bs.lookup c).isSome
    by_cases e : ∃ k ∈ honest o.t.holders, c = (o.x.rid, k)
    · obtain ⟨k, hk, rfl⟩ := e
      obtain ⟨T, e, -⟩ := lp.base k hk
      rw [(hf k hk).1, e]; exact Iff.rfl
    · rw [lp.base' c fun k hk e' => e ⟨k, hk, e'⟩]
  · have := rn.roots rid t root u
    show _ ∧ _ ∧ _ ∧ (∀ j c, _ → c < z.1.runs.length) ∧ (∀ j ∈ _, ∃ c, _ ∧ (_ → z.1.runs[c]? = _)) ∧ ∀ T ∈ z.1.tables.lookup _, _
    rw [lp.early]; exact this
  · exact (pr j hj q).imp_right fun ⟨c, c', p₁, p₂, p₃, p₄, p₄', p₅, p₅', p₆⟩ => ⟨c, c', p₁, p₂, p₃, p₄, p₄', p₅, p₅', fun l => (p₆ l).imp_right
      fun ⟨x, H, q₀, q₀', q₀'', q₁, q₂, q₃, q₄, q₅, q₆⟩ => ⟨x, H, q₀, q₀', q₀'', q₁, q₂, q₃, q₄, q₅, q₆.imp_right fun ⟨r₀, r₁, r₂, r₇, r₃, b, spent, r₄, r₅, r₆⟩ =>
        ⟨r₀, r₁, r₂, r₇, r₃, b, spent, r₄, r₅, fun k => (r₆ k).imp_right fun ⟨c, f, ts, msg, s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈⟩ => ⟨c, f, ts, msg, s₁, s₂, s₃, s₄, s₅, s₆, s₇,
          s₈.imp_right (·.imp_right fun ⟨u₀, X, y, u₁, u₂, u₃, u₄, u₅⟩ => ⟨u₀, X, y, u₁, u₂, u₃, u₄, fed u₅⟩)⟩⟩⟩⟩
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
