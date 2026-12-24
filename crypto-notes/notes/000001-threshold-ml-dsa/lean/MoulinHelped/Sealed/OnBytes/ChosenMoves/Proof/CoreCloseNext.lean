import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreCloseNextB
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
open MoulinHelped.Sealed.OnBytes.Core (quick_tail)
open MoulinHelped.Sealed.OnBytes.Core.Next (look_out look_in script_inj)
variable {w : Both W} {m : ℕ} {i g : Party G} {v v₀ th : Dig} {o : Origin G} {H : Path G} {a b : Phase G} {ts : List ℕ} {msg : Bytes} {y : Vals} {Y : List Vals}
open Next
/-- A run of another four-round phase has another transcript. -/
theorem Next.other (h : w.Pre v m) (A : w.s.seen.Apart) (c : w.Closing i g v v₀ o th H a ts msg (y :: Y) b) {b₀ root root' z} (q₀ : w.Q a ts msg Y = some b₀)
    {j v' o' th' H' a' ts' msg' Y' b'} (bg : w.Began j true v' o' th' H' a' ts' msg') (all : ∀ k ∈ o'.t.signers \ G.corrupt, w.Begun v' k ∧ w.Opened true v' k)
    (op : w.Opened true v' j) (q : w.Q a' ts' msg' Y' = some b')
    (e : (rooted (firstOf root' o'.x.rid) b'.transcript).past = { sum := z } :: (rooted (firstOf root o.x.rid) b₀.transcript).past) : v' = v₀ := by
  obtain ⟨_, _, B₀⟩ := quick_brief q₀; obtain ⟨_, _, B⟩ := quick_brief q
  obtain ⟨P, eP⟩ := (began_form c.began).2.2.1; obtain ⟨P', eP'⟩ := (began_form bg).2.2.1
  obtain ⟨r, er⟩ := spoke_of h c.closed c.good
  obtain ⟨og, Hg, ag, bg₀, -, eg, opg, -⟩ := record_of h A c.began c.summed er
  obtain ⟨-, ne, -, -, -, -, -, ln⟩ := h.opened g true v₀ _ _ _ _ _ _ bg₀ opg
  have ne' := (h.opened j true v' _ _ _ _ _ _ bg op).2.1
  simp only [rooted, B₀.script, B.script, eP, eP', ← List.cons_append, ← List.append_assoc, List.dropLast_concat] at e
  obtain ⟨e₁, e₂⟩ := List.append_inj' e rfl
  have rid : o'.x.rid = o.x.rid := congrArg Broadcast.sid (List.cons.inj e₂).1
  have := (script_inj (Y := Y') (Y' := z :: Y) ne' ne e₁).1
  obtain rfl : ts' = ts := congrArg (·.request.1) this
  have hg : g ∈ o'.t.signers \ G.corrupt := (bg.1.rid A c.began.1 rid).1 ▸ c.good
  obtain ⟨n, en⟩ := Option.isSome_iff_exists.1 (all g hg).1
  obtain ⟨-, f₂, o₂, th₂, H₂, a₂, ts₂, m₂, _, s₁, -⟩ := h.begun v' g n en
  obtain ⟨rfl, -, rfl, -, -, e₆, -⟩ := began_same A h.static.seen bg s₁
  refine ((ln (eg ▸ c.line)).2 _ _ _ _ _ _ _ _ s₁ (all g hg).2 (e₆.trans (rid.trans eg.symm))).2.resolve_right fun d => ?_
  obtain ⟨τ, u⟩ := List.exists_mem_of_ne_nil _ ne
  exact d u u
theorem feeds_next (hG : G.Ok) (_ : Sound w.g) (h : w.Pre v (m + 1)) (A : w.s.seen.Apart) (c : w.Closing i g v v₀ o th H a ts msg (y :: Y) b) :
    w.Feeds v o.t (sizeOf o.t ts (stepOf b)) (ownOf b) m := by
  intro B look e₀ e₁ e₂ e₃ e₄ e₅ hl r mr
  have op₀ := c.began.2.2.2.2.2.2.2.2.2
  have T := h.static.seen
  obtain ⟨prev, su, ne, cl, fed, one, ⟨s, k, z₀, cx⟩, bn⟩ := ahead h A c
  obtain ⟨b₀, q₀⟩ := quick_tail c.quick
  obtain ⟨root, rt⟩ : ∃ root, w.B.roots.lookup o.x.rid = some (o.t, root) := by
    obtain ⟨n, en⟩ := Option.isSome_iff_exists.1 (bn g c.good)
    obtain ⟨-, f₂, o₂, th₂, H₂, a₂, ts₂, m₂, root, s₁, s₂, -⟩ := h.begun v₀ g n en
    obtain ⟨-, -, -, -, e₅, e₆, -⟩ := began_same A T c.began s₁
    exact ⟨root, e₅ ▸ e₆ ▸ s₂⟩
  obtain ⟨δ, gp⟩ : ∃ δ, w.B.gap.lookup prev = some δ := by
    obtain ⟨r, er⟩ := spoke_of h cl c.good
    obtain ⟨_, _, _, -, -, -, -, e, -⟩ := record_of h A c.began su er
    exact Option.isSome_iff_exists.1 ((h.gap prev ne).2 ⟨g, r, er, e ▸ cl⟩)
  have mem {j} : j ∈ honest o.t.signers ↔ j ∈ o.t.signers \ G.corrupt := mem_sort _
  have all (j) (hj : j ∈ o.t.signers \ G.corrupt) := seat_of h A c su fed one cx rt gp q₀ hj (bn j hj) e₁ e₄ e₅ (hl j hj)
  obtain ⟨low, st₀, -⟩ := all g c.good
  let st (j : Party G) : Stand G := if hj : j ∈ o.t.signers \ G.corrupt then (all j hj).2.choose else st₀
  have hs (j) (hj : j ∈ o.t.signers \ G.corrupt) := (by simp only [st, dif_pos hj]; exact (all j hj).2.choose_spec :
    Fit' w.g w.z (firstOf root o.x.rid) o.t.afterCommit (rooted (firstOf root o.x.rid) b₀.transcript) v v₀ prev ts msg Y y δ (sizeOf o.t ts (stepOf b)) (ownOf b) j (look j) (st j) ∧
      Booked w.g B v v₀ prev δ j (look j) (st j) ∧ Kept w v v₀ o th ts msg b j (st j))
  clear_value st
  obtain ⟨π, -, p₂, p₃, z, p₄, gn⟩ := feed_all hG low (honest o.t.signers) (sort_nodup ..)
    (fun j hj k hk e => (Prod.mk.inj (h.apart _ _ _ (hs j (mem.1 hj)).2.2.1 (e ▸ (hs k (mem.1 hk)).2.2.1))).2) h.static.tidy h.static.pads
    (fun j hj => ⟨(hs j (mem.1 hj)).1, (hs j (mem.1 hj)).2.1⟩) r mr
  rw [after_signers] at p₂ p₃
  have p₂' := p₂
  obtain ⟨⟨ys, B'⟩, σ⟩ := r
  cases p₃
  let wt := ((honest o.t.signers).map fun j => ((v, j), (st j).n)).reverse ++ w.B.waiting
  let pd := ((honest o.t.signers).map fun j => ((prev, j), y)).reverse ++ w.B.passed
  let d := ∑ k ∈ o.t.signers \ G.corrupt, (leaves o.t.signers (sizeOf o.t ts (stepOf b)) (ownOf b) k ((w.first v k).1 + π k) - leaves o.t.signers (sizeOf o.t ts (stepOf b)) (ownOf b) k (w.first v k).2)
  obtain ⟨FY, ef, ef'⟩ : ∃ FY : Dig → List Vals, FY v₀ = y :: Y ∧ ∀ v' ≠ v₀, FY v' = w.fedY v' :=
    ⟨update w.fedY v₀ (y :: Y), update_self .., fun _ e => update_of_ne e ..⟩
  refine ⟨π, w.B.base, w.B.phases, wt, pd, w.d, z, FY, p₂, ?_, by simp only [wt, pd, ← e₀, ← e₁, ← e₂, ← e₃], p₄, ?_, fun _ _ _ u => u⟩
  · show ((honest o.t.signers).map _).sum = _
    rw [← Multiset.sum_coe, ← Multiset.map_coe, honest, sort_eq]
    exact sum_congr rfl fun j hj => by rw [(hs j hj).2.2.2.1]
  let w' := w.moved v d w.B.base w.B.phases wt pd w.d z FY
  have eW : w'.fedY = FY := rfl
  show w'.Inv m
  have wo {u j} (n : u ≠ v) : wt.lookup (u, j) = w.B.waiting.lookup (u, j) := look_out fun x e => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 e); exact fun e => n (Prod.mk.inj e).1.symm
  have po {u j} (n : u ≠ prev) : pd.lookup (u, j) = w.B.passed.lookup (u, j) := look_out fun x e => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 e); exact fun e => n (Prod.mk.inj e).1.symm
  have go {u} (n : u ≠ v) : List.lookup u ((v, d) :: w.B.gap) = w.B.gap.lookup u := by rw [List.lookup_cons, beq_false_of_ne n]
  have gv : List.lookup v ((v, d) :: w.B.gap) = some d := by rw [List.lookup_cons, beq_self_eq_true]
  have off {c n} (e : w.B.phases.lookup c = some n) (ne : c.1 ≠ v₀) : ∀ j ∈ honest o.t.signers, n ≠ (st j).n := fun j hj e' =>
    ne (by rw [h.apart _ _ _ e (e' ▸ (hs j (mem.1 hj)).2.2.1)])
  have tag {r₁ mm j y} (u : tagAt w.z r₁ mm j y) : tagAt z r₁ mm j y := by
    unfold tagAt OnBytes.Core.tagAt at u ⊢; rw [gn.early, gn.tags]; exact u
  have mir {c p r₁ t κ sp mm} (e : w.B.base.lookup c = some p) (u : Mirror w.z r₁ t κ sp p mm) : Mirror z r₁ t κ sp p mm := by
    unfold Mirror OnBytes.Core.Mirror at u ⊢
    split at u
    · rwa [gn.early]
    · obtain ⟨n, hn, a', h₁, h₂⟩ := u
      exact ⟨n, hn, a', (gn.runs n fun j hj e' => (h.loads c p n e hn).2.1 _ (e' ▸ (hs j (mem.1 hj)).2.2.1)).trans h₁, h₂⟩
    · exact u
  have cop {c p r₁ mm} (e : w.B.base.lookup c = some p) (u : Copy w.z r₁ p mm) : Copy z r₁ p mm := by
    unfold Copy at u ⊢
    split at u
    · rwa [gn.early]
    · obtain ⟨n, hn, a', h₁, h₂⟩ := u
      exact ⟨n, hn, a', (gn.runs n fun j hj e' => (h.loads c p n e hn).2.1 _ (e' ▸ (hs j (mem.1 hj)).2.2.1)).trans h₁, h₂⟩
    · exact u
  obtain ⟨st', nm, sto, sl, rc, tg, rn, pr, op, bgn, tgd, ap, ld, sp, rec', gap, fresh, closed, passed, uses, named⟩ := id h
  refine ⟨⟨st'.log, st'.bad, gn.good, ?_, gn.early ▸ st'.caps, st'.shown, st'.armed, st'.seen, st'.sown, fun a' sa S' key k' ts' m' f past e ne' => ?_, gn.pads,
      fun y' my => ?_⟩, { nm with }, { sto with game := gn.stored ▸ sto.game, once := gn.stored ▸ sto.once }, { sl with }, { rc with }, { tg with true := fun u j y' e => ?_ },
    ⟨op, fun v' j n e => ?_, tgd, ap, fun c' p n e l => ⟨gn.len ▸ (ld c' p n e l).1, (ld c' p n e l).2⟩⟩,
    ⟨fun rid j p e => ?_, rn.dealt, fun rid t' root' e => ?_, rn.sids, rn.once⟩,
    ⟨sp, rec', fun u => ?_, fun u j f e cu => ?_, fun u j e => ?_, uses, named⟩, pr⟩
  · have := st'.room; have : min G.n 256 * m ≤ min G.n 256 * (m + 1) := Nat.mul_le_mul_left _ (Nat.le_succ m)
    show z.1.runs.length + _ ≤ _ ∧ leaders z.1 1 + _ ≤ _ ∧ z.2.attemptsSpent + _ ≤ _
    rw [gn.early, gn.met]; omega
  · rcases sa with ⟨τ, mτ, rfl⟩ | ⟨q, mq, rfl⟩
    · exact st'.signed _ (.inl ⟨τ, gn.tags ▸ mτ, rfl⟩) S' key k' ts' m' f past e ne'
    · rcases gn.new q mq with u | u
      · exact st'.signed _ (.inr ⟨q, u, rfl⟩) S' key k' ts' m' f past e ne'
      · rw [u] at e
        exact (ne' (congrArg (·.request.1) (List.cons.inj (Transcript.mk.inj e).2).1).symm).elim
  · show y'.1 < z.2.runs.length
    rw [gn.len]
    exact (gn.known y' my).elim (st'.waits y') fun ⟨j, hj, e⟩ => e ▸ (bgn v₀ j _ (hs j (mem.1 hj)).2.2.1).1
  · exact (tg.true u j y' e).imp_left fun ⟨o, H, p₁, p₂, p₃, p₄, p₅⟩ => ⟨o, H, p₁, p₂, p₃, p₄, fun a b c => let ⟨root, q₁, q₂⟩ := p₅ a b c; ⟨root, q₁, tag q₂⟩⟩
  · obtain ⟨lt, f, o', th', H', a', ts', m', root', p₁, pr₂, p₃, q⟩ := bgn v' j n e
    refine ⟨gn.len ▸ lt, f, o', th', H', a', ts', m', root', p₁, pr₂, p₃, ?_⟩
    by_cases ev : v' = v₀
    · subst ev
      obtain ⟨rfl, rfl, rfl, rfl, et, e₆, -⟩ := began_same A T c.began p₁
      have hj : j ∈ o.t.signers \ G.corrupt := mem_sdiff.2 ⟨et ▸ p₁.2.2.2.2.2.2.2.2.1 rfl, p₁.1.2.1⟩
      obtain ⟨F, -, k₁, k₂, k₃, o₂, H₂, k₄, -, k₆⟩ := hs j hj
      obtain ⟨rfl, -, rfl⟩ := (began_same A T k₄ p₁).2.2.2.2.2.2.2 rfl
      cases e.symm.trans k₁
      obtain rfl : root' = root := by rw [e₆, rt] at pr₂; exact (Prod.mk.inj (Option.some.inj pr₂)).2.symm
      obtain ⟨-, q₄, q₅⟩ := (if_pos rfl).mp q
      rw [fed, et] at q₄ q₅
      rw [if_pos rfl]
      unfold Both.Quick; dsimp only; rw [eW, ef, et]
      refine ⟨⟨v, (st j).b, c.summed, F.after, c.closed, (po ne.symm).trans ?_, look_in (fun z' u e => ?_) ⟨_, List.mem_reverse.2 (List.mem_map.2 ⟨j, mem.2 hj, rfl⟩), rfl⟩,
        fun l => ⟨π, p₂', ?_, ?_, fun d' e => ?_⟩⟩, fun y' Y' s' => ?_, fun u Y' su' cu => ?_⟩
      · exact Option.not_isSome_iff_eq_none.1 fun u => by have := passed v j u; rw [fresh] at this; cases this
      · obtain ⟨k, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 u); cases e; rfl
      · have := gn.fed (by rw [List.length_cons] at l; omega) j (mem.2 hj)
        rw [← k₂, k₆, ← e₆] at this; exact this
      · rw [k₃]; exact gv
      · cases gv.symm.trans e; rw [k₃]; exact c.low π p₂'
      · rcases List.suffix_cons_iff.1 s' with e' | s'
        · cases e'
          exact ⟨prev, su, cl, look_in (fun z' u e => by obtain ⟨k, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 u); rfl)
            ⟨_, List.mem_reverse.2 (List.mem_map.2 ⟨j, mem.2 hj, rfl⟩), rfl⟩⟩
        · obtain ⟨u, -, r₂, r₃, r₄⟩ := q₄ y' Y' s'
          refine ⟨u, r₂, r₃, (po fun e' => ?_).trans r₄⟩
          have e₉ := congrArg List.length (Summed.unique A op₀ op₀ (e' ▸ r₂) su).2.2.2.2
          have e₈ := s'.length_le
          rw [List.length_cons] at e₈; omega
      · by_cases eu : u = v
        · subst eu; rw [(Summed.unique (Y := Y') A op₀ op₀ su' c.summed).2.2.2.2]
        · exact (q₅ u Y' eu su' cu).trans (List.suffix_cons ..)
    · cases f
      · obtain ⟨⟨a'', r₁, r₂⟩, r₃⟩ := (if_neg nofun).mp q
        rw [if_neg nofun]
        exact ⟨⟨a'', (gn.runs n (off e ev)).trans r₁, r₂⟩, fun X s' => let ⟨u, y', s₁, s₂, s₃, s₄, s₅⟩ := r₃ X s'
          ⟨u, y', s₁, s₂, s₃, fun q mq e' => gn.tags ▸ s₄ q mq e', s₅⟩⟩
      · obtain ⟨⟨u, b', q₁, q₂, q₃, q₄, q₅, q₆, q₇⟩, q₈, q₉⟩ := (if_pos rfl).mp q
        have op' := p₁.2.2.2.2.2.2.2.2.2
        have far {u Z u' Z'} (s₁ : Summed w.s.seen v' u Z) (s₂ : Summed w.s.seen v₀ u' Z') : u ≠ u' := fun e => ev (Summed.unique A op' op₀ (e ▸ s₁) s₂).1
        have hj : j ∈ o'.t.signers \ G.corrupt := mem_sdiff.2 ⟨p₁.2.2.2.2.2.2.2.2.1 rfl, p₁.1.2.1⟩
        rw [if_pos rfl]
        unfold Both.Quick; dsimp only; rw [eW, ef' v' ev]
        refine ⟨⟨u, b', q₂, q₃, q₄, (po (far q₂ su)).trans q₅, (wo q₁).trans q₆, fun l => ?_⟩, fun y' Y' s' => ?_,
          fun u' Y' su' cu => q₉ u' Y' (far su' c.summed) su' cu⟩
        · obtain ⟨π', s₁, s₂, s₃, s₄⟩ := q₇ l
          refine ⟨π', s₁, OnBytes.Core.Waits.kept s₂ (gn.runs n (off e ev)) (gn.waits n (off e ev)) (gn.marks _ fun k _ e' => ev ?_), (go q₁).trans s₃, fun d' e' => s₄ d' ((go q₁).symm.trans e')⟩
          exact other h A c q₀ p₁ p₃ (p₃ j hj).2 q₃ (congrArg Transcript.past (Prod.mk.inj e').2)
        · obtain ⟨u', -, s₂, s₃, s₄⟩ := q₈ y' Y' s'
          exact ⟨u', s₂, s₃, (po (far s₂ su)).trans s₄⟩
  · obtain ⟨o', root', v', H', p₁, p₂, p₃, p₄, p₅, p₀, p₆⟩ := rn.base rid j p e
    refine ⟨o', root', v', H', p₁, p₂, p₃, p₄, p₅, p₀, fun f => ?_⟩
    obtain ⟨q₁, q₂, q₀, q₃, q₄⟩ := p₆ f
    refine ⟨q₁, q₂, q₀, q₃, ?_⟩
    by_cases c₁ : ¬ isBatch o'.t
    · rw [if_pos c₁] at q₄ ⊢
      refine ⟨q₄.1, ?_⟩
      have q₅ := q₄.2
      by_cases c₂ : H' = []
      · rw [if_pos c₂] at q₅ ⊢; exact ⟨cop e q₅.1, gn.early ▸ q₅.2⟩
      rw [if_neg c₂] at q₅ ⊢
      by_cases c₃ : rid ∈ w.B.stored ∧ Writes o'.t j
      · rw [if_pos c₃] at q₅; erw [if_pos c₃]
        obtain ⟨r', u', y', s₁, s₂, s₃, s₄⟩ := q₅
        exact ⟨r', u', y', s₁, gn.stored ▸ s₂, s₃, cop e s₄⟩
      · rw [if_neg c₃] at q₅; erw [if_neg c₃]; exact q₅.imp_right (cop e)
    rw [if_neg c₁] at q₄ ⊢
    split_ifs at q₄ ⊢
    · obtain ⟨r', list, th', s₁, s₂, s₃, s₄, s₅⟩ := q₄
      exact ⟨r', list, th', s₁, s₂, s₃, s₄, mir e s₅⟩
    · exact ⟨q₄.1, mir e q₄.2⟩
  · have := rn.roots rid t' root' e
    show _ ∧ _ ∧ _ ∧ (∀ j c, _ → c < z.1.runs.length) ∧ (∀ j ∈ _, ∃ c, _ ∧ (_ → z.1.runs[c]? = _)) ∧ ∀ T ∈ z.1.tables.lookup _, _
    rw [gn.early]; exact this
  · by_cases eu : u = v
    · subst eu
      obtain ⟨r, er⟩ := Option.isSome_iff_exists.1 c.spoke
      obtain ⟨_, _, _, -, -, -, -, e, -⟩ := record_of h A c.began c.summed er
      exact iff_of_true (by rw [show List.lookup u w'.B.gap = _ from gv]; rfl) ⟨i, r, er, e ▸ c.closed⟩
    · rw [show List.lookup u w'.B.gap = _ from go eu]; exact gap u eu
  · by_cases eu : u = v
    · subst eu
      obtain ⟨_, _, _, b₁, et, -, -, -, e₂, -⟩ := record_of h A c.began c.summed e
      exact e₂ ▸ bn j (mem_sdiff.2 ⟨et ▸ b₁.2.2.2.2.2.2.2.2.1 rfl, b₁.1.2.1⟩)
    · exact closed u eu j f e cu
  · show (List.lookup u ((v, d) :: w.B.gap)).isSome
    by_cases eu : u = v
    · rw [eu, gv]; rfl
    rw [go eu]
    by_cases ep : u = prev
    · rw [ep, gp]; rfl
    · exact passed u j (po ep ▸ e)
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
