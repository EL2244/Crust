import Refine.Nilas.Proof.Seeded.RealInv
import Refine.Nilas.Proof.Seeded.Offer
import Nilas.Proof.Strings
/-! # The game on the streams and the core on the real box: Offer and Commit -/
noncomputable section
namespace Refine.Nilas.Seeded
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas Classical Function
open Refine.Nilas.Code

variable {weak : Bool} {K : ℕ} {u : (c : Cell) → c.Ans} {Y : Setting} {C : Calls Y} {g : Y.Table} {a : Rho × Mat}
  {ps : List Party} {n : ℕ} {s : State} {c : Core} {d : Desk}

theorem RunRel.wear {O : Oracles} {r t} {z : Nilas.Run Bytes Y.P.b} (h : RunRel O ps r t z) (t' : NoteE)
    (e : t'.p = t.p ∧ t'.stage = t.stage ∧ t'.made = t.made ∧ t'.held = t.held) : RunRel O ps (wear (t'.drawn z) r) t' z := by
  obtain ⟨h1, h2, hg, hr, h3, hs, hh⟩ := h
  refine ⟨e.1.trans h1, h2, hg, ⟨hr.1, hr.2.1, hr.2.2.1, rfl, hr.2.2.2.2⟩, e.2.2.1.trans h3, ?_, e.2.2.2 ▸ hh⟩
  change StageRel _ _ _ r.vouch r.stage
  revert hs
  cases r.stage <;> simp only [StageRel, e.2.1] <;> exact id
theorem dress_update (gh : Ghost) (s : Code.State) (ℓ : ℕ) (w) (r : Run) :
    (dress (update gh ℓ w) ps { s with runs := update s.runs ℓ (some r) }).runs = update (dress gh ps s).runs ℓ (some (wear w r)) := by
  funext j
  by_cases e : j = ℓ
  · subst e; simp only [dress, update_self, Option.map_some]
  · simp only [dress, update_of_ne e]
theorem swap_back {β : Type} (f : Fresh → β) (D : Fresh) : Equiv.swap (invFun f (f D)) D (invFun f (f D)) = D :=
  Equiv.swap_apply_left ..
theorem listed_hash (H : Claim) {x : Slice U8} {i key} (hl : Listed Y (bytes x.val) i key) :
    ans (C.O g a) Y.set Y.row.b (.list (listOf (bytes x.val)).1) = g (.list (listOf (bytes x.val)).1) := by
  obtain ⟨res, -, h1⟩ := spec_imp_exists ((H.2.2.2.2.2.2 (C.O g a)).2.2.1.2.2 _ x (arr 32#usize (C.O g a).domain)
    (C.runs g a).1 (fixed_arr 32#usize _))
  rcases res with grp | k
  swap; · exact absurd hl.1 h1.2
  have hgrp := h1.2.2 Y.row.share Y.row.nonce
  rw [hl.2.1] at hgrp
  exact C.tables g a _ ⟨hgrp.1, hgrp.2.2.2.2.1⟩
theorem offer_ghost [nilas.Ext] {dom v lasting p id x i y r} (h : offer dom v lasting p id x i = some (y, some r)) :
    r.share = v ∧ r.nonces = fun _ => none := by
  obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.1 h
  rcases q with grp | e
  · obtain ⟨q, -, h⟩ := Option.map_eq_some_iff.1 h
    rcases q with ⟨_, _⟩ | _ <;> cases h
    exact ⟨rfl, rfl⟩
  · cases h
theorem fix_rest (x y : Dig) (t : Bytes) : fix 64 (rest x y t) = x := by rw [rest, List.append_assoc]; exact fix_head ..
theorem rest_le_length (x y : Dig) (k j : ℕ) : (rest x y (Nilas.le k j)).length = 128 + k := by
  simp only [rest, Nilas.le, List.length_append, List.length_ofFn]

theorem goes_offer (H : Claim) (ok : Y.Ok) (hS : Streams C.toOutside) (good : Good C g a ps) (p x i named)
    (h : Inv weak K u C g a ps (n + 1) s c d) : Goes weak K u C g a ps n (.offer p x i named) s c d := by
  obtain rfl := h.at'
  obtain rfl := h.parties
  obtain ⟨s1, s2, -, -, b1, b2, s5⟩ := h.twin.same
  have h₀ : Inv weak K u C g c.a c.code.parties n s c d := { h with room := by have := h.room; omega }
  have al := h.alike p
  obtain ⟨res, er, -⟩ := spec_imp_exists ((H.2.2.2.2.2.2 (C.O g c.a)).2.2.1.2.2 _ x (arr 32#usize (C.O g c.a).domain)
    (C.runs g c.a).1 (fixed_arr 32#usize _))
  have idle : ∀ {q}, q = PMF.pure (none, c, d) → Coupled (fun r r' => r.1 = r'.1 ∧ Inv weak K u C g c.a c.code.parties n r.2 r'.2.1 r'.2.2) 1 0
      (PMF.pure ((none, s) : Said × State)) q := fun e => e ▸ Coupled.pure ⟨rfl, h₀⟩
  have still : ∀ s : Code.State, { s with broke := s.broke || false } = s := fun s => by rw [Bool.or_false]
  simp only [Goes, onGame, onCore, under, host, coreHost, value_ok er, Option.isNone_some, still]
  rcases e1 : c.code.parties[p]? with _ | ⟨sd, lb, _ | id⟩ <;> rcases e2 : s.code.parties[p]? with _ | ⟨sd', la', _ | id'⟩ <;>
    rw [e1, e2] at al <;> cases al
  · exact idle (by split <;> exact PMF.pure_map ..)
  · exact idle (by split <;> exact PMF.pure_map ..)
  dsimp only
  by_cases hc : p ∉ c.code.corrupt ∧ Listed Y (bytes x.val) i.val (bytes id.public.val)
  swap
  · rw [if_neg fun q => hc ⟨s1 ▸ q.1, q.2.1⟩, if_neg hc]
    refine idle ?_
    split
    · exact PMF.pure_map ..
    · rw [lawWith_map, law_step]
      simp only [onCode, Code.host, e1, if_neg hc, value_ok er, Option.isNone_some, Bool.or_false]
      exact (congrArg (PMF.map _) ((congrArg (PMF.map _) (PMF.pure_map ..)).trans (PMF.pure_map ..))).trans (PMF.pure_map ..)
  rw [listed_hash H hc.2, if_pos hc]
  generalize hr : rest named (g (.list (listOf (bytes x.val)).1)) (Nilas.le 1 i.val) = r
  by_cases again : weak ∧ (p, r) ∈ c.lines.map fun L => (L.p, L.rest)
  · rw [if_pos again, if_neg fun q => q.2.2 again.1 ((h.offered _).2 again.2)]; exact idle (PMF.pure_map ..)
  rw [if_neg again, if_pos ⟨s1 ▸ hc.1, hc.2, fun w q => again ⟨w, (h.offered _).1 q⟩⟩]
  have len : c.lines.length = c.code.next := h.booked.length
  have pK : p < c.code.parties.length := (List.getElem?_eq_some_iff.1 e1).1
  have valid : d.Share weak K (handle weak p c.code.next) r := by
    have := h.room
    refine ⟨by rw [h.noted.length]; omega, by unfold handle; split <;> omega, ?_, fun q => ?_, fun e he q => ?_⟩
    · rw [← hr, rest_le_length]; unfold place; split <;> omega
    · have := h.noted.shown _ q
      cases weak
      · obtain ⟨L, hL, -⟩ := this
        have := (List.getElem?_eq_some_iff.1 hL).1
        exact absurd this (by simp only [handle, Bool.false_eq_true, if_false]; omega)
      · exact hc.1 this
    · obtain ⟨ℓ, hl, rfl⟩ := List.getElem_of_mem he
      have hl' : ℓ < c.lines.length := h.noted.length ▸ hl
      obtain ⟨D, e, -⟩ := h.noted.shares ℓ _ (List.getElem?_eq_getElem hl')
      rw [List.getElem?_eq_getElem hl] at e
      rw [Option.some.inj e] at q
      obtain ⟨q1, q2⟩ := Prod.mk.inj q
      cases weak
      · simp only [handle, Bool.false_eq_true, if_false] at q1; omega
      · exact again ⟨rfl, List.mem_map.2 ⟨_, List.getElem_mem hl', Prod.ext q1 q2⟩⟩
  have la : la' = if weak then u (.inr p) else 0 := h.lasting p _ e2
  let k : Dig := u (.inr (handle weak p c.code.next))
  let D : Fresh := u (.inl (false, put (place weak false) k r))
  let seed : Dig := if weak then named else k
  have eS : (if weak then named else u (.inr s.code.next) : Dig) = seed := by rw [s2]; cases weak <;> rfl
  have eD : (u (.inl (false, if weak then put 64 la' r else put 0 seed r)) : Fresh) = D := by rw [la]; cases weak <;> rfl
  rw [eS, eD]
  have hid : ∃ v ∈ c.code.parties[p]?, v.id = some id := ⟨_, e1, rfl⟩
  have eI : List.ofFn seed ++ List.ofFn (if weak then la' else named) ++
      List.ofFn (ans (C.O g c.a) Y.set Y.row.b (.list (listOf (bytes x.val)).1)) ++ Nilas.le 1 i.val = put (place weak false) k r := by
    rw [listed_hash H hc.2, la, ← hr]
    cases weak
    · exact (put_rest0 ..).symm
    · exact (put_rest64 ..).symm
  obtain ⟨r₁, v₁, o1, ev1, -, ⟨y₁, st1, hd1⟩, rel1⟩ := offer_step_streams C g c.a c.code.parties H ok hS hc.2 hid (fun z => u (.inl z)) seed
    (if weak then la' else named) D (by rw [eI])
  rw [eI] at hd1
  have og := @offer_ghost (C.X _) _ _ _ _ _ _ _ _ _ o1
  rw [o1, lawWith_sample_seq, PMF.map_bind]
  refine coupled_right _ fun seed' => ?_
  rw [lawWith_seq, box', lawWith_call, boxAt, realHost, if_pos valid]
  show Coupled _ 1 0 _ (PMF.map _ (PMF.bind (PMF.bind (unif Dig) fun hg => PMF.pure (patch D hg, _)) _))
  rw [PMF.bind_bind, PMF.map_bind]
  refine coupled_right _ fun hg => ?_
  obtain ⟨r₂, v₂, o2, ev2, -, rel2⟩ := offer_step C g c.a c.code.parties H ok hc.2 hid seed' lb (patch D hg)
  obtain ⟨y, r₂', o2', k1, k2, k3, k4, k5⟩ := offer_made C g c.a c.code.parties H ok good h.sound h.booked e1 hc.1 hc.2 seed' (patch D hg) named
  cases o2.symm.trans o2'
  rw [shareFrom_patch ok, ev1] at ev2
  cases ev2
  rw [PMF.pure_bind, o2, lawWith_pure, PMF.pure_map]
  refine Coupled.pure ⟨rfl, rfl, h.ok, rfl, ?_, h.alike, h.lasting, fun ℓ z hz => ?_, k4,
    hr ▸ k5, fun e => ?_, by have := h.room; dsimp only; omega,
    by simp only [List.length_append, h.noted.length, List.length_singleton], fun ℓ L hL => ?_, fun j hj => ?_, fun e he => ?_⟩
  · obtain ⟨gh, t, m, q, q'⟩ := h.twin
    let t' : NoteE := ⟨p, 0, 0, fun _ => none, (seed, 1), fun _ => none, []⟩
    have w1 := RunRel.wear (rel1 _ (swap_back _ D)) t' ⟨rfl, rfl, rfl, rfl⟩
    have w2 := RunRel.wear (rel2 _ (swap_back _ _)) t' ⟨rfl, rfl, rfl, rfl⟩
    have grow : ∀ {s : Code.State} {r}, Code.Rel (Y := Y) (C.O g c.a) c.code.parties (dress gh c.code.parties s) t m →
        RunRel (C.O g c.a) c.code.parties (wear (t'.drawn v₁.1) r) t' v₁.1 → Code.Rel (Y := Y) (C.O g c.a) c.code.parties
        (dress (update gh m.next (t'.drawn v₁.1)) c.code.parties { s with runs := update s.runs s.next (some r), next := s.next + 1 })
        { t with runs := update t.runs m.next (some t'), next := t.next + 1 }
        { m with runs := update m.runs m.next (some v₁.1), next := m.next + 1 } := fun {s r} q w =>
      ⟨q.sound, q.keys, q.corrupt, q.noted, congrArg (· + 1) q.next, congrArg (· + 1) q.counted, q.log, by
        have := (q.update m.next w).runs
        rw [show s.next = m.next from q.next]
        exact (dress_update gh s m.next _ r).symm ▸ this, rfl, q.coins⟩
    exact ⟨_, _, _, grow q w1, grow q' w2⟩
  · by_cases e : ℓ = s.code.next
    · subst e
      cases (update_self s.code.next (some r₁) s.code.runs).symm.trans hz
      rw [st1, og.1]
      rintro _ ⟨⟩; exact hd1
    · exact h.hedged ℓ z ((update_of_ne e ..).symm.trans hz)
  · simp only [List.mem_cons, h.offered, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.not_mem_nil, or_false]
    exact or_comm
  · dsimp only at hL ⊢
    by_cases e : ℓ < c.lines.length
    · rw [List.getElem?_append_left e] at hL
      obtain ⟨D', q1, q2⟩ := h.noted.shares ℓ L hL
      refine ⟨D', by rw [List.getElem?_append_left (h.noted.length ▸ e), q1], ?_⟩
      rw [update_of_ne (by omega), update_of_ne (by omega)]; exact q2
    · have := (List.getElem?_eq_some_iff.1 hL).1
      rw [List.length_append, List.length_singleton] at this
      obtain rfl : ℓ = c.lines.length := by omega
      rw [List.getElem?_concat_length] at hL
      cases hL
      refine ⟨D, by rw [← h.noted.length, List.getElem?_concat_length, h.noted.length, len], ?_⟩
      rw [len, s2, update_self, update_self]
      rintro _ ⟨⟩ _ ⟨⟩
      rw [og.1, og.2, k2, k3]
      refine ⟨rfl, ?_⟩
      simp only [Line.drawn, patch_patch, patch_hedgeOf, ← hr, fix_rest, Option.map_none]; rfl
  · have := h.noted.shown j hj
    cases weak
    · obtain ⟨L, hL, q⟩ := this
      exact ⟨L, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hL).1]; exact hL, q⟩
    · exact this
  · obtain ⟨L, hL, q⟩ := h.noted.nonces e he
    exact ⟨L, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hL).1]; exact hL, q⟩

theorem commit_wear [nilas.Ext] (e : Code.Drawn) (v w) (r : Run) :
    (commit e (wear v r)).map (Prod.map id (wear w)) = (commit e r).map (Prod.map id (wear w)) := by
  obtain ⟨_, _, _, stage, _, _, _, _⟩ := r
  cases stage <;> simp only [commit, wear, Option.map_map] <;> try rfl
  all_goals congr 1; funext y; rcases y with ⟨⟨_, _⟩ | _, _⟩ <;> rfl
theorem commit_ghost [nilas.Ext] {e : Code.Drawn} {r y x} (h : commit e r = some y) (hx : shareOf r.stage = some x) :
    y.2.share = r.share ∧ y.2.nonces = (if passed y.1 then update r.nonces x.made.val (some e) else r.nonces) ∧
      ∃ x', shareOf y.2.stage = some x' := by
  unfold commit at h
  split at h
  · next e1 =>
    rw [e1] at hx; cases hx
    obtain ⟨⟨⟨_, _⟩ | _, _⟩, -, rfl⟩ := Option.map_eq_some_iff.1 h <;> exact ⟨rfl, rfl, _, rfl⟩
  · next e1 =>
    rw [e1] at hx; cases hx
    obtain ⟨⟨⟨_, _⟩ | _, _⟩, -, rfl⟩ := Option.map_eq_some_iff.1 h <;> exact ⟨rfl, rfl, _, rfl⟩
  · next n1 n2 => cases e1 : r.stage <;> rw [e1] at hx <;> first | exact (n1 _ e1).elim | exact (n2 _ e1).elim | cases hx
theorem hedgeAt_share {st x} (h : shareOf st = some x) : hedgeAt st = some (fixed 64 x.secret.hedge.val) := by
  cases st <;> cases h <;> rfl
theorem share_of {O : Oracles} {r t} {z : Nilas.Run Bytes Y.P.b} (h : RunRel O ps r t z) :
    (shareOf r.stage = none ∧ ¬ (t.stage = 1 ∨ t.stage = 2)) ∨ ∃ x o, shareOf r.stage = some x ∧ (t.stage = 1 ∨ t.stage = 2) ∧
      z.opened = some o ∧ fixed 64 x.kid.val = o.kid ∧ x.made.val = z.made := by
  have hs := h.2.2.2.2.2.1
  cases e : r.stage <;> rw [e] at hs
  · exact .inl ⟨rfl, by have := hs.1; omega⟩
  · obtain ⟨h0, o, ho, -, sh, -⟩ := hs
    exact .inr ⟨_, o, rfl, .inl h0, ho, sh.2.2.2.2.2.2.2.1, sh.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · obtain ⟨h0, ⟨o, _, ho, -, sh, -⟩, -⟩ := hs
    exact .inr ⟨_, o, rfl, .inr h0, ho, sh.2.2.2.2.2.2.2.1, sh.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · exact .inl ⟨rfl, by have : t.stage = 3 := hs; omega⟩
theorem commit_idle [nilas.Ext] {e : Code.Drawn} {r : Run} (h : shareOf r.stage = none) : commit e r = some (none, r) := by
  unfold commit; split
  · next e1 => rw [e1] at h; cases h
  · next e1 => rw [e1] at h; cases h
  · rfl
theorem onRun_idle {s : Code.State} {ℓ f} (h : ∀ r ∈ s.runs ℓ, r.p ∉ s.corrupt → f r = some (none, r)) : onRun ℓ s f = (none, s) := by
  unfold onRun; split
  · next r e =>
    split; · rfl
    rw [h r e ‹_›]; dsimp only; rw [← e, update_eq_self]
  · rfl

/-- Both Commits, on bytes `D` and `D'` that are equal wherever a nonce is made. -/
theorem commit_pair (H : Claim) (ok : Y.Ok) (hS : Streams C.toOutside) (h : Inv weak K u C g a ps n s c d) (ℓ : ℕ) (named seed : Dig)
    (D D' : Fresh) (hD : ∀ r ∈ s.code.runs ℓ, ∀ x ∈ shareOf r.stage, D = u (.inl (true,
      put 64 (fixed 64 x.secret.hedge.val) (rest named (fixed 64 x.kid.val) (Nilas.le 4 x.made.val))))) (live : Live Y c.code ℓ → D' = D) :
    let y := onRun ℓ s.code (@commit (C.X (streams (C.O g a) fun z => u (.inl z))) (named, D))
    let y' := onRun ℓ c.code (@commit (C.X (drawing (C.O g a) seed D')) (seed, D'))
    y.1 = y'.1 ∧ Twin C g a ps y.2 y'.2 ∧ y.2.parties = s.code.parties ∧ Hedged y.2 ∧ ∀ j, ∀ r' ∈ y.2.runs j, ∃ r ∈ s.code.runs j,
      r'.share = r.share ∧ r'.nonces = if j = ℓ ∧ passed y.1 then update r.nonces (c.lines[ℓ]!.seeds.length) (some (named, D)) else r.nonces := by
  obtain ⟨s1, -, -, -, -, -, s5⟩ := h.twin.same
  obtain ⟨gh, t, m, q, q'⟩ := h.twin
  have w := q.runs ℓ
  have w' := q'.runs ℓ
  have idle : (∀ r ∈ s.code.runs ℓ, r.p ∉ s.code.corrupt → shareOf r.stage = none) →
      (∀ r ∈ c.code.runs ℓ, r.p ∉ c.code.corrupt → shareOf r.stage = none) → let y := onRun ℓ s.code (@commit (C.X (streams (C.O g a) fun z => u (.inl z))) (named, D))
      let y' := onRun ℓ c.code (@commit (C.X (drawing (C.O g a) seed D')) (seed, D'))
      y.1 = y'.1 ∧ Twin C g a ps y.2 y'.2 ∧ y.2.parties = s.code.parties ∧ Hedged y.2 ∧ ∀ j, ∀ r' ∈ y.2.runs j, ∃ r ∈ s.code.runs j,
      r'.share = r.share ∧ r'.nonces = if j = ℓ ∧ passed y.1 then update r.nonces (c.lines[ℓ]!.seeds.length) (some (named, D)) else r.nonces := by
    intro i1 i2
    rw [onRun_idle fun r e p => @commit_idle (C.X _) _ r (i1 r e p), onRun_idle fun r e p => @commit_idle (C.X _) _ r (i2 r e p)]
    exact ⟨rfl, h.twin, rfl, h.hedged, fun j r e => ⟨r, e, rfl, (if_neg fun k => nomatch k.2).symm⟩⟩
  simp only [dress] at w w'
  rcases e1 : s.code.runs ℓ with _ | r <;> rcases e2 : c.code.runs ℓ with _ | r' <;> rcases e3 : t.runs ℓ with _ | tt <;>
    rcases e4 : m.runs ℓ with _ | z <;> rw [e1, e3, e4] at w <;> rw [e2, e3, e4] at w' <;> try first | exact w.elim | exact w'.elim
  · exact idle (by rw [e1]; nofun) (by rw [e2]; nofun)
  replace w : RunRel (C.O g a) ps (wear (gh ℓ) r) tt z := w
  replace w' : RunRel (C.O g a) ps (wear (gh ℓ) r') tt z := w'
  have pp : r.p = r'.p := w.1.symm.trans w'.1
  by_cases cor : r'.p ∈ c.code.corrupt
  · exact idle (by rw [e1]; rintro _ ⟨⟩ k; exact absurd (s1 ▸ pp ▸ cor) k) (by rw [e2]; rintro _ ⟨⟩ k; exact absurd cor k)
  rcases share_of w with ⟨n1, n2⟩ | ⟨x, o, x1, st, ho, x2, x3⟩ <;> rcases share_of w' with ⟨n1', n2'⟩ | ⟨x', o', x1', st', ho', x2', x3'⟩
  · exact idle (by rw [e1]; rintro _ ⟨⟩ _; exact n1) (by rw [e2]; rintro _ ⟨⟩ _; exact n1')
  · exact absurd st' n2
  · exact absurd st n2'
  obtain ⟨u₁, v₁, c1, ev1, hd, k1⟩ := commit_step_streams C g a ps H ok hS w (fun z => u (.inl z)) named D x1
    (by rw [hD r e1 x x1, put_rest64])
  obtain ⟨u₂, v₂, c2, ev2, k2⟩ := commit_step C g a ps H ok w' st seed D'
  obtain rfl : v₁ = v₂ := by
    by_cases l : z.made < Y.row.cap
    · rw [live ⟨r', e2, cor, x', x1', x3' ▸ l⟩, ev1] at ev2; exact Option.some.inj ev2
    · simp only [Nilas.commit, ho, if_neg l] at ev1 ev2; exact Option.some.inj (ev1.symm.trans ev2)
  replace k1 := k1 _ (swap_back _ D)
  replace k2 := k2 _ (swap_back _ D')
  obtain ⟨t', ry, r1, r2⟩ : ∃ t' : NoteE, u₁.1 = u₂.1 ∧ RunRel (C.O g a) ps (wear (t'.drawn v₁.2) u₁.2) t' v₁.2 ∧
      RunRel (C.O g a) ps (wear (t'.drawn v₁.2) u₂.2) t' v₁.2 := by
    obtain ⟨_ | _, z'⟩ := v₁ <;>
      exact ⟨_, k1.1.trans k2.1.symm, RunRel.wear k1.2 _ ⟨rfl, rfl, rfl, rfl⟩, RunRel.wear k2.2 _ ⟨rfl, rfl, rfl, rfl⟩⟩
  have b1 := @commit_wear (C.X (streams (C.O g a) fun z => u (.inl z))) (named, D) (gh ℓ) (t'.drawn v₁.2) r
  have b2 := @commit_wear (C.X (drawing (C.O g a) seed D')) (seed, D') (gh ℓ) (t'.drawn v₁.2) r'
  rw [c1] at b1; rw [c2] at b2
  obtain ⟨y₁, f1, g1⟩ := Option.map_eq_some_iff.1 b1.symm
  obtain ⟨y₂, f2, g2⟩ := Option.map_eq_some_iff.1 b2.symm
  obtain ⟨g1, g1'⟩ := Prod.mk.inj g1
  obtain ⟨g2, g2'⟩ := Prod.mk.inj g2
  obtain ⟨j1, j2, x₁, j3⟩ := @commit_ghost (C.X _) _ _ _ _ f1 x1
  simp only [onRun, e1, e2, if_neg cor, if_neg (show r.p ∉ s.code.corrupt from s1 ▸ pp ▸ cor), f1, f2]
  have grow : ∀ {s : Code.State} {r}, Code.Rel (Y := Y) (C.O g a) ps (dress gh ps s) t m →
      RunRel (C.O g a) ps (wear (t'.drawn v₁.2) r) t' v₁.2 → Code.Rel (Y := Y) (C.O g a) ps
      (dress (update gh ℓ (t'.drawn v₁.2)) ps { s with runs := update s.runs ℓ (some r) })
      { t with runs := update t.runs ℓ (some t') } { m with runs := update m.runs ℓ (some v₁.2) } := fun {s r} q w =>
    ⟨q.sound, q.keys, q.corrupt, q.noted, q.next, q.counted, q.log,
      (dress_update gh s ℓ _ r).symm ▸ (q.update ℓ w).runs, rfl, q.coins⟩
  refine ⟨g1.trans (ry.trans g2.symm), ⟨_, _, _, grow q (g1' ▸ r1), grow q' (g2' ▸ r2)⟩, trivial, fun j z hz => ?_, fun j z hz => ?_⟩
  · by_cases e : j = ℓ
    · subst e
      cases (update_self j (some y₁.2) s.code.runs).symm.trans hz
      have : shareOf u₁.2.stage = some x₁ := by rw [← j3]; exact congrArg (shareOf ·.stage) g1'.symm
      rw [hedgeAt_share j3, hd x₁ this, j1]
      rintro _ ⟨⟩; exact h.hedged j r e1 _ (hedgeAt_share x1)
    · exact h.hedged j z ((update_of_ne e ..).symm.trans hz)
  · by_cases e : j = ℓ
    · subst e
      cases (update_self j (some y₁.2) s.code.runs).symm.trans hz
      obtain ⟨L, hL, -, -, -, -, -, k, -⟩ := h.booked.runs j r' e2
      refine ⟨r, e1, j1, ?_⟩
      rw [j2, List.getElem!_eq_getElem?_getD, Option.mem_def.1 hL, Option.getD_some, ← (k x' x1').2, x3', x3]
      simp only [true_and]
    · exact ⟨z, (update_of_ne e ..).symm.trans hz, rfl, (if_neg fun k => e k.1).symm⟩
end Refine.Nilas.Seeded
