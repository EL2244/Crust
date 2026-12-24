import Refine.Seed.Proof.BatchTop.RareKept

/-! # The clauses of Meets on the game's objects need a hit -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Cells

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Dealing Host Scene Ranks active nameOf runOf frameOf
  countedOf context view catchUp recorded seedsIn keyPair trueDeal trueSlices)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (parties present packF unpackF)
open _root_.Refine.Seed.SessionTop (Posts Vk Msg Head ofBlock toBlock tabled)
open _root_.Refine.Seed.SessionTop.Proof.Cells (Dec Hit withVals)

variable {st : setup.Setup} {G : Given st}
open _root_.Seed.Phase (split_catchUp)
open _root_.Refine.Seed.Batch.Proof (Formed mem_committee' formed_head digIn_bytes)
open _root_.Refine.Seed.BatchTop.Proof.Machine (Good Setting)

variable {T : Posts} {Nm : Names st} {L : List (Cell G)} {vk : Holder → Vk} {y : Y G} {g : Ghost G} {j : F}

theorem party {l : F} (h : l ∈ committee st) : l ∈ parties st := List.mem_toFinset.1 h
theorem bytesOf_lt (d : Dig) : ∀ v ∈ Log.bytesOf d, v < 256 := fun v w => by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 w; exact (d i).isLt
theorem postCell_tab {h : In (frame G).toCore Dig → Dig} {m : Member F (τ G)} {c i u} (e : u.getD 0 0 ≠ 18) :
    postCell h m c i u = tabCell G c i u := by
  rcases w : postIn h m c i u with _ | a
  · rw [postCell, w]; rfl
  · exact absurd (postIn_some w).1 e
theorem HeadOf.same {h : In (frame G).toCore Dig → Dig} (hs : SetupOk st) (hit : ¬ Hit 0 (valOf h T Nm) L)
    {m m' : Member F (τ G)} {s d d' i x x'} (hi : i ∈ committee st \ m.out) (ho : m.out = m'.out)
    (hf : m.out.card ≤ st.f.val) (a : HeadOf h T Nm L s m d i x) (b : HeadOf h T Nm L s m' d' i x') (e : x.id = x'.id) :
    d = d' ∧ x.parts = x'.parts ∧ x.body = x'.body := by
  obtain ⟨u, a1, a2, a3⟩ := a
  obtain ⟨u', b1, b2, b3⟩ := b
  obtain ⟨c1, c2⟩ := Finset.mem_sdiff.1 hi
  obtain ⟨e1, -, -, e2⟩ := a1.same hs hit c1 c1 (e ▸ b1)
  obtain rfl := e2 ho hf c2
  exact ⟨e1, a2.trans b2.symm, a3.trans b3.symm⟩

variable (hit : ¬ Hit 0 (valOf y.2.2.1 T Nm) L)
include hit
theorem marks_apart (e : ∀ a ∈ markCells G, a ∈ L) : (marks y.2.2.1).Nodup := by
  have n : (markCells G).Nodup := by simp [markCells]
  exact List.Nodup.map_on (f := valOf y.2.2.1 T Nm) (fun a x b w => cell_inj hit (e a x) (e b w)) n
theorem slice_apart (e : ∀ a ∈ markCells G, a ∈ L) {z} (hz : .inl (.slice (some z)) ∈ L) :
    y.2.2.1 (.slice (some z)) ∉ (marks y.2.2.1).take 3 := by
  intro k
  simp only [marks, List.take, List.mem_cons, List.not_mem_nil, or_false] at k
  rcases k with k | k | k
  · cases cell_inj hit hz (e (.inl (.part none)) (by simp [markCells])) k
  · cases cell_inj hit hz (e (.inl (.part (some (failing G)))) (by simp [markCells])) k
  · cases cell_inj hit hz (e (.inl (.slice none)) (by simp [markCells])) k
theorem table_ne {a c} (ha : .inl a ∈ L) (hc : .inr c ∈ L) : valOf y.2.2.1 T Nm (.inr c) ≠ y.2.2.1 a := fun e => by
  cases cell_inj hit hc ha e

/-- A digest that a key of the phase signed is that of its holder's one post of this batch and step. -/
theorem honest_of (hs : SetupOk st) {P} (mk : Made y.2.2.1 T Nm L g P) {l δ}
    (sg : ((l, false), (Log.context, Log.bytesOf δ)) ∈ g.signed) (hl : l ∈ committee st) {m : Member F (τ G)} {s k u n sq}
    (ca : CellAt y.2.2.1 T Nm L s m (ctxDig Nm k) l u δ) (rt : Rooted y.2.2.1 L n sq s k) :
    P l n.1.val s = some δ ∧ ∃ (w : Member F (τ G)) (v : Body F (τ G)) (x : Log.Message), w.out = n.2 ∧
      w.out.card ≤ st.f.val ∧ (l, k, v) ∈ g.σ.log ∧ HeadOf y.2.2.1 T Nm L s w (ctxDig Nm k) l x ∧ x.id = δ ∧
      ∀ (r : Member F (τ G)) (x' : Log.Message), r.out = n.2 → r.squares.getD 0 = sq → x'.parts = x.parts →
        x'.body = x.body → bodyAt y.2.2.1 r s l x' = v := by
  obtain ⟨β, s', δ', a1, a2, a3, w, k', v, x, -, b2, -, b4, b5, b6, rfl, b7⟩ :=
    (mk.signed _ sg rfl).resolve_left fun a => by cases a.1
  obtain rfl : δ = x.id := Session.Proof.bytesOf_inj a2
  obtain ⟨u', c1, c2⟩ := b6
  obtain ⟨d1, -, rfl, -⟩ := ca.same hs hit hl hl c1
  obtain ⟨rfl, d2, d3⟩ := rt.inj hit b5 d1
  obtain rfl := d2 fun e => by cases a1.2 e
  exact ⟨a3, w, v, x, rfl, b2, b4, ⟨u', c1, c2⟩, rfl, fun r x' e1 e2 => b7 r x' (fun _ => e1) fun e => e2.trans (d3 e)⟩

variable (ok : Ok G) (k : Known y.2.2.1 T Nm L g)
include ok k
theorem fix_signed {d : Dig} {b} (hc : ∀ a ∈ cells T Nm vk y g (.fix d b), a ∈ L) {l} (hl : l ∈ committee st)
    (sg : ((l, true), rootMsg st T (rootOf G d) l.val) ∈ g.signed) : Host.Signed g.σ l (rootOf G d) := by
  obtain ⟨P, mk⟩ := k.made
  simp only [cells] at hc
  generalize rootOf G d = δ at hc sg ⊢
  have bt : ∀ v ∈ [27, 0] ++ Log.bytesOf δ, v < 256 := fun v w => by
    rcases List.mem_append.1 w with w | w
    · simp at w; omega
    · exact bytesOf_lt δ v w
  have e : tabCell G (dig st.sid) l.val ([27, 0] ++ Log.bytesOf δ) = some _ :=
    dif_pos (by rw [List.length_append, Log.Proof.bytesOf_length]; decide)
  generalize (Sum.inr _ : Cell G) = a at e
  have ha : a ∈ L := hc a (List.mem_filterMap.2 ⟨l, party hl, e⟩)
  have v : tabled T (dig st.sid) l.val ([27, 0] ++ Log.bytesOf δ) = valOf y.2.2.1 T Nm a := by
    rw [tabled_eq y.2.2.1 T Nm, e]; rfl
  rcases mk.signed _ sg rfl with ⟨-, c, i, u, a1, a2, a', a3, a4, a5⟩ |
    ⟨β, s, δ', a1, a2, -, w, k', v', x, -, b2, b3, b4, b5, ⟨u, c1, c2, c3⟩, rfl, b7⟩
  · obtain rfl := cell_inj hit ha a4 (v.symm.trans (Session.Proof.bytesOf_inj a5))
    obtain ⟨rfl, -, rfl⟩ := tabCell_inj bt a1 e a3
    exact absurd ⟨rfl, rfl⟩ a2
  obtain rfl := a1.1 rfl
  obtain rfl : k' = .sid := b5
  have ca : CellAt y.2.2.1 T Nm L .show w (dig st.sid) l ([27, 0] ++ Log.bytesOf δ) x.id :=
    ⟨bt, rfl, a, by rw [postCell_tab (by simp)]; exact e, ha, (Session.Proof.bytesOf_inj a2).symm.trans v⟩
  obtain rfl := (ca.same ok.2.1 hit hl hl c1).2.2.2 rfl b2 (Finset.mem_sdiff.1 b3).2
  have f := (formed_head st.n.val 27 [] (Log.bytesOf δ) (.inl rfl)).1
  have r := b7 w x (fun _ => rfl) (fun _ => rfl) rfl rfl
  rw [if_pos ⟨f, .inr rfl⟩] at c3
  refine .inr ?_
  rw [← r, bodyAt, bodyOf, c3] at b4
  rwa [← digIn_bytes δ [], List.append_nil]

variable {c : Slice U8} (hc : ∀ a ∈ cells T Nm vk y g (.round j c), a ∈ L)
include hc
omit k in
theorem apart (ht : ¬ ∃ p ∈ fresh T Nm vk j (Rust.nats c.val) y g, ∃ p' ∈ fresh T Nm vk j (Rust.nats c.val) y g, p ≠ p' ∧
    cutPart (committee st \ (g.σ.mem j).out).card p = cutPart (committee st \ (g.σ.mem j).out).card p') (sk ca) :
    Setting.Apart (G := G) ⟨T, Nm, vk, y, g, j, Rust.nats c.val, sk, ca⟩ := by
  obtain ⟨c1, -, c3, c4, -, c6, c7, -⟩ := round_cells hc
  refine ⟨marks_apart hit c1, fun s l x hx z hz => slice_apart hit c1 (c4 _ ?_), fun m' o l z eo hz => slice_apart hit c1 ?_,
    fun hl l r z hz => ?_, fun p a p' b e => by_contra fun n => ht ⟨p, a, p', b, n, e⟩⟩
  · obtain ⟨-, x', e, -⟩ := inbox_fst (k := x.1) (a := x.2) hx
    have := (Finset.mem_sdiff.1 (Option.ite_none_right_eq_some.1 (Option.ite_none_right_eq_some.1 e).2).1).1
    exact List.mem_flatMap.2 ⟨s, step_mem s, List.mem_filterMap.2 ⟨l, party this, by
      rw [show (inboxOf T Nm vk j (Rust.nats c.val) y g).1 s l = some x from hx, Option.bind_some, hz]; rfl⟩⟩
  · rw [show outcome T Nm vk j (Rust.nats c.val) y g = _ from eo] at c7
    have : l ∈ parties st := by_contra fun n => by rw [post_slices ok.2.1 eo l n] at hz; cases hz
    exact c7 _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨l, this, by rw [hz]⟩)))
  · by_cases w : l ∈ parties st
    · have hr := trueSlices_active hz
      rw [mem_active] at hr
      refine slice_apart hit c1 (c6 _ ?_)
      rw [replayCells, if_pos hl]
      exact List.mem_flatMap.2 ⟨l, w, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨r, party (Finset.mem_sdiff.1 hr).1, congrArg (fun o => Sum.inl (In.slice o)) hz⟩)))⟩
    · obtain rfl := trueSlices_none (seedsIn_active fun a => w (party (Finset.mem_sdiff.1 (mem_active.1 a)).1)) hz
      exact slice_apart hit c1 (c1 _ (by simp [markCells]))

theorem own_slices {x} (hx : postAt y.2.2.1 T Nm vk g.known (g.σ.mem j) j (Rust.nats c.val)
    (contexts T Nm vk g.known (g.σ.mem j) (g.trail j) j (Rust.nats c.val) y .spread) .spread j = some x) {k' u}
    (hu : (j, k', Body.spread u) ∈ g.σ.log) : x.id ≠ u j := by
  obtain ⟨a1, v, a2, -⟩ := postAt_head (SessionTop.Proof.Cells.nats_byte c.val) (short c) (round_cells hc).2.2.1 hx
  obtain ⟨d, d1, d2⟩ := a2.table (a2.other nofun)
  obtain ⟨o, o1, o2⟩ := k.spread j (party (Finset.mem_sdiff.1 a1).1) k' u hu
  rw [d2, o2]
  exact table_ne hit o1 d1

variable (gd : Good T Nm y j (g.σ.mem j) (g.trail j)) (hl : (g.σ.mem j).last = some .reveal)
include gd hl
omit hit ok in
theorem replay_noted {s l x} (hx : (trailTo T Nm vk g.known (g.σ.mem j) (g.trail j) j (Rust.nats c.val) y
    (catchUp (host y).plan (g.σ.mem j) (inboxOf T Nm vk j (Rust.nats c.val) y g))).first s l = some x) :
    let n := catchUp (host y).plan (g.σ.mem j) (inboxOf T Nm vk j (Rust.nats c.val) y g)
    l ∈ committee st ∧ ∃ k, n.seen s l = some (k, bodyAt y.2.2.1 n s l x) ∧ HeadOf y.2.2.1 T Nm L s n (ctxDig Nm k) l x := by
  obtain ⟨J, sn, tw, e, -⟩ := split_catchUp (host y).plan (g.σ.mem j) (inboxOf T Nm vk j (Rust.nats c.val) y g)
  rw [trailTo, if_neg (by rw [e]; show (g.σ.mem j).last ≠ none; rw [hl]; nofun)] at hx
  obtain ⟨-, a1, -, k', a2, -, a3⟩ := noted_grows k gd (fun _ => id) hc grows_catchUp hx
  exact ⟨(Finset.mem_sdiff.1 a1).1, k', a2, a3⟩
theorem special_slices {l x} (hx : (trailTo T Nm vk g.known (g.σ.mem j) (g.trail j) j (Rust.nats c.val) y
    (catchUp (host y).plan (g.σ.mem j) (inboxOf T Nm vk j (Rust.nats c.val) y g))).first .spread l = some x) :
    let i := inboxOf T Nm vk j (Rust.nats c.val) y g
    x.id ≠ y.2.2.1 (.slice (trueSlices (host y).plan ((host y).tablesOf (g.σ.mem j) i) (catchUp (host y).plan (g.σ.mem j) i)
      (seedsIn (host y).plan (g.σ.mem j) (view (host y).plan (g.σ.mem j) i).1) l l)) := by
  obtain ⟨a1, k', -, v, a2, -⟩ := replay_noted k hc gd hl hx
  obtain ⟨d, d1, d2⟩ := a2.table (a2.other nofun)
  intro i
  rw [d2]
  refine table_ne hit ((round_cells hc).2.2.2.2.2.1 _ ?_) d1
  rw [replayCells, if_pos hl]
  exact List.mem_flatMap.2 ⟨l, party a1, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.2 ⟨l, party a1, rfl⟩)))⟩
theorem junk_held {l d} (hd : (g.σ.mem j).held l = some d) : junk T Nm vk j (Rust.nats c.val) y g l ≠
    some ((host y).plan.id (runOf (host y).plan (g.σ.mem j)) l d) := by
  intro e
  rw [junk, if_pos hl] at e
  split at e
  swap
  · cases e
  rename_i w
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨a1, k', a2, v, a3, a4, a5⟩ := replay_noted k hc gd hl hx
  rw [w] at a2
  obtain ⟨b, b1, b2⟩ := a3.table (postIn_bad ok.2.1 a4 (fun f => a5.trans (if_pos ⟨f, .inl (by decide)⟩))
    (Prod.mk.inj (Option.some.inj a2)).2.symm _)
  refine table_ne hit ((round_cells hc).2.2.2.2.1 _ (List.mem_filterMap.2 ⟨l, party a1, by rw [hd]; rfl⟩)) b1 ?_
  rw [← b2, e]; rfl

omit gd hl in
/-- The filter drops no post of a party whose signatures in the delivery are all its own. -/
theorem kept_posts {l} (he : l ∉ g.σ.exposed) (hs : ∀ o ∈ passed T Nm vk g.known (g.σ.mem j) (g.trail j) j
    (Rust.nats c.val) y, o.1 = (l, false) → (o.1, o.2.1) ∈ g.signed) (s : Step) :
    let i := inboxOf T Nm vk j (Rust.nats c.val) y g
    ((host y).filtered g.σ i).1 s l = i.1 s l ∧ ((host y).filtered g.σ i).2 s l = i.2 s l := by
  obtain ⟨-, -, c3, -, -, -, -, c8⟩ := round_cells hc
  obtain ⟨P, mk⟩ := k.made
  have hb := SessionTop.Proof.Cells.nats_byte c.val
  intro i
  rcases e : postAt y.2.2.1 T Nm vk g.known (g.σ.mem j) j (Rust.nats c.val)
    (contexts T Nm vk g.known (g.σ.mem j) (g.trail j) j (Rust.nats c.val) y s) s l with _ | x
  · have e1 : i.1 s l = none := Option.map_eq_none_iff.2 e
    have e2 : i.2 s l = none := Option.map_eq_none_iff.2 (by rw [e]; rfl)
    exact ⟨by show (i.1 s l).filter _ = _; rw [e1]; rfl, by show (i.2 s l).filter _ = _; rw [e2]; rfl⟩
  obtain ⟨a1, a2⟩ := postAt_head hb (short c) c3 e
  have hl := (Finset.mem_sdiff.1 a1).1
  obtain ⟨⟨v, p1⟩, p2⟩ := passed_of hb (short c) c3 e
  obtain ⟨u, ca, -⟩ := id a2
  obtain ⟨q1, w, body, x', q2, q3, q4, q5, q6, q7⟩ := honest_of hit ok.2.1 mk (hs _ p1 rfl) hl ca (c8 s)
  obtain ⟨-, r1, r2⟩ := a2.same ok.2.1 hit a1 q2.symm ((congrArg Finset.card q2).symm.trans_le q3) q5 q6.symm
  have e1 : i.1 s l = some (_, gotUp y.2.2.1 T g.known (g.σ.mem j) j s l x) := Option.map_eq_some_iff.2 ⟨x, e, rfl⟩
  have e2 : i.2 s l = none := by
    refine Option.map_eq_none_iff.2 ?_
    rw [e]
    refine if_neg fun t => ?_
    rcases of_decide_eq_true t with t | ⟨x₀, t1, t2⟩
    · obtain ⟨δ, v', u', t1, t2, t3⟩ := p2 t
      exact t1 (Option.some.inj ((honest_of hit ok.2.1 mk (hs _ t2 rfl) hl t3 (c8 s)).1.symm.trans q1))
    · obtain ⟨-, -, t3, k₀, -, t4, u', t5, -⟩ := k.noted j s l x₀ t1
      exact t2 (Option.some.inj ((honest_of hit ok.2.1 mk (t3 he) hl t5 t4).1.symm.trans q1))
  refine ⟨?_, by show (i.2 s l).filter _ = _; rw [e2]; rfl⟩
  show (i.1 s l).filter _ = _
  rw [e1]
  refine if_pos (decide_eq_true ?_)
  show Host.Counts _ _ _ _ _ (gotUp y.2.2.1 T g.known (g.σ.mem j) j s l x).1
  rw [gotUp_fst]
  exact ⟨bodyAt_step .., bodyAt_parses ok.2.1 .., .inr (by rw [q7 _ x rfl rfl r1 r2]; exact q4)⟩

end Refine.Seed.BatchTop.Proof.Cells
