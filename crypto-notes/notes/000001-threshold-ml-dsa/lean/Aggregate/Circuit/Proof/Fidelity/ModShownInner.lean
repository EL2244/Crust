import Aggregate.Circuit.Proof.Fidelity.ModShownFold
import Aggregate.Circuit.Proof.Fidelity.ModShownRead
import Aggregate.Circuit.Proof.Fidelity.ShownVerifier
/-! # The inner proof's part of the outer relation: from a forced run to the game's chain, rows and verdict

This module turns a run of the inner verifier that the outer circuit forces into what the security game sees: a chain
of hash calls, the rows that the openings show, and an accepting verdict. It serves item 3 of the outer relation in
section 8 of specs/moraine-two-layer.md, where the inner verifier accepts on `com`, the bitmap, the message digest and the digest
words. The main theorem `inner_shown` states that the hash database holds a clash (two cells of one label with one
digest) or that `InnerShown` holds for some rows. It assumes a system `y` from a tested list `ys`, a forced run under
the chain's salt, a chain that lists the run's calls and agrees with the database, opened rows and nodes that are
hashed in the database, and one message list whose `MM` value is the run's `Mv`. The lemmas `sizes_eq` and
`trees_labels` relate the shapes of the inner proof's trees to their sizes and hash labels. -/
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fields Aggregate.Iop.InnerGame Aggregate.Iop.MessageClaim Aggregate.Iop.Mod.InnerGame Aggregate.Iop.Mod.Scheme Compressed

open Classical Finset
open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Events Aggregate.Iop.WalkGame
open Aggregate.Iop.Fidelity.Ran hiding sizes Forces
open Aggregate.Iop.Fidelity.Shown hiding game Play Ruled Ok kindOf_eq head_eq Parsed parsed fold_ok fold_ok_game derived_of sizes_one Got got_all opening_eq FoldShown fold_shown spread sizes_eq trees_labels lists_linked
open Aggregate.Iop.InnerGame (Labels nums wordOfCell)
open Aggregate.Iop.Mod.InnerGame (Head Reader trees IsC0 reading Miss Serves)

namespace Aggregate.Iop.Mod.Fidelity

open Aggregate.Iop.Fields (K E4)

/-- `InnerShown` collects what a run `t` of the inner verifier shows in the game for system `y`, read against the hash
database `D`. The fields `salt`, `admits` and `kind` say that the chain `ch` starts under `salt`, that `y.kind` admits
its start, and that `kindOf ys` picks `y.kind` there. The field `head` says that the head read at the start is the one
built from the bitmap `bm`, the count `t.s` of used slots and the digest words `t.clear`, while `com` and `dg` say
that the first message holds `com` and the 7 words `dg` of the message digest at their places. The fields `linked`,
`runs`, `hashed` and `cuts` say that `ch` is linked in `D`, that the game runs it, that `rows` are hashed along it,
and that its messages are cut as `y.kind` prescribes. The field `accepts` says that, if `D` records a value `v` for
the last hash input `ch.last` and claims 0 to 4 of `t.left` hold on the tables of `y.pinned`, then the game accepts
`ch` with the values `ch.vals D` and `v`, for every message list `ρ` whose `MessageClaim.MM` value at `t.left.zo`,
`t.left.zc` is `t.left.Mv`, every `w`, and all openings `opened` that extend `rows`. -/
structure InnerShown {β : Type} (ys : List (Shown.System β)) (d : Doms) (y : Shown.System β)
    (D : DB (Cell sorts) sorts.Val) (salt : sorts.Salt) (com bm dg : List K) (t : Ran.Run)
    (ch : Chain sorts) (rows : Pos → Option sorts.Ws) : Prop where
  salt : ch.start.salt = salt
  admits : y.kind.Admits ch.start
  kind : kindOf ys ch.start = some y.kind
  head : headAt y.kind ch.start = head y.kind.cls bm t.s t.clear
  com : cut (y.kind.words 0 ch.start.msg) y.kind.cls.before.length y.kind.coms = com
  dg : cut (y.kind.words 0 ch.start.msg) (y.kind.atS + 1) 7 = dg
  linked : (game ys d).Linked D ch
  runs : (game ys d).runs ch
  hashed : Hashed (game ys d) D ch rows
  accepts : ∀ v, D ch.last = some v → ∀ ρ : List sorts.Txt,
    MM y.kind.cls.pins.n (Scheme.word (ρ.map Subtype.val)) t.left.zo t.left.zc = t.left.Mv →
    (∀ i < 5, ClaimFold.Holds (entrySum y.pinned.MU y.pinned.M y.pinned.key)
      (claim y.pinned.MU y.pinned.M y.pinned.Cz y.kind.cls.pins.n 0 t.left i)) →
    ∀ w opened, (∀ p ws, rows p = some ws → opened p = some ws) →
      (game ys d).accepts ⟨ch, [ρ], w, opened⟩ (ch.vals D) v
  cuts : Cut y.kind ch

theorem sizes_eq {T : Sorts} (b : Labels T) (Z : Statement) :
    sizes Z = (InnerGame.trees b Z).map fun t => (t.capLog, t.steps, t.rowLen) := by
  simp only [sizes, InnerGame.trees, Iop.InnerGame.trees, List.map_append, List.map_map, List.cons_append,
    List.modifyHead_cons, List.map_cons]
  rfl

theorem trees_labels {T : Sorts} (b : Labels T) (Z : Statement) {j : ℕ} {t : WalkGame.Shape T}
    (h : (InnerGame.trees b Z)[j]? = some t) :
    t.leafLab = (if j = 0 then b.regLeaf Z.pins.n else b.leaf) ∧
      t.nodeLab = if j = 0 then b.regNode Z.pins.n else b.node := by
  cases j with
  | zero =>
    simp only [InnerGame.trees, Iop.InnerGame.trees, List.cons_append, List.modifyHead_cons,
      List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact ⟨rfl, rfl⟩
  | succ j =>
    have m : t ∈ (InnerGame.trees b Z).tail := by
      rw [← List.getElem?_tail] at h; exact List.mem_of_getElem? h
    simp only [InnerGame.trees, Iop.InnerGame.trees, List.cons_append, List.modifyHead_cons, List.tail_cons,
      List.nil_append, List.mem_cons, List.mem_map] at m
    rcases m with rfl | rfl | rfl | ⟨x, -, rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem inner_shown {β : Type} {ys : List (Shown.System β)} {d : Doms} (hok : Tested ys d)
    {y : Shown.System β} (hy : y ∈ ys) {u : (ℕ → K) → ℕ → K} {D : DB (Cell sorts) sorts.Val}
    {salt : sorts.Salt} {s : ℕ → K} (hs : ∀ i < 7, s i = wide salt i) {com bm dg : List K}
    {t : Ran.Run} {ch : Chain sorts}
    (hF : Forces (Shown.unit u) y.kind.cls y.kind.steps y.pinned.MU y.pinned.M y.pinned.Cz
      y.pinned.key s com bm dg t)
    (hL : Shown.Lists (Shown.unit u) salt (Fields.word y.kind.cls.tag) ch t.last.ended)
    (hA : ∀ c ∈ ch.prefixes, Agrees (Shown.unit u) D c.last)
    (hO : ∀ o ∈ t.opened, HashCalled (Shown.unit u) D salt d.tag (y.kind.cls.doms o.tree).1 o.row ∧
      ∀ w ∈ o.kids, HashCalled (Shown.unit u) D salt d.tag (y.kind.cls.doms o.tree).2 w)
    (ρ₀ : MsgList)
    (h₀ : MM y.kind.cls.pins.n (Scheme.word ρ₀) t.left.zo t.left.zc = t.left.Mv) :
    (game ys d).system.ST D ∨ ∃ rows, InnerShown ys d y D salt com bm dg t ch rows := by
  by_cases hst : (game ys d).system.ST D
  · exact .inl hst
  refine .inr ?_
  obtain ⟨hs1, hbm, hdg, hcom, hcap0, hcl, hsp, h1, hopen, hrun⟩ := hF
  have kok : KindOk d y.kind := (hok.systems y hy).2.2.2.1
  have n12 := kok.n_le
  obtain ⟨-, -, -, -, k1, k2, k3, k4, k5, ksound, klead, krest⟩ := kok
  set k := y.kind with hk
  set h := head k.cls bm t.s t.clear with hh
  set b := (innerReader ys d).labels with hb
  set ts := InnerGame.trees b (h.on [] 0) with hts
  obtain ⟨krounds, ksites, -⟩ := krest bm t.s t.clear [] hs1
  have spr : Spread ts (innerRounds (h.on [] 0).old) := spread _ _
  obtain ⟨c1, c2, c3⟩ := hL.start
  have tree : ∀ o ∈ t.opened, ∃ t' ∈ ts[o.tree]?,
      Ran.Opens (Shown.unit u) k.cls s (t'.capLog, t'.steps, t'.rowLen) (t.cap o.tree) o := by
    intro o ho
    obtain ⟨tr, htr, hop⟩ := hopen o ho
    rw [sizes_eq b, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff] at htr
    obtain ⟨t', ht', rfl⟩ := htr
    exact ⟨t', ht', hop⟩
  let top (j e : ℕ) : sorts.Dig := digest ((Ran.entries j (t.cap j)).getD e []) 0
  have paths : ∀ o ∈ t.opened, ∃ t' ∈ ts[o.tree]?, Shown.Path (game ys d) D salt t' (top o.tree) o := by
    intro o ho
    obtain ⟨t', ht', hop⟩ := tree o ho
    obtain ⟨l1, l2⟩ := trees_labels b _ ht'
    refine ⟨t', ht', path_of hs (fun _ _ => rfl) ?_ ?_ ?_ ?_ hop (k1 ▸ (hO o ho).1) (k1 ▸ (hO o ho).2)⟩
    · rw [l1, Ran.Class.doms, k1]; split_ifs
      · rw [k4]; rfl
      · rw [k2]; rfl
    · rw [l2, Ran.Class.doms, k1]; split_ifs
      · rw [k5]; rfl
      · rw [k3]; rfl
    · rw [Ran.Class.doms]; split_ifs
      · exact (hok.doms.2 _ (.inr (.inr ⟨_, .inl k4⟩))).1
      · exact (hok.doms.2 _ (.inl k2)).1
    · rw [Ran.Class.doms]; split_ifs
      · exact (hok.doms.2 _ (.inr (.inr ⟨_, .inr k5⟩))).1
      · exact (hok.doms.2 _ (.inr (.inl k3))).1
  have hw0 : (k.cls.first com bm dg t).length = k.atCap := by
    simp only [Ran.Class.first, List.length_append, List.length_map, List.length_replicate,
      List.length_singleton, hbm, hdg, hcom, hcl, hsp, Kind.atCap, Kind.atClear, Kind.atS,
      Kind.coms, Kind.bms]
  have hc1 : (t.cap 1).length % 7 = 0 ∧ k.atCap + (t.cap 1).length = k.len ∧ t.cap 1 ≠ [] := by
    obtain ⟨tr, htr, e⟩ := h1
    replace htr : (Ran.sizes ((k.cls.head k.clearAt [] 0 []).on [] 0))[1]? = some tr :=
      (sizes_one (h.on [] 0) ((k.cls.head k.clearAt [] 0 []).on [] 0) rfl rfl).symm.trans htr
    refine ⟨by omega, ?_, List.ne_nil_of_length_pos (by rw [e]; positivity)⟩
    rw [Kind.len, List.getD_eq_getElem?_getD, htr, Option.getD_some, ← e]
  obtain ⟨hreach, hend, hsince⟩ := started_ok (X := Shown.unit u) (salt := s) (tag := Fields.word k.cls.tag)
    (k.cls.first com bm dg t) (t.cap 1) hc1.1
  dsimp only at hrun
  set m := started (Shown.unit u) s (Fields.word k.cls.tag) (k.cls.first com bm dg t) (t.cap 1) with hm
  have hlen : m.since.length = k.len := by rw [hsince, List.length_append, hw0, hc1.2.1]
  have hne : m.since ≠ [] := by rw [hsince]; simp [hc1.2.2]
  let trs (w : Pos → Option sorts.Ws) : Trees K sorts.Ws :=
    ⟨rowsOf ts w, fun j x => ∃ p, locate ts p = some (j, [], x) ∧ w p ≠ none, t.cap⟩
  have run : ∀ ρ, MM k.cls.pins.n (Scheme.word ρ) t.left.zo t.left.zc = t.left.Mv →
      ∀ w : Pos → Option sorts.Ws, (∀ p ws, Shown.table ts t.opened p = some ws → w p = some ws) → _ := fun ρ hρ w hw =>
    hrun ρ sorts.Ws (wordOfCell (foldReader ys)) (trs w) hρ rfl fun o ho => by
      obtain ⟨a, p, hp, hr⟩ := table_row hst spr paths ho
      refine ⟨⟨p, hp, by simp [hw p _ hr]⟩, fun i => ?_⟩
      rw [show (trs w).row o.tree o.x = input o.row from rowsOf_eq hp (hw p _ hr), wordOfCell_eq,
        input_val a]
  obtain ⟨out₀, hq₀, -⟩ := run ρ₀ h₀ _ fun _ _ a => a
  obtain ⟨r₀, hr₀, e₀⟩ := first_round (μ := _) (k := _) hq₀ hreach hend hne (hlen ▸ ksound) klead
  have hcuts : t.last.ended.reverse.map (fun r => r.reverse.map List.length) = k.cuts :=
    cuts_eq (h := hq₀) (hw := hw0) (hc := by omega)
  have msg0 : k.words 0 ch.start.msg = k.cls.first com bm dg t ++ t.cap 1 := by
    obtain ⟨a, ha, ea⟩ := hL.msg_zero.2
    rw [words_eq hcuts hL.short ha ea, ← hsince, ← e₀]
    rw [Option.mem_def, ← List.head?_eq_getElem?, List.head?_reverse, hr₀] at ha
    rw [Option.some.inj ha]
  have P := parsed c2 msg0 hs1 (hs1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    hbm hdg hcom hcl hsp h1
  have hkind : kindOf ys ch.start = some k := kindOf_eq hok hy P.admits
  have hhead : (innerReader ys d).head ch.start = some h := by rw [head_eq hkind, P.head]
  have htrees : (InnerGame.reading (innerReader ys d) (foldReader ys)).trees ch.start = ts := by
    simp only [InnerGame.reading, hhead, Option.elim_some]; rfl
  have hadm : (InnerGame.reading (innerReader ys d) (foldReader ys)).admits ch.start := by
    simp [InnerGame.reading, hhead]
  obtain ⟨-, w1, -, -, -, w2⟩ := Walk.walk_sound K Q _ _ (Shown.unit u) s _ _ _ _ _ _ _ hreach hend hne (hlen ▸ ksound) hq₀
  rw [length_cells, ← c3, krounds] at w1
  replace w1 : ch.round + 1 = innerRounds (h.on [] 0).old := w1
  rw [ivFs_salt hs, hlen] at w2
  refine ⟨Shown.table ts t.opened, c1, P.admits, hkind, P.head, P.comAt, P.dgAt,
    hL.linked hA fun _ => rfl, ⟨hadm, ?_⟩, ?_, ?_, by rw [Cut, ← hcuts]; exact lists_cut hL⟩
  · simp only [InnerGame.reading, hhead, Option.elim_some]; omega
  · refine table_hashed hst spr (c1 ▸ paths) (fun p => ?_) (fun _ => rfl) (fun _ => rfl) ?_
    · show (if _ then _ else _) = _
      rw [if_pos hadm, htrees]; rfl
    intro o ho t' ht' e he
    have caps : ∀ pre : Chain sorts, pre.start = ch.start → pre.round = t'.round → ∀ g,
        ((innerReader ys d).caps ch.start t'.round (lastMsg pre))[t'.first + e]? = some g →
        ((game ys d).caps pre)[t'.first + e]? = some g := by
      intro pre a1 a2 g hg
      show (if (InnerGame.reading (innerReader ys d) (foldReader ys)).admits pre.start then List.take
        (WalkGame.entries ((InnerGame.reading (innerReader ys d) (foldReader ys)).trees pre.start) pre.round)
        ((innerReader ys d).caps pre.start pre.round (lastMsg pre)) else [])[_]? = _
      have := spr.entries_le ht'
      rw [a1, if_pos hadm, htrees, a2, List.getElem?_take_of_lt (by omega), hg]
    obtain ⟨t'', ht'', hc, -⟩ := tree o ho
    obtain rfl := Option.some.inj (ht'.symm.trans ht'')
    replace hc : (t.cap o.tree).length = 7 * 2 ^ t'.capLog := hc
    have hent : ∀ w : List K, w.length = 7 * 2 ^ t'.capLog → ∀ j,
        ((Ran.entries j w).map (digest · 0))[e]? = some (digest ((Ran.entries j w).getD e []) 0) := by
      intro w hw j
      have : e < (Ran.entries j w).length := by rw [length_entries, hw]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
    generalize hj : o.tree = j at *
    rcases j with _ | _ | j
    · obtain rfl : _ = t' := Option.some.inj ht'
      refine ⟨_, hL.msg_zero.1, rfl, caps (.first ch.start) rfl rfl _ ?_⟩
      have he' : e < (t.cap 0).length / 7 := by
        rw [hc, Nat.mul_div_cancel_left _ (by norm_num)]; exact he
      show ((innerReader ys d).caps ch.start 0 ch.start.msg)[0 + e]? =
        some (digest ((Ran.entries 0 (t.cap 0)).getD e []) 0)
      simp only [innerReader, Shown.innerReader, hkind, Option.elim_some, if_true, P.cap0, ← hcap0,
        Nat.zero_add]
      exact digests_entry he' _
    · obtain rfl : _ = t' := Option.some.inj ht'
      refine ⟨_, hL.msg_zero.1, rfl, caps (.first ch.start) rfl rfl _ ?_⟩
      have l0 : (digests (com.drop 1)).length = 2 ^ k.cls.pins.capLog := by
        simp [digests, hcom]
      show ((innerReader ys d).caps ch.start 0 ch.start.msg)[2 ^ k.cls.pins.capLog + e]? = _
      simp only [innerReader, Shown.innerReader, hkind, Option.elim_some, if_true, P.cap0, P.cap1]
      rw [List.getElem?_append_right (by omega), l0, Nat.add_sub_cancel_left]
      exact hent _ hc _
    · obtain ⟨f0, f1, f2⟩ := spr.later ht' (by omega)
      obtain ⟨pre, m1, m2, m3, a, ha, m4⟩ := hL.msg (r := t'.round) (by omega)
      refine ⟨pre, m1, m2, caps _ m3 m2 _ ?_⟩
      have site : (j + 1 + 1, t'.round) ∈ (sites 0 k.len k.steps).map fun x => (x.1, x.2.1) := by
        rw [ksites b]; exact mem_later.2 ⟨by omega, t', ht', rfl⟩
      obtain ⟨x₀, hx₀, ex₀⟩ := List.mem_map.1 site
      simp only [innerReader, Shown.innerReader, hkind, Option.elim_some, if_neg f1.ne']
      cases hf : (sites 0 k.len k.steps).find? fun x => x.2.1 = t'.round with
      | none => exact absurd (by simpa using congrArg Prod.snd ex₀) (List.find?_eq_none.1 hf x₀ hx₀)
      | some x =>
        have hx := List.mem_of_find?_eq_some hf
        have hr : x.2.1 = t'.round := by simpa using List.find?_some hf
        have : (x.1, x.2.1) ∈ (sites 0 k.len k.steps).map fun x => (x.1, x.2.1) :=
          List.mem_map.2 ⟨x, hx, rfl⟩
        rw [ksites b] at this
        obtain ⟨g1, t₂, g2, g3⟩ := mem_later.1 this
        obtain ⟨g4, -⟩ := spr.later g2 g1
        have ej : x.1 = j + 1 + 1 := spr.unique (E := 0) g2 ht' (g3.trans hr) (by omega)
          (by positivity) (by omega) (by positivity)
        have ec := w2 x hx
        rw [hr, cells_at ha, ← words_eq hcuts hL.short ha m4, ej] at ec
        simp only [Option.map_some, Option.getD_some, f0, Nat.zero_add, ej]
        rw [show cut (k.words t'.round (lastMsg pre)) x.2.2.1 x.2.2.2 = t.cap (j + 1 + 1) from ec.symm]
        exact hent _ hc _
  · intro v hv ρ hρ five w opened hw
    obtain ⟨out, hq, hgood⟩ := run (ρ.map Subtype.val) hρ opened hw
    obtain ⟨-, -, a1, a2, -, -⟩ :=
      Walk.walk_sound K Q _ _ (Shown.unit u) s _ _ _ _ _ _ _ hreach hend hne (hlen ▸ ksound) hq
    obtain ⟨b1, b2⟩ := reread_walk (readQ (InnerGame.innerQ (wordOfCell (foldReader ys)) e4
      (h.on (ρ.map Subtype.val) 0)) k.steps k.len)
      (Shown.calls (Shown.unit u) (ivFs (Shown.unit u) (wide salt) (Fields.word k.cls.tag)) t.last.ended)
      (rowsOf ts opened) t.last.since fun a ha c hc => by
        have m := List.mem_map_of_mem (f := Prod.fst) ha
        rw [calls_fst] at m
        obtain ⟨r, hr, e⟩ := List.mem_map.1 m
        exact hL.short r (List.mem_reverse.1 hr) c (List.mem_reverse.1 (e ▸ hc))
    have ecut : (Shown.calls (Shown.unit u) (ivFs (Shown.unit u) (wide salt) (Fields.word k.cls.tag)) t.last.ended).map
        (fun a => a.1.map List.length) = k.cuts :=
      (List.map_map (g := List.map List.length) (f := Prod.fst)).symm.trans
        (by rw [calls_fst, List.map_map, ← hcuts]; rfl)
    rw [ivFs_salt hs, hlen, cells_by_calls, List.map_map] at a1 a2
    rw [ecut, ← hL.past hA (InnerGame.reading (innerReader ys d) (foldReader ys)) (fun _ _ => rfl)
      (fun _ => rfl) hv] at b1 b2
    replace a1 := b1.trans a1
    replace a2 := fun a (ha : a ∈ _) => a2 a (b2 ▸ ha)
    have eq : (InnerGame.reading (innerReader ys d) (foldReader ys)).q ch.start ρ = reread (readQ
        (InnerGame.innerQ (wordOfCell (foldReader ys)) e4 (h.on (ρ.map Subtype.val) 0)) k.steps k.len) k.cuts := by
      simp only [InnerGame.reading, innerReader, hkind, Option.elim_some]
      rw [P.head]
    have er : (InnerGame.reading (innerReader ys d) (foldReader ys)).rows ch.start
        (fun p => {a | opened p = some a}) = rowsOf ts opened := by
      rw [← htrees]; rfl
    refine ⟨fun _ => [t.last.since], out, ?_, fun h' hh' x hx => ?_, ?_⟩
    · show FlatQ.ends _ (FlatQ.walk _ _ ((InnerGame.reading _ _).q ch.start ρ)) _ = _
      rw [eq, er]; exact a1
    · obtain rfl : h = h' := Option.some.inj (hhead.symm.trans hh')
      exact hgood five x hx
    · show ∀ a ∈ FlatQ.places _ _ _ ((InnerGame.reading _ _).q ch.start ρ), ∃ p,
        locate ((InnerGame.reading _ _).trees ch.start) p = _ ∧ _
      rw [eq, er, htrees]; exact a2

end Aggregate.Iop.Mod.Fidelity
