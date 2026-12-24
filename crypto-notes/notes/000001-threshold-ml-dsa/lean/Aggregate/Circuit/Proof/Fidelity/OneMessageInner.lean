import Aggregate.Circuit.Proof.Fidelity.Gadget
import Aggregate.Circuit.Proof.Fidelity.OneMessageRead
import Aggregate.Circuit.Proof.Fidelity.ShownVerifier
import Aggregate.Outer.Proof.Decoder.Top
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fields Aggregate.Iop.MessageClaim Aggregate.Iop.Mod.Fidelity Aggregate.Iop.OneMessageInner Compressed

open Classical Finset

namespace Aggregate.Iop.Fidelity.OneMessage

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Ran Aggregate.Iop.Fidelity.Shown Aggregate.Iop.InnerGame Aggregate.Iop.Events Aggregate.Iop.WalkGame
open Aggregate.Iop.Fields (K E4)

structure InnerShown {β : Type} (ys : List (System β)) (d : Doms) (y : System β)
    (D : DB (Cell sorts) sorts.Val) (salt : sorts.Salt) (m : List Octet) (com bm : List K)
    (t : Ran.Run) (ch : Chain sorts) (rows : Pos → Option sorts.Ws) : Prop where
  salt : ch.start.salt = salt
  admits : Admits y.kind ch.start
  kind : kindOf ys ch.start = some y.kind
  head : OneMessage.head y.kind ch.start = y.kind.cls.head y.kind.clearAt bm t.s t.clear
  message : OneMessage.message y.kind ch.start = m
  com : cut (y.kind.words 0 ch.start.msg) (atCom y.kind) y.kind.coms = com
  linked : (game ys d).Linked D ch
  runs : (game ys d).runs ch
  hashed : Hashed (game ys d) D ch rows
  accepts : ∀ v, D ch.last = some v →
    (∀ i < 5, ClaimFold.Holds (entrySum y.pinned.MU y.pinned.M y.pinned.key)
      (claim y.pinned.MU y.pinned.M y.pinned.Cz y.kind.cls.pins.n 0 t.left i)) →
    ∀ w opened, (∀ p ws, rows p = some ws → opened p = some ws) →
      (game ys d).accepts ⟨ch, [], w, opened⟩ (ch.vals D) v
  cuts : Cut y.kind ch

theorem inner_shown {β : Type} {ys : List (System β)} {d : Doms} (hok : Ok ys d)
    {y : System β} (hy : y ∈ ys) {u : (ℕ → K) → ℕ → K} {D : DB (Cell sorts) sorts.Val}
    {salt : sorts.Salt} {s : ℕ → K} (hs : ∀ i < 7, s i = Shown.wide salt i) {m : List Octet}
    (hm : m.length ≤ 207) {com bm : List K} {t : Ran.Run} {ch : Chain sorts}
    (hF : Forces (Shown.unit u) y.kind.cls y.kind.clearAt y.kind.steps y.pinned.MU y.pinned.M y.pinned.Cz
      y.pinned.key s m com bm t)
    (hL : Shown.Lists (Shown.unit u) salt (Fields.word y.kind.cls.tag) ch t.last.ended)
    (hA : ∀ c ∈ ch.prefixes, Agrees (Shown.unit u) D c.last)
    (hO : let hash (tag dom : ℕ) (w : List K) :=
        w.length < 2 ^ 24 ∧ Agrees (Shown.unit u) D (.hash salt (label tag dom) (input w))
      ∀ o ∈ t.opened, hash d.tag (y.kind.cls.doms o.tree).1 o.row ∧
        ∀ w ∈ o.kids, hash d.tag (y.kind.cls.doms o.tree).2 w) :
    (game ys d).system.ST D ∨ ∃ rows, InnerShown ys d y D salt m com bm t ch rows := by
  by_cases hst : (game ys d).system.ST D
  · exact .inl hst
  refine .inr ?_
  obtain ⟨hs1, hbm, hcom, hcap0, hcl, hsp, h1, hopen, hrun⟩ := hF
  have fair : Fair d y.kind := (hok.systems y hy).2.2.2.1
  have kok := fair.1
  have h7 := fair.2.1
  have h20 := fair.2.2.1
  have n12 := kok.n_le
  obtain ⟨-, -, -, -, k1, k2, k3, k4, k5, ksound, klead, krest⟩ := kok
  set k := y.kind with hk
  set h := k.cls.head k.clearAt bm t.s t.clear with hh
  set b := (innerReader ys d).labels with hb
  set ts := trees b (h.on [] 0) with hts
  obtain ⟨krounds, ksites, -⟩ := krest bm t.s t.clear [] hs1
  have spr : Spread ts (innerRounds (h.on [] 0)) := Shown.spread _ _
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
  have hw0 : (first k.cls m com bm t).length = k.atCap := by
    simp only [first, List.length_append, List.length_map, List.length_replicate, List.length_take,
      List.length_drop, length_words, List.length_singleton, hbm, hcom, hcl, hsp, Kind.atCap,
      Kind.atClear, Kind.atS, Kind.coms, Kind.bms]
    omega
  have hc1 : (t.cap 1).length % 7 = 0 ∧ k.atCap + (t.cap 1).length = k.len ∧ t.cap 1 ≠ [] := by
    obtain ⟨tr, htr, e⟩ := h1
    replace htr : (Ran.sizes ((k.cls.head k.clearAt [] 0 []).on [] 0))[1]? = some tr :=
      (sizes_one ((k.cls.head k.clearAt [] 0 []).on [] 0) (h.on [] 0)
        (show k.cls.pins = k.cls.pins from rfl) (show k.cls.ids₁ = k.cls.ids₁ from rfl)).trans htr
    refine ⟨by omega, ?_, List.ne_nil_of_length_pos (by rw [e]; positivity)⟩
    rw [Kind.len, List.getD_eq_getElem?_getD, htr, Option.getD_some, ← e]
  obtain ⟨hreach, hend, hsince⟩ := started_ok (X := Shown.unit u) (salt := s) (tag := Fields.word k.cls.tag)
    (first k.cls m com bm t) (t.cap 1) hc1.1
  dsimp only at hrun
  set m₀ := started (Shown.unit u) s (Fields.word k.cls.tag) (first k.cls m com bm t) (t.cap 1) with hm₀
  have hlen : m₀.since.length = k.len := by rw [hsince, List.length_append, hw0, hc1.2.1]
  have hne : m₀.since ≠ [] := by rw [hsince]; simp [hc1.2.2]
  let trs (w : Pos → Option sorts.Ws) : Trees K sorts.Ws :=
    ⟨rowsOf ts w, fun j x => ∃ p, locate ts p = some (j, [], x) ∧ w p ≠ none, t.cap⟩
  have run : ∀ w : Pos → Option sorts.Ws,
      (∀ p ws, Shown.table ts t.opened p = some ws → w p = some ws) → _ := fun w hw =>
    hrun sorts.Ws wordAt (trs w) rfl fun o ho => by
      obtain ⟨a, p, hp, hr⟩ := table_row hst spr paths ho
      refine ⟨⟨p, hp, by simp [hw p _ hr]⟩, fun i => ?_⟩
      rw [show (trs w).row o.tree o.x = input o.row from rowsOf_eq hp (hw p _ hr), wordAt,
        input_val a]
  obtain ⟨out₀, hq₀, -⟩ := run _ fun _ _ a => a
  obtain ⟨r₀, hr₀, e₀⟩ := first_round (μ := _) (k := _) hq₀ hreach hend hne (hlen ▸ ksound) klead
  have hcuts : t.last.ended.reverse.map (fun r => r.reverse.map List.length) = k.cuts :=
    cuts_eq (h := hq₀) (hw := hw0) (hc := by omega)
  have msg0 : k.words 0 ch.start.msg = first k.cls m com bm t ++ t.cap 1 := by
    obtain ⟨a, ha, ea⟩ := hL.msg_zero.2
    rw [words_eq hcuts hL.short ha ea, ← hsince, ← e₀]
    rw [Option.mem_def, ← List.head?_eq_getElem?, List.head?_reverse, hr₀] at ha
    rw [Option.some.inj ha]
  have P := parsed fair c2 msg0 hm hs1 hbm hcom hcl hsp (by omega)
  have hkind : kindOf ys ch.start = some k := kindOf_eq hok hy P.admits
  have hhead : (innerReader ys d).head ch.start = some h := by rw [(head_eq hkind).1, P.head]
  have htrees : (OneMessageInner.reading (innerReader ys d)).trees ch.start = ts := by
    simp only [OneMessageInner.reading, hhead, Option.elim_some]; rfl
  have hadm : (OneMessageInner.reading (innerReader ys d)).admits ch.start := by
    simp [OneMessageInner.reading, hhead]
  obtain ⟨-, w1, -, -, -, w2⟩ := Walk.walk_sound K Q _ _ (Shown.unit u) s _ _ _ _ _ _ _ hreach hend hne (hlen ▸ ksound) hq₀
  rw [length_cells, ← c3, krounds] at w1
  replace w1 : ch.round + 1 = innerRounds (h.on [] 0) := w1
  rw [ivFs_salt hs, hlen] at w2
  refine ⟨Shown.table ts t.opened, c1, P.admits, hkind, P.head, P.message, P.comAt,
    hL.linked hA fun _ => rfl, ⟨hadm, ?_⟩, ?_, ?_, by rw [Cut, ← hcuts]; exact lists_cut hL⟩
  · simp only [OneMessageInner.reading, hhead, Option.elim_some]
    show _ < innerRounds (h.on [] 0)
    omega
  · refine table_hashed hst spr (c1 ▸ paths) (fun p => ?_) (fun _ => rfl) (fun _ => rfl) ?_
    · show (if _ then _ else _) = _
      rw [if_pos hadm, htrees]; rfl
    intro o ho t' ht' e he
    have caps : ∀ pre : Chain sorts, pre.start = ch.start → pre.round = t'.round → ∀ g,
        ((innerReader ys d).caps ch.start t'.round (lastMsg pre))[t'.first + e]? = some g →
        ((game ys d).caps pre)[t'.first + e]? = some g := by
      intro pre a1 a2 g hg
      show (if (OneMessageInner.reading (innerReader ys d)).admits pre.start then List.take
        (WalkGame.entries ((OneMessageInner.reading (innerReader ys d)).trees pre.start) pre.round)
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
      simp only [innerReader, hkind, Option.elim_some, if_true, P.cap0, ← hcap0, Nat.zero_add]
      exact digests_entry he' _
    · obtain rfl : _ = t' := Option.some.inj ht'
      refine ⟨_, hL.msg_zero.1, rfl, caps (.first ch.start) rfl rfl _ ?_⟩
      have l0 : (digests (com.drop 1)).length = 2 ^ k.cls.pins.capLog := by
        simp [digests, hcom]
      show ((innerReader ys d).caps ch.start 0 ch.start.msg)[2 ^ k.cls.pins.capLog + e]? = _
      simp only [innerReader, hkind, Option.elim_some, if_true, P.cap0, P.cap1]
      rw [List.getElem?_append_right (by omega), l0, Nat.add_sub_cancel_left]
      exact hent _ hc _
    · obtain ⟨f0, f1, f2⟩ := spr.later ht' (by omega)
      obtain ⟨pre, m1, m2, m3, a, ha, m4⟩ := hL.msg (r := t'.round) (by omega)
      refine ⟨pre, m1, m2, caps _ m3 m2 _ ?_⟩
      have site : (j + 1 + 1, t'.round) ∈ (sites 0 k.len k.steps).map fun x => (x.1, x.2.1) := by
        rw [ksites b]; exact mem_later.2 ⟨by omega, t', ht', rfl⟩
      obtain ⟨x₀, hx₀, ex₀⟩ := List.mem_map.1 site
      simp only [innerReader, hkind, Option.elim_some, if_neg f1.ne']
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
  · intro v hv five w opened hw
    obtain ⟨out, hq, hgood⟩ := run opened hw
    obtain ⟨-, -, a1, a2, -, -⟩ :=
      Walk.walk_sound K Q _ _ (Shown.unit u) s _ _ _ _ _ _ _ hreach hend hne (hlen ▸ ksound) hq
    obtain ⟨b1, b2⟩ := reread_walk (readQ (innerQ wordAt e4
      (OneMessageInner.wide h m 0)) k.steps k.len)
      (Shown.calls (Shown.unit u) (ivFs (Shown.unit u) (Shown.wide salt) (Fields.word k.cls.tag)) t.last.ended)
      (rowsOf ts opened) t.last.since fun a ha c hc => by
        have m := List.mem_map_of_mem (f := Prod.fst) ha
        rw [calls_fst] at m
        obtain ⟨r, hr, e⟩ := List.mem_map.1 m
        exact hL.short r (List.mem_reverse.1 hr) c (List.mem_reverse.1 (e ▸ hc))
    have ecut : (Shown.calls (Shown.unit u) (ivFs (Shown.unit u) (Shown.wide salt) (Fields.word k.cls.tag)) t.last.ended).map
        (fun a => a.1.map List.length) = k.cuts :=
      (List.map_map (g := List.map List.length) (f := Prod.fst)).symm.trans
        (by rw [calls_fst, List.map_map, ← hcuts]; rfl)
    rw [ivFs_salt hs, hlen, cells_by_calls, List.map_map] at a1 a2
    rw [ecut, ← hL.past hA (OneMessageInner.reading (innerReader ys d)) (fun _ _ => rfl)
      (fun _ => rfl) hv] at b1 b2
    replace a1 := b1.trans a1
    replace a2 := fun a (ha : a ∈ _) => a2 a (b2 ▸ ha)
    have eq : (OneMessageInner.reading (innerReader ys d)).q ch.start [] = reread (readQ
        (innerQ wordAt e4 (OneMessageInner.wide h m 0)) k.steps k.len) k.cuts := by
      simp only [OneMessageInner.reading, innerReader, hkind, Option.elim_some]
      rw [P.head, P.message]
    have er : (OneMessageInner.reading (innerReader ys d)).rows ch.start
        (fun p => {a | opened p = some a}) = rowsOf ts opened := by
      rw [← htrees]; rfl
    refine ⟨fun _ => [t.last.since], out, ?_, fun h' hh' x hx => ?_, ?_⟩
    · show FlatQ.ends _ (FlatQ.walk _ _ ((OneMessageInner.reading _).q ch.start [])) _ = _
      rw [eq, er]; exact a1
    · obtain rfl : h = h' := Option.some.inj (hhead.symm.trans hh')
      exact hgood five x hx
    · show ∀ a ∈ FlatQ.places _ _ _ ((OneMessageInner.reading _).q ch.start []), ∃ p,
        locate ((OneMessageInner.reading _).trees ch.start) p = _ ∧ _
      rw [eq, er, htrees]; exact a2

end Aggregate.Iop.Fidelity.OneMessage
