import Gyre.Party.Proof.NamingTwin
/-! # Naming: sorting, and the rounds aside -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {w : World} {c d : Lead} {M : Plan Two} {a : Answers}

variable {xs xs' : ℕ → Member} {A : ℕ → Member → Prop} {i : ℕ} {r : List (ℕ × Option Bytes)}
theorem World.Round.moves (hr : w.Round c xs r xs') : ∀ i ∉ w.C, xs' i = xs i ∨ ∃ b, (i, b) ∈ c.outgoing ∧ xs' i = (w.respond i (xs i) b).2 :=
  fun i hC => (hr.honest i hC).imp (·.1) fun ⟨b, h1, h2, _⟩ => ⟨b, h1, h2⟩
/-- The notes on an honest member after the sorting. -/
theorem sorted_member (hw : w.Fine) (h : w.Inv c xs M A) (hr : w.Round c xs r xs') (nw : ¬ Waits c) (hs : c.side ≠ .attest) (hi : 1 ≤ i)
    (hC : i ∉ w.C) : let N := notes (c.sort w.O (arranged c r)) i
    N.lied = c.book.lied.getD (i - 1) false ∧ (∀ b ∈ N.said, w.Good c M i b) ∧ (N.lacks → c.side = .none) ∧
    (i ∈ c.members → N.behind = false → c.behind.getD (c.place i) false = false ∧ N.seen ≤ (xs' i).seen ∧ (N.away = true → (xs' i).seen ≤ N.sent) ∧
      N.sent ≤ c.log.length ∧ (c.side = .none → (xs' i).seen = c.log.length → N.sent = c.log.length) ∧
      (N.lacks → N.away = false ∧ N.seen + 1 = c.log.length ∧ (xs' i).seen + 1 = c.log.length)) := by
  have hF := h.shape.tidy.toFirm
  have h' := deliver_inv hw h hr.framed hr.moves
  obtain ⟨n1, n2⟩ := notes_sort hF (r := arranged c r) (arranged_fst c r ▸ hF.served) hi
  intro N
  by_cases sv : i ∈ c.served
  swap
  · rw [show N = _ from n1 (by rwa [arranged_fst])]
    refine ⟨rfl, nofun, nofun, fun m b => ?_⟩
    obtain ⟨t, k⟩ := h'.member i m hC b
    refine ⟨b, k.low, k.high, k.sent, fun s _ => absurd ?_ sv, nofun⟩
    rw [Lead.served, s, if_neg (by simp)]
    exact List.mem_filter.2 ⟨m, decide_eq_true ⟨.inl rfl, by rw [h.fair.2.1 i (h.shape.task ▸ hF.within i (hF.members.2 i m)) hC]; nofun,
      fun e => Bool.false_ne_true (b.symm.trans e)⟩⟩
  have m := (served_members hF hs).1.2 i sv
  have bh : c.behind.getD (c.place i) false = false := by
    rw [Lead.served, if_neg (by revert hs; cases c.side <;> simp)] at sv
    exact Bool.eq_false_iff.2 (of_decide_eq_true (List.mem_filter.1 sv).2).2.2
  obtain ⟨o, ho⟩ : ∃ o, (i, o) ∈ arranged c r := ⟨_, List.mem_map_of_mem sv⟩
  obtain ⟨r₁, sub, e1, e2⟩ := n2 o ho
  have sb := sorted_by (O := w.O) c r₁
  have fy := hF.noted sb.noted (((arranged_fst c r ▸ (served_members hF hs).1).sub (sub.map _)).sub sb.lacking)
  have n := sb.noted
  generalize c.sort w.O r₁ = s at e1 e2 fy n
  obtain ⟨a, y⟩ := s
  have li : i ∈ y.batch.listed := by rw [show y = _ from n.rest]; exact hF.members.2 i m
  have ln : y.log.length = c.log.length := n.length
  obtain ⟨t, k⟩ := h'.member i m hC bh
  obtain ⟨-, k0⟩ := h.member i m hC bh
  have le : (xs' i).seen ≤ c.log.length := let ⟨_, _, q, _⟩ := t; q
  have big := hr.framed.1
  rw [show N = _ from e2]
  by_cases hb : o.getD [] = []
  · rw [notes_silent fy li e1 hb, ln]
    refine ⟨rfl, nofun, nofun, fun _ _ => ⟨bh, k.low, fun _ => ?_, ?_, fun _ q => ?_, nofun⟩⟩ <;> dsimp only <;> split_ifs with aw
    exacts [k.high aw, le, k.sent, le_rfl, le_antisymm k.sent (q ▸ k.high aw), rfl]
  have en : y.Ended (o.getD []) ↔ c.Ended (o.getD []) := by rw [show y = _ from n.rest]; rfl
  by_cases h7 : y.Ended (o.getD [])
  · rw [notes_ended fy li e1 h7]; exact ⟨rfl, nofun, nofun, fun _ => nofun⟩
  obtain ⟨b, rfl⟩ : ∃ b, o = some b := by cases o; exacts [absurd rfl hb, ⟨_, rfl⟩]
  have mr := arranged_mem ho b rfl
  obtain ⟨d, hd, e, hv⟩ := (hr.honest i hC).resolve_left fun q => h7 (en.2 (q.2 b mr))
  obtain ⟨-, -, -, -, hh⟩ := delivered hw h hr.framed m hC hs hd
  have hh := hh b (hv b mr).1 (hv b mr).2 nw
  rw [← e] at hh
  unfold World.Heard at hh
  split at hh <;> rename_i aw
  · rw [notes_count fy li (o := some b) e1 (n := (xs i).seen) hh.1 aw k0.low (k0.high aw) (by have := hh.2; omega)]
    exact ⟨rfl, nofun, nofun, fun _ _ => ⟨bh, hh.2.ge, nofun, k.sent, fun _ q => le_antisymm k.sent (q ▸ k.high aw), nofun⟩⟩
  have aw := Bool.eq_false_iff.2 aw
  rcases hh with ⟨q1, q2, q3, u, coins, err, q4, q5, q6⟩ | ⟨q1, -, q2⟩
  · rw [notes_lack fy li (o := some b) e1 q1 aw k.low (ln ▸ q2) (by omega) (n.msg _ _ ▸ q3), ln]
    split <;> rename_i z
    · refine ⟨rfl, nofun, fun _ => by_contra fun sd => ?_, fun _ _ => ⟨bh, le_rfl, fun _ => le, le_rfl, fun _ _ => rfl, fun _ =>
        ⟨aw, by dsimp only; omega, by omega⟩⟩⟩
      have ag : c.side = .again := by revert sd hs; cases c.side <;> simp
      obtain ⟨S, t1, -, -, -, -, t6⟩ := t
      have := (k.lacks sd ((served_members hF hs).2 ag i sv)).2.2.2 ag u coins err (q4 ▸ t6 _ (z ▸ t1)) (z ▸ q5)
      tauto
    · exact ⟨rfl, nofun, nofun, fun _ => nofun⟩
  · rw [notes_answer fy li e1 hb (q2 nw).1 h7 aw, ln]
    exact ⟨rfl, fun b' hb' => by rw [List.mem_singleton.1 hb']; exact q2 nw, nofun, fun _ _ => ⟨bh, q1.ge, fun _ => le, le_rfl, fun _ _ => rfl, nofun⟩⟩
theorem said_mem {s : Answers × Lead} {y} (h : y ∈ s.1) : y.2 ∈ (notes s y.1).said :=
  List.mem_map_of_mem (List.mem_filter.2 ⟨h, decide_eq_true rfl⟩)
theorem sorted_fair (hw : w.Fine) (h : w.Inv c xs M A) (hr : w.Round c xs r xs') (nw : ¬ Waits c) (hs : c.side ≠ .attest) :
    (c.sort w.O (arranged c r)).2.book.Fair w.C w.x ∧ ∀ y ∈ (c.sort w.O (arranged c r)).1, y.1 ∉ w.C → w.Good c M y.1 y.2 := by
  have hF := h.shape.tidy.toFirm
  have sb := sorted_by (O := w.O) c (arranged c r)
  have sv := arranged_fst c r ▸ (served_members hF hs).1
  refine ⟨⟨h.shape.task ▸ (show (c.sort w.O (arranged c r)).2.task = c.task by rw [sb.noted.rest]) ▸
    (hF.noted sb.noted (sv.sub sb.lacking)).fits, fun i hi hC =>
    (sorted_member hw h hr nw hs (mem_upTo.1 hi).1 hC).1.trans (h.fair.2.1 i hi hC), by rw [sb.noted.rest]; exact h.fair.2.2⟩, fun y hy hC => ?_⟩
  exact (sorted_member hw h hr nw hs (hF.entry (hF.members.2 _ (sv.2 _ (sb.answers.subset (List.mem_map_of_mem hy))))).1 hC).2.1 _ (said_mem hy)
/-- Signatures come in place of tags. -/
theorem attested_inv (hw : w.Fine) (h : w.Inv c xs M A) (hr : w.Round c xs r xs') (nw : ¬ Waits c) (hs : c.side = .attest) :
    ∀ e, e = (c.attested w.O (arranged c r)).2 → (e.mode = .over ∧ e.book.Fair w.C w.x) ∨ (w.Inv e xs' M A ∧ e.mode = c.mode) := by
  rintro _ rfl
  have hT := h.shape.tidy
  have hF := hT.toFirm
  have h' := deliver_inv hw h hr.framed hr.moves
  have td := hT.attested h.shape.live hs (arranged c r)
  obtain ⟨-, tg, -, st, -, -, -, sd⟩ := hT.live h.shape.live
  obtain ⟨-, -, v1, v0, -⟩ := sd (by rw [hs]; nofun)
  have nd : c.mode ≠ .dealing := fun m => by have := (st.1 m).2; rw [hs] at this; cases this
  have zp : ∀ x ∈ c.vouched.2.1.zip (arranged c r), x.1 ∈ c.vouched.2.1 ∧ (x.1.1, x.2.2) ∈ arranged c r := fun x hx => by
    refine ⟨(List.of_mem_zip hx).1, ?_⟩
    have e : x.2.1 = x.1.1 := by
      rw [arranged, Lead.served, hs, if_pos rfl, List.map_map, ← List.map_prod_left_eq_zip] at hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; rfl
    exact e ▸ (List.of_mem_zip hx).2
  revert td
  unfold Lead.attested
  extract_lets good l y g mend
  have key : ∀ l' : List _, (∀ x ∈ l', x ∈ l) → ∀ d : Lead, Noted c d → d.lacking = c.lacking → d.book.Fair w.C w.x →
      (d.seen = c.seen ∧ d.sent = c.sent ∧ d.away = c.away ∧ d.behind = c.behind) →
      let y := l'.foldl (fun c x => if good x then c else if ∃ b ∈ x.2.2, c.Ended b then c.leave x.1.1 else if x.2.2.isSome then c.name [x.1.1] else c.hush x.1.1 true) d
      Noted c y ∧ y.lacking = c.lacking ∧ y.book.Fair w.C w.x ∧ y.seen = c.seen ∧ y.sent = c.sent ∧ y.away = c.away ∧ y.behind = c.behind := by
    intro l'
    induction l' with
    | nil => exact fun _ _ a b c d => ⟨a, b, c, d⟩
    | cons x l' ih =>
      intro hl d n e f s
      obtain ⟨z1, z2⟩ := zp x (hl x (List.mem_cons_self ..))
      have hl' (y) (hy : y ∈ l') := hl y (List.mem_cons_of_mem _ hy)
      rw [List.foldl_cons]
      split_ifs with g1 g0 g2
      · exact ih hl' d n e f s
      · exact ih hl' _ (n.trans (noted_leave ..)) e ⟨⟨f.1.1, f.1.2.1, List.length_set.trans f.1.2.2.1, f.1.2.2.2⟩, f.2⟩ s
      swap; · exact ih hl' _ (n.trans (noted_hush ..)) e ⟨⟨f.1.1, List.length_set.trans f.1.2.1, f.1.2.2⟩, f.2⟩ s
      refine ih hl' _ (n.trans (noted_name ..)) e (fair_named (hF.noted n (e ▸ hF.lacking)) f fun j hj => ?_) s
      rw [List.mem_singleton.1 hj, n.rest]
      refine ⟨hF.senders.2 _ (List.mem_map_of_mem z1), by_contra fun hC => g1 ?_⟩
      obtain ⟨b, eb⟩ := Option.isSome_iff_exists.1 g2
      have mr := arranged_mem z2 b eb
      obtain ⟨d', hd, -, hv⟩ := (hr.honest _ hC).resolve_left fun q => g0 ⟨b, eb, by rw [n.rest]; exact q.2 b mr⟩
      obtain ⟨-, -, s', s1, s2⟩ := attests h hs hd (xs x.1.1)
      obtain ⟨coins, rfl⟩ := s2 b (hv b mr).1
      obtain rfl : s' = x.1.2 := congrArg Prod.snd (List.inj_on_of_nodup_map hF.senders.nodup s1 z1 rfl)
      exact ⟨_, eb, by rw [List.length_cons, Identity.sign, hw.whole.signature, Nat.add_comm], rfl,
        h.shape.task ▸ (hv _ mr).2 coins _ _ [14] (h.shape.statements _ z1) (by decide) (.inr (.inl rfl)) ⟨[], List.append_nil _⟩⟩
  obtain ⟨n, e1, f, e2, e3, e4, e5⟩ : Noted c y ∧ y.lacking = c.lacking ∧ y.book.Fair w.C w.x ∧ y.seen = c.seen ∧ y.sent = c.sent ∧
    y.away = c.away ∧ y.behind = c.behind := key l (fun _ => id) c (.refl c) rfl h.fair ⟨rfl, rfl, rfl, rfl⟩
  split
  · exact fun _ => .inl ⟨rfl, f⟩
  rename_i many
  intro td
  dsimp only at td ⊢
  generalize he : ({ y with side := .again, log := _ } : Lead) = e at td ⊢
  have ev : y.vouched = c.vouched := by rw [n.rest]
  have em : y.members = c.members := by rw [n.rest]
  have el : e.log = y.log.modify (c.log.length - 1) fun e => { e with own := e.own.mapIdx mend } := by rw [← he, ev, ← v1]; rfl
  have tw : Twin c e := ⟨by rw [← he, n.rest], by rw [el, List.length_modify, n.length]⟩
  obtain ⟨e₀, h0, l0, a0⟩ := (tg.noted n).resolve_left (ev ▸ v0)
  rw [ev, show c.vouched.1 = c.log.length - 1 by omega] at h0
  have h1 : e.log[c.log.length - 1]? = some { e₀ with own := e₀.own.mapIdx mend } := by rw [el, List.getElem?_modify_eq, h0]; rfl
  have own (k) (hk : k < e₀.own.length) : (e₀.own.mapIdx mend).getD k [] = mend k (e₀.own.getD k []) := by
    simp [List.getD_eq_getElem?_getD, hk]
  have old (k i) (hk : k ≠ c.log.length - 1) : msg e k i = msg c k i := by
    rw [← n.msg]; unfold msg; rw [el, List.getElem?_modify_ne _ _ hk.symm, tw.members, em]
  obtain ⟨e₁, h2, q1, q2, -⟩ := n.entry h0
  have gl : c.log.getLast? = some e₁ := List.getLast?_eq_getElem?.trans h2
  refine .inr ⟨⟨he ▸ f, h.shape.twin tw td fun e' he' => ⟨e₁, gl, ?_⟩, fun _ => ?_, fun i hi hC hb => ?_⟩, by rw [n.rest]⟩
  · rw [Option.mem_def, List.getLast?_eq_getElem?, tw.length, h1] at he'
    cases he'
    refine ⟨q1.symm, fun k => ?_⟩
    rw [q2]
    by_cases hk : k < e₀.own.length
    · rw [own k hk]
      simp only [mend]
      split
      · have := a0 _ (List.getElem_mem hk)
        rw [List.getD_eq_getElem _ _ hk, ev, List.append_assoc, List.take_append_of_le_length (by rw [List.length_take, ← ev]; omega),
          List.take_take, Nat.min_self]
      · rfl
    · rw [List.getD_eq_default _ _ (by simpa using hk), List.getD_eq_default _ _ (by omega)]
  · rw [tw.good, ← he, n.rest]; exact h.held (by rw [hs]; nofun)
  rw [tw.members] at hi
  have pl := tw.place i
  have b1 : e.seen = c.seen ∧ e.sent = c.sent ∧ e.away = c.away ∧ e.behind = c.behind ∧ e.lacking = c.lacking ∧ e.side = .again := by
    rw [← he]; exact ⟨e2, e3, e4, e5, e1, rfl⟩
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b1
  rw [pl, b4] at hb
  obtain ⟨t, k⟩ := h'.member i hi hC hb
  have ix : c.members.idxOf i < e₀.own.length := by rw [l0, em]; exact List.idxOf_lt_length_of_mem hi
  have mi : y.members.getD (c.members.idxOf i) 0 = i := by
    rw [em, List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hi), List.getElem_idxOf]
  have new : msg e (c.log.length - 1) i = e₀.common ++ mend (c.members.idxOf i) (e₀.own.getD (c.members.idxOf i) []) := by
    unfold msg; rw [h1, tw.members, Option.elim_some, own _ ix]
  simp only [mend, mi, e1] at new
  have cn (q : i ∈ c.lacking → ∀ y coins err, A i (bare y) → w.take i coins y (msg e (c.log.length - 1) i) = .error err →
      err ≠ .tooFew ∧ err ≠ .notApproved) : w.Counts e A i (xs' i) :=
    ⟨by rw [pl, b1]; exact k.low, by rw [pl, b2, b3]; exact k.high, by rw [pl, b2, tw.length]; exact k.sent, fun _ s => (nomatch b6.symm.trans s),
      fun _ l => by
        rw [pl, b1, b3, b6, tw.length]
        obtain ⟨c1, c2, -⟩ := k.lacks (by rw [hs]; nofun) (b5 ▸ l)
        exact ⟨c1, c2, nofun, fun _ => q (b5 ▸ l)⟩⟩
  by_cases lk : i ∈ c.lacking
  swap
  · refine ⟨t.twin tw fun k => ?_, cn fun q => absurd q lk⟩
    by_cases hk : k = c.log.length - 1
    · rw [hk, new, if_neg lk, ← n.msg]; unfold msg; rw [h0, em]; rfl
    · exact old k i hk
  obtain ⟨m1, m2⟩ := h.shape.mends v1 nw nd i hi hC e₁ gl
  rw [if_pos lk, ev, List.append_assoc, ← List.append_assoc, ← q1, ← q2,
    show g.map (·.1.1) = (g.map fun x => (x.1.1, (x.2.2.getD []).tail)).map (·.1) by simp,
    show (g.flatMap fun x => (x.2.2.getD []).tail) = (g.map fun x => (x.1.1, (x.2.2.getD []).tail)).flatMap (·.2) by simp [List.flatMap_map]] at new
  refine ⟨?_, cn fun _ => new ▸ m2 _ ?_ (by rw [List.length_map, n.rest] at *; exact not_lt.1 many) fun a ha => ?_⟩
  · obtain ⟨S, t1, t2, t3, -, -, t6⟩ := t
    have ls := (k.lacks (by rw [hs]; nofun) lk).2.2.1 hs
    refine ⟨fun k => if k = c.log.length then w.At c M i else S k, by beta_reduce; rwa [if_neg (by omega)], tw.length ▸ t2, fun k hk => ?_, ?_, ?_, ?_⟩ <;>
      beta_reduce <;> rw [tw.length] at *
    · rw [old k i (by omega), if_neg (by omega), if_neg (by omega)]; exact t3 k hk
    · rw [new, if_neg (by omega), if_pos rfl, tw.good, tw.cert]
      exact (m1 _).mono t6 (fun _ => id) (fun _ q _ => q) fun _ => id
    · rewrite [if_pos rfl, tw.at]; exact fun _ => id
    · rwa [if_neg (by omega)]
  · rw [List.map_map]
    exact (List.filter_sublist.map _).trans (by
      rw [show ((·.1) ∘ fun x : (ℕ × Bytes) × ℕ × Option Bytes => (x.1.1, (x.2.2.getD []).tail)) = (·.1) ∘ Prod.fst from rfl, ← List.map_map]
      rw [List.map_fst_zip (l₂ := arranged c r) (by rw [arranged, Lead.served, hs, if_pos rfl]; simp)])
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    obtain ⟨x1, x2⟩ := List.mem_filter.1 hx
    obtain ⟨b, eb, c1, -, c3⟩ := of_decide_eq_true x2
    rw [Option.mem_def.1 eb]
    exact ⟨by simp [c1], _, (zp x x1).1, c3⟩
end Gyre.Party.Naming
