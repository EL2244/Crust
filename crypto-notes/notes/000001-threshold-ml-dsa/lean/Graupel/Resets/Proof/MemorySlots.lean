import Graupel.Resets.Proof.MemoryStep
/-! # Invariants of the rules' memory: batches and attempts -/
noncomputable section
namespace Graupel.Resets.Wide
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Falls.Wide (opened_up handle_eq)
variable {E : Evaluator} {P : Setting E} {m m' : Memory E}

theorem at'_kind {j B a u y} {h : Handle} (e : m.at' j B a = some u) (q : handle none y = some h) : u.2.1 ≠ h := by
  obtain ⟨b, f, h', -, -, e3, rfl⟩ := Memory.at'_eq.1 e
  rintro rfl; exact nomatch (handle_eq q).1.symm.trans (handle_eq e3).1
theorem at'_w {j B a u} (e : m.at' j B a = some u) : u.2.1.1 ≠ none := by
  obtain ⟨b, f, h', -, -, e3, rfl⟩ := Memory.at'_eq.1 e; exact (handle_eq e3).1 ▸ nofun
/-- A start keeps a new list, where the set of opened handles and the listed lists may grow. -/
theorem Slots.keep (g : Slots P m) {x : Start} {y L} {h : Handle} (e : m.slot x = some y) (q : handle none y.no = some h)
    (hon : On (· ∈ x.task.signers) L) (own : L x.party = some y.c) (n : m.kept (x, L) = none) (cap : m.next + x.task.extra < caps.blocks)
    {o o' l} (up : ∀ h, m.opened h → o' h) (now : o' h = true) (new : ∀ h', o' h' → m.opened h' ∨ h' = h ∧ (x.task, L) ∈ l)
    (list : l = m.listed ∨ l = (x.task, L) :: m.listed) : Slots P { m.keep x L with opener := o, opened := o', listed := l } := by
  have stay {z k} (u : m.kept z = some k) : (m.keep x L).kept z = some k := stands_new n z k u
  have stay' {z} (u : (m.kept z).isSome) : ((m.keep x L).kept z).isSome := upd_isSome.2 (.inr u)
  have sub : m.listed ⊆ l := by rcases list with rfl | rfl; exacts [List.Subset.refl _, List.subset_cons_self ..]
  refine ⟨g.fit, g.few, g.one, g.tasks, fun u => ?_, cap, fun u u' => ?_, fun u b => ?_, fun u => (g.bound u).imp_left stay, g.rid,
    fun z u => ?_, ?_, fun B u => ?_, fun u v w => ?_⟩
  · rcases upd_cases u with ⟨a, rfl⟩ | ⟨-, u⟩
    · cases a; exact ⟨hon, Nat.lt_succ_self _, y, h, e, q, now, own⟩
    · obtain ⟨a, b, y, h, c, d, f, i⟩ := g.kept u
      exact ⟨a, b.trans_le (by simp only [Memory.keep]; omega), y, h, c, d, up _ f, i⟩
  · rcases upd_cases u with ⟨rfl, rfl⟩ | ⟨-, u⟩ <;> rcases upd_cases u' with ⟨rfl, rfl⟩ | ⟨-, u'⟩
    exacts [.inl rfl, .inr (.inr (g.kept u').2.1), .inr (.inl (g.kept u).2.1), g.apart u u']
  · rcases upd_cases u with ⟨-, rfl⟩ | ⟨-, u⟩; exacts [(nomatch b), g.toss u b]
  · rcases list with rfl | rfl
    · exact (g.listed z u).imp fun _ => .imp fun _ => stay'
    · rcases List.mem_cons.1 u with rfl | u
      exacts [⟨x.party, x.string, upd_isSome.2 (.inl rfl)⟩, (g.listed z u).imp fun _ => .imp fun _ => stay']
  · have := g.budget
    rcases list with rfl | rfl <;> simp only [Memory.keep, List.map_cons, List.sum_cons] <;> omega
  · obtain ⟨a, x', k, b, c⟩ := g.born B u; exact ⟨sub a, x', k, stay b, c⟩
  · rcases new _ w with w | ⟨rfl, w⟩
    · obtain ⟨L', a, b⟩ := g.first u v w; exact ⟨L', sub a, stay' b⟩
    · obtain rfl := g.one u e ((handle_eq v).2.symm.trans (handle_eq q).2)
      exact ⟨L, w, upd_isSome.2 (.inl rfl)⟩
theorem Slots.step (G : Good P m) (s : Step P m m') : Slots P m' := by
  have g := G.slots; have w := G.grows s
  cases s with
  | @coin x h c hon n e q new =>
    have stay {z k} (u : m.slot z = some k) : update m.slot x (some ⟨m.starts, c⟩) z = some k := stands_new e z k u
    have cs {z k} (u : update m.slot x (some ⟨m.starts, c⟩) z = some k) := upd_cases u
    have lt : m.starts < caps.blocks := (handle_eq q).2 ▸ h.2.2
    refine ⟨fun u => ?_, lt, fun u u' d => ?_, fun t u t' u' d => ?_, fun u => ?_, g.cap, g.apart, g.toss, g.bound, g.rid, g.listed,
      g.budget, g.born, fun u v o => ?_⟩
    · rcases cs u with ⟨rfl, rfl⟩ | ⟨-, u⟩
      · exact ⟨hon, n, Nat.lt_succ_self _, List.mem_cons_self⟩
      · obtain ⟨a, b, d, f⟩ := g.fit u; exact ⟨a, b, d.trans (Nat.lt_succ_self _), List.mem_cons_of_mem _ f⟩
    · rcases cs u with ⟨a, b⟩ | ⟨-, v⟩ <;> rcases cs u' with ⟨a', b'⟩ | ⟨-, v'⟩
      exacts [a.trans a'.symm, absurd (by rw [b] at d; exact d) (g.fit v').2.2.1.ne', absurd (by rw [b'] at d; exact d) (g.fit v).2.2.1.ne, g.one v v' d]
    · simp only [not_exists, not_and] at new
      rcases List.mem_cons.1 u with rfl | u <;> rcases List.mem_cons.1 u' with rfl | u'
      exacts [rfl, by_contra fun c => new _ u' (Ne.symm c) d.symm, by_contra fun c => new _ u c d, g.tasks t u t' u' d]
    · obtain ⟨a, b, y, h, c, d⟩ := g.kept u; exact ⟨a, b, y, h, stay c, d⟩
    · rcases cs u with ⟨rfl, rfl⟩ | ⟨-, u⟩
      · rcases G.seals.owns _ (G.seals.opened _ o) with ⟨z, y, a, b⟩ | ⟨_, _, _, _, a, b⟩
        · exact absurd ((handle_eq b).2.symm.trans (handle_eq v).2) (g.fit a).2.2.1.ne
        · exact absurd b (at'_kind a v)
      · exact g.first u v o
  | keep e q hon own n cap o => exact g.keep e q hon own n cap (fun _ => id) o (fun _ => .inl) (.inl rfl)
  | @reveal x y L h o e q hon own n cap =>
    refine g.keep (o := update m.opener h (some o)) (o' := update m.opened h true) e q hon own n cap (fun _ => opened_up) (update_self ..)
      (fun h' u => ?_) (.inr rfl)
    by_cases d : h' = h; exacts [.inr ⟨d, List.mem_cons_self⟩, .inl (by rwa [update_of_ne d] at u)]
  | @toss x L y coin blocks e len n =>
    simp only [Memory.Twice, not_or, not_exists, not_and, not_not] at n
    have old {z k} (u : (m.toss x y ⟨x.task, L, coin, blocks⟩).kept z = some k) : ∃ k', m.kept z = some k' ∧ k'.no = k.no := by
      rcases upd_cases u with ⟨rfl, rfl⟩ | ⟨-, u⟩; exacts [⟨y, e, rfl⟩, ⟨k, u, rfl⟩]
    have at' {j B b} (u : (m.toss x y ⟨x.task, L, coin, blocks⟩).bound (j, B) = some b) : m.bound (j, B) = some b ∨
        (j = x.party ∧ B = ⟨x.task, L, coin, blocks⟩ ∧ b = (x.string, y.no) ∧ ∀ block ∈ blocks, E.passes block) := by
      simp only [Memory.toss] at u; split_ifs at u with p
      · rcases upd_cases u with ⟨a, rfl⟩ | ⟨-, u⟩; exacts [by cases a; exact .inr ⟨rfl, rfl, rfl, p⟩, .inl u]
      · exact .inl u
    refine ⟨g.fit, g.few, g.one, g.tasks, fun u => ?_, g.cap, fun u u' => ?_, fun u b => ?_, fun u => ?_, fun u u' d => ?_,
      fun z u => (g.listed z u).imp fun _ => .imp fun _ => w.keeps, g.budget, fun B u => ?_,
      fun u v o => (g.first u v o).imp fun _ => .imp_right w.keeps⟩
    · obtain ⟨k', a, b⟩ := old u; exact b ▸ g.kept a
    · obtain ⟨k, a, b⟩ := old u; obtain ⟨k', a', b'⟩ := old u'; exact b ▸ b' ▸ g.apart a a'
    · rcases upd_cases u with ⟨a, rfl⟩ | ⟨-, u⟩; exacts [by cases a; cases b; exact ⟨rfl, rfl, len⟩, g.toss u b]
    · rcases at' u with u | ⟨rfl, rfl, rfl, p⟩
      · obtain ⟨a, b⟩ := g.bound u
        obtain ⟨⟨no, B'⟩, c, d, f⟩ := w.kept _ _ a
        exact ⟨c.trans (by cases d; rw [show B' = _ from f _ rfl]), b⟩
      · exact ⟨update_self .., p⟩
    · obtain ⟨_, u⟩ := Option.isSome_iff_exists.1 u; obtain ⟨_, u'⟩ := Option.isSome_iff_exists.1 u'
      rcases at' u with u | ⟨-, rfl, -⟩ <;> rcases at' u' with u' | ⟨-, rfl, -⟩
      exacts [g.rid (Option.isSome_of_mem u) (Option.isSome_of_mem u') d, by_contra fun c => n.2.2 _ _ (Option.isSome_of_mem u) c d,
        by_contra fun c => n.2.2 _ _ (Option.isSome_of_mem u') (Ne.symm c) d.symm, rfl]
    · have old (u : B ∈ m.born) : (B.t, B.L) ∈ m.listed ∧ ∃ x' k, (m.toss x y ⟨x.task, L, coin, blocks⟩).kept (x', B.L) = some k ∧
          k.B = some B := let ⟨a, x', k, b, c⟩ := g.born B u; let ⟨k', d, _, f⟩ := w.kept _ _ b; ⟨a, x', k', d, f _ c⟩
      simp only [Memory.toss] at u; split_ifs at u with p
      · rcases List.mem_cons.1 u with rfl | u; exacts [⟨p, x, _, update_self .., rfl⟩, old u]
      · exact old u
  | «unseal» o e =>
    refine { g with kept := fun u => ?_, first := fun u v o => g.first u v ?_ }
    · obtain ⟨a, b, y, h, c, d, f, i⟩ := g.kept u; exact ⟨a, b, y, h, c, d, opened_up f, i⟩
    · simpa only [Memory.opens, update_of_ne (at'_kind e v).symm] using o
  | _ => exact { g with }
/-- The data of an attempt on which the party had committed before the step. -/
theorem at'_back (G : Good P m) (w : Grows m m') {j B a u} (f : (m.fixed (j, B, a)).isSome) (e : m'.at' j B a = some u) :
    m.at' j B a = some u := by
  obtain ⟨b, f', h, e1, e2, e3⟩ := Memory.at'_eq.1 e
  obtain ⟨f, q⟩ := Option.isSome_iff_exists.1 f
  obtain ⟨b', q'⟩ := Option.isSome_iff_exists.1 (G.chain.fixed q).1
  exact Memory.at'_eq.2 ⟨b, f', h, q'.trans ((w.bound _ _ q').symm.trans e1), q.trans ((w.fixed _ _ q).symm.trans e2), e3⟩
theorem Grows.lives (w : Grows m m') {z} (h : (m.live z).isSome) : (m'.live z).isSome :=
  let ⟨_, e⟩ := Option.isSome_iff_exists.1 h; Option.isSome_of_mem (w.live e)
theorem Chain.step (G : Good P m) (s : Step P m m') : Chain P m' := by
  have g := G.chain; have w := G.grows s
  have asked {j W} (u : (m.asked (j, W)).isSome) : W ∈ m'.views ∧ W.I.Nonempty ∧ ∀ a ∈ W.I, On (· ∈ W.t.signers) (W.x a).2 ∧
      ∃ u, m'.at' j W.toFixed a = some u ∧ (W.x a).2 j = some u.2.2 :=
    let ⟨a, b, c⟩ := g.asked u; ⟨w.views a, b, fun x l => (c x l).imp_right (.imp fun _ => .imp_left w.at')⟩
  have fixed {j B a f} (u : m.fixed (j, B, a) = some f) := (g.fixed u).imp_left w.bound.isSome
  have told {z} (u : (m.told z).isSome) := w.lives (g.told u)
  cases s with
  | same => exact g
  | fix c _ e b =>
    refine ⟨fun u => ?_, asked, g.views, g.viewed, g.sent, g.steered, told, g.closed⟩
    rcases upd_cases u with ⟨a, rfl⟩ | ⟨-, u⟩; exacts [by cases a; exact ⟨Option.isSome_of_mem e, b⟩, g.fixed u]
  | @ask j W msg ne ok new =>
    simp only [not_exists, not_and] at new
    refine ⟨fixed, fun u => (upd_isSome.1 u).elim (fun a => ?_) asked, fun V u V' u' d => ?_, fun V u => ?_,
      fun u => w.asked.isSome (g.sent u), g.steered, told, g.closed⟩
    · cases a; exact ⟨List.mem_cons_self, ne, ok⟩
    · rcases List.mem_cons.1 u with rfl | v <;> rcases List.mem_cons.1 u' with rfl | v'
      exacts [rfl, by_contra fun c => new _ v' (Ne.symm c) d.symm, by_contra fun c => new _ v c d, g.views V v V' v' d]
    · rcases List.mem_cons.1 u with rfl | u; exacts [⟨j, upd_isSome.2 (.inl rfl)⟩, (g.viewed V u).imp fun _ => w.asked.isSome]
  | emit y _ _ a =>
    exact ⟨fixed, asked, g.views, g.viewed, fun u => (upd_isSome.1 u).elim (· ▸ a) g.sent,
      fun u => (g.steered u).imp_left w.sent.isSome, told, g.closed⟩
  | steer r p _ _ a b =>
    exact ⟨fixed, asked, g.views, g.viewed, g.sent, fun u => (upd_isSome.1 u).elim (fun q => by cases q; exact ⟨a, b⟩) g.steered, told, g.closed⟩
  | tell v _ e =>
    exact ⟨fixed, asked, g.views, g.viewed, g.sent, g.steered, fun u => (upd_isSome.1 u).elim (fun q => by cases q; exact Option.isSome_of_mem (w.live e)) told,
      fun u => (g.closed u).imp_left w.told.isSome⟩
  | close v f _ _ l t =>
    refine ⟨fixed, asked, g.views, g.viewed, g.sent, g.steered, told, fun u => (upd_isSome.1 u).elim (fun a => ?_) g.closed⟩
    cases a; exact ⟨t, Option.isSome_of_mem l⟩
  | _ => exact ⟨fixed, asked, g.views, g.viewed, g.sent, g.steered, told, g.closed⟩
theorem Good.signer (G : Good P m) {j B b} (e : m.bound (j, B) = some b) : j ∈ P.honest B.t.signers ∧ P.n ≤ #B.t.signers :=
  let ⟨_, _, _, _, c, _⟩ := G.slots.kept (G.slots.bound e).1; ⟨(G.slots.fit c).1, (G.slots.fit c).2.1⟩
theorem handle_inj (g : Slots P m) (c : Chain P m) {j B a u j' B' a' u'} (e : m.at' j B a = some u) (e' : m.at' j' B' a' = some u')
    (q : u.2.1 = u'.2.1) : j = j' ∧ B = B' ∧ a = a' := by
  obtain ⟨b, f, h, e1, e2, e3, rfl⟩ := Memory.at'_eq.1 e
  obtain ⟨b', f', h', e1', e2', e3', rfl⟩ := Memory.at'_eq.1 e'
  obtain rfl : h = h' := q
  have z := (g.bound e1).1; have z' := (g.bound e1').1
  have l := (List.getElem?_eq_some_iff.1 (c.fixed e2).2).1; have l' := (List.getElem?_eq_some_iff.1 (c.fixed e2').2).1
  rw [(g.toss z rfl).2.2] at l; rw [(g.toss z' rfl).2.2] at l'
  have n := (handle_eq e3).2; have n' := (handle_eq e3').2
  have same := (g.apart z z').elim id fun c => by dsimp only at c l l'; omega
  rw [same, z'] at z
  simp only [Option.some.injEq, Held.mk.injEq] at z
  have p := congrArg Fin.val (Option.some.inj ((handle_eq e3).1.symm.trans (handle_eq e3').1))
  exact ⟨congrArg (·.1.party) same, z.2.symm, Fin.ext (by have := z.1; simp only [Attempt.position, Fin.val_ofNat] at p; omega)⟩
theorem at'_inj (G : Good P m) {j B a u j' B' a' u'} (e : m.at' j B a = some u) (e' : m.at' j' B' a' = some u')
    (q : u.2.1 = u'.2.1) : j = j' ∧ B = B' ∧ a = a' := handle_inj G.slots G.chain e e' q
end Graupel.Resets.Wide
