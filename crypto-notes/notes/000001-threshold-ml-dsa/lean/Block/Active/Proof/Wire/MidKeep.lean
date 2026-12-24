import Block.Active.Proof.Wire.MidInv
/-! # The invariant: what follows from it, and parts that a move leaves alone -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function
variable {G : Setup} {Γ : Suite G} {L : Limits} {x x' : Core Γ} {c : ℕ} {a b : Run G} {τ : Tag G} {d d' : Digest G}

theorem rid_cons (r : Common G) (h : d.2 ≠ []) : Digest.rid (d.1, r :: d.2) = d.rid := by
  obtain ⟨t, _ | ⟨r', l⟩⟩ := d
  exacts [absurd rfl h, by simp [Digest.rid, List.getLast?_cons_cons]]
theorem rid_one (h : d.2.length = 1) : d.rid = d := by
  obtain ⟨t, _ | ⟨r', _ | _⟩⟩ := d <;> simp_all [Digest.rid]
theorem name_of_rid (h : d.rid = d'.rid) : nameOf d = nameOf d' := by rw [← nameOf_rid, h, nameOf_rid]
theorem last_of_rid (h : d.rid = d'.rid) : d.2.getLast? = d'.2.getLast? := by
  have := congrArg (·.2.head?) h
  simpa only [Digest.rid, Option.head?_toList] using this
theorem ne_of_rid (h : d.rid = d'.rid) (n : d.2 ≠ []) : d'.2 ≠ [] := fun e => n (by
  have := last_of_rid h; rwa [e, List.getLast?_nil, List.getLast?_eq_none_iff] at this)
theorem task_of_name (h : nameOf d = nameOf d') : d.1 = d'.1 := (Prod.mk.inj h).1
theorem cnt_eq (l : List (Run G)) (c) : cnt l c =
    ((l.map fun a => (a.party, a.dg.1)).take c).countP fun y => (honest y.2.old).head? = some y.1 ∧ y.2.to.isSome := by
  rw [← List.map_take, List.countP_map]; exact List.countP_congr fun _ _ => by simp only [Function.comp, decide_eq_true_eq]; rfl
theorem cnt_set {l : List (Run G)} (e : l[c]? = some a) (h1 : b.party = a.party) (h2 : b.dg.1 = a.dg.1) (c') :
    cnt (l.set c b) c' = cnt l c' := by
  rw [cnt_eq, cnt_eq, List.map_set, h1, h2]
  congr 2
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
  exact List.ext_getElem (by simp) fun i _ _ => by rw [List.getElem_set]; split_ifs with k <;> simp [k]
theorem cnt_append {l : List (Run G)} (le : c ≤ l.length) : cnt (l ++ [a]) c = cnt l c := by
  rw [cnt, List.take_append_of_le_length le]; rfl
theorem cnt_lt {l : List (Run G)} {c'} (e : l[c]? = some a) (h1 : a.Leads) (h2 : a.dg.1.to.isSome) (lt : c < c') :
    cnt l c < cnt l c' := by
  refine lt_of_lt_of_le ?_ ((List.take_prefix_take_left (l := l) (show c + 1 ≤ c' from lt)).sublist.countP_le)
  rw [List.take_add_one, e, List.countP_append]; simp [cnt, h1, h2]
theorem earlier_looks (w : World G) (c) : earlier ((looks w).take c) = cnt w.runs c := by
  rw [looks, ← List.map_take, earlier, List.countP_map]; exact List.countP_congr fun _ _ => by simp only [Function.comp, decide_eq_true_eq]; rfl
theorem mem_late (hG : G.Ok) {n : Name G} (ok : n.1.Ok) {e i} : i ∈ Γ.plan.late (n, e) ↔
    i ∈ e.pieces n.1 ∧ if e = .four then i ∉ G.C else (honest n.1.old).head? = some i := by
  show i ∈ filter _ (holders _) ↔ _
  rw [mem_filter, holders_eq hG ok]
theorem head_mem {P : Finset (Party G)} {i} (h : (honest P).head? = some i) : i ∈ P \ G.C :=
  (mem_sort _).1 (List.mem_of_mem_head? h)
theorem Near.mono {l l' S e} (h : Near l S e d) (s : ∀ τ ∈ l, τ ∈ l') : Near l' S e d :=
  fun j hj => let ⟨τ, m, r⟩ := h j hj; ⟨τ, s τ m, r⟩
theorem Near.congr {l S e} (h : Near l S e d) (s : d.near = d'.near) : Near l S e d' := fun j hj => s ▸ h j hj

namespace Inv
variable (I : Inv L x)
include I
theorem ne (m : τ ∈ x.tags) (e : τ.echo ≠ .final) : τ.dg.2 ≠ [] := fun h => e ((I.tags τ m).nil h)
/-- A tag under the name of run `c` belongs to that run. -/
theorem mine {ns} (r : x.runs[c]? = some a) (n : x.nonces c = some ns) (m : τ ∈ x.tags) (e : τ.echo ≠ .final) (p : τ.party = a.party)
    (nm : nameOf τ.dg = (a.dg.1, ns)) : Mine c a.party τ := ⟨p, I.ne m e, by rw [nm]; exact ((I.runs c a r).nonce ns n).1⟩
theorem owner (m : τ ∈ x.tags) (e : τ.dg.2 ≠ []) : ∃ (c : ℕ) (a : Run G), x.runs[c]? = some a ∧ a.party = τ.party ∧
    τ.dg.rid = a.dg.rid ∧ nameOf τ.dg = nameOf a.dg ∧ a.dg.2 ≠ [] ∧ Mine c a.party τ := by
  obtain ⟨c, a, r, p, h⟩ := (I.tags τ m).run e
  obtain ⟨ns, n, nm⟩ := (I.runs c a r).named (ne_of_rid h e)
  exact ⟨c, a, r, p, h, name_of_rid h, ne_of_rid h e, p.symm, e, by rw [name_of_rid h, nm]; exact ((I.runs c a r).nonce ns n).1⟩
theorem ok (m : τ ∈ x.tags) (e : τ.echo ≠ .final) : τ.dg.1.Ok ∧ τ.party ∉ G.C := by
  obtain ⟨c, a, r, p, -, nm, -⟩ := I.owner m (I.ne m e)
  exact ⟨task_of_name nm ▸ (I.runs c a r).ok, p ▸ (mem_sdiff.1 (I.runs c a r).mem).2⟩
theorem lt (m : τ ∈ x.tags) (e : τ.echo ≠ .final) (h : (nameOf τ.dg).2 τ.party = .inl c) : c < x.runs.length := by
  obtain ⟨c', a, r, p, -, -, -, -, -, k⟩ := I.owner m (I.ne m e)
  rw [p, h] at k; cases k
  exact (List.getElem?_eq_some_iff.1 r).1
end Inv

theorem RunOk.mono (h : RunOk L x c a) (h1 : cnt x'.runs c = cnt x.runs c) (h2 : x'.nonces c = x.nonces c)
    (h3 : x.runs.length ≤ x'.runs.length) (h4 : ∀ τ ∈ x.tags, τ ∈ x'.tags) (h5 : ∀ τ ∈ x'.tags, Mine c a.party τ → τ ∈ x.tags)
    (h6 : x'.own c = x.own c) (h7 : ∀ p v, x.vowed p = some v → ∃ v', x'.vowed p = some v' ∧ v'.1 = v.1)
    (h8 : x'.listed c = x.listed c) : RunOk L x' c a where
  ok := h.ok
  mem := h.mem
  cap l m := h1 ▸ h.cap l m
  named := h2 ▸ h.named
  nonce ns n := ⟨(h.nonce ns (h2 ▸ n)).1, fun j k e => ((h.nonce ns (h2 ▸ n)).2 j k e).trans_le h3⟩
  filled := h.filled
  shape e f w := let ⟨k, a1, a2, a3, a4⟩ := h.shape e f w
    ⟨k, a1, fun τ m y => a2 τ (h5 τ m y) y, a3, fun e' m => ⟨(a4 e' m).1, (a4 e' m).2.1, fun s =>
      let ⟨τ, m, r⟩ := (a4 e' m).2.2 s; ⟨τ, h4 τ m, h6 ▸ r⟩⟩⟩
  kept k := ⟨(h.kept k).1, let ⟨τ, m, r⟩ := (h.kept k).2; ⟨τ, h4 τ m, r⟩⟩
  past p := (h.past p).mono h4
  vows₀ n ns e₀ e ne p := let ⟨v, a1, a2⟩ := h.vows₀ n ns (h2 ▸ e₀) e ne p; let ⟨v', b1, b2⟩ := h7 _ v a1; ⟨v', b1, by rw [h8, a2, b2]⟩
  vows₁ n e ne p := let ⟨v, a1, a2⟩ := h.vows₁ n e ne p; let ⟨v', b1, b2⟩ := h7 _ v a1; ⟨v', b1, a2.trans b2.symm⟩
theorem TagOk.mono (h : TagOk x τ)
    (h1 : ∀ (c : ℕ) a, x.runs[c]? = some a → ∃ a', x'.runs[c]? = some a' ∧ a'.party = a.party ∧ (a.dg.2 ≠ [] → a'.dg.rid = a.dg.rid))
    (h2 : ∀ p, x.seals p ≠ none → x'.seals p ≠ none)
    (h3 : τ.echo ≠ .final → x'.opened ((nameOf τ.dg, τ.echo), τ.party) = x.opened ((nameOf τ.dg, τ.echo), τ.party))
    (h4 : τ.echo ∈ [Echo.one, .two, .three] → (honest τ.dg.1.old).head? = some τ.party →
      x'.done (nameOf τ.dg, τ.echo) = x.done (nameOf τ.dg, τ.echo))
    (h5 : ∀ p y, x.rows p = some y → x'.rows p = some y)
    (h6 : τ.echo = .two → ∀ c, (nameOf τ.dg).2 τ.party = .inl c → cnt x'.runs c = cnt x.runs c)
    (h7 : τ.echo = .four → Near x'.tags τ.dg.1.new .four τ.dg → (x'.fours.lookup τ.dg.near).isSome) : TagOk x' τ where
  nil := h.nil
  run n := let ⟨c, a, r, p, e⟩ := h.run n; let ⟨a', r', p', e'⟩ := h1 c a r; ⟨c, a', r', p'.trans p, e.trans (e' (ne_of_rid e n)).symm⟩
  filled := h.filled
  sealed e o j m := h2 _ (h.sealed e o j m)
  opened e l := (h3 e).trans (h.opened e l)
  coin e l := let ⟨v, a1, a2, a3⟩ := h.coin e l
    ⟨v, (h4 e l).trans a1, a2, fun c n t j m => by rw [h6 t c n]; exact h5 _ _ (a3 c n t j m)⟩
  four := h7

/-- Round 0. -/
theorem Inv.begin (I : Inv L x) (r : x.runs[c]? = some a) (n : x.nonces c = none) {ns l V}
    (h1 : ns a.party = .inl c ∧ ∀ j k, ns j = .inl k → k < x.runs.length) (h2 : ∀ p v, x.vowed p = some v → V p = some v)
    (h3 : ∀ p c o, V p = some (c, o) → x.vowed p = some (c, o) ∨ (o = none ↔ p.2 ∈ Γ.plan.late p.1))
    (h4 : ∀ e ≠ Echo.final, a.party ∈ e.pieces a.dg.1 → ∃ v, V (((a.dg.1, ns), e), a.party) = some v ∧ Γ.entry l e = v.1) :
    Inv L { x with vowed := V, nonces := update x.nonces c (some ns), listed := update x.listed c l } where
  runs c' a' r' := by
    by_cases e : c' = c
    · subst e
      cases r.symm.trans r'
      have R := I.runs c' a r
      have nil : a.dg.2 = [] := by_contra fun h => by obtain ⟨_, e, -⟩ := R.named h; simp [n] at e
      exact ⟨R.ok, R.mem, R.cap, fun h => absurd nil h, fun ns' e => by simp at e; exact e ▸ h1, R.filled, R.shape, R.kept, R.past,
        fun _ ns' e => by simp at e ⊢; simpa [← e] using h4, fun h => absurd nil h⟩
    · exact (I.runs c' a' r').mono rfl (update_of_ne e ..) le_rfl (fun _ => id) (fun _ m _ => m) rfl
        (fun p v h => ⟨v, h2 p v h, rfl⟩) (update_of_ne e ..)
  fresh c' le := (update_of_ne (fun e => by subst e; exact absurd (List.getElem?_eq_some_iff.1 r).1 (not_lt.2 le)) ..).trans (I.fresh c' le)
  tags τ m := let T := I.tags τ m; ⟨T.nil, T.run, T.filled, T.sealed, T.opened, T.coin, T.four⟩
  uniq := I.uniq
  table := I.table
  sealed := I.sealed
  opened := I.opened
  pending n i c h := (h3 _ _ _ h).elim (I.pending n i c) fun e => e.1 rfl
  shown n e i c r h l := (h3 _ _ _ h).elim (fun h => I.shown n e i c r h l) fun e => by cases e.2 l
  fours := I.fours
  seeded := I.seeded
  rows := I.rows
end MoulinBlock.EngineWire
