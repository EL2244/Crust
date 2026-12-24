import MoulinUnaided.Proof.Whole.Channels.LateNetBook
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open _root_.Common (Game Nothing)
variable {G : Setup} {It Pad Share Long I Q α β : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {A : Codes G It Pad Share Long} {nb : ℕ}
variable {σ : Type} {B : Stack G It Pad Share Long σ R} {b b' : Book G It} {v v' : View G It} {c r : ℕ} {j : Party G}

def Book.Names (A : Codes G It Pad Share Long) (B : Stack G It Pad Share Long σ R) (b : Book G It) (t : Moulin.Engine.Task G) (name : Piece) : Prop :=
  ∀ no ∈ number t, ∃ y ∈ b.names, y.2.1 = no ∧ A.digest (y.2.2.chain A B) = name
variable (A B nb) in
structure Book.Sound (b : Book G It) : Prop where
  count : b.runs.length ≤ nb
  runs : ∀ y ∈ b.runs, y.task.Ok ∧ y.seat ∈ (y.task.old ∪ y.task.new) \ G.C ∧ ∃ name, y.named = named B y.task name ∧ b.Names A B y.task name.1
  rid : ∀ c ρ, b.rid c = some ρ → ∃ y ∈ b.runs[c]?, ∃ ns, ρ = (y.named, (parties y.task).map ns) ∧ ns y.seat = y.nonce
  gates : ∀ g ∈ b.gates, g.old ∧ g.after = [] ∧ ∃ c, b.rid c = some g.rid ∧ ∃ y ∈ b.runs[c]?, g.d.1 = y.task
  apart : (b.gates.map (·.rid)).Nodup
theorem sound_empty : (Book.empty : Book G It).Sound A nb B := ⟨Nat.zero_le _, nofun, nofun, nofun, .nil⟩
theorem Book.Sound.same (h : b.Sound A nb B) (le : b.Le b') (e1 : b'.runs = b.runs) (e2 : b'.rid = b.rid) (e3 : b'.gates = b.gates) :
    b'.Sound A nb B :=
  ⟨e1 ▸ h.count, fun y hy => let ⟨h1, h2, n, h3, h4⟩ := h.runs y (e1 ▸ hy)
    ⟨h1, h2, n, h3, fun no hn => let ⟨z, hz, h5⟩ := h4 no hn; ⟨z, le.names hz, h5⟩⟩,
    e1 ▸ e2 ▸ h.rid, e1 ▸ e2 ▸ e3 ▸ h.gates, e3 ▸ h.apart⟩
theorem of_deed_gate {off y} (h : b.deed A B nb v off (.gate c) = some y) : ∃ z ρ h', b.sees v c = some z ∧ b.rid c = some ρ ∧
    (∀ g ∈ b.gates, g.rid ≠ ρ) ∧ v.runs[h']?.map (·.2.1) = some z.2.1 ∧ y = .gate h' (A.of (A.sid ρ)) ∧
    b.aim A B v (.gate c) = some ⟨c, z.1.seat, z.1.task, .test (.inl .final) (Hold.chain A B ⟨true, z.2.1, ρ, []⟩) fun _ => []⟩ := by
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ρ, hρ, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨h', hh, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hρ, hg⟩ := Option.filter_eq_some_iff.1 hρ
  obtain ⟨hl, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hh
  refine ⟨z, ρ, h', hz, hρ, of_decide_eq_true hg, by rw [List.getElem?_eq_getElem hl, Option.map_some, (of_decide_eq_true hp).2], rfl, ?_⟩
  obtain ⟨z', hz', ha'⟩ := Option.bind_eq_some_iff.1 ha
  cases hz.symm.trans (Option.filter_eq_some_iff.1 hz').1
  rw [ha, ← ha', hρ]; rfl
theorem Noting.sound {o N x n off y} (hs : b.Sound A nb B) (hd : b.deed A B nb v off x = some y) (h : Noting A B b v v' o N x n) :
    n.2.Sound A nb B := by
  have le := h.le
  have pad (w) (le : b.Le (b.pad A B w).2) : (b.pad A B w).2.Sound A nb B := by
    rcases pad_cases (A := A) (B := B) (b := b) w with e | ⟨_, _, _, _, _, e⟩ <;> rw [e] at le ⊢ <;> exact hs.same le rfl rfl rfl
  cases h with
  | idle => exact hs
  | started j t name =>
    obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := Option.ite_none_right_eq_some.1 hd
    refine ⟨by simpa using h3, fun y hy => (List.mem_append.1 hy).elim (hs.runs y) fun hy => ?_,
      fun c ρ e => let ⟨y, hy, h⟩ := hs.rid c ρ e; ⟨y, prefix_get le.runs hy, h⟩,
      fun g hg => let ⟨a, a', c, e, y, hy, h⟩ := hs.gates g hg; ⟨a, a', c, e, y, prefix_get le.runs hy, h⟩, hs.apart⟩
    cases List.mem_singleton.1 hy
    exact ⟨h1, h2, name, rfl, fun no hn => let ⟨z, hz, a, a', _⟩ := h4 no hn; ⟨z, hz, a, a'⟩⟩
  | first c r ns held y d e d' x _ h1 _ _ h2 h3 =>
    refine ⟨hs.count, fun y hy => let ⟨h1, h2, n, h3, h4⟩ := hs.runs y hy
      ⟨h1, h2, n, h3, fun no hn => let ⟨z, hz, h5⟩ := h4 no hn; ⟨z, le.names hz, h5⟩⟩, fun c' ρ e => ?_,
      fun g hg => let ⟨a, a', c, e, h⟩ := hs.gates g hg; ⟨a, a', c, le.rid _ _ e, h⟩, hs.apart⟩
    by_cases hc : c' = c
    · subst hc
      cases (Function.update_self ..).symm.trans e
      exact ⟨y, (of_sees h1).1, ns, rfl, h2⟩
    · exact hs.rid c' ρ ((Function.update_of_ne hc ..).symm.trans e)
  | next c r ns held y d e d' e' ρ n x =>
    rcases next_cases (A := A) (B := B) (b := { b with met := if e = some .one then c :: b.met else b.met }) (c := c) (j := y.seat) n
      ⟨y.seat ∈ y.task.old, d', ρ, []⟩ x with e | ⟨_, _, _, e⟩ <;> rw [e] at le ⊢ <;> exact hs.same le rfl rfl rfl
  | gated c z ρ _ h1 h2 =>
    obtain ⟨z', ρ', -, h3, h4, h5, -⟩ := of_deed_gate hd
    cases h2.symm.trans h4
    refine ⟨hs.count, hs.runs, hs.rid, fun g hg => (List.mem_append.1 hg).elim (hs.gates g) fun hg => ?_, ?_⟩
    · cases List.mem_singleton.1 hg
      exact ⟨rfl, rfl, c, h2, z.1, (of_sees h1).1, (of_sees h1).2.2⟩
    · simpa [List.nodup_append, hs.apart] using fun g hg => h5 g hg
  | opened | turned => exact pad _ le
  | told | offered => exact hs.same le rfl rfl rfl
  | took _ _ _ _ _ _ _ _ _ e => subst e; exact hs.same le rfl rfl rfl

theorem set_of_points (hG : G.Ok) {P P' : Finset (Party G)} {ρ : ℕ} (h : P ⊆ G.on ρ) (h' : P' ⊆ G.on ρ)
    (e : (P.sort (· ≤ ·)).map G.point = (P'.sort (· ≤ ·)).map G.point) : P = P' := by
  have key {P P' : Finset (Party G)} (h : P ⊆ G.on ρ) (h' : P' ⊆ G.on ρ)
      (e : (P.sort (· ≤ ·)).map G.point = (P'.sort (· ≤ ·)).map G.point) : P ⊆ P' := fun i hi => by
    obtain ⟨j, hj, e'⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem (f := G.point) ((mem_sort (· ≤ ·)).2 hi))
    have hj := (mem_sort (· ≤ ·)).1 hj
    exact (hG.2 ρ).1.injOn (h' hj) (h hi) e' ▸ hj
  exact subset_antisymm (key h h' e) (key h' h e.symm)
theorem task_eq (hG : G.Ok) (hs : b.Sound A nb B) (hn : ∀ y ∈ b.names, ∀ z ∈ b.names,
    A.digest (y.2.2.chain A B) = A.digest (z.2.2.chain A B) → y.2.1 = z.2.1) {y y'} (hy : y ∈ b.runs) (hy' : y' ∈ b.runs)
    (e : y.named = y'.named) : y.task = y'.task := by
  obtain ⟨ok, -, n, e1, h1⟩ := hs.runs y hy
  obtain ⟨ok', -, n', e2, h2⟩ := hs.runs y' hy'
  rw [e1, e2] at e
  have no (no no') (a : no ∈ number y.task) (a' : no' ∈ number y'.task) (e : n.1 = n'.1) : no = no' := by
    obtain ⟨z, hz, rfl, h⟩ := h1 no a
    obtain ⟨z', hz', rfl, h'⟩ := h2 no' a'
    exact hn z hz z' hz' (h.trans (e.trans h'.symm))
  generalize y.task = t, y'.task = t' at *
  obtain ⟨ρ | ⟨P, k, m, K⟩ | ⟨P, k, m, ρ⟩⟩ := t <;> obtain ⟨ρ' | ⟨P', k', m', K'⟩ | ⟨P', k', m', ρ'⟩⟩ := t' <;>
    simp only [named, Named.mk.injEq, Nat.pair_eq_pair] at e <;> first | (exfalso; omega) | skip
  · rw [e.2.2.1.1]
  · obtain ⟨-, rfl, ⟨rfl, -⟩, e3, e4, -⟩ := e
    rw [no m m' rfl rfl (Option.some.inj e4), set_of_points hG ok.2.1 ok'.2.1 e3]
  · obtain ⟨-, -, ⟨rfl, -⟩, e3, e4, e5⟩ := e
    rw [no m m' rfl rfl (Option.some.inj e4), set_of_points hG ok.2.1 ok'.2.1 e3, (Nat.pair_eq_pair.1 (Prod.mk.inj (Option.some.inj e5)).1).1]
theorem mem_seats {t : Moulin.Engine.Task G} : j ∈ parties t ↔ j ∈ t.old ∪ t.new := by
  simp only [parties, List.mem_append, mem_sort, mem_sdiff, mem_union]; tauto
theorem names_of (hl : ¬ b.Lost A B) : ∀ y ∈ b.names, ∀ z ∈ b.names,
    A.digest (y.2.2.chain A B) = A.digest (z.2.2.chain A B) → y.2.1 = z.2.1 :=
  fun y hy z hz e => by_contra fun n => hl (.inr (.inr (.inr ⟨y, hy, z, hz, e, n⟩)))
theorem rid_eq (hG : G.Ok) (hs : b.Sound A nb B) (hn : ∀ y ∈ b.names, ∀ z ∈ b.names,
    A.digest (y.2.2.chain A B) = A.digest (z.2.2.chain A B) → y.2.1 = z.2.1) {c c' ρ y y'} (h : b.rid c = some ρ) (h' : b.rid c' = some ρ)
    (hy : b.runs[c]? = some y) (hy' : b.runs[c']? = some y') : y.task = y'.task ∧
      ((b.runs.map fun y => (y.seat, y.nonce)).Nodup → y.seat = y'.seat → c = c') := by
  obtain ⟨z, hz, ns, e, hn1⟩ := hs.rid c ρ h
  obtain ⟨z', hz', ns', e', hn2⟩ := hs.rid c' ρ h'
  cases hy.symm.trans hz; cases hy'.symm.trans hz'
  obtain ⟨e1, e2⟩ := Prod.mk.inj (e.symm.trans e')
  have ht := task_eq hG hs hn (List.mem_of_getElem? hy) (List.mem_of_getElem? hy') e1
  refine ⟨ht, fun hd hj => ?_⟩
  have := List.map_inj_left.1 (ht ▸ e2) y'.seat (mem_seats.2 (mem_sdiff.1 (hs.runs y' (List.mem_of_getElem? hy')).2.1).1)
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  obtain ⟨l', rfl⟩ := List.getElem?_eq_some_iff.1 hy'
  refine (List.nodup_iff_injective_getElem.1 hd (a₁ := ⟨c, by simpa using l⟩) (a₂ := ⟨c', by simpa using l'⟩) ?_ |> congrArg Fin.val :)
  simp only [List.getElem_map, Prod.mk.injEq]
  exact ⟨hj, by rw [← hn1, ← hn2, hj, this]⟩
theorem of_through {y} (h : b.through v r j = some y) : b.gates[r]? = some y.2.2.2 ∧ b.rid y.1 = some y.2.2.2.rid ∧
    b.runs[y.1]? = some y.2.1 ∧ y.2.1.seat = j ∧ y.1 ∈ b.met ∧ ∃ e, b.sees v y.1 = some (y.2.1, y.2.2.1, e) := by
  obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hz, hm⟩ := Option.filter_eq_some_iff.1 hz
  have hc := List.find?_some hc
  obtain ⟨h1, y, hy, h2⟩ := of_decide_eq_true hc
  cases (of_sees hz).1.symm.trans hy
  exact ⟨hg, h1, hy, h2, of_decide_eq_true hm, _, hz⟩
theorem holds_rid (y L) : (b.holds y L).rid = y.2.2.2.rid := by unfold Book.holds; split <;> rfl

theorem past_inj (hS : Splits A B) {g : Hold G It} (hg : g.d.1.kind matches .batch ..) {L L' : List It}
    (e : Hold.chain A B { g with after := past L } = Hold.chain A B { g with after := past L' }) : L = L' := by
  have hh : ¬ Reshares g.d.1 := by unfold Reshares; revert hg; cases g.d.1.kind <;> simp
  replace e := (Prod.mk.inj e).2
  simp only [Hold.parts, past, List.map_append, List.map_map, List.append_assoc] at e
  generalize List.map (Prod.map Sum.inr id) [((none : Option It), (none : Option Piece))] ++ before g.d.1 g.rid g.old g.d.2 = m at e
  have len (l : List (Part G It × Option Piece)) : (links A B g.rid.1 g.d.1 l).length = l.length := by induction l <;> simp [links, *]
  have hl : L.length = L'.length := by simpa [len] using congrArg List.length e
  induction L generalizing L' with
  | nil => exact (List.length_eq_zero_iff.1 hl.symm).symm
  | cons x L ih =>
    obtain _ | ⟨x', L'⟩ := L'; · cases hl
    obtain ⟨e1, e2⟩ := List.cons.inj e
    rw [ih e2 (Nat.succ.inj hl)]
    simp only [link, Function.comp_apply, Prod.map_apply, Sum.getRight?_inr, Option.join_some, Option.bind_some, if_neg hh] at e1
    rcases h : B.wave x with _ | w <;> rcases h' : B.wave x' with _ | w' <;> simp only [h, h', reduceCtorEq] at e1
    · cases e1; rfl
    · rw [hS.2 x x' (by simp [h]) (by rw [h, h', Prod.ext (Link.wave.inj e1).1 (Link.wave.inj e1).2])]
variable (A B b) in
def Book.Key (k : ℕ × List It) (n : Fin 4) (d : Chain G It) : Prop :=
  ∃ g ∈ b.gates[k.1]?, g.d.1.kind matches .batch .. ∧ tally B k.2 = n ∧ Hold.chain A B { g with after := past k.2 } = d
theorem key_eq (hS : Splits A B) (hs : b.Sound A nb B) {k k' n n' d} (h : b.Key A B k n d) (h' : b.Key A B k' n' d) : k = k' := by
  obtain ⟨g, hg, h1, -, rfl⟩ := h
  obtain ⟨g', hg', -, -, e⟩ := h'
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 hg
  obtain ⟨l', rfl⟩ := List.getElem?_eq_some_iff.1 hg'
  have : k.1 = k'.1 := (List.nodup_iff_injective_getElem.1 hs.apart (a₁ := ⟨k.1, by simpa using l⟩) (a₂ := ⟨k'.1, by simpa using l'⟩)
    (by simpa [Hold.chain] using (congrArg Prod.fst e).symm) |> congrArg Fin.val :)
  obtain ⟨r, L⟩ := k
  obtain ⟨r', L'⟩ := k'
  cases this
  exact congrArg _ (past_inj hS h1 e.symm)
end MoulinUnaided.Whole.DigestLayer
