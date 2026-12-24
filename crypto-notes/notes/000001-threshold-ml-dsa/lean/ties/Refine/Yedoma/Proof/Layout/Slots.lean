import Refine.Yedoma.Proof.Layout.Drawn
import Refine.Yedoma.Proof.Layout.Tables
/-! # Steps 5 and 6 on all slots -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Builder Program Deal Classical
open _root_.seed_engine.program (Wire Public Picks Ring Family)
open _root_.ExactSeeds.Lines (Bit bit num agree fold NonceFits)
open profile (Kind)
variable [X : Engine] {E : Sight} {V : Values} {u u' : Built} {n n' : Net} {p : Profile} {o : Order} {U : U32} {turns : List ℕ}
  {D : Dealing} {l : Slot} {s r0 r1 r2 : ℕ} {counts counts' : List (List ℕ)}

def nearOf (V : Values) (p : Profile) (o : Order) (D : Dealing) (l : Slot) := l.near ⟨p, o, D, [], [], [], [], []⟩ V
/-- A slot after all its steps. -/
structure Done (V : Values) (n : Net) (ok : Prop) (p : Profile) (o : Order) (U : U32) (turns : List ℕ) (D : Dealing) (r0 r1 r2 : ℕ)
    (counts : List (List ℕ)) (s : ℕ) (l : Slot) : Prop where
  sourced : Sourced p o U turns D s l
  nonces : (0 < l.nonces.groups → 0 < r0 ∧ l.top.length = 3) ∧ ∀ q ∈ l.top, n.Replied l.nonces.count r0 q
  digits : 0 < r2 ∧ l.digitTop.length = 4 ∧ (∀ q ∈ l.digitTop, n.Replied l.digits.count r2 q) ∧
    (ok → ∀ k < l.digits.count, ∀ i < 4, V.shownRow l.digitTop k i = bit (fold 10 3 (V.line D l.digits k)) (6 + i))
  differs : Differs n p o r1 s l
  tops : ∀ r ∈ l.rounding, Topped V n ok p D (share p o.attempts.length s).2 r
  tables : l.high.length = 34 ∧ l.low.length = 32 ∧ ∀ w ∈ l.high ++ l.low, n.Out l.maskOf.length w
  lots : ∃ z : ℕ → ℕ → Bit, (ok → ∀ k < l.nonces.count, NonceFits D.code.gap (V.line D l.nonces k) (num 3 (V.shownRow l.top k)) (z k)) ∧
    ∀ x ∈ l.lots, (if x.kind = .Low then x.places = none else ∃ q ∈ x.places, n.Asked .Residue (x.count * x.size) r0 q) ∧
      x.Tabled V n ok D l r2 (nearOf V p o D l z x) ∧ ∀ i < 2, x.digits[i]!.place.length = x.lanes ∧
        ∀ lane < x.lanes, x.digits[i]!.place[lane]! < (counts[x.shortSlot p o lane]!)[x.digits[i]!.bits - 4]!
theorem Done.grow {ok ok' : Prop} {k} (h : Done V n ok p o U turns D r0 r1 r2 counts s l) (a : n.Within n') (g : ok' → ok) (c : Grown k counts counts') :
    Done V n' ok' p o U turns D r0 r1 r2 counts' s l := by
  obtain ⟨h1, h2, ⟨d1, d2, d3, d4⟩, h4, h5, h6, z, h7, h8⟩ := h
  refine ⟨h1, ⟨h2.1, fun q m => (h2.2 q m).grow a le_rfl⟩, ⟨d1, d2, fun q m => (d3 q m).grow a le_rfl, fun k => d4 (g k)⟩, h4.grow a,
    fun r m => (h5 r m).grow a g, ⟨h6.1, h6.2.1, fun w m => (h6.2.2 w m).grow a⟩, z, fun k => h7 (g k), fun x m => ?_⟩
  obtain ⟨e1, ⟨y, e2, e3⟩, e4⟩ := h8 x m
  refine ⟨?_, ⟨y, e2.grow a g, fun k => e3 (g k)⟩, fun i hi => ⟨(e4 i hi).1, fun lane hl => ((e4 i hi).2 lane hl).trans_le (c _ _).1⟩⟩
  split
  · rwa [if_pos ‹_›] at e1
  · rw [if_neg ‹_›] at e1; exact e1.imp fun q h => ⟨h.1, h.2.grow a⟩
theorem forall_two {P : ℕ → Prop} : (∀ i < 2, P i) ↔ P 0 ∧ P 1 :=
  ⟨fun h => ⟨h 0 (by omega), h 1 (by omega)⟩, fun h i hi => by interval_cases i; exacts [h.1, h.2]⟩
theorem starts (h : Sourced p o U turns D s l) : (l.lots.map (·.lanes)).sum = (lotsIn p o s).2 ∧
    ∀ g (_ : g < l.lots.length), l.lots[g].start = ((l.lots.take g).map (·.lanes)).sum := by
  have e : l.lots.map (·.lanes) = (lotsIn p o s).1.map (·.lanes) := by rw [← h.lots, List.map_map]; rfl
  refine ⟨by rw [e, lotsIn_start.1], fun g hg => ?_⟩
  have := (lotsIn_start (p := p) (o := o) (s := s)).2 g (by rw [← h.lots]; simpa)
  rw [List.map_take, ← e, ← h.lots] at this
  simpa [hg, Lot.bare, List.map_take] using this

variable (H : Below E)
include H
theorem slot_gives (hp : p.Valid) (ho : o.Formed) {near bits} {out : List (ℕ × Slot)} {q : List (ℕ × Slot) × List (List ℕ) → Built → Prop}
    (h : Sourced p o U turns D s l) (d : Drew V u.net D l near bits r0 r2) (df : Differs u.net p o r1 s l) (hD : Dealt D u.net)
    (hc : D.code = p.codeOf) (op : ∀ late, ∃ k, Opened D u.net late k) (c : Counted p counts) {nears bitss i} (e1 : nears[i]? = some near)
    (e2 : bitss[i]? = some bits) (hq : ∀ l' c' u', Grows V u u' → l.Like l' → Counted p c' → Grown (116 * perSlot p) counts c' →
      Done V u'.net (Ok V u') p o U turns D r0 r1 r2 c' s l' → q (out ++ [(s, l')], c') u') :
    (loose E V).Gives (5133400 * perSlot p + 10604600) u (do
      let r ← l.rounding.mapM (round p D (share p o.attempts.length s).2)
      let l ← tabled p D { l with rounding := r.map (·.1) } ((← entry nears i) ++ (r.map (·.2)).toList) (← entry bitss i)
      pure (out ++ [(s, { l with lots := (numberAll p o l.lots counts).1 })], (numberAll p o l.lots counts).2)) q := by
  have C := H.C (V := V)
  have sm := h.small ho
  obtain ⟨z, z1, z2⟩ := d.flags
  refine C.bind (k₁ := 2184000 * perSlot p + 1476600) (p := fun (r : Option (Rounding × Flagged)) u' => let l₁ := { l with rounding := r.map (·.1) }
      l.Like l₁ ∧ Differs u'.net p o r1 s l₁ ∧ (∀ y ∈ l₁.rounding, Topped V u'.net (Ok V u') p D (share p o.attempts.length s).2 y) ∧
      List.Forall₂ (fun x f => Flags V u'.net (Ok V u') x (nearOf V p o D l₁ z x) f)
        ((l.lots.map Lot.core).getLast?.filter fun x => decide (x.kind = .Low)).toList (r.map (·.2)).toList) ?_ (by omega) ?_
  · have bare : (l.lots.map Lot.core).getLast?.map Lot.bare = (lotsIn p o s).1.getLast? := by
      rw [← h.lots, ← List.getLast?_map, List.map_map]; rfl
    cases er : l.rounding with
    | none =>
      refine C.pure ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [er]⟩, nofun, nofun, ?_⟩
      cases e : (l.lots.map Lot.core).getLast? with
      | none => exact .nil
      | some x =>
        rw [e] at bare
        rw [Option.filter_some, if_neg (by simpa [Lot.bare] using h.rounding.1 er _ (List.mem_of_getLast? bare.symm))]; exact .nil
    | some r =>
      obtain ⟨x₀, m, k, g1, g2, g3, -⟩ := h.rounding.2 r er
      obtain ⟨x, e, rfl⟩ := Option.map_eq_some_iff.1 (bare.trans m)
      obtain ⟨y, m', rfl⟩ := List.mem_map.1 (List.mem_of_getLast? e)
      have sh : y.count = (share p o.attempts.length s).2 := congrArg Prod.snd (low_share h.lots m' k)
      have pl : y.places = none := by have := d.places y m'; rwa [if_pos (show y.kind = _ from k)] at this
      rw [← sh]
      refine C.map (((round_gives H (x := y.core) hp (by have := (sm.2 y m').2; show y.count ≤ _; omega) k hD hc g1 g2 op g3).more
        (by have := h.sizes.2.2.2 r er; clear * - this; omega)).imp ?_)
      rintro ⟨r', f⟩ u₁ a₁ ⟨k1, k2, k3⟩
      dsimp only at k1 k2 k3 ⊢
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, by rw [k1, er]; rfl⟩, fun w m => ?_, fun w m => by cases m; exact k2, ?_⟩
      · cases m; rw [k1]; exact df.grow a₁.grows.within r er
      · rw [e, Option.filter_some, if_pos (by simpa [Lot.bare] using k)]
        refine .cons ?_ .nil
        have : nearOf V p o D { l with rounding := some r' } z y.core = lowNear V p D r.lines y.count := by
          funext a i; simp only [nearOf, Slot.near, Lot.core, pl]; rw [k1]; rfl
        exact this ▸ k3
  rintro r u₁ a₁ ⟨k1, k2, k3, k4⟩
  generalize el : ({ l with rounding := r.map (·.1) } : Slot) = l₁ at *
  have same : l₁.lots = l.lots ∧ l₁.top = l.top ∧ l₁.digitTop = l.digitTop := by rw [← el]; exact ⟨rfl, rfl, rfl⟩
  have w₁ := a₁.grows
  have flags : List.Forall₂ (fun x f => Flags V u₁.net (Ok V u₁) x (nearOf V p o D l₁ z x) f) (l.lots.map Lot.core) (near ++ (r.map (·.2)).toList) := by
    rw [lots_split (p := p) (o := o) (s := s) (lots := l.lots.map Lot.core) (by rw [← h.lots, List.map_map]; rfl)]
    refine List.rel_append (z2.imp fun x f ⟨q, m, g⟩ => ?_) k4
    have : nearOf V p o D l₁ z x = nonceNear V l.nonces.count z x q := by
      funext a i; simp only [nearOf, Slot.near, show x.places = some q from m, k1.2.1]; rfl
    exact this ▸ g.grow w₁.within fun ok => (ok.back w₁).1
  have s₁ := h.like k1
  have last := Proof.dealLasts.1 D _ _ w₁.within w₁.calls
  obtain ⟨st1, st2⟩ := starts s₁
  have pos : 0 < p.slots := hp.slots.1
  refine entry_bind e1 (entry_bind e2 (C.bind (tabled_gives H (tops := r2) (φ := fun g => nearOf V p o D l₁ z l₁.lots[g]!.core) (last.1 hD) hc
    s₁.covers.2.2 s₁.long.2.2 (fun _ => (op _).imp fun _ h => last.2 _ _ h) (same.1 ▸ sm.1) (fun g hg => ?_)
    (by rw [s₁.masks.2, maskOf_length, st1]) (by rw [s₁.masks.2]; exact maskOf_lt pos s₁.masks.1)
    (by rw [s₁.masks.2]; exact maskOf_nodup pos s₁.masks.1) (s₁.few ho).2.1 (s₁.few ho).2.2 s₁.sizes.2.2.1) (by clear * -; omega)
      fun l₂ u₂ a₂ t => C.pure ?_))
  · have := (s₁.small ho).2 _ (List.getElem_mem hg)
    have hg' : g < l.lots.length := same.1 ▸ hg
    have e : l₁.lots[g] = l.lots[g] := by simp [same.1]
    have lf := flags.length_eq
    have lb := d.bits.length_eq
    refine ⟨this.1, by omega, st2 g hg, ⟨_, List.getElem?_eq_getElem (by simpa [← lf]), ?_⟩, _, List.getElem?_eq_getElem (lb ▸ hg'), ?_⟩
    · simpa [e, hg, Flags, Lot.core, Lot.size] using (List.forall₂_iff_get.1 flags).2 g (by simpa) (by simpa [← lf])
    · rw [e, k1.2.2.2.1]; exact ((List.forall₂_iff_get.1 d.bits).2 g hg' (lb ▸ hg')).grow w₁ le_rfl
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := t
  have core : l₂.lots.map Lot.core = l₁.lots.map Lot.core := List.ext_getElem (by simpa) fun g h1 h2 => by
    simp only [List.getElem_map]; rw [(t5 g (by simpa using h1)).1, getElem!_pos l₁.lots g (by simpa using h2)]; rfl
  have bare : l₂.lots.map Lot.bare = l₁.lots.map Lot.bare := by
    have := congrArg (List.map Lot.bare) core
    rw [List.map_map, List.map_map] at this; exact this
  obtain ⟨n1, n2, n3⟩ := numberAll_spec (o := o) (lots := l₂.lots) pos c fun x m => by
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem m
    obtain ⟨_, ⟨-, g1, g2, -⟩, -⟩ := (t5 g hg).2
    refine ⟨g1, fun y m => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    have := (g2 i (by omega)).1.1
    have := shape_bits l₂.lots[g].kind
    rw [getElem!_pos _ i hi] at *
    split at * <;> omega
  generalize numberAll p o l₂.lots counts = y at *
  have like : l₁.Like { l₂ with lots := y.1 } := by
    rw [t0]; exact ⟨(map_eq_of n3 fun a b e => by rw [e.1]; rfl).trans bare, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have w := w₁.trans a₂.grows
  have s₂ := s₁.like like
  refine hq _ y.2 u₂ w (k1.trans like) n1 (fun a b => ⟨(n2 a b).1, (n2 a b).2.trans ?_⟩) ?_
  · have : (l₂.lots.map (·.lanes)).sum = (l₁.lots.map (·.lanes)).sum := by
      have := congrArg (fun x => (x.map (·.lanes)).sum) bare
      simp only [List.map_map] at this; exact this
    have := (s₁.few ho).2.1
    omega
  have f : l₂.nonces = l.nonces ∧ l₂.top = l.top ∧ l₂.digits = l.digits ∧ l₂.digitTop = l.digitTop ∧ l₂.rounding = l₁.rounding ∧
      l₂.maskOf = l₁.maskOf := by rw [t0]; exact ⟨k1.2.1, same.2.1, k1.2.2.2.1, same.2.2, rfl, rfl⟩
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := f
  refine ⟨s₂, ?_, ?_, fun r m => k2.grow a₂.grows.within r (f5 ▸ m), fun r m => (k3 r (f5 ▸ m)).grow a₂.grows.within (·.back a₂.grows),
    ⟨t1, t2, f6 ▸ t3⟩, z, ?_, fun x m => ?_⟩
  · simp only [f1, f2]; exact ⟨d.nonces.1, fun q m => (d.nonces.2.1 q m).grow w.within le_rfl⟩
  · simp only [f3, f4]; exact ⟨d.digits.1, d.digits.2.1, fun q m => (d.digits.2.2.1 q m).grow w.within le_rfl, fun ok => d.digits.2.2.2 (ok.back w).1⟩
  · simp only [f1, f2]; exact fun ok => z1 (ok.back w).1
  obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem m
  have hg₂ : g < l₂.lots.length := n3.length_eq ▸ hg
  obtain ⟨x1, x2⟩ := (List.forall₂_iff_get.1 n3).2 g hg₂ hg
  obtain ⟨x3, v, x4, x5⟩ := t5 g hg₂
  simp only [List.get_eq_getElem] at x1 x2
  have hg₁ : g < l.lots.length := by rw [← same.1]; omega
  have pl := d.places _ (List.getElem_mem hg₁)
  rw [same.1, getElem!_pos l.lots g hg₁] at x3 x4
  dsimp only
  generalize y.1[g] = x' at *
  generalize l₂.lots[g] = x at *
  generalize l.lots[g] = x₀ at *
  obtain ⟨a, b, e⟩ := List.length_eq_two.1 x4.2.1
  rw [e] at x2
  obtain ⟨a', _, ⟨a1, a2, a3⟩, x2, e'⟩ := List.forall₂_cons_left_iff.1 x2
  obtain ⟨b', _, ⟨b1, b2, b3⟩, x6, rfl⟩ := List.forall₂_cons_left_iff.1 x2
  cases List.forall₂_nil_left_iff.1 x6
  have nr : nearOf V p o D { l₂ with lots := y.1 } z x' = nearOf V p o D l₁ z x₀.core := by
    funext a i; rw [x1, x3]; simp only [nearOf, Slot.near, Lot.core, f1, f5, k1.2.1]
  refine ⟨?_, ⟨v, ?_, by rw [x1]; exact x5⟩, fun i hi => ?_⟩
  · rw [x1, x3]; dsimp only [Lot.size] at pl ⊢
    split
    · rwa [if_pos ‹_›] at pl
    · rw [if_neg ‹_›] at pl; exact pl.imp fun q h => ⟨h.1, h.2.grow w.within⟩
  · rw [nr, x1, e', a1, b1]
    simp only [Lot.Sorted, e, forall_two] at x4 ⊢
    exact x4
  · rw [x1, e']
    interval_cases i
    · exact ⟨a2, by rw [a1] at a3 ⊢; exact a3⟩
    · exact ⟨b2, by rw [b1] at b3 ⊢; exact b3⟩
theorem allSlots_gives (hp : p.Valid) (ho : o.Formed) {all : List (ℕ × Slot)} {x : Drawn} (hD : Dealt D u.net) (hc : D.code = p.codeOf)
    (op : ∀ late, ∃ k, Opened D u.net late k) (h1 : x.near.length = all.length) (h2 : x.bits.length = all.length)
    (h : ∀ j (h : j < all.length), all[j].1 < u.net.terms.slots.val ∧ Sourced p o U turns D all[j].1 all[j].2 ∧
      Drew V u.net D all[j].2 x.near[j]! x.bits[j]! r0 r2 ∧ Differs u.net p o r1 all[j].1 all[j].2) :
    (loose E V).Gives (all.length * (5133400 * perSlot p + 10604700)) u (allSlots p o D all x) fun y u' => y.1.length = all.length ∧ Counted p y.2 ∧
      (∀ r b : ℕ, (y.2[r]!)[b]! ≤ all.length * (116 * perSlot p)) ∧ ∀ j (h : j < y.1.length), (∃ l ∈ all[j]?, y.1[j].1 = l.1 ∧ l.2.Like y.1[j].2) ∧
        Done V u'.net (Ok V u') p o U turns D r0 r1 r2 y.2 y.1[j].1 y.1[j].2 := by
  have C := H.C (V := V)
  unfold allSlots
  rw [← List.length_zipIdx (l := all) (i := 0)]
  refine C.foldlM
    (fun i (y : List (ℕ × Slot) × List (List ℕ)) u' => y.1.length = i ∧ Counted p y.2 ∧
      (∀ r b : ℕ, (y.2[r]!)[b]! ≤ i * (116 * perSlot p)) ∧ ∀ j (h : j < y.1.length), (∃ l ∈ all[j]?, y.1[j].1 = l.1 ∧ l.2.Like y.1[j].2) ∧
        Done V u'.net (Ok V u') p o U turns D r0 r1 r2 y.2 y.1[j].1 y.1[j].2)
    ⟨rfl, ⟨by simp, by simp⟩, fun r b => by
      by_cases c : r < p.slots <;> simp [c, default]
      rcases b with _ | _ | _ | b <;> simp, nofun⟩ ?_
  rintro i hi ⟨out, counts⟩ u₁ a₁ ⟨g1, g2, g3, g4⟩
  simp only [List.length_zipIdx] at hi
  simp only [List.getElem_zipIdx, zero_add]
  obtain ⟨k1, k2, k3, k4⟩ := h i hi
  have e := List.getElem?_eq_getElem hi
  generalize all[i] = l at *
  obtain ⟨s, l⟩ := l
  dsimp only
  refine C.bind (loosen (gives_turnTo H.B (a₁.grows.within.terms ▸ k1))) (by omega) fun _ u₂ a₂ _ => ?_
  have w := a₁.grows.trans a₂.grows
  have last := Proof.dealLasts.1 D _ _ w.within w.calls
  have e1 : x.near[i]? = some x.near[i]! := by simp [show i < x.near.length by omega]
  have e2 : x.bits[i]? = some x.bits[i]! := by simp [show i < x.bits.length by omega]
  have k3 : Drew V u₂.net D l x.near[i]! x.bits[i]! r0 r2 := k3.grow w (.inr rfl)
  refine Reading.Gives.more (k := 5133400 * perSlot p + 10604600) ?_ (by clear * -; omega)
  refine slot_gives H hp ho k2 k3 (k4.grow w.within) (last.1 hD) hc (fun _ => (op _).imp fun _ h => last.2 _ _ h) g2 e1 e2 ?_
  intro l' c' u₃ a₃ t1 t2 t3 t4
  dsimp only at *
  refine ⟨by simp [g1], t2, fun r b => by have := g3 r b; have := (t3 r b).2; rw [Nat.succ_mul]; omega, fun j hj => ?_⟩
  by_cases c : j < out.length
  · simp only [List.getElem_append_left c]
    exact ⟨(g4 j c).1, (g4 j c).2.grow (a₂.grows.trans a₃).within (·.back (a₂.grows.trans a₃)) t3⟩
  · obtain rfl : j = i := by simp at hj; omega
    subst g1
    simp only [List.getElem_concat_length]
    exact ⟨⟨_, e, rfl, t1⟩, t4⟩

end Refine.Yedoma
