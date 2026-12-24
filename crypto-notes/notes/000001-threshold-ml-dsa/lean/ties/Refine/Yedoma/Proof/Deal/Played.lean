import Refine.Yedoma.Proof.Deal.Steps
import Refine.Yedoma.Proof.Deal.Filed
/-! # The steps on a run return -/
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Rust yedoma Play Classical
open _root_.seed_engine.program (Wire)
open Common (q)

theorem modulus_ring (long : Bool) : modulus (ringOf long) = modulusOf long ∧ (ringOf long = .Residue ∨ ringOf long = .Short) := by
  cases long <;> simp [ringOf, modulusOf, modulus]
theorem modulus_pos (long : Bool) : 0 < modulusOf long := by cases long <;> simp [modulusOf, q]
theorem flatten_lengths {α β : Type} {f : α → ℕ} {P : β → Prop} {l : List α} {m : List (List β)}
    (h : List.Forall₂ (fun a b => b.length = f a ∧ ∀ x ∈ b, P x) l m) : m.flatten.length = (l.map f).sum ∧ ∀ x ∈ m.flatten, P x := by
  induction h with
  | nil => simp
  | cons h _ ih => exact ⟨by simp [h.1, ← ih.1], fun x m => (List.mem_append.1 m).elim (h.2 x) (ih.2 x)⟩
theorem reads_bind {σ α β : Type} {x : Does σ α} {f : α → Does σ β} {s p q} (hx : Reads x s p) (hf : ∀ a, p a → Reads (f a) s q) :
    Reads (x >>= f) s q := by
  obtain ⟨a, e, h⟩ := hx
  obtain ⟨b, e', h'⟩ := hf a h
  exact ⟨b, run_bind.2 ⟨a, s, e, e'⟩, h'⟩
theorem reads_entry {σ α : Type} [Inhabited α] {l : List α} {i} {s : σ} (h : i < l.length) : Reads (entry l i) s (· = l[i]!) :=
  ⟨l[i], run_entry.2 ⟨h, rfl⟩, by simp [h]⟩
theorem reads_need {σ : Type} {p : Prop} {s : σ} (h : p) : Reads (need p) s fun _ => True := ⟨(), run_need.2 ⟨h, rfl⟩, trivial⟩

variable [X : Engine] {E : Sight} {D : Dealing} {x : Seen} {r : X.Run} {α β : Type}
theorem plays_bind {s : Plays α} {f : α → Plays β} {p : α → Prop} {q} (hs : E.Plays x s fun a r => E.Runs r x ∧ p a)
    (hf : ∀ a, p a → E.Plays x (f a) q) : E.Plays x (s >>= f) q := fun r h => by
  obtain ⟨a, r', e, h1, h2⟩ := hs r h
  obtain ⟨b, r'', e', h3⟩ := hf a h2 r' h1
  exact ⟨b, r'', run_bind.2 ⟨a, r', e, e'⟩, h3⟩
theorem plays_read {s : Plays α} {p : α → Prop} (h : ∀ r, E.Runs r x → Reads s r p) : E.Plays x s fun a r => E.Runs r x ∧ p a :=
  fun r hr => (h r hr).imp fun _ k => ⟨r, k.1, hr, k.2⟩
theorem plays_forM {l : List α} {g : α → Plays Unit} (h : ∀ a ∈ l, E.Plays x (g a) fun _ r => E.Runs r x) :
    E.Plays x (l.forM g) fun _ r => E.Runs r x := by
  induction l with
  | nil => exact fun r hr => ⟨(), r, rfl, hr⟩
  | cons a l ih =>
    exact plays_bind (p := fun _ => True) (fun r hr => (h a (by simp) r hr).imp fun _ => Exists.imp fun _ k => ⟨k.1, k.2, trivial⟩)
      fun _ _ => ih fun a m => h a (by simp [m])

variable (S : Serves E) (h : Dealt D x.net) (hj : x.stage ≠ .joined)
include S h hj
/-- The points and the known values of the residues of an entry. -/
theorem reads_source (hr : E.Runs r x) {i w} (hi : i < D.entries.length) (e : D.entries[i]!.source = some w) :
    Reads (residues (modulusOf D.entries[i]!.long) w) r (fun l => l.length = D.entries[i]!.count ∧ ∀ a ∈ l, a < modulusOf D.entries[i]!.long) ∧
    Reads (knownResidues (modulusOf D.entries[i]!.long) w) r fun l => (D.entries[i]!.Knows x.me → l.length = D.entries[i]!.count) ∧
      (l = [] ∨ l.length = D.entries[i]!.count) ∧ ∀ a ∈ l, a < modulusOf D.entries[i]!.long := by
  obtain ⟨y, ey, h1, h2, -, h4, h5⟩ := (h.entries i hi).2.2.2.1 w e
  have c : y.count < lanes := h2 ▸ (Dealt.entry_le D hi).trans_lt h.small.2.2.1
  obtain ⟨m1, m2⟩ := modulus_ring D.entries[i]!.long
  obtain ⟨a, ea, la⟩ := ((S.points r x w y hr ey c).2 ⟨hj, .inl h4⟩).1 (h1 ▸ m2)
  obtain ⟨b, eb, lb⟩ := (S.values r x w y hr ey c h4 hj).1 (h1 ▸ m2)
  rw [h1, m1] at ea eb
  have k := h5 (by simp) x.me (S.state r x hr).2.2.2.2.2.2.1
  refine ⟨⟨a, ea, la.trans h2, ?_⟩, b, eb, fun g => ?_, ?_, ?_⟩
  · obtain ⟨l, -, -, t, e⟩ := points_iff.1 ea
    cases e; simpa [nats] using t
  · rw [lb, if_pos (show x.Knows y from k.2 g), h2]
  · split at lb
    exacts [.inr (lb.trans h2), .inl (List.length_eq_zero_iff.1 lb)]
  · obtain ⟨l, -, -, t, e⟩ := known_iff.1 eb
    cases e; simpa [nats] using t
theorem reads_word (hr : E.Runs r x) {L w} (c : Covers D L) (hw : w < D.code.words) (values) :
    Reads (D.word L w values) r fun l => l.length = L.count ∧ ∀ a ∈ l, a < modulusOf L.long := by
  obtain ⟨-, c1, c2, c3⟩ := c
  have m := get_mem (l := L.words) (c1 ▸ hw)
  obtain ⟨-, c4, c5⟩ := c3 _ m
  refine reads_bind (reads_entry (c1 ▸ hw)) ?_
  rintro _ rfl
  refine reads_bind (reads_need ⟨c4, c2⟩) fun _ _ => ?_
  rw [← bind_pure_comp]
  refine reads_bind (mapM_of_reads (P := fun y l => l.length = y.2.2 ∧ ∀ a ∈ l, a < modulusOf L.long) fun y my => ?_)
    fun all k => ⟨_, rfl, c4 ▸ (flatten_lengths k).1, (flatten_lengths k).2⟩
  obtain ⟨d1, d2, d3⟩ := c5 y my
  refine reads_bind (reads_entry d1) ?_
  rintro _ rfl
  refine reads_bind (p := fun l => (l = [] ∨ l.length = D.entries[y.1]!.count) ∧ ∀ a ∈ l, a < modulusOf L.long) ?_ fun l k => ?_
  · cases e : D.entries[y.1]!.source with
    | none => exact ⟨[], rfl, .inl rfl, nofun⟩
    | some s =>
      obtain ⟨p1, p2⟩ := reads_source S h hj hr d1 e
      rw [d2] at p1 p2
      cases values
      exacts [p1.imp fun _ k => ⟨k.1, .inr k.2.1, k.2.2⟩, p2.imp fun _ k => ⟨k.1, k.2.2⟩]
  · refine reads_bind (reads_need (k.1.imp_right fun e => by omega)) fun _ _ => ⟨_, rfl, ?_⟩
    split
    · exact ⟨by simp, fun a m => (List.eq_of_mem_replicate m) ▸ modulus_pos _⟩
    · next n => exact ⟨by have := k.1.resolve_left n; simp; omega, fun a m => k.2 a (List.mem_of_mem_drop (List.mem_of_mem_take m))⟩
theorem reads_mixed (hr : E.Runs r x) {L} (c : Covers D L) :
    Reads (D.mixed L) r fun l => l.length = L.count ∧ ∀ a ∈ l, a < modulusOf L.long := by
  refine reads_bind (mapM_of_reads fun w m => reads_word S h hj hr c (c.2.1 ▸ List.mem_range.1 m) false) fun all k => ?_
  refine reads_bind (reads_need ⟨c.2.1, c.1⟩) fun _ _ => ⟨_, rfl, ?_, fun a m => ?_⟩
  · have : 0 < L.words.length := by rw [c.2.1]; cases D.code <;> simp [Code.words]
    obtain ⟨n, e⟩ : ∃ n, L.words.length = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos this).symm⟩
    rw [e, List.range_succ_eq_map] at k
    cases k with | cons k _ => simp [Code.mix, k.1]
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 m
    have : NeZero (modulusOf L.long) := ⟨(modulus_pos _).ne'⟩
    exact ZMod.val_lt _
theorem reads_numbers (hr : E.Runs r x) {all i} (hi : i < D.entries.length) (k : D.entries[i]!.Knows x.me)
    (ha : D.entries[i]!.late → i < all.length ∧ all[i]!.length = D.entries[i]!.count) :
    Reads (D.numbers all i) r fun l => l.length = D.entries[i]!.count := by
  refine reads_bind (reads_entry hi) ?_
  rintro _ rfl
  split
  · next e _ => exact (reads_source S h hj hr hi e).2.imp fun _ t => ⟨t.1, t.2.1 k⟩
  · next n =>
    have : D.entries[i]!.late := by
      by_contra g
      cases e : D.entries[i]!.source with
      | none => exact g ((h.entries i hi).2.2.1 e)
      | some w => exact n w e (by simpa using g)
    obtain ⟨l, e, t⟩ := reads_entry (s := r) (ha this).1
    exact ⟨l, e, t ▸ (ha this).2⟩
omit h hj in
theorem plays_digits {digits : List Wire} {values : List ℕ} (h1 : digits.length ≤ 32) (h2 : values.length < lanes)
    (h3 : ∀ w ∈ digits, ∃ y ∈ x.net.node w, y.ring = .Bit ∧ y.count = values.length ∧ x.Knows y ∧
      (y.made = .ofSet ∧ x.Until y.ready ∨ y.made = .input ∧ 1 ≤ y.ready ∧ x.Until (y.ready - 1))) :
    E.Plays x (Dealing.enterDigits digits values) fun _ r => E.Runs r x :=
  plays_bind (plays_read fun _ _ => reads_need ⟨h1, h2⟩) fun _ _ => plays_forM fun d m => by
    obtain ⟨y, e, a, b, c, g⟩ := h3 _ (List.fst_mem_of_mem_zipIdx m)
    exact (S.gives x _ y e (b ▸ h2)).2.2 _ a c g (by simp [plane, upto, b])
theorem plays_enter {late k all} (o : Opened D x.net late k) (u : x.Until (k - 1))
    (ha : ∀ i < D.entries.length, D.entries[i]!.late → late → D.entries[i]!.Knows x.me → i < all.length ∧ all[i]!.length = D.entries[i]!.count) :
    E.Plays x (D.enter x.me late all) fun _ r => E.Runs r x := by
  intro r hr
  have me := (S.state r x hr).2.2.2.2.2.2.1
  have n31 := h.sets.2.2.2
  have w32 (long) : width long ≤ 32 := by cases long <;> simp [width]
  refine plays_bind (plays_read fun _ _ => reads_need (by omega)) (fun _ _ => plays_bind (p := fun _ => True)
    (fun r hr => (plays_forM (fun b mb => ?_) r hr).imp fun _ => Exists.imp fun _ t => ⟨t.1, t.2, trivial⟩)
    fun _ _ => plays_forM fun y my => ?_) r hr
  · split
    · next c =>
      obtain ⟨i, hi, rfl⟩ := mem_get mb
      obtain ⟨b1, -, b2, -, b3⟩ := h.bins i hi
      obtain ⟨o1, -, o2⟩ := o.2.2 _ mb c.2
      refine plays_bind (p := List.Forall₂ (fun (j : ℕ) (l : List ℕ) => l.length = D.entries[j]!.count ∧ ∀ a ∈ l, True) _)
        (plays_read fun r hr => mapM_of_reads fun j mj => ?_) fun l t => ?_
      · obtain ⟨e1, -, e2, a, e3⟩ := b3 j mj
        have kn : D.entries[j]!.Knows x.me := by unfold Entry.Knows; rw [e3]; exact c.1
        exact (reads_numbers S h hj hr e1 kn fun g => ha j e1 g (by rw [← c.2, ← e2]; exact g) kn).imp fun _ t => ⟨t.1, t.2, fun _ _ => trivial⟩
      · have len : l.flatten.length = D.bins[i]!.count := by rw [(flatten_lengths t).1, b2, Dealing.before, List.take_length]
        refine plays_digits S (o1 ▸ w32 _) (len ▸ (h.bin_le hi).trans_lt h.small.2.2.1) fun w mw => ?_
        obtain ⟨z, ez, z1, z2, z3, z4, z5⟩ := o2 w mw
        refine ⟨z, ez, z1, z2.trans len.symm, ?_, .inr ⟨z4, z3 ▸ o.1, z3 ▸ u⟩⟩
        rw [Seen.Knows, z5, word32_val (Nat.pow_lt_pow_right (by decide) b1), c.1, Nat.testBit_two_pow_self]
    · exact fun r hr => ⟨(), r, rfl, hr⟩
  · split
    · next c =>
      obtain ⟨e, i⟩ := y
      obtain ⟨hi, rfl⟩ : i < D.entries.length ∧ e = D.entries[i]! := by
        have := List.mem_zipIdx' my
        exact ⟨this.1, by simp [this.1, this.2]⟩
      refine plays_bind (plays_read fun r hr => reads_numbers S h hj hr hi c.2.2 fun g => ha i hi g (c.1 ▸ g) c.2.2) fun l t => ?_
      have o1 := o.2.1 _ (get_mem hi) c.1
      split at o1
      · refine plays_digits S (o1.2.1 ▸ w32 _) (t ▸ (Dealt.entry_le D hi).trans_lt h.small.2.2.1) fun w mw => ?_
        obtain ⟨⟨z, ez, z1, z2, z3, z4, z5⟩, -⟩ := o1.2.2 w mw
        exact ⟨z, ez, z1, z2.trans t.symm, (z5 (by simp) _ me).2 c.2.2, .inl ⟨z4, z3 ▸ u⟩⟩
      · exact (c.2.1 o1.1).elim
    · exact fun r hr => ⟨(), r, rfl, hr⟩
omit S h hj in
theorem reads_moved {a b : List ℕ} (hl : a.length = b.length) : Reads (Dealing.moved a b) r fun l => l.length = a.length ∧ ∀ c ∈ l, c < q :=
  reads_bind (reads_need hl.le) fun _ _ => ⟨_, rfl, by simp [hl], fun c m => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    simpa using Nat.mod_lt _ (show 0 < q from modulus_pos true)⟩
theorem plays_shift {k i here all} (o : Opened D x.net true k) (u : x.Until (k - 1)) (hi : i < D.entries.length) (hl : D.entries[i]!.long)
    (late : D.entries[i]!.late) (hh : here.length = D.entries[i]!.count) (ha : all.length = D.entries.length) :
    E.Plays x (D.shift x.me i here all) fun all' r => E.Runs r x ∧ all'.length = all.length ∧ ∀ j < all.length,
      if j = i ∧ D.entries[j]!.source ≠ none ∧ D.entries[j]!.Knows x.me then all'[j]!.length = D.entries[j]!.count else all'[j]! = all[j]! := by
  refine plays_bind (plays_read fun _ _ => reads_entry hi) ?_
  rintro _ rfl
  cases e : D.entries[i]!.source with
  | none => exact fun r hr => ⟨all, r, rfl, hr, rfl, fun j _ => by rw [if_neg (by rintro ⟨rfl, g, -⟩; exact g e)]⟩
  | some w =>
    have src r hr := reads_source S h hj (r := r) hr hi e
    simp only [hl, modulusOf, if_true] at src
    refine plays_bind (p := fun all' : List (List ℕ) => all'.length = all.length ∧ ∀ j < all.length, if j = i ∧ D.entries[j]!.source ≠ none ∧
      D.entries[j]!.Knows x.me then all'[j]!.length = D.entries[j]!.count else all'[j]! = all[j]!) (plays_read fun r hr => ?_) fun all' t => ?_
    · unfold Dealing.note
      split
      · next c =>
        refine reads_bind (reads_need (ha ▸ hi)) fun _ _ => reads_bind (src r hr).2 fun a ka => ?_
        rw [← bind_pure_comp]
        refine reads_bind (reads_moved ((ka.1 c).trans hh.symm)) fun m km => ⟨_, rfl, by simp, fun j hj' => ?_⟩
        by_cases g : j = i
        · subst g; rw [if_pos ⟨rfl, by rw [e]; nofun, c⟩]; simp [hj', km.1, ka.1 c]
        · rw [if_neg (by simp [g])]; simp [hj', Ne.symm g]
      · next c => exact ⟨all, rfl, rfl, fun j _ => by rw [if_neg (by rintro ⟨rfl, -, g⟩; exact c g)]⟩
    · refine plays_bind (p := fun _ => True) ?_ fun _ _ r hr => ⟨all', r, rfl, hr, t⟩
      cases es : D.entries[i]!.side with
      | none => exact fun r hr => ⟨(), r, rfl, hr, trivial⟩
      | some s =>
        have o1 := o.2.1 _ (get_mem hi) late
        obtain ⟨z, ez, z1, z2, z3, z4, -⟩ : D.entries[i]!.Holds x.net s (ringOf D.entries[i]!.long) (k - 1) .given := by
          split at o1
          · cases es.symm.trans o1.1
          · obtain ⟨_, e', g⟩ := o1.2
            cases Option.mem_unique e' es; exact g
        simp only [hl, ringOf, if_true] at z1
        refine plays_bind (plays_read fun r hr => (src r hr).1) fun a ka => plays_bind (plays_read fun r _ => reads_moved (ka.1.trans hh.symm))
          fun m km r hr => ?_
        obtain ⟨_, r', e', g⟩ := (S.gives x s z ez (z2 ▸ (Dealt.entry_le D hi).trans_lt h.small.2.2.1)).2.1 m (.inl z1) z4 (z3 ▸ u)
          (by rw [km.1, ka.1, z2]) (by simpa [z1, modulus] using km.2) r hr
        exact ⟨(), r', e', g, trivial⟩
theorem plays_shifts {k} {by' : List ℕ} (o : Opened D x.net true k) (u : x.Until (k - 1)) (runs : List Lanes) (all : List (List ℕ)) (a : ℕ)
    (hr : ∀ y ∈ runs, y.1 < D.entries.length ∧ D.entries[y.1]!.long ∧ D.entries[y.1]!.late ∧ y.2.2 = D.entries[y.1]!.count)
    (hb : a + (runs.map (·.2.2)).sum ≤ by'.length) (ha : all.length = D.entries.length) :
    E.Plays x (runs.foldlM (init := (all, a)) fun (all, a) y => do
      pure (← D.shift x.me y.1 ((by'.drop a).take y.2.2) all, a + y.2.2)) fun p r => E.Runs r x ∧ p.1.length = all.length ∧ ∀ i < all.length,
      if i ∈ runs.map (·.1) ∧ D.entries[i]!.source ≠ none ∧ D.entries[i]!.Knows x.me
      then p.1[i]!.length = D.entries[i]!.count else p.1[i]! = all[i]! := by
  induction runs generalizing all a with
  | nil => exact fun r hr => ⟨_, r, rfl, hr, rfl, fun i _ => by simp⟩
  | cons y runs ih =>
    obtain ⟨y1, y2, y3, y4⟩ := hr y (by simp)
    simp only [List.map_cons, List.sum_cons] at hb
    simp only [List.foldlM_cons, bind_assoc, pure_bind]
    refine plays_bind (plays_shift S h hj o u y1 y2 y3 (by rw [← y4]; simp; omega) ha) fun all' t r hr' => ?_
    obtain ⟨p, r', e, g1, g2, g3⟩ := ih all' (a + y.2.2) (fun z m => hr z (by simp [m])) (by omega) (t.1.trans ha) r hr'
    refine ⟨p, r', e, g1, g2.trans t.1, fun i hi => ?_⟩
    have b1 := g3 i (t.1 ▸ hi)
    have b2 := t.2 i hi
    by_cases c1 : i ∈ runs.map (·.1) ∧ D.entries[i]!.source ≠ none ∧ D.entries[i]!.Knows x.me
    · rw [if_pos c1] at b1
      rw [if_pos ⟨List.mem_cons_of_mem _ c1.1, c1.2⟩]; exact b1
    · rw [if_neg c1] at b1
      by_cases c2 : i = y.1 ∧ D.entries[i]!.source ≠ none ∧ D.entries[i]!.Knows x.me
      · rw [if_pos c2] at b2
        rw [if_pos ⟨c2.1 ▸ List.mem_cons_self, c2.2⟩, b1]; exact b2
      · rw [if_neg c2] at b2
        rw [if_neg fun c => (List.mem_cons.1 c.1).elim (fun e => c2 ⟨e, c.2⟩) fun m => c1 ⟨m, c.2⟩, b1, b2]
omit X S h hj in
theorem _root_.Refine.Yedoma.Proof.dealPlayed : DealPlayed := fun _ S D x h hj => ⟨fun _ _ hr c =>
  ⟨fun _ hw => reads_word S h hj hr c hw, reads_mixed S h hj hr c⟩, fun _ _ _ => plays_enter S h hj, fun L k by' all c hl o u hb hq ha hw r hr => by
    have lt : D.code.leadersOf < L.words.length := by rw [c.2.1]; cases D.code <;> simp [Code.words, Code.leadersOf]
    obtain ⟨-, c4, c5⟩ := c.2.2.2 _ (get_mem lt)
    have me := (S.state r x hr).2.2.2.2.2.2.1
    have := h.sets.2.2.2
    refine plays_bind (plays_read fun _ _ => reads_entry lt) ?_ r hr
    rintro _ rfl
    refine plays_bind (plays_read fun _ _ => reads_need ⟨by omega, by omega, hq⟩) fun _ _ => ?_
    rw [← bind_pure_comp]
    exact plays_bind (plays_shifts S h hj o u _ all 0 (fun y m => ⟨(c5 y m).1, (c5 y m).2.1.trans hl, hw y m⟩) (by omega) ha)
      fun p t r hr => ⟨_, r, rfl, hr, t⟩⟩
end Refine.Yedoma.Deal
