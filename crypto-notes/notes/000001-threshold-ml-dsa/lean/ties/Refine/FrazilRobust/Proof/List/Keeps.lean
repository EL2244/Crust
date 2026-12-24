import Refine.FrazilRobust.Proof.List.Start
/-! # What a step keeps, and the list after it -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

/-! ## Lengths of pads -/
theorem drawnAs_length {t kind c y} (e : drawnAs t kind c = some y) : (y.k.length, y.p.length) = if OverP kind then (0, c) else (c, 0) := by
  unfold drawnAs at e
  split at e
  · obtain ⟨z, u, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 u
    simp [OverP, *]
  split at e
  · obtain ⟨z, u, rfl⟩ := Option.map_eq_some_iff.1 e
    simp [OverP, (Large.manyWide_far (l := z.1) (j := z.2) u).1, *]
  · cases e; simp [OverP, elementsIn_read, *]
theorem padded_length {h} {o : Opened} {kind i x y} (e : o.padded h kind i x = some y) (hx : if OverP kind then x.k = [] else x.p = []) :
    y.k.length = x.k.length ∧ y.p.length = x.p.length := by
  unfold Opened.padded at e
  generalize o.others h = L at e
  induction L generalizing x with
  | nil => cases e; exact ⟨rfl, rfl⟩
  | cons a L ih =>
    rw [List.foldlM_cons] at e
    obtain ⟨z, u, v⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨w, s, rfl⟩ := Option.map_eq_some_iff.1 u
    have := drawnAs_length s
    have := ih (by split <;> simp_all) v
    split at hx <;> simp_all

section
variable {α : Type} {f : Opened → α → Try (Opened × Bytes)}
/-- What each turn keeps holds after all turns. -/
theorem inTurn_ind (I : ℕ → Opened × Bytes → Prop) (hs : ∀ n a x y, I n a → f a.1 x = some (.ok y) → I (n + 1) (y.1, a.2 ++ y.2))
    {l : List α} {o : Opened} {y} (h0 : I 0 (o, [])) (e : o.inTurn f l = some (.ok y)) : I l.length y := by
  suffices h : ∀ (l : List α) n (a : Opened × Bytes), I n a →
      @Eq (Try _) (l.foldlM (init := a) fun a x => do let b ← f a.1 x; pure (b.1, a.2 ++ b.2)) (some (.ok y)) → I (n + l.length) y by
    simpa using h l 0 (o, []) h0 e
  intro l
  induction l with
  | nil => intro n a h e; rw [List.foldlM_nil, pure_ok] at e; exact e ▸ h
  | cons x l ih =>
    intro n a h e
    rw [List.foldlM_cons] at e
    obtain ⟨b, e1, e2⟩ := tbind_ok.1 e
    obtain ⟨d, e3, e4⟩ := tbind_ok.1 e1
    obtain rfl := pure_ok.1 e4
    have := ih (n + 1) _ (hs n a x d h e3) e2
    rwa [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
end

variable {aes : Cipher} {h : Holder} {m : Shelf} {o : Opened}
def Good (y : Taken) : Prop := (∃ x : Chosen, y = takenOf x ∧ MoulinTables.Fit x.pick.c) ∧ y.ct.length = 48
theorem chosen_ct {A μ w y x} (e : chosen A μ w y = some x) : x.pick.ct.length = 48 := by
  obtain ⟨z, u, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 u
  simp only [Common.take, List.length_take, List.length_ofFn]; rfl
theorem picks_shape {l y} (e : o.inTurn (Opened.pickAt h m) l = some (.ok y)) : ∃ a v, y.1 = { o with picks := o.picks ++ a, numbers := o.numbers ++ v } ∧
    a.length = l.length ∧ (∀ x ∈ a, Good x) ∧ Bounded l.length P v := by
  refine inTurn_ind (fun n y => ∃ a v, y.1 = { o with picks := o.picks ++ a, numbers := o.numbers ++ v } ∧ a.length = n ∧ (∀ x ∈ a, Good x) ∧ Bounded n P v)
    ?_ ⟨[], [], by simp, rfl, nofun, rfl, nofun⟩ e
  rintro n ⟨_, _⟩ i y ⟨a, v, rfl, h1, h2, h3, h4⟩ e
  simp only [Opened.pickAt, tbind_ok, pure_ok, must_ok] at e
  obtain ⟨_, -, _, -, _, -, x, ex, rfl⟩ := e
  refine ⟨a ++ [takenOf x], v ++ [_], by simp only [List.append_assoc]; rfl, by simp [h1], fun z hz => ?_, by simp [h3], fun z hz => ?_⟩
  · rcases List.mem_append.1 hz with q | q
    · exact h2 z q
    · exact List.mem_singleton.1 q ▸ ⟨⟨x, rfl, Frazil.Proof.chosen_fit ex⟩, chosen_ct ex⟩
  · rcases List.mem_append.1 hz with q | q
    · exact h4 z q
    · exact List.mem_singleton.1 q ▸ ZMod.val_lt _
theorem under_length (t : Tape) (x : Bytes) : (under t x).length = x.length := Frazil.Proof.Lists.kp_under_length t x
theorem tag_length (d i j k key) : (tagOf d i j k key).length = 16 := by simp [tagOf, Mldsa.read]
theorem asList_bounded (v : Vec 5 Fq) : Bounded 1280 q (asList v) :=
  ⟨List.length_ofFn, List.forall_mem_ofFn_iff.2 fun _ => ZMod.val_lt _⟩
def Fresh (t : ℕ) (b : Sealed) : Prop := b.terms.length = t ∧ Bounded 1280 q b.places ∧ b.asked.length ≤ 2
theorem bodies_shape {l : List ℕ} {y} (e : o.inTurn (fun o _ => o.body aes h m) l = some (.ok y)) : let t := (rising o.tale.signers).length
    ∃ a ch, y.1 = { o with chain := ch, bodies := o.bodies ++ a } ∧ a.length = l.length ∧ (∀ x ∈ a, Fresh t x) ∧
      y.2.length = l.length * (32 + 32 * t + (bundles h.share.group.profile * 23 + 7) / 8) := by
  intro t
  refine inTurn_ind (fun n y => ∃ a ch, y.1 = { o with chain := ch, bodies := o.bodies ++ a } ∧ a.length = n ∧ (∀ x ∈ a, Fresh t x) ∧
    y.2.length = n * (32 + 32 * t + (bundles h.share.group.profile * 23 + 7) / 8)) ?_ ⟨[], o.chain, by simp, rfl, nofun, by simp⟩ e
  rintro n ⟨_, b⟩ i y ⟨a, ch, rfl, h1, h2, h3⟩ e
  simp only [Opened.body, tbind_ok, pure_ok, drawn_ok] at e
  obtain ⟨_, -, _, -, x, ex, rfl⟩ := e
  obtain ⟨l1, l2⟩ := padded_length ex (by simp [OverP])
  rw [List.length_map] at l1
  refine ⟨a ++ [_], _, by simp only [List.append_assoc]; rfl, by simp [h1], fun z hz => ?_, ?_⟩
  · rcases List.mem_append.1 hz with q | q
    · exact h2 z q
    · rw [List.mem_singleton.1 q]; exact ⟨l1, by dsimp only; exact asList_bounded _, Nat.zero_le _⟩
  · simp only [List.length_append, show b.length = _ from h3, tag_length, wrapped, locked, under_length, Both.bytes, flatK_length, flatSix_length, l1, l2,
      Large.pack_length', Opened.bundled, residues, List.length_map, List.length_range, List.length_nil]
    ring

def lens (l : List Both) : List (ℕ × ℕ) := l.map fun x => (x.k.length, x.p.length)
def more (l : List (ℕ × ℕ)) (k a b : ℕ) : List (ℕ × ℕ) := l.modify k fun x => (x.1 + a, x.2 + b)
theorem lens_modify (l : List Both) (k : ℕ) (x : Both) : lens (l.modify k (· ++ x)) = more (lens l) k x.k.length x.p.length :=
  List.ext_getElem? fun i => by
    simp only [lens, more, List.getElem?_map, List.getElem?_modify, Option.map_eq_map, Option.map_map]
    congr 1; funext a; by_cases c : k = i <;> simp [c]
theorem more_zero (l : List (ℕ × ℕ)) (k : ℕ) : more l k 0 0 = l := List.modify_id ..

/-- The list after the picks and the note of the step. -/
def noted (o a : Opened) (c : ℕ) (b reply : Bytes) (told : List ℕ) : Opened := { a with tale := { a.tale with
  steps := a.tale.steps ++ [Stride.mk (stepDigest a.tale.d c b reply) c told.length]
  hashes := a.tale.hashes ++ (a.picks.drop o.picks.length).map Taken.ct, numbers := a.tale.numbers ++ told } }
def shownAt (o : Opened) (reply : Bytes) : Opened := { o with tale.shown := if o.tale.steps = [] then reply else o.tale.shown }
def Lengths (o : Opened) (c : ℕ) (reply : Bytes) : Prop := let w := o.picks.length - o.bodies.length
  reply.length = (if o.tale.steps = [] then 64 else (w * 49 + 7) / 8) ∧ o.picks.length + c ≤ o.positions.length ∧ 0 < c + w
def toldOf (o : Opened) (c : ℕ) (reply : Bytes) : Except Abort (List ℕ) := do
  need (Lengths o c reply) .Malformed
  if o.tale.steps = [] then pure [] else orElse .Malformed (unpackP (o.picks.length - o.bodies.length) reply)
def Held (m : Shelf) (o : Opened) (n : ℕ) : Prop := ∀ x ∈ (o.positions.drop o.bodies.length).take n, (m.attempt x.1).isSome ∧ (m.kit x.2).isSome
/-- The message of a step, from the noted list on. -/
def message (aes : Cipher) (h : Holder) (m : Shelf) (o o' : Opened) (c : ℕ) (told : List ℕ) : Try (Bytes × Opened × Shelf) := do
  let u ← (if o.bodies.length = 0 ∧ told ≠ [] then o'.coinKeys h else pure (o', []))
  let v ← (if told ≠ [] then u.1.keepers aes h else pure (u.1, []))
  let b ← v.1.inTurn (fun o _ => o.body aes h m) told
  let x ← b.1.masks h o.picks.length c
  pure (u.2 ++ v.2 ++ b.2 ++ x.2, x.1, o.marked m o.picks.length c)
theorem ite_bind {α β : Type} (c : Prop) [Decidable c] (a b : Try α) (f : α → Try β) : (if c then a else b) >>= f = if c then a >>= f else b >>= f := by
  split <;> rfl
theorem step_eq (c : ℕ) (reply : Bytes) : o.step aes h m c reply = (do
    let told ← sure (toldOf o c reply)
    let a ← (shownAt o reply).inTurn (Opened.pickAt h m) (List.range' o.picks.length c)
    sure (need (Held m o told.length) .Used)
    message aes h m o (noted o a.1 c a.2 reply told) c told) := by
  unfold Opened.step toldOf message shownAt
  simp only [ite_bind]
  by_cases c1 : Lengths o c reply <;> unfold Lengths at * <;> dsimp only at *
  · simp only [need_pos c1]
    by_cases c2 : o.tale.steps = []
    · simp only [if_pos c2]; rfl
    · simp only [if_neg c2]; rfl
  · simp only [need_neg c1]; rfl
theorem toldOf_ok {g j c reply t} (hf : FitList g j o) (ho : ¬ o.held) (e : toldOf o c reply = .ok t) :
    Lengths o c reply ∧ o.bodies.length + t.length = o.picks.length ∧ ∀ x ∈ t, x < P := by
  unfold toldOf need at e
  have := (small_counts hf.tale.1.toSized).1
  have a := (hf.work ho).2.2.1
  have b := hf.bodies.1
  split at e
  · refine ⟨‹_›, ?_⟩
    split at e
    · cases e; have := counts_nil ‹_›; exact ⟨by simp; omega, nofun⟩
    · generalize u : unpackP _ _ = z at e
      rcases z with _ | z <;> cases e
      exact ⟨by rw [Large.unpackP_length u]; omega, Large.unpackP_lt u⟩
  · cases e

theorem masks_shape {i c y} (e : o.masks h i c = some (.ok y)) : ∃ v, y.1 = (o.show' 4 ⟨[], v⟩).1 ∧ v.length = c ∧ y.2.length = (c * 49 + 7) / 8 := by
  simp only [Opened.masks, tbind_ok, pure_ok] at e
  obtain ⟨x, ex, rfl⟩ := e
  have : (x.flatMap (·.p)).length = c := by
    generalize i = n at ex
    induction c generalizing x n with
    | zero => cases pure_ok.1 ex; rfl
    | succ c ih =>
      simp only [List.range'_succ, List.mapM_cons, tbind_ok, pure_ok, drawn_ok] at ex
      obtain ⟨a, ea, b, eb, rfl⟩ := ex
      rw [List.flatMap_cons, List.length_append, (padded_length ea (by simp [OverP])).2, ih b _ eb, Nat.add_comm]; rfl
  exact ⟨_, rfl, this, by rw [Large.pack_length', List.length_map, this]⟩
theorem message_shape {o' c told y} (e : message aes h m o o' c told = some (.ok y)) : let t := (rising o'.tale.signers).length
    let k := if o.bodies.length = 0 ∧ told ≠ [] then h.share.group.profile.t.val else 0
    let n := if told ≠ [] then min (h.share.group.profile.f.val + 1) t else 0
    ∃ a ch s, y.2.1 = { o' with chain := ch, bodies := o'.bodies ++ a, sent := s } ∧ y.2.2 = o.marked m o.picks.length c ∧
      a.length = told.length ∧ (∀ x ∈ a, Fresh t x) ∧ lens s = more (more (more (lens o'.sent) 1 k 0) 2 0 n) 4 0 c ∧
      y.1.length ≤ 32 * k + 37 * n + 16 + told.length * (32 + 32 * t + (bundles h.share.group.profile * 23 + 7) / 8) + (c * 49 + 7) / 8 := by
  intro t k n
  simp only [message, tbind_ok, pure_ok] at e
  obtain ⟨u, eu, v, ev, b, eb, x, ex, rfl⟩ := e
  obtain ⟨s1, u1, u2, u3⟩ : ∃ s, u.1 = { o' with sent := s } ∧ lens s = more (lens o'.sent) 1 k 0 ∧ u.2.length = 32 * k := by
    simp only [k]
    split at eu <;> rename_i q
    · simp only [Opened.coinKeys, tmap_eq, tbind_ok, pure_ok, drawn_ok] at eu
      obtain ⟨z, ez, rfl⟩ := eu
      obtain ⟨l1, l2⟩ := padded_length ez (by simp [OverP])
      simp only [List.length_map, List.length_range, List.length_nil] at l1 l2
      refine ⟨_, rfl, by rw [if_pos q, lens_modify, l1, l2], ?_⟩
      simp only [if_pos q, Opened.show', Both.bytes, List.length_append, flatK_length, flatSix_length, l1, l2]; rfl
    · cases pure_ok.1 eu; exact ⟨_, rfl, by rw [if_neg q, more_zero], by rw [if_neg q]; rfl⟩
  obtain ⟨s2, ch, v1, v2, v3⟩ : ∃ s ch, v.1 = { o' with chain := ch, sent := s } ∧ lens s = more (lens s1) 2 0 n ∧ v.2.length ≤ 37 * n + 16 := by
    simp only [n]
    rw [u1] at ev
    split at ev <;> rename_i q
    · simp only [Opened.keepers, tbind_ok, pure_ok, drawn_ok] at ev
      obtain ⟨z, ez, rfl⟩ := ev
      obtain ⟨l1, l2⟩ := padded_length ez (by simp [OverP])
      simp only [List.length_map, List.length_take, List.length_nil] at l1 l2
      refine ⟨_, _, rfl, by rw [if_pos q, Opened.show', lens_modify, l1, l2], ?_⟩
      simp only [if_pos q, Both.bytes, List.length_append, flatK_length, flatSix_length, l1, l2, tag_length]; omega
    · cases pure_ok.1 ev; exact ⟨_, _, rfl, by rw [if_neg q, more_zero], by simp⟩
  obtain ⟨a, ch', b1, b2, b3, b4⟩ := bodies_shape eb
  obtain ⟨w, x1, x2, x3⟩ := masks_shape ex
  rw [v1] at b1 b3 b4
  refine ⟨a, ch', s2.modify 4 (· ++ ⟨[], w⟩), by rw [x1, b1]; rfl, rfl, b2, b3, by rw [lens_modify, v2, u2, x2]; rfl, ?_⟩
  simp only [List.length_append, u3, b4, x3, t]; omega

/-- The parts of a step that passes. -/
theorem step_shape {c reply y} (e : o.step aes h m c reply = some (.ok y)) : ∃ told a v b, toldOf o c reply = .ok told ∧ a.length = c ∧
    (∀ x ∈ a, Good x) ∧ Bounded c P v ∧ message aes h m o
      (noted o { shownAt o reply with picks := o.picks ++ a, numbers := o.numbers ++ v } c b reply told) c told = some (.ok y) := by
  simp only [step_eq, tbind_ok] at e
  obtain ⟨told, e1, x, e2, -, -, e3⟩ := e
  obtain ⟨a, v, u, l1, l2, l3⟩ := picks_shape e2
  rw [List.length_range'] at l1 l3
  exact ⟨told, a, v, x.2, try_inj.1 e1, l1, l2, l3, u ▸ e3⟩

theorem keeps : Keeps := by
  intro aes h m o c reply y hf ho e
  obtain ⟨told, a, v, b, e1, l1, -, -, e2⟩ := step_shape e
  obtain ⟨z, ch, s, e3, e4, l2, -⟩ := message_shape e2
  have := (toldOf_ok hf ho e1).2.1
  simp only [e3, e4, noted, shownAt, List.length_append, l1, l2]
  exact ⟨trivial, trivial, List.prefix_append .., List.prefix_append .., this, trivial, ho⟩

variable [X : Ext]
theorem step_fit {c reply y} (hh : FitHolder h) (hf : FitList h.share.group h.keys.me.val o) (ho : ¬ o.held)
    (e : o.step aes h m c reply = some (.ok y)) : FitList h.share.group h.keys.me.val y.2.1 ∧ y.1.length < 2 ^ 17 := by
  obtain ⟨told, a, v, b, e1, l1, g1, g2, e2⟩ := step_shape e
  obtain ⟨z, ch, s, e3, -, l2, g3, l3, l4⟩ := message_shape e2
  obtain ⟨⟨t1, t2, t3⟩, t4, t5⟩ := toldOf_ok hf ho e1
  obtain ⟨w1, w2, w3, w4, w5⟩ := hf.work ho
  obtain ⟨⟨⟨⟨⟨a1, a2, a3, a4, a5, a6⟩, a7, a8, a9⟩, b1, b2⟩, b3, b4, b5⟩, ⟨c1, c2⟩, -, ⟨d1, d2⟩, d3, d4⟩ := hf
  have zt := hh.sizes.t; have zf := hh.sizes.f; have zb := hh.sizes.bundles
  have card : (rising o.tale.signers).length = h.share.group.profile.t.val := a1.1
  generalize ey : (noted o { shownAt o reply with picks := o.picks ++ a, numbers := o.numbers ++ v } c b reply told).tale = y' at *
  have es : y'.steps = o.tale.steps ++ [⟨stepDigest o.tale.d c b reply, c, told.length⟩] := by rw [← ey]; rfl
  have ef : y'.first = o.tale.first ∧ y'.signers = o.tale.signers ∧ y'.sources = o.tale.sources ∧ y'.coin = o.tale.coin ∧ y'.seats = o.tale.seats ∧
      y'.hashes = o.tale.hashes ++ a.map Taken.ct ∧ y'.numbers = o.tale.numbers ++ told ∧ y'.shown = if o.tale.steps = [] then reply else o.tale.shown := by
    rw [← ey]; simp [noted, shownAt]
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := ef
  have m1 := masked_snoc es
  have m2 := released_snoc es
  have sh : y'.shown.length = 64 := by rw [f8]; split <;> rename_i q; exacts [by rwa [if_pos q] at t1, b5 q]
  dsimp only at m1 m2
  rw [f2, card] at g3 l3 l4
  have pub : y'.Public h.share.group 0 := by
    refine ⟨⟨⟨by rw [f2, f3]; exact a1, f3 ▸ a2, inTurn_snoc es a3 (by dsimp only; omega) (by dsimp only; omega), by omega, Nat.zero_le _,
      by simpa [Tale.Has, f3, f4] using a6⟩, ⟨by rw [f5]; omega, by simpa [Tale.Has, f3, f5] using a7.2⟩, ⟨by simp [f6, a8.1, m1, l1], fun x hx => ?_⟩,
      by simp [f7, a9.1, m2], fun x hx => (List.mem_append.1 (f7 ▸ hx)).elim (a9.2 x) (t5 x)⟩, fun _ => sh, f5 ▸ b2⟩
    rcases List.mem_append.1 (f6 ▸ hx) with q | q
    · exact a8.2 x q
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 q; exact (g1 y hy).2
  rw [e3]
  refine ⟨⟨⟨pub, f2 ▸ b3, f4 ▸ b4, fun _ => sh⟩, ⟨f5 ▸ c1, c2⟩,
      fun _ => ⟨w1, ⟨by simp [noted, w2.1, g2.1, m1], fun x hx => ?_⟩, by simp [noted, w3, l1, m1], fun x hx => ?_, w5⟩,
      ⟨by simp [noted, shownAt, d1, l2, m2], fun x hx => ?_⟩, ?_, fun x hx => by cases w5 ▸ (hx : x ∈ o.quarrel)⟩, ?_⟩
  · exact (List.mem_append.1 hx).elim (w2.2 x) (g2.2 x)
  · exact (List.mem_append.1 hx).elim (w4 x) fun q => (g1 x q).1
  · exact (List.mem_append.1 hx).elim (d2 x) (g3 x)
  · change lens s = (List.range 5).map (ofKind (y'.sheaves _ 0))
    change lens o.sent = (List.range 5).map (ofKind _) at d3
    obtain ⟨k0, k1, k2, k3, k4⟩ := ofKind_step h.share.group.profile 0 o.tale.released o.tale.masked ⟨stepDigest o.tale.d c b reply, c, told.length⟩
    erw [d3] at l3
    rw [l3, sheaves_snoc es f1]
    simp [List.range_succ, more, ofKind_append, k0, k1, k2, k3, k4, d1, List.length_pos_iff, show h.share.group.profile.f.val + 1 ≤ h.share.group.profile.t.val by omega]
  · have := Nat.mul_le_mul (show told.length ≤ 16 by omega) (show 32 + 32 * h.share.group.profile.t.val + (bundles h.share.group.profile * 23 + 7) / 8 ≤ 2500 by omega)
    split at l4 <;> split at l4 <;> omega

end Refine.FrazilRobust.Proof.Lists
