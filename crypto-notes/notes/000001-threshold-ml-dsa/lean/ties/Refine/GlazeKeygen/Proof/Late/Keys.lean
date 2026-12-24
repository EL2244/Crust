import Refine.GlazeKeygen.Proof.Late.Sums
/-! # The string of round 5 loads and gives keys -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo (take num done need orElse ends within run_bind run_need run_orElse run_ends run_done run_take run_pure run_map run_within)
open Refine.Pingo.Witness (Eats)
open Hon
open Late

namespace Late
/-- What unpack reads from pack. -/
def back (n : ℕ) (x : ℕ → Fq) (e : ℕ) : Fq := (((range (256 * n)).map fun e => (x e).val)[e]! : ℕ)
theorem back_eq {n x e} (h : e < 256 * n) : back n x e = x e := by rw [back, range_at _ _ _ h, ZMod.natCast_zmod_val]
theorem eats_unpack (n x) : Eats (unpack n) (pack n x) (back n x) := fun s => by
  rw [unpack_run n _ s (pack_length n x), pack_back, Option.elim, if_pos fun v hv => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hv; exact ZMod.val_lt _]
  rfl
theorem eats_two (a b x y) : Eats (do pure (← unpack a, ← unpack b)) (pack a x ++ pack b y) (back a x, back b y) :=
  (eats_unpack a x).bind (eats_unpack b y).last
theorem slice_left {a b : Bytes} {n j : ℕ} (h : n * j + n ≤ a.length) : slice (a ++ b) n j = slice a n j := by
  rw [slice, slice, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
theorem slice_at {a b c : Bytes} {n j : ℕ} (ha : a.length = n * j) (hb : b.length = n) : slice (a ++ b ++ c) n j = b := by
  rw [slice, List.append_assoc, List.drop_left' ha, List.take_left' hb]
theorem slice_two {ι : Type} (l : List ι) (f g : ι → Bytes) (w n : ℕ) (hn : n < l.length) (hf : ∀ a, (f a).length = w) (hg : ∀ a, (g a).length = w) :
    slice (l.flatMap fun a => f a ++ g a) w (2 * n) = f l[n] ∧ slice (l.flatMap fun a => f a ++ g a) w (2 * n + 1) = g l[n] := by
  have e : l.flatMap (fun a => f a ++ g a) = (l.take n).flatMap (fun a => f a ++ g a) ++ f l[n] ++ g l[n] ++ (l.drop (n + 1)).flatMap fun a => f a ++ g a := by
    conv_lhs => rw [← List.take_append_drop n l, List.drop_eq_getElem_cons hn]
    simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have L : ((l.take n).flatMap fun a => f a ++ g a).length = 2 * w * n := by
    rw [Pingo.Rl.flat_length _ (2 * w) _ fun a _ => by simp [hf, hg]; omega, List.length_take_of_le hn.le]
  rw [e]
  exact ⟨by rw [List.append_assoc (_ ++ f _)]; exact slice_at (by rw [L]; ring) (hf _), slice_at (by rw [List.length_append, L, hf]; ring) (hg _)⟩
/-- What (G10) admits. -/
def Admitted (st : Store) (a : ℕ × List ℕ) (r : glaze.params.Row × glaze.params.Derived) : Prop := r ∈ st.c.rows ∧ r.1.number.val = a.1 ∧
  a.2.Pairwise (· < ·) ∧ st.i ∈ a.2 ∧ a.2.length = r.1.signers.val ∧ st.c.Serves a.2.toFinset
theorem admit_ok {st : Store} {a s v} (h : (st.admit a s).run = some (.ok v)) : Admitted st a v.1 ∧ v.2 = s := by
  unfold Store.admit at h
  obtain ⟨x, e1, h⟩ := Pingo.Kg.bind_ok h
  obtain ⟨y, e2, h⟩ := Pingo.Kg.bind_ok h
  rw [run_orElse] at e1
  cases g : st.c.rows.find? (·.1.number.val = a.1) <;> rw [g] at e1 <;> cases e1
  rw [run_need] at e2
  split at e2 <;> cases e2
  cases h
  exact ⟨⟨List.mem_of_find?_eq_some g, by simpa using List.find?_some g, ‹_›⟩, rfl⟩
theorem admits_ok {st : Store} (l : List (ℕ × List ℕ)) {s v} (h : (l.mapM st.admit s).run = some (.ok v)) : List.Forall₂ (Admitted st) l v.1 := by
  induction l generalizing s v with
  | nil => cases h; exact .nil
  | cons a l ih =>
    rw [List.mapM_cons] at h
    obtain ⟨x, e1, h⟩ := Pingo.Kg.bind_ok h
    obtain ⟨y, e2, h⟩ := Pingo.Kg.bind_ok h
    cases h
    exact .cons (admit_ok e1).1 (ih e2)
theorem eats_each {ι β : Type} {f : ι → P β} {Q : ι → β → Prop} (l : List ι) (h : ∀ a ∈ l, ∃ v, Eats (f a) [] v ∧ Q a v) :
    ∃ y, Eats (l.mapM f) [] y ∧ List.Forall₂ Q l y := by
  induction l with
  | nil => exact ⟨[], .pure _, .nil⟩
  | cons a l ih =>
    obtain ⟨v, e, q⟩ := h a (by simp)
    obtain ⟨y, e', q'⟩ := ih fun b hb => h b (by simp [hb])
    exact ⟨v :: y, by rw [List.mapM_cons]; exact e.bind0 e'.last, .cons q q'⟩
end Late

/-- What a party holds in round 5. -/
structure Kept where
  s : Setup
  (sid lst salt rho : Bytes)
  i : ℕ
  seed : ℕ → Bytes
  (u t : ℕ → Fq)
namespace Kept
variable (y : Kept)
def k : Held := ⟨y.s.c, y.sid, y.salt, y.i, y.seed⟩
def head : Bytes := y.s.did ++ y.sid ++ y.lst ++ y.salt ++ y.rho
def made : Bytes := y.head ++ pack y.s.c.centred y.u ++ pack y.s.c.par.k y.t
def read : Record := ⟨y.s, y.made, back y.s.c.centred y.u, back y.s.c.par.k y.t⟩
def pairKey (j : ℕ) : Bytes := hashed "glaze/key-pair" (kidOf y.made ++ le 8 (word {y.i, j}) ++ y.k.root {y.i, j}) 32
def tail : Bytes := if y.s.c.sets = [] then y.k.seeds ++ y.k.drawn else (y.s.c.mine y.i).flatMap fun S =>
  pack y.s.c.polys (y.k.share (Run.members y.s.c.N S) ·) ++ pack y.s.c.polys (y.k.rest (Run.members y.s.c.N S) ·)
def store : Store := ⟨y.read, y.i, (others y.s.c.N y.i).flatMap y.pairKey ++ y.tail⟩
structure Ok : Prop where
  facts : Facts y.s.c
  i : y.i < y.s.c.N
  seeds : ∀ H ∈ y.k.held, (y.k.seed H).length = 32
  names : y.sid.length = 64 ∧ y.lst.length = 64 ∧ y.salt.length = 64 ∧ y.rho.length = 32
  checked : y.k.Checked
theorem body_eq {r : Run} (e : r.k = y.k) : r.body (kidOf y.made) = y.store.body := by
  unfold Run.body Run.pairRoot; rw [e]; rfl

variable {y} (h : y.Ok)
include h
theorem Ok.head_length : y.head.length = 288 := by simp [head, h.names, Setup.did, Pingo.Rl.hashed_length]
theorem Ok.made_length : y.made.length = 256 + y.s.opening := by
  simp only [made, List.length_append, h.head_length, pack_length, Setup.opening]; omega
theorem Ok.read_names : y.read.sid = y.sid ∧ y.read.salt = y.salt ∧ y.read.rho = y.rho := by
  obtain ⟨b, l, c, d⟩ := h.names
  have a : y.s.did.length = 64 := Pingo.Rl.hashed_length ..
  have e (n j) (c : n * j + n ≤ 288) : slice y.made n j = slice y.head n j := by
    rw [made, List.append_assoc, slice_left (by rw [h.head_length]; exact c)]
  refine ⟨(e 64 1 (by omega)).trans ?_, (e 64 3 (by omega)).trans ?_, (e 32 8 (by omega)).trans ?_⟩ <;> unfold head
  · rw [List.append_assoc (_ ++ y.sid), List.append_assoc (_ ++ y.sid)]; exact slice_at a b
  · exact slice_at (by simp [a, b, l]) c
  · rw [← List.append_nil (_ ++ y.rho)]; exact slice_at (by simp [a, b, c, l]) d
theorem Ok.eats_read : Eats (y.s.read y.made) [] y.read := by
  refine (Eats.need h.made_length).bind0 ((Eats.within (v := (back y.s.c.centred y.u, back y.s.c.par.k y.t)) ?_).bind0 ((Eats.need ?_).bind0 (.pure _)))
  · rw [made, List.append_assoc, List.drop_left' h.head_length]; exact eats_two _ _ _ _
  · simp only [made, head, List.append_assoc]; exact List.take_left' (Pingo.Rl.hashed_length ..)
theorem Ok.pairs_length : ((others y.s.c.N y.i).flatMap y.pairKey).length = 32 * (y.s.c.N - 1) := by
  have := GlazeKeygen.others_length (k := y.k) h.i
  rw [List.length_append] at this
  rw [Hon.others_length _ y.pairKey fun _ => Pingo.Rl.hashed_length ..]
  exact congrArg _ (Nat.eq_sub_of_add_eq this)
theorem Ok.tail_eq : y.store.tail = y.tail := List.drop_left' h.pairs_length
theorem Ok.pair_eq {j} (hj : j < y.s.c.N) (c : j ≠ y.i) : y.store.pair j = y.pairKey j := by
  have hi := h.i
  have e : others y.s.c.N y.i = (range (y.s.c.N - 1)).map (other y.i) := others_eq (k := y.k) h.facts.sizes.2.2.1 hi
  have l : (if j < y.i then j else j - 1) < y.s.c.N - 1 := by split <;> omega
  rw [Store.pair, if_neg (show j ≠ y.store.i from c)]
  show slice (_ ++ y.tail) 32 (if j < y.i then j else j - 1) = _
  rw [slice_left (by rw [h.pairs_length]; exact (Nat.mul_succ ..).symm ▸ Nat.mul_le_mul_left _ l), e, List.flatMap_map]
  refine (slice_range (fun x => y.pairKey (other y.i x)) _ _ _ l fun _ _ => Pingo.Rl.hashed_length ..).trans (congrArg y.pairKey ?_)
  unfold other; split_ifs <;> omega
theorem Ok.body_length : y.store.body.length = y.s.c.body y.i := by
  show (_ ++ y.tail).length = _
  rw [List.length_append, h.pairs_length, Class.body, tail]
  congr 1
  split
  · rw [List.length_append, Held.seeds, Pingo.Rl.flat_length _ _ _ h.seeds, held_eq h.facts.sizes.2.2.1 h.i (m_pos _), List.length_map, Held.level,
      lex_length, Held.drawn, Pingo.Rl.hashed_length, Nat.mul_succ]
    rfl
  · exact Pingo.Rl.flat_length _ _ _ fun _ _ => by rw [List.length_append, pack_length, pack_length]; ring
theorem Ok.certified {C} {cert : Bytes} (hc : cert.length = 4627 * y.s.c.N)
    (hv : ∀ j < y.s.c.N, C.verify (y.s.identity j) context (kidOf y.made ++ two j) (slice cert 4627 j)) :
    Eats (y.s.certified C (kidOf y.made) y.made cert) [] y.read :=
  h.eats_read.bind0 ((Eats.need rfl).bind0 ((Eats.need hc).bind0 ((Eats.need hv).bind0 (.pure _))))
theorem Ok.loaded {C desc cert} (su : Eats (setup C desc) [] y.s) (ce : Eats (y.s.certified C (kidOf y.made) y.made cert) [] y.read) :
    (loaded C desc (kidOf y.made) y.i cert (two y.i ++ y.made ++ y.store.body ++ tagOf (kidOf y.made) y.i y.store.body)).run = some (.ok (y.store, [])) := by
  have l := h.body_length
  have S := h.facts.sizes
  have hi := h.i
  rw [List.append_assoc, List.append_assoc, ← List.nil_append (two y.i ++ _)]
  refine Pingo.Rl.fin su (Pingo.Rl.fin (Eats.num (by omega)) (Pingo.Rl.fin (Eats.take h.made_length) ?_))
  rw [← List.nil_append (_ ++ tagOf ..)]
  refine Pingo.Rl.fin (Eats.need ⟨hi, rfl⟩) ?_
  rw [← List.append_nil (_ ++ tagOf ..)]
  refine Pingo.Rl.fin (Eats.take (by rw [List.length_append, tagOf, Pingo.Rl.hashed_length, l])) ?_
  rw [run_bind, run_done, if_pos rfl]
  simp only [Option.bind_eq_bind, Option.bind_some, List.drop_left' l, List.take_left' l]
  have := ce []
  rw [List.append_nil] at this
  rw [run_bind, this]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_need, if_pos trivial]
  rfl
theorem Ok.held_congr (c : y.s.c.sets = []) : y.store.held.drawn = y.k.drawn ∧
    (∀ S, y.store.held.share S = y.k.share S ∧ y.store.held.rest S = y.k.rest S) ∧ (y.store.held.Good ↔ y.k.Good) := by
  have := Held.congr (k := y.k) (k' := y.store.held) h.facts.sizes.2.2.1 ⟨rfl, h.read_names.1, h.read_names.2.1, rfl⟩ fun H hH => by
    have l := List.idxOf_lt_length_iff.2 hH
    show slice y.store.tail 32 (y.k.held.idxOf H) = _
    rw [h.tail_eq, tail, if_pos c, Held.seeds,
      slice_left (by erw [Pingo.Rl.flat_length _ _ _ h.seeds]; exact (Nat.mul_succ ..).symm ▸ Nat.mul_le_mul_left _ l)]
    exact (Pingo.Rl.slice_flat _ _ _ _ l h.seeds).trans (congrArg _ (List.getElem_idxOf _))
  exact ⟨this.2.2.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2.2.1⟩
theorem Ok.key {a r} (ha : Admitted y.store a r) : ∃ v, Eats (y.store.key r a.2) [] v ∧ (v.row.1.number.val, v.set) = a ∧
    ∀ e < 256 * y.s.c.polys, (v.share e : Fq) = y.k.share v.set.toFinset e ∧ v.rest e = y.k.rest v.set.toFinset e := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  have ok := h.checked.2 _ a6 (List.mem_toFinset.2 a4) r a1 (by rw [List.toFinset_card_of_nodup (a3.imp ne_of_lt), a5])
  have fin (x z : V) (hx : ∀ e < 256 * y.s.c.polys, (x e : Fq) = y.k.share a.2.toFinset e ∧ z e = y.k.rest a.2.toFinset e) :
      ∃ v : Key, Eats (orElse .Own (Glaze.Listed.check (Glaze.Listed.rowOf r.2) (polysOf y.s.c.polys z) y.s.c.D).toOption >>=
        fun w => pure (⟨r, a.2, x, z, w.1⟩ : Key)) [] v ∧ (v.row.1.number.val, v.set) = a ∧
      ∀ e < 256 * y.s.c.polys, (v.share e : Fq) = y.k.share v.set.toFinset e ∧ v.rest e = y.k.rest v.set.toFinset e := by
    rw [polysOf_congr fun e he => (hx e he).2]
    cases g : Glaze.Listed.check (Glaze.Listed.rowOf r.2) (polysOf y.s.c.polys (y.k.rest a.2.toFinset)) y.s.c.D with
    | error _ => erw [g] at ok; cases ok
    | ok w => exact ⟨⟨r, a.2, x, z, w.1⟩, Eats.last (.orElse rfl), Prod.ext a2 rfl, hx⟩
  unfold Store.key
  dsimp only
  by_cases c : y.s.c.sets = []
  · have K := (h.held_congr c).2.1 a.2.toFinset
    rw [if_pos (show y.store.c.sets = [] from c)]
    exact fin _ _ fun e _ => ⟨by rw [ZMod.coe_valMinAbs, K.1], by rw [K.2]⟩
  · rw [if_neg (show ¬ y.store.c.sets = [] from c)]
    have s : word a.2.toFinset ∈ y.s.c.mine y.i := List.mem_filter.2 ⟨by have := a6.2; rwa [if_neg (show ¬ y.store.c.sets = [] from c)] at this,
      (testBit_word ..).2 (List.mem_toFinset.2 a4)⟩
    have l := List.idxOf_lt_length_iff.2 s
    have two := slice_two (y.s.c.mine y.i) (fun S => pack y.s.c.polys (y.k.share (Run.members y.s.c.N S) ·))
      (fun S => pack y.s.c.polys (y.k.rest (Run.members y.s.c.N S) ·)) _ _ l (fun _ => pack_length ..) fun _ => pack_length ..
    rw [List.getElem_idxOf, (members_word (N := y.s.c.N) a6.1).1] at two
    refine fin _ _ fun e he => ?_
    simp only [Store.entry, h.tail_eq, tail, if_neg c]
    erw [two.1, two.2]
    rw [pack_digit he, pack_digit he, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.coe_valMinAbs]
    exact ⟨rfl, min_eq (passes_short h.facts a1 ok he)⟩
theorem Ok.keys (asked rs) (e : (asked.mapM y.store.admit []).run = some (.ok (rs, []))) :
    ∃ z, (y.store.keys asked []).run = some (.ok (z, [])) ∧ z.map (fun k => (k.row.1.number.val, k.set)) = asked ∧
      ∀ k ∈ z, ∀ e < 256 * y.s.c.polys, (k.share e : Fq) = y.k.share k.set.toFinset e ∧ k.rest e = y.k.rest k.set.toFinset e := by
  have A : List.Forall₂ _ asked rs := admits_ok _ e
  obtain ⟨z, ez, q⟩ := eats_each (f := fun a : (glaze.params.Row × glaze.params.Derived) × ℕ × List ℕ => y.store.key a.1 a.2.2) (rs.zip asked)
    fun a ha => h.key (a := a.2) (r := a.1) (List.forall₂_zip A.flip ha)
  have G : y.store.c.sets = [] → y.store.held.Good ∧ y.store.held.drawn = y.store.tail.drop (y.store.tail.length - 32) := fun c => by
    have K := h.held_congr c
    refine ⟨K.2.2.2 h.checked.1, ?_⟩
    rw [K.1, h.tail_eq, tail, if_pos (show y.s.c.sets = [] from c), List.drop_left' (by simp [Held.drawn, Pingo.Rl.hashed_length])]
  refine ⟨z, ?_, ?_, fun k hk => ?_⟩
  · rw [Store.keys, run_bind, e]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [run_bind, run_need, if_pos G]
    exact ez []
  · rw [← List.map_snd_zip (l₁ := rs) (l₂ := asked) A.length_eq.le]
    clear ez
    generalize rs.zip asked = l at q
    induction q with
    | nil => rfl
    | cons a _ ih => rw [List.map_cons, List.map_cons, ih, a.1]
  · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hk
    exact (q.get (q.length_eq ▸ hn) hn).2
end Kept

end Refine.GlazeKeygen
