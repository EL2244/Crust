import Proof.Lanes.OpSound
import Proof.Lanes.SmallSound
/-! # Soundness of the first pass -/
namespace PQ.Lanes
open Isa Isa.Sym

variable {σ : Nat → W} {small : List (List Step)}

abbrev All (small : List (List Step)) (σ : Nat → W) (l : List Found) : Prop := ∀ f ∈ l, f.Holds small (anchor σ)

theorem All.cons {f l} (h : Found.Holds small (anchor σ) f) (t : All small σ l) : All small σ (f :: l) :=
  List.forall_mem_cons.2 ⟨h, t⟩

theorem fetch_is {t : Slots} (h : t.Is σ) (a : Atom) (p : Path) : (fetch t a p).Is σ (a.eval σ).toNat := by
  cases a with
  | c v => rfl
  | n i => exact Path.get_is h

theorem catEnt_is {t : Slots} (h : t.Is σ) : ∀ {l ps room e}, catEnt t l ps room = some e →
    e.Is σ (catNat σ l) ∧ catNat σ l < 2 ^ room
  | [], _, _, _, e => by cases e; exact ⟨rfl, Nat.two_pow_pos _⟩
  | _ :: _, [], _, _, e => by cases e
  | s :: r, p :: ps, room, _, e => by
    unfold catEnt at e
    cases c : Nat.ble s.len room && Nat.ble (Nat.add s.lo s.len) 64 <;> rw [c] at e
    · cases e
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at c
    simp only [Bool.cond_true] at e
    split at e
    · rename_i x hx
      cases e
      obtain ⟨a, b⟩ := catEnt_is h hx
      refine ⟨⟨c.2, _, _, fetch_is h _ _, a, rfl⟩, ?_⟩
      have := sl_lt (s.src.eval σ).toNat s.lo s.len
      rw [show room = s.len + Nat.sub room s.len by simp only [Nat.sub_eq]; omega, Nat.pow_add, catNat]
      simp only [sl] at this
      generalize Nat.sub room s.len = m at *
      nlinarith [Nat.mul_le_mul_left (2 ^ s.len) (Nat.succ_le_of_lt b)]
    · cases e

theorem constants_get : ∀ {l : List Atom} {t : List Nat}, constants l = some t → ∀ i, ((l.getD i (.c 0)).eval σ).toNat = t.getD i 0
  | [], _, e, i => by cases e; simp [Atom.eval]
  | .n _ :: _, _, e, _ => by cases e
  | .c v :: r, _, e, i => by
    simp only [constants, Option.map_eq_some_iff] at e
    obtain ⟨u, hu, rfl⟩ := e
    cases i with
    | zero => rfl
    | succ i => exact constants_get hu i

theorem num_is {id : Nat} {e : Ent} {z : Zero} (h : e.Is σ (σ id).toNat) (hz : z.Is (anchor σ) (σ id).toNat) :
    (Ent.num id e.word 0 0 .none z).Is σ (σ id).toNat :=
  ⟨rfl, (Ent.whole_is h).1, by simp [anchor_zero, Nat.mod_one], trivial, hz⟩

theorem anchored_is {id len : Nat} {sg : Bool} {e : Ent} {out} (h : e.Is σ (σ id).toNat) (h0 : 0 < len) (hl : len ≤ 64)
    (ho : All small σ out) : (anchored id e len sg out).1.Is σ (σ id).toNat ∧ All small σ (anchored id e len sg out).2 := by
  have v := (Ent.field_at (lo := 0) sg h (by omega) h0).tight
  have k := anchor_key σ id (lo := 0) (len := len) sg (by omega)
  obtain ⟨⟨t, V, a, b⟩, _⟩ := Ent.whole_is h
  refine ⟨⟨rfl, ⟨t, _, Val.one_at (k ▸ v.lo) (k ▸ v.hi), ?_⟩, by simp [anchor_zero, Nat.mod_one], ⟨V, a, b⟩, trivial⟩, ho.cons (show Val.At _ _ _ from k ▸ v)⟩
  dsimp only
  rw [k]
  cases c : (bif sg then e.word.v.fitsS len else e.word.v.fitsU len) && Nat.ble len e.word.k
  · have := (bits_cong (σ id).toNat 0 len sg).sub (dvd_mod_sub (σ id).toNat len)
    rw [sl_zero] at this; push_cast at this
    simp only [Bool.cond_false]; convert this using 1; ring
  · simp only [Bool.and_eq_true, Nat.ble_eq] at c
    have m := mod_cong b c.2
    have : bits (σ id).toNat 0 len sg = V := by
      cases sg
      · rw [bits_u, sl_zero, m]; exact a.modU c.1
      · have f := fitsS_iff.1 c.1
        exact signed_eq h0 (by rw [sl_zero, m]; exact dvd_mod_sub _ _) (f.1.trans a.lo) (lt_of_le_of_lt a.hi f.2)
    rw [this]; exact b

theorem chop_is {e : Ent} {x : W} (h : e.Is σ x.toNat) : ∀ (l : List Nat) (lo : Nat), lo ≤ 64 → (chop e l lo).Is σ (x.toNat >>> lo) := by
  have last : ∀ lo, lo ≤ 64 → (Ent.cons e lo (Nat.sub 64 lo) .nil).Is σ (x.toNat >>> lo) := fun lo hl => by
    refine ⟨by simp only [Nat.sub_eq]; omega, _, 0, h, rfl, ?_⟩
    have : x.toNat < 2 ^ lo * 2 ^ (64 - lo) := by rw [← pow_add, Nat.add_sub_cancel' hl]; exact x.isLt
    rw [Nat.sub_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul this)]; rfl
  intro l
  induction l with
  | nil => exact last
  | cons n r ih =>
    intro lo hl
    unfold chop
    cases c : Nat.ble (Nat.add lo n) 64
    · exact last lo hl
    · have c := Nat.le_of_ble_eq_true c
      refine ⟨c, _, _, h, ih _ c, ?_⟩
      rw [Nat.add_eq, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ n, Nat.mod_add_div]

theorem settle_is {id : Nat} {e : Ent} {m out r} (h : e.Is σ (σ id).toNat) (ho : All small σ out) (s : settle id e m out = some r) :
    r.1.Is σ (σ id).toNat ∧ All small σ r.2 := by
  cases m with
  | keep => cases s; exact ⟨h, ho⟩
  | number => cases s; exact ⟨num_is h trivial, ho⟩
  | parts l => cases s; exact ⟨chop_is h l 0 (by decide), ho⟩
  | tight ex =>
    cases s
    have := (Ent.slice_good 0 64 ex h (le_refl _)).is
    rw [sl_word] at this
    obtain ⟨t, V, a, d⟩ := this
    have n := num_is (z := .none) h trivial
    exact ⟨⟨rfl, ⟨t, V, a.tight, d⟩, n.2.2⟩, ho⟩
  | anchor len sg =>
    simp only [settle] at s
    cases c : Nat.blt 0 len && Nat.ble len 64 <;> rw [c] at s <;> cases s
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at c
    exact anchored_is h c.1 c.2 ho
  | product =>
    simp only [settle] at s
    split at s
    · rename_i i v k top c l a b j z
      cases t : Nat.beq j 64 && a.fits b <;> rw [t] at s <;> cases s
      simp only [Bool.and_eq_true, Nat.beq_eq] at t
      obtain ⟨rfl, f⟩ := t
      obtain ⟨A, B, ha, hb, d⟩ := h.2.2.2.1
      refine ⟨h, ho.cons ⟨A, B, ha, hb, ?_⟩⟩
      have r := mul_range ha.lo ha.hi hb.lo hb.hi
      have f := fitsS_iff.1 f
      simp only [imin_eq, imax_eq] at f
      exact (anchor_key σ id true (by omega)).trans (signed_eq (by decide) (by rw [sl_word]; exact d) (f.1.trans r.1) (lt_of_le_of_lt r.2 f.2))
    · cases s

theorem Subst.val_at {t : Slots} (h : t.Is σ) {j : Nat} {u : Subst} {x : Val} (e : u.val t j = some x) :
    ∃ X, x.At (anchor σ) X ∧ (2 : Int) ^ j ∣ X := by
  unfold Subst.val at e
  dsimp only at e
  cases c : Nat.ble (Nat.add u.lo u.w) 64 && even u.c (Nat.sub j (nmin u.w ((u.p.get u.id t).slice u.lo u.w false).k)) <;>
    rw [c] at e <;> cases e
  simp only [Bool.and_eq_true, Nat.ble_eq, even_iff, Nat.add_eq] at c
  obtain ⟨_, V, a, b⟩ := (Ent.slice_good u.lo u.w false (Path.get_is (p := u.p) (i := u.id) h) c.1).is
  generalize (u.p.get u.id t).slice u.lo u.w false = s at *
  have k := anchor_key σ u.id u.sg c.1
  have r := bits_wide (σ u.id).toNat u.lo u.w u.sg (by omega)
  refine ⟨_, (a.sub (Val.one_at (k ▸ r.1) (k ▸ r.2))).scale _, ?_⟩
  have d : (2 : Int) ^ nmin u.w s.k ∣ V - anchor σ (key u.id u.lo u.w u.sg) := by
    have := (dvd_left (b := s.k) (bits_cong (σ u.id).toNat u.lo u.w u.sg)).sub (dvd_right b)
    rw [k]; convert this using 1; ring
  refine (pow_dvd_pow 2 (show j ≤ Nat.sub j (nmin u.w s.k) + nmin u.w s.k by simp only [Nat.sub_eq]; omega)).trans ?_
  rw [pow_add]; exact mul_dvd_mul c.2 d

theorem multiple_sound {t : Slots} (h : t.Is σ) {j : Nat} : ∀ {us : List Subst} {d : Val} {D : Int}, d.At (anchor σ) D →
    multiple t j us d = true → (2 : Int) ^ j ∣ D
  | [], d, D, a, e => by
    simp only [multiple, Bool.and_eq_true, even_iff, Nat.add_eq] at e
    have := Ts.high_low (α := anchor σ) (d.s + j) d.ts
    rw [Ts.eq_nil e.1] at this
    have q : (2 : Int) ^ (d.s + j) ∣ D * 2 ^ d.s := by rw [a.eq, this]; exact e.2.add (by simp [Ts.sum])
    rw [pow_add, mul_comm D] at q
    exact (mul_dvd_mul_iff_left (ne_of_gt (two_pos _))).1 q
  | u :: r, d, D, a, e => by
    unfold multiple at e
    split at e
    · rename_i x hx
      obtain ⟨X, b, c⟩ := Subst.val_at h hx
      simpa using (multiple_sound h (a.add b) e).sub c
    · cases e

theorem rangeOf_is {x : List W} {i : Nat} (hi : σ i = x.getD i 0) : ∀ {ws : List Words} {base j : Nat}, InRange x base ws →
    i = base + j → (rangeOf i ws j).Is σ (σ i).toNat
  | [], _, _, _, _ => Ent.any_is σ i
  | w :: r, base, j, h, e => by
    unfold rangeOf
    cases c : Nat.blt j w.count
    · have : w.count ≤ j := Nat.le_of_not_lt fun h => by rw [Nat.blt_eq.mpr h] at c; cases c
      exact rangeOf_is hi h.2 (by simp only [Nat.sub_eq]; omega)
    · cases d : Nat.blt 0 w.width
      · exact Ent.any_is σ i
      · refine ⟨rfl, by simpa using d, fun t ht => ?_⟩
        have := h.1 j t (by simpa using c) ht
        rwa [← e, Field.of, ← hi] at this

theorem withLow_is {e : Ent} {x j k : Nat} (h : e.Is σ x) (hk : 2 ^ (j - k / 2 % 128) * anchor σ k = (x % 2 ^ j : Nat)) : (withLow e j k).Is σ x := by
  cases e with
  | num => exact ⟨h.1, h.2.1, hk, h.2.2.2⟩
  | _ => exact h

theorem withZero_is {id : Nat} {e : Ent} {z : Zero} (h : e.Is σ (σ id).toNat) (hz : z.Is (anchor σ) (σ id).toNat) :
    (withZero id e z).Is σ (σ id).toNat := by
  cases e with
  | num => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hz⟩
  | _ => exact num_is h hz

theorem Ent.form_is {e : Ent} {a : W} (b : Bool) (h : e.Is σ a.toNat) :
    ∃ V, (e.form b).1.At (anchor σ) V ∧ (2 : Int) ^ (e.form b).2 ∣ a.toNat - V := by
  unfold Ent.form
  split
  · exact h.2.2.2.1
  · exact (Ent.whole_is h).1.2

theorem fieldOk_iff {lo len : Nat} : fieldOk lo len = true ↔ 0 < len ∧ lo + len ≤ 64 := by simp [fieldOk]

theorem sumVal_at {x : List W} {nIn : Nat} (hx : ∀ i, i < nIn → σ i = x.getD i 0) {lo hi : Int} : ∀ {l : List (Int × Field)} {ts v},
    sumVal nIn lo hi l ts = some v → ts.Ok (anchor σ) → lo ≤ ts.sum (anchor σ) + sumFields x l →
    ts.sum (anchor σ) + sumFields x l ≤ hi → v.At (anchor σ) (ts.sum (anchor σ) + sumFields x l)
  | [], ts, _, e, ok, a, b => by cases e; exact ⟨ok, by simp [sumFields], a, b⟩
  | (c, f) :: r, ts, v, e, ok, a, b => by
    unfold sumVal at e
    cases t : Nat.blt f.word nIn && fieldOk f.lo f.len <;> rw [t] at e
    · cases e
    simp only [Bool.and_eq_true, Nat.blt_eq, fieldOk_iff] at t
    have k : anchor σ (key f.word f.lo f.len f.signed) = f.of x := by rw [anchor_key σ _ _ t.2.2, hx _ t.1]; rfl
    have w := bits_wide (x.getD f.word 0).toNat f.lo f.len f.signed (by omega)
    have s : (ts.add (.cons c (key f.word f.lo f.len f.signed) (-p2 64) (p2 64) .nil)).sum (anchor σ) + sumFields x r =
        ts.sum (anchor σ) + sumFields x ((c, f) :: r) := by rw [Ts.add_sum]; simp only [Ts.sum, sumFields, k]; ring
    exact s ▸ sumVal_at hx e (Ts.add_ok ok ⟨k ▸ w, trivial⟩) (s ▸ a) (s ▸ b)

theorem narrow_is {e e' : Ent} {a : Val} {A : Int} {x : Nat} (h : e.Is σ x) (ha : a.At (anchor σ) A) (n : narrow e a = some e') :
    e'.Is σ x := by
  unfold narrow at n
  split at n
  · rename_i id v k top c l d z
    dsimp only at n
    cases t : (v.sub a).tight.isConst <;> rw [t] at n <;> cases n
    obtain ⟨h1, ⟨h2, V, h3, h4⟩, h5⟩ := h
    have := isConst_eq (h3.sub ha).tight t
    have := h3.lo; have := h3.hi; have := ha.lo; have := ha.hi
    exact ⟨h1, ⟨h2, V, ⟨h3.ok, h3.eq, by simp only [imax_eq] at *; omega, by simp only [imin_eq] at *; omega⟩, h4⟩, h5⟩
  · cases n

/-- What the first pass assumes of the inputs. -/
structure Given.Holds (G : Given) (σ : Nat → W) (x : List W) : Prop where
  ins : ∀ i, i < G.nIn → σ i = x.getD i 0
  words : InRange x 0 G.words
  within : ∀ w ∈ G.within, w.2.1 ≤ sumFields x w.1 ∧ sumFields x w.1 ≤ w.2.2
  lemmas : ∀ L ∈ G.lemmas, L.Holds

structure State.Is (S : State) (G : Given) (F : Calls) (σ : Nat → W) : Prop where
  sat : Sat F σ S.next S.rest
  slots : S.slots.Is σ
  out : All G.small σ S.out

theorem ok_cons {F : Calls} {s r} (h : Stmt.Ok F σ s) (t : Ok F σ r) : Ok F σ (s :: r) := List.forall_mem_cons.2 ⟨h, t⟩

theorem State.put_is {G F} {S S' : State} {r dst m e} (h : S.Is G F σ) (hr : Sat F σ (S.next + 1) r) (he : e.Is σ (σ S.next).toNat)
    (p : S.put r dst m e = some S') : S'.Is G F σ ∧ S'.rest = r := by
  unfold State.put at p
  split at p
  · rename_i x hx
    cases p
    obtain ⟨a, b⟩ := settle_is he h.out hx
    exact ⟨⟨hr, Path.set_is a h.slots, b⟩, rfl⟩
  · cases p

theorem Cmd.run_is {G : Given} {F x} (g : G.Holds σ x) {S S' : State} {c : Cmd} (h : S.Is G F σ) (e : c.run G S = some S') :
    S'.Is G F σ ∧ (Ok F σ S'.rest → Ok F σ S.rest) := by
  have get := fun (p : Path) (i : Nat) => Path.get_is (p := p) (i := i) h.slots
  have sat := h.sat
  cases c <;> simp only [Cmd.run] at e
  case op pa pb pc dst m =>
    split at e
    · rename_i o a b c r hr
      rw [hr] at sat ⊢
      obtain ⟨p, q⟩ := State.put_is h sat.2 (opEnt_is (fetch_is h.slots ..) (fetch_is h.slots ..) (fetch_is h.slots ..) sat.1) e
      exact ⟨p, fun k => ok_cons trivial (q ▸ k)⟩
    · cases e
  case track pa pb pc dst t =>
    split at e
    · rename_i o a b c r hr
      rw [hr] at sat ⊢
      obtain ⟨p, q⟩ := State.put_is h sat.2 (withZero_is (opEnt_is (fetch_is h.slots ..) (fetch_is h.slots ..) (fetch_is h.slots ..) sat.1)
        (sat.1 ▸ zeroOf_is (fetch_is h.slots ..) (fetch_is h.slots ..) (fetch_is h.slots ..))) e
      exact ⟨p, fun k => ok_cons trivial (q ▸ k)⟩
    · cases e
  case many ps dst m =>
    split at e
    · rename_i l r hr
      rw [hr] at sat ⊢
      split at e
      · rename_i x hx
        obtain ⟨a, b⟩ := catEnt_is h.slots hx
        have : (σ S.next).toNat = catNat σ l := by rw [show σ S.next = _ from sat.1, catEval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt b]
        obtain ⟨p, q⟩ := State.put_is h sat.2 (this ▸ a) e
        exact ⟨p, fun k => ok_cons trivial (q ▸ k)⟩
      · cases e
    · rename_i y alts r hr
      rw [hr] at sat ⊢
      split at e
      · rename_i t p _ ht
        have w := raw_at (σ := σ) S.next (le_refl 64)
        obtain ⟨p, q⟩ := State.put_is h sat.2 (plain_is (d := .pick _ t) w.1 w.2 (σ S.next).isLt
          ⟨_, Ent.nat_word (fetch_is h.slots y p), by omega, by rw [show σ S.next = _ from sat.1]; exact constants_get ht _⟩) e
        exact ⟨p, fun k => ok_cons trivial (q ▸ k)⟩
      · cases e
    · rename_i a r hr
      rw [hr] at sat ⊢
      split at e
      · rename_i p _
        cases t : ile 1 ((fetch S.slots a p).nat 64).lo <;> rw [t] at e <;> cases e
        refine ⟨⟨sat.2, h.slots, h.out⟩, ok_cons fun z => ?_⟩
        have := (Ent.nat_word (fetch_is h.slots a p)).lo
        have := ile_iff.1 t
        rw [z] at *; simp at *; omega
      · cases e
    · cases e
  case skip =>
    split at e <;> cases e <;> rename_i hr <;> rw [hr] at sat ⊢ <;> exact ⟨⟨sat.2, h.slots, h.out⟩, ok_cons trivial⟩
  case input i dst =>
    cases t : Nat.blt i G.nIn <;> rw [t] at e <;> cases e
    exact ⟨⟨sat, Path.set_is (rangeOf_is (g.ins i (by simpa using t)) g.words (by omega)) h.slots, h.out⟩, id⟩
  case anchor p i len sg =>
    split at e
    · rename_i y hy
      cases e
      obtain ⟨a, b⟩ := settle_is (get p i) h.out hy
      exact ⟨⟨sat, Path.set_is a h.slots, b⟩, id⟩
    · cases e
  case emit p i lo len sg =>
    cases t : fieldOk lo len <;> rw [t] at e <;> cases e
    have t := fieldOk_iff.1 t
    exact ⟨⟨sat, h.slots, h.out.cons (show Val.At _ _ _ from anchor_key σ i sg t.2 ▸ (Ent.field_at sg (get p i) t.2 t.1).tight)⟩, id⟩
  case zeroLow p i j us =>
    obtain ⟨⟨_, V, a, b⟩, _⟩ := Ent.whole_is (get p i)
    cases t : Nat.ble j (p.get i S.slots).word.k && multiple S.slots j us (p.get i S.slots).word.v <;> rw [t] at e <;> cases e
    simp only [Bool.and_eq_true, Nat.ble_eq] at t
    refine ⟨⟨sat, Path.set_is (withLow_is (get p i) ?_) h.slots, h.out⟩, id⟩
    rw [anchor_zero, mul_zero, mod_cong b t.1, Int.emod_eq_zero_of_dvd (multiple_sound h.slots a t.2)]
  case sameLow p i j p' i' us =>
    obtain ⟨⟨_, V, a, b⟩, _⟩ := Ent.whole_is (get p i)
    obtain ⟨⟨_, U, c, d⟩, _⟩ := Ent.whole_is (get p' i')
    cases t : Nat.ble j (p.get i S.slots).word.k && Nat.ble j (p'.get i' S.slots).word.k && Nat.ble j 64 &&
      multiple S.slots j us ((p.get i S.slots).word.v.sub (p'.get i' S.slots).word.v) <;> rw [t] at e <;> cases e
    simp only [Bool.and_eq_true, Nat.ble_eq] at t
    refine ⟨⟨sat, Path.set_is (withLow_is (get p i) ?_) h.slots, h.out⟩, id⟩
    rw [Ent.lowKey_is (get p' i') t.1.2, mod_cong b t.1.1.1, mod_cong d t.1.1.2]
    exact (Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (multiple_sound h.slots (a.sub c) t.2))).symm
  case twist p i lo len sg j c p' i' lo' len' sg' us =>
    cases t : fieldOk lo len && fieldOk lo' len' && multiple S.slots j us
      (((p.get i S.slots).field i lo len sg).sub (((p'.get i' S.slots).field i' lo' len' sg').scale c)) <;> rw [t] at e <;> cases e
    simp only [Bool.and_eq_true, fieldOk_iff] at t
    refine ⟨⟨sat, h.slots, h.out.cons ?_⟩, id⟩
    show _ ∣ _
    rw [anchor_key σ i sg t.1.1.2, anchor_key σ i' sg' t.1.2.2]
    exact multiple_sound h.slots ((Ent.field_at sg (get p i) t.1.1.2 t.1.1.1).sub ((Ent.field_at sg' (get p' i') t.1.2.2 t.1.2.1).scale c)) t.2
  case keyLow p i j i' lo n us =>
    obtain ⟨⟨_, V, a, b⟩, _⟩ := Ent.whole_is (get p i)
    cases t : Nat.ble j (p.get i S.slots).word.k && Nat.ble n j && Nat.ble (Nat.add lo n) 64 && multiple S.slots j us
      ((p.get i S.slots).word.v.sub ((Val.one (key i' lo n false) 0 (p2 n - 1)).scale (p2 (Nat.sub j n)))) <;> rw [t] at e <;> cases e
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.sub_eq] at t
    refine ⟨⟨sat, Path.set_is (withLow_is (get p i) ?_) h.slots, h.out⟩, id⟩
    have k := (anchor_key σ i' false t.1.2).trans (bits_u ..)
    have w := ((good_raw (ex := true) k (sl_lt ..)).exact rfl).1
    have d := multiple_sound h.slots (a.sub (w.scale _)) t.2
    have lt : ((sl (σ i').toNat lo n : Nat) : Int) < 2 ^ n := by exact_mod_cast sl_lt ..
    have e : (2 : Int) ^ j = 2 ^ (j - n) * 2 ^ n := by rw [← pow_add]; congr 1; omega
    have := two_pos (j - n)
    rw [show key i' lo n false / 2 % 128 = n by simp [key]; omega, k, mod_cong b t.1.1.1,
      Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd d), p2_eq]
    exact (Int.emod_eq_of_lt (by positivity) (by rw [e]; nlinarith)).symm
  case copy p i p' i' old =>
    obtain ⟨⟨_, V, a, b⟩, _⟩ := Ent.whole_is (get p i)
    obtain ⟨U, c, d⟩ := Ent.form_is old (get p' i')
    cases t : Nat.ble 64 (p.get i S.slots).word.k && Nat.ble 64 ((p'.get i' S.slots).form old).2 &&
      multiple S.slots 64 [] ((p.get i S.slots).word.v.sub ((p'.get i' S.slots).form old).1) <;> rw [t] at e <;> cases e
    simp only [Bool.and_eq_true, Nat.ble_eq] at t
    have m := multiple_sound h.slots (a.sub c) t.2
    have b := (pow_dvd_pow 2 t.1.1).trans b
    have d := (pow_dvd_pow 2 t.1.2).trans d
    have : (σ i).toNat = (σ i').toNat := by have := (σ i).isLt; have := (σ i').isLt; omega
    exact ⟨⟨sat, Path.set_is (this ▸ get p' i') h.slots, h.out⟩, id⟩
  case forget p i len =>
    cases t : Nat.ble (p.get i S.slots).word.top len && Nat.ble len 64 <;> rw [t] at e <;> cases e
    simp only [Bool.and_eq_true, Nat.ble_eq] at t
    have lt := lt_of_lt_of_le (Ent.whole_is (get p i)).1.1 (Nat.pow_le_pow_right (by decide) t.1)
    have w := (raw_at (σ := σ) i t.2).1
    rw [Nat.mod_eq_of_lt lt] at w
    exact ⟨⟨sat, Path.set_is (plain_is (d := .none) w (by simp) lt trivial) h.slots, h.out⟩, id⟩
  case emitLow p i lo len =>
    cases t : fieldOk lo len <;> rw [t] at e <;> cases e
    have t := fieldOk_iff.1 t
    obtain ⟨_, V, a, b⟩ := (Ent.slice_good lo len false (get p i) t.2).is
    exact ⟨⟨sat, h.slots, h.out.cons ⟨V, a, by rw [anchor_key σ i false t.2, bits_u]; exact dvd_left b⟩⟩, id⟩
  case assume p i n m =>
    split at e
    · rename_i w hw
      split at e
      · rename_i y hy
        cases e
        obtain ⟨a, ha, hy⟩ := Option.bind_eq_some_iff.1 hy
        have r := g.within w (List.mem_of_getElem? hw)
        have := sumVal_at g.ins ha trivial (by simpa [Ts.sum] using r.1) (by simpa [Ts.sum] using r.2)
        exact ⟨⟨sat, Path.set_is (narrow_is (get p i) (this.scale m) hy) h.slots, h.out⟩, id⟩
      · cases e
    · cases e
  case carve p i z n w =>
    cases t : Nat.blt 0 w && Nat.ble (Nat.add z n) 64 && Nat.ble (Nat.add z w) 64 &&
      ((p.get i S.slots).slice 0 64 true).v.fitsU (Nat.add z n) && multiple S.slots z [] ((p.get i S.slots).slice 0 64 true).v <;>
      rw [t] at e <;> cases e
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.add_eq, fitsU_iff] at t
    obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩ := t
    have a := Ent.slice_exact (get p i) (show 0 + 64 ≤ 64 by decide)
    have d := multiple_sound h.slots a t5
    have hi := lt_of_le_of_lt a.hi t4.2
    have w0 : (σ i).toNat >>> 0 % 2 ^ 64 = (σ i).toNat := sl_word _
    rw [w0] at d hi
    have rg : ∀ lo, 0 ≤ bits (σ i).toNat lo w false ∧ bits (σ i).toNat lo w false ≤ p2 w - 1 := fun lo => by
      have : ((sl (σ i).toNat lo w : Nat) : Int) < 2 ^ w := by exact_mod_cast sl_lt ..
      rw [bits_u, p2_eq]; omega
    have is : (Ent.cons (.cst 0) 0 z (.cons (.inp i w false 0 (p2 w - 1)) z n .nil)).Is σ (σ i).toNat := by
      refine ⟨by omega, 0, _, rfl, ⟨t2, _, 0, ⟨rfl, t1, fun t _ => rg _⟩, rfl, rfl⟩, ?_⟩
      have d : 2 ^ z ∣ (σ i).toNat := by exact_mod_cast d
      have hi : (σ i).toNat < 2 ^ z * 2 ^ n := by rw [← pow_add]; exact_mod_cast hi
      rw [Nat.shiftRight_eq_div_pow _ z, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hi)]
      simp [Nat.mul_div_cancel' d]
    have k := anchor_key σ i false t3
    have one := Val.one_at (α := Lanes.anchor σ) (k := key i z w false) (k ▸ (rg z).1) (k ▸ (rg z).2)
    have u := (a.sub (Ent.slice_exact is (show 0 + 64 ≤ 64 by decide))).add (one.scale (p2 z))
    rw [sub_self, zero_add, p2_eq z] at u
    have v := u.over (j := z) (l := .const 0) (by rw [Int.mul_emod_right]; exact Val.const_at 0)
    rw [Int.mul_ediv_cancel_left _ (two_pos z).ne', ← p2_eq z] at v
    exact ⟨⟨sat, Path.set_is is h.slots, h.out.cons v.tight⟩, id⟩
  case ext c =>
    split at e
    · rename_i y hy
      cases e
      obtain ⟨a, b⟩ := Ext.run_sound g.lemmas hy h.slots h.out
      exact ⟨⟨sat, a, b⟩, id⟩
    · cases e
  case prune k => cases e; exact ⟨⟨sat, Keep.prune_is h.slots, h.out⟩, id⟩

theorem runCmds_is {G : Given} {F x} (g : G.Holds σ x) : ∀ {cs : List Cmd} {S S' : State}, S.Is G F σ → runCmds G cs S = some S' →
    S'.Is G F σ ∧ (Ok F σ S'.rest → Ok F σ S.rest)
  | [], _, _, h, e => by cases e; exact ⟨h, id⟩
  | c :: r, S, S', h, e => by
    unfold runCmds at e
    split at e
    · rename_i T hT
      obtain ⟨a, b⟩ := Cmd.run_is g h hT
      obtain ⟨c, d⟩ := runCmds_is g a e
      exact ⟨c, b ∘ d⟩
    · cases e

/-- From the statements `rest` on, the assumptions of the function hold and the facts in `Ls` are true. -/
def First (G : Given) (next : Nat) (rest : List Stmt) (slots : Slots) (Ls : List (List Found)) : Prop :=
  ∀ F σ x, G.Holds σ x → Sat F σ next rest → slots.Is σ → Ok F σ rest ∧ ∀ l ∈ Ls, All G.small σ l

theorem First.nil {G next slots} : First G next [] slots [] := fun _ _ _ _ _ _ => ⟨nofun, nofun⟩

theorem First.cons {G cs n r t n' r' t' out Ls} (e : runCmds G cs ⟨n, r, t, []⟩ = some ⟨n', r', t', out⟩)
    (h : First G n' r' t' Ls) : First G n r t (out :: Ls) := fun F σ x g s k => by
  obtain ⟨a, b⟩ := runCmds_is g (F := F) (S := ⟨n, r, t, []⟩) ⟨s, k, nofun⟩ e
  obtain ⟨c, d⟩ := h F σ x g a.sat a.slots
  exact ⟨b c, List.forall_mem_cons.2 ⟨a.out, d⟩⟩

end PQ.Lanes
