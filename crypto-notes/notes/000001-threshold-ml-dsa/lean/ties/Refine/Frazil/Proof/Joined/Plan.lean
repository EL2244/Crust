import Refine.Frazil.Proof.Joined.Plan.Begin
import Refine.Frazil.Proof.Joined.Plan.Levers
import Refine.Frazil.Proof.Joined.Plan.Kits
import Refine.Frazil.Proof.Joined.Plan.Closed
import Refine.Frazil.Proof.Batch
import Refine.SeedEngine.Proof.Plan.Sizes
/-! # The script of a batch returns, and its plan has the parts of the layout -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region)
open Refine.SeedEngine.Batch.Build (word vec snoc Built Extends Has May Call readyOf)
open frazil frazil.batch frazil.tables
open frazil.profile (Profile)
open frazil.items (Order)
open Refine.Frazil.Batch (ofNonces ofKits allLifts slot gamma calls laidOut call tries kitsIn heldAt)
open Refine.Frazil.Tables (vector)
set_option maxRecDepth 8000
variable {p : Profile} {k : Constants} {o : Order} {b : Builder} {n : ℕ} {α β : Type}

/-- The first m of n lists have one item each, and the others none. -/
theorem flat_at {R : ℕ → β → Prop} {g : α → List β} {m : ℕ} : ∀ (n s : ℕ) {l : List α},
    List.Forall₂ (fun i a => (g a).length = (if i < m then 1 else 0) ∧ ∀ x ∈ g a, R i x) (List.range' s n) l →
    (l.flatMap g).length ≤ n ∧ ∀ x ∈ (l.flatMap g).zipIdx s, R x.2 x.1
  | 0, _, _, .nil => by simp
  | n + 1, s, a :: l, .cons h t => by
    obtain ⟨u, v⟩ := flat_at n (s + 1) t
    by_cases c : s < m
    · obtain ⟨y, e⟩ := List.length_eq_one_iff.1 (h.1.trans (if_pos c))
      refine ⟨by simp only [List.flatMap_cons, e, List.length_append, List.length_singleton]; omega, fun x hx => ?_⟩
      rw [List.flatMap_cons, e, List.singleton_append, List.zipIdx_cons] at hx
      exact (List.mem_cons.1 hx).elim (fun q => q ▸ h.2 y (by simp [e])) (v x)
    · have z : (a :: l).flatMap g = [] := by
        refine List.flatMap_eq_nil_iff.2 fun y hy => ?_
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
        have f : List.Forall₂ (fun i a => (g a).length = (if i < m then 1 else 0) ∧ ∀ x ∈ g a, R i x) (List.range' s (n + 1)) (a :: l) :=
          .cons h t
        have := ((List.forall₂_iff_get.1 f).2 i (f.length_eq ▸ hi) hi).1
        simp only [List.get_eq_getElem, List.getElem_range'] at this
        exact List.length_eq_zero_iff.1 (this.trans (if_neg (by omega)))
      simp [z]
/-- The cost of one slot. -/
def slotCost (p : Profile) : ℕ := 5420 * (1536 * (128 / p.slots.val + 1) + 1024) + 32000 * (512 / p.slots.val + 1 + 1024) + 2 ^ 24 + 1
theorem inSlot_most {count s m : ℕ} (hp : Eleven p) (h : count ≤ m) : inSlot p count s ≤ m / p.slots.val + 1 := by
  have := hp.sizes; have := hp.shape
  unfold inSlot
  rw [← Nat.add_div_right m (by omega)]
  exact Nat.div_le_div_right (by omega)
theorem inSlot_pos (hp : Eleven p) {count s : ℕ} (h : s < count) : 0 < inSlot p count s := by
  have := hp.sizes
  exact Nat.div_pos (by omega) (by omega)
theorem slotCost_le (hp : Eleven p) : p.slots.val * slotCost p ≤ 1700000000 := by
  have := hp.sizes; have := hp.shape
  have : 1 ≤ p.slots.val ∧ p.slots.val ≤ 9 := by omega
  unfold slotCost
  generalize p.slots.val = s at *
  obtain ⟨a, b⟩ := this
  interval_cases s <;> norm_num
theorem madeKits_le (ho : Admits p o) : madeKits p o ≤ 512 := by have := ho.1; have := ho.2.1; unfold madeKits; split <;> omega
/-- What slot s has listed. -/
def SlotAt (p : Profile) (k : Constants) (o : Order) (s : ℕ) (x : List Nonces × List Kits) (b : Builder) : Prop :=
  (x.1.length = (if s < o.attempts.val then 1 else 0) ∧ ∀ y ∈ x.1, NoncesAt b.program p (nonceDepth p k o.short) (tries p o s) y) ∧
  x.2.length = (if s < madeKits p o then 1 else 0) ∧ ∀ y ∈ x.2, KitsAt b.program (kitsIn p o s) y
def GammaAt (x : Wire × Public) (c : Program) : Prop :=
  IsWire c.plan x.1.val .Large 128 ∧ IsOp c.plan x.1 .Given ∧ (∃ r, Told c.plan x.2 .Large 128 r) ∧ Wired c.plan x.1 .Large 128 0
/-- The given wires of nonces and of kits. -/
def wiresOf (x : List Nonces × List Kits) : List ℕ := (x.1.flatMap fun y => [y.x.val, y.key.val, y.minus.val]) ++ x.2.map (·.covered.val)

section
variable (E : Engine) (W : Words64) (hk : tables.constants p.row = ok k) (hp : Eleven p) (ho : Admits p o)
include E W hk hp ho
theorem slot_ok {s : ℕ} (hs : s < b.program.plan.terms.slots.val) (h : BSt b n) (hn : n + slotCost p < 2 ^ 31) :
    slot p k o s b ⦃ x b' => BSt b' (n + slotCost p) ∧ Go (wiresOf x) b.program b'.program ∧ SlotAt p k o s x b' ⦄ := by
  have a1 : tries p o s ≤ _ := inSlot_most hp ho.1
  have a2 : kitsIn p o s ≤ _ := inSlot_most hp (madeKits_le ho)
  have e : slotCost p = _ := rfl
  unfold slotCost at e
  conv at e => lhs; change slotCost p
  generalize slotCost p = T at *
  unfold slot
  refine then_spec (call_spec (f := fun _ => Script.turnTo s) (turn_go E W h hs (by omega))) fun _ b1 ⟨s1, g1⟩ => ?_
  refine then_spec (P := fun x d => BSt d (n + 1 + (5420 * (1536 * tries p o s + 1024) + 2 ^ 23)) ∧ Go (wiresOf (x, [])) b1.program d.program ∧
    x.length = (if s < o.attempts.val then 1 else 0) ∧ ∀ y ∈ x, NoncesAt d.program p (nonceDepth p k o.short) (tries p o s) y) ?_
    fun x b2 ⟨s2, g2, x1, x2⟩ => ?_
  · split
    · exact map_spec (nonces_ok E W hk hp (inSlot_pos hp ‹_›) s1 (by omega)) fun y d t => ⟨t.1, t.2.1.mono (by simp [wiresOf]), rfl, by simpa using t.2.2⟩
    · exact .ret ⟨s1.mono (by omega), .refl _, rfl, by simp⟩
  refine then_spec (call_spec (f := fun all => pure (widened p (if 1 < p.slots.val then all else arc p 0 (p.f.val + 1))))
    (P := fun _ c => c = b2.program) (.ret rfl)) fun panel b3 e3 => ?_
  unfold BSt at *
  rw [← e3] at s2 g2 x2
  refine then_spec (P := fun y d => St d.program (n + T) ∧ Go (wiresOf ([], y)) b3.program d.program ∧
    y.length = (if s < madeKits p o then 1 else 0) ∧ ∀ z ∈ y, KitsAt d.program (kitsIn p o s) z) ?_
    fun y b4 ⟨s4, g4, y1, y2⟩ => .ret ⟨s4, ((g1.trans g2).trans g4).mono (by simp [wiresOf]), ⟨x1, fun z hz => g4.goes.nonces (x2 z hz)⟩, y1, y2⟩
  split
  · exact map_spec (kits_ok E W hk s2 (by omega)) fun y d t => ⟨t.1.mono (by omega), t.2.1.mono (by simp [wiresOf]), rfl, by simpa using t.2.2⟩
  · exact .ret ⟨s2.mono (by omega), .refl _, rfl, by simp⟩
omit hk hp ho in
theorem gamma_ok (L : Larger) (y : ℕ) (h : BSt b n) (hn : n + 2000 < 2 ^ 31) :
    gamma p o y b ⦃ x b' => BSt b' (n + 2000) ∧ Go [x.1.val] b.program b'.program ∧ GammaAt x b'.program ⦄ := by
  generalize hT : n + 2000 = T at *
  unfold gamma
  refine call_spec (P := fun x c => St c T ∧ Go [x.1.val] b.program c ∧ GammaAt x c) ?_
  refine then_spec (given_go E W h L.ring (k := 128) (r := 0) (K := 200) (by omega) (by omega) (by omega)) fun w c ⟨s, g, l, i⟩ => ?_
  have v : (Script.vec ([] : List (Wire × Wire))).val = [] := vec_val (by simp)
  obtain ⟨a, -⟩ := form_facts (v := Script.vec []) (x := some w) (q := []) (.inr rfl) (v.symm ▸ .nil) (.some l)
  have r : Build.room .Large 128 ≤ 768 := by decide
  exact map_spec (opens_go E W s a _ 0 (K := 1800) (by simp [price, v, starWires]; omega) (by omega)) fun u c' ⟨s', g', t, _⟩ =>
    ⟨s'.mono (by omega), g.trans g', (g'.live l).2.1, g'.grows.isOp i, ⟨_, t⟩, (g'.live l).2⟩
theorem calls_ok (hs : b.program.plan.terms.slots = p.slots) (h : BSt b 2) : calls p k o b ⦃ L b' => (∃ n, BSt b' n) ∧
    Go (wiresOf (L.nonces.val, L.kits.val) ++ L.gammas.val.map (·.1.val)) b.program b'.program ∧
    (∀ x ∈ L.nonces.val.zipIdx, NoncesAt b'.program p (nonceDepth p k o.short) (tries p o x.2) x.1) ∧
    (∀ x ∈ L.kits.val.zipIdx, KitsAt b'.program (kitsIn p o x.2) x.1) ∧ ∀ x ∈ L.gammas.val, GammaAt x b'.program ⦄ := by
  have c := slotCost_le hp
  have z := hp.sizes; have z' := hp.shape
  have a := ho.1
  have t : ifTwo p o.attempts.val ≤ 128 := by unfold ifTwo; split <;> omega
  unfold calls
  refine then_spec (list_go wiresOf _ (slotCost p) _ (SlotAt p k o) h (by rw [List.length_range]; omega)
    (fun g r => ⟨⟨r.1.1, fun y hy => g.nonces (r.1.2 y hy)⟩, r.2.1, fun y hy => g.kits (r.2.2 y hy)⟩)
    fun s hs' d m g u hm => slot_ok E W hk hp ho (by rw [g.1.fixed.1, hs]; exact List.mem_range.1 hs') u hm) fun slots b1 ⟨s1, g1, r1⟩ => ?_
  rw [List.length_range] at s1
  refine then_spec (list_go (fun x => [x.1.val]) _ 2000 _ (fun _ x d => GammaAt x d.program) s1 (by rw [List.length_range]; omega)
    (fun g r => ⟨g.grows.isWire r.1, g.grows.isOp r.2.1, r.2.2.1.imp fun _ => g.grows.told, g.grows.wired r.2.2.2⟩) fun y _ d m _ u hm => gamma_ok E W
      larger y u hm) fun gammas b2 ⟨s2, g2, r2⟩ => ?_
  rw [List.range_eq_range'] at r1
  obtain ⟨n1, n2⟩ := flat_at (g := (·.1)) _ 0 (r1.imp fun _ _ q => q.1)
  obtain ⟨k1, k2⟩ := flat_at (g := (·.2)) _ 0 (r1.imp fun _ _ q => q.2)
  have gl : gammas.length ≤ 128 := by rw [← r2.length_eq, List.length_range]; exact t
  refine .ret ⟨⟨_, s2⟩, (g1.trans g2).mono ?_, ?_, ?_, ?_⟩
  · show ∀ w ∈ _, w ∈ wiresOf ((vector _).val, (vector _).val) ++ (vector _).val.map _
    rw [vector_val (by omega), vector_val (by omega), vector_val (by omega)]
    intro w hw
    simp only [wiresOf, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton] at hw ⊢
    rcases hw with ⟨x, hx, ⟨y, hy, m⟩ | ⟨y, hy, m⟩⟩ | ⟨x, hx, m⟩
    exacts [.inl (.inl ⟨y, ⟨x, hx, hy⟩, m⟩), .inl (.inr ⟨y, ⟨x, hx, hy⟩, m⟩), .inr ⟨x, hx, m.symm⟩]
  · show ∀ x ∈ (vector _).val.zipIdx, _
    rw [vector_val (by omega)]; exact fun x hx => g2.goes.nonces (n2 x hx)
  · show ∀ x ∈ (vector _).val.zipIdx, _
    rw [vector_val (by omega)]; exact fun x hx => g2.goes.kits (k2 x hx)
  · show ∀ x ∈ (vector _).val, _
    rw [vector_val (by omega)]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact (List.forall₂_iff_get.1 r2).2 i (r2.length_eq ▸ hi) hi
end

theorem given_of {G : Plan} {w : Wire} {ring c} (a : IsWire G w.val ring c) (e : IsOp G w .Given) : Batch.Given G w ring c :=
  ⟨_, List.getElem?_eq_getElem a.1, by simpa [node, a.1] using And.intro a.2.1 (And.intro e.2 a.2.2)⟩
theorem lifted_of {c : Program} {G : Plan} (K : Build.Keeps c G) (F : FlowOk G) {count r l} (hr : 1 ≤ r) (h : Lft c count r l) : Lifted G count r l :=
  let ⟨m, a, s, d, e⟩ := h
  ⟨m, source_of K F a s, fun u hu => ((grows_of_keeps K).told (d u hu)).mono hr, fun u hu => (grows_of_keeps K).told (e u hu)⟩
theorem sval {n : ℕ} (h : n < 2 ^ 32) : (Script.set n).val = n := Nat.mod_eq_of_lt h
theorem zip_of {l : List α} {x} (h : x ∈ l) : ∃ i, (x, i) ∈ l.zipIdx := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨i, List.mem_zipIdx_iff_getElem?.2 (by simp [hi])⟩

variable [X : Ext]
theorem laysGuarded (E : Engine) : LaysGuarded := by
  intro W p t o without hp
  obtain ⟨k, hk, -⟩ := spec_imp_exists (Tables.Proof.laws_holds p.row)
  obtain ⟨e, shaped⟩ := Batch.layoutsOn_holds W p k t o without hp hp.loosely hk
  by_cases a : Serves t p ∧ Admits p o
  swap
  · rw [e, if_neg a]; exact .ret fun _ _ r => by cases r
  obtain ⟨ht, ho⟩ := a
  suffices h : Batch.laidOn p k o t ⦃ r => ∀ L G, r = .Ok (L, G) → Batch.Shaped p o L → (G.terms = t ∧ RunOk G ∧ FlowOk G ∧ Lays p o L G) ∧
      G.seals.map (fun S => (S.guards.val, S.lean)) = if Guarded p then some (guardsOf p 0, false) else none ⦄ by
    rw [if_pos ⟨ht, ho⟩] at e
    obtain ⟨r, er, hr⟩ := spec_imp_exists h
    exact of_eq (e.trans er) fun L G q => hr L G q (shaped L G (q ▸ e.trans er))
  have z := hp.sizes; have z' := hp.shape; have rb := Proof.ringBits_le p
  have v {α : Type} : (vec ([] : List α)).val = [] := vec_val (by simp)
  have bits : 1 ≤ (if 0 < madeKits p o then 22 else ringBits p 0) ∧ (if 0 < madeKits p o then 22 else ringBits p 0) ≤ 41 := by split <;> omega
  simp only [Batch.laidOn, if_neg hp.flat, if_pos hp.all, pure_bind]
  refine begun_spec E W (hp.valid ht) (hp.one_slot ht) bits fun c hc s => ?_
  obtain ⟨pc, w, -⟩ := begun_plan hc
  have o0 : Only (fun _ => False) c.plan := fun u hu => by rw [pc] at hu; simp [Build.new, v] at hu
  refine spec_bind (calls_ok E W hk hp ho (b := ⟨c, _, _, _⟩) (by show c.plan.terms.slots = _; rw [pc]; exact ht.2.2) s)
    fun ⟨L, d⟩ ⟨⟨m, s'⟩, go, ln, lk, lg⟩ => ?_
  have g' := go.goes
  obtain ⟨j, -, built⟩ := s'.built
  obtain ⟨f1, f2⟩ := E.closes W _ j built
  refine spec_bind (of_eq (Q := fun c => c = _) f1 rfl) ?_
  rintro _ rfl
  cases hG : Build.finish d.program with
  | none => exact .ret fun _ _ r => by cases r
  | some G =>
    refine .ret fun _ _ r sh => ?_
    cases r
    obtain ⟨R, F, B, K, -⟩ := f2 G hG
    have Gr := grows_of_keeps K
    have tm : G.terms = t := K.fixed.1.trans (g'.1.fixed.1.trans (by rw [pc]; rfl))
    have pa := K.fixed.2.1.trans (g'.1.fixed.2.trans (congrArg (·.parties) pc))
    have sl := K.seals.trans (Build.seals_of_kind g'.2.2.1)
    rw [pc] at sl
    have cb : checkBits G = if 0 < madeKits p o then 22 else ringBits p 0 := by
      have one : ∃ u m k r, Told G u (.Z m) k r := by
        by_cases c0 : 0 < o.attempts.val
        · obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (l := L.nonces.val) (by rw [sh.slots.1]; omega)
          obtain ⟨i, hi⟩ := zip_of hx
          obtain ⟨r, q⟩ := (ln _ hi).shown
          exact ⟨_, _, _, r, Gr.told q⟩
        · have : 0 < madeKits p o := by
            have a := ho.2.2.2.1; have b := ho.2.2.2.2
            unfold madeKits; split <;> simp_all
          obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (l := L.kits.val) (by rw [sh.slots.2.1]; omega)
          obtain ⟨i, hi⟩ := zip_of hx
          obtain ⟨r, q⟩ := (lk _ hi).shown
          exact ⟨_, _, _, r, Gr.told q⟩
      obtain ⟨u, m', k', r, q⟩ := one
      rw [checkBits_eq s' hG R B (g'.2.1.trans w) q, wval (by omega)]
    have held : ∀ n, Batch.held G n = heldAt p o n := fun n => by simp [Batch.held, heldAt, cb, pa, Build.new]
    have ln' : ∀ x ∈ L.nonces.val.zipIdx, (node G x.1.x.val).ready.val = nonceDepth p k o.short := fun x hx => (Gr.wired (ln x hx).both.1).2
    have lifts : ∀ l ∈ allLifts L, ∃ count r, Lifted G count r l := fun l hl => by
      rcases List.mem_append.1 hl with hl | hl <;> obtain ⟨x, hx, hl⟩ := List.mem_flatMap.1 hl <;> obtain ⟨i, hi⟩ := zip_of hx
      · have q := (ln _ hi).lifts
        rcases List.mem_append.1 hl with hl | hl
        exacts [⟨_, _, lifted_of K F q.1 (q.2 0 (by omega) l hl)⟩, ⟨_, _, lifted_of K F q.1 (q.2 1 (by omega) l hl)⟩]
      · obtain ⟨r, q1, -, q⟩ := (lk _ hi).covered.2
        exact ⟨_, _, lifted_of K F q1 (q l hl)⟩
    refine ⟨⟨tm, R, F, ⟨sh, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun l hl => ?_, fun l hl a ha u hu => ?_, fun l hl l' hl' => ?_,
      fun n => spec_mono (Refine.SeedEngine.Batch.Proof.held_spec G n R.plain) fun _ q => q.trans (held _)⟩, ⟨tm ▸ ht, ho, ?_, by rw [pa]; rfl⟩, held,
      fun x hx => ?_, fun x hx => ?_, ⟨B, Option.map_eq_none_iff.1 (K.link.trans (if_pos s'.bare.2))⟩, fun x hx => ?_, fun u hu op => ?_, fun x hx a ha => ?_, ?_⟩, ?_⟩
    rotate_right 3
    · obtain ⟨q1, q2⟩ := (ln x hx).added a ha
      refine ⟨fun e he => (ln' x hx).symm ▸ Gr.told (q1 e he), fun u hu => ?_⟩
      obtain ⟨y1, y2, y3⟩ := q2 u hu
      obtain ⟨-, r, i, e1, -, e2⟩ := Gr.sourced y2
      exact ⟨Gr.isWire y1.2.1, K.fixed.2.2 ▸ y1.1.1, ⟨r, i, .inl e1, e2⟩, fun j hj ne => by
        rw [Knows, (Gr.node _ y1.1.1).2.1]; exact y3 j (K.fixed.1 ▸ hj) ne⟩
    · have := congrArg (Option.map Prod.snd) sl
      rw [Option.map_map] at this
      refine this.trans ?_
      split <;> rfl
    · have := congrArg (Option.map fun x => (x.1.val, x.2)) sl
      rw [Option.map_map] at this
      refine this.trans ?_
      split
      · rename_i c
        have e : guardsOf p (arc p 0 (p.f.val + 1)) = guardsOf p 0 := by simp only [guardsOf, widened, if_pos c]
        have l : guardsOf p 0 < 2 ^ 32 := by
          unfold guardsOf namedSet widened
          rw [if_pos c]
          split
          · split
            · rename_i S _; exact S.hBounds
            · norm_num
          · exact everyone_le hp
        simp only [Option.map_some, e, sval l]
      · rfl
    · have q := ln x hx
      exact ⟨given_of (Gr.wired q.both.1).1 (Gr.isOp q.both.2.1), given_of (Gr.isWire q.key.1) (Gr.isOp q.key.2),
        given_of (Gr.isWire q.minus.1) (Gr.isOp q.minus.2)⟩
    · obtain ⟨r, -, q, -⟩ := (lk x hx).covered.2
      exact given_of (Gr.wired q).1 (Gr.isOp (lk x hx).covered.1)
    · exact given_of (Gr.isWire (lg x hx).1) (Gr.isOp (lg x hx).2.1)
    · obtain ⟨_, _, m, ⟨a, -, -, r, i, op⟩, sq, kp⟩ := lifts l hl
      refine ⟨⟨_, List.getElem?_eq_getElem a.1, ?_⟩, fun u hu => (List.mem_append.1 hu).elim (fun q => (sq u (by simpa using q)).1.1)
        fun q => (kp u (by simpa using q)).1.1⟩
      rw [node, getElem!_pos G.nodes.val l.drawn.val a.1] at op
      simp [op]
    · obtain ⟨i, hi⟩ := zip_of hl
      exact (Gr.told (((ln _ hi).added a ha).1 u hu)).1.1
    · obtain ⟨i, hi⟩ := zip_of hl
      obtain ⟨j, hj⟩ := zip_of hl'
      exact UScalar.eq_of_val_eq ((ln' _ hi).trans (ln' _ hj).symm)
    · rw [preparers, pa]
      exact sval ((Proof.everyone_lt p).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    · have q := ln x hx
      obtain ⟨r, t⟩ := q.shown
      exact ⟨read_lt R (Gr.read q.both.2.2), fun a ha l hl => (ln' x hx).symm ▸ lifted_of K F q.lifts.1 (q.lifts.2 a ha l hl), (Gr.told t).last R⟩
    · have q := lk x hx
      obtain ⟨r, r1, r2, r3⟩ := q.covered.2
      obtain ⟨r', t⟩ := q.shown
      exact ⟨fun l hl => (Gr.wired r2).2.symm ▸ lifted_of K F r1 (r3 l hl), (Gr.told t).last R,
        fun w hw => let ⟨⟨_, a⟩, b, c⟩ := q.verdicts w hw; output_of K F R a b c⟩
    · obtain ⟨r, t⟩ := (lg x hx).2.2.1
      exact (Gr.told t).last R
    · obtain ⟨a, m⟩ := only_finish s' hG K (go.frame _ o0) u hu op
      refine ⟨a, ?_⟩
      simp only [wiresOf, false_or, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with (⟨x, hx, m⟩ | ⟨x, hx, m⟩) | ⟨x, hx, m⟩
      · obtain ⟨i, hi⟩ := zip_of hx
        rcases m with m | m | m
        exacts [.inl ⟨x, hx, .inl m⟩, .inl ⟨x, hx, .inr ⟨.inl m, m ▸ (Gr.wired (ln _ hi).early.1).2⟩⟩,
          .inl ⟨x, hx, .inr ⟨.inr m, m ▸ (Gr.wired (ln _ hi).early.2).2⟩⟩]
      · exact .inr (.inl ⟨x, hx, m.symm⟩)
      · exact .inr (.inr ⟨x, hx, m.symm, m ▸ (Gr.wired (lg x hx).2.2.2).2⟩)
theorem laysOut (E : Engine) : LaysOut := fun W p t o v a => spec_mono (laysGuarded E W p t o v a) fun _ e L G r => (e L G r).1

end Refine.Frazil.Joined
