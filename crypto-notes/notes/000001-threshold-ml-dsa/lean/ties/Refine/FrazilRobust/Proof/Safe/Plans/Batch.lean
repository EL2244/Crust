import Refine.FrazilRobust.Proof.Safe.Plans.Parts
import Refine.FrazilRobust.Proof.Safe.Plans.Start
import Refine.SeedEngineFirm.Statement.Mirror
/-! # The engine takes the program of a batch -/
noncomputable section
namespace Refine.RobustPlans
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region Line)
open Refine.SeedEngine.Batch.Build (word vec snoc most card)
open Refine.SeedEngineFirm (span)
open Refine.SeedEngineFirm.Builder (Built May Call)
open Refine.Frazil (Script.source Script.given Script.low Script.keep Script.keepUnder Script.opens Script.output Script.readyAt Script.word Script.vec
  Script.linear)
open frazil.batch (Builder Lift Kits)
open Refine.Frazil.Batch (Builds call gates fair newLift newLifts under digitForms Bare)
open Refine.Frazil.Tables (vector slice close)
open Refine.Frazil.Joined (depth SteadyTo FormRel FormUpto Upto Form.Small Form.Named Lively digitsOf)
set_option maxRecDepth 8000
open frazil.profile (Profile)
open frazil.tables (Constants)
open frazil_robust.batch (Layout)
open Refine.FrazilRobust (slotCalls laidOut inSlotOf crew setOf IsSource Robust liftsOf)
open Refine.FrazilRobust.Proof (BatchPlan OnPlan InBy Sprung AllReplies)
open Refine.Frazil.Tables.Proof (Sim)
variable {p : Profile} {κ : Constants} {b b' b'' : Builder} {n a w : ℕ} {α β : Type} {s : frazil_robust.items.Source}

theorem sim_spec {x : Result α} {y : Result β} {R : α → β → Prop} (h : Sim x y R) (f : α → β) (hf : ∀ a b, R a b → f a = b) {Q : β → Prop} (q : y ⦃ Q ⦄) :
    x ⦃ a => Q (f a) ∧ ∃ b, R a b ⦄ := by
  obtain ⟨r, e, t⟩ := spec_imp_exists q
  obtain ⟨a, u, v⟩ := Frazil.Tables.Proof.bind_inv (x := x) ((h.mono hf).eq.trans e)
  obtain rfl : f a = r := by simpa using v
  exact of_eq u ⟨t, h.of_ok (P := fun a => ∃ b, R a b) (fun _ b r => ⟨b, r⟩) u⟩
theorem inSlot_sum {κ c : ℕ} (h : 0 < κ ∧ κ < 12) (hc : c < 513) : ((List.range κ).map (inSlotOf c κ)).sum = c :=
  (by decide +kernel : ∀ κ < 12, ∀ c < 513, 0 < κ → ((List.range κ).map fun s => (c + κ - 1 - s) / κ).sum = c) κ h.2 c hc h.1
theorem inSlot_pos {κ c k : ℕ} (h : k < κ) (hc : k < c) : 0 < inSlotOf c κ k := Nat.div_pos (by omega) (by omega)
theorem inSlot_le {κ c k : ℕ} (h : k < κ) : inSlotOf c κ k ≤ c := (Nat.div_le_div_right (Nat.sub_le ..)).trans (Build.Code.Rows.upto_le (by omega))
/-- b' goes on from b in any slot. -/
structure Far (a w : ℕ) (b b' : Builder) : Prop where
  grows : Grows b.program.plan b'.program.plan
  same : shell b'.program = shell b.program ∧ b'.all = b.all
  lines : b.program.plan.lines.val ≠ [] → b'.program.plan.lines.val ≠ []
  loads : bitsOf b'.program.plan.steps.val ≤ bitsOf b.program.plan.steps.val + a ∧ wideOf b'.program.plan.steps.val ≤ wideOf b.program.plan.steps.val + w
theorem CGo.far {J} (g : CGo J a w b b') : Far a w b b' := ⟨g.1.grows, ⟨g.1.same.1, g.2⟩, g.1.lines, g.1.loads⟩
theorem Far.trans {a' w'} (x : Far a w b b') (y : Far a' w' b' b'') : Far (a + a') (w + w') b b'' :=
  ⟨x.grows.trans y.grows, ⟨y.same.1.trans x.same.1, y.same.2.trans x.same.2⟩, fun h => y.lines (x.lines h), by have := x.loads; have := y.loads; omega⟩
theorem Far.le {a' w'} (x : Far a w b b') (ha : a ≤ a') (hw : w ≤ w') : Far a' w' b b' := ⟨x.grows, x.same, x.lines, by have := x.loads; omega⟩
/-- The lifts of the nonces of a slot, for c attempts. -/
def NonceAt (P : Plan) (c : ℕ) (x : Array (alloc.vec.Vec Lift) 2#usize) : Prop :=
  (x.val[0]!).val ≠ [] ∧ ∀ a < 2, ∀ l ∈ (x.val[a]!).val, ∃ r, Lft P (Frazil.places a * c) r l
/-- What slot k has listed. -/
def SlotAt (s : frazil_robust.items.Source) (P : Plan) (k : ℕ) (x : List (Array (alloc.vec.Vec Lift) 2#usize) × List Kits) : Prop :=
  (x.1.length = (if k < s.order.attempts.val then 1 else 0) ∧ ∀ y ∈ x.1, NonceAt P (inSlotOf s.order.attempts.val s.slots.val k) y) ∧
  x.2.length = (if k < s.order.kits.val then 1 else 0) ∧ ∀ y ∈ x.2, KitAt P (inSlotOf s.order.kits.val s.slots.val k) y
theorem Grows.slotAt {P P' k x} (g : Grows P P') (h : SlotAt s P k x) : SlotAt s P' k x :=
  ⟨⟨h.1.1, fun y m => ⟨(h.1.2 y m).1, fun a ha l hl => ((h.1.2 y m).2 a ha l hl).imp fun _ => g.lft⟩⟩, h.2.1, fun y m => g.kit (h.2.2 y m)⟩
/-- The first m of n lists have one item each, and the others none. -/
theorem flat_at {R : ℕ → β → Prop} {g : α → List β} {m : ℕ} : ∀ (n s : ℕ) {l : List α},
    List.Forall₂ (fun i a => (g a).length = (if i < m then 1 else 0) ∧ ∀ x ∈ g a, R i x) (List.range' s n) l →
    ((l.flatMap g).length ≤ n ∧ (0 < n → s < m → l.flatMap g ≠ [])) ∧ ∀ x ∈ (l.flatMap g).zipIdx s, R x.2 x.1
  | 0, _, _, .nil => by simp
  | n + 1, s, a :: l, .cons h t => by
    obtain ⟨u, v⟩ := flat_at n (s + 1) t
    by_cases c : s < m
    · obtain ⟨y, e⟩ := List.length_eq_one_iff.1 (h.1.trans (if_pos c))
      refine ⟨⟨by simp only [List.flatMap_cons, e, List.length_append, List.length_singleton]; omega, by simp [e]⟩, fun x hx => ?_⟩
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
      simp [z, c]

theorem slotCalls_eq (V k : ℕ) : slotCalls p s V k =
    (fun c => (fun x => ((), { c with program := x })) <$> Program.turn_to c.program (word k) : Builds Unit) >>= fun _ =>
    (if k < s.order.attempts.val then ([·]) <$> (fun c => Builder.lifted c p s.order.short (word (inSlotOf s.order.attempts.val s.slots.val k)) : Builds _)
      else pure []) >>= fun a =>
    (if k < s.order.kits.val then ([·]) <$> (fun c => Builder.kits c p (word (inSlotOf s.order.kits.val s.slots.val k)) (Build.set V) : Builds _)
      else pure []) >>= fun b => pure (a, b) := by
  simp only [slotCalls]; split_ifs <;> rfl

variable (E : Engine) (W : Words64) (hk : frazil.tables.constants p.row = ok κ)
include E W hk
theorem part_run (short : Bool) (a k : Usize) (ha : a.val < 2) (k0 : 0 < k.val) (h : CSt b n) {K} (e : 1500 * (k.val + 1024) = K) (hn : n + K < 2 ^ 31) :
    Builder.part b p short a k 0#usize ⦃ x => CSt x.2 (n + K) ∧ AGo (101 * (k.val + 8)) ((5 + a.val) * k.val) b x.2 ∧
      (∀ l ∈ x.1.1.val, ∃ r, Lft x.2.program.plan k.val r l) ∧ x.2.program.plan.lines.val ≠ [] ∧ x.1.1.val ≠ [] ⦄ := by
  subst e
  refine spec_mono (sim_spec (Frazil.Batch.part_sim (o := ⟨0#usize, 0#usize, 0#usize, short, 0#usize⟩) hk b a k ha)
    (fun x => ((x.1.1.val, x.1.2.val), x.2)) (by rintro _ ⟨⟨_, _⟩, _⟩ ⟨rfl, rfl, rfl, -⟩; rfl) (part_go E W k0 rfl hk ha h hn)) ?_
  rintro x ⟨⟨s1, g1, r1, ln⟩, _, e1, -, -, l1⟩
  exact ⟨s1, g1, fun l m => ⟨_, r1 l m⟩, ln, List.ne_nil_of_length_pos (by rw [e1, l1]; omega)⟩
theorem lifted_go (short : Bool) {c K : ℕ} (c0 : 0 < c ∧ c ≤ 128) (h : CSt b n) (e : 4224000 * c + 3072000 = K) (hn : n + K < 2 ^ 31) :
    Builder.lifted b p short (word c) ⦃ x b' => CSt b' (n + K) ∧ AGo (284416 * c + 1616) (15616 * c) b b' ∧
      b'.program.plan.lines.val ≠ [] ∧ NonceAt b'.program.plan c x ⦄ := by
  have v : (word c).val = c := wval (by omega)
  unfold Builder.lifted
  refine spec_bind (Frazil.Proof.places_spec 0#usize (by simp)) fun x hx => spec_bind (Usize.mul_spec (x := x) (y := word c) (by
    rw [show x.val = 1280 from hx, v]; scalar_tac)) fun la hla => ?_
  rw [show x.val = 1280 from hx, v] at hla
  refine spec_bind (part_run E W hk short 0#usize la (by simp) (by omega) h (K := 1920000 * c + 1536000) (by omega) (by omega)) ?_
  rintro ⟨⟨first, _⟩, b1⟩ ⟨s1, g1, r1, -, l1⟩
  refine spec_bind (Frazil.Proof.places_spec 1#usize (by simp)) fun y hy => spec_bind (Usize.mul_spec (x := y) (y := word c) (by
    rw [show y.val = 1536 from hy, v]; scalar_tac)) fun lb hlb => ?_
  rw [show y.val = 1536 from hy, v] at hlb
  refine spec_bind (part_run E W hk short 1#usize lb (by simp) (by omega) s1 (K := 2304000 * c + 1536000) (by omega) (by omega)) ?_
  rintro ⟨⟨second, _⟩, b2⟩ ⟨s2, g2, r2, ln, -⟩
  refine .ret ⟨s2.mono (by omega), (g1.trans g2).le (by omega) (by simp; omega), ln, by simpa [Array.make] using l1, fun a ha l hl => ?_⟩
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · exact (show la.val = Frazil.places 0 * c from hla) ▸ (r1 l (by simpa [Array.make] using hl)).imp fun _ => g2.1.grows.lft
  · exact (show lb.val = Frazil.places 1 * c from hlb) ▸ r2 l (by simpa [Array.make] using hl)
variable (row : ¬ Frazil.Fixed p) (ho : s.order.attempts.val ≤ 128 ∧ s.order.kits.val ≤ 512) {V : ℕ}
include row ho
theorem slot_go {k c l K : ℕ} (hs : k < s.slots.val ∧ k < b.program.plan.terms.slots.val) (h : CSt b n) (hV : Sends b.program (Build.set V) False)
    (hc : inSlotOf s.order.attempts.val s.slots.val k = c) (hl : inSlotOf s.order.kits.val s.slots.val k = l)
    (e : 4224000 * c + 28100 * l + 31846401 = K) (hn : n + K < 2 ^ 31) : slotCalls p s V k b ⦃ x b' => CSt b' (n + K) ∧
      Far (284416 * c + 1000 * l + 9616) (15616 * c + 44 * l) b b' ∧
      SlotAt s b'.program.plan k x ∧ (k < s.order.attempts.val ∨ k < s.order.kits.val → b'.program.plan.lines.val ≠ []) ⦄ := by
  have c1 : c ≤ _ := hc ▸ inSlot_le hs.1
  have l1 : l ≤ _ := hl ▸ inSlot_le hs.1
  rw [slotCalls_eq, hc, hl]
  refine then_spec (P := fun _ d => CSt d (n + 1) ∧ Far 0 0 b d) ?_ fun _ b1 ⟨s1, g1⟩ => ?_
  · rw [map_eq_pure_bind]
    refine spec_bind (turn_go E W h.1 hs.2 (by omega)) ?_
    rintro _ ⟨u, rfl⟩
    exact .ret ⟨⟨u, h.2⟩, .refl _, ⟨rfl, rfl⟩, id, le_rfl, le_rfl⟩
  obtain ⟨K1, e1⟩ : ∃ K1, 4224000 * c + 3072000 = K1 := ⟨_, rfl⟩
  refine then_spec (P := fun x d => CSt d (n + 1 + K1) ∧ Far (284416 * c + 1616) (15616 * c) b1 d ∧
    (x.length = (if k < s.order.attempts.val then 1 else 0) ∧ ∀ y ∈ x, NonceAt d.program.plan c y) ∧
    (k < s.order.attempts.val → d.program.plan.lines.val ≠ [])) ?_ fun x b2 ⟨s2, g2, x1, x2⟩ => ?_
  · split
    · exact map_spec (lifted_go E W hk _ ⟨hc ▸ inSlot_pos hs.1 ‹_›, by omega⟩ s1 e1 (by omega)) fun u _ t =>
        ⟨t.1, t.2.1.far, ⟨rfl, List.forall_mem_singleton.2 t.2.2.2⟩, fun _ => t.2.2.1⟩
    · exact .ret ⟨s1.mono (by omega), ⟨.refl _, ⟨rfl, rfl⟩, id, Nat.le_add_right .., Nat.le_add_right ..⟩, ⟨rfl, by simp⟩, fun q => absurd q ‹_›⟩
  refine then_spec (P := fun y d => CSt d (n + K) ∧ Far (1000 * (l + 8)) (44 * l) b2 d ∧
    (y.length = (if k < s.order.kits.val then 1 else 0) ∧ ∀ z ∈ y, KitAt d.program.plan l z) ∧
    (k < s.order.kits.val → d.program.plan.lines.val ≠ [])) ?_ fun y b3 ⟨s3, g3, y1, y2⟩ => .ret ⟨s3, ((g1.trans g2).trans g3).le (by omega) (by omega),
      ⟨⟨x1.1, fun y m => hc ▸ ⟨(x1.2 y m).1, fun a ha l hl => ((x1.2 y m).2 a ha l hl).imp fun _ => g3.grows.lft⟩⟩, y1.1, hl ▸ y1.2⟩,
      fun q => q.elim (fun q => g3.lines (x2 q)) y2⟩
  split
  · have v : (word l).val = l := wval (by omega)
    have q := kits_go E W (k := l) (hl ▸ inSlot_pos hs.1 ‹_›) rfl hk s2 (panel := (Build.set V).val) (by rw [set_self]; exact hV.same (g1.trans g2).same.1) (by omega)
    conv at q => lhs; rw [← v]
    exact map_spec (spec_mono (sim_spec (Frazil.Batch.kits_sim hk row b2 s2.2 (word l) (Build.set V)) id (fun _ _ r => r.1) q) fun ⟨_, _⟩ t => t.1)
      fun u _ t => ⟨t.1.mono (by omega), t.2.1.far, ⟨rfl, List.forall_mem_singleton.2 t.2.2.2⟩, fun _ => t.2.2.1⟩
  · exact .ret ⟨s2.mono (by omega), ⟨.refl _, ⟨rfl, rfl⟩, id, Nat.le_add_right .., Nat.le_add_right ..⟩, ⟨rfl, by simp⟩, fun q => absurd q ‹_›⟩
theorem slots_go : ∀ (ks : List ℕ) {b : Builder} {n c l K : ℕ}, (∀ k ∈ ks, k < s.slots.val ∧ k < b.program.plan.terms.slots.val) → CSt b n →
    Sends b.program (Build.set V) False → (ks.map (inSlotOf s.order.attempts.val s.slots.val)).sum = c → (ks.map (inSlotOf s.order.kits.val s.slots.val)).sum = l →
    4224000 * c + 28100 * l + 31846401 * ks.length = K → n + K < 2 ^ 31 → ks.mapM (slotCalls p s V) b ⦃ x b' => CSt b' (n + K) ∧
      Far (284416 * c + 1000 * l + 9616 * ks.length) (15616 * c + 44 * l) b b' ∧ List.Forall₂ (SlotAt s b'.program.plan) ks x ∧
      ((∃ k ∈ ks, k < s.order.attempts.val ∨ k < s.order.kits.val) → b'.program.plan.lines.val ≠ []) ⦄
  | [], _, _, _, _, _, _, h, _, _, _, _, _ => .ret ⟨h.mono (Nat.le_add_right ..), ⟨.refl _, ⟨rfl, rfl⟩, id, Nat.le_add_right .., Nat.le_add_right ..⟩, .nil, by simp⟩
  | k :: ks, b, n, c, l, K, hs, h, hV, hc, hl, e, hn => by
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hc hl e ⊢
    rw [List.mapM_cons]
    refine then_spec (slot_go E W hk row ho (hs k (by simp)) h hV rfl rfl rfl (by omega)) fun x b1 ⟨s1, g1, r1, l1⟩ => ?_
    refine then_spec (slots_go ks (fun j m => terms_eq g1.same.1 ▸ hs j (by simp [m])) s1 (hV.same g1.same.1) rfl rfl rfl (by omega)) fun y b2 ⟨s2, g2, r2, l2⟩ =>
      .ret ⟨s2.mono (by omega), (g1.trans g2).le (by omega) (by omega), .cons (g2.grows.slotAt r1) r2, fun ⟨j, m, q⟩ => ?_⟩
    exact (List.mem_cons.1 m).elim (fun e => g2.lines (l1 (e ▸ q))) fun m => l2 ⟨j, m, q⟩

end Refine.RobustPlans
