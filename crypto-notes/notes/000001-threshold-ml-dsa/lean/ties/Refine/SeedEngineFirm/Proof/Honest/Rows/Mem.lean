import Refine.SeedEngineFirm.Statement.HonestRows
import Refine.SeedEngineFirm.Proof.Safe.Grow
import Refine.SeedEngineFirm.Proof.Mirror.Form
/-! # Honest runs: each point is a function of the last memory -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of IsRing)
variable {aes : Cipher} {k : keys.Keys} {names : List Bytes} {P : Plan} {m m' : Mem} {S S' : ℕ → Prop}

/-- The places of the levels and of Open of a test. -/
def wholeIn (t : program.firm.Test) : List ℕ := nats t.levels.val ++ t.lasts.val.map (·.place.val)
/-- Kept wires, replies and places of checks serve once. -/
structure Single (P : Plan) : Prop where
  kept : ∀ p < P.steps.val.length, ∀ q < P.steps.val.length, ∀ o ∈ (step P p).out, (step P q).out = some o → p = q
  replies : ∀ p < P.steps.val.length, ∀ q < P.steps.val.length, ∀ u ∈ (step P p).public, (step P q).public = some u → p = q
  given : ∀ p < P.steps.val.length, ∀ u ∈ (step P p).public, (shown P u.val).given = false
  checks : ∀ z z', IsRing P z → IsRing P z' → ∀ p ∈ wholeIn (testAt P z.1 z.2), p ∈ wholeIn (testAt P z'.1 z'.2) → z = z'
/-- All points and public vectors of m stand in m'. -/
def Le (P : Plan) (m m' : Mem) : Prop := (∀ w < P.nodes.val.length, (m.points w).There → m'.points w = m.points w) ∧
  ∀ u < P.publics.val.length, (m.publics u).There → m'.publics u = m.publics u
theorem Le.refl : Le P m m := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
theorem Le.trans {a b c : Mem} (h : Le P a b) (h' : Le P b c) : Le P a c :=
  ⟨fun w hw t => (h'.1 w hw (h.1 w hw t ▸ t)).trans (h.1 w hw t), fun w hw t => (h'.2 w hw (h.2 w hw t ▸ t)).trans (h.2 w hw t)⟩
theorem Le.point (h : Le P m m') {w} (hw : w < P.nodes.val.length) (t : (m.points w).There) : (m'.points w).There := h.1 w hw t ▸ t
theorem Le.shown (h : Le P m m') {u} (hu : u < P.publics.val.length) (t : (m.publics u).There) : (m'.publics u).There := h.2 u hu t ▸ t
/-- All that a sum of bits reads is there. -/
def Fed (n : Node) (m : Mem) : Prop := (∀ a ∈ operands n.op, (m.points a).There) ∧ ∀ p ∈ coefficients n.op, (m.publics p).There
/-- The points of a drawn wire. -/
def drawnAt (aes : Cipher) (k : keys.Keys) (names : List Bytes) (P : Plan) (w r a : ℕ) : Vec :=
  total aes k names[(region P r).«name».1.val]! (region P r) (node P w) a (heldBits P w) id (phis P.terms (region P r).slot.val k.me.val)
theorem allDrawn_eq {w r a} (e : (node P w).op = .Drawn r a) : (allDrawn aes P k names).points w = drawnAt aes k names P w r.val a.val := by
  simp [allDrawn, drawnOn, e, drawnAt]
/-- Points are those of their streams, masks plus replies, or sums, after the replies to the places in S. -/
structure Func (aes : Cipher) (k : keys.Keys) (names : List Bytes) (P : Plan) (m : Mem) (S : ℕ → Prop) : Prop where
  drawn : ∀ w < P.nodes.val.length, ∀ r a, (node P w).op = .Drawn r a → (m.points w).There → m.points w = drawnAt aes k names P w r.val a.val
  kept : ∀ p < P.steps.val.length, ∀ a ∈ (step P p).mask, ∀ o ∈ (step P p).out, ∀ u ∈ (step P p).public, (m.points o.val).There →
    S p ∧ (m.points a.val).There ∧ m.points o.val = (m.points a.val).add (m.publics u.val)
  sums : ∀ w < P.nodes.val.length, Local (node P w).op → (m.points w).There → Fed (node P w) m ∧ m.points w = linear (node P w) m.points m.publics
  replies : ∀ p < P.steps.val.length, ∀ u ∈ (step P p).public, (m.publics u.val).There ↔ S p
  others : ∀ u < P.publics.val.length, (m.publics u).There → (shown P u).given = false → ∃ p < P.steps.val.length, ∃ v ∈ (step P p).public, v.val = u

theorem linear_congr {n : Node} {x x' u u' : ℕ → Vec} (h : ∀ a ∈ operands n.op, x' a = x a) (h' : ∀ p ∈ coefficients n.op, u' p = u p) :
    linear n x' u' = linear n x u := by
  unfold linear
  generalize n.op = op at *
  cases op with
  | Xor a b => dsimp only; rw [h a.val (by simp [operands]), h b.val (by simp [operands])]
  | Not a | Low a => dsimp only; rw [h a.val (by simp [operands])]
  | And a p | Flip a p => dsimp only; rw [h a.val (by simp [operands]), h' p.val (by simp [coefficients])]
  | Sum l one => exact List.foldl_ext _ _ _ fun s a ha => by rw [h a.val (List.mem_map_of_mem ha)]
  | Concat l => exact congrArg _ (List.flatMap_congr fun a ha => by rw [h a.1.val (List.mem_map_of_mem (f := (·.1.val)) ha)])
  | Pick l p =>
    dsimp only
    rw [h' p.val (by simp [coefficients]), List.flatMap_congr fun a ha => by rw [h a.val (List.mem_map_of_mem ha)]]
  | _ => rfl
theorem coefficient_lt {w} (N : NodeOk P w) {p} (hp : p ∈ coefficients (node P w).op) : p < P.publics.val.length := by
  have N := N.2.2.2.2
  generalize (node P w).op = op at *
  cases op <;> simp only [coefficients, List.mem_singleton, List.not_mem_nil] at hp <;> subst hp
  exacts [N.2.2.1.1, N.2.2.1.1, N.2.2.1]
theorem Fed.le (F : Framed P) {w} (hw : w < P.nodes.val.length) (h : Fed (node P w) m) (le : Le P m m') :
    Fed (node P w) m' ∧ linear (node P w) m'.points m'.publics = linear (node P w) m.points m.publics := by
  have a {a} (ha : a ∈ operands (node P w).op) := le.1 a ((Terms.before (F.nodes w hw) a ha).trans hw) (h.1 a ha)
  have b {p} (hp : p ∈ coefficients (node P w).op) := le.2 p (coefficient_lt (F.nodes w hw) hp) (h.2 p hp)
  exact ⟨⟨fun x hx => a hx ▸ h.1 x hx, fun x hx => b hx ▸ h.2 x hx⟩, linear_congr (fun _ => a) fun _ => b⟩
theorem place_wires (F : Framed P) {p} (hp : p < P.steps.val.length) :
    (∀ a ∈ (step P p).mask, IsWire P a.val (step P p).ring (step P p).count.val) ∧
    (∀ o ∈ (step P p).out, IsWire P o.val (step P p).ring (step P p).count.val ∧ (node P o.val).op = .Shown) ∧
    ∀ u ∈ (step P p).public, IsShown P u.val (step P p).ring (step P p).count.val := by
  have S := F.steps p hp
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, ma, ou, pu, _⟩ := S
  exact ⟨fun a ha => (ma a ha).1, fun o ho => ⟨ou o ho, (Batch.Proof.Safe.out_facts S ho).2.2.1⟩, fun u hu => (pu u hu).1⟩
/-- What stood keeps its form, so only new points need a proof. -/
theorem Func.more (F : Framed P) (h : Func aes k names P m S) (le : Le P m m') (sub : ∀ p, S p → S' p)
    (drawn : ∀ w < P.nodes.val.length, ∀ r a, (node P w).op = .Drawn r a → ¬ (m.points w).There → (m'.points w).There →
      m'.points w = drawnAt aes k names P w r.val a.val)
    (kept : ∀ p < P.steps.val.length, ∀ a ∈ (step P p).mask, ∀ o ∈ (step P p).out, ∀ u ∈ (step P p).public, ¬ (m.points o.val).There →
      (m'.points o.val).There → S' p ∧ (m'.points a.val).There ∧ m'.points o.val = (m'.points a.val).add (m'.publics u.val))
    (sums : ∀ w < P.nodes.val.length, Local (node P w).op → ¬ (m.points w).There → (m'.points w).There →
      Fed (node P w) m' ∧ m'.points w = linear (node P w) m'.points m'.publics)
    (replies : ∀ p < P.steps.val.length, ∀ u ∈ (step P p).public, ¬ S p → ((m'.publics u.val).There ↔ S' p))
    (others : ∀ u < P.publics.val.length, (shown P u).given = false → m'.publics u = m.publics u ∨ ∃ p < P.steps.val.length, ∃ v ∈ (step P p).public, v.val = u) :
    Func aes k names P m' S' := by
  refine ⟨fun w hw r a e t => ?_, fun p hp a ha o ho u hu t => ?_, fun w hw l t => ?_, fun p hp u hu => ?_,
    fun u hu t g => (others u hu g).elim (fun e => h.others u hu (e ▸ t) g) id⟩
  · by_cases c : (m.points w).There
    · rw [le.1 w hw c]; exact h.drawn w hw r a e c
    · exact drawn w hw r a e c t
  · by_cases c : (m.points o.val).There
    · obtain ⟨W1, W2, W3⟩ := place_wires F hp
      obtain ⟨s, ta, e⟩ := h.kept p hp a ha o ho u hu c
      rw [le.1 _ (W2 o ho).1.1 c, le.1 _ (W1 a ha).1 ta, le.2 _ (W3 u hu).1 ((h.replies p hp u hu).2 s)]
      exact ⟨sub p s, ta, e⟩
    · exact kept p hp a ha o ho u hu c t
  · by_cases c : (m.points w).There
    · obtain ⟨f, e⟩ := h.sums w hw l c
      rw [le.1 w hw c, (f.le F hw le).2]
      exact ⟨(f.le F hw le).1, e⟩
    · exact sums w hw l c t
  · by_cases c : S p
    · exact iff_of_true (le.shown ((place_wires F hp).2.2 u hu).1 ((h.replies p hp u hu).2 c)) (sub p c)
    · exact replies p hp u hu c
/-- Gifts, and all changes beside points and public vectors. -/
theorem Func.gift (F : Framed P) (O : Single P) (h : Func aes k names P m S) (le : Le P m m')
    (a : ∀ w < P.nodes.val.length, (node P w).op ≠ .Given → m'.points w = m.points w)
    (b : ∀ u < P.publics.val.length, (shown P u).given = false → m'.publics u = m.publics u) : Func aes k names P m' S := by
  refine h.more F le (fun _ => id) (fun w hw r i e n t => absurd (a w hw (by simp [e]) ▸ t) n) (fun p hp _ _ o ho _ _ n t => ?_)
    (fun w hw l n t => absurd (a w hw (fun e => by rw [e] at l; exact l) ▸ t) n) (fun p hp u hu _ => ?_) fun u hu g => .inl (b u hu g)
  · have := (place_wires F hp).2.1 o ho
    exact absurd (a _ this.1.1 (by simp [this.2]) ▸ t) n
  · rw [b _ ((place_wires F hp).2.2 u hu).1 (O.given p hp u hu)]; exact h.replies p hp u hu
theorem Func.same (h : Func aes k names P m S) (a : m'.points = m.points) (b : m'.publics = m.publics) : Func aes k names P m' S :=
  ⟨a ▸ h.drawn, a ▸ b ▸ h.kept, fun w hw l t => by unfold Fed; rw [a, b]; exact h.sums w hw l (a ▸ t), b ▸ h.replies, b ▸ h.others⟩
theorem Func.congr (h : Func aes k names P m S) (e : ∀ p < P.steps.val.length, S p ↔ S' p) : Func aes k names P m S' :=
  ⟨h.drawn, fun p hp a ha o ho u hu t => (h.kept p hp a ha o ho u hu t).imp_left (e p hp).1, h.sums,
    fun p hp u hu => (h.replies p hp u hu).trans (e p hp), h.others⟩
/-- One point is set to a value that it may hold already. -/
theorem le_update {w v} (h : (m.points w).There → m.points w = v) (a : m'.points = update m.points w v) (b : m'.publics = m.publics) : Le P m m' :=
  ⟨fun u _ t => by rw [a]; by_cases c : u = w; · subst c; rw [update_self, h t]
                   · rw [update_of_ne c], fun _ _ _ => by rw [b]⟩

theorem formed_eq {w j} (no : ∀ U, (node P w).op ≠ .OfSet U) : (formed P m w j).points = update m.points w (linear (node P w) m.points m.publics) ∧
    (formed P m w j).publics = m.publics ∧ (formed P m w j).handed = m.handed := by
  unfold formed; dsimp only; split
  · exact absurd ‹_› (no _)
  · exact ⟨rfl, rfl, rfl⟩
theorem formable_fed {w j} (no : ∀ U, (node P w).op ≠ .OfSet U) (f : Formable P m w j) : Fed (node P w) m := by
  unfold Formable at f; split at f
  · exact absurd ‹_› (no _)
  · exact ⟨fun a ha => (f.1 a ha).1, f.2⟩
theorem Func.formed (F : Framed P) (h : Func aes k names P m S) {w j} (hw : w < P.nodes.val.length) (l : Local (node P w).op)
    (no : ∀ U, (node P w).op ≠ .OfSet U) (f : Formable P m w j) : Func aes k names P (formed P m w j) S ∧ Le P m (formed P m w j) := by
  obtain ⟨a, b, -⟩ := formed_eq (m := m) (j := j) no
  have le : Le P m (Batch.formed P m w j) := le_update (fun t => (h.sums w hw l t).2) a b
  have other {u} (n : ¬ (m.points u).There) (t : ((Batch.formed P m w j).points u).There) : u = w := by
    by_contra c; rw [a, update_of_ne c] at t; exact n t
  refine ⟨h.more F le (fun _ => id) (fun u _ r i e n t => ?_) (fun p hp _ _ o ho _ _ n t => ?_) (fun u _ _ n t => ?_)
    (fun p hp u hu _ => b ▸ h.replies p hp u hu) fun _ _ _ => .inl (by rw [b]), le⟩
  · rw [← other n t, e] at l; exact l.elim
  · rw [← other n t, ((place_wires F hp).2.1 o ho).2] at l; exact l.elim
  · obtain rfl := other n t
    have := (formable_fed no f).le F hw le
    exact ⟨this.1, by rw [this.2, a, update_self]⟩
theorem Func.drawnOn (F : FirmOk P) (h : Func aes k names P m S) {i} {D : ℕ → Prop} (hD : ∀ r, D r → (region P r).«name».1.val = i) :
    Func aes k names P (drawnOn aes P k names[i]! D m) S ∧ Le P m (drawnOn aes P k names[i]! D m) := by
  have at' (w) (hw : w < P.nodes.val.length) : (Batch.drawnOn aes P k names[i]! D m).points w = m.points w ∨
      ∃ r a, (node P w).op = .Drawn r a ∧ (Batch.drawnOn aes P k names[i]! D m).points w = drawnAt aes k names P w r.val a.val := by
    simp only [Batch.drawnOn]
    split
    · split
      · exact .inr ⟨_, _, ‹_›, by rw [drawnAt, hD _ ‹_›]⟩
      · exact .inl rfl
    · exact absurd ‹_› (Safe.no_second F hw _ _)
    · exact .inl rfl
  have le : Le P m (Batch.drawnOn aes P k names[i]! D m) :=
    ⟨fun w hw t => (at' w hw).elim id fun ⟨r, a, e, q⟩ => q.trans (h.drawn w hw r a e t).symm, fun _ _ _ => rfl⟩
  refine ⟨h.more F.toFramed le (fun _ => id) (fun w hw r a e n t => ?_) (fun p hp _ _ o ho _ _ n t => ?_) (fun w hw l n t => ?_)
    (fun p hp u hu _ => h.replies p hp u hu) fun _ _ _ => .inl rfl, le⟩
  · rcases at' w hw with q | ⟨r', a', e', q⟩
    · exact absurd (q ▸ t) n
    · rw [e] at e'; cases e'; exact q
  · obtain ⟨W, e⟩ := (place_wires F.toFramed hp).2.1 o ho
    rcases at' _ W.1 with q | ⟨r', a', e', q⟩
    · exact absurd (q ▸ t) n
    · rw [e] at e'; cases e'
  · rcases at' w hw with q | ⟨r', a', e', q⟩
    · exact absurd (q ▸ t) n
    · rw [e'] at l; exact l.elim
theorem add_left {a b : Vec} (h : (a.add b).There) : a.There := by rintro rfl; exact h (by cases b <;> rfl)
/-- The reply to a place of a run. -/
theorem Func.shows (F : FirmOk P) (r : P.run = true) (O : Single P) (h : Func aes k names P m S) {p e} (hp : p < P.steps.val.length) (n : ¬ S p)
    (t : e.There) : Func aes k names P (shows P p e m) (fun q => S q ∨ q = p) ∧ Le P m (shows P p e m) ∧ (shows P p e m).handed = m.handed := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (Safe.has_public F hp)
  have also := ((online_of F r).places p hp).1.2.1
  obtain ⟨W1, W2, W3⟩ := place_wires F.toFramed hp
  have eu : (SeedEngineFirm.shows P p e m).publics = update m.publics u.val e := by
    simp only [SeedEngineFirm.shows, hu, put, Option.elim, also]
    cases (step P p).mask <;> cases (step P p).out <;> rfl
  have eh : (SeedEngineFirm.shows P p e m).handed = m.handed := by
    simp only [SeedEngineFirm.shows, also]
    cases (step P p).mask <;> cases (step P p).out <;> rfl
  have ep : (SeedEngineFirm.shows P p e m).points = m.points ∧ ((step P p).mask = none ∨ (step P p).out = none) ∨ ∃ a ∈ (step P p).mask,
      ∃ o ∈ (step P p).out, (SeedEngineFirm.shows P p e m).points = update m.points o.val ((m.points a.val).add e) := by
    simp only [SeedEngineFirm.shows, also, r]
    cases (step P p).mask <;> cases (step P p).out <;> simp
  have new {o} (ho : o ∈ (step P p).out) {a} (ha : a ∈ (step P p).mask) : ¬ (m.points o.val).There := fun c => n (h.kept p hp a ha o ho u hu c).1
  have nu : ¬ (m.publics u.val).There := fun c => n ((h.replies p hp u hu).1 c)
  have le : Le P m (SeedEngineFirm.shows P p e m) := by
    refine ⟨fun w _ c => ?_, fun v _ c => by rw [eu, update_of_ne fun q : v = u.val => nu (q ▸ c)]⟩
    rcases ep with ⟨q, -⟩ | ⟨a, ha, o, ho, q⟩ <;> rw [q]
    exact update_of_ne (fun z : w = o.val => new ho ha (z ▸ c)) ..
  have other {w} (c : ¬ (m.points w).There) (t : ((SeedEngineFirm.shows P p e m).points w).There) : ∃ o ∈ (step P p).out, o.val = w := by
    rcases ep with ⟨q, -⟩ | ⟨a, ha, o, ho, q⟩ <;> rw [q] at t
    · exact absurd t c
    · exact ⟨o, ho, by by_contra z; rw [update_of_ne (Ne.symm z)] at t; exact c t⟩
  refine ⟨h.more F.toFramed le (fun _ => .inl) (fun w _ _ _ q c t => ?_) (fun p' hp' a ha o ho v hv c t => ?_) (fun w _ l c t => ?_)
    (fun p' hp' v hv c => ?_) fun v _ _ => or_iff_not_imp_right.2 fun c => by rw [eu, update_of_ne fun q : v = u.val => c ⟨p, hp, u, hu, q.symm⟩], le, eh⟩
  · obtain ⟨o, ho, rfl⟩ := other c t
    rw [(W2 o ho).2] at q; cases q
  · obtain ⟨o', ho', q⟩ := other c t
    obtain rfl := O.kept p hp p' hp' o' ho' (UScalar.eq_of_val_eq q ▸ ho)
    obtain rfl := Option.mem_unique hv hu
    rcases ep with ⟨-, z | z⟩ | ⟨a', ha', o'', ho'', z⟩
    · simp [z] at ha
    · simp [z] at ho
    obtain rfl := Option.mem_unique ha' ha
    obtain rfl := Option.mem_unique ho'' ho
    rw [z, update_self] at t
    rw [le.1 _ (W1 _ ha).1 (add_left t), z, eu, update_self, update_self]
    exact ⟨.inr rfl, add_left t, rfl⟩
  · obtain ⟨o, ho, rfl⟩ := other c t
    rw [(W2 o ho).2] at l; exact l.elim
  · rw [eu]
    by_cases q : v = u
    · subst q
      obtain rfl := O.replies p hp p' hp' v hu hv
      simpa using t
    · rw [update_of_ne fun z => q (UScalar.eq_of_val_eq z), h.replies p' hp' v hv]
      exact ⟨.inl, fun z => z.resolve_right fun z => q (Option.mem_unique (z ▸ hv) hu)⟩

end Refine.SeedEngineFirm.Honest.Rows
