import Graupel.Proof.Resharing.Release.Clear
import Graupel.Proof.Strong.Release.Solvers
import Graupel.Reshare.Strong.Proof.Front
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel across resharing, the strong form by points: counts that hold for both games -/
noncomputable section
namespace Graupel.Reshare.Strong.Counts
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Layer Sends onBelow)
open Graupel.Proof.Whole (Pays byMark sided costs_add costs_call costs_map costs_via costs_serve costs_ite)
open Graupel.Proof.Solver (oracles messages)
open Graupel.OneMore.Solver (costs_marked)
open Graupel.Solver (Counted)
open Graupel.Tamper.Strong.Front (Single pays_raise)
open Graupel.Reshare.Keys
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {Q I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}
  {o : Q → Bool} {o' : Q' → Bool} {hash : Bytes → Prog Q R Out} {n d k e M : ℕ}
attribute [local irreducible] rings
theorem costs_free {β : Type} (p : Prog Q R β) : Whole.Costs (fun _ => 0) p 0 := by
  induction p with
  | ret _ => trivial
  | draw _ _ ih => exact fun b _ => ih b
  | ask _ _ ih => exact ⟨le_rfl, ih⟩

/-! ## The reduction to MSIS -/
section
variable (G : Course F R)
theorem planted_costs {w : Bytes → ℕ} (a z) : Whole.Costs (sided w d) (planted a z) d := by
  rcases z with z | z
  · cases z
    case expandA => exact costs_ite (fun _ => trivial) (costs_call _ le_rfl)
    all_goals exact costs_call _ le_rfl
  · exact costs_call _ le_rfl
theorem pays_course {u : Q → ℕ} {w : Bytes → ℕ} (h : ∀ x s, Whole.Costs (fun _ => d) (G.answer x s) (u x)) :
    Pays (G.toMsis n) w d u (d * 3) (d * (7 * 1 * n)) :=
  ⟨fun a => (costs_add (n := 0) (costs_closed _) fun _ => costs_add (m := 0) (costs_via (w := fun _ => d)
      (fun z => planted_costs a (.inl z)) (Whole.costs_of_calls (c := fun _ => true) (n := 3)
        (fun _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩)
        fun _ => (mul_one d).ge)) fun _ => by exact trivial).mono (by omega),
    fun x s => costs_map (costs_via (planted_costs s.1) (h x s.2)),
    fun a s => costs_map (costs_marked n (fun _ => planted_costs s.1 _) a.1.key (⟨a.1.key, Graupel.committee 0 0⟩, a.2))⟩
theorem profile_course (h : ∀ x s, o x → ∃ (z : Oracles) (f : z.Ans → R x), G.answer x s = (fun r => (f r, s)) <$> call z) :
    (G.toMsis n).Profile o (fun _ => false) fun _ => 1 := fun x s hx => by
  obtain ⟨z, f, e⟩ := h x s.2 hx
  refine ⟨f <$> planted s.1 z, (congrArg (fun p => _ <$> Prog.via (planted s.1) p) e).trans
    ((Tamper.mm ..).trans (Tamper.mm (·, s) f _).symm), fun _ => ?_⟩
  rcases z with z | z
  · cases z
    case expandA => simp only [planted]; split_ifs; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
    all_goals exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
/-- The reduction keeps all oracles as its own, so it makes no call below. -/
theorem asks_course (A : Lister F R) (x) : Asks ((G.toMsis n).run A x) 0 := by
  have p := pays_course G (n := n) (w := fun _ => 1) (d := 0) fun _ _ => costs_free _
  have side (y U) : Whole.Costs (fun _ : Bytes => 1) (keeps (V := fun _ => Out) Oracles.dist y U) (sided (fun _ => 1) 0 y) := by
    rcases y with y | z
    · exact costs_map (costs_call _ le_rfl)
    · simp only [keeps]; split; exacts [trivial, fun _ _ => trivial]
  exact Whole.Costs.calls (w := fun _ => 1) (costs_map (costs_serve side (costs_add (n := 0) (m := 0) (p.first x) fun y =>
    costs_add (n := 0) (m := 0) (costs_serve p.host (costs_free _) _) fun r => (p.last ..).mono (Nat.zero_mul _).le) _)) fun _ => le_rfl
theorem asks_msis (A : Lister F R) (x) : Asks (((sifting F n hash).comp (G.toMsis n)).run A x) 0 := by
  rw [composes]; exact asks_course G _ x
theorem counted_msis (h : Single o hash) {A : Lister F R} (sends : Sends o A M)
    (pr : ∀ x s, o x → ∃ (z : Oracles) (f : z.Ans → R x), G.answer x s = (fun r => (f r, s)) <$> call z)
    (u : ∀ x s, Whole.Costs (fun _ => 1) (G.answer x s) (byMark o 1 k x)) :
    Counted ((sifting F n hash).comp (G.toMsis n)) o (fun _ => false) A 1 (k * M + 3 + 11 * n) :=
  ⟨⟨_, Pass.profile_comp (Front.profile_sifting n) (profile_course G pr), rfl⟩,
    ((Front.pays_sifting n h).comp (pays_course G (w := fun _ => 0) u)).own (k := k) sends (fun _ hx => (if_neg hx).le)
      (by rintro (_ | _) <;> exact le_rfl) (by omega)⟩
end

/-! ## Layers below the first ones -/
section
variable {I α I'' Q'' α'' : Type} {R'' : Q'' → Type} {o'' : Q'' → Bool} {X : Layer I R α I' R' α'} {Y : Layer I' R' α' I'' R'' α''}
  {c : ℕ → ℕ} {m w : ℕ}
/-- The messages of two layers in each step. -/
theorem steps_messages (u : X.Steps o (messages o') (fun _ => True) m) (pr : Y.Profile o' o'' c)
    (v : Y.Steps o' (messages o'') (fun _ => True) w) : (X.comp Y).Steps o (messages o'') (fun _ => True) (w * (m + 1)) := by
  have inner {β : Type} {p : Prog (Q' ⊕ X.Z) (Two R' X.V) β} (h : Law.Calls (messages o') p m) (t) :
      Law.Calls (messages o'') (p.serve (Y.inner X.V) t) (w * m) := Law.calls_iff.2 ((Proof.Solver.spends_inner (K := 0) (n := 0) (d := 0)
    (a := fun _ => false) ⟨fun h => (Bool.false_ne_true h).elim, fun x t hx => let ⟨f, eq, wf⟩ := pr x t hx; ⟨f, eq, Pass.weigh_silent (wf 0)⟩⟩
    v (Law.calls_iff.1 (calls_fewer (by rintro (_ | _) h <;> cases h) (Out.calls_none p))) (Law.calls_iff.1 h) trivial (by omega)).imp
      fun _ _ _ => trivial)
  have right' {β : Type} {p : Prog (Q'' ⊕ Y.Z) (Two R'' Y.V) β} (h : Law.Calls (messages o'') p w) :
      Law.Calls (messages o'') (right (V₀ := X.V) p) w := Law.calls_iff.2 (Proof.Solver.spends_right (Law.calls_iff.1 h))
  exact Up.steps_of (fun i => calls_le (right' (Law.calls_iff.2 (v.first i)))
      (fun y => Law.calls_map.2 (inner (Law.calls_iff.2 (u.first _)) _)) (by rw [mul_add]; omega))
    (fun x s hx => Law.calls_map.2 (Law.calls_mono (inner (Law.calls_iff.2 (u.host x _ hx trivial)) _) (by rw [mul_add]; omega)))
    fun a s => calls_le (inner (u.last a _ trivial) _) (fun _ => right' (v.last _ _ trivial)) (by rw [mul_add]; omega)
theorem pays_silent (pr : X.Profile o o' c) (one : c 1 = 1) (u : X.Steps o (oracles o') (fun _ => True) 0)
    (v : X.Steps o (messages o') (fun _ => True) 1) : Pays X (byMark o' 1 1) 1 (byMark o 1 1) 1 1 := by
  have few {mark : Q' ⊕ X.Z → Bool} (l : ∀ y, mark y → oracles o' y) : X.Steps o mark (fun _ => True) 0 :=
    Up.steps_of (fun i => calls_fewer l (Law.calls_iff.2 (u.first i))) (fun x s hx => calls_fewer l (Law.calls_iff.2 (u.host x s hx trivial)))
      fun a s => calls_fewer l (u.last a s trivial)
  exact Whole.Tallied.pays ⟨pr, few (by rintro (_ | _) h; exacts [h, rfl]), v, few (by rintro (_ | _) h; exacts [(nomatch h), rfl])⟩
    le_rfl one.le le_rfl
end
variable (F n hash) in
abbrev front := (sifting F n hash).comp (packing F n hash)
theorem pays_front (h : Single o hash) : Pays (front F hash n) (byMark o d k) e (byMark o d k) (0 + 0) (d * (4 * n) + d * (7 * 1 * n)) :=
  (Front.pays_sifting n h).comp (Front.pays_packing n h)
section
variable (h : Single o hash) {A : Lister F R} (sends : Sends o A M) {X : Layer (Given F) R (Forgery (types L kem.EK)) I' R' α'}
  {a b : ℕ}
include h sends
theorem told_front : (front F hash n).Own o (messages o) A M :=
  (pays_front h (d := 0) (k := 1) (e := 0)).own sends (k := 1) (fun _ hx => (if_neg hx).le)
    (by rintro (y | y); exacts [by cases u : o y <;> simp [byMark, u], le_rfl]) (by omega)
/-- The oracle calls of the first layers over a layer X that pays d for a call of an oracle and k for a message. -/
theorem counted_below {c w} (pr : X.Profile o o' c) (one : c 1 = d) (p : Pays X w 1 (byMark o d k) a b) (mark : ∀ y, (o' y).toNat ≤ w y) :
    Counted ((front F hash n).comp X) o o' A d (a + k * M + b + 11 * (d * n)) :=
  ⟨⟨_, Pass.profile_comp (Front.profile_front n) pr, one⟩, ((pays_front h).comp p).own (k := k) sends (fun _ hx => (if_neg hx).le)
    (by rintro (y | y); exacts [mark y, le_rfl]) (by ring_nf; omega)⟩
/-- The messages that they send below. -/
theorem told_below {w} (p : Pays X w 0 (byMark o 0 k) a b) (mark : ∀ y, (!o' y).toNat ≤ w y) :
    ((front F hash n).comp X).Own o (messages o') A (a + k * M + b) :=
  ((pays_front h).comp p).own (k := k) sends (fun _ hx => (if_neg hx).le) (by rintro (y | y); exacts [mark y, le_rfl]) (by omega)
end

/-! ## The caller of the stores -/
theorem pays_toPrf (C : Finset (Seat L)) {p : ℕ} (level) (l : p ≤ 1) (l' : d ≤ 1) :
    Pays (toPrf F C level) (fun _ => p) d (·.2.rate 1 (2 * 1)) 0 0 :=
  pays_stores F C fun _ _ _ => costs_ite (fun _ => costs_call _ l) (costs_call _ l')
variable (o) in
/-- What the counts use of the layer P that calls the stores. -/
structure Calling (P : Layer (Given F) R (Forgery (types L kem.EK)) (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) Bool) : Prop where
  profile : P.Profile o (fun _ => false) fun _ => 1
  pays : ∀ b e, Pays P (·.2.rate b e) 0 (byMark o 0 (max (14504 * b) (512 * e))) 0 0
  budget : ∀ M, ∃ left, P.Budget o (oracles fun _ => false) left M (2 ^ 15 * (M + 2))
  sends : ∀ B d w, (∀ i a, (w (i, a)).toNat ≤ (isSendTo (E := E) d (.key a)).toNat) → ∀ x, Law.Calls w (P.run B x) (perRequest d * 2 ^ 32)
  keeps : ∀ B x, Law.Calls keepCall (P.run B x) (2 ^ 32)
variable {P : Layer (Given F) R (Forgery (types L kem.EK)) (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) Bool}
  (c : Calling o P) {S : Solvers F R} (C : Finset (Seat L)) (same : S.stores = (front F hash n).comp P)
include c same
section
variable (h : Single o hash) {A : Lister F R} (sends : Sends o A M) {β : Type}
  {Y : Layer (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) Bool I' R' β}
include h sends
omit C
theorem asks_stores {b e} (p : Pays Y (fun _ => 1) 0 (·.2.rate b e) 0 0) (l : max (14504 * b) (512 * e) ≤ k) (x) :
    Asks ((S.stores.comp Y).run A x) (k * (M + 2)) := by
  rw [same]
  refine Pass.sends_layer (o' := fun _ => false) (Pass.profile_comp (c' := id) (Pass.profile_comp (Front.profile_front n) c.profile) nofun)
    ((((pays_front h).comp (c.pays b e)).comp p).own (k := k) sends (fun _ hx => (if_neg hx).trans_le l)
      (by rintro (_ | _) <;> exact le_rfl) (by rw [mul_add]; omega)) x
theorem counted_stores (p : Pays Y (fun _ => 0) 1 (·.2.rate 1 2) 0 0) :
    ∃ k ≤ 2 ^ 23 * (M + 2) + 22 * n, Counted (S.stores.comp Y) o (fun _ => false) A 1 k := by
  obtain ⟨left, budget⟩ := c.budget M
  have one : Counted ((front F hash n).comp P) o (fun _ => false) A 1 (11 * n + 2 ^ 15 * (M + 2)) :=
    ⟨⟨_, Pass.profile_comp (Front.profile_front n) c.profile, rfl⟩, Graupel.Release.Marks.own_budget c.profile le_rfl budget
      ((pays_front h (d := 1) (k := 0) (e := 1)).own (k := 0) sends (fun _ hx => (if_neg hx).le)
        (by rintro (y | y); exacts [by cases u : o y <;> simp [byMark, u], le_rfl]) (by omega)) (told_front h sends)⟩
  have told := told_below (n := n) (o' := fun _ => false) h sends (c.pays 1 1) fun y => by
    obtain ⟨_, y⟩ := y; cases y <;> simp [KeyCall.rate]
  have mark : ∀ y : Q' ⊕ Y.Z, (oracles (fun _ => false) y).toNat ≤ sided (fun _ => 0) 1 y := by rintro (_ | _) <;> exact le_rfl
  have steps : Y.Steps (fun _ => false) (oracles fun _ => false) (fun _ => True) 128 :=
    Up.steps_of (fun i => Law.calls_mono ((p.first i).calls mark) (by omega))
      (fun y s _ => Law.calls_mono ((p.host y s).calls mark) (by obtain ⟨_, y⟩ := y; cases y <;> simp [KeyCall.rate]))
      fun a s => Law.calls_mono ((p.last a s).calls mark) (by omega)
  exact ⟨_, by rw [show max (14504 * 1) (512 * 1) = 14504 from rfl]; omega, same ▸ one.comp told (c' := id) nofun rfl steps⟩
include C
theorem asks_capsules (x) : Asks ((S.capsules C).run A x) (2 ^ 9 * (M + 2)) :=
  asks_stores c same h sends (pays_toKem F C (p := 1) (d := 0)) (by norm_num) x
theorem asks_prf (level) : Asks ((S.prf C level).run A ()) (2 ^ 14 * (M + 2)) :=
  asks_stores c same h sends (pays_toPrf C level le_rfl zero_le_one) (by norm_num) ()
end
omit c in
theorem run_stores {β : Type} (Y : Layer (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) Bool I' R' β) (A : Lister F R) :
    (S.stores.comp Y).run A = Y.run (P.run ((front F hash n).run A)) := by rw [composes, same, composes]
attribute [local irreducible] Law.Calls Keys.Few Reshare.Solver.Names toCca in
theorem fromCca : S.FromCca C := fun A => by
  have kemRun : (S.capsules C).run A = _ := run_stores same _ A
  have prfRun (level) : (S.prf C level).run A = _ := run_stores same _ A
  have ccaRun (s j) : (S.cca C s j).run A = (toCca s j).run ((S.capsules C).run A) :=
    (run_stores same _ A).trans ((composes ..).trans (congrArg _ kemRun.symm))
  have sends := c.sends ((front F hash n).run A)
  have keeps := c.keeps ((front F hash n).run A)
  have from' (x) : Law.Calls (sendFrom C) (P.run ((front F hash n).run A) x) (255 * 2 ^ 32) :=
    sends none _ (fun i a => by cases a <;> simp [sendFrom, isSendTo]; exact Bool.toNat_le _) x
  have encs (x) : Law.Calls (KemCall.encTo none) ((S.capsules C).run A x) (2 ^ 40) := by
    rw [kemRun]; exact Law.calls_mono (toKem_sends F C none _ (sends none _ (sendTo_le C _)) x) (by norm_num [perRequest])
  have decs (x) : Law.Calls KemCall.isDec ((S.capsules C).run A x) (2 ^ 40) := by
    rw [kemRun]; exact Law.calls_mono (toKem_decs F C _ from' x) (by norm_num)
  have counts (x) : Law.Calls (· matches .enc _) ((S.capsules C).run A x) (2 ^ 40) ∧
      Law.Calls (· matches .dec ..) ((S.capsules C).run A x) (2 ^ 40) :=
    ⟨(calls_congr (c' := KemCall.encTo none) fun y => by cases y <;> rfl).2 (encs x),
      (calls_congr (c' := KemCall.isDec) fun y => by cases y <;> rfl).2 (decs x)⟩
  refine ⟨fun x s => ?_, fun ρ cap kept => ?_, counts, fun level => ?_, fun s j => ⟨ccaRun s j, fun x => ?_⟩⟩
  · rw [kemRun]
    refine (calls_congr (c' := KemCall.encTo (some s)) fun y => ?_).2 (toKem_sends F C (some s) _ (fun y => ?_) x)
    · cases y
      · simp only [KemCall.encTo, KemCall.toward, Option.all_some]; exact decide_eq_decide.2 eq_comm
      · rfl
    by_cases m : s ∈ C
    · refine (calls_congr (c' := fun _ => false) ?_).2 (Law.calls_mono (Out.calls_none _) (Nat.zero_le _))
      rintro ⟨_, _ | _ | _ | _ | _ | _ | _ | _⟩ <;> simp [sendTo]
      rintro rfl _; exact m
    · refine Law.calls_mono (sends (some s) _ (sendTo_le C _) y) ?_
      by_cases u : s.2.val < L.n s.1 <;> simp [perRequest, Member, most, m, u]
  · have le : S.outer C A ≤ S.links C A (rungs ((S.capsules C).run A) cap (2 ^ 40) (2 ^ 40) ρ.δ ρ.δ' ρ.γ) :=
      add_le_add_left (add_le_add_right (max_le (rungs_nonneg ..) (ladder L kem _ _ _ _ cap _ _ ρ.mean ρ.worst ρ.spread fun x =>
        ⟨(counts x).1, (counts x).2, kept x⟩)) _) _
    exact fun _ _ _ _ => ⟨bound_outer le, quantumBound_outer le⟩
  · rw [prfRun]
    generalize P.run _ = B at from' keeps
    refine few_aside _ _ _ _ _ (.mono (empty_subset (setUp level)) ?_)
    have room : #(setUp (L := L) (CT := kem.CT) level) + 0 + perSend level * (255 * 2 ^ 32) + perKeep level * 2 ^ 32 ≤
        Reshare.Solver.keysAt L level := by
      unfold setUp perSend perKeep
      rcases level with _ | _ | _ | _ | _ | _ | _ | n
      case succ.zero =>
        have := (card_union_le (univ.image fun p : Party × Party => (.dealt p.1 p.2 : Name L kem.CT)) (univ.image .hk)).trans
          (add_le_add card_image_le card_image_le)
        simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at this
        show #(_ ∪ _) + 0 + 0 * _ + 0 * _ ≤ 2 ^ 14 + 128 * (L.last + 1)
        omega
      all_goals simp [Reshare.Solver.keysAt]
    refine Keys.Held.few (P := fun y => ∃ k, y = (issued C k, k, .start C level k.2))
      (Keys.Held.map (P := fun _ => True) ?_ fun k _ => ⟨k, rfl⟩) (by omega) ?_
    · unfold closed
      induction rings L kem with
      | ret => trivial
      | draw q f ih => exact fun b _ => ih b
      | ask e => exact e.elim
    rintro _ ⟨k, rfl⟩
    refine few_serve (a := perSend level) (a' := perKeep level) (fun t K => Keys.Known level C t.2 K) (fun t => slots level C t.2)
      (fun x t K i => (vault_names level C F t.1 x t.2 K i).map (f := fun y => (y.1, t.1, y.2)) fun _ z => z) _ _ _ _ _ _ (from' _)
      (keeps _) (known_start level C _) (le_of_eq_of_le ?_ room)
    simp [slots, filled, Vault.start]
  · rw [ccaRun]; exact toCca_asks s j decs x

/-! ## All rows -/
omit c same
variable (S o n) in
/-- What the counts use of the other solvers. -/
structure Rest : Prop where
  msis : ∀ A x, Asks (S.msis.run A x) 0
  asks : ∀ A, Asks (S.opening.run A ()) 1 ∧ Asks (S.circular.run A ()) 1 ∧ Asks (S.generator.run A ()) (2 ^ 64) ∧
    ∀ m, Asks ((S.lock m).run A ()) (2 ^ 60 * 768 * 64)
  profile : S.forger.Profile o (fun _ => true) (max · 2)
  counted : ∀ A M, Sends o A M → let own := 2 ^ 23 * (M + 2) + 22 * n
    (∃ k ≤ own, Counted S.msis o (fun _ => false) A 1 k) ∧ (∃ k ≤ own, Counted S.collision o (fun _ => false) A 1 k) ∧
    (∃ k ≤ own, Counted S.opening o (fun _ => false) A 2 k) ∧ (∃ k ≤ own, Counted S.circular o (fun _ => false) A 2 k) ∧
    (∃ k ≤ own, Counted S.generator o (fun _ => false) A 2 k) ∧ (∀ m, ∃ k ≤ own, Counted (S.lock m) o (fun _ => false) A 2 k) ∧
    ∃ k, k + 8 ≤ own ∧ Counted S.forger o (fun _ => true) A 2 k
variable (h : Single o hash) (r : Rest o n S)
include c same h r
attribute [local irreducible] Law.Calls Layer.Own
theorem costs : S.Costs o C n := fun A qH M b => by
  have sends : Sends o A M := fun x => (b x).2
  obtain ⟨u, v, w, y⟩ := r.asks A
  obtain ⟨-, -, -, -, -, -, k, room, few⟩ := r.counted A M sends
  exact ⟨r.msis A, asks_capsules c C same h sends, asks_prf c C same h sends, u, v, w, y, fun x => Law.calls_mono
    (calls_layer (k := 2) r.profile (by decide) (Proof.Solver.own_weaker (by rintro (_ | _) _ <;> rfl) few.2) (fun x => (b x).1) x)
    (by omega), Standard.few ⟨k, room, few⟩ r.profile (fun x => (b x).1) w⟩
theorem lifted : S.Lifted o C n := fun B q d t M caps' sends => by
  obtain ⟨u, v, w, y⟩ := r.asks B.shadow
  obtain ⟨⟨_, l₁, a₁⟩, ⟨_, l₂, a₂⟩, ⟨_, l₃, a₃⟩, ⟨_, l₄, a₄⟩, g, a₆, k, room, few⟩ := r.counted _ M sends
  obtain ⟨_, l₇, a₇⟩ := counted_stores c same h sends (pays_toKem F C (p := 0) (d := 1))
  have kemRow := a₇.row caps' l₇ (asks_capsules c C same h sends)
  have prfRow (level a) : Proof.Solver.Lifts (S.prf C level) (fun _ => false) B a 1 q d (2 ^ 23 * (M + 2) + 22 * n + 1 * t) (2 ^ 14 * (M + 2)) :=
    let ⟨_, l, u⟩ := counted_stores c same h sends (pays_toPrf C level zero_le_one le_rfl)
    u.row caps' l (fun _ => asks_prf c C same h sends level) a
  refine ⟨a₁.row caps' l₁ (r.msis _), a₂.row caps' l₂ fun _ => Graupel.Solver.calls_closed _, kemRow, prfRow, fun s j => ?_,
    a₃.row caps' l₃ fun _ => u, a₄.row caps' l₄ fun _ => v, (let ⟨_, l, a⟩ := g; a.row caps' l fun _ => w),
    fun m => (let ⟨_, l, a⟩ := a₆ m; a.row caps' l fun _ => y m), few.row caps' (by omega) fun _ => _root_.Common.calls_none _,
    fun a k m => ?_, Standard.solved caps' ⟨k, room, few⟩ r.profile g w, fun a => (Standard.msisGame.1 _).trans
      (Standard.msisGame.2 _ _ _ _ S.msis B a 1 q d _ 0 (a₁.row caps' l₁ (r.msis _) a)).1.symm, fun a => ?_⟩
  · obtain ⟨_, l, a⟩ := counted_stores c same h sends ((pays_toKem F C).comp (pays_toCca (d := 1) (p := 0) s j))
    exact a.row caps' l ((fromCca c C same B.shadow).2.2.2.2 s j).2
  · simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d t 2 1 k m a r.profile caps' (by decide)
  have one (real) : Graupel.Solver.Hosted (kems L kem real) := Graupel.Solver.hosted fun z => z.elim
  have yes : Graupel.Solver.Hosted (prfs F true) := Graupel.Solver.hosted fun _ => inferInstanceAs (Countable Key)
  have no : Graupel.Solver.Hosted (prfs F false) := Graupel.Solver.hosted fun z => Top.countable_prf z.2
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg _ (congrArg₂ (· - ·)
    (one _ _ _ _ _ _ _ _ _ _ _ _ _ (kemRow a)).1.symm (one _ _ _ _ _ _ _ _ _ _ _ _ _ (kemRow a)).1.symm))) (sum_congr rfl fun l _ => ?_)
  exact congrArg abs (congrArg₂ (· - ·) (yes _ _ _ _ _ _ _ _ _ _ _ _ (prfRow l a)).1.symm (no _ _ _ _ _ _ _ _ _ _ _ _ (prfRow l a)).1.symm)
end Graupel.Reshare.Strong.Counts
