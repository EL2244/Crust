import Graupel.Flat.Proof.Costs.All
import Graupel.Flat.Proof.Written.Count
import Graupel.Flat.Tamper.Proof.Plan
/-! # Flat Graupel after a choice and a change: the counts of calls -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Function Common Common.Threshold
open Graupel.Proof
open Graupel.Proof.Sign (Caps)
open Graupel.Proof.Whole (Pays sided costs_call costs_map costs_add costs_le costs_drawn costs_sample costs_via)
open Graupel.Tamper (Change Named late wider pays_late leaves_late)
open Graupel.IdealKeygen (drawn relayed pays_drawn leaves_relayed)
open Graupel.Flat.Count
namespace Counts

/-! ## Layers that pass the change or the choice on -/
section
variable {I Q α I' Q' α' D D' ρ ρ' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o : Q → Bool}
  {no : (x : Q) → R x} {u : Q → ℕ} {u' : Q' → ℕ} {a b m c : ℕ}
/-- The weights u, and c for each call of a second kind. -/
abbrev plus (u : Q → ℕ) (c : ℕ) : Q ⊕ D → ℕ := Sum.elim u fun _ => c
theorem pays_sending {lost} {move : D → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) (D' × L.σ)} (h : Pays L u' 0 u a b)
    (moved : ∀ d s, Weighs (sided u' 0) (move d s) m) : Pays (sending L o no lost move) (plus u' c) 0 (plus u (m + c)) a b :=
  pays_late (L := wider L D') ⟨fun i => Graupel.Tamper.costs_widen (h.first i), fun x s => Graupel.Tamper.costs_widen (h.host x s),
    fun y s => Graupel.Tamper.costs_widen (h.last y s)⟩ fun d s =>
      costs_add (Graupel.Tamper.costs_widen (moved d s)) fun _ => costs_map (costs_call _ le_rfl)
theorem pays_relayed [Nonempty ρ'] {shown} {up : ρ' → ρ} {store} (h : Pays L u' 0 u a b) :
    Pays (relayed (D := D) L o no shown up store) (plus u' c) 0 (plus u c) a b :=
  pays_drawn (a := a) ⟨fun i => IdealKeygen.costs_widen (h.first i), fun x s => IdealKeygen.costs_widen (h.host x s),
    fun y s => IdealKeygen.costs_widen (h.last y s)⟩ (fun i => costs_map (IdealKeygen.costs_widen (h.first i)))
    fun _ _ _ => costs_map (costs_call _ le_rfl)
theorem leaves_sending {lost} {move : D → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) (D' × L.σ)} {P : α → Prop} {P' : α' → Prop}
    (h : ∀ a s, P a → Leaves P' (L.last a s)) (v : P' lost) (a s) (w : P a) : Leaves P' ((sending L o no lost move).last a s) :=
  leaves_late (L := wider L D') (fun a s w => Graupel.Tamper.leaves_widen (h a s w)) v a s w
theorem unweighed {β : Type} {w : Q → ℕ} (h : ∀ x, w x = 0) (p : Prog Q R β) : Weighs w p 0 :=
  (free p).weaken (fun x => (h x).le) le_rfl
end

/-! ## The chain down to fresh blocks -/
variable {G : Drawing} {E : Evaluator} {F : Primitives E} {T N : ℕ} (C : Finset Party) {x y k : ℕ} (f : Fee)
theorem pays_toSteps {r : Rate} (c : r.Covers k) : Pays (toSteps G F T N C) (plus (plus r.op x) y) 0
    (plus (plus (fun z => if z.isOracle then r.ora else k) (r.ora + x)) y) 0 0 :=
  pays_relayed (pays_sending (Count.pays_toSteps F T N C c) fun _ _ => costs_map (costs_call _ le_rfl))
theorem pays_toSums : Pays (toSums G F C) (plus (plus f.sum x) y) 0 (plus (plus f.rate.op (0 + x)) y) 0 0 :=
  pays_relayed (pays_sending (Count.pays_toSums f F C) fun _ _ => trivial)
theorem pays_toSigner (K name) :
    Pays (toSigner G E T C K name) (plus (plus f.call x) y) 0 (plus (plus f.up.sum (f.ora + x)) y) (5 * f.ora) 0 :=
  pays_relayed (pays_sending (Count.pays_toSigner f T C K name) fun _ _ => costs_map (Count.below f (.ora _)))
theorem kept_le {Q' : Type} {R : Q' → Type} {w : Q' → ℕ} {n : ℕ} (t) {other : (z : Fixed) → Prog Q' R z.Ans}
    (h : ∀ z, Weighs w (other z) n) (z) : Weighs w (kept t other z) n := by
  cases z
  case wMatrix => exact h _
  all_goals dsimp only [kept]; exact Count.written _ _ h _
theorem pays_toCore : Pays (toCore G) (plus f.call x) 0 (plus (plus f.call (0 + x)) 0) 0 0 := by
  unfold toCore
  refine pays_drawn (a := 0) ?_ (fun _ _ _ => trivial) fun _ _ _ => trivial
  refine pays_sending ⟨fun _ => ?_, ?_, fun _ _ => trivial⟩ fun _ _ => ?_
  · exact costs_map (costs_sample _)
  swap; · exact costs_map (costs_call _ le_rfl)
  rintro ((z | z) | z | z) s
  pick_goal 2
  · refine costs_map (kept_le s.1 (fun _ => ?_) z)
    exact costs_call _ (Nat.zero_le _)
  all_goals exact costs_map ((Count.pays_toCore f _).host _ _)
theorem pays_toInner : Pays toInner (plus f.call x) 0 (plus f.call (0 + x)) 0 0 :=
  pays_sending (Count.pays_toInner f) fun _ _ => trivial
variable {A : Keygen.Adversary G F T N} {qH M : ℕ} (b : Few (onBelow (onBelow Move.isOracle)) A qH M)
include b
theorem top {a : ℕ} {w : Move (scheme F T N) → ℕ} (h : ∀ z, w z ≤ if z.isOracle then a else k) (l : x ≤ k) (l' : y ≤ k) (i) :
    Weighs (plus (plus w x) y) (A i) (a * qH + k * M) :=
  (two (b i).1 (b i).2).weaken (by rintro ((z | _) | _); exacts [h z, l, l']) le_rfl
theorem steps (r : Rate) (c : r.Covers k) (l : r.ora + x ≤ k) (l' : y ≤ k) (i) :
    Weighs (plus (plus r.op x) y) ((toSteps G F T N C).run A i) (r.ora * qH + k * M) :=
  (run (pays_toSteps C c) (top b (fun _ => le_rfl) l l') i).mono (by omega)
variable (c : f.up.rate.Covers k) (l : 2 * f.ora ≤ k)
include c l
attribute [local irreducible] Whole.Costs
theorem central_le (i) : Weighs (plus (plus f.call 0) 0) (central F T N C A i) (f.ora * (qH + 5) + k * M) :=
  (run (pays_toSigner C f ..) (run (pays_toSums C f.up) (steps C b _ c (by simp only [Fee.rate, Fee.up]; omega) k.zero_le)) i).mono
    (by simp only [Fee.rate, Fee.up, Nat.mul_add]; omega)
theorem tableless_le (i) : Weighs (plus f.call 0) (tableless F T N C A i) (f.ora * (qH + 5) + k * M) :=
  (run (pays_toCore (x := 0) f) (central_le C f b c l) i).mono (by omega)
theorem freshBlocks_le (i) : Weighs (plus f.call 0) (freshBlocks F T N C A i) (f.ora * (qH + 5) + k * M) :=
  (run (pays_toInner (x := 0) f) (tableless_le C f b c l) i).mono (by omega)
omit b c l
variable (A) in
attribute [local irreducible] Leaves in
theorem hinted (i) : Leaves Key.Hinted (freshBlocks F T N C A i) := by
  have none : Key.Hinted none := nofun
  have few (f : Forgery types) : Key.Hinted (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else Option.none) := by
    intro x hx; split_ifs at hx with h
    · cases hx; exact h
    · cases hx
  have keep {Q : Type} {R : Q → Type} {o : Signer.Output} (h : Key.Hinted o) : Leaves Key.Hinted (Pure.pure o : Prog Q R _) := by
    unfold Leaves; exact h
  have a (i) : Leaves Key.Hinted ((toSteps G F T N C).run A i) := leaves_relayed (P := fun _ => True)
    (leaves_sending (fun f _ _ => keep (few f)) none) (fun _ => Hop.leaves_true _) i
  have b (i) : Leaves Key.Hinted ((toSums G F C).run _ i) := leaves_relayed (leaves_sending (fun _ _ h => keep h) none) a i
  have c (i) : Leaves Key.Hinted (central F T N C A i) := leaves_relayed (leaves_sending (fun _ _ h => keep h) none) b i
  have d (i) : Leaves Key.Hinted (tableless F T N C A i) :=
    Key.leaves_run (toCore G) c (fun a s h => leaves_sending (P := Key.Hinted) (fun _ _ h => keep h) none a s.2 h) i
  exact Key.leaves_run toInner d (leaves_sending (fun _ _ h => keep h) none) i

/-! ## The solvers -/
variable (G F T N) in
theorem pays_toPrf : Pays (toPrf G F T N C) (fun _ => 1) 0 (plus (plus (fun z => if z.isOracle then 0 else 14448) 0) 0) 0 0 := by
  have p := Count.pays_toPrf F T N C
  unfold toPrf replaying
  refine pays_drawn (a := 0) ?_ (fun i => ?_) fun _ _ _ => ?_
  · refine pays_late ⟨p.first, p.host, p.last⟩ fun _ _ => ?_
    exact costs_map (costs_call _ le_rfl)
  exacts [costs_map (p.first i), costs_map (costs_sample _)]
variable (K : Caps) {Q' : Type} {R : Q' → Type} {w : Q' → ℕ} {n : ℕ}
theorem none_zero {Z γ : Type} (z : Signer.Call Z γ) : Fee.none.call z = 0 := by rcases z with _ | _ | _ | _ | _ | _ <;> rfl
theorem priced (t) : Count.Priced (planted (R := R) K t) (sided w 0) 0 .none := by
  have p := Count.planted (R := R) (w := w) K (fun _ => 0) t
  refine ⟨?_, p.hash, p.more, p.fixes, p.opens, p.room, p.tells, p.closes⟩
  rintro (z | z) s
  · exact costs_map (costs_call _ le_rfl)
  · refine costs_map (kept_le t.1 (fun _ => ?_) z)
    exact costs_call _ le_rfl
theorem tabled_le {τ : Type} {start : Signer.Holder → Prog Q' R (Bodies × τ)} (h : ∀ k, Weighs w (start k) n) (finish B) :
    Weighs w ((tabled G K start finish).run B ()) n := by
  have p : Pays (tabled G K start finish) w 0 (plus (plus Fee.none.call 0) 0) (n + 0) (6 * 0) := by
    unfold tabled
    refine pays_drawn (a := 0) ?_ (fun _ => ?_) fun _ _ _ => ?_
    · refine pays_late ⟨fun _ => ?_, ?_, fun _ _ => ?_⟩ fun _ _ => ?_
      · exact costs_drawn fun _ => costs_drawn fun _ => pure
      · exact hosted K (priced K) (·.2.1.pk)
      · exact (priced K _).forges ..
      · exact costs_map (costs_call _ le_rfl)
    · refine costs_drawn fun _ => costs_drawn fun _ => costs_add (costs_via (fun _ => ?_) (h _)) fun _ => pure
      exact costs_call _ le_rfl
    · exact costs_drawn fun _ => costs_drawn fun _ => pure
  exact (run p (fun i => unweighed (by rintro ((z | _) | _); exacts [none_zero z, rfl, rfl]) (B i)) ()).mono (by omega)
theorem unlock_le [NeZero K.tries] (B) : Weighs (fun _ => 1) ((toUnlock K).run B ()) 1 := by
  have p (k : Signer.Holder × Fin K.tries × Masks K.bits) := unlocking K (w := sided (fun _ : Unit => 1) 0)
    (R := Two (fun _ => ZMatrix × Masks K.bits) Inner.Ans) k.1 (fun z => costs_call (Sum.inr z) le_rfl) k.2.1 k.2.2
  have q : Pays (Signer.toUnlock K) (fun _ => 1) 0 Fee.none.call (1 + 0) (6 * 0) :=
    ⟨fun _ => costs_add (costs_call _ le_rfl) fun _ => costs_drawn fun _ => costs_drawn fun _ => pure, hosted K p (·.1.pk),
      fun _ _ => (p _).forges ..⟩
  exact (run (pays_late (m := 0) q fun _ _ => costs_map (costs_sample _))
    (fun i => unweighed (by rintro (z | _); exacts [none_zero z, rfl]) (B i)) ()).mono (by omega)
theorem mark (y : Unit ⊕ Mid) : (onBelow (fun _ => true) y).toNat ≤ sided (fun _ => 1) 0 y := by cases y <;> exact le_rfl
theorem marked (k) : Count.Priced (Signer.marking K (R := fun _ : Unit => Streams × Clear) (call ()) k) (sided (fun _ => 1) 0) 0
    ⟨0, 8, 0, 0, 0, 0⟩ := marking K (costs_call () le_rfl) k
/-- One step of the solver of the generator asks once for each block that it adds. -/
theorem blocks_step (z) (s : (Signer.toBlocks K).σ) (m) (l : K.blocks - s.2.1.blocks.length ≤ m) :
    Law.Spends (onBelow fun _ => true) ((Signer.toBlocks K).host z s) m fun y m => K.blocks - y.2.2.1.blocks.length ≤ m := by
  obtain ⟨k, t, s⟩ := s
  refine Law.spends_map.2 ?_
  have other (h : ∀ y, z ≠ .more y) (e : Fee.call ⟨0, 8, 0, 0, 0, 0⟩ z = 0) :=
    spends (n := m) (P' := fun y j => K.blocks - y.2.1.blocks.length ≤ j) ((e ▸ (marked K k).serve K k.pk z (t, s)).calls mark)
      (Count.kept K _ _ t s z h) m.zero_le fun _ _ e u => by rw [e]; exact l.trans u
  rcases z with z | z | _ | _ | _ | _
  pick_goal 2
  · refine Law.spends_map.2 ?_
    dsimp only [Signer.marking, Signer.real]
    split_ifs with u
    · refine spends (k := (z.extra + 1) * 1) (P := fun y => ∃ r, y = some r ∧ r.2.1.length = z.extra.val + 1)
        (Whole.Costs.calls (costs_drawn fun _ => costs_map (rewrite (costs_call (Sum.inl ()) le_rfl) _ z _)) mark) ?_
        (by dsimp only at l; omega) ?_
      · exact Hop.leaves_bind (Hop.leaves_true (sample _)) fun _ _ => Hop.leaves_bind (made _ _ z _) fun r e => ⟨r, rfl, e⟩
      · rintro _ j ⟨r, rfl, e⟩ v
        dsimp only at l ⊢
        rw [List.length_append, e]; omega
    · exact l
  all_goals exact other (fun _ => nofun) rfl
theorem blocks_le (B) : Law.Calls (fun _ => true) ((toBlocks K).run B ()) K.blocks := by
  refine budget (toBlocks K) (fun s => K.blocks - s.2.2.1.blocks.length) (fun _ _ _ => Nat.sub_le ..) (fun z s m l => ?_)
    (fun o s => Graupel.Tamper.calls_lastLate o s (((marked K _).forges ..).calls mark)) B ()
  rcases z with z | d <;> simp only [toBlocks, late] <;> split_ifs
  exacts [Law.spends_map.2 (blocks_step K z s.2 m l), l, l, fun _ _ => l]
end Counts
open Counts

attribute [local irreducible] Whole.Costs Law.Calls Leaves
theorem through_holds : Through := fun _ _ F T N C A qH M b => by
  have mark {Z γ : Type} (x : Signer.Call Z γ) : x.isOra.toNat ≤ Fee.call ⟨1, 0, 0, 0, 0, 0⟩ x := by
    rcases x with _ | _ | _ | _ | _ | _ <;> exact le_rfl
  have mark' {Z γ D : Type} (x : Signer.Call Z γ ⊕ D) :
      (onBelow Signer.Call.isOra x).toNat ≤ plus (Fee.call ⟨1, 0, 0, 0, 0, 0⟩) 0 x := by cases x; exacts [mark _, le_rfl]
  have c : (Fee.up ⟨1, 0, 0, 0, 0, 0⟩).rate.Covers 3584 := by simp [Rate.Covers, Fee.rate, Fee.up]
  refine ⟨fun i => ⟨?_, ?_⟩, fun i => ?_, fun i => ?_, fun i => ?_, Counts.hinted C A⟩
  · refine ((steps C b ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩ (k := 1792) (x := 0) (y := 0) (by simp [Rate.Covers]) (by decide)
      (by decide) i).mono (by simp)).calls ?_
    rintro ((x | _) | _) <;> first | exact le_rfl | (cases x <;> exact le_rfl)
  · refine ((steps C b ⟨0, 1, 1, 1, 1, 1, 1, 1, 1⟩ (k := 673) (x := 1) (y := 1) (by simp [Rate.Covers]) (by decide)
      (by decide) i).mono (by simp)).calls ?_
    rintro ((x | _) | _) <;> first | exact le_rfl | (cases x <;> exact le_rfl)
  · refine ((central_le C _ b c (by decide) i).mono (by dsimp only; omega)).calls ?_
    rintro (x | _); exacts [mark' x, le_rfl]
  · exact ((tableless_le C _ b c (by decide) i).mono (by dsimp only; omega)).calls mark'
  · exact ((freshBlocks_le C _ b c (by decide) i).mono (by dsimp only; omega)).calls mark'
theorem costs_holds : Costs := fun G P _ F T N C A qH M b => by
  have one {Q : Type} (_ : Q) : true.toNat ≤ 1 := le_rfl
  have H (y : Bytes) : Weighs (fun _ => 1) (World.rom.hash y) 1 := costs_call _ le_rfl
  have forger (x) : Weighs (fun _ => 1) (forger F T N C A x) (qH + 5 + 5376 * M) :=
    (run (pays_late (m := 0) (pays_toForger caps) fun _ _ => pure)
      (freshBlocks_le C _ b (k := 5376) (by simp [Rate.Covers, Fee.rate, Fee.up]) (by decide)) x).mono (by dsimp only; omega)
  refine ⟨((run (Counts.pays_toPrf G F T N C) (top b (a := 0) (k := 14448) (fun _ => le_rfl) (by decide) (by decide)) ()).mono
      (by omega)).calls one,
    (tabled_le caps (fun _ => costs_drawn fun _ => costs_drawn fun _ => costs_add (m := 0) (costs_call _ le_rfl) fun _ => pure) _ _).calls one,
    (tabled_le caps (fun _ => costs_add (m := 0) (costs_call _ le_rfl) fun _ => costs_drawn fun _ => pure) _ _).calls one,
    blocks_le caps _,
    ((run (pays_late (m := 0) (pays_toLast caps) fun _ _ => costs_map (costs_sample _))
      (freshBlocks_le C _ b (k := 43008) (by simp [Rate.Covers, Fee.rate, Fee.up]) (by decide)) ()).mono
      (by dsimp only; omega)).calls one,
    fun m => lock_asks (Signer.setting caps) _ _, (unlock_le caps _).calls one,
    fun x => ((forger x).mono (by omega)).calls one, fun a t => ⟨?_, ?_⟩⟩
  · exact ((run (pays_late (m := 0) (pays_toKey caps) fun _ _ => pure)
      (freshBlocks_le C _ b (k := 5376) (by simp [Rate.Covers, Fee.rate, Fee.up]) (by decide)) (a, t)).mono
      (by dsimp only; omega)).calls one
  · exact (costs_le (forger _) (fun _ => costs_add (m := 0) (costs_add (digest H ..) fun _ =>
      costs_add (m := 0) (H _) fun _ => pure) fun _ => pure) (by omega)).calls one
theorem chosen_holds : Chosen := fun _ F T N A qH M b y => by
  have both {c : Move (scheme F T N) ⊕ Change → Bool} {c' : Keygen.Call dealt F T N → Bool} {n p q : ℕ}
      (h : ∀ i, Law.Calls c (A i) n) (same : ∀ x, c' (.inl x) = c x) (l : (c' (.inr ())).toNat ≤ p)
      (l' : ∀ z, (c' (.inl (.inl (.oracle z)))).toNat ≤ q) : Law.Calls c' (Keygen.chosen F T N A y) (p + (q + 1 * n)) := by
    refine Whole.Costs.calls (w := fun x => (c' x).toNat) ?_ fun _ => le_rfl
    unfold Keygen.chosen
    refine costs_add (costs_call _ l) fun _ => costs_add (costs_call _ (l' _)) fun _ => ?_
    refine costs_via (w := fun x => 1 * (c x).toNat) (fun x => ?_) (Whole.costs_of_calls (h _) fun _ => le_rfl)
    exact costs_call _ (by rw [same, one_mul])
  exact ⟨Law.calls_mono (both (p := 0) (q := 1) (fun i => (b i).1) (fun _ => rfl) le_rfl fun _ => le_rfl) (by omega),
    Law.calls_mono (both (p := 1) (q := 0) (fun i => (b i).2) (fun _ => rfl) le_rfl fun _ => le_rfl) (by omega)⟩
end Graupel.Flat.Tamper
