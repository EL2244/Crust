import Seed.Proof.EpochRealBase
import Seed.Proof.EpochRealTermsTools
/-! # What the outer layer and the reductions ask -/
noncomputable section
namespace Seed.EpochReal.World
open Classical Finset Common Seed.Keys Seed.KeysSim
variable {w : World} {β : Type} {N : ℕ} {v : w.Inner → ℕ}

/-- The calls to the session that the outer layer makes of its own, those for signatures if t holds. -/
def OwnAt (t : Prop) : w.SeedCall → Prop
  | .signed (.kem (.game (.standing ..))) | .signed (.kem (.game (.testTail ..))) | .signed (.kem (.game (.tail ..)))
  | .signed (.kem (.game (.bared _))) | .signed (.kem (.game (.tailPoint ..))) | .signed (.verifyKey _)
  | .signed (.vouch ..) => True
  | .signed (.sign ..) => t
  | _ => False
abbrev Own : w.SeedCall → Prop := OwnAt True
theorem OwnAt.own {x : w.SeedCall} (h : OwnAt False x) : Own x := by
  unfold Own OwnAt at *
  split at h <;> first | trivial | exact h.elim
/-- Weights: a for own calls to the session, b for the start, c and e for takeovers and erasures, d for calls passed
on. -/
structure Weights (v : w.Inner → ℕ) (a b c e : ℕ) (d : w.Call → ℕ) (t : Prop := True) : Prop where
  own : ∀ x, OwnAt t x → v (.seed x) ≤ a
  begin : ∀ r u h, v (.begin r u h) ≤ b
  corrupt : ∀ j, v (.keys (.act (.corrupt j))) ≤ c
  erase : ∀ j, v (.keys (.act (.erase j))) ≤ e
  sign : ∀ π m g, t → v (.sign π m g) = 0
  secret : ∀ π, v (.secret π) = 0
  seed : ∀ x, v (.seed x) ≤ d (.seed x)
  round : ∀ j x s g y, v (.keys (.act (.round j y))) ≤ d (.round j x s g)
  fix : ∀ t s, v (.keys (.act (.fix t))) ≤ d (.fix t s)
  look : ∀ x, ¬ (x matches .act _) → v (.keys x) ≤ d (.look x)
  sealed : ∀ x, v (.seal x) ≤ d (.seal x)
theorem costs_gather {Q : Type} {A : Q → Type} {v : Q → ℕ} {T : Finset Zp} (hT : #T ≤ N) (d : β)
    {g : Zp → Prog Q A β} {k : ℕ} (hg : ∀ j, Costs v (g j) k) : Costs v (gather T d g) (N * k) :=
  ((costs_mapM _ fun j => (hg j).map).mono (Nat.mul_le_mul_right _ (by rwa [length_toList]))).map

variable {a b c e : ℕ} {d : w.Call → ℕ} {t : Prop} (h : Weights v a b c e d t) (hN : ∀ s, #(w.p.committee s) ≤ N)
include h hN
theorem costs_standing (r : w.Run) : Costs v (standing r) (N * a) :=
  costs_gather (hN _) _ fun _ => (costs_call (h.own _ (by trivial))).map
theorem costs_follow (r : w.Run) : Costs v (follow r) (N * a + (2 * N * c + N * e)) := by
  refine (costs_standing h hN r).bind fun s => (costs_forM (fun x => v (.keys (.act x))) _
    fun x => (costs_call le_rfl).map).mono ?_
  have le : ∀ (D : Zp → Bool) (t : Zp → Phase.Act Zp w.τ) (k : ℕ), (∀ j, v (.keys (.act (t j))) ≤ k) →
      ((({j ∈ parties r | D j}.toList.map t).map fun x => v (.keys (.act x))).sum) ≤ N * k := fun D t k hk => by
    refine (List.sum_le_card_nsmul _ k fun y hy => ?_).trans ?_
    · simp only [List.mem_map] at hy
      obtain ⟨_, ⟨j, _, rfl⟩, rfl⟩ := hy
      exact hk j
    · simp only [List.length_map, length_toList, smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (hN _))
  have h1 := le (fun j => (s j).1) _ _ h.corrupt
  have h2 := le (fun j => (s j).2.1) _ _ h.erase
  have h3 := le (fun j => (s j).2.2.1) _ _ h.corrupt
  simp only [List.map_append, List.sum_append]
  linarith
theorem costs_front (h1 : 1 ≤ N) (x : w.Call) (ht : (x matches .round ..) → t) (s) :
    Costs v (front x s) (d x + (a * (2 * N + Fintype.card w.R) + b + 2 * N * c + N * e)) := by
  have f := costs_follow h hN
  rcases x with x | ⟨r, u⟩ | ⟨j, x, sg, g⟩ | ⟨t, sg⟩ | x | π | x
  · refine costs_ite (costs_pure _) (((costs_call (h.seed x)).bind fun _ => Costs.bind
      (a := N * a + (2 * N * c + N * e)) (b := 0) ?_ fun _ => costs_pure _).mono (by nlinarith))
    rcases s with ⟨_ | r, _⟩
    · exact costs_pure _
    · exact f r
  · refine costs_ite (costs_pure _) (((costs_standing h hN r).bind
      (b := a + ((Fintype.card w.R - 1) * a + (b + (N * a + (2 * N * c + N * e) + 0)))) fun _ =>
      costs_ite (costs_pure _)
        ((costs_call (h.own _ (by trivial))).bind fun _ => costs_ite (costs_pure _) (Costs.bind ?_ fun _ =>
          (costs_call (h.begin _ _ _)).bind fun _ => (f r).bind fun _ => costs_pure _))).mono ?_)
    · refine (costs_forM (fun _ => a) _ fun _ => (costs_call (h.own _ (by trivial))).map).mono ?_
      simp [card_erase_of_mem]
    · obtain ⟨n, hn⟩ : ∃ n, Fintype.card w.R = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨u⟩)).symm⟩
      rw [hn, Nat.add_sub_cancel]
      nlinarith
  · rcases s with ⟨_ | r, n⟩
    · exact costs_pure _
    refine ((costs_gather (k := a) (hN _) _ fun i => ?_).bind fun _ => (costs_call (h.round j x sg g _)).bind fun o =>
      Costs.bind (a := a) (b := 0) ?_ fun _ => costs_pure _).mono ?_
    · split
      · exact (costs_call (h.own _ (by trivial))).map
      all_goals exact costs_pure _
    · rcases o.join.join with _ | y
      · exact costs_pure _
      · change Costs v (signPost r j y g) a
        unfold signPost
        split
        · exact costs_call (h.own _ (ht rfl))
        · exact (costs_call ((h.sign _ _ _ (ht rfl)).trans_le (Nat.zero_le _))).map
        · exact costs_pure _
    · nlinarith
  · rcases s with ⟨_ | r, n⟩
    · exact costs_pure _
    refine Costs.mono (a := N * a + (N * a + d (.fix t sg))) ?_ (by nlinarith)
    refine Costs.bind (costs_gather (hN _) _ fun _ => ?_) fun _ => Costs.bind (costs_gather (hN _) _ fun _ => ?_)
      fun _ => ?_
    · exact costs_call (h.own _ (by trivial))
    · exact costs_call (h.own _ (by trivial))
    dsimp only
    split
    · exact Costs.bind (b := 0) (costs_call (h.fix t sg)).map fun _ => costs_pure _
    · exact costs_pure _
  · rcases x with _ | x | x | _ | _
    · exact costs_pure _
    all_goals exact (costs_call ((h.look _ (by exact Bool.false_ne_true)).trans (Nat.le_add_right _ _))).map
  · refine ((costs_call (h.own _ (by trivial))).bind (b := 0) fun _ => costs_ite
      (costs_call (h.secret π).le).map (costs_pure _)).mono (by nlinarith)
  · exact (costs_call ((h.sealed x).trans (Nat.le_add_right _ _))).map
omit h hN in
theorem costs_inner (h : Weights v a b c e d) (hN : ∀ s, #(w.p.committee s) ≤ N) (h1 : 1 ≤ N) {o : w.Call → Bool} {k m : ℕ}
    (hk : ∀ x, d x + (a * (2 * N + Fintype.card w.R) + b + 2 * N * c + N * e) ≤ k * (o x).toNat) {𝒜 : w.Adversary}
    (hm : 𝒜.Calls o m) : Costs v (inner 𝒜) (k * m) :=
  (costs_serve (fun x s => (costs_front h hN h1 x (fun _ => trivial) s).mono (hk x)) hm _).map
omit h
omit hN in
def signWeight : w.Inner → ℕ | .sign .. => 1 | _ => 0
/-- A round asks for one signature at most, and the outer layer asks for no other. -/
theorem costs_once (h1 : 1 ≤ N) (h : Weights v 0 0 0 0 d False) (hs : ∀ π m g, v (.sign π m g) ≤ 1)
    (hr : ∀ i o g, v (.seed (.signed (.sign i o g))) ≤ 1) (x s) :
    Costs v (front x s) (d x + (x matches .round ..).toNat) := by
  by_cases hx : (x matches .round ..)
  · obtain ⟨j, y, sg, g, rfl⟩ : ∃ j y sg g, x = .round j y sg g := by
      cases x <;> first | exact ⟨_, _, _, _, rfl⟩ | cases hx
    rcases s with ⟨_ | r, u⟩
    · exact costs_pure _
    refine Costs.mono (a := N * 0 + (d (.round j y sg g) + (1 + 0))) ((costs_gather (k := 0) (hN _) _ fun i => ?_).bind
      fun _ => Costs.bind (costs_call (h.round j y sg g _)) fun o => Costs.bind ?_ fun _ => costs_pure _) (by simp)
    · split
      · exact (costs_call (h.own _ (by trivial))).map
      all_goals exact costs_pure _
    · rcases o.join.join with _ | y
      · exact costs_pure _
      · change Costs v (signPost r j y g) 1
        unfold signPost
        split
        · exact costs_call (hr _ _ _)
        · exact (costs_call (hs _ _ _)).map
        · exact costs_pure _
  · exact (costs_front h hN h1 x hx s).mono (by simp)
theorem costs_signs (h1 : 1 ≤ N) (x : w.Call) (s) :
    Costs signWeight (front x s) (1 * (x matches .round ..).toNat) :=
  (costs_once (v := signWeight) (d := fun _ => 0) hN h1 ⟨fun _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ => le_rfl,
    fun _ => le_rfl, nofun, fun _ => rfl, fun _ => le_rfl, fun _ _ _ _ _ => le_rfl, fun _ _ => le_rfl,
    fun _ _ => le_rfl, fun _ => le_rfl⟩ (fun _ _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _) x s).mono (by simp)
theorem toEuf_calls (h1 : 1 ≤ N) (seeds : Bool) (π : w.Pr) {𝒜 : w.Adversary} {n : ℕ}
    (hn : 𝒜.Calls (· matches .round ..) n) : (toEuf seeds π 𝒜).Calls (fun _ => true) (n + 1) := by
  have k := costs_signs hN h1
  refine Prog.Calls.bind_le (a := 1) (b := n) (Prog.Calls.call_one _) (fun key => .sample_bind fun y =>
    Prog.Calls.bind_le (a := 1 * n) (b := 0) (Prog.Calls.serve (k := 1) (fun x s => ?_) hn _) (fun _ => trivial)
      (by omega)) (by omega)
  refine .map ((k x _).serve (fun u t => ?_) _)
  cases u with
  | sign ρ m c =>
    dsimp only
    split
    · exact (Prog.Calls.call_one _).map
    · trivial
  | _ => trivial
omit hN

/-! ## Calls to the phase's game -/
/-- The weight of an inner call under a mark on calls to the phase. -/
def keysWeight (o : w.KeysCall → Bool) : w.Inner → ℕ | .keys x => (o x).toNat | _ => 0
theorem toOpen_calls (o : w.KeysCall → Bool) {o' : KeysOpen.Call w.Lb w.keys w.Dg → Bool}
    (h1 : ∀ x, o' (.play x) = o x) (h2 : ∀ θ u, o' (.begin θ u) = false) (h3 : ∀ x, o' (.seal x) = false) (seeds : Bool)
    {𝒜 : w.Adversary} {m : ℕ} (hm : Costs (keysWeight o) (inner 𝒜) m) : (toOpen seeds 𝒜).Calls o' m := by
  refine .sample_bind fun y => .map (hm.serve (fun u xs => ?_) _)
  cases u with
  | begin r u a => exact (Prog.Calls.call_zero (h2 _ _) _).map
  | keys x => exact ((Prog.Calls.call _).mono (congrArg Bool.toNat (h1 x)).le).map
  | «seal» x => exact (Prog.Calls.call_zero (h3 _) _).map
  | _ => trivial

theorem open_all (hN : ∀ s, #(w.p.committee s) ≤ N) (h1 : 1 ≤ N) (seeds : Bool) {𝒜 : w.Adversary} {q : ℕ}
    (hq : 𝒜.Calls (fun _ => true) q) : (toOpen seeds 𝒜).Calls (· matches .play _) ((3 * N + 1) * q) :=
  toOpen_calls (fun _ => true) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) seeds
    (costs_inner (a := 0) (b := 0) (c := 1) (e := 1) (d := fun _ => 1) ⟨fun _ _ => le_rfl, fun _ _ _ => le_rfl,
      fun _ => le_rfl, fun _ => le_rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => Nat.zero_le _,
      fun _ _ _ _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ => Nat.zero_le _⟩ hN h1
      (fun _ => by simp only [Bool.toNat_true]; omega) hq)
theorem open_rounds (hN : ∀ s, #(w.p.committee s) ≤ N) (h1 : 1 ≤ N) (seeds : Bool) {𝒜 : w.Adversary} {n : ℕ}
    (hn : 𝒜.Calls (· matches .round ..) n) : (toOpen seeds 𝒜).Calls (· matches .play (.act (.round ..))) n := by
  refine toOpen_calls (· matches .act (.round ..)) (fun x => ?_) (fun _ _ => rfl) (fun _ => rfl) seeds (one_mul n ▸
    costs_inner (a := 0) (b := 0) (c := 0) (e := 0) (k := 1) (d := fun x => (x matches .round ..).toNat)
      ⟨fun _ _ => le_rfl, fun _ _ _ => le_rfl,
      fun _ => le_rfl, fun _ => le_rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => Nat.zero_le _,
      fun _ _ _ _ _ => le_rfl, fun _ _ => Nat.zero_le _, fun x hx => ?_, fun _ => Nat.zero_le _⟩ hN h1
      (fun _ => by simp) hn)
  · rcases x with (_ | _ | _ | _) | _ | _ | _ | _ <;> rfl
  · rcases x with (_ | _ | _ | _) | _ | _ | _ | _ <;> first | exact absurd rfl hx | exact Nat.zero_le _

/-! ## Calls to the session's game -/
/-- The weight of an inner call under a mark on calls to the session that gives own calls a at most. -/
def seedWeight (o : w.SeedCall → Bool) (a : ℕ) : w.Inner → ℕ
  | .seed x => (o x).toNat | .begin .. => Fintype.card w.R * a | .keys (.act (.corrupt _)) => a | _ => 0
variable {κ : Phase.Real.Code w.keys.keys w.Dg} {x : w.Fixed} {ψ : w.Pr → w.Ss} {o : w.SeedCall → Bool}
theorem onSim_calls (q : (sim x).Adversary w.Lb β) : (onSim x q).Calls (Sum.elim o fun _ => false) 0 := by
  induction q with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask y k ih => exact ⟨le_rfl, ih⟩
theorem middle_calls (ho : ∀ y, OwnAt False y → (o y).toNat ≤ a) (u s) :
    (middle κ x ψ u s).Calls (Sum.elim o fun _ => false) (seedWeight o a u) := by
  have ask : ∀ y, OwnAt False y → (askSeed x y).Calls (Sum.elim o fun _ => false) a := fun y hy =>
    (Prog.Calls.call _).mono (ho y hy)
  rcases u with y | ⟨r, u, b⟩ | y | y | _ | _
  · exact (Prog.Calls.call _).map
  · refine .bind_le (a := Fintype.card w.R * a) (b := 0 + 0) (Costs.calls ((costs_mapM (k := a) _ fun v => ?_).mono
      (by simp))) (fun _ => (onSim_calls _).bind fun _ => .pure _ 0) le_rfl
    refine (Costs.map (costs_ite ?_ ?_)).map <;> exact costs_call (ho _ (by trivial))
  · rcases s with ⟨_ | ⟨r, T⟩, L⟩
    · trivial
    refine .bind_le (b := 0) (a := seedWeight o a (.keys y)) ?_ (fun _ => (onSim_calls _).map) le_rfl
    rcases y with (j | _ | _ | _) | _ | _ | _ | _
    · exact (ask _ (by trivial)).map
    all_goals trivial
  · exact (onSim_calls _).map
  all_goals trivial
theorem toSession_calls (ho : ∀ y, OwnAt False y → (o y).toNat ≤ a) (own : Bool) {𝒜 : w.Adversary} {m : ℕ}
    (hm : Costs (seedWeight o a) (inner 𝒜) m) : (toSession κ ψ own 𝒜).Calls o m := by
  refine .sample_bind fun x => .sample_bind fun z => .sample_bind fun g => .map (one_mul m ▸ Prog.Calls.serve (k := 1)
    (o := Sum.elim o fun _ => false) (fun u σ => ?_) (hm.serve (middle_calls ho) _).map _)
  cases u with
  | inl y => exact ((Prog.Calls.call _).mono (one_mul _).ge).map
  | inr y => trivial
include hN
theorem session_all (h1 : 1 ≤ N) (own : Bool) {𝒜 : w.Adversary} {q : ℕ} (hq : 𝒜.Calls (fun _ => true) q) :
    (toSession κ ψ own 𝒜).Calls (fun _ => true) ((4 * N + 2 * Fintype.card w.R + 1) * q) :=
  toSession_calls (a := 1) (fun _ _ => le_rfl) own (costs_inner (a := 1) (b := Fintype.card w.R) (c := 1) (e := 0)
    (d := fun _ => 1) ⟨fun _ _ => le_rfl, fun _ _ _ => (mul_one _).le, fun _ => le_rfl, fun _ => le_rfl,
      fun _ _ _ _ => rfl, fun _ => rfl, fun _ => le_rfl, fun _ _ _ _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
      fun x _ => by rcases x with (_ | _ | _ | _) | _ | _ | _ | _ <;> first | exact le_rfl | exact Nat.zero_le _,
      fun _ => Nat.zero_le _⟩ hN h1 (fun _ => by simp only [Bool.toNat_true]; omega) hq)
/-- A mark that no own call meets is passed on one for one. -/
theorem session_some (h1 : 1 ≤ N) (own : Bool) (ho : ∀ y, Own y → o y = false) {o' : w.Call → Bool}
    (ho' : ∀ y, o' (.seed y) = o y) {𝒜 : w.Adversary} {m : ℕ} (hm : 𝒜.Calls o' m) : (toSession κ ψ own 𝒜).Calls o m :=
  toSession_calls (a := 0) (fun y hy => by simp [ho y hy.own]) own (one_mul m ▸ costs_inner (a := 0) (b := 0) (c := 0)
    (e := 0) (d := fun x => (o' x).toNat) (k := 1) ⟨fun y hy => by simp [seedWeight, ho y hy], fun _ _ _ => le_rfl,
      fun _ => le_rfl, fun _ => le_rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun y => by simp [seedWeight, ho'],
      fun _ _ _ _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
      fun x _ => by rcases x with (_ | _ | _ | _) | _ | _ | _ | _ <;> exact Nat.zero_le _,
      fun _ => Nat.zero_le _⟩ hN h1 (fun _ => by simp) hm)
/-- The calls of the session that may ask for a signature. -/
def signs : w.SeedCall → Bool | .signed (.round ..) | .signed (.sign ..) => true | _ => false
omit hN in
def asks : w.Call → Bool | .seed x => signs x | .round .. => true | _ => false
theorem session_signs (h1 : 1 ≤ N) (own : Bool) {𝒜 : w.Adversary} {q : ℕ} (hq : 𝒜.Calls asks q) :
    (toSession κ ψ own 𝒜).Calls signs q := by
  have no : ∀ y : w.SeedCall, OwnAt False y → (signs y).toNat ≤ 0 := fun y h => by
    unfold OwnAt at h
    split at h <;> first | exact le_rfl | exact h.elim
  refine toSession_calls (a := 0) no own (one_mul q ▸ (costs_serve (k := 1) (fun x s => (costs_once
    (d := fun | .seed y => (signs y).toNat | _ => 0) hN h1 ⟨no, fun _ _ _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl,
      nofun, fun _ => rfl, fun y => le_rfl, fun _ _ _ _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
      fun x _ => by rcases x with (_ | _ | _ | _) | _ | _ | _ | _ <;> exact Nat.zero_le _, fun _ => Nat.zero_le _⟩
    (fun _ _ _ => Nat.zero_le _) (fun _ _ _ => le_rfl) x s).mono (by cases x <;> simp [asks])) hq _).map)
end Seed.EpochReal.World
