import MoulinMajority.Proof.RealYCount
import MoulinMajority.Proof.RealYCountRecsMoves
import MoulinMajority.Proof.SharpJoin
import MoulinMajority.WithoutKeyFile.Proof.Combined.Plan
open Common Common.Hop MoulinMajority.Byte MoulinMajority.Linking MoulinMajority.Linking.Count
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes.Count
open Classical Finset Shared.Games Moulin.Proof MoulinMajority.WithoutKeyFile MoulinMajority.ByteMove MoulinMajority.ByteMove.YCount Common
open Common (Layer Gains Sends onBelow Nothing)
open Common.Hop (calls_add calls_le calls_one)
open Moulin.Proof.Box (Ora X)

section Own
variable {I Q α' I' Q' α'' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α' I' R' α'') (o : Q → Bool)
  (c : Q' ⊕ L.Z → Bool) (Inv : L.σ → Prop) (ρ : L.σ → ℕ) (w : ℕ)
  (host : ∀ x s, o x = false → Inv s → Law.Spends c (L.host x s) w fun y _ => Inv y.2 ∧ ρ y.2 ≤ ρ s + 1)
  (last : ∀ a s, Inv s → Law.Calls c (L.last a s) (2 * ρ s ^ 2 + 1))
include host last
theorem mine_sq (p : Prog Q R α') :
    ∀ m s n, Law.Calls (!o ·) p m → Inv s → w * m + 2 * (ρ s + m) ^ 2 + 1 ≤ n → L.Mine o c p s n := by
  induction p with
  | ret a =>
    intro m s n _ i l
    refine Law.calls_mono (last a s i) ?_
    have : ρ s ^ 2 ≤ (ρ s + m) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right _ _) 2
    generalize ρ s ^ 2 = A at *; generalize (ρ s + m) ^ 2 = B at *; generalize w * m = C at *
    omega
  | draw q k ih => intro m s n h i l b hb; exact ih b m s n (h b hb) i l
  | ask x k ih =>
    intro m s n h i l
    unfold Layer.Mine
    split_ifs with hx
    · intro r; exact ih r m s n (by simpa [hx] using h.2 r) i l
    · have hx' : o x = false := by simpa using hx
      have hm : 1 ≤ m := by simpa [hx'] using h.1
      obtain ⟨m1, rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [Nat.mul_succ] at l
      refine Pass.spends_up (host x s hx' i) (by omega) fun r m' m'' ⟨i', le⟩ e => ?_
      refine ih r.1 m1 r.2 m'' (by simpa [hx'] using h.2 r.1) i' ?_
      have e2 : (ρ r.2 + m1) ^ 2 ≤ (ρ s + (m1 + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      generalize w * m1 = C at *; generalize (ρ r.2 + m1) ^ 2 = A at *; generalize (ρ s + (m1 + 1)) ^ 2 = B at *
      omega
theorem own_sq (first : ∀ i, Law.Spends c (L.first i) 0 fun y _ => Inv y.2 ∧ ρ y.2 = 0) (A : I → Prog Q R α') (M : ℕ)
    (hM : Sends o A M) : L.Own o c A (w * M + 2 * M ^ 2 + 1) := fun i =>
  Pass.spends_up (first i) (Nat.zero_le _) fun y m m' ⟨iy, ry⟩ e =>
    mine_sq L o c Inv ρ w host last (A y.1) M y.2 m' (hM y.1) iy (by rw [ry, zero_add]; omega)
end Own

variable {G : Setup} {α β : Type} (k : Kit G)
abbrev Last (G : Setup) := Prog (Vault G ⊕ Empty) (Two Vault.Reply Nothing)
abbrev wireOf (l : α → Wires G → Last G β) : Layer (Party G → Bytes) (Reply (G := G)) α (Party G → Bytes) (Vault.Reply (G := G)) β :=
  { wire k α with last := l }
def Light (l : α → Wires G → Last G β) : Prop := ∀ a s, Law.Calls (onBelow Vault.isOra) (l a s) 0 ∧
  Law.Calls (onBelow (!Vault.isOra ·)) (l a s) (2 * s.stored.length ^ 2 + 1) ∧
  WSpends (Sum.elim Count.weight fun _ => 0) (l a s) (2 * s.stored.length ^ 2 + 1) fun _ _ => True
theorem start (pk : Party G → Bytes) : Count.Inv { pk := pk } ∧ ({ pk := pk } : Wires G).stored.length = 0 := ⟨fun _ m => (nomatch m), rfl⟩
variable (hk : k.Ok) {l : α → Wires G → Last G β} (hl : Light l) {A : ByteAdversary G α} {v : Gains} {M : ℕ}
  (hM : Sends isOra A M)
include hk hl hM
theorem low_sends : Sends Low.isOra ((vault false (Party G → Bytes) β).run ((wireOf k l).run A)) (2 ^ 29 * M + 2 * M ^ 2 + 1) := by
  have own := own_sq ((wireOf k l).comp (vault false (Party G → Bytes) β)) isOra (onBelow (!Low.isOra ·))
    (fun s => Count.Inv s.1) (fun s => s.1.stored.length) (2 ^ 29) (fun x s hx i => ?_) (fun a s _ => ?_) (fun pk => by exact start pk) A M hM
  · have P : (wireOf k l).Profile isOra Vault.isOra (2 * ·) := wire_profile k α
    have p := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ P).2.2 _ _ _ _ _ _ _ (vault_profile (G := G) false (Party G → Bytes) β)
    rw [← tools.composes]
    exact (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ p).2.1 A _ own
  · refine Law.spends_map.2 (spends_serve_inner (vault false _ β) _ Count.weight
      (fun y t => Law.calls_map.2 (calls_via_inl _ _ _ (vault_calls false y)))
      (P := fun a : x.Reply × Wires G => Count.Inv a.2 ∧ a.2.stored.length ≤ s.1.stored.length + 1) s.2
      (wspends_ends (wspends_via Count.weight ((answer_costs hk.1 x (by simp [hx]) s.1 i).weigh Count.weight 1 1 (2 ^ 16)
        (fun v o => ?_) (fun v _ e => ?_) (fun v l e h => ?_) (by norm_num))) (ends_via _ (answer_recs k x hx s.1))))
    · cases v <;> first | exact le_rfl | cases o
    · cases v <;> first | exact le_rfl | cases e
    · have := partners_le h.1 l.party; obtain ⟨h1, -, h3, h4⟩ := h
      cases v <;> cases e <;> simp only [Count.weight] <;> omega
  · have h := spends_serve_inner (vault (G := G) false (Party G → Bytes) β) (!Low.isOra ·) Count.weight
      (fun y t => Law.calls_map.2 (calls_via_inl _ _ _ (vault_calls false y))) (P := fun _ => True) s.2 (hl a s.1).2.2
    exact calls_le (m := 0) (Law.calls_iff.2 h) (fun _ => trivial) (by omega)
theorem wire_counts (hv : v.Bounds isOra A) {N : ℕ} (hN : M ≤ N) (last : β → State G → X Bool) :
    let C := ((wireOf k l).comp ((vault false (Party G → Bytes) β).comp (core last))).run A
    (v.under (2 * ·) (2 ^ 3 * (N + 2))).Bounds Vault.isOra ((wireOf k l).run A) ∧
    Sends Vault.isOra ((wireOf k l).run A) (6007 * M + 2 * M ^ 2 + 1) ∧
    (((v.under (2 * ·) (2 ^ 3 * (N + 2))).under id 0).under (max · 1) 0).Bounds Sec.isOra C ∧
    Sends Sec.isOra C (2 ^ 29 * M + 2 * M ^ 2 + 3) := by
  have P : (wireOf k l).Profile isOra Vault.isOra (2 * ·) := wire_profile k α
  have P1 := tools.passes _ _ _ _ _ _ _ _ _ _ _ _ P
  have S := wire_steps (α := α) k hk Vault.isOra 1 0 0 (2 ^ 3) (fun _ _ => Bool.toNat_le _) (fun v o _ => by simp [o])
    (fun v l e _ => by cases v <;> first | rfl | cases e) (by norm_num)
  have o := tools.owns _ _ _ _ _ _ _ _ (wireOf k l) isOra (onBelow Vault.isOra) A M hM
  have B1 := P1.1 ⟨{ pk := fun _ => [] }⟩ A v (2 ^ 3 * (N + 2)) (o.2.2 _ _ (by omega)
    (o.1 Count.Inv (2 ^ 3) ⟨S.first, S.host, fun a s _ => Law.calls_mono (hl a s).1 (Nat.zero_le _)⟩)) hv
  have S' := wire_steps (α := α) k hk (!Vault.isOra ·) 1 1 1 6007 (fun _ _ => Bool.toNat_le _) (fun _ _ _ => Bool.toNat_le _)
    (fun _ _ _ _ => Bool.toNat_le _) (by norm_num)
  have S1 := P1.2.1 A _ (own_sq (wireOf k l) isOra (onBelow (!Vault.isOra ·)) Count.Inv (fun s => s.stored.length) 6007
    (fun x s hx i => spends_ends (S'.host x s (by simp [hx]) i) (ends_via _ (answer_recs k x hx s)))
    (fun a s _ => (hl a s).2.1) (fun pk => by exact start pk) A M hM)
  have B2 := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (vault_profile (G := G) false (Party G → Bytes) β)).1 ⟨()⟩
    ((wireOf k l).run A) _ 0 (own_zero (vault_steps (G := G) false _ β) _) B1
  have P3 := tools.passes _ _ _ _ _ _ _ _ (core last) Low.isOra Sec.isOra (max · 1) (core_profile last)
  have B3 := P3.1 ⟨GameState.init⟩ _ _ 0 (own_zero (core_steps last) _) B2
  have S3 := P3.2.1 _ _ ((tools.owns _ _ _ _ _ _ _ _ (core last) Low.isOra _ _ _ (low_sends k hk hl hM)).1 _ _
    (core_steps_msgs last))
  intro C
  have e : C = (core last).run ((vault (G := G) false _ β).run ((wireOf k l).run A)) := by
    unfold C; rw [tools.composes, tools.composes]
  exact ⟨B1, S1, e ▸ B3, e ▸ fun i => Law.calls_mono (S3 i) (by omega)⟩
omit hk hl hM

theorem probe_light : Light fun (_ : α) (s : Wires G) => probe s := fun _ s =>
  ⟨probe_calls0 _ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) s, Law.calls_mono (probe_calls2 s) (Nat.le_succ _),
    wspends_up (probe_wspends s) (Nat.le_succ _)⟩
abbrev both (o : α) (s : Wires G) : Last G (α × Bool) :=
  .ask (.inl .look) fun y => (fun b => (o, b || decide (¬ ByteMove.Matches s y.2))) <$> probe s
theorem both_light : Light (both (G := G) (α := α)) := fun _ s =>
  ⟨⟨le_rfl, fun _ => Law.calls_map.2 (probe_calls0 _ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) s)⟩,
    ⟨Nat.le_add_left 1 _, fun _ => Law.calls_map.2 (probe_calls2 s)⟩,
    ⟨Nat.le_add_left 1 _, fun _ => wspends_map'.2 (probe_wspends s)⟩⟩
theorem probe_obeys (s : Wires G) (m) : Fairly.Obeys (Fairly.onVault.side Nothing) m (probe s) fun _ _ => True := by
  refine Fairly.Obeys.bind (p := fresh 64) (P := fun _ _ => True) (fun _ _ => trivial) fun u m _ => ?_
  refine Fairly.Obeys.bind (p := List.mapM _ _) (P := fun _ _ => True) ?_ fun _ _ _ => trivial
  induction (s.stored ×ˢ s.stored).filter fun p => SameKey p.1 p.2 generalizing m with
  | nil => trivial
  | cons p l ih =>
    rw [List.mapM_cons]
    exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => (ih _).bind fun _ _ _ => trivial⟩⟩
theorem both_fair (last : α × Bool → State G → X Bool) (A : ByteAdversary G α) (pk) :
    Fair [] (((wireOf k both).comp ((vault false (Party G → Bytes) _).comp (core last))).run A pk) :=
  fair_last k both (fun _ s _ => ⟨trivial, fun _ _ => (probe_obeys s _).bind fun _ _ _ => trivial⟩) last A pk
end MoulinMajority.WithoutKeyFile.OnBytes.Count
namespace MoulinMajority.WithoutKeyFile.OnBytes
open MoulinMajority.WithoutKeyFile.OnBytes.Count
theorem counted : Counted := fun G k α last B v M ok hv hM => by
  obtain ⟨-, -, u, s⟩ := wire_counts k ok both_light hM hv (N := big M) (by unfold big; omega) fun o s => (o.2 || ·) <$> last o.1 s
  have l : 2 ^ 29 * M + 2 * M ^ 2 + 3 ≤ 2 ^ 30 * (big M + 2) := by
    unfold big
    generalize M ^ 2 = Q
    omega
  exact ⟨both_fair k _ B, u, fun i => Law.calls_mono (s i) l⟩
end MoulinMajority.WithoutKeyFile.OnBytes
