import MoulinHelped.Proof.LinkCountWalk
import MoulinHelped.Proof.LinkCountZero
open Common.Hop
noncomputable section
namespace MoulinHelped.Linking.Count
open Classical Finset Shared.Games Moulin.Proof MoulinHelped MoulinHelped.Byte
open Common (Layer Gains Sends onBelow)
open Common.Hop (calls_add calls_le calls_one)
open Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

theorem spends_via {Q Z : Type} {R : Q → Type} {V : Z → Type} (c : Q → Bool) {p : Prog Q R β} {n : ℕ} {P : β → ℕ → Prop}
    (h : WSpends (fun x => (c x).toNat) p n P) :
    Law.Spends (onBelow c) (p.via fun y => (.ask (.inl y) .ret : Prog (Q ⊕ Z) (Two R V) (R y))) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem wspends_via {Q Z : Type} {R : Q → Type} {V : Z → Type} (w : Q → ℕ) {p : Prog Q R β} {n : ℕ} {P : β → ℕ → Prop}
    (h : WSpends w p n P) : WSpends (Sum.elim w fun _ => 0) (p.via fun y => (.ask (.inl y) .ret : Prog (Q ⊕ Z) (Two R V) (R y))) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem wire_steps (k : Kit G) (hk : k.Ok) (c : Vault G → Bool) (x y z w : ℕ) (h1 : ∀ v, Vault.isOra v → (c v).toNat ≤ x)
    (h2 : ∀ v, ¬ Vault.isOra v → named v = none → (c v).toNat ≤ y) (h3 : ∀ v l, named v = some l → Small l → (c v).toNat ≤ z)
    (l : 1 * x + 6000 * y + 7 * z ≤ w) : (wire k α).Steps ByteMove.isOra (onBelow c) Inv w :=
  ⟨fun _ _ m => (nomatch m), fun v s o i => spends_via c ((answer_costs hk.1 v o s i).weigh _ x y z h1 h2 h3 l), fun _ _ _ => trivial⟩
theorem wire_own_ora (k : Kit G) (hk : k.Ok) (A : ByteAdversary G α) (M : ℕ) (hM : Sends ByteMove.isOra A M) :
    (wire k α).Own ByteMove.isOra (onBelow Vault.isOra) A (2 ^ 3 * (M + 2)) :=
  (tools.owns _ _ _ _ _ _ _ _ (wire k α) _ _ A M hM).1 _ _ (wire_steps k hk _ 1 0 0 _ (fun _ _ => Bool.toNat_le _)
    (fun v o _ => by simp [o]) (fun v l e _ => by cases v <;> first | rfl | cases e) (by norm_num))
theorem wire_own_msgs (k : Kit G) (hk : k.Ok) (A : ByteAdversary G α) (M : ℕ) (hM : Sends ByteMove.isOra A M) :
    (wire k α).Own ByteMove.isOra (onBelow (!Vault.isOra ·)) A (2 ^ 13 * (M + 2)) :=
  (tools.owns _ _ _ _ _ _ _ _ (wire k α) _ _ A M hM).1 _ _ (wire_steps k hk _ 1 1 1 _ (fun _ _ => Bool.toNat_le _)
    (fun _ _ _ => Bool.toNat_le _) (fun _ _ _ _ => Bool.toNat_le _) (by norm_num))

section Low
variable {c : StepCall G ⊕ SecretCall G → Bool}
theorem calls_mapM {ι γ : Type} {f : ι → Low G γ} {n : ℕ} (h : ∀ i, Law.Calls c (f i) n) (L : List ι) :
    Law.Calls c (L.mapM f) (L.length * n) := by
  induction L with
  | nil => trivial
  | cons i L ih => rw [List.mapM_cons]; exact calls_le (h i) (fun _ => calls_add (m := 0) ih fun _ => trivial) (by simp [Nat.succ_mul]; omega)
theorem calls_two {γ δ ε : Type} {p : Low G γ} {q : Low G δ} (f : γ → δ → ε) {n m : ℕ} (h : Law.Calls c p n) (h' : Law.Calls c q m) :
    Law.Calls c (f <$> p <*> q) (n + m) :=
  calls_add (p := f <$> p) (f := fun g => g <$> q) (Law.calls_map.2 h) fun _ => Law.calls_map.2 h'
theorem one_safely (x : SecretCall G) : Law.Calls c (safely x) 1 := calls_one (Sum.inr x : StepCall G ⊕ SecretCall G)
theorem one_bare (x : StepCall G) : Law.Calls c (bare x) 1 := calls_one (Sum.inl x : StepCall G ⊕ SecretCall G)
theorem uses_length : uses.length = 38 := by rw [uses, Finset.length_toList]; rfl
theorem arc_calls (l : Link G) (o i j : Party G) : Law.Calls c (l.streamsFor o i j) 76 := by
  unfold Link.streamsFor
  refine calls_le (m := 0) (calls_mapM (n := 1 + 1) (fun u => calls_two _ ?_ ?_) _) (fun _ => trivial) (by rw [uses_length])
  all_goals
    dsimp only
    split_ifs
    exacts [one_safely _, one_safely _, trivial]
theorem seeds_calls (ideal : Bool) (l : Link G) (L : List ℕ) (d : ℕ → Pair) : Law.Calls c (l.discloseSeeds ideal L d) L.length :=
  Law.calls_map.2 (Law.calls_mono (calls_mapM (n := 1) (fun _ => by exact one_safely _) L) (by omega))
theorem pads_calls (ideal : Bool) (l : Link G) : Law.Calls c (l.pads ideal) (l.task.partyList.length * 2) := by
  refine Law.calls_map.2 (Law.calls_mono (calls_mapM (n := 1 + 1) (fun _ => calls_two _ (one_safely _) (one_safely _)) _) ?_)
  refine Nat.mul_le_mul_right _ ((List.length_filter_le ..).trans ?_)
  rw [length_sort]; exact card_erase_le.trans keepers_le
theorem repad_calls (ideal : Bool) (l : Link G) : Law.Calls c (l.repad ideal) (l.task.partyList.length * 4) := by
  have two (y j) : Law.Calls c (l.signed y j) (1 + 1) := calls_two _ (one_safely _) (one_safely _)
  refine Law.calls_map.2 (Law.calls_mono (calls_mapM (n := 2 + 2) (fun j => calls_add (two _ j) fun _ => Law.calls_map.2 ?_) _) ?_)
  · split_ifs; exacts [two _ j, trivial]
  · rw [Task.partyList, length_sort, length_sort]; exact Nat.mul_le_mul_right _ card_erase_le
def weight : Vault G → ℕ
  | .step l .. => (l.task.partyList ++ l.task.receiverList).length * 152 + l.seeds.length + 2
  | .abort l => 1 + (l.seeds.length + (l.task.partners l.party).length) | .audit l _ => #l.audited
  | .fastSign l .. => (l.task.partyList ++ l.task.receiverList).length * 2 + 1 | .owed l => l.task.partyList.length * 4 | _ => 1
theorem vault_calls (ideal : Bool) (x : Vault G) : Law.Calls c (x.answer ideal) (weight x) := by
  cases x with
  | ora z => exact one_bare _
  | count => exact Law.calls_map.2 (one_bare _)
  | look => exact Law.calls_map.2 (one_bare _)
  | start j t => exact one_bare _
  | sign c ts msg => exact one_bare _
  | peek c r => exact one_bare _
  | owed l => exact repad_calls ..
  | fastSign l c ts msg => exact calls_le (m := 1) (pads_calls ..) (fun _ => one_bare _) (by simp only [weight, List.length_append]; omega)
  | sec y free => exact one_safely _
  | step l r p =>
    show Law.Calls _ (l.runBelow.elim _ _) _
    rcases l.runBelow with e | e
    · refine calls_le (m := l.seeds.length + 2) (calls_mapM (n := 76 + 76) (fun j => calls_two _ (arc_calls ..) (arc_calls ..)) _)
        (fun _ => ?_) (by
          have := (List.length_filter_le (fun j => decide (l.n = 1 ∧ (¬ ideal ∨ j ∈ G.corrupt ∨ j ∈ l.apart))) _).trans
            (List.length_erase_le (l := l.task.partyList ++ l.task.receiverList) (a := l.party))
          simp only [weight]; omega)
      have u := calls_mapM (c := c) (fun y : ℕ × ℕ => one_safely (.dither y.1 (l.dither y.2) l.task.roundingRow)) l.seeds.zipIdx
      rw [List.length_zipIdx, Nat.mul_one] at u
      dsimp only
      split_ifs
      · exact calls_add u fun _ => calls_le (n := 1) (m := 1) (one_safely _) (fun _ => by exact one_bare _) le_rfl
      · exact calls_le (m := 1) u (fun _ => by exact one_bare _) (by omega)
      · exact calls_le (n := 0) (m := 2) trivial (fun _ => calls_le (n := 1) (m := 1) (one_safely _) (fun _ => by exact one_bare _) le_rfl) (by omega)
      · exact Law.calls_mono (one_bare _) (by omega)
    · dsimp only [Sum.elim_inr]; split_ifs
      · exact calls_le (m := 1) (pads_calls ..) (fun _ => one_bare _) (by simp only [weight, List.length_append]; omega)
      · exact Law.calls_mono (one_bare _) (by simp only [weight]; omega)
  | abort l =>
    show Law.Calls _ (match l.runBelow with | .inl e => _ | _ => _) _
    rcases l.runBelow with e | e
    · refine calls_add (one_bare _) fun y => ?_
      rcases y with _ | _ | _ | ⟨keys, d⟩ <;> try trivial
      exact Law.calls_mono (calls_two _ (seeds_calls ..) (Law.calls_map.2 (calls_mapM (n := 1) (fun _ => by exact one_safely _) _))) (by simp)
    · trivial
  | audit l b => exact Law.calls_mono (seeds_calls ..) (by simp [weight])
end Low
theorem low_steps (ideal : Bool) (k : Kit G) (hk : k.Ok) : ((wire k α).comp (vault ideal (Party G → Bytes) α)).Steps ByteMove.isOra
    (onBelow (!Low.isOra ·)) (fun s => Inv s.1) (2 ^ 29) := by
  refine ⟨fun _ _ m => (nomatch m), fun x s o i => Law.spends_map.2 ?_, fun _ _ _ => trivial⟩
  refine spends_serve_inner (vault ideal _ α) _ weight (fun y t => Law.calls_map.2 (calls_via_inl _ _ _ (vault_calls ideal y))) s.2
    (wspends_via weight ((answer_costs hk.1 x o s.1 i).weigh weight 1 1 (2 ^ 16) (fun v o => ?_) (fun v _ e => ?_) (fun v l e h => ?_)
      (by norm_num)))
  · cases v <;> first | exact le_rfl | cases o
  · cases v <;> first | exact le_rfl | cases e
  · have := partners_le h.1 l.party; obtain ⟨h1, -, h3, h4⟩ := h
    rw [List.length_append] at h1
    cases v <;> cases e <;> simp only [weight, List.length_append] <;> omega
theorem low_sends (ideal : Bool) (k : Kit G) (hk : k.Ok) (A : ByteAdversary G α) (M : ℕ) (hM : Sends ByteMove.isOra A M) :
    Sends Low.isOra ((vault ideal (Party G → Bytes) α).run ((wire k α).run A)) (2 ^ 29 * (M + 2)) := by
  have p := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (wire_profile k α)).2.2 _ _ _ _ _ _ _ (vault_profile (G := G) ideal (Party G → Bytes) α)
  rw [← tools.composes]
  exact (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ p).2.1 A _
    ((tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 _ _ (low_steps ideal k hk))
end MoulinHelped.Linking.Count
namespace MoulinHelped.Linking
open Classical Shared.Games Moulin.Proof MoulinHelped MoulinHelped.Byte MoulinHelped.Linking.Count Common
theorem counts : Counts := by
  intro G k α last hk A v M hv hM
  have P1 := tools.passes _ _ _ _ _ _ _ _ (wire k α) ByteMove.isOra Vault.isOra (2 * ·) (wire_profile k α)
  have B1 := P1.1 ⟨{ pk := fun _ => [] }⟩ A v _ (wire_own_ora k hk A M hM) hv
  have S1 := P1.2.1 A _ (wire_own_msgs k hk A M hM)
  have P2 := tools.passes _ _ _ _ _ _ _ _ (vault (G := G) false (Party G → Bytes) α) (Vault.isOra (G := G))
    (Low.isOra (G := G)) id (vault_profile (G := G) false _ α)
  have B2 := P2.1 ⟨()⟩ ((wire k α).run A) _ 0 (own_zero (vault_steps (G := G) false _ α) _) B1
  have P3 := tools.passes _ _ _ _ _ _ _ _ (core last) Low.isOra Sec.isOra (max · 1) (core_profile last)
  have B3 := P3.1 ⟨GameState.init⟩ ((vault (G := G) false _ α).run ((wire k α).run A)) _ 0 (own_zero (core_steps last) _) B2
  have e : (above k last).run A = (core last).run ((vault (G := G) false _ α).run ((wire k α).run A)) := by
    unfold above
    rw [tools.composes, tools.composes]
  have S3 := P3.2.1 ((vault (G := G) false _ α).run ((wire k α).run A)) _
    ((tools.owns _ _ _ _ _ _ _ _ (core last) Low.isOra _ _ _ (low_sends false k hk A M hM)).1 _ _ (core_steps_msgs last))
  refine ⟨B1, S1, e ▸ B3, e ▸ ?_⟩
  refine fun i => Law.calls_mono (S3 i) ?_
  omega
end MoulinHelped.Linking
