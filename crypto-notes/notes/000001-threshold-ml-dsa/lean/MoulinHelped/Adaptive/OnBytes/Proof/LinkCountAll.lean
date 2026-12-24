-- Counterpart under static corruption: `MoulinHelped.Proof.LinkCountAll`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkCountWalk
import MoulinHelped.Adaptive.OnBytes.Proof.LinkCountZero
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Count
open Classical Finset Shared.Games Moulin.Proof MoulinHelped MoulinHelped.Adaptive MoulinHelped.Adaptive.OnBytes MoulinHelped.Byte MoulinHelped.Adaptive.OnBytes.Byte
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
    (l : 1 * x + 6000 * y + 6 * z ≤ w) : (wire k α).Steps ByteMove.isOra (onBelow c) Inv w :=
  ⟨fun _ _ m => (nomatch m), fun v s o i => spends_via c (answer_spends hk.1 v o s i _ x y z w h1 (fun v a b _ => h2 v a b) h3
    (fun _ _ _ _ => (h2 _ (by simp [Vault.isOra]) rfl).trans (by omega)) l), fun _ _ _ => trivial⟩
theorem wire_own_ora (k : Kit G) (hk : k.Ok) (A : ByteAdversary G α) (M : ℕ) (hM : Sends ByteMove.isOra A M) :
    (wire k α).Own ByteMove.isOra (onBelow Vault.isOra) A (2 ^ 3 * (M + 2)) :=
  (tools.owns _ _ _ _ _ _ _ _ (wire k α) _ _ A M hM).1 _ _ (wire_steps k hk _ 1 0 0 _ (fun _ _ => Bool.toNat_le _)
    (fun v o _ => by simp [o]) (fun v l e _ => by cases v <;> first | rfl | cases e) (by norm_num))
theorem wire_own_msgs (k : Kit G) (hk : k.Ok) (A : ByteAdversary G α) (M : ℕ) (hM : Sends ByteMove.isOra A M) :
    (wire k α).Own ByteMove.isOra (onBelow (!Vault.isOra ·)) A (2 ^ 13 * (M + 2)) :=
  (tools.owns _ _ _ _ _ _ _ _ (wire k α) _ _ A M hM).1 _ _ (wire_steps k hk _ 1 1 1 _ (fun _ _ => Bool.toNat_le _)
    (fun _ _ _ => Bool.toNat_le _) (fun _ _ _ _ => Bool.toNat_le _) (by norm_num))

section Weights
variable {Q : Type} {R : Q → Type} {w : Q → ℕ} {γ δ ε ι : Type} {n m : ℕ}
/-- The calls of p weigh at most n. -/
def Weighs (w : Q → ℕ) (p : Prog Q R γ) (n : ℕ) : Prop := WSpends w p n fun _ _ => True
theorem Weighs.mono {p : Prog Q R γ} (h : Weighs w p n) (l : n ≤ m) : Weighs w p m := by
  induction p generalizing n m with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb) l
  | ask y k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
theorem Weighs.add {p : Prog Q R γ} {f : γ → Prog Q R δ} (h : Weighs w p n) (h' : ∀ a, Weighs w (f a) m) : Weighs w (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret a => exact (h' a).mono (Nat.le_add_left ..)
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => (ih r (h.2 r)).mono (by have := h.1; omega)⟩
theorem Weighs.le {p : Prog Q R γ} {f : γ → Prog Q R δ} {j : ℕ} (h : Weighs w p n) (h' : ∀ a, Weighs w (f a) m) (l : n + m ≤ j) :
    Weighs w (p >>= f) j := (h.add h').mono l
theorem Weighs.map {p : Prog Q R γ} (f : γ → δ) (h : Weighs w p n) : Weighs w (f <$> p) n := h.add (m := 0) fun _ => trivial
theorem Weighs.one {x : Q} (h : w x ≤ n) : Weighs w (.ask x .ret : Prog Q R (R x)) n := ⟨h, fun _ => trivial⟩
theorem Weighs.mapM {f : ι → Prog Q R γ} (h : ∀ i, Weighs w (f i) n) (L : List ι) : Weighs w (L.mapM f) (L.length * n) := by
  induction L with
  | nil => trivial
  | cons i L ih => rw [List.mapM_cons]; exact (h i).le (fun _ => ih.add (m := 0) fun _ => trivial) (by simp [Nat.succ_mul]; omega)
theorem Weighs.two {p : Prog Q R γ} {q : Prog Q R δ} (f : γ → δ → ε) (h : Weighs w p n) (h' : Weighs w q m) : Weighs w (f <$> p <*> q) (n + m) :=
  Weighs.add (p := f <$> p) (f := fun g => g <$> q) (h.map f) fun _ => h'.map _
end Weights

section Low
variable {w : StepCall G ⊕ SecretCall G → ℕ} {a b f : ℕ} (ha : ∀ y, w (.inr y) ≤ a) (hb : ∀ y, w (.inl y) ≤ b) (hf : ∀ j, w (.inl (.fall j)) ≤ f)
theorem uses_length : uses.length = 38 := by rw [uses, Finset.length_toList]; rfl
/-- The weight of a call of the vault, where a call of the safe weighs a, a move b and a fall f. -/
def weight (a b f : ℕ) : Vault G → ℕ
  | .step l .. => (l.task.partyList ++ l.task.receiverList).length * (152 * a) + l.seeds.length * a + (a + 3 * b)
  | .abort l => b + (l.seeds.length * a + (l.task.partners l.party).length * a) | .audit l _ => #l.audited * a
  | .fastSign l .. => b + l.task.partyList.length * (2 * a) + b | .owed l => l.task.partyList.length * (4 * a)
  | .fall _ P .. => P.length * f + a | .sec .. => a | _ => b
include ha
theorem arc_weighs (l : Link G) (o i j : Party G) : Weighs w (l.streamsFor o i j) (76 * a) := by
  unfold Link.streamsFor
  refine Weighs.le (m := 0) (Weighs.mapM (n := a + a) (fun u => Weighs.two _ ?_ ?_) _) (fun _ => trivial) (by rw [uses_length]; omega)
  all_goals
    dsimp only
    split_ifs
    exacts [.one (ha _), .one (ha _), trivial]
theorem seeds_weighs (ideal : Bool) (l : Link G) (L : List ℕ) (d : ℕ → Pair) : Weighs w (l.discloseSeeds ideal L d) (L.length * a) :=
  (Weighs.mapM (n := a) (fun _ => by exact .one (ha _)) L).map _
theorem pads_weighs (ideal : Bool) (l : Link G) : Weighs w (l.pads ideal) (l.task.partyList.length * (2 * a)) := by
  refine Weighs.map _ (Weighs.mono (Weighs.mapM (n := a + a) (fun _ => Weighs.two _ (.one (ha _)) (.one (ha _))) _) ?_)
  rw [two_mul]
  refine Nat.mul_le_mul_right _ ((List.length_filter_le ..).trans ?_)
  rw [length_sort]; exact card_erase_le.trans keepers_le
theorem repad_weighs (ideal : Bool) (l : Link G) : Weighs w (l.repad ideal) (l.task.partyList.length * (4 * a)) := by
  have two (y j) : Weighs w (l.signed y j) (a + a) := Weighs.two _ (.one (ha _)) (.one (ha _))
  refine Weighs.map _ (Weighs.mono (Weighs.mapM (n := (a + a) + (a + a)) (fun j => (two _ j).add fun _ => Weighs.map _ ?_) _) ?_)
  · split_ifs; exacts [two _ j, trivial]
  · rw [Task.partyList, length_sort, length_sort]; exact Nat.mul_le_mul card_erase_le (by omega)
include hb
theorem round_weighs (ideal : Bool) (l : Link G) (c y) : Weighs w (l.round ideal c y) (b + l.task.partyList.length * (2 * a)) := by
  unfold Link.round
  split_ifs
  · exact (pads_weighs ha ..).mono (Nat.le_add_left ..)
  · refine (Weighs.one (hb _)).add fun u => ?_
    split_ifs; exacts [pads_weighs ha .., trivial]
theorem wide_weighs (ideal : Bool) (x e : ℕ) (r : Broadcast G) (p : Private G) (d : ℕ → Pair) : Weighs w (wideStep ideal x e r p d) (a + 3 * b) := by
  unfold wideStep
  split_ifs
  · refine Weighs.le (m := a + 2 * b) (.one (hb _)) (fun _ => Weighs.le (m := a + b) (.one (hb _)) (fun _ =>
      Weighs.le (m := a) (.one (hb _)) (fun _ => ?_) (by omega)) (by omega)) (by omega)
    split_ifs
    exacts [trivial, (Weighs.one (ha _)).map _]
  · exact Weighs.le (.one (ha _)) (fun _ => by exact .one (hb _)) (by omega)
include hf
theorem vault_weighs (ideal : Bool) (x : Vault G) : Weighs w (x.answer ideal) (weight a b f x) := by
  cases x with
  | ora z => exact .one (hb _)
  | count => exact (Weighs.one (hb _)).map _
  | look => exact (Weighs.one (hb _)).map _
  | start j t => exact .one (hb _)
  | sign c ts msg => exact .one (hb _)
  | peek c r => exact .one (hb _)
  | owed l => exact repad_weighs ha ..
  | fastSign l c ts msg => exact (round_weighs ha hb ..).add fun _ => .one (hb _)
  | sec y free => exact .one (ha _)
  | step l r p =>
    show Weighs _ (l.runBelow.elim _ _) _
    rcases l.runBelow with e | e
    · refine Weighs.le (m := l.seeds.length * a + (a + 3 * b)) (Weighs.mapM (n := 76 * a + 76 * a)
        (fun j => Weighs.two _ (arc_weighs ha ..) (arc_weighs ha ..)) _) (fun _ => ?_) (by
          have := (List.length_filter_le (fun j => decide (l.n = 1 ∧ (¬ ideal ∨ j ∈ l.apart))) _).trans
            (List.length_erase_le (l := l.task.partyList ++ l.task.receiverList) (a := l.party))
          have := Nat.mul_le_mul_right (152 * a) this
          simp only [weight, Link.others, show 76 * a + 76 * a = 152 * a by omega]; omega)
      have fin (d : List Pair) (q : Private G) : Weighs w (match l.wide with
          | none => bare (.reply e r q (d.getD · 0) 0) | some x => wideStep ideal x e r q (d.getD · 0)) (a + 3 * b) := by
        cases l.wide
        exacts [(Weighs.one (hb _)).mono (by omega), wide_weighs ha hb ..]
      have u := Weighs.mapM (w := w) (f := fun y : ℕ × ℕ => safely (.dither y.1 (l.dither y.2) l.task.roundingRow)) (fun _ => .one (ha _)) l.seeds.zipIdx
      rw [List.length_zipIdx] at u
      dsimp only
      split_ifs
      · exact u.add fun _ => fin ..
      · exact (fin [] _).mono (Nat.le_add_left ..)
    · dsimp only [Sum.elim_inr]; split_ifs
      · refine Weighs.le (m := b) (round_weighs ha hb ..) (fun _ => .one (hb _)) ?_
        have := Nat.mul_le_mul_left l.task.partyList.length (show 2 * a ≤ 152 * a by omega)
        simp only [weight, List.length_append, Nat.add_mul]; omega
      · exact (Weighs.one (hb _)).mono (by simp only [weight]; omega)
  | abort l =>
    show Weighs _ (match l.runBelow with | .inl e => _ | _ => _) _
    rcases l.runBelow with e | e
    · refine Weighs.add (.one (hb _)) fun y => ?_
      rcases y with _ | _ | _ | ⟨keys, d⟩ <;> try trivial
      exact (Weighs.two _ (seeds_weighs ha ..) ((Weighs.mapM (n := a) (fun _ => by exact .one (ha _)) _).map _)).mono (by simp)
    · trivial
  | audit l b => exact (seeds_weighs ha ..).mono (by simp [weight])
  | fall h P F L => exact Weighs.add (Weighs.mapM (n := f) (fun _ => (Weighs.one (hf _)).map _) P) fun _ => (Weighs.one (ha _)).map _
end Low

/-- The marked calls of the wire, the vault and a layer L below them, for each message. -/
theorem low_steps {I' Q' α' : Type} {R' : Q' → Type} (ideal : Bool) (k : Kit G) (hk : k.Ok) (L : Layer (Party G → Bytes) (Beneath G) α I' R' α')
    (c : Q' → Bool) (w : StepCall G ⊕ SecretCall G → ℕ) (a b f n : ℕ) (ha : ∀ y, w (.inr y) ≤ a) (hb : ∀ y, w (.inl y) ≤ b)
    (hf : ∀ j, w (.inl (.fall j)) ≤ f) (hw : ∀ y t, Law.Calls (onBelow c) (L.host y t) (w y)) (first : ∀ i, Law.Calls (onBelow c) (L.first i) 0)
    (last : ∀ y s, Law.Calls (onBelow c) (L.last y s) 0) (l : 2 ^ 18 * a + 2 ^ 13 * b ≤ n) (l' : ∀ h, #(k.places h) * f + a ≤ n) :
    ((wire k α).comp ((vault ideal (Party G → Bytes) α).comp L)).Steps ByteMove.isOra (onBelow c) (fun s => Inv s.1) n := by
  refine ⟨fun i => ?_, fun x s o i => Law.spends_map.2 ?_, fun y s _ => ?_⟩
  · refine Law.spends_bind.2 (Law.spends_of_calls (calls_right (calls_add (m := 0) (calls_right (first i)) fun _ => trivial)) (Nat.zero_le _)
      fun _ _ _ _ m => nomatch m)
  · refine spends_serve_inner ((vault ideal _ α).comp L) c (weight a b f) (fun y t => Law.calls_map.2 (Law.calls_iff.2 ?_)) s.2
      (wspends_via _ (answer_spends hk.1 x o s.1 i (weight a b f) (a + b) (a + b) (40000 * a + 3 * b) n (fun v o => ?_) (fun v _ e u => ?_)
        (fun v l e h => ?_) (fun h _ _ _ => ?_) (by omega)))
    · exact spends_serve_inner L c w hw t.2 (P := fun _ => True)
        (wspends_bind.2 ((wspends_via w (vault_weighs ha hb hf ideal y)).imp fun _ _ _ => trivial))
    · cases v <;> first | exact Nat.le_add_left .. | exact Nat.le_add_right .. | cases o
    · cases v <;> first | exact Nat.le_add_left .. | exact Nat.le_add_right .. | exact u.elim | cases e
    · have p := Nat.mul_le_mul_right a (partners_le h.1 l.party); obtain ⟨h1, -, h3, h4⟩ := h
      have h1 := Nat.mul_le_mul_right (152 * a) h1; have h3 := Nat.mul_le_mul_right a h3; have h4 := Nat.mul_le_mul_right a h4
      have h5 := Nat.mul_le_mul (Nat.le_add_right l.task.partyList.length l.task.receiverList.length) (show 4 * a ≤ 152 * a by omega)
      have h6 := Nat.mul_le_mul_left l.task.partyList.length (show 2 * a ≤ 4 * a by omega)
      rw [← List.length_append] at h5
      cases v <;> cases e <;> simp only [weight] <;> omega
    · simpa only [weight, length_sort] using l' h
  · exact Law.calls_mono (calls_right (calls_right (last y s.2.2))) (Nat.zero_le _)
theorem above_steps (k : Kit G) (hk : k.Ok) (last : α → Stand G → X Bool) :
    (above k last).Steps ByteMove.isOra (onBelow (!Sec.isOra ·)) (fun s => Inv s.1) (2 ^ 18) :=
  low_steps false k hk (core last) _ (Sum.elim (fun _ => 0) fun _ => 1) 1 0 0 _ (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun y t => by
      rcases y with y | y
      exacts [calls_side .., ⟨Bool.toNat_le _, fun _ => trivial⟩]) (fun _ => trivial) (fun _ _ => calls_side ..) (by norm_num) fun _ => by simp
end MoulinHelped.Adaptive.OnBytes.Linking.Count
namespace MoulinHelped.Adaptive.OnBytes.Linking
open Classical Shared.Games Moulin.Proof MoulinHelped.Byte MoulinHelped.Adaptive.OnBytes.Byte MoulinHelped.Adaptive.OnBytes.Linking.Count Common
theorem counts : Counts := by
  intro G k α last hk A v M hv hM
  have P1 := tools.passes _ _ _ _ _ _ _ _ (wire k α) ByteMove.isOra Vault.isOra (2 * ·) (wire_profile k α)
  have B1 := P1.1 ⟨{ pk := fun _ => [] }⟩ A v _ (wire_own_ora k hk A M hM) hv
  have S1 := P1.2.1 A _ (wire_own_msgs k hk A M hM)
  have P2 := tools.passes _ _ _ _ _ _ _ _ (vault (G := G) false (Party G → Bytes) α) (Vault.isOra (G := G))
    (Low.isOra (G := G)) id (vault_profile (G := G) false _ α)
  have B2 := P2.1 ⟨()⟩ ((wire k α).run A) _ 0 (own_zero (vault_steps (G := G) false _ α) _) B1
  have P3 := tools.passes _ _ _ _ _ _ _ _ (core last) Low.isOra Sec.isOra (max · 1) (core_profile last)
  have B3 := P3.1 ⟨Stand.init⟩ ((vault (G := G) false _ α).run ((wire k α).run A)) _ 0 (own_zero (core_steps last) _) B2
  have e : (above k last).run A = (core last).run ((vault (G := G) false _ α).run ((wire k α).run A)) := by
    unfold above
    rw [tools.composes, tools.composes]
  have S3 := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (above_profile k last)).2.1 A _
    ((tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 _ _ (above_steps k hk last))
  exact ⟨B1, S1, e ▸ B3, fun i => Law.calls_mono (S3 i) (by omega)⟩
end MoulinHelped.Adaptive.OnBytes.Linking
