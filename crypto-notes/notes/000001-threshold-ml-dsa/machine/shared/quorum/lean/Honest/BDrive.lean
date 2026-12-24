import Honest.BOut
import Honest.BCall
/-! The calls of a phase are bytes, and two kinds of processes that answer alike run alike. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Lang Classical
variable (o : Ops) (R : Par) (rs : RS) {q : Req}

theorem echo_bytes (X : List Place) (len : Nat) (b : Place → Bytes) {sum : Bytes} (hs : IsBytes sum) (j : Place) :
    IsBytes (echoReply R X len b sum j) := by
  refine ib_wire _ (fun _ e => nomatch e) (fun i => ?_) hs
  split
  · split
    · exact ib_tag _ _ _
    · exact Cf.zeros _
  · exact ib_nil
theorem vt_bytes {b : Place → Bytes} (hb : ∀ i, IsBytes (b i)) (i j : Place) : IsBytes (vtIn R q b i j) := by
  unfold vtIn; split
  · exact ib_cut (hb i) _ _
  · exact Cf.zeros _
theorem phase_bytes (F : q.Form R) {b u : Place → Bytes} (hb : ∀ i, IsBytes (b i)) (j : Place) (m : Place → Bytes) :
    IsBytes (unsealIn R q b j) ∧ (IsBytes ((u j).drop 16) → IsBytes (reply1 o R rs q b u j)) ∧ IsBytes (reply2 R q m j) ∧
      IsBytes (freeIn o R q m j) := by
  have p : phNo q.I < 256 := by have := F.1.2.2.2.2.1; omega
  have l : (nonces q.I).length ≤ 3 := by
    have := F.1.2.2.1
    simp only [nonces, List.length_map, List.length_dropLast]; omega
  refine ⟨ib_cons p (ib_cons (by omega) (ib_flat fun i _ => vt_bytes R hb i j)), fun hu => ib_cons p (ib_cons (by omega) (echo_bytes R _ _ _ ?_ j)),
    ib_cons p (ib_cons (by omega) (ib_cons ?_ (echo_bytes R _ _ _ ib_nil j))), ?_⟩
  · unfold sumAt; split
    · exact ib_sumOf fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact vt_bytes R hb i j
    · exact hu
  · have := F.2.2.2.2.2.2 j
    have : 4 ^ (nonces q.I).length ≤ 4 ^ 3 := Nat.pow_le_pow_right (by omega) l
    omega
  · unfold freeIn
    split
    · next g e =>
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 e
      have := List.mem_range.1 (List.mem_of_find?_eq_some ha)
      exact ib_cons p (ib_cons (by split <;> omega) (ib_cons (by have := q.bit.toNat_le; omega) (ib_encP _)))
    · exact ib_cons p (ib_cons (by omega) (ib_cons (by omega) (ib_encP _)))

section
variable {σ τ : Type} {act : σ → Entry → Bytes → Bytes → σ × Bytes} {act' : τ → Entry → Bytes → Bytes → τ × Bytes} {T : Place → σ → τ → Prop}
/-- Each call on bytes keeps T and gives equal answers. -/
def Alike (act : σ → Entry → Bytes → Bytes → σ × Bytes) (act' : τ → Entry → Bytes → Bytes → τ × Bytes) (T : Place → σ → τ → Prop) : Prop :=
  ∀ i x y e inp msg, T i x y → e ∈ [Entry.phase, .free, .first, .step, .begin, .assist] → IsBytes inp → IsBytes msg →
    T i (act x e inp msg).1 (act' y e inp msg).1 ∧ (act x e inp msg).2 = (act' y e inp msg).2 ∧ Byt e inp (act' y e inp msg).2
/-- One round of calls, at the places with c. -/
noncomputable def lap (act : σ → Entry → Bytes → Bytes → σ × Bytes) (c : Place → Prop) (x : Place → σ) (e : Place → Entry) (inp : Place → Bytes)
    (msg : Bytes) (i : Place) : σ × Bytes := if c i then act (x i) (e i) (inp i) msg else (x i, [])
theorem lap_alike (A : Alike act act' T) {S : List Place} {c : Place → Prop} (hc : ∀ i, c i → i ∈ S) {x y} (h : ∀ i ∈ S, T i (x i) (y i))
    {e : Place → Entry} (he : ∀ i, e i ∈ [Entry.phase, .free, .first, .step, .begin, .assist]) {inp : Place → Bytes} (hi : ∀ i, IsBytes (inp i))
    {msg : Bytes} (hm : IsBytes msg) : (∀ i ∈ S, T i (lap act c x e inp msg i).1 (lap act' c y e inp msg i).1) ∧
      (fun i => (lap act c x e inp msg i).2) = (fun i => (lap act' c y e inp msg i).2) ∧ ∀ i, Byt (e i) (inp i) (lap act' c y e inp msg i).2 := by
  have a := fun i (z : c i) => A i _ _ _ _ _ (h i (hc i z)) (he i) (hi i) hm
  unfold lap
  refine ⟨fun i hs => ?_, funext fun i => ?_, fun i => ?_⟩ <;> by_cases z : c i
  · rw [if_pos z, if_pos z]; exact (a i z).1
  · rw [if_neg z, if_neg z]; exact h i hs
  · rw [if_pos z, if_pos z]; exact (a i z).2.1
  · rw [if_neg z, if_neg z]
  · rw [if_pos z]; exact (a i z).2.2
  · rw [if_neg z]; exact ⟨fun _ => ib_nil, fun _ _ => ib_nil⟩
theorem drive_eq (act : σ → Entry → Bytes → Bytes → σ × Bytes) (x : Place → σ) : drive o R rs q act x =
    let r1 := lap act (· ∈ q.X1) x (fun i => if i ∈ inMask q.ms 16 then .begin else .assist) (fun _ => q.ms ++ q.I.flatMap (le 2)) q.M
    let r0 := lap act (fun i => i ∈ q.X2 ∧ ¬ q.Whole R) (fun i => (r1 i).1) (fun _ => .phase) (unsealIn R q fun j => (r1 j).2) []
    let r2 := lap act (· ∈ q.X2) (fun i => (r0 i).1) (fun _ => .phase) (reply1 o R rs q (fun j => (r1 j).2) fun j => (r0 j).2) []
    let r3 := lap act (· ∈ q.X3) (fun i => (r2 i).1) (fun _ => .phase) (reply2 R q fun j => (r2 j).2) []
    let r4 := lap act (· ∈ q.X3) (fun i => (r3 i).1) (fun _ => .free) (freeIn o R q fun j => (r3 j).2) []
    (⟨fun i => (r1 i).2, fun i => (r0 i).2, fun i => (r2 i).2, fun i => (r3 i).2, fun i => (r4 i).2⟩, fun i => (r4 i).1) := rfl
attribute [local irreducible] lap unsealIn reply1 reply2 freeIn in
theorem drive_alike (A : Alike act act' T) (F : q.Form R) {x y} (h : ∀ i ∈ R.S, T i (x i) (y i)) :
    (drive o R rs q act x).1 = (drive o R rs q act' y).1 ∧ ∀ i ∈ R.S, T i ((drive o R rs q act x).2 i) ((drive o R rs q act' y).2 i) := by
  obtain ⟨-, f1, f2, s3, s2, s1, -⟩ := id F
  have un : ∀ b i, (unsealIn R q b i).getD 1 255 = 0 := fun b i => by unfold unsealIn; rfl
  rw [drive_eq, drive_eq]
  dsimp only
  obtain ⟨t1, e1, b1⟩ := lap_alike A (c := (· ∈ q.X1)) (fun _ z => s1 z) h (e := fun i => if i ∈ inMask q.ms 16 then .begin else .assist)
    (fun i => by split <;> decide) (inp := fun _ => q.ms ++ q.I.flatMap (le 2)) (fun _ => ib_app f1 (ib_flat fun _ _ => ib_le _ _)) f2
  have b1' := fun i => (b1 i).1 (by split <;> decide)
  rw [e1]
  clear e1 b1
  generalize lap act _ x _ _ _ = r1 at t1 ⊢
  generalize lap act' _ y _ _ _ = r1' at t1 b1' ⊢
  have B := fun u j m => phase_bytes o R rs F (b := fun j => (r1' j).2) (u := u) b1' j m
  obtain ⟨t0, e0, b0⟩ := lap_alike A (c := fun i => i ∈ q.X2 ∧ ¬ q.Whole R) (fun _ z => s1 (s2 z.1)) t1 (e := fun _ => .phase) (fun _ => by decide)
    (inp := unsealIn R q fun j => (r1' j).2) (fun j => (B (fun _ => []) j fun _ => []).1) ib_nil
  have b0' := fun i => (b0 i).2 rfl (un _ i)
  rw [e0]
  clear e0 b0
  generalize lap act _ (fun i => (r1 i).1) _ _ _ = r0 at t0 ⊢
  generalize lap act' _ (fun i => (r1' i).1) _ _ _ = r0' at t0 b0' ⊢
  obtain ⟨t2, e2, -⟩ := lap_alike A (c := (· ∈ q.X2)) (fun _ z => s1 (s2 z)) t0 (e := fun _ => .phase) (fun _ => by decide)
    (inp := reply1 o R rs q (fun j => (r1' j).2) fun j => (r0' j).2) (fun j => (B (fun j => (r0' j).2) j fun _ => []).2.1 (b0' j)) ib_nil
  rw [e2]
  have L3 := fun m => lap_alike A (c := (· ∈ q.X3)) (fun _ z => s1 (s2 (s3 z))) t2 (e := fun _ => .phase) (fun _ => by decide)
    (inp := reply2 R q m) (fun j => (B (fun _ => []) j m).2.2.1) ib_nil
  rw [(L3 _).2.1]
  have L4 := fun m m' => lap_alike A (c := (· ∈ q.X3)) (fun _ z => s1 (s2 (s3 z))) (L3 m).1 (e := fun _ => .free) (fun _ => by decide)
    (inp := freeIn o R q m') (fun j => (B (fun _ => []) j m').2.2.2) ib_nil
  rw [(L4 _ _).2.1]
  exact ⟨rfl, (L4 _ _).1⟩
end
end Threshold.Moulin.Hon
