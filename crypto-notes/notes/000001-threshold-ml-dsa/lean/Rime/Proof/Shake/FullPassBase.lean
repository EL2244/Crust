import Rime.Proof.Shake.Spec
import Rime.Proof.Tools.All
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Tool
namespace Passing
section
variable {I Q α I' Q' α' β τ Z Z₀ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V₀ : Z₀ → Type}
theorem pass_of {L : Layer I R α I' R' α'} {o : Q → Bool} {o' : Q' → Bool} {w j : ℕ} (ne : Nonempty L.σ) (p : L.Profile o o' id)
    (s : L.Steps o (onBelow o') (fun _ => True) w) (f : ∀ i, Law.Calls (onBelow (!o' ·)) (L.first i) 0)
    (g : ∀ x s, ¬ o x → Law.Calls (onBelow (!o' ·)) (L.host x s) j) (l : ∀ a s, Law.Calls (onBelow (!o' ·)) (L.last a s) 0)
    {A} {v : Gains} {N} (n : Sends o A N) :
    (v.Bounds o A → (v.under id (w * (N + 2))).Bounds o' (L.run A)) ∧ Sends o' (L.run A) (j * N) := by
  have P := tools.passes _ _ _ _ _ _ _ _ L o o' id p
  refine ⟨P.1 ne A v _ ((tools.owns _ _ _ _ _ _ _ _ L o _ A N n).1 _ w s),
    P.2.1 A _ ((tools.owns _ _ _ _ _ _ _ _ L o _ A N n).2.1 (fun _ m => j * m) _ ⟨fun i => ?_, fun x s m e => ?_,
      fun a s m => Law.calls_mono (l a s) (Nat.zero_le _)⟩)⟩
  · exact Law.spends_of_calls (f i) (Nat.zero_le _) fun _ _ u => by omega
  · exact Law.spends_of_calls (g x s e) (by rw [Nat.mul_succ]; omega) fun _ _ u => by rw [Nat.mul_succ] at u; omega
theorem calls_serve {a b : Q → Bool} {c : Q' → Bool} {h : (x : Q) → τ → Prog Q' R' (R x × τ)} (k : ℕ)
    (hh : ∀ x s, Law.Calls c (h x s) ((a x).toNat + k * (b x).toNat)) {p : Prog Q R β} :
    ∀ {n m s}, Law.Calls a p n → Law.Calls b p m → Law.Calls c (p.serve h s) (n + k * m) := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw p f ih => exact fun u u' y hy => ih y (u y hy) (u' y hy)
  | ask x f ih =>
    intro n m s u u'
    refine calls_le (p := h x s) (hh x s) (fun r => ih r.1 (u.2 r.1) (u'.2 r.1)) ?_
    obtain ⟨m', e⟩ := Nat.exists_eq_add_of_le u'.1
    have := u.1
    rw [e, Nat.add_sub_cancel_left, Nat.mul_add]; omega
theorem calls_right {c : Q → Bool} {p : Prog (Q ⊕ Z) (Two R V) β} :
    ∀ {n}, Law.Calls (onBelow c) p n → Law.Calls (onBelow c) (right (V₀ := V₀) p) n := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw p f ih => exact fun u y hy => ih y (u y hy)
  | ask x f ih => rcases x with x | z <;> exact fun u => ⟨u.1, fun r => ih r (u.2 r)⟩
theorem calls_any {c : Q → Bool} {p : Prog Q R β} : ∀ {n}, Law.Calls (fun _ => true) p n → Law.Calls c p n := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw p f ih => exact fun u y hy => ih y (u y hy)
  | ask x f ih => exact fun u => ⟨(Bool.toNat_le _).trans u.1, fun r =>
      Law.calls_mono (ih r (u.2 r)) (Nat.sub_le_sub_left (Bool.toNat_le _) _)⟩
theorem calls_into {c : Q' → Bool} {r : (x : Q) → Prog Q' R' (R x)} {b : Bool} (h : ∀ x, Law.Calls c (r x) b.toNat)
    {p : Prog Q R β} {n} (u : Law.Calls (fun _ => true) p n) : Law.Calls c (p.via r) (b.toNat * n) :=
  calls_via u fun x => by simpa using h x
end
variable {ρ : Row} {σ α β VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} (C : Whole.Coding (signer ρ (marked W₀ lab σ)))
  {S : Coded C.L VK σ} {c n m : ℕ}
def Few (n : ℕ) (u : Y (signer ρ (marked W₀ lab σ)) α) : Prop := Law.Calls (fun _ => true) (u.run.via (text C)) n
theorem few_H (x) : Few C 1 (H x) := ⟨le_rfl, fun _ => trivial⟩
theorem Few.bind {u : Y (signer ρ (marked W₀ lab σ)) α} {f : α → Y (signer ρ (marked W₀ lab σ)) β} (h : Few C n u) (h' : ∀ a, Few C m (f a)) :
    Few C (n + m) (u >>= f) := by
  unfold Few
  refine (Hop.via_bind _ u.run _).symm ▸ calls_add h fun | some a => h' a | none => trivial
theorem few_mapM {ι : Type} {f : ι → Y (signer ρ (marked W₀ lab σ)) α} (h : ∀ i, Few C n (f i)) (l : List ι) :
    Few C (l.length * n) (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [List.mapM_cons]
    exact Law.calls_mono (Few.bind C (h i) fun _ => Few.bind C (m := 0) ih fun _ => trivial) (by simp [Nat.succ_mul]; omega)
theorem few_value {u} (h : Few C n u) : Law.Calls (fun _ => true) (value C u) n := Law.calls_map.2 h
theorem few_view (V k es) : Few C (ρ.n + 1) (view V k es) :=
  Law.calls_mono (Few.bind C (few_mapM C (f := fun j => H (.entry (es j))) (fun _ => few_H C _) (parties _)) fun _ => few_H C _)
    (by simp [parties])
variable (ok : S.Ok c)
include ok
theorem few_toMark (vk s d x) : Law.Calls (fun _ => true) (toMark C S vk s d x) c := Law.calls_map.2 (ok.costs.2.2 ..)
theorem few_reply (p i st r) : Law.Calls (fun _ => true) (markReply C S p i st r) (ρ.n * (c + 3) + 3) := by
  cases r
  case two e =>
    cases st
    case wait e₁ s mr =>
      refine calls_le (few_value C (Few.bind C (few_H C _) fun _ => few_view C ..)) (fun _ => Law.calls_map.2 (calls_each fun j =>
        calls_add (few_value C (Few.bind C (few_H C _) fun _ => few_H C _)) fun _ =>
          calls_add (m := 0) (few_toMark C ok ..) fun _ => trivial)) ?_
      ring_nf; omega
    all_goals trivial
  all_goals cases st <;> trivial
theorem few_rec (p r) : Law.Calls (fun _ => true) (markRec C S p r) (ρ.n * (c + 3) + 3) := by
  refine calls_le (few_value C (Few.bind C (few_H C _) fun _ => Few.bind C (few_H C _) fun _ => few_H C _))
    (fun _ => Law.calls_map.2 (calls_each fun j => Law.calls_map.2 (calls_add (few_value C (few_H C _)) fun _ => few_toMark C ok ..))) ?_
  ring_nf; omega
def Bits (d : (Hash ⊕ Model.Move ρ (marked W₀ lab σ)) ⊕ Want ρ.n → Bool) (h y w : Bool) : Prop :=
  (∀ z, d (.inl (.inl z)) = h) ∧ (∀ z, d (.inl (.inr z)) = y) ∧ ∀ z, d (.inr z) = w
variable {d h y w} (bits : Bits (W₀ := W₀) (lab := lab) (σ := σ) d h y w)
include bits
omit ok in
theorem on_hashed {p : Code C.L α} (u : Law.Calls (fun _ => true) p n) :
    Law.Calls (onBelow d) (hashed (W := marked W₀ lab σ) (σ := σ) p) (h.toNat * n) :=
  by refine calls_into (fun z => ?_) u; exact And.intro (congrArg Bool.toNat (bits.1 z)).le fun _ => trivial
omit ok in
theorem on_moved (z) : Law.Calls (onBelow d) (moved (σ := σ) (L := C.L) z) y.toNat :=
  And.intro (congrArg Bool.toNat (bits.2.1 z)).le fun _ => trivial
omit ok in
theorem on_wanted (j) (mr : Mark σ) : Law.Calls (onBelow d) (wanted (W := marked W₀ lab σ) (L := C.L) j mr) w.toNat :=
  And.intro (congrArg Bool.toNat (bits.2.2 _)).le fun _ => trivial
omit ok in
theorem on_settle (j r o) : Law.Calls (onBelow d) (settle C j r o) w.toNat := by
  rcases o with _ | (_ | ⟨_, _⟩ | _ | _ | ⟨_, _, _, _⟩)
  all_goals first | exact Law.calls_map.2 (on_wanted C bits ..) | trivial
theorem on_relay (x s) : Law.Calls (onBelow d) (relay C S x s) (h.toNat * (ρ.n * (c + 3) + 3) + y.toNat + w.toNat) := by
  cases x
  case name | start | request => exact Law.calls_map.2 (Law.calls_mono (on_moved C bits _) (by omega))
  case deliver m r =>
    unfold relay
    dsimp only
    split
    · refine calls_ite trivial (calls_le (on_hashed C bits (few_reply C ok ..)) (fun _ => calls_add (on_moved C bits _) fun _ =>
        calls_add (m := 0) (on_settle C bits ..) fun _ => trivial) (by omega))
    · trivial
  case recover j r =>
    unfold relay
    dsimp only
    split
    · exact calls_le (on_hashed C bits (few_rec C ok ..)) (fun _ => Law.calls_map.2 (on_moved C bits _)) (by omega)
    · trivial
  case ack j gid =>
    exact calls_le (on_moved C bits _) (fun o => Law.calls_map.2 (by cases o; exacts [trivial, on_wanted C bits ..])) (by omega)
theorem on_last (f s) : Law.Calls (onBelow d) ((marker C S).last f s) (h.toNat * (ρ.n * (c + 3) + 3)) := by
  refine Law.calls_map.2 ?_
  cases s.params; exacts [trivial, on_hashed C bits (few_rec C ok ..)]
end Passing
end Rime.Shake
