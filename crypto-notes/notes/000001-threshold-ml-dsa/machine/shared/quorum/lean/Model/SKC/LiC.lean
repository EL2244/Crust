import Model.SKC.LiB
namespace E2E.SKC.Li
open MM Fields Classical Skel Skel.Prog E2E E2E.RO E2E.SR
variable {K : Kem1} {α β : Type}

abbrev N0 (T : BP K α) : Prop := Budget isTie T 0
theorem n_bind {T : BP K α} {f : α → BP K β} (h : N0 T) (hf : ∀ a, N0 (f a)) : N0 (T.bind f) := Budget.bind (n := 0) (m := 0) h hf
theorem n_map {T : BP K α} (h : N0 T) (f : α → β) : N0 (T.map f) := n_bind h fun _ => trivial
theorem n_ite {p : Prop} [Decidable p] {a b : BP K α} (ha : N0 a) (hb : N0 b) : N0 (if p then a else b) := by split <;> assumption
theorem n_each {f : α → BP K β} (h : ∀ a, N0 (f a)) : ∀ l, N0 (each f l)
  | [] => trivial
  | a :: l => n_bind (h a) fun _ => n_map (n_each h l) _
section
variable {q : BQ K} (hq : isTie q = 0)
include hq
theorem n_Y : N0 (getY q) := ⟨Nat.le_of_eq hq, fun a => by cases a <;> first | trivial | exact bud_fail _ _⟩
theorem n_Big : N0 (getBig q) := ⟨Nat.le_of_eq hq, fun a => by cases a <;> first | trivial | exact bud_fail _ _⟩
theorem n_H : N0 (getH q) := ⟨Nat.le_of_eq hq, fun a => by cases a <;> first | trivial | exact bud_fail _ _⟩
theorem n_Bit : N0 (getBit q) := ⟨Nat.le_of_eq hq, fun a => by cases a <;> first | trivial | exact bud_fail _ _⟩
theorem n_Ct : N0 (getCt q) := ⟨Nat.le_of_eq hq, fun a => by cases a <;> first | trivial | exact bud_fail _ _⟩
theorem n_Bytes : N0 (getBytes q) := ⟨Nat.le_of_eq hq, fun a => by cases a <;> first | trivial | exact bud_fail _ _⟩
end
theorem n_Ek (p : Party) : N0 (getEk (K := K) p) := ⟨Nat.le_refl _, fun a => by cases a <;> first | trivial | exact bud_fail _ _⟩
theorem n_hash {c : PCall} (h : isTie (K := K) (.ro (.pub c)) = 0) : N0 (hashP (K := K) c) := n_map (n_Big h) _
theorem b_Big (q : BQ K) : Budget isTie (getBig q) 1 :=
  ⟨by unfold isTie; split <;> omega, fun a => by cases a <;> first | trivial | exact bud_fail _ _⟩
theorem b_map {T : BP K α} {n : Nat} (h : Budget isTie T n) (f : α → β) : Budget isTie (T.map f) n :=
  Budget.bind (m := 0) (f := fun a => .ret (f a)) h fun _ => trivial
theorem n_note (y : Y) : N0 (note (K := K) y) := ⟨Nat.le_refl _, fun _ => trivial⟩
theorem b_each {f : α → BP K β} (h : ∀ a, Budget isTie (f a) 1) : ∀ l, Budget isTie (each f l) l.length
  | [] => trivial
  | a :: l => (Budget.bind (h a) fun _ => b_map (b_each h l) _).mono (by simp only [List.length_cons]; omega)
theorem n_checks (pk i th nm snd e tags) : N0 (checks (K := K) pk i th nm snd e tags) := n_map (n_each (fun _ => n_Bit rfl) _) _
theorem n_runChecks (R) (P : RProc K) (r x) : N0 (runChecks R P r x) := by
  unfold runChecks; split
  · exact n_ite (n_checks ..) trivial
  · trivial
theorem n_keysUp (U cap) (s : RWorld K) (P ns cts rc) : N0 (keysUp U cap s P ns cts rc) :=
  n_bind (n_each n_note _) fun _ => n_bind (n_Big rfl) fun _ => n_ite trivial
    (n_bind (n_hash rfl) fun _ => n_ite (bud_fail _ _) (n_bind (n_hash rfl) fun _ => n_bind (n_hash rfl) fun _ =>
      n_bind (n_each (fun _ => n_bind (n_H rfl) fun _ => n_map (n_H rfl) _) _) fun _ => n_map (n_each (fun _ => n_map (n_H rfl) _) _) _))
theorem n_binds (U) (P : RProc K) (rid th rk) : N0 (binds U P rid th rk) :=
  n_bind (n_each (fun _ => n_H rfl) _) fun _ => n_bind (n_each (fun _ => n_map (n_Big rfl) _) _) fun _ =>
    n_map (n_each (fun _ => n_map (n_Big rfl) _) _) _
theorem n_hashes (P : RProc K) (y w G) : N0 (tagHashes P y w G) := n_each (fun _ => n_bind (n_H rfl) fun _ => n_map (n_Big rfl) _) _
theorem n_newSeed (P : RProc K) (th r) : N0 (newSeed P th r) := n_ite (n_map (n_H rfl) _) trivial
theorem n_innerWord (R) (P : RProc K) (rid r w) : N0 (innerWord R P rid r w) := by
  cases w <;> first | trivial | exact n_ite (n_map (n_Big rfl) _) trivial
theorem n_runHash (k rid a b) : N0 (runHash (K := K) k rid a b) := n_bind (n_H rfl) fun _ => n_Big rfl
theorem n_agrees (k st) : N0 (agrees (K := K) k st) := by
  unfold agrees; split
  · exact n_bind (n_H rfl) fun _ => n_map (n_Big rfl) _
  · exact n_Bit rfl
  · exact n_map (n_runHash ..) _
  · exact n_map (n_Big rfl) _
theorem n_printed (k st) : N0 (printed (K := K) k st) := n_map (n_runHash ..) _
theorem n_ticketed (k st tk) : N0 (ticketed (K := K) k st tk) := by
  unfold ticketed; split
  · exact n_Bit rfl
  · trivial
theorem n_notes (pk cx me who G) : N0 (notes (K := K) pk cx me who G) := n_each (fun _ => n_map (n_Big rfl) _) _
theorem n_vouched (pk f cx me i G sl) : N0 (vouched (K := K) pk f cx me i G sl) := n_map (n_each (fun _ => n_Bit rfl) _) _
theorem n_told (k) : N0 (told (K := K) k) := ⟨Nat.le_refl _, fun a => by cases a <;> trivial⟩
theorem n_hear {ag : Nat → Claim → BP K Bool} (ha : ∀ k st, N0 (ag k st)) (U s p nm x) : N0 (rhearBy ag U s p nm x) := by
  unfold rhearBy; split
  case h_2 => trivial
  refine n_ite ?_ trivial
  cases x with
  | row => exact n_bind (n_each (fun _ => n_map (n_runHash ..) _) _) fun _ => n_bind (n_hash rfl) fun _ => n_bind (n_hash rfl) fun _ => n_map (n_notes ..) _
  | accuse st tk =>
    exact n_ite trivial (n_bind (n_ticketed ..) fun _ => n_ite trivial (n_bind (ha ..) fun _ => n_ite trivial
      (n_bind (n_printed ..) fun _ => n_ite trivial (n_bind (n_hash rfl) fun _ => n_bind (n_hash rfl) fun _ => n_map (n_notes ..) _))))
  | witness i j dg t => exact n_ite trivial (n_bind (n_hash rfl) fun _ => n_bind (n_Bit rfl) fun _ => n_ite trivial (n_map (n_notes ..) _))
  | «show» st sl =>
    exact n_ite trivial (n_bind (n_hash rfl) fun _ => n_bind (n_hash rfl) fun _ => n_bind (n_vouched ..) fun _ => n_ite trivial
      (n_bind (n_printed ..) fun _ => n_ite trivial (n_bind (ha ..) fun _ => n_ite trivial (n_told _))))
  | held i dg sl => exact n_ite trivial (n_bind (n_hash rfl) fun _ => n_map (n_vouched ..) _)
theorem n_liftB (T : Prog Bytes Y α) : N0 (liftB (K := K) T) := by
  induction T with
  | ret x => trivial
  | ask x k ih => exact n_bind (n_Y rfl) ih
  | coin d k ih => exact fun b _ => ih b
theorem n_rhello (U) (s : RWorld K) (p hd name per seed) : N0 (rhello U s p hd name per seed) :=
  n_bind (n_Ek _) fun _ => n_bind (n_H rfl) fun _ => n_bind (n_H rfl) fun _ => n_bind (n_H rfl) fun _ =>
    n_bind (n_each (fun _ => n_map (n_ite (by split; exact n_Ct rfl; exact bud_fail _ _) (n_Ct rfl)) _) _) fun _ => n_map (n_Big rfl) _

end E2E.SKC.Li
