-- Counterpart under static corruption: `MoulinHelped.Proof.LinkCountBase`.
import MoulinHelped.Proof.ByteCountServe
import MoulinHelped.Adaptive.OnBytes.Proof.LinkWatch
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Count
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β ι : Type}

def Small (l : Link G) : Prop := (l.task.partyList ++ l.task.receiverList).length ≤ 256 ∧ l.task.attempts ≤ 255 ∧ l.seeds.length ≤ 510 ∧ #l.audited ≤ 255
def named : Vault G → Option (Link G) | .step l .. | .abort l | .audit l _ | .fastSign l .. | .owed l => some l | _ => none
def Steady : Vault G → Prop | .fall .. => False | _ => True
def Costs : Prog (Vault G) Vault.Reply α → ℕ → ℕ → ℕ → (α → Prop) → Prop
  | .ret x, _, _, _, P => P x
  | .draw _ f, a, b, c, P => ∀ y, Costs (f y) a b c P
  | .ask x f, a, b, c, P => if Vault.isOra x then 1 ≤ a ∧ ∀ y, Costs (f y) (a - 1) b c P else (named x).elim
      (Steady x ∧ 1 ≤ b ∧ ∀ y, Costs (f y) a (b - 1) c P) fun l => Small l ∧ 1 ≤ c ∧ ∀ y, Costs (f y) a b (c - 1) P
theorem Costs.bind {p : Prog (Vault G) Vault.Reply α} {f : α → Prog (Vault G) Vault.Reply β} {a b c a' b' c' A B C P Q}
    (h : Costs p a b c P) (u : ∀ x, P x → ∀ A B C, a' ≤ A → b' ≤ B → c' ≤ C → Costs (f x) A B C Q)
    (la : a + a' ≤ A) (lb : b + b' ≤ B) (lc : c + c' ≤ C) : Costs (p.bind f) A B C Q := by
  induction p generalizing a b c A B C with
  | ret x => exact u x h A B C (by omega) (by omega) (by omega)
  | draw q g ih => exact fun y => ih y (h y) la lb lc
  | ask x g ih =>
    simp only [Prog.bind, Costs] at h ⊢
    split_ifs at h ⊢
    · exact ⟨by omega, fun y => ih y (h.2 y) (by omega) lb lc⟩
    · rcases e : named x with _ | l <;> rw [e] at h
      · exact ⟨h.1, by have := h.2.1; omega, fun y => ih y (h.2.2 y) la (by have := h.2.1; omega) lc⟩
      · exact ⟨h.1, by have := h.2.1; omega, fun y => ih y (h.2.2 y) la lb (by have := h.2.1; omega)⟩
theorem Costs.mono {p : Prog (Vault G) Vault.Reply α} {a b c A B C P Q} (h : Costs p a b c P) (u : ∀ x, P x → Q x)
    (la : a ≤ A) (lb : b ≤ B) (lc : c ≤ C) : Costs p A B C Q := by
  induction p generalizing a b c A B C with
  | ret x => exact u x h
  | draw q g ih => exact fun y => ih y (h y) la lb lc
  | ask x g ih =>
    simp only [Costs] at h ⊢
    split_ifs at h ⊢
    · exact ⟨by omega, fun y => ih y (h.2 y) (by omega) lb lc⟩
    · rcases e : named x with _ | l <;> rw [e] at h
      · exact ⟨h.1, by have := h.2.1; omega, fun y => ih y (h.2.2 y) la (by omega) lc⟩
      · exact ⟨h.1, by have := h.2.1; omega, fun y => ih y (h.2.2 y) la lb (by omega)⟩
theorem Costs.weigh {p : Prog (Vault G) Vault.Reply α} {a b c P} (w : Vault G → ℕ) (x y z : ℕ) (h1 : ∀ v, Vault.isOra v → w v ≤ x)
    (h2 : ∀ v, ¬ Vault.isOra v → named v = none → Steady v → w v ≤ y) (h3 : ∀ v l, named v = some l → Small l → w v ≤ z) (h : Costs p a b c P)
    {n} (l : a * x + b * y + c * z ≤ n) : MoulinHelped.Byte.WSpends w p n fun r _ => P r := by
  induction p generalizing a b c n with
  | ret r => exact h
  | draw q g ih => exact fun r _ => ih r (h r) l
  | ask v g ih =>
    simp only [Costs] at h
    split_ifs at h with o
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' h.1; have := h1 v o; rw [Nat.add_mul] at l
      exact ⟨by omega, fun r => ih r (h.2 r) (by simp only [Nat.add_sub_cancel]; omega)⟩
    · rcases e : named v with _ | m <;> rw [e] at h
      · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' h.2.1; have := h2 v o e h.1; rw [Nat.add_mul] at l
        exact ⟨by omega, fun r => ih r (h.2.2 r) (by simp only [Nat.add_sub_cancel]; omega)⟩
      · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h.2.1; have := h3 v m e h.1; rw [Nat.add_mul] at l
        exact ⟨by omega, fun r => ih r (h.2.2 r) (by simp only [Nat.add_sub_cancel]; omega)⟩

def Inv (s : Wires G) : Prop := ∀ l ∈ s.links, Small l
def K (p : W G β) (s : Wires G) (a b c : ℕ) (Q : β → Prop) : Prop :=
  Inv s → Costs (p s) a b c fun r => Inv r.2 ∧ ∀ x ∈ r.1, Q x
def J (p : W G β) (a b c : ℕ) (Q : β → Prop := fun _ => True) : Prop := ∀ s, K p s a b c Q
variable {s : Wires G} {A B C : ℕ} {Q : β → Prop}
theorem K.mono {p : W G β} {a b c P} (h : K p s a b c P) (u : ∀ x, P x → Q x) (la : a ≤ A := by omega) (lb : b ≤ B := by omega)
    (lc : c ≤ C := by omega) : K p s A B C Q := fun i => (h i).mono (fun _ r => ⟨r.1, fun x m => u x (r.2 x m)⟩) la lb lc
theorem J.mono {p : W G β} {a b c P} (h : J p a b c P) (u : ∀ x, P x → Q x := by exact fun _ h => h) (la : a ≤ A := by omega)
    (lb : b ≤ B := by omega) (lc : c ≤ C := by omega) : J p A B C Q := fun s => (h s).mono u la lb lc
theorem j_pure {x : β} (h : Q x := by exact True.intro) : J (pure x : W G β) A B C Q := fun _ i => ⟨i, fun _ e => Option.some.inj e ▸ h⟩
theorem j_fail : J (failure : W G β) A B C Q := fun _ i => ⟨i, nofun⟩
theorem k_then {p : W G α} {f : α → W G β} {a b c P} (h : K p s a b c P) (u : ∀ x, P x → J (f x) (A - a) (B - b) (C - c) Q)
    (la : a ≤ A := by omega) (lb : b ≤ B := by omega) (lc : c ≤ C := by omega) : K (p >>= f) s A B C Q := fun i =>
  Costs.bind (h i) (a' := A - a) (b' := B - b) (c' := C - c) (fun r m A' B' C' l1 l2 l3 => by
    rcases r with ⟨_ | x, s'⟩
    exacts [⟨m.1, nofun⟩, (u x (m.2 x rfl) s' m.1).mono (fun _ h => h) l1 l2 l3]) (by omega) (by omega) (by omega)
theorem j_then {p : W G α} {f : α → W G β} {a b c P} (h : J p a b c P) (u : ∀ x, P x → J (f x) (A - a) (B - b) (C - c) Q)
    (la : a ≤ A := by omega) (lb : b ≤ B := by omega) (lc : c ≤ C := by omega) : J (p >>= f) A B C Q := fun s => k_then (h s) u la lb lc
theorem j_ite {p q : W G α} {f : α → W G β} {x : Prop} [Decidable x] {a b c P} (h : J (if x then p else q) a b c P)
    (u : ∀ x, P x → J (f x) (A - a) (B - b) (C - c) Q) (la : a ≤ A := by omega) (lb : b ≤ B := by omega) (lc : c ≤ C := by omega) :
    J (if x then p >>= f else q >>= f) A B C Q := by
  split_ifs at h ⊢ <;> exact j_then h u la lb lc
theorem j_map {p : W G α} {f : α → β} (h : J p A B C fun x => Q (f x)) : J (f <$> p) A B C Q :=
  j_then (f := fun x => pure (f x)) h (fun _ r => j_pure r) le_rfl le_rfl le_rfl
theorem j_get {f : Wires G → W G β} (h : ∀ s, Inv s → J (f s) A B C Q) : J (get >>= f) A B C Q := fun s i => h s i s i
theorem j_set {s' : Wires G} {f : Unit → W G β} (i : Inv s') (h : J (f ()) A B C Q) : J (set s' >>= f) A B C Q := fun _ _ => h s' i
theorem j_modify {u : Wires G → Wires G} {f : Unit → W G β} (i : ∀ s, Inv s → Inv (u s)) (h : J (f ()) A B C Q) :
    J (modify u >>= f) A B C Q := fun s m => h (u s) (i s m)
theorem j_need {p : Prop} {f : Unit → W G β} (h : p → J (f ()) A B C Q) : J (need' p >>= f) A B C Q := by
  unfold need'; split_ifs with c
  exacts [h c, j_fail]
theorem j_ora {x : Vault G} (o : Vault.isOra x := by rfl) : J (down x) 1 0 0 := fun _ i => by
  simp only [down, Costs, o, if_true]; exact ⟨le_rfl, fun _ => ⟨i, fun _ _ => trivial⟩⟩
theorem j_plain {x : Vault G} (o : Vault.isOra x = false := by rfl) (n : named x = none := by rfl) (u : Steady x := by trivial) :
    J (down x) 0 1 0 := fun _ i => by
  simp only [down, Costs, o, n]; exact ⟨u, le_rfl, fun _ => ⟨i, fun _ _ => trivial⟩⟩
theorem j_named {x : Vault G} {l} (h : Small l) (o : Vault.isOra x = false := by rfl) (n : named x = some l := by rfl) :
    J (down x) 0 0 1 := fun _ i => by
  simp only [down, Costs, o, n]; exact ⟨h, le_rfl, fun _ => ⟨i, fun _ _ => trivial⟩⟩
theorem j_hash (w : String) (p : List Bytes) : J (Hash w p : W G Bytes) 0 1 0 := j_plain
theorem j_mapM {f : ι → W G α} {b c : ℕ} (L : List ι) (n : ℕ) (len : L.length ≤ n) (h : ∀ i ∈ L, J (f i) 0 b c) :
    J (L.mapM f) 0 (n * b) (n * c) fun out => out.length = L.length := by
  induction L generalizing n with
  | nil => exact j_pure rfl
  | cons i L ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by simp at len; omega)
    rw [List.mapM_cons, Nat.succ_mul, Nat.succ_mul]
    exact j_then (h i (by simp)) fun _ _ => j_then (ih n (by simpa using len) fun j m => h j (by simp [m])) fun _ e => j_pure (by simp [e])
theorem j_filterM {f : ι → W G Bool} (L : List ι) (n : ℕ) (len : L.length ≤ n) (h : ∀ i, J (f i) 0 1 0) : J (L.filterM f) 0 n 0 := by
  suffices u : ∀ (L acc : List ι) n, L.length ≤ n → J (List.filterAuxM f L acc) 0 n 0 by
    unfold List.filterM; exact j_then (u L [] n len) fun _ _ => j_pure
  intro L; induction L with
  | nil => exact fun _ _ _ => j_pure
  | cons i L ih => exact fun acc n len => j_then (h i) (fun _ _ => ih _ _ (by simp at len; omega)) (lb := by simp at len; omega)
theorem inv_set {l : Link G} (h : Small l) (c : ℕ) (s : Wires G) (i : Inv s) : Inv { s with links := s.links.set c l } :=
  fun x m => (List.mem_or_eq_of_mem_set m).elim (i x) (· ▸ h)
theorem inv_add {l : Link G} (h : Small l) (s : Wires G) (i : Inv s) : Inv { s with links := s.links ++ [l] } :=
  fun x m => (List.mem_append.1 m).elim (i x) fun m => List.mem_singleton.1 m ▸ h
end MoulinHelped.Adaptive.OnBytes.Linking.Count
