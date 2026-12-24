import Faest.QProof.Ev
/-! Degree of purified states, and the sum of influences. -/
namespace Faest
variable {m d : Nat} {LT : List Query} {t : Nat} {f g : Fn m → Rat}

theorem Deg.mono {t'} (h : Deg LT t f) (k : t ≤ t') : Deg LT t' f :=
  let ⟨l, p, e⟩ := h; ⟨l, fun x hx => ⟨Nat.le_trans (p x hx).1 k, (p x hx).2⟩, e⟩
theorem Deg.of_free (h : Free (· ∈ LT) f) : Deg LT 0 f :=
  ⟨[([], f)], fun x hx => by
    rw [List.mem_singleton.1 hx]; exact ⟨Nat.le_refl _, h.mono fun q k => k.1⟩,
    fun H => by simp [lsum]⟩
theorem Deg.const (c : Rat) : Deg LT t (fun _ : Fn m => c) := (Deg.of_free (free_const _ c)).mono (Nat.zero_le _)
theorem Deg.add (h : Deg LT t f) (h' : Deg LT t g) : Deg LT t fun H => f H + g H := by
  obtain ⟨l, p, e⟩ := h
  obtain ⟨l', p', e'⟩ := h'
  exact ⟨l ++ l', fun x hx => (List.mem_append.1 hx).elim (p x) (p' x),
    fun H => by rw [lsum_append, ← e, ← e']⟩
theorem Deg.lsum {α : Type} {l : List α} {φ : α → Fn m → Rat} (h : ∀ a ∈ l, Deg LT t (φ a)) :
    Deg LT t fun H => lsum l fun a => φ a H := by
  induction l with
  | nil => exact Deg.const 0
  | cons a l ih => exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))
theorem Deg.mul {vs : List Query} (h : Deg LT t f) (hg : Free (fun q => q ∈ LT ∧ q ∉ vs) g) :
    Deg LT (t + vs.length) fun H => g H * f H := by
  obtain ⟨l, p, e⟩ := h
  refine ⟨l.map fun x => (x.1 ++ vs, fun H => g H * x.2 H), fun y hy => ?_, fun H => by
    show g H * f H = _
    rw [e, lsum_map, lsum_mul_left]⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  refine ⟨by have := (p x hx).1; simp only [List.length_append]; omega, fun H H' s => ?_⟩
  show g H * x.2 H = g H' * x.2 H'
  rw [hg H H' fun q n => s q fun k => n ⟨k.1, fun z => k.2 (List.mem_append_right _ z)⟩,
    (p x hx).2 H H' fun q n => s q fun k => n ⟨k.1, fun z => k.2 (List.mem_append_left _ z)⟩]
theorem Deg.mul_free (h : Deg LT t f) (hg : Free (· ∈ LT) g) : Deg LT t fun H => g H * f H :=
  Deg.mul (vs := []) h (hg.mono fun _ k => k.1)
theorem lsum_pick' {α : Type} [Enum α] (w : α) (F : α → Rat) :
    lsum Enum.elems (fun v => ind (w = v) * F v) = F w := by
  rw [lsum_congr (g := fun v => ind (v = w) * F w) fun v _ => by
    by_cases h : w = v
    · subst h; rfl
    · rw [ind_false h, ind_false (Ne.symm h)]; simp]
  rw [lsum_mul_right, lsum_ind_eq_of_nodup Enum.nodup, ind_true (Enum.complete w), Rat.one_mul]
theorem Deg.pick {β : Type} [Enum β] {vs : List Query} {F : β → Fn m → Rat} (h : ∀ y, Deg LT t (F y))
    {r : Fn m → β} (hr : Free (fun q => q ∈ LT ∧ q ∉ vs) r) :
    Deg LT (t + vs.length) fun H => F (r H) H := by
  have := Deg.lsum (l := Enum.elems) fun y _ => (h y).mul (hr.comp fun z => ind (z = y))
  simpa only [lsum_pick' _ fun y => F y _] using this

variable {φ : PState m d}
theorem DegS.const (ψ : QState d) : DegS LT 0 (fun _ : Fn m => ψ) := fun _ => Deg.const _
theorem DegS.mono {t'} (h : DegS LT t φ) (k : t ≤ t') : DegS LT t' φ := fun w => (h w).mono k
theorem DegS.gate (h : DegS LT t φ) (U) : DegS LT t fun H => applyGate U (φ H) := fun i => by
  simp only [applyGate, Prog.sumFin_eq]
  exact Deg.lsum fun w _ => (h w).mul_free (free_const _ _)
theorem DegS.cut (h : DegS LT t φ) (b v) : DegS LT t fun H => cut b v (φ H) := fun w => by
  simp only [Faest.cut]; split
  · exact h w
  · exact Deg.const 0
/-- A superposition query whose answer at `w` is `r w H`, which reads at most `vs w`. -/
theorem DegS.put (h : DegS LT t φ) {k : Nat} (put : BitVec m → Fin d → Fin d) (r : Fin d → Fn m → BitVec m)
    (vs : Fin d → List Query) (hk : ∀ w, (vs w).length ≤ k)
    (hr : ∀ w, Free (fun q => q ∈ LT ∧ q ∉ vs w) (r w)) :
    DegS LT (t + k) fun H w => φ H (put (r w H) w) := fun w =>
  (Deg.pick (F := fun y H => φ H (put y w)) (fun _ => h _) (hr w)).mono (by have := hk w; omega)
/-- The branch on which `r H = y`. -/
noncomputable def onto {β : Type} (r : Fn m → β) (y : β) (φ : PState m d) : PState m d :=
  fun H w => ind (r H = y) * φ H w
theorem DegS.onto {β : Type} (h : DegS LT t φ) {vs : List Query} {r : Fn m → β}
    (hr : Free (fun q => q ∈ LT ∧ q ∉ vs) r) (y : β) : DegS LT (t + vs.length) (onto r y φ) :=
  fun w => (h w).mul (hr.comp fun z => ind (z = y))

/-! ### Influences -/
theorem pyth (v : Query) (f : Fn m → Rat) (H : Fn m) :
    Es [v] (fun H => f H * f H) H = Es [v] (fun H => Es [v] f H * Es [v] f H) H
      + Es [v] (fun H => (f H - Es [v] f H) * (f H - Es [v] f H)) H := by
  have fr := free_Es_self [v] f
  have e1 : Es [v] (fun H => Es [v] f H * Es [v] f H) H = Es [v] f H * Es [v] f H :=
    Es_of_free (fr.comp fun z => z * z) (fun _ h => h) H
  have e2 : Es [v] (fun H => Es [v] f H * f H) H = Es [v] f H * Es [v] f H := Es_mul_free fr (fun _ h => h) f H
  rw [Es_congr (f := fun H => (f H - Es [v] f H) * (f H - Es [v] f H))
    (g := fun H => f H * f H + (-2 * (Es [v] f H * f H) + Es [v] f H * Es [v] f H)) fun _ => by grind,
    Es_add, Es_add, Es_mul_left, e1, e2]
  grind

theorem pyth' {L : List Query} {v} (hv : v ∈ L) (f : Fn m → Rat) (H : Fn m) :
    Es L (fun H => f H * f H) H = Es L (fun H => Es [v] f H * Es [v] f H) H
      + Es L (fun H => (f H - Es [v] f H) * (f H - Es [v] f H)) H := by
  have hs : ∀ x ∈ [v], x ∈ L := by simpa
  rw [← Es_tower hs, funext (pyth v f), Es_add, Es_tower hs, Es_tower hs]

def Few (vs : List Query) (k : Nat) (f : Fn m → Rat) : Prop :=
  ∃ l : List (List Query × (Fn m → Rat)),
    (∀ x ∈ l, x.1.countP (· ∈ vs) ≤ k ∧ Free (fun q => q ∈ vs ∧ q ∉ x.1) x.2) ∧
      ∀ H, f H = lsum l fun x => x.2 H

theorem count_cons_le {v vs} (l : List Query) :
    l.countP (· ∈ vs) ≤ l.countP (· ∈ v :: vs) := List.countP_mono_left (by simp +contextual)
theorem count_cons_lt {v vs} (hv : v ∉ vs) : ∀ l : List Query, v ∈ l →
    l.countP (· ∈ vs) + 1 ≤ l.countP (· ∈ v :: vs)
  | y :: l, h => by
    have := count_cons_le (v := v) (vs := vs) l
    by_cases e : y = v
    · subst e; simp only [List.countP_cons, hv, List.mem_cons_self]; simp at this ⊢; omega
    · have := count_cons_lt hv l ((List.mem_cons.1 h).resolve_left (Ne.symm e))
      simp only [List.countP_cons, List.mem_cons (a := y), e, false_or]; omega

theorem Few.A {v vs k} (h : Few (v :: vs) k f) : Few vs k (Es [v] f) := by
  obtain ⟨l, p, e⟩ := h
  refine ⟨l.map fun x => (x.1, Es [v] x.2), fun y hy => ?_, fun H => by
    rw [funext e, Es_lsum, lsum_map]⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact ⟨Nat.le_trans (count_cons_le _) (p x hx).1,
    free_Es ((p x hx).2.mono fun q k => ⟨List.mem_cons_of_mem _ k.1, k.2⟩) _⟩

theorem Few.B {v vs k} (hv : v ∉ vs) (h : Few (v :: vs) k f) :
    Few vs (k - 1) (fun H => f H - Es [v] f H) ∧ (k = 0 → ∀ H, f H - Es [v] f H = 0) := by
  obtain ⟨l, p, e⟩ := h
  have z : ∀ x ∈ l, v ∉ x.1 → ∀ H, x.2 H - Es [v] x.2 H = 0 := fun x hx n H => by
    rw [Es_of_free (p x hx).2 (by simpa using n)]; grind
  have s : ∀ H, f H - Es [v] f H = lsum l fun x => x.2 H - Es [v] x.2 H := fun H => by
    have := lsum_add l (fun x => x.2 H - Es [v] x.2 H) fun x => Es [v] x.2 H
    rw [lsum_congr (g := fun x => x.2 H) fun _ _ => by grind] at this
    rw [funext e, Es_lsum]; grind
  refine ⟨⟨l.map fun x => if v ∈ x.1 then (x.1, fun H => x.2 H - Es [v] x.2 H) else ([], fun _ => 0),
    fun y hy => ?_, fun H => ?_⟩, fun k0 H => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    split
    · rename_i hm
      have := count_cons_lt hv _ hm
      have := (p x hx).1
      have fr := (p x hx).2.mono (V' := fun q => q ∈ vs ∧ q ∉ x.1) fun q k => ⟨List.mem_cons_of_mem _ k.1, k.2⟩
      exact ⟨by show x.1.countP _ ≤ _; omega, fun H H' k => by
        show _ - _ = _ - _; rw [fr H H' k, free_Es fr _ H H' k]⟩
    · exact ⟨Nat.zero_le _, free_const _ _⟩
  · show f H - _ = _
    rw [s, lsum_map]
    refine lsum_congr fun x hx => ?_
    split
    · rfl
    · rename_i n; exact z x hx n H
  · rw [s, lsum_congr (g := fun _ => 0) fun x hx => z x hx (fun hm => by
      have := count_cons_lt hv _ hm; have := (p x hx).1; omega) H, lsum_zero]

/-- The part of `f` that depends on `x`. -/
noncomputable def Dx (x : Query) (f : Fn m → Rat) : Fn m → Rat := fun H => f H - Es [x] f H

theorem few_inf : ∀ (vs : List Query), vs.Nodup → ∀ k (f : Fn m → Rat) H0, Few vs k f →
    lsum vs (fun x => Es vs (fun H => Dx x f H * Dx x f H) H0) ≤ k * Es vs (fun H => f H * f H) H0
  | [], _, k, f, H0, _ => Rat.mul_nonneg Rat.natCast_nonneg (sq_pos _)
  | v :: vs, hn, k, f, H0, h => by
    have ⟨hv, hn'⟩ := List.nodup_cons.1 hn
    have hB := h.B hv
    have lift : ∀ j (g : Fn m → Rat), Few vs j g →
        lsum vs (fun x => Es (v :: vs) (fun H => Dx x g H * Dx x g H) H0)
          ≤ j * Es (v :: vs) (fun H => g H * g H) H0 := fun j g hg => by
      simp only [Es_cons]
      rw [← avg_lsum, ← avg_mul_left]
      exact avg_mono fun a => few_inf vs hn' j g _ hg
    have iA := lift k _ h.A
    have iB := lift _ _ hB.1
    have sp : ∀ x, Es (v :: vs) (fun H => Dx x f H * Dx x f H) H0 =
        Es (v :: vs) (fun H => Dx x (Es [v] f) H * Dx x (Es [v] f) H) H0 +
        Es (v :: vs) (fun H => Dx x (fun H => f H - Es [v] f H) H * Dx x (fun H => f H - Es [v] f H) H) H0 := by
      intro x
      have c1 : ∀ H, Es [v] (Dx x f) H = Dx x (Es [v] f) H := fun H => by
        unfold Dx; rw [Es_sub, Es_comm]
      have c2 : ∀ H, Dx x f H - Es [v] (Dx x f) H = Dx x (fun H => f H - Es [v] f H) H := fun H => by
        rw [c1]; unfold Dx; rw [Es_sub]; grind
      rw [pyth' (v := v) List.mem_cons_self]; simp only [c2]; simp only [c1]
    have p := pyth' (L := v :: vs) List.mem_cons_self f H0
    show Es (v :: vs) (fun H => (f H - Es [v] f H) * (f H - Es [v] f H)) H0 + _ ≤ _
    simp only [sp]; rw [lsum_add, p]
    cases k with
    | zero =>
      have z := hB.2 rfl
      simp only [z, Rat.mul_zero, Es_const] at *
      simp at *; grind
    | succ k =>
      simp only [Nat.add_sub_cancel] at iB
      push_cast at *; grind

theorem inf_sum {LT : List Query} (hn : LT.Nodup) {t} {φ : PState m d} (h : DegS LT t φ) (H0 : Fn m) :
    lsum LT (fun x => Es LT (fun H => qnorm (qsub (φ H) (PiS [x] φ H))) H0)
      ≤ t * Es LT (fun H => qnorm (φ H)) H0 := by
  simp only [qnorm_eq, Es_lsum]
  rw [lsum_comm, ← lsum_mul_left]
  refine lsum_mono fun w _ => few_inf LT hn t (fun H => φ H w) H0 ?_
  obtain ⟨l, p, e⟩ := h w
  exact ⟨l, fun x hx => ⟨Nat.le_trans List.countP_le_length (p x hx).1, (p x hx).2⟩, e⟩

theorem piS_le1 {L : List Query} (H0 : Fn m) : ∀ (S : List Query), (∀ x ∈ S, x ∈ L) → ∀ f : Fn m → Rat,
    Es L (fun H => (f H - Es S f H) * (f H - Es S f H)) H0
      ≤ lsum S fun x => Es L (fun H => Dx x f H * Dx x f H) H0
  | [], _, f => by simp [lsum, Rat.sub_self]
  | v :: S, hs, f => by
    have hv := hs v List.mem_cons_self
    have ih := piS_le1 H0 S (fun x k => hs x (List.mem_cons_of_mem _ k)) (Es [v] f)
    have e : ∀ H, Es (v :: S) f H = Es S (Es [v] f) H := fun H => by rw [Es_comm]; rfl
    have e' : ∀ H, Es [v] (Es S (Es [v] f)) H = Es S (Es [v] f) H := fun H => by
      rw [Es_comm]; exact Es_congr fun H => Es_tower (fun _ k => k) f H
    rw [pyth' hv]
    simp only [e, Es_sub, e']
    have l2 : lsum S (fun x => Es L (fun H => Dx x (Es [v] f) H * Dx x (Es [v] f) H) H0)
        ≤ lsum S fun x => Es L (fun H => Dx x f H * Dx x f H) H0 := lsum_mono fun x _ => by
      have c1 : ∀ H, Es [v] (Dx x f) H = Dx x (Es [v] f) H := fun H => by
        unfold Dx; rw [Es_sub, Es_comm]
      rw [pyth' hv (Dx x f)]; simp only [c1]
      have := Es_nonneg (L := L) (H := H0) fun H => sq_pos (Dx x f H - Dx x (Es [v] f) H)
      grind
    rw [Es_congr (f := fun H => (f H - Es S (Es [v] f) H - (Es [v] f H - Es S (Es [v] f) H)) * _)
      (g := fun H => Dx v f H * Dx v f H) fun H => by unfold Dx; grind]
    simp only [lsum]; grind

theorem piS_le {LT S : List Query} (hs : ∀ x ∈ S, x ∈ LT) (φ : PState m d) (H0 : Fn m) :
    Es LT (fun H => qnorm (qsub (φ H) (PiS S φ H))) H0
      ≤ lsum S fun x => Es LT (fun H => qnorm (qsub (φ H) (PiS [x] φ H))) H0 := by
  simp only [qnorm_eq, Es_lsum]
  rw [lsum_comm]
  exact lsum_mono fun w _ => piS_le1 H0 S hs fun H => φ H w

end Faest
