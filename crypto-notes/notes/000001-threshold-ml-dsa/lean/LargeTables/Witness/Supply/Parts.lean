import LargeTables.Witness.Supply.Words

/-! # The parts of the drafts: one for all powers of 2, one for each other ring, and one for each chosen wire -/
noncomputable section
namespace LargeTables.Witness
open Finset Function Classical LargeTables.Setting LargeTables.Setting.Program Ring
variable {G : Setting} {ρ : G.Rg} (P : G.Program)

def cls (ρ : G.Rg) : Option G.Rg := if ∃ n, (G.kind ρ).N = 2 ^ n then none else some ρ
def Chosen (x : G.Held ρ) : Prop := ∃ w feed, x = .prog w ∧ P.role ρ w = .chosen feed
/-- The part of a class, without chosen wires. -/
def cut (c : Option G.Rg) : G.Drafts →+ G.Drafts := .mk' (fun d => (fun ρ x => if cls ρ = c ∧ ¬ Chosen P x then d.1 ρ x else 0,
    fun ρ t => if cls ρ = c then d.2.1 ρ t else 0, fun ρ l => if c = none then d.2.2 ρ l else 0)) fun a b => by
  refine Prod.ext (funext₂ fun ρ x => ?_) (Prod.ext (funext₂ fun ρ x => ?_) (funext₂ fun ρ x => ?_)) <;>
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> simp
/-- The drafts with one point. -/
def lone (x : G.Wire ρ) : G.P ρ →+ G.Drafts := .mk' (fun y => (Pi.single ρ (Pi.single (.prog x) y), 0, 0)) fun a b => by
  simp only [Pi.single_add, Prod.mk_add_mk, add_zero]
def spot (x : G.Wire ρ) : G.Drafts →+ G.P ρ := .mk' (fun d => d.1 ρ (.prog x)) fun _ _ => rfl
theorem lone_apply (x : G.Wire ρ) (y) (ρ') (x' : G.Held ρ') (h : (⟨ρ', x'⟩ : Σ ρ, G.Held ρ) ≠ ⟨ρ, .prog x⟩) : (lone x y).1 ρ' x' = 0 := by
  simp only [lone, AddMonoidHom.mk'_apply]
  by_cases e : ρ' = ρ
  · subst e; rw [Pi.single_eq_same, Pi.single_eq_of_ne fun k => h (by rw [k])]
  · rw [Pi.single_eq_of_ne e]; rfl
theorem spot_lone (x : G.Wire ρ) (y) : spot x (lone x y) = y := by simp [spot, lone]
theorem drafts_ext {d d' : G.Drafts} (a : ∀ ρ x, d.1 ρ x = d'.1 ρ x) (b : ∀ ρ t, d.2.1 ρ t = d'.2.1 ρ t) (c : ∀ ρ l, d.2.2 ρ l = d'.2.2 ρ l) : d = d' :=
  Prod.ext (funext₂ a) (Prod.ext (funext₂ b) (funext₂ c))
theorem cut_cut (c c' : Option G.Rg) (d) : cut P c (cut P c' d) = if c' = c then cut P c d else 0 := by
  refine drafts_ext (fun ρ x => ?_) (fun ρ x => ?_) fun ρ x => ?_ <;> split_ifs with h <;> simp only [cut, AddMonoidHom.mk'_apply] <;> split_ifs <;> simp_all
variable {P}
theorem cut_lone {x : G.Wire ρ} (h : Chosen P (.prog x)) (c y) : cut P c (lone x y) = 0 := by
  refine drafts_ext (fun ρ' x' => ?_) (fun _ _ => by simp [cut, lone]) fun _ _ => by simp [cut, lone]
  simp only [cut, AddMonoidHom.mk'_apply]
  split_ifs with k
  · refine lone_apply x y ρ' x' fun e => k.2 ?_
    cases e; exact h
  · rfl
theorem spot_cut {x : G.Wire ρ} (h : Chosen P (.prog x)) (c d) : spot x (cut P c d) = 0 := by simp [spot, cut, h]
theorem cls_lift (l : G.Lift ρ) : cls ρ = none := if_pos ⟨_, (G.down ρ l).size.1⟩
theorem onWire_cut (c) (d : All G) (x : G.Held ρ) : onWire x (fun j => cut P c (d j)) = if cls ρ = c ∧ ¬ Chosen P x then onWire x d else 0 := by
  funext j; simp only [onWire, cut, AddMonoidHom.mk'_apply]; split_ifs <;> rfl
theorem onVeil_cut (c) (d : All G) (t : G.Veil ρ) : onVeil t (fun j => cut P c (d j)) = if cls ρ = c then onVeil t d else 0 := by
  funext j; simp only [onVeil, cut, AddMonoidHom.mk'_apply]; split_ifs <;> rfl
theorem onBits_cut (c) (d : All G) (l : G.Lift ρ) : onBits l (fun j => cut P c (d j)) = if c = none then onBits l d else 0 := by
  funext j; simp only [onBits, cut, AddMonoidHom.mk'_apply]; split_ifs <;> rfl
theorem not_chosen (g : P.Good) {v u} (h : P.value ρ v = some u) : ¬ Chosen P (.prog u.wire) := by
  rintro ⟨w, feed, e, k⟩
  cases e
  rw [(g.values ρ v u h).1] at k; cases k
theorem cut_mem (g : P.Good) {d : All G} (hd : d ∈ free P) (c) : (fun j => cut P c (d j)) ∈ free P := by
  refine ⟨fun ρ x hx => ?_, fun ρ v u l h h' => ?_, fun ρ l h s => ?_, fun ρ l h s => ?_, fun ρ h t s => ?_⟩
  · rw [onWire_cut]; split_ifs; exacts [hd.wire ρ x hx, zero_mem _]
  · have := hd.value ρ v u l h h'
    simp only [readH, AddMonoidHom.mk'_apply, onWire_cut, onVeil_cut, not_chosen g h, not_false_iff, and_true] at this ⊢
    split_ifs
    · exact this
    · simp
  · have n : ¬ Chosen P (.seed l) := by rintro ⟨_, _, e, _⟩; cases e
    simp only [onWire_cut, onBits_cut, cls_lift l, n, not_false_iff, and_true, eq_comm (a := (none : Option G.Rg))]
    split_ifs
    · exact hd.bits ρ l h s
    · simp
  · rw [onVeil_cut]; split_ifs
    · exact hd.square ρ l h s
    · simp
  · rw [onVeil_cut]; split_ifs
    · exact hd.opened ρ h t s
    · simp
theorem lone_mem (g : P.Good) {x : G.Wire ρ} (h : Chosen P (.prog x)) {y : G.H → G.P ρ} (hy : y ∈ wireCode (P.shape ρ x)) : (fun j => lone x (y j)) ∈ free P := by
  have off (ρ') (x' : G.Held ρ') (ne : (⟨ρ', x'⟩ : Σ ρ, G.Held ρ) ≠ ⟨ρ, .prog x⟩) : onWire x' (fun j => lone x (y j)) = 0 := funext fun j => lone_apply x _ ρ' x' ne
  have veil (ρ') (t : G.Veil ρ') : onVeil t (fun j => lone x (y j)) = 0 := rfl
  have bits (ρ') (l : G.Lift ρ') : onBits l (fun j => lone x (y j)) = 0 := rfl
  refine ⟨fun ρ' x' _ => ?_, fun ρ' v u l k _ => ?_, fun ρ' l _ s => ?_, fun ρ' l _ s => by simp [veil], fun ρ' _ t s => by simp [veil]⟩
  · by_cases e : (⟨ρ', x'⟩ : Σ ρ, G.Held ρ) = ⟨ρ, .prog x⟩
    · cases e
      rw [show onWire (.prog x) (fun j => lone x (y j)) = y from funext fun j => spot_lone x _]; exact hy
    · rw [off _ _ e]; exact zero_mem _
  · rw [off _ _ fun e => not_chosen g k (by
      obtain rfl : ρ' = ρ := congrArg Sigma.fst e
      rw [eq_of_heq (Sigma.mk.inj e).2]; exact h)]
    simp [readH, veil]
  · rw [off _ _ fun e => by
      obtain rfl : ρ' = ρ := congrArg Sigma.fst e
      cases eq_of_heq (Sigma.mk.inj e).2]
    simp [bits]
variable (P) in
/-- The chosen wires. -/
abbrev Fed := {z : Σ ρ, G.Wire ρ // Chosen P (.prog z.2)}
/-- The parts add up. -/
theorem sum_parts (d : G.Drafts) : ∑ c, cut P c d + ∑ z : Fed P, lone z.1.2 (spot z.1.2 d) = d := by
  refine drafts_ext (fun ρ x => ?_) (fun ρ t => ?_) fun ρ l => ?_
  · simp only [Prod.fst_add, Pi.add_apply, Prod.fst_sum, Finset.sum_apply, cut, AddMonoidHom.mk'_apply]
    by_cases h : Chosen P x
    · obtain ⟨w, feed, rfl, k⟩ := h
      have h : Chosen P (.prog w) := ⟨w, feed, rfl, k⟩
      rw [sum_eq_zero fun c _ => if_neg fun e => e.2 h, zero_add, sum_eq_single (⟨⟨ρ, w⟩, h⟩ : Fed P) (fun z _ ne => lone_apply _ _ _ _ fun e => ne ?_) (by simp)]
      · exact spot_lone w _
      · obtain ⟨⟨ρ', w'⟩, _⟩ := z
        cases e; rfl
    · rw [sum_eq_zero (s := (univ : Finset (Fed P))) fun z _ => lone_apply _ _ _ _ fun e => h ?_]
      · simp [h]
      · obtain ⟨⟨ρ', w'⟩, hz⟩ := z
        cases e; exact hz
  · simp [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, cut, lone, -Fintype.sum_option]
  · simp [Prod.snd_sum, Finset.sum_apply, cut, lone]

/-- The prime of a class. -/
def prime : Option G.Rg → ℕ | none => 2 | some ρ => if (G.kind ρ).N.Prime then (G.kind ρ).N else 2
instance (c : Option G.Rg) : Fact (prime c).Prime := ⟨by cases c <;> simp only [prime] <;> [skip; split_ifs] <;> first | assumption | norm_num⟩
theorem kill {H σ : Type} (k : Ring H σ) {m : ℕ} (h : k.N ∣ m) (y : k.P) : m • y = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod k.N), (ZMod.natCast_eq_zero_iff _ _).2 h, zero_smul]
theorem cut_killed (rings : ∀ ρ, (∃ n, (G.kind ρ).N = 2 ^ n) ∨ (G.kind ρ).N.Prime) (c) : ∃ n, ∀ d, prime c ^ n • cut P c d = 0 := by
  have : ∃ n, ∀ ρ, cls ρ = c → (G.kind ρ).N ∣ prime c ^ n := by
    cases c with
    | none =>
      have (ρ : G.Rg) : ∃ n, cls ρ = none → (G.kind ρ).N = 2 ^ n := by
        by_cases h : ∃ n, (G.kind ρ).N = 2 ^ n
        exacts [h.imp fun _ e _ => e, ⟨0, fun e => by simp [cls, h] at e⟩]
      choose e he using this
      exact ⟨univ.sup e, fun ρ h => he ρ h ▸ pow_dvd_pow 2 (le_sup (mem_univ ρ))⟩
    | some ρ =>
      refine ⟨1, fun ρ' h => ?_⟩
      unfold cls at h
      split_ifs at h with k
      cases h
      simp [prime, (rings ρ).resolve_left k]
  obtain ⟨n, hn⟩ := this
  refine ⟨n, fun d => drafts_ext (fun ρ x => ?_) (fun ρ x => ?_) fun ρ l => ?_⟩ <;>
    simp only [cut, AddMonoidHom.mk'_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply] <;> split_ifs with h
  exacts [kill _ (hn ρ h.1) _, smul_zero _, kill _ (hn ρ h) _, smul_zero _, kill _ (hn _ (h ▸ if_pos ⟨1, (G.down ρ l).size.2.2⟩)) _, smul_zero _]

end LargeTables.Witness
