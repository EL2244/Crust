import Freshet.Dealing.Statement.Unnumbered
import Freshet.Dealing.Proof.NamingVotes
/-! # Unnumbered tables: the oracle tables of the two games

The table of the game with unnumbered entries and that of the game with leaves agree, but that the digest of a table stands
at the renumbered input (`Tabs`). A call at another point keeps this for sure, and so does a call of a table's digest. A fresh
`pd` keeps it unless it is in use, as an earlier `pd` or in front of an earlier input of a table's digest. -/
set_option exponentiation.threshold 600
noncomputable section
namespace Freshet.Dealing.Unnumbered
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {α : Type}
abbrev TT (G : Setting) := (z : Showing.Point G) → Option z.Ans
abbrev orc : (z : Showing.Point G) → TT G → PMF (z.Ans × TT G) := ro Showing.Point.law
abbrev tableAt (x : Bytes) (e : Ents G) : Showing.Point G := .base (.g (.table x e))
abbrev planAt (κ : Fin G.U) (π : Plan G) (t : Fin G.K → Vec 6 Fq) : Showing.Point G := .base (.tab κ π t)
/-- The digests of plans and of tables. -/
def markedB : Point G → Bool | .tab .. => true | .g (.table ..) => true | _ => false
def marked : Showing.Point G → Bool | .base z => markedB z | _ => false

/-! ## The map of inputs -/
theorem shift_inj (κ : ℕ) : Injective (shift (G := G) κ) := fun e e' h => funext fun j => by
  have := congrFun h (κ * G.K + j)
  simpa only [shift, if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left] using this
theorem shift_ents (κ : Fin G.U) (entries : Entries G) : shift κ (ents entries) = G.ents κ entries := by
  funext j n
  unfold shift ents Setting.ents Setting.offset
  by_cases h : κ.val * G.K ≤ j
  · rw [if_pos h]
    by_cases h' : (j - κ.val * G.K) * G.L + n.val < G.V
    · rw [dif_pos h', dif_pos ⟨h, h'⟩]
    · rw [dif_neg h', dif_neg fun c => h' c.2]
  · rw [if_neg h, dif_neg fun c => h c.1]
/-- The renumbered point. -/
abbrev moved (names : Bytes → ℕ) (x : Bytes) (e : Ents G) : Showing.Point G := tableAt x (shift (names (x.take 64)) e)
theorem tableAt_inj {x x' : Bytes} {e e' : Ents G} (h : tableAt x e = tableAt x' e') : x = x' ∧ e = e' := by
  cases h; exact ⟨rfl, rfl⟩
theorem moved_inj {names : Bytes → ℕ} {x x' : Bytes} {e e' : Ents G} (h : moved names x e = moved names x' e') :
    tableAt x e = tableAt x' e' := by
  obtain ⟨rfl, h⟩ := tableAt_inj h
  rw [shift_inj _ h]

/-! ## The relation -/
/-- The values of 64 bytes in use: in front of an input of a table's digest, or as a `pd`. -/
def Used (T : TT G) : Set Dig :=
  {d | (∃ x e, T (tableAt x e) ≠ none ∧ x.take 64 = List.ofFn d) ∨ ∃ κ π t, T (planAt κ π t) = some d}
/-- The two tables, with `m` of `n` draws left. -/
structure Tabs (n m : ℕ) (names : Bytes → ℕ) (T T' : TT G) : Prop where
  off : ∀ z, (∀ x e, z ≠ tableAt x e) → T z = T' z
  tbl : ∀ x e, T (tableAt x e) = T' (moved names x e)
  only : ∀ x e', T' (tableAt x e') ≠ none → ∃ e, T (tableAt x e) ≠ none
  noted : ∀ κ π t d, T (planAt κ π t) = some d → names (List.ofFn d) = κ
  size : (Used T).encard + m ≤ n

variable {n m : ℕ} {names : Bytes → ℕ} {T T' : TT G}
theorem Tabs.mono (h : Tabs n m names T T') {m' : ℕ} (l : m' ≤ m) : Tabs n m' names T T' :=
  ⟨h.off, h.tbl, h.only, h.noted, le_trans (by gcongr) h.size⟩

/-- **A call at another point.** -/
theorem call_quiet (h : Tabs n m names T T') (z : Showing.Point G) (hz : marked z = false) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tabs n m names r.2 r'.2) 1 0 (orc z T) (orc z T') := by
  have n1 : ∀ x e, tableAt x e ≠ z := fun x e c => by subst c; cases hz
  have n2 : ∀ κ π t, planAt κ π t ≠ z := fun _ _ _ c => by subst c; cases hz
  have e := h.off z fun x e c => n1 x e c.symm
  rcases hT : T z with _ | v
  · rw [orc, ro_none _ hT, ro_none _ (e ▸ hT)]
    refine Coupled.map ((Coupled.refl _).mono (fun v v' c => ?_) le_rfl le_rfl)
    subst c
    have u : Used (update T z (some v)) = Used T := by
      ext d; simp only [Used, Set.mem_ofPred_eq, update_of_ne (n1 _ _), update_of_ne (n2 _ _ _)]
    refine ⟨rfl, fun y hy => ?_, fun x e => ?_, fun x e => ?_, fun κ π t d => ?_, by rw [u]; exact h.size⟩
    · by_cases c : y = z
      · subst c; simp only [update_self]
      · simp only [update_of_ne c]; exact h.off y hy
    · simp only [update_of_ne (n1 _ _)]; exact h.tbl x e
    · simp only [update_of_ne (n1 _ _)]; exact h.only x e
    · simp only [update_of_ne (n2 _ _ _)]; exact h.noted κ π t d
  · rw [orc, ro_some _ hT, ro_some _ (e ▸ hT)]
    exact Coupled.pure ⟨rfl, h⟩
/-- **A program that calls neither digest.** -/
theorem run_quiet (h : Tabs n m names T T') {p : Showing.Code G α} (hp : p.Calls marked 0) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tabs n m names r.2 r'.2) 1 0 (lawWith orc p T) (lawWith orc p T') := by
  have := Coupled.run (h := orc) (h' := orc) (Inv := fun k U U' => k = 0 ∧ Tabs n m names U U')
    (c := fun z => (marked z).toNat) (κ := 1) (δ := 0) le_rfl (fun z U U' k hk i => by
      obtain ⟨rfl, i1⟩ := i
      have hz : marked z = false := by cases e : marked z <;> simp_all
      exact (call_quiet i1 z hz).mono (fun r r' e => ⟨e.1, Nat.zero_sub _, e.2⟩) (by simp) (by simp))
    (Prog.Spent.of_calls hp) (s := T) (t := T') ⟨rfl, h⟩
  exact this.mono (fun r r' ⟨e, _, i⟩ => ⟨e, i.2⟩) (by simp) (by simp)

/-- **A call of a table's digest**, with room for the first 64 bytes of its input among the values in use. -/
theorem call_table (h : Tabs n m names T T') (x : Bytes) (e : Ents G) {m' : ℕ} (hm : m' ≤ m)
    (room : ∀ S : Set Dig, S ⊆ Used T ∪ {d | x.take 64 = List.ofFn d} → S.encard + m' ≤ n) :
    Coupled (fun (r r' : Dig × TT G) => r.1 = r'.1 ∧ Tabs n m' names r.2 r'.2 ∧ ∀ κ π t, r'.2 (planAt κ π t) = T' (planAt κ π t))
      1 0 (orc (tableAt x e) T) (orc (moved names x e) T') := by
  have e0 := h.tbl x e
  have n2 : ∀ κ π t y e, planAt κ π t ≠ tableAt (G := G) y e := fun _ _ _ _ _ c => by cases c
  rcases hT : T (tableAt x e) with _ | v
  · rw [orc, ro_none _ hT, ro_none _ (e0 ▸ hT)]
    refine Coupled.map ((Coupled.refl (unif Dig)).mono (fun v v' c => ?_) le_rfl le_rfl)
    subst c
    refine ⟨rfl, ⟨fun y hy => ?_, fun y e' => ?_, fun y e' c => ?_, fun κ π t d => ?_, room _ ?_⟩,
      fun κ π t => update_of_ne (n2 _ _ _ _ _) _ _⟩
    · simp only [update_of_ne (hy _ _)]; exact h.off y hy
    · by_cases c : tableAt y e' = tableAt x e
      · cases c; simp only [update_self]
      · simp only [update_of_ne c, update_of_ne fun c' => c (moved_inj c')]; exact h.tbl y e'
    · by_cases c' : y = x
      · subst c'; exact ⟨e, by simp⟩
      · simp only [update_of_ne fun c => c' (tableAt_inj c).1] at c ⊢
        exact h.only y e' c
    · simp only [update_of_ne (n2 _ _ _ _ _)]; exact h.noted κ π t d
    · rintro d (⟨y, e', e1, e2⟩ | ⟨κ, π, t, e1⟩)
      · by_cases c : y = x
        · exact .inr (c ▸ e2)
        · simp only [update_of_ne fun c' => c (tableAt_inj c').1] at e1; exact .inl (.inl ⟨y, e', e1, e2⟩)
      · simp only [update_of_ne (n2 _ _ _ _ _)] at e1; exact .inl (.inr ⟨κ, π, t, e1⟩)
  · rw [orc, ro_some _ hT, ro_some _ (e0 ▸ hT)]
    exact Coupled.pure ⟨rfl, h.mono hm, fun _ _ _ => rfl⟩

/-- What a call of a plan's digest gives: related tables under the new names. -/
structure Noted (n m : ℕ) (names : Bytes → ℕ) (κ : Fin G.U) (π : Plan G) (t : Fin G.K → Vec 6 Fq) (r r' : Dig × TT G) : Prop where
  same : r.1 = r'.1
  tabs : Tabs n m (update names (List.ofFn r.1) κ) r.2 r'.2
  mem : r.2 (planAt κ π t) = some r.1
/-- **A call of a plan's digest.** -/
theorem call_plan (h : Tabs n m names T T') (hm : 1 ≤ m) (κ : Fin G.U) (π : Plan G) (t : Fin G.K → Vec 6 Fq) :
    Coupled (Noted n (m - 1) names κ π t) 1 (n * (1 / 2 ^ 512)) (orc (planAt κ π t) T) (orc (planAt κ π t) T') := by
  have n2 : ∀ y e, tableAt y e ≠ planAt κ π t := fun _ _ c => by cases c
  have e := h.off (planAt κ π t) fun x e c => n2 x e c.symm
  rcases hT : T (planAt κ π t) with _ | v
  swap
  · rw [orc, ro_some _ hT, ro_some _ (e ▸ hT)]
    have u : update names (List.ofFn v) κ = names := update_eq_self_iff.2 (h.noted _ _ _ _ hT).symm
    exact (Coupled.pure ⟨rfl, by rw [u]; exact h.mono (Nat.sub_le _ _), hT⟩).mono (fun _ _ c => c) le_rfl zero_le
  rw [orc, ro_none _ hT, ro_none _ (e ▸ hT)]
  intro F F' h1 hF
  rw [mean_map, mean_map, one_mul]
  have good : ∀ v : Dig, v ∉ Used T → Noted n (m - 1) names κ π t (v, update T (planAt κ π t) (some v))
      (v, update T' (planAt κ π t) (some v)) := fun v hv => by
    have old : ∀ κ' π' t' d, update T (planAt κ π t) (some v) (planAt κ' π' t') = some d →
        (κ' = κ ∧ d = v) ∨ T (planAt κ' π' t') = some d := fun κ' π' t' d c => by
      by_cases c' : planAt κ' π' t' = planAt κ π t
      · cases c'; rw [update_self] at c; exact .inl ⟨rfl, (Option.some.inj c).symm⟩
      · rw [update_of_ne c'] at c; exact .inr c
    refine ⟨rfl, ⟨fun y hy => ?_, fun x e => ?_, fun x e c => ?_, fun κ' π' t' d c => ?_, ?_⟩, by simp only [update_self]⟩
    · by_cases c : y = planAt κ π t
      · subst c; simp only [update_self]
      · simp only [update_of_ne c]; exact h.off y hy
    · simp only [update_of_ne (n2 _ _)]
      by_cases c : x.take 64 = List.ofFn v
      · have e1 : ∀ e, T (tableAt x e) = none := fun e => by_contra fun c' => hv (.inl ⟨x, e, c', c⟩)
        rw [e1]
        by_contra c'
        obtain ⟨e', e2⟩ := h.only x (shift (update names (List.ofFn v) κ (x.take 64)) e) fun e => c' e.symm
        exact e2 (e1 e')
      · rw [update_of_ne c]; exact h.tbl x e
    · simp only [update_of_ne (n2 _ _)] at c ⊢
      exact h.only x e c
    · rcases old κ' π' t' d c with ⟨rfl, rfl⟩ | e1
      · exact update_self ..
      · rw [update_of_ne fun c' => hv (.inr ⟨κ', π', t', (List.ofFn_injective c' : d = v) ▸ e1⟩)]
        exact h.noted κ' π' t' d e1
    · refine Naming.size_step h.size hm (A := {v}) Set.subsingleton_singleton ?_
      rintro d (⟨y, e, e1, e2⟩ | ⟨κ', π', t', e1⟩)
      · simp only [update_of_ne (n2 _ _)] at e1; exact .inl (.inl ⟨y, e, e1, e2⟩)
      · rcases old κ' π' t' d e1 with ⟨-, rfl⟩ | e2
        exacts [.inr rfl, .inl (.inr ⟨κ', π', t', e2⟩)]
  calc mean (unif Dig) (fun v => F (v, update T (planAt κ π t) (some v)))
      ≤ mean (unif Dig) (fun v => F' (v, update T' (planAt κ π t) (some v)) + ind (v ∈ Used T)) :=
        mean_mono _ fun v _ => by
          by_cases c : v ∈ Used T
          · exact (h1 _).trans ((ind_pos c).symm ▸ le_add_self)
          · exact (hF _ _ (good v c)).trans le_self_add
    _ ≤ _ := by
        rw [mean_add]
        exact add_le_add le_rfl (mean_ind_mem_le _ Naming.unif_dig _ n (le_self_add.trans h.size))
end Freshet.Dealing.Unnumbered
