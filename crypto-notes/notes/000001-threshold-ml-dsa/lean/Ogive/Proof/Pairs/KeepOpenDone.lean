import Ogive.Proof.Pairs.KeepOpenLoops
/-! # Open: a completion -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop
open Ogive.Front (Shadow Inner)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} (a : Rho × Mat) (s : Pair) (g : Table slots Γ) (v : Vals slots Γ) (ℓ ℓ' : Trace slots Γ)
  (t t' : Shadow (.pairs slots) Γ) (pid : Hash) (S : Seats slots Γ) (b K : ℕ) (cm : Fin 4 → Hash) (sum : Fin 64 → Γ.ρ.Wrap)
/-- What a completion asks. -/
structure Ripe : Prop where
  (seat : Has ℓ (.seat pid S)) (size : K ≤ 64) (sent : ∀ e, Sent a s v ℓ t pid S (inB Γ e) b K) (own : ∀ e, cm (inB Γ e) = (v (.com pid S (inB Γ e) b K)).1)
  (proper : ∀ e, Proper ℓ g (.com pid S (inB Γ e) b K)) (shut : ∀ e, Shut ℓ (.com pid S (inB Γ e) b K))
  (new : ∀ j < K, ∀ w, ¬ Has ℓ (.summed pid (b + j) w)) (room : t.tosses + K ≤ Γ.Qa) (table : Tabled g ℓ t)
abbrev comsOf : List (Hd slots Γ) := [.com pid S (inB Γ 0) b K, .com pid S (inB Γ 1) b K]
/-- What it gives. -/
structure Ended : Prop where
  (clean : Clean ℓ' g v) (sub : ℓ ⊆ ℓ') (table : t'.table = t.table) (sent : t'.sent = t.sent) (opens : t'.opens = t.opens) (ready : t.ready ⊆ t'.ready)
  (tosses : t'.tosses = t.tosses + K) (unlock : .unlock (comsOf pid S b K) ∈ ℓ')
  (kinds : ∀ x ∈ ℓ', x ∈ ℓ ∨ Silent x ∨ x = .unlock (comsOf pid S b K) ∨ ∃ j < K, ∃ w, x = .mark (.summed pid (b + j) w))
  (summed : ∀ j : Fin 64, j.val < K → Has ℓ' (.summed pid (b + j) (noted a s v t pid S b K cm sum j)))
  (found : (∀ l, ¬ Inner (f := .pairs slots) Hid S l → ∃ pad, Found (S l) pid t b K (cm l) pad) → ∀ j < K, (pid, b + j) ∈ t'.ready)
  (void : ∀ e : Fin 2, (∀ sd x, t.table (.inl (.commit pid b K (S (inA Γ e)) sd)) ≠ some (cm (inA Γ e), x)) → Has ℓ' (.void pid b K (S (inA Γ e)) (cm (inA Γ e))))
variable {a s g v ℓ ℓ' t t' pid S b K cm sum}
theorem complete_tri (c : Clean ℓ g v) (h : Ripe a s g v ℓ t pid S b K cm) :
    Tri (answers a.2 s g v) (Lawful · g) (Clean · g v) (complete a.2 pid S b K cm sum t) ℓ fun r ℓ' => Ended a s g v ℓ ℓ' t r.2 pid S b K cm sum := by
  have seated := c.sound.seated h.seat
  refine tri_codeBind.2 (tri_get.2 (tri_codeBind.2 (tri_check.2 ⟨lawful_of_check h.room, fun c₁ => ?_⟩)))
  have k₁ : Hushed ℓ (.check (t.tosses + K ≤ Γ.Qa) :: ℓ) := Hushed.cons .refl trivial
  refine tri_codeBind.2 (tri_discard.2 ((loop_sent c₁ (k₁.1 h.seat) (fun e => (h.sent e).mono k₁.1 rfl) h.own fun e => (h.proper e).mono k₁.1).mono ?_))
  rintro ⟨_, t₂⟩ ℓ₂ ⟨rfl, c₂, k₂⟩
  replace k₂ : Hushed ℓ ℓ₂ := ⟨List.Subset.trans k₁.1 k₂.1, fun x m => (k₂.2 x m).elim (k₁.2 x) .inr⟩
  refine tri_codeBind.2 (tri_discard.2 ((loop_sums (t₀ := t₂) (cm := cm) (sum := sum) c₂ (k₂.1 h.seat) (h.sent 0).2.2
    fun j l w m => h.new j l w (k₂.old m id)).mono ?_))
  rintro ⟨_, t₃⟩ ℓ₃ u
  have old {x} (m : x ∈ ℓ₃) (n : ¬ Silent x) (n' : ∀ j w, x ≠ .mark (.summed pid j w)) : x ∈ ℓ :=
    k₂.old ((u.kinds x m).elim id fun m => m.elim (fun m => (n m).elim) fun ⟨_, _, _, _, e⟩ => (n' _ _ e).elim) n
  have shut (e) : Shut ℓ₃ (.com pid S (inB Γ e) b K) := ⟨u.sub (k₂.1 (h.shut e).1), fun l m => (h.shut e).2 l (old m id nofun)⟩
  refine tri_codeBind.2 (tri_op.2 ⟨⟨⟨?_, fun x m => ?_⟩, u.clean.guarded.unlock (by simp)⟩, fun c₄ => ?_⟩)
  · simpa using seat_ne (hidden Γ)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> exact ⟨trivial, shut _⟩
  refine tri_codeBind.2 (tri_discard.2 ((loop_notes (S := S) (t₀ := t₂) (cm := cm) c₄ fun i sd m => ?_).mono ?_))
  · rw [h.table, if_pos (old (x := .pub (onH (.commit pid b K i sd))) (by simpa using m) id nofun)]
  rintro ⟨_, t₅⟩ ℓ₅ ⟨rfl, c₅, k₅, o⟩
  have sub₃ : ℓ₃ ⊆ ℓ₅ := List.Subset.trans (List.subset_cons_self _ _) k₅.1
  have key (t₆ : Shadow (.pairs slots) Γ) (e₁ : t₆.table = t₅.table) (e₂ : t₆.sent = t₅.sent) (e₃ : t₆.opens = t₅.opens) (e₄ : t₅.ready ⊆ t₆.ready)
      (e₅ : t₆.tosses = t₅.tosses) (e₆ : (∀ l, ¬ Inner (f := .pairs slots) Hid S l → ∃ pad, Found (S l) pid t₂ b K (cm l) pad) → ∀ j < K, (pid, b + j) ∈ t₆.ready) :
      Ended a s g v ℓ ℓ₅ t₂ t₆ pid S b K cm sum := by
    refine ⟨c₅, List.Subset.trans k₂.1 (List.Subset.trans u.sub sub₃), e₁.trans u.table, e₂.trans u.sent, e₃.trans u.opens, u.ready ▸ e₄, ?_, k₅.1 (.head _), fun x m => ?_,
      fun j l => sub₃ (u.summed j j.isLt l), e₆, fun e => o e (seated_inA seated e)⟩
    · rw [e₅, u.tosses, min_eq_right h.size]
    rcases k₅.2 x m with m | m
    · rcases List.mem_cons.1 m with m | m
      · exact .inr (.inr (.inl m))
      rcases u.kinds x m with m | m | ⟨j, -, l, m⟩
      exacts [(k₂.2 x m).imp_right .inl, .inr (.inl m), .inr (.inr (.inr ⟨j, l, m⟩))]
    · exact .inr (.inl m)
  refine tri_ite.2 ⟨fun _ => tri_modify.2 (key _ rfl rfl rfl (List.subset_append_right _ _) rfl fun _ j l => ?_), fun n => key _ rfl rfl rfl (List.Subset.refl _) rfl
    fun y => (n y).elim⟩
  exact List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_range.2 l, rfl⟩)

theorem Tabled.heard (h : Tabled g ℓ t) {z y} (e : t.table (.inl z) = some y) : Heard ℓ z ∧ y = g (onH z) := by
  rw [h] at e; split_ifs at e with m
  exact ⟨m, (Option.some.inj e).symm⟩
/-- After a completion the block is extractable, or no Take passes on it. -/
theorem Ended.done (hv : Solves g v) (h : Ripe a s g v ℓ t pid S b K cm) (k : Ended a s g v ℓ ℓ' t t' pid S b K cm sum) :
    (∃ sd pad, (∀ e, Heard ℓ' (.commit pid b K (S (inA Γ e)) (sd (inA Γ e)))) ∧ (∀ e, sd (inB Γ e) = v (.tag pid b K (S (inB Γ e)))) ∧
      takenPads g pid S b K cm sd = some pad ∧
      ∀ j : Fin 64, j.val < K → (pid, b + j) ∈ t'.ready ∧ Has ℓ' (.summed pid (b + j) (sumAt (slots := slots) sum pad j))) ∨
    ∃ e, Has ℓ' (.void pid b K (S (inA Γ e)) (cm (inA Γ e))) ∨ ∃ sd, Heard ℓ' (.commit pid b K (S (inA Γ e)) sd) ∧
      (g (onH (.commit pid b K (S (inA Γ e)) sd))).1 = cm (inA Γ e) ∧ padsOf K (g (onH (.commit pid b K (S (inA Γ e)) sd))).2 = none := by
  by_cases all : ∀ l, ¬ Inner (f := .pairs slots) Hid S l → ∃ pad, Found (S l) pid t b K (cm l) pad
  · have onA (e) : ∃ sd, Heard ℓ (.commit pid b K (S (inA Γ e)) sd) ∧ (g (onH (.commit pid b K (S (inA Γ e)) sd))).1 = cm (inA Γ e) ∧
        padsOf K (g (onH (.commit pid b K (S (inA Γ e)) sd))).2 = some (strings pid S t b K cm (inA Γ e)) := by
      have n : ¬ Inner (f := .pairs slots) Hid S (inA Γ e) := fun m => group_inA_ne e (inner_iff.1 m)
      rw [strings, if_neg n, dif_pos (all _ n)]
      obtain ⟨sd, x, e₁, e₂⟩ := (all _ n).choose_spec
      obtain ⟨m, e₃⟩ := h.table.heard e₁
      exact ⟨sd, m, by rw [← e₃], by rw [← e₃]; exact e₂⟩
    have onB (e) : ∃ pad, padsOf K (v (.com pid S (inB Γ e) b K)).2 = some pad ∧ strings pid S t b K cm (inB Γ e) =
        below K fun j => partFrom (slots := slots) a.2 (nonceAt a.2 v pid S (b + j)) (inB Γ e) + pad j := by
      obtain ⟨pad, e₁, e₂⟩ := Option.map_eq_some_iff.1 (strings_B (cm := cm) (h.sent e))
      exact ⟨pad, e₁, e₂.symm⟩
    have one (l : Fin 4) : ∃ sd pad, (g (onH (.commit pid b K (S l) sd))).1 = cm l ∧ padsOf K (g (onH (.commit pid b K (S l) sd))).2 = some pad ∧
        (groupOf l ≠ hidden Γ → Heard ℓ (.commit pid b K (S l) sd) ∧ strings pid S t b K cm l = pad) ∧ (groupOf l = hidden Γ → sd = v (.tag pid b K (S l)) ∧
          strings pid S t b K cm l = below K fun j => partFrom (slots := slots) a.2 (nonceAt a.2 v pid S (b + j)) l + pad j) := by
      rcases place_either (Γ := Γ) l with ⟨e, rfl⟩ | ⟨e, rfl⟩
      · obtain ⟨pad, e₁, e₂⟩ := onB e
        have f : v (.com pid S (inB Γ e) b K) = g (onH (.commit pid b K (S (inB Γ e)) (v (.tag pid b K (S (inB Γ e)))))) := hv _
        exact ⟨_, pad, by rw [← f, h.own], by rw [← f, e₁], fun n => (n (group_inB e)).elim, fun _ => ⟨rfl, e₂⟩⟩
      · obtain ⟨sd, e₁, e₂, e₃⟩ := onA e
        exact ⟨sd, _, e₂, e₃, fun _ => ⟨e₁, rfl⟩, fun n => (group_inA_ne e n).elim⟩
    choose sd pad h₁ h₂ h₃ h₄ using one
    refine .inl ⟨sd, pad, fun e => k.sub (h₃ _ (group_inA_ne e)).1, fun e => (h₄ _ (group_inB e)).1,
      whole_eq_some.2 fun l => (if_pos (h₁ l)).trans (h₂ l), fun j l => ⟨k.found all j l, ?_⟩⟩
    have := sum_parts (slots := slots) a.2 (nonceAt a.2 v pid S (b + j)) (sum j) (str := fun l => strings pid S t b K cm l j) (pad := fun l => pad l j)
      (fun e => by rw [(h₄ _ (group_inB e)).2, below, if_pos l]) fun e => by rw [(h₃ _ (group_inA_ne e)).2]
    rw [sumAt, ← this]; exact k.summed j l
  · push Not at all
    obtain ⟨l, n, none⟩ := all
    rcases place_either (Γ := Γ) l with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact (n (inner_iff.2 (group_inB e))).elim
    refine .inr ⟨e, ?_⟩
    by_cases y : ∀ sd x, t.table (.inl (.commit pid b K (S (inA Γ e)) sd)) ≠ some (cm (inA Γ e), x)
    · exact .inl (k.void e y)
    push Not at y
    obtain ⟨sd, x, e₁⟩ := y
    obtain ⟨m, e₃⟩ := h.table.heard e₁
    exact .inr ⟨sd, k.sub m, by rw [← e₃], by rw [← e₃]; exact Option.eq_none_iff_forall_ne_some.2 fun pad e₂ => none pad ⟨sd, x, e₁, e₂⟩⟩
end Ogive.Pairs.Sym
