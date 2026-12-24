import Ogive.Proof.Three.TidyClosed
import Ogive.Proof.Three.Base
/-! # Settled points keep their values -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Three.Front AllLive.Proof
set_option maxRecDepth 8000
variable {Γ : Setting} {α : Type} {v : Way} {a : Rho × Mat} {x₀ : Option Pair} {β β' : Books Γ} {e : Extra Γ} {m : Mode} {A : Mat} {w : Written Γ}

/-- No entry stands at a settled point. -/
def Loose (β : Books Γ) (l : Entries Γ) : Prop := ∀ y ∈ l, ¬ Settled β (.inr (.inl y.1))
/-- The call writes at no settled point. -/
def Safe (β : Books Γ) : Sec Γ → Prop
  | .toss pid _ _ => β.pools pid = none | .opening _ _ d₁ _ => β.live d₁ = none | .write l => Loose β l | _ => True
/-- The values at settled points are those of w. -/
def Stays (β : Books Γ) (w w' : Written Γ) : Prop := ∀ z, Settled β (.inr (.inl z)) → w' z = w z
theorem lv_gather {n : ℕ} {f : Fin n → L Γ (Entries Γ)} (h : ∀ i, Leaves (Loose β) (f i)) : Leaves (Loose β) (gather f) :=
  lv_map _ (lv_mono (lv_each h) fun x hx y hy => by
    obtain ⟨l, hl, k⟩ := List.mem_flatten.1 hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
    exact hx i y k)
theorem lv_writes {l : L Γ (Entries Γ)} (h : Leaves (Loose β) l) : Leaves (Stays β w) (writes m w l) :=
  lv_ite (fun _ _ _ => rfl) fun _ => lv_map _ (lv_mono h fun _ hl _ hz => put_off fun y hy k => hl y hy (k ▸ hz))
theorem stays_sec {c : Sec Γ} (h : Safe β c) : Leaves (fun y => Stays β w y.2) (serveSec m A c w) := by
  cases c with
  | toss pid S J =>
    have no : ¬ (β.pools pid).isSome := by rw [show β.pools pid = none from h]; nofun
    refine leaves_bind' fun _ => lv_map _ (lv_writes (lv_gather fun _ => lv_gather fun _ => lv_ite (fun _ => leaves_ret' fun _ k => nomatch k) fun _ =>
      leaves_bind' fun _ => leaves_bind' fun _ => leaves_bind' fun _ => leaves_ret' fun y hy => ?_))
    rcases List.mem_pair.1 hy with rfl | rfl <;> exact no
  | reveal =>
    refine lv_map _ (lv_writes (lv_gather fun _ => lv_ite (fun _ => leaves_ret' fun _ k => nomatch k) fun _ => leaves_bind' fun _ => leaves_bind' fun _ =>
      leaves_ret' fun y hy => ?_))
    rw [List.mem_singleton.1 hy]; exact id
  | opening pid S d₁ =>
    refine lv_map _ (lv_writes (leaves_bind' fun _ => lv_gather fun _ => leaves_bind' fun _ => leaves_ret' fun y hy => ?_))
    rw [List.mem_singleton.1 hy]; show ¬ (β.live d₁).isSome; rw [show β.live d₁ = none from h]; nofun
  | unmask S lb l =>
    refine leaves_bind' fun _ => lv_map _ (lv_writes (lv_mono (lv_mapM (P := fun _ y => ¬ Settled β (.inr (.inl y.1))) (fun _ => leaves_bind' fun _ => id) l) fun x hx => ?_))
    clear h
    induction hx with
    | nil => nofun
    | cons k _ ih => exact List.forall_mem_cons.2 ⟨k, ih⟩
  | note => exact fun _ _ => rfl
  | write l => exact fun _ hz => put_off fun y hy k => h y hy (k ▸ hz)
  | _ => exact leaves_map' _ fun _ _ _ => rfl
theorem stays_serve {p : C Γ α} (h : Within (Safe β) p) (w) : Leaves (fun y => Stays β w y.2) (p.serve (serveSec m A) w) := by
  induction p generalizing w with
  | ret a => exact fun _ _ => rfl
  | draw q k ih => exact fun b => ih b (h b) w
  | ask c k ih => exact leaves_then (stays_sec h.1) fun y hy => lv_mono (ih y.1 (h.2 y.1) y.2) fun _ k z hz => (k z hz).trans (hy z hz)

/-! ## The vault writes at no settled point -/
theorem safe_run (p : Three.Code Γ α) : Within (Safe β) (run p) := within_via (within_all (U := fun _ => True) p fun _ => trivial) fun _ _ => within_call trivial
theorem safe_open (p : Three.Code Γ α) : Within (Safe β) (open' p) := within_via (within_all (U := fun _ => True) p fun _ => trivial) fun _ _ => within_call trivial
theorem safe_sec {c : Sec Γ} (h : Safe β c) : Within (Safe β) (sec c) := within_call h
section
variable {S : Seats Γ} {pid toss : Hash} {j : ℕ} {g : Fin 3} {s x c}
theorem safe_nonceOf : Within (Safe β) (nonceOf v A S pid toss j g) := within_ite (fun _ => within_map _ (safe_sec trivial)) fun _ => within_map _ (safe_run _)
theorem safe_drawnOf : Within (Safe β) (drawnOf v A S pid toss j g) := within_ite (fun _ => within_map _ (safe_sec trivial)) fun _ => safe_run _
theorem safe_valueOf : Within (Safe β) (valueOf v A S pid toss j g) := within_ite (fun _ => within_map _ safe_nonceOf) fun _ => within_map _ (safe_run _)
theorem safe_countOf : Within (Safe β) (countOf v A s S x c g) :=
  within_ite (fun _ => within_bind safe_nonceOf fun _ => within_bind (safe_sec trivial) fun _ => trivial) fun _ => safe_run _
theorem safe_verdictOf {E : C Γ ℕ} (h : Within (Safe β) E) : Within (Safe β) (verdictOf v A s S x c E) :=
  within_bind (within_each fun _ => safe_countOf) fun _ => within_bind h fun _ => trivial
theorem safe_stagedC {γ : Type} [Zero α] {l : List γ} {f : Fin 64 → γ → C Γ α} (h : ∀ k y, Within (Safe β) (f k y)) : Within (Safe β) (stagedC l f) :=
  within_each fun _ => within_elim trivial fun _ _ => h _ _
end
variable {i : Γ.Party} {pid d₁ : Hash} {b K : ℕ} {P : Pool Γ} {e' : Extra Γ}
theorem safe_verdicts {s t mu} (l k live) : Within (Safe β) (verdicts v A P pid s t d₁ mu l k live) := by
  induction l generalizing k live with
  | nil => trivial
  | cons x l ih =>
    unfold verdicts
    cases live with
    | false => exact within_map _ (ih ..)
    | true =>
      exact within_bind (safe_sec trivial) fun u => within_bind (within_elim trivial fun _ _ => safe_open _) fun p =>
        within_bind (within_elim trivial fun _ _ => within_map _ (safe_verdictOf (safe_sec trivial))) fun _ => within_map _ (ih ..)
theorem safe_complete {cm sum} : Within (Safe β) (complete v A β' P pid b K cm sum) :=
  within_ite (fun _ => within_bind (within_each fun _ => within_ite (fun _ => within_each fun _ => safe_valueOf) fun _ => trivial) fun _ =>
    within_bind (within_each fun _ => within_ite (fun _ => trivial) fun _ => safe_run _) fun _ => within_bind (safe_sec fun y hy => by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy; exact id) fun _ => trivial) fun _ => within_bind (safe_sec trivial) fun _ => trivial
theorem safe_unmasked {sealed z} : Safe β (.write (unmasked β' P d₁ sealed z)) := fun y hy => by
  obtain ⟨q, -, k⟩ := List.mem_flatMap.1 hy
  cases o : β'.gave (P.S q, d₁) with
  | none => rw [o] at k; cases k
  | some u => rw [o] at k; rw [List.mem_singleton.1 k]; exact id
section
variable {r x c pb lb} {noted : Resp → (Fin 3 → Key) → Books Γ}
theorem safe_realHalves : Within (Safe β) (realHalves A P pid r x₀ x c lb) :=
  within_bind (safe_run _) fun _ => within_ite (fun _ => within_bind (safe_run _) fun _ => trivial) fun _ => within_bind (safe_sec trivial) fun _ => trivial
theorem safe_lastRelease {y} : Within (Safe β) (lastRelease v A β' i P pid r x₀ d₁ x c pb lb noted y) :=
  within_bind (safe_run _) fun _ => within_bind (safe_run _) fun _ => within_bind (within_each fun _ => within_ite (fun _ => safe_nonceOf) fun _ => trivial) fun _ =>
    within_bind (within_bind (within_each fun _ => within_ite (fun _ => trivial) fun _ => safe_run _) fun _ =>
      within_ite (fun _ => within_bind (safe_run _) fun _ => trivial) fun _ => within_bind (within_sample _) fun _ => trivial) fun _ =>
    within_bind (safe_run _) fun _ => within_bind (safe_sec safe_unmasked) fun _ => trivial
theorem safe_onLabel {last} : Within (Safe β) (onLabel v A β' i P pid r x₀ d₁ x c pb lb noted last) :=
  within_ite (fun _ => within_bind (within_sample _) fun _ => within_ite (fun _ => safe_lastRelease) fun _ => trivial) fun _ =>
    within_bind (safe_run _) fun _ => within_ite (fun _ => within_bind safe_realHalves fun _ => within_ite
        (fun _ => within_bind (safe_run _) fun _ => within_bind (safe_sec safe_unmasked) fun _ => within_bind (within_pure _) fun _ => within_bind (safe_open _) fun _ => trivial)
        fun _ => within_bind (safe_sec trivial) fun _ => within_bind (safe_open _) fun _ => trivial)
      fun _ => within_ite (fun _ => within_bind (within_sample _) fun _ => trivial)
        fun _ => within_bind safe_realHalves fun _ => within_bind (safe_sec trivial) fun _ => trivial
end
theorem safe_score {r t l rq} : Within (Safe β) (score v A β' e i P r x₀ t d₁ l rq) := by
  refine within_bind (safe_run _) fun _ => within_bind (safe_run _) fun _ => within_bind (safe_open _) fun _ => within_ite (fun _ => within_bind ?_ fun _ => ?_)
    fun _ => within_bind ?_ fun _ => ?_
  any_goals exact within_elim trivial fun _ _ => within_bind (safe_run _) fun _ => within_bind (safe_run _) fun _ => trivial
  · refine within_bind (safe_run _) fun _ => within_ite (fun _ => within_bind (within_pure _) fun _ => ?_) fun _ => within_bind (safe_stagedC fun _ _ => within_map _ safe_countOf) fun _ => ?_
    all_goals
      refine within_bind (within_sample _) fun _ => within_ite (fun _ => within_bind (within_ite (fun _ => within_pure _) fun _ => within_map _ (safe_stagedC fun _ _ =>
        safe_verdictOf (within_ite (fun _ => safe_sec ?_) fun _ => safe_run _))) fun _ => within_bind (safe_run _) fun _ => within_pure _) fun _ => within_pure _
      trivial
  · refine within_bind ?_ fun _ => within_bind (safe_run _) fun _ => within_ite (fun _ => within_bind (safe_run _) fun _ => within_ite
      (fun _ => within_bind (within_sample _) fun _ => within_ite (fun _ => within_bind (safe_run _) fun _ => trivial) fun _ => trivial)
      fun _ => within_bind (safe_run _) fun _ => trivial) fun _ => trivial
    split
    exacts [safe_run _, trivial]
theorem safe_step (t : Tidy v β e) {x : Op Γ} (pre : Pre β e x) : Within (Safe β) (step v a x₀ x β e) := by
  cases x with
  | ora z => exact within_map _ (safe_open _)
  | deal rest => trivial
  | toss pid S J named => exact within_map _ (safe_sec pre.2.1)
  | commit i pid b K =>
    refine within_elim trivial fun P _ => within_ite (fun _ => within_bind (within_sample _) fun _ => ?_) fun _ => within_bind (safe_sec trivial) fun _ => ?_
    all_goals exact within_elim trivial fun _ _ => within_bind (within_each fun _ => within_each fun _ => within_ite (fun _ => safe_drawnOf) fun _ => trivial) fun _ => trivial
  | «open» i pid b K cm sum =>
    exact within_elim trivial fun P _ => within_ite (fun _ => within_bind (within_map _ (within_each fun _ => safe_sec trivial)) fun _ => within_bind (safe_run _) fun _ =>
      within_ite (fun _ => within_bind (safe_sec trivial) fun _ => within_ite (fun _ => within_map _ safe_complete) fun _ => trivial) fun _ => trivial) fun _ => trivial
  | take i pid b K sd =>
    simp only [step]; split
    exacts [within_bind (within_each fun _ => safe_open _) fun _ => within_elim trivial fun _ _ => within_ite (fun _ => trivial) fun _ => trivial, trivial]
  | name r places => exact within_map _ (within_elim trivial fun _ _ => safe_open _)
  | list i r places =>
    simp only [step]; split
    · obtain ⟨P₀, -, sit, S, -⟩ := pre
      refine within_bind (safe_open _) fun (mu, d) => within_ite (fun same => within_ite (fun _ => within_bind (safe_sec (live_none t.lists same sit.1 (S ▸ sit.2))) fun _ => ?_)
        fun _ => within_map _ (safe_run _)) fun _ => trivial
      exact within_ite (fun _ => within_bind (safe_verdicts ..) fun _ => within_map _ (safe_run _)) fun _ => within_map _ (safe_run _)
    · trivial
  | coin i d₁ c =>
    exact within_elim trivial fun _ _ => within_ite (fun _ => within_map _ (safe_run _)) fun _ => within_bind (safe_sec trivial) fun _ => within_ite (fun _ => trivial) fun _ => trivial
  | score i d₁ rq => simp only [step]; split; exacts [safe_score, trivial]
  | release i d₁ n told =>
    simp only [step]; split
    · exact within_bind (safe_run _) fun _ => within_ite (fun _ => within_bind (within_sample _) fun _ => within_elim trivial fun _ _ =>
        within_bind (safe_run _) fun _ => within_map _ safe_lastRelease) fun _ => within_elim trivial fun _ _ => within_bind (safe_run _) fun _ =>
          within_bind (safe_run _) fun _ => within_ite (fun _ => within_map _ safe_onLabel) fun _ => trivial
    · trivial
  | shows i d₁ value =>
    exact within_elim trivial fun _ _ => within_ite (fun _ => trivial) fun _ => within_bind (safe_sec trivial) fun _ => within_ite (fun _ => trivial) fun _ => trivial
end Ogive.Three.Proof
