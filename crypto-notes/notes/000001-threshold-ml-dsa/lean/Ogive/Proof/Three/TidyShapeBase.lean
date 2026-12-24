import Ogive.Proof.Three.TidyShape
import AllLive.Proof.Tools.Leaves
import Common.Tools.Encoding
/-! # What all results of small pieces of code meet -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Three.Front AllLive.Proof

section
variable {Q Q' α β ι : Type} {R : Q → Type} {R' : Q' → Type} {P P' : α → Prop} {p q : Prog Q R α}
theorem lv_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem lv_mono (h : Leaves P p) (m : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact m a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem lv_and (h : Leaves P p) (h' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)
theorem lv_all (h : ∀ a, P a) (p : Prog Q R α) : Leaves P p := lv_mono (lv_true p) fun a _ => h a
theorem lv_via (h : Leaves P p) (r : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind' (p := r x) fun y => ih y (h y)
theorem lv_serve {σ : Type} (h : Leaves P p) (r : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Leaves (fun y => P y.1) (p.serve r s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact leaves_bind' (p := r x s) fun y => ih y.1 (h y.1) y.2
theorem lv_map {P : β → Prop} (f : α → β) (h : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) := leaves_then h fun _ h => h
theorem lv_ite {c : Prop} [Decidable c] (h : c → Leaves P p) (h' : ¬ c → Leaves P q) : Leaves P (if c then p else q) := by
  split_ifs with k
  exacts [h k, h' k]
theorem lv_elim {o : Option β} {f : β → Prog Q R α} (h : o = none → Leaves P p) (h' : ∀ b, o = some b → Leaves P (f b)) : Leaves P (o.elim p f) := by
  cases o
  exacts [h rfl, h' _ rfl]
theorem lv_each {n : ℕ} {f : Fin n → Prog Q R α} {P : Fin n → α → Prop} (h : ∀ i, Leaves (P i) (f i)) : Leaves (fun x => ∀ i, P i (x i)) (each n f) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    exact leaves_then (h 0) fun a ha => leaves_then (ih (P := fun i => P i.succ) fun i => h i.succ) fun x hx i => Fin.cases ha hx i
theorem lv_mapM {f : ι → Prog Q R α} {P : ι → α → Prop} (h : ∀ i, Leaves (P i) (f i)) (l : List ι) : Leaves (List.Forall₂ P l) (l.mapM f) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons i l ih => rw [List.mapM_cons]; exact leaves_then (h i) fun a ha => leaves_then ih fun x hx => List.Forall₂.cons ha hx
end
variable {Γ : Setting} {α γ : Type}

theorem below_below [Zero α] {m : ℕ} (n : ℕ) (x : Fin m → α) : below n (below n x) = below n x := by
  funext t; by_cases h : t.val < n <;> simp [below, h]
theorem eq_below [Zero α] {m n : ℕ} {x : Fin m → α} : x = below n x ↔ ∀ t : Fin m, n ≤ t.val → x t = 0 := by
  refine ⟨fun h t k => by rw [h]; exact if_neg (by omega), fun h => funext fun t => ?_⟩
  by_cases k : t.val < n
  exacts [(if_pos k).symm, (h t (by omega)).trans (if_neg k).symm]
theorem lv_staged' {Q : Type} {R : Q → Type} [Zero α] (l : List γ) (x : Fin 64 → γ → Prog Q R α) :
    Leaves (fun y => y = below l.length y) (each 64 fun k => l[k.val]?.elim (pure 0) (x k)) :=
  lv_mono (lv_each (P := fun k y => l.length ≤ k.val → y = 0) fun k => lv_elim (fun _ _ => rfl) fun b hb => lv_all (fun _ h => by
    rw [List.getElem?_eq_none h] at hb; cases hb) _) fun _ h => eq_below.2 h
theorem lv_staged [Zero α] (l : List γ) (x : Fin 64 → γ → Three.Code Γ α) : Leaves (fun y => y = below l.length y) (staged l x) := lv_staged' l x
theorem lv_stagedC [Zero α] (l : List γ) (x : Fin 64 → γ → C Γ α) : Leaves (fun y => y = below l.length y) (stagedC l x) := lv_staged' l x
theorem zero_below [Zero α] {m : ℕ} (n : ℕ) : (0 : Fin m → α) = below n 0 := eq_below.2 fun _ _ => rfl
theorem lv_pick {Y : Type} (A t d₁) (l : Listed Y) (coin : Fin 3 → Key) (m : ℕ) :
    Leaves (fun o => ∀ y ∈ o, l.places[m]? = some y.1) (pick (f := .three) (Γ := Γ) A t d₁ l coin m).run := by
  unfold pick
  cases h : l.places[m]? with
  | none => exact fun _ h => nomatch h
  | some x =>
    refine leaves_bind' (p := H (.shift coin d₁ m)) fun
      | none => fun _ h => nomatch h
      | some y => leaves_bind' (p := Γ.ρ.steer .three fips A t l.mu x.w y) fun
        | none => fun _ h => nomatch h
        | some z => fun _ h => by cases h; rfl
theorem picked_of {l : List Attempt} {n start : ℕ} {x : List (Option (ℕ × Attempt × Pick))}
    (h : List.Forall₂ (fun m o => ∀ y ∈ o, y.1 = m ∧ l[m]? = some y.2.1) (List.range' start n) x) : Picked l start n x.reduceOption := by
  induction n generalizing start x with
  | zero => cases h; exact ⟨List.Pairwise.nil, fun _ h => nomatch h⟩
  | succ n ih =>
    rw [List.range'_succ] at h
    obtain _ | ⟨ho, hx⟩ := h
    rename_i o x
    obtain ⟨p, r⟩ := ih hx
    cases o with
    | none => exact ⟨by simpa using p, fun z hz => by obtain ⟨a, b, c⟩ := r z (by simpa using hz); exact ⟨by omega, by omega, c⟩⟩
    | some y =>
      obtain ⟨e, k⟩ := ho y rfl
      rw [List.reduceOption_cons_of_some]
      refine ⟨List.pairwise_cons.2 ⟨fun m hm => ?_, p⟩, fun z hz => ?_⟩
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hm
        have := (r z hz).1; show y.1 < z.1; omega
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨by omega, by omega, e ▸ k⟩
        · obtain ⟨a, b, c⟩ := r z hz; exact ⟨by omega, by omega, c⟩
theorem lv_picks {Y : Type} (A t d₁) (l : Listed Y) (coin : Fin 3 → Key) (start n : ℕ) :
    Leaves (Picked l.places start n) (picks (f := .three) (Γ := Γ) A t d₁ l coin start n) :=
  lv_map _ (lv_mono (lv_mapM (fun m => lv_map _ (lv_mono (lv_pick A t d₁ l coin m) fun o h y hy => by
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy; exact ⟨rfl, h z hz⟩)) _) fun _ h => picked_of h)
theorem lv_naming (pk : PK) (r : Ask .three Γ) (places) : Leaves (fun y => y.1.length = 64) (naming pk r places) := by
  refine leaves_then (P := fun mu : Bytes => mu.length = 64) ?_ fun mu h => leaves_bind' fun _ => leaves_ret' h
  exact leaves_bind' fun _ => leaves_bind' fun _ => leaves_ret' (length_take64 _)
theorem lv_begin (β : Books Γ) (i d₁) (rq : Request Γ) : Leaves (fun y => Begun β i d₁ y.1 y.2.1 y.2.2.1 rq) (begin d₁ (β.stages (i, d₁)).getLast? rq) := by
  cases rq with
  | first n kit c => exact leaves_map' _ fun _ => ⟨rfl, rfl⟩
  | later n kit told => intro y hy; rw [Option.mem_def.1 hy]; exact ⟨rfl, rfl, rfl⟩
  | release n told => intro y hy; rw [Option.mem_def.1 hy]; exact ⟨rfl, rfl, rfl⟩
theorem lv_toldOf (P : Pool Γ) (pid st told claimed n) : Leaves (fun c => c.1 = update st.o (P.p + 1) told) (toldOf P pid st told claimed n) :=
  leaves_bind' fun _ => rfl
theorem lv_verdicts (v A) (P : Pool Γ) (pid s t d₁ mu) (l : List Attempt) (k live) :
    Leaves (fun y => y.length = l.length ∧ Chain live y) (verdicts v A P pid s t d₁ mu l k live) := by
  induction l generalizing k live with
  | nil => exact ⟨rfl, trivial⟩
  | cons x l ih =>
    unfold verdicts
    cases live with
    | false => exact lv_map _ (lv_mono (ih _ _) fun y h => ⟨congrArg (· + 1) h.1, rfl, nofun, h.2⟩)
    | true =>
      have k (b : Bool) : Leaves (fun y => y.length = (x :: l).length ∧ Chain true y)
          (((true, b) :: ·) <$> verdicts v A P pid s t d₁ mu l (k + 1) (true && !b)) :=
        lv_map _ (lv_mono (ih _ _) fun y h => ⟨congrArg (· + 1) h.1, rfl, fun _ => rfl, h.2⟩)
      exact leaves_bind' fun u => leaves_bind' fun p => leaves_bind' k
theorem lv_complete (v A) (β : Books Γ) (P pid a K cm sum) : Leaves (fun w => w = below K w) (complete v A β P pid a K cm sum) :=
  lv_ite (fun _ => leaves_bind' fun _ => leaves_bind' fun _ => leaves_bind' fun _ => (below_below _ _).symm)
    fun _ => leaves_bind' fun _ => (below_below _ _).symm
end Ogive.Three.Proof
