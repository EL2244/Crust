import Ogive.Proof.Pairs.MatchBlockCommit
/-! # What a completion changes below the keepers -/
noncomputable section
namespace Ogive.Pairs.Sym.Fit.Block
open Classical Common Common.Hop
open Function hiding eval
open Ogive.Front (Inner)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {α β : Type} {A : Mat} {s : Pair} {c : Cells slots Γ}
  {t t' : Shade slots Γ} {ℓ ℓ' : Trace slots Γ} {T : Written slots Γ} {κ : Named.Deep slots Γ}
theorem discard_bind {M : Type → Type 1} [Monad M] [LawfulMonad M] (x : M α) (f : Unit → M β) : (discard x >>= f) = x >>= fun _ => f () := by
  rw [Functor.discard, LawfulFunctor.map_const]; exact bind_map_left ..
theorem each_group {M : Type → Type 1} [Monad M] [LawfulMonad M] (g : Fin 2) (w : Fin 4 → M Unit) (f : M β) :
    (Common.each 4 (fun l => if groupOf l = g then w l else Pure.pure ()) >>= fun _ => f) = w (seat g 0) >>= fun _ => w (seat g 1) >>= fun _ => f := by
  fin_cases g <;> simp [Common.each, groupOf, seat]
theorem mem_each {n : ℕ} {ans : Answers slots Γ} {f : Fin n → Code slots Γ α} (step : ∀ i t, (eval ans (f i t)).2 = t) (t : Shade slots Γ) (i : Fin n) :
    asked ans (f i t) ⊆ asked ans (Common.each n f t) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [Common.each, asked_codeBind, step 0 t, asked_codePure, List.nil_append]
    cases i using Fin.cases
    exacts [List.subset_append_right _ _, List.Subset.trans (ih (fun i => step i.succ) _) (List.subset_append_left _ _)]
theorem pads_some {K : ℕ} {x : Pads Γ} {p} (h : padsOf K x = some p) {j : Fin 64} (m : j.val < K) : x j = some (p j) := by
  unfold padsOf at h; split_ifs at h with e
  cases h
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (e j m)
  simp only [below, if_pos m, e, Option.getD_some]
theorem part_congr {v v' : Fin 2 → Γ.ρ.Value} {l : Fin 4} (h : v (groupOf l) = v' (groupOf l)) :
    Γ.ρ.part (.pairs slots) v l = Γ.ρ.part (.pairs slots) v' l := by
  fin_cases l <;> simp only [groupOf] at h <;> simp [Row.part, Form.part] <;> congr 2
theorem found_eq (h : Low s c t ℓ T t' κ) {i : Γ.Party} (n : ¬ InB i) (pid a K cm) : Found i pid t' a K cm = Found i pid t a K cm := by
  funext pad; simp only [Found, h.found _ _ _ _ _ n]
theorem strings_eq (h : Low s c t ℓ T t' κ) {S : Seats slots Γ} (e : Seated _ S) (pid a K cm) : strings pid S t' a K cm = strings pid S t a K cm := by
  funext l; unfold strings
  by_cases m : Inner (f := .pairs slots) Hid S l
  · rw [if_pos m, if_pos m, h.sent]
  · rw [if_neg m, if_neg m, found_eq h (i := S l) (fun b => m (inner_iff.2 ((seated_inB e).1 b))) pid a K (cm l)]
theorem opens (h : Low s c t ℓ T t' κ) (X) : Low s c { t with opens := X } ℓ T { t' with opens := X } κ :=
  { h with opens := rfl, tabs := ⟨h.tabs.some, h.tabs.none, h.tabs.kind⟩, spent := fun x a => (h.spent x a).mono (fun _ => id) (fun _ => id) fun _ => id }
theorem ready (h : Low s c t ℓ T t' κ) (X) : Low s c { t with ready := X } ℓ T { t' with ready := X } κ :=
  { h with ready := rfl, tabs := ⟨h.tabs.some, h.tabs.none, h.tabs.kind⟩, spent := fun x a => (h.spent x a).mono (fun _ => id) (fun _ => id) fun _ => id }
/-- Another trace with the same events. -/
theorem retrace (h : Low s c t ℓ T t' κ) (e : ∀ x, .mark x ∈ ℓ ↔ .mark x ∈ ℓ') (m : ∀ x, Spent ℓ t' x → Spent ℓ' t' x) : Low s c t ℓ' T t' κ :=
  { h with
    fails := by simpa only [← e] using h.fails
    staged := by simpa only [Staged, ← e] using h.staged
    placed := by simpa only [← e] using h.placed
    spent := fun x a => m x (h.spent x a) }
theorem setTable (h : Low s c t ℓ T t' κ) {T'} (X) (a : ∀ z, t'.table z ≠ none → X z ≠ none) (b : Tabs c T' { t' with table := X })
    (d : ∀ pid a K i sd, ¬ InB i → X (.inl (.commit pid a K i sd)) = t'.table (.inl (.commit pid a K i sd))) : Low s c t ℓ T' { t' with table := X } κ :=
  { h with
    found := fun pid a K i sd n => (d pid a K i sd n).trans (h.found pid a K i sd n)
    tabs := b, spent := fun x m => (h.spent x m).mono (fun _ => id) a fun _ => id }
/-- A commitment of B is written on both sides. -/
theorem write (h : Low s c t ℓ T t' κ) {pid a K i sd} (b : InB i) (y : Hash × Pads Γ) : Low s c t ℓ (update T (onH (.commit pid a K i sd)) (some y))
    { t' with table := update t'.table (.inl (.commit pid a K i sd)) (some y) } κ := by
  have ne {z} (e : z ≠ .inl (.commit pid a K i sd)) : (Sum.inr z : Ora slots Γ) ≠ onH (.commit pid a K i sd) := fun m => e (Sum.inr.inj m)
  refine setTable h _ (fun z m => ?_) ⟨fun z x m => ?_, fun z m => ?_, fun z m => ?_⟩ fun _ _ _ j _ n => update_of_ne (fun e => n (by cases e; exact b)) ..
  · by_cases e : z = .inl (.commit pid a K i sd)
    · subst e; rw [update_self]; nofun
    · rwa [update_of_ne e]
  · by_cases e : z = .inl (.commit pid a K i sd)
    · subst e; simp only [update_self] at m; cases m; simp only [shown, update_self, Option.getD_some]
    · simp only [update_of_ne e] at m; rw [h.tabs.some z x m, shown, shown, update_of_ne (ne e)]
  · by_cases e : z = .inl (.commit pid a K i sd)
    · subst e; simp only [update_self] at m; cases m
    · simp only [update_of_ne e] at m; rw [update_of_ne (ne e), h.tabs.none z m]
  · rw [update_of_ne fun e => m (by subst e; exact b), h.tabs.kind z m]
theorem setCount (h : Low s c t ℓ T t' κ) (n X) {κ' : Named.Deep slots Γ} (i : ℓ ⊆ ℓ') (a : κ'.1.attempts.length = n)
    (b : ∀ x m, X x = some m → m < n ∧ ∀ x', X x' = some m → x' = x)
    (d : ∀ pid j w, .mark (.summed pid j w) ∈ ℓ' → Staged s c { t with tosses := n, number := X } ℓ' κ'.1 pid j w) (e : κ'.1.placed = κ.1.placed)
    (f : κ'.2.Nodup) (g : ∀ x ∈ κ'.2, Spent ℓ' t' x) : Low s c { t with tosses := n, number := X } ℓ' T { t' with tosses := n, number := X } κ' :=
  { h with
    tosses := rfl, number := rfl, tabs := ⟨h.tabs.some, h.tabs.none, h.tabs.kind⟩, length := a, numbers := b, staged := d, nodup := f
    fails := fun pid j g b e => let ⟨S, m, e⟩ := h.fails pid j g b e; ⟨S, i m, e⟩
    placed := fun mu m => let ⟨a, b, d, e, f, m⟩ := h.placed mu (e ▸ m); ⟨a, b, d, e, f, i m⟩
    spent := fun x m => (g x m).mono (fun _ => id) (fun _ => id) fun _ => id }
/-- An attempt is tossed and completed. -/
theorem toss (h : Low s c t ℓ T t' κ) {pid S j w} (n : Sound (.mark (.summed pid j w) :: ℓ)) (seat : .mark (.seat pid S) ∈ ℓ) (f : c (.fail pid S j) = false) :
    Low s c { t with tosses := t.tosses + 1, number := update t.number (pid, j) (some t.tosses) } (.mark (.summed pid j w) :: ℓ) T
      { t' with tosses := t.tosses + 1, number := update t.number (pid, j) (some t.tosses) }
      ({ κ.1 with attempts := (List.append κ.1.attempts [((), (), .tossed)]).set t.tosses ((), (), .complete (update 0 0 (c (.nonce pid S j))) w) },
        .nonce pid S j :: κ.2) := by
  have i : ℓ ⊆ .mark (.summed pid j w) :: ℓ := List.subset_cons_self _ _
  have o {e} (m : .mark e ∈ .mark (.summed pid j w) :: ℓ) (k : e ≠ .summed pid j w := by nofun) : .mark e ∈ ℓ :=
    (List.mem_cons.1 m).resolve_left fun m => k (Op.mark.inj m)
  have len := h.length
  refine setCount h _ _ i (by simp [len]) (fun x m e => ?_) (fun pid' j' w' m => ?_) rfl
    (List.nodup_cons.2 ⟨fun m => let ⟨_, m⟩ := h.spent _ m; n.1 _ m, h.nodup⟩) fun x m => ?_
  · have old {x m} (e : t.number x = some m) : m ≠ t.tosses := (h.numbers x m e).1.ne
    simp only [update_apply] at e ⊢; split_ifs at e with y
    · cases e; exact ⟨Nat.lt_succ_self _, fun x' e' => by split_ifs at e' with y'; exacts [y'.trans y.symm, (old e' rfl).elim]⟩
    · exact ⟨(h.numbers x m e).1.trans (Nat.lt_succ_self _), fun x' e' => by
        split_ifs at e' with y'; exacts [(old e (Option.some.inj e').symm).elim, (h.numbers x m e).2 x' e']⟩
  · rcases List.mem_cons.1 m with m | m
    · cases m
      refine ⟨S, t.tosses, i seat, f, by simp only [update_self], fun _ => ?_, fun _ _ _ m => (n.1 _ (n.2.summed_of_placed (o m))).elim⟩
      rw [List.getElem?_set_self (by simp [len])]; rfl
    · obtain ⟨S', k, a, b, d, e, g⟩ := h.staged pid' j' w' m
      have lt := (h.numbers _ _ d).1
      have q : ((List.append κ.1.attempts [((), (), .tossed)]).set t.tosses ((), (), .complete (update 0 0 (c (.nonce pid S j))) w))[k]? = κ.1.attempts[k]? := by
        rw [List.getElem?_set_ne lt.ne']; exact List.getElem?_append_left (len ▸ lt)
      have y : (pid', j') ≠ (pid, j) := fun y => by cases y; exact n.1 _ m
      exact ⟨S', k, i a, b, by simp only [update_of_ne y, d], fun m => q.trans (e fun _ _ _ _ m' => m _ _ _ _ (i m')), fun _ _ _ m => q.trans (g _ _ _ (o m))⟩
  · rcases List.mem_cons.1 m with rfl | m
    exacts [⟨w, List.mem_cons_self⟩, (h.spent x m).mono i (fun _ => id) fun _ => id]
end Ogive.Pairs.Sym.Fit.Block
