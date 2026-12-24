import Refine.RangeKeys.Proof.SoundOracles
/-! # One step of the run, and one round -/
noncomputable section
namespace Refine.RangeKeys.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Code Bridge Classical Function
open Refine.Nilas (label first)
variable {grp : shape.Group} {L : List (String × Bytes)} {s : State trio} {l : Fin 4}

/-- Requests lead from s to s'. -/
def Leads (grp : shape.Group) (s s' : State trio) : Prop := ∃ xs : List (Fin trio.U × Fin trio.n × Ask), ∀ ys κ l req u,
  Reach ((sends ys κ l req).serve (host T0 a0 k0 grp) s') u → Reach ((sends (xs ++ ys) κ l req).serve (host T0 a0 k0 grp) s) u
theorem Leads.refl (s : State trio) : Leads grp s s := ⟨[], fun _ _ _ _ _ h => h⟩
theorem Leads.trans {s s' s'' : State trio} (h : Leads grp s s') (h' : Leads grp s' s'') : Leads grp s s'' :=
  let ⟨xs, a⟩ := h; let ⟨ys, b⟩ := h'
  ⟨xs ++ ys, fun zs _ _ _ _ c => List.append_assoc xs ys zs ▸ a _ _ _ _ _ (b _ _ _ _ _ c)⟩
theorem Leads.one {c : Ask} {s' r} (h : Reach (host T0 a0 k0 grp (.ask κ0 l c) s) (r, s')) : Leads grp s s' :=
  ⟨[(κ0, l, c)], fun _ _ _ _ _ h' => h.bind h'⟩

/-- All links hold, all calls returned, the hashed strings lie in L, and the session has the name zero or none. -/
structure Base (L : List (String × Bytes)) (s : State trio) : Prop where
  (sound : s.sound) (whole : ¬ s.broke) (good : ∀ l, ProcGood g0 (s.hall.proc κ0 l))
  (fine : ∀ j, (s.notes κ0 j).hashed ⊆ L) (calm : ∀ j, Calm (s.notes κ0 j))
  (named : ∀ x ∈ s.hall.names κ0, x = zeros 64) (tried : s.tried = [])
/-- Strings of L with one digest are equal. -/
def Spread (L : List (String × Bytes)) : Prop := ∀ e ∈ L, ∀ e' ∈ L, dig loud e.1 e.2 = dig loud e'.1 e'.2 → e = e'
def X (s : State trio) (l : Fin 4) : Local := (s.hall.proc κ0 l).read
/-- Only the process and the notes of l change. -/
def Aside (l : Fin 4) (s s' : State trio) : Prop := ∀ j ≠ l, X s' j = X s j ∧ s'.notes κ0 j = s.notes κ0 j

theorem reach_signed {σ : Type} (c : Ask) (r : Told × (Fin 4 → Vals)) (u u₀ : σ) : ∃ r',
    Reach (signed (Y := trio) (fun m => sample (trio.sign (k0 l).2 m)) c r u u₀) (r', u) ∧
      (r.1.bind (·.toOption.bind (toSign c)) = none → r' = r) := by
  unfold signed
  split
  · exact ⟨_, .bind (reach_sample ((PMF.mem_support_pure_iff ..).2 rfl)) (reach_pure _), fun e => by simp_all⟩
  · exact ⟨_, reach_pure _, fun _ => rfl⟩
theorem apart_of (hL : Spread L) {N : Fin 4 → Notes} (h : ∀ j, (N j).hashed ⊆ L) : Apart (Y := trio) N :=
  fun j j' e he e' he' => hL e (h j he) e' (h j' he')
theorem update_all {α : Type} {N : Fin 4 → α} {P : α → Prop} (h : ∀ j, P (N j)) {t : α} (ht : P t) (j) : P (update N l t j) := by
  by_cases c : j = l
  · subst c; rwa [update_self]
  · rw [update_of_ne c]; exact h j
/-- The notes after a step of l. -/
def noteAfter (s : State trio) (l : Fin 4) (x : Local) (c : Ask) (y : Local) (r : Told) : Notes :=
  (s.notes κ0 l).after (Q x.sid) g0 (zeros 64) (zeros 32) (streamsOf T0 a0 κ0 l R0) x c y r
theorem seed0 : List.ofFn R0.1 = zeros 64 := List.ofFn_const 64 0
theorem lasting0 : bytes (arr 32#usize 0).val = zeros 32 := (bytes_arr 32#usize 0).trans (List.ofFn_const 32 0)

/-- A request to the process that enters, if the process is admitted and the links hold. -/
theorem enters (hw : Wide) (hg : GroupIs grp g0) (hL : Spread L) (b : Base L s) (hl : l ≠ 3) {c : Ask} (hc : c.Fits) {x y r}
    (good : ProcGood g0 (s.hall.enter Proc.read .idle .gone κ0 l c)) (hx : (s.hall.enter Proc.read .idle .gone κ0 l c).read = x)
    (e : step (Q x.sid) g0 x (c.call R0 l (k0 l).1) = (y, r)) (ad : s.hall.Admits κ0 c y)
    (gen : Genuine (Q x.sid) g0 (s.notes κ0) l x c) (al : Alone a0 k0 s κ0 l R0 c)
    (fine : (noteAfter s l x c y r).hashed ⊆ L) (calm : Calm (noteAfter s l x c y r)) :
    ∃ p' r' s', Reach (host T0 a0 k0 grp (.ask κ0 l c) s) (r', s') ∧ p'.read = y ∧ ProcGood g0 p' ∧
      s'.hall = s.hall.leave Proc.read .gone κ0 l p' c ∧ s'.notes κ0 = update (s.notes κ0) l (noteAfter s l x c y r) ∧
      s'.sound ∧ (¬ s'.broke ∧ s'.tried = []) ∧ (r.bind (·.toOption.bind (toSign c)) = none → r'.1 = r) := by
  obtain ⟨p', e1, e2, go⟩ := host_step (T := T0) (trio_ok hw) hg (κ := κ0) (l := l) (fun m => hl (Finset.mem_singleton.1 m)) hc R0 good
  simp only [for_Q b.calm, hx, e] at e1 go
  unfold closes at go
  simp only [for_Q b.calm, hx, e1, seed0, lasting0, if_neg (not_not.2 ad)] at go
  obtain ⟨r', a1, a2⟩ := reach_signed (l := l) c _ _ _
  refine ⟨p', r', _, go _ a1, e1, e2, rfl, by simp only [update_self, noteAfter], ⟨b.sound, gen, apart_of hL (update_all (P := fun t : Notes => t.hashed ⊆ L) b.fine fine), al,
    fun _ _ => b.tried ▸ List.not_mem_nil⟩, ⟨b.whole, b.tried⟩, fun z => congrArg Prod.fst (a2 z)⟩
/-- A request other than Hello and Join. -/
theorem advance (hw : Wide) (hg : GroupIs grp g0) (hL : Spread L) (b : Base L s) (hl : l ≠ 3) {c : Ask} (hc : c.Fits) {x y r}
    (h1 : c ≠ .hello) (h2 : ∀ j τ z, c ≠ .join j τ z) (hx : X s l = x)
    (e : step (Q x.sid) g0 x (c.call R0 l (k0 l).1) = (y, r)) (gen : Genuine (Q x.sid) g0 (s.notes κ0) l x c)
    (fine : (noteAfter s l x c y r).hashed ⊆ L) (calm : Calm (noteAfter s l x c y r)) :
    ∃ r' s', Reach (host T0 a0 k0 grp (.ask κ0 l c) s) (r', s') ∧ Base L s' ∧ X s' l = y ∧ s'.notes κ0 l = noteAfter s l x c y r ∧
      Aside l s s' ∧ (r.bind (·.toOption.bind (toSign c)) = none → r'.1 = r) := by
  have en : s.hall.enter Proc.read .idle .gone κ0 l c = s.hall.proc κ0 l := by
    cases c <;> first | rfl | exact absurd rfl h1 | exact absurd rfl (h2 _ _ _)
  have lv : ∀ p, s.hall.leave Proc.read .gone κ0 l p c = s.hall.put κ0 l p := fun p => by
    cases c <;> first | rfl | exact absurd rfl h1 | exact absurd rfl (h2 _ _ _)
  obtain ⟨p', r', s', a1, a2, a3, a4, a5, a6, a7, a8⟩ := enters hw hg hL b hl hc (en ▸ b.good l) (en ▸ hx) e
    (by cases c <;> first | trivial | exact absurd rfl (h2 _ _ _)) gen
    (by cases c <;> first | trivial | exact absurd rfl (h2 _ _ _)) fine calm
  rw [lv] at a4
  have pr : s'.hall.proc κ0 = update (s.hall.proc κ0) l p' := by simp only [a4, Hall.put, update_self]
  refine ⟨r', s', a1, ⟨a6, a7.1, fun j => ?_, a5 ▸ update_all (P := fun t : Notes => t.hashed ⊆ L) b.fine fine, a5 ▸ update_all (P := Calm) b.calm calm, a4 ▸ b.named, a7.2⟩,
    by rw [X, pr, update_self, a2], by rw [a5, update_self], fun j hj => ⟨by rw [X, pr, update_of_ne hj]; rfl,
      by rw [a5, update_of_ne hj]⟩, a8⟩
  rw [pr]
  by_cases c : j = l
  · subst c; rwa [update_self]
  · rw [update_of_ne c]; exact b.good j

/-- Each honest party takes its step in turn, while G holds of the notes of all. -/
theorem round {A B : Fin 4 → Local → Notes → Prop} {G : Fin 4 → Notes → Prop} (hA : ∀ l x t, A l x t → G l t)
    (hB : ∀ l x t, B l x t → G l t) (go : ∀ s l, l ≠ 3 → Base L s → (∀ j ≠ 3, G j (s.notes κ0 j)) → A l (X s l) (s.notes κ0 l) →
      ∃ s', Leads grp s s' ∧ Base L s' ∧ B l (X s' l) (s'.notes κ0 l) ∧ Aside l s s')
    (h : Base L s ∧ ∀ l ≠ 3, A l (X s l) (s.notes κ0 l)) :
    ∃ s', Leads grp s s' ∧ Base L s' ∧ ∀ l ≠ 3, B l (X s' l) (s'.notes κ0 l) := by
  have key : ∀ n ≤ 3, ∃ s', Leads grp s s' ∧ Base L s' ∧ ∀ l : Fin 4, l ≠ 3 →
      if l.val < n then B l (X s' l) (s'.notes κ0 l) else A l (X s' l) (s'.notes κ0 l) := fun n hn => by
    induction n with
    | zero => exact ⟨s, .refl s, h.1, h.2⟩
    | succ n ih =>
      obtain ⟨s₁, a1, a2, a3⟩ := ih (by omega)
      have ne : (⟨n, by omega⟩ : Fin 4) ≠ 3 := fun e => by have := congrArg Fin.val e; simp at this; omega
      obtain ⟨s₂, b1, b2, b3, b4⟩ := go s₁ ⟨n, by omega⟩ ne a2 (fun j hj => by
        have := a3 j hj; split at this; exacts [hB _ _ _ this, hA _ _ _ this]) (by simpa using a3 _ ne)
      refine ⟨s₂, a1.trans b1, b2, fun j hj => ?_⟩
      by_cases c : j = ⟨n, by omega⟩
      · subst c; rwa [if_pos (Nat.lt_succ_self n)]
      · have : j.val ≠ n := fun e => c (Fin.ext e)
        rw [(b4 j c).1, (b4 j c).2]
        simpa only [show j.val < n + 1 ↔ j.val < n by omega] using a3 j hj
  obtain ⟨s', a1, a2, a3⟩ := key 3 le_rfl
  exact ⟨s', a1, a2, fun l hl => by
    have : l.val < 3 := by have := l.isLt; have : l.val ≠ 3 := fun e => hl (Fin.ext e); omega
    simpa [this] using a3 l hl⟩
theorem slice_of (hw : Wide) (x : Bytes) (h : x.length ≤ 2 ^ 62) : ∃ z : Slice U8, bytes z.val = x :=
  ⟨(Refine.Nilas.Witness.vecOf x).deref, by rw [deref_val]; exact Refine.Nilas.Witness.vecOf_bytes (h.trans hw)⟩

end Refine.RangeKeys.Witness
