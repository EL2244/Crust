import SpongeProg.Kit
import Oracle.Env
/-! Tables of independent values: one value anew, two tables mixed, a list of values in front, and a lazy oracle filled from a table. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E MM Classical Orc
open Perm (tables points strings)

section
variable {J A : Type} [DecidableEq J] {d : Dist A} (hd : d.mass = 1) (e₀ : J → A)
include hd
theorem E_one (c : Rat) : d.E (fun _ => c) = c := by rw [E_const, hd, Rat.one_mul]
theorem prodF_anew {u : List J} {p : J} (hp : p ∈ u) (G : (J → A) → Rat) :
    (prodF (fun _ => d) e₀ u).E G = d.E fun y => (prodF (fun _ => d) e₀ u).E fun e => G (setAt e p y) := by
  induction u generalizing G with
  | nil => cases hp
  | cons i u ih =>
    simp only [prodF, E_bind, E_map]
    by_cases c : p = i
    · subst c
      simp only [setAt_setAt, E_one hd]
    · rw [E_congr _ fun x => ih ((List.mem_cons.1 hp).resolve_left c) _, E_comm]
      exact E_congr _ fun y => E_congr _ fun x => E_congr _ fun e => by rw [setAt_comm _ c]
theorem prodF_mix (P : J → Prop) (u : List J) (G : (J → A) → Rat) :
    ((prodF (fun _ => d) e₀ u).E fun a => (prodF (fun _ => d) e₀ u).E fun b => G fun p => if P p then b p else a p) =
      (prodF (fun _ => d) e₀ u).E G := by
  induction u generalizing G with
  | nil => simp only [prodF, E_pure, ite_self]
  | cons i u ih =>
    have k : ∀ (a b : J → A) x y, (fun p => if P p then setAt b i y p else setAt a i x p) =
        setAt (fun p => if P p then b p else a p) i (if P i then y else x) := fun a b x y => funext fun p => by
      by_cases c : p = i
      · subst c; simp only [setAt_self]
      · simp only [setAt_ne _ _ c]
    simp only [prodF, E_bind, E_map, k]
    rw [E_congr _ fun x => (E_comm ..).trans (E_congr _ fun y => ih fun e => G (setAt e i (if P i then y else x)))]
    by_cases c : P i
    · simp only [if_pos c, E_one hd]
    · simp only [if_neg c, E_one hd]
omit hd in
/-- The values ys at the points l, and e elsewhere. -/
def put (l : List J) (ys : List A) (e : J → A) : J → A := fun p => (look (l.zip ys) p).getD (e p)
omit hd in
theorem put_map (l : List J) (v e : J → A) : put l (l.map v) e = fun p => if p ∈ l then v p else e p := funext fun p => by
  have := look_graph l v [] p
  rw [List.append_nil] at this
  rw [put, zip_map_self, this]
  split <;> rfl
theorem prodF_put {u l : List J} (hl : ∀ p ∈ l, p ∈ u) (G : (J → A) → Rat) :
    (prodF (fun _ => d) e₀ u).E G = (iid d l.length).E fun ys => (prodF (fun _ => d) e₀ u).E fun e => G (put l ys e) := by
  induction l generalizing G with
  | nil => simp only [List.length_nil, iid, E_pure]; rfl
  | cons i l ih =>
    rw [prodF_anew hd e₀ (hl i List.mem_cons_self)]
    simp only [List.length_cons, iid, E_bind, E_map]
    refine E_congr _ fun y => (ih (fun p h => hl p (List.mem_cons_of_mem _ h)) _).trans (E_congr _ fun ys => E_congr _ fun e => congrArg G ?_)
    funext p
    by_cases c : p = i
    · subst c; simp only [setAt_self, put, List.zip_cons_cons, look, if_true, Option.getD_some]
    · simp only [setAt_ne _ _ c, put, List.zip_cons_cons, look, if_neg (Ne.symm c)]
/-- The values at distinct points of the table are independent. -/
theorem prodF_read {u l : List J} (hn : l.Nodup) (hl : ∀ p ∈ l, p ∈ u) (G : List A → Rat) :
    ((prodF (fun _ => d) e₀ u).E fun e => G (l.map e)) = (iid d l.length).E G := by
  rw [prodF_put hd e₀ hl]
  refine E_congr_supp fun ys h => Eq.trans (E_congr _ fun e => congrArg G ?_) (E_one (prodF_mass e₀ (fun _ => hd) u) _)
  have a := (look_zip l hn ys (iid_supp h).1 []).1
  rw [List.append_nil] at a
  refine List.ext_getElem (by rw [List.length_map, (iid_supp h).1]) fun n h1 h2 => ?_
  have b := congrArg (·[n]?) a
  rw [List.length_map] at h1
  simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq] at b
  rw [List.getElem_map, put, b]; rfl
end
theorem exists_nodup {J : Type} (P : J → Prop) (u : List J) : ∃ l : List J, l.Nodup ∧ ∀ p, p ∈ l ↔ p ∈ u ∧ P p := by
  induction u with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons i u ih =>
    obtain ⟨l, a, b⟩ := ih
    by_cases c : i ∉ l ∧ P i
    · exact ⟨i :: l, List.nodup_cons.2 ⟨c.1, a⟩, fun p => by rw [List.mem_cons, List.mem_cons, b]; grind⟩
    · exact ⟨l, a, fun p => by rw [List.mem_cons]; grind⟩
/-- The points with P are read from a table that is drawn first. -/
theorem fill_table {J A α : Type} [DecidableEq J] {v : List A} (hv : v ≠ []) (e₀ : J → A) {u : List J} {P : J → Prop} (h : ∀ p, P p → p ∈ u)
    (T : Prog J A α) (g : α → Rat) : (T.run (lazy v) []).E (fun r => g r.1) = (prodF (fun _ => unif v) e₀ u).E fun e =>
      ((tr (fun p => if P p then .inl (e p) else .inr p) T).run (lazy v) []).E fun r => g r.1 := by
  obtain ⟨l, a, b⟩ := exists_nodup P u
  rw [fill_fresh hv l a T [] (fun _ _ => rfl) g, ← prodF_read (mass_unif hv) e₀ a fun p m => ((b p).1 m).1]
  refine E_congr _ fun e => run_tr _ (fun x x' z k k' => ?_) T _ [] (fun p => ?_) g
  · split at k <;> split at k' <;> cases k <;> cases k' <;> rfl
  · rw [zip_map_self, look_graph]
    by_cases c : P p
    · rw [if_pos ((b p).2 ⟨h p c, c⟩), if_pos c]; rfl
    · rw [if_neg fun m => c ((b p).1 m).2, if_neg c]; rfl
theorem tr_tr {X X' X'' A α : Type} (f : X → A ⊕ X') (f' : X' → A ⊕ X'') (T : Prog X A α) :
    tr f' (tr f T) = tr (fun p => (f p).elim .inl f') T := by
  induction T with
  | ret a => rfl
  | coin d k ih => exact congrArg _ (funext ih)
  | ask p k ih =>
    cases e : f p with
    | inl y => rw [tr_inl e, ih, tr_inl (y := y) (by rw [e]; rfl)]
    | inr z =>
      rw [tr_inr e]
      cases e' : f' z with
      | inl y => rw [tr_inl e', ih, tr_inl (y := y) (by rw [e]; exact e')]
      | inr w => rw [tr_inr e', tr_inr (x' := w) (by rw [e]; exact e')]; exact congrArg _ (funext ih)

theorem mem_strings : ∀ {x : Bytes}, IsBytes x → x ∈ strings x.length
  | [], _ => List.mem_singleton.2 rfl
  | b :: x, h => List.mem_flatMap.2 ⟨b, List.mem_range.2 (h b List.mem_cons_self),
      List.mem_map.2 ⟨x, mem_strings fun y m => h y (List.mem_cons_of_mem _ m), rfl⟩⟩
theorem mem_points {p : XQ} (d : p.1 = .shake128 ∨ p.1 = .shake256) (b : IsBytes p.2.1) (l : p.2.1.length < 1800) (i : p.2.2 < 16) : p ∈ points :=
  List.mem_flatMap.2 ⟨p.1, by simpa using d, List.mem_flatMap.2 ⟨_, List.mem_range.2 l, List.mem_flatMap.2 ⟨_, mem_strings b,
    List.mem_map.2 ⟨_, List.mem_range.2 i, rfl⟩⟩⟩⟩
theorem JPt.mem {p : XQ} (h : JPt p) : p ∈ points := mem_points (.inr h.1) h.2.2.1 (by have := h.2.2.2; omega) (by have := h.2.1; omega)
theorem TPt.mem {p : XQ} (h : TPt p) : p ∈ points :=
  mem_points (h.2.imp (·.1) (·.1)) h.1 (by have := h.2; omega) (by have := h.2; omega)
theorem TPt.not_J {p : XQ} (h : TPt p) : ¬ JPt p := fun k => h.2.elim (fun a => nomatch a.1.symm.trans k.1) fun a => by have := k.2.1; omega
theorem y_mass : (unifT Y).mass = 1 := @PF.unifT_mass _ _ ⟨fun _ => 0⟩
theorem tables_eq : tables = prodF (fun _ => unif (univ Y)) (fun _ _ => 0) points := by unfold tables unifT; rfl
end Threshold.Moulin.Ora
