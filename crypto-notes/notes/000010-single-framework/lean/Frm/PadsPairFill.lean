import Frm.PadsPairDef
namespace Frm.Sum
open Skel Skel.Dist Comp Classical Frm.Lss

section fill
variable {ι O : Type} {d : Dist O}
theorem E_draw_none {T : ι → Option O} {k} (h : T k = none) (G) : (draw d T k).E G = d.E fun y => G (put T k (some y)) := by
  simp only [draw, h, if_true, E_map]
theorem E_draw_some {T : ι → Option O} {k} (h : T k ≠ none) (G) : (draw d T k).E G = G T := by
  simp only [draw, h, if_false, E_pure]
theorem draw_swap (T : ι → Option O) (k k' : ι) (G) :
    (draw d T k).E (fun T => (draw d T k').E G) = (draw d T k').E fun T => (draw d T k).E G := by
  by_cases e : k = k'
  · rw [e]
  by_cases h : T k = none <;> by_cases h' : T k' = none
  · rw [E_draw_none h, E_draw_none h', E_congr d fun y => E_draw_none ((put_ne _ _ (Ne.symm e)).trans h') G,
      E_congr d fun y => E_draw_none ((put_ne _ _ e).trans h) G, E_comm]
    simp only [put_comm T e]
  · rw [E_draw_none h, E_draw_some h', E_draw_none h]
    exact E_congr d fun y => E_draw_some (by rw [put_ne _ _ (Ne.symm e)]; exact h') G
  · rw [E_draw_some h, E_draw_none h', E_draw_none h']
    exact (E_congr d fun y => E_draw_some (by rw [put_ne _ _ e]; exact h) G).symm
  · rw [E_draw_some h, E_draw_some h', E_draw_some h', E_draw_some h]
theorem fill_perm {l l' : List ι} (p : l.Perm l') : ∀ (T : ι → Option O) G, (fill d l T).E G = (fill d l' T).E G := by
  induction p with
  | nil => intros; rfl
  | cons k _ ih => intro T G; simp only [fill, E_bind, ih]
  | swap k k' l => intro T G; simp only [fill, E_bind]; exact draw_swap T _ _ _
  | trans _ _ a b => intro T G; rw [a, b]
theorem fill_append (l l' : List ι) : ∀ (T : ι → Option O) G,
    (fill d (l ++ l') T).E G = (fill d l T).E fun T => (fill d l' T).E G := by
  induction l with
  | nil => intro T G; simp only [List.nil_append, fill, E_pure]
  | cons k l ih => intro T G; simp only [List.cons_append, fill, E_bind, ih]
theorem fill_put {k : ι} (y z : O) (l : List ι) : ∀ (T : ι → Option O) G,
    (fill d l (put T k (some y))).E G = (fill d l (put T k (some z))).E fun T => G (put T k (some y)) := by
  induction l with
  | nil => intro T G; simp only [fill, E_pure, put_twice]
  | cons a l ih =>
    intro T G
    simp only [fill, E_bind]
    by_cases e : a = k
    · subst e
      rw [E_draw_some (by rw [put_self]; nofun), E_draw_some (by rw [put_self]; nofun), ih]
    · by_cases h : T a = none
      · rw [E_draw_none ((put_ne _ _ e).trans h), E_draw_none ((put_ne _ _ e).trans h)]
        exact E_congr d fun w => by rw [put_comm T (Ne.symm e), put_comm T (Ne.symm e), ih]
      · rw [E_draw_some (by rw [put_ne _ _ e]; exact h), E_draw_some (by rw [put_ne _ _ e]; exact h), ih]
/-- T' extends T by exactly the entries in l. -/
def Filled (l : List ι) (T T' : ι → Option O) : Prop := Ext T T' ∧ (∀ k ∈ l, (T' k).isSome) ∧ ∀ k, k ∉ l → T' k = T k
theorem draw_supp {T T' : ι → Option O} {k} (h : (draw d T k).Supp T') : Filled [k] T T' := by
  unfold draw at h; split at h
  · rename_i e
    obtain ⟨y, -, rfl⟩ := supp_map h
    refine ⟨fun a ha => put_ne _ _ fun x => (by subst x; rw [e] at ha; cases ha), fun a ha => ?_, fun a ha => ?_⟩
    · rw [List.mem_singleton.1 ha, put_self]; rfl
    · exact put_ne _ _ fun x => ha (List.mem_singleton.2 x)
  · rename_i e
    obtain rfl := supp_pure h
    exact ⟨Ext.refl _, fun a ha => by rw [List.mem_singleton.1 ha]; exact Option.isSome_iff_ne_none.2 e, fun _ _ => rfl⟩
theorem fill_supp (l : List ι) : ∀ {T T' : ι → Option O}, (fill d l T).Supp T' → Filled l T T' := by
  induction l with
  | nil => intro T T' h; obtain rfl := supp_pure h; exact ⟨Ext.refl _, nofun, fun _ _ => rfl⟩
  | cons k l ih =>
    intro T T' h
    obtain ⟨U, a, b⟩ := supp_bind h
    have a := draw_supp a; have b := ih b
    refine ⟨a.1.trans b.1, fun x hx => ?_, fun x hx => ?_⟩
    · exact (List.mem_cons.1 hx).elim (fun e => b.1.some (a.2.1 x (List.mem_singleton.2 e))) (b.2.1 x)
    · rw [b.2.2 x fun m => hx (List.mem_cons_of_mem _ m), a.2.2 x fun m => hx (List.mem_singleton.1 m ▸ List.mem_cons_self ..)]
theorem fill_both {p : ι → Prop} (l : List ι) (hl : ∀ k ∈ l, p k) : ∀ {T V : ι → Option O}, (∀ k, p k → T k = V k) →
    ∀ f f' : (ι → Option O) → Rat, (∀ T' V', (∀ k, p k → T' k = V' k) → (∀ k, ¬ p k → T' k = T k) → f T' ≤ f' V') →
      (fill d l T).E f ≤ (fill d l V).E f' := by
  induction l with
  | nil => intro T V h f f' hf; simp only [fill, E_pure]; exact hf _ _ h fun _ _ => rfl
  | cons k l ih =>
    intro T V h f f' hf
    have pk := hl k (List.mem_cons_self ..)
    have ih := @ih fun a m => hl a (List.mem_cons_of_mem _ m)
    simp only [fill, E_bind]
    by_cases e : T k = none
    · rw [E_draw_none e, E_draw_none ((h k pk).symm.trans e)]
      refine E_mono _ fun y => ih (fun a pa => ?_) f f' fun T' V' a b => hf _ _ a fun c n => (b c n).trans ?_
      · unfold put; split
        · rfl
        · exact h a pa
      · exact put_ne _ _ fun x => n (x ▸ pk)
    · rw [E_draw_some e, E_draw_some (h k pk ▸ e)]; exact ih h f f' hf
/-- An entry that is new is a fresh draw, independent of the other entries. -/
theorem fill_fresh {l : List ι} {k : ι} (hk : k ∈ l) {T : ι → Option O} (h : T k = none) (z : O) (G) :
    (fill d l T).E G = (fill d (l.erase k) (put T k (some z))).E fun T => d.E fun y => G (put T k (some y)) := by
  rw [fill_perm (List.perm_cons_erase hk), fill, E_bind, E_draw_none h, E_congr d fun y => fill_put y z _ T G, E_comm]
theorem fill_mass (hd : d.mass = 1) (l : List ι) : ∀ T : ι → Option O, (fill d l T).mass = 1 := by
  induction l with
  | nil => exact fun _ => mass_pure _
  | cons k l ih =>
    refine fun T => mass_bind_supp ?_ fun _ _ => ih _
    unfold draw; split
    · exact (Unif.map_mass _ _).trans hd
    · exact mass_pure _
end fill
end Frm.Sum
