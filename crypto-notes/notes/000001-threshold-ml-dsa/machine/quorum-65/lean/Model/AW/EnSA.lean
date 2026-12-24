import Model.AW.EnDef
import Model.PW.Text
/-! The values of late jobs, and calls of H at known points. -/
namespace E2E.AW.En.La
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog PF2 PW
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT tab Sig.sumTo phNo HBat.v HBat.z HBat.bit
variable {N : Nat} {E : Env} {k : FKey} {n : Nat} {u : Us N} {lt : Lt N}

theorem high {o o' : Sec} (h : ∀ m, pv ≤ m → o.p m = o'.p m) :
    (∀ G p j x, partAt G o p j x = partAt G o' p j x) ∧ (∀ p j s, keyO o p j s = keyO o' p j s) ∧ ∀ p j l z, TermOk o p j l z ↔ TermOk o' p j l z := by
  have a : ∀ p m, xiAt o p m = xiAt o' p m := fun p m => h _ (by omega)
  have b : ∀ p l m, ownAt o p l m = ownAt o' p l m := fun p l m => h _ (by unfold pv pd; omega)
  have c : ∀ p l m, farAt o p l m = farAt o' p l m := fun p l m => h _ (by unfold pv pd; omega)
  simp only [partAt, rests, curve, keyO, TermOk, a, b, c, implies_true, and_self]
theorem b_low (V : Views) (B : HBat) (t i) {L : List (Nat × FP)} (h : ∀ x ∈ L, x.1 < 200) :
    L.map (bShare (V.out k (onT B t) i)) = L.map (bShare (V.out k B i)) := List.map_congr_left fun x m => by
  unfold bShare
  refine Sig.sumTo_congr fun j hj => ?_
  rw [(out_lo V B t i).1 _ (by have := h x m; unfold side base pv; omega)]
theorem opens_on (V : Views) (B : HBat) (t I cs) : V.opens k (onT B t) I cs = V.opens k B I cs := by
  unfold Views.opens HBat.v; rfl
theorem sides {V : Views} {B : HBat} (h : V.Ok B) (I cs) : ∀ x ∈ V.opens k B I cs, x.1 < 200 := fun x m => by
  obtain ⟨y, q, rfl⟩ := List.mem_map.1 m
  have := Al.side_lt h I cs _ (List.mem_map_of_mem q)
  show y.2.1 < 200; omega
theorem part_len (G : PartySlot) (o o' : Sec) (p p' j j' x x') : (partAt G o p j x).length = (partAt G o' p' j' x').length ∧
    (partAt G o p j x).length = 11 + 10 * (G.peers.length + (G.peers.length - G.f) + (G.peers.length - 2 * G.f)) := by
  have f : ∀ (l : List Id) (g : Id → Nat → FP), (l.flatMap fun a => tab 10 (g a)).length = 10 * l.length := fun l g => PB.Alg.flat_len l 10 g
  simp only [partAt, rests, List.length_append, List.length_cons, f, len_tab, List.length_drop, true_and]
  omega
theorem txt_ok {c : Cx} (ok : c.V.Ok c.B) (f1 : 1 ≤ c.B.f) (y : Data) (σ : Str) (hi : σ.2.2.1 ∈ c.B.H) (x) : (∀ a ∈ c.txt k lt y σ, a < 256) ∧
    (c.txt k lt y σ).length = (textOf σ.2.2.2 (tab 1280 fun _ => 0) (partAt (c.V.partySlot c.B σ.2.2.1) .zero (phNo σ.2.1) 0 0)).length ∧
    ((c.txt k lt y σ).length + 63) / 64 ≤ (usePts σ.2.2.2 x).length ∧ (σ.2.2.2 < 6 → (c.txt k lt y σ).length = 3904) := by
  rw [use_len]
  unfold Cx.txt textOf zShare
  split
  · rw [encResp_len, encResp_len]; exact ⟨encResp_lt _, rfl, by omega, fun _ => rfl⟩
  · next q =>
    refine ⟨fun a m => (List.mem_append.1 m).elim zero_lt (pack_lt _ a), ?_, ?_, fun z => absurd z q⟩
    · rw [List.length_append, List.length_append, pack_len, pack_len, (part_len _ _ .zero _ (phNo σ.2.1) _ 0 _ 0).1]
    · have a := peers_le ok hi
      rw [List.length_append, pack_len, List.length_replicate]
      rw [(part_len _ _ .zero _ 0 _ 0 _ 0).2, show (c.V.partySlot c.B σ.2.2.1).f = c.B.f from rfl]
      omega
theorem tab_take {α : Type} (f : Nat → α) {a b : Nat} (h : a ≤ b) : (tab b f).take a = tab a f := by
  unfold tab; rw [← List.map_take, List.take_range, Nat.min_eq_left h]
theorem ask_known : ∀ (l : List Bytes) (c : List Y) (τ : Tb), c.length = l.length → (∀ e ∈ l.zip c, look τ e.1 = some e.2) →
    ∀ G : List Y × Tb → Rat, ((askAll l).run lz τ).E G = G (c, τ)
  | [], [], τ, _, _, G => by simp only [askAll, run, E_pure]
  | x :: l, y :: c, τ, e, h, G => by
    have a : look τ x = some y := h (x, y) List.mem_cons_self
    simp only [askAll, askH, E_run_bind, E_run_map, run, E_bind, E_pure, lz, lazy, a]
    exact ask_known l c τ (Nat.succ.inj e) (fun z m => h z (List.mem_cons_of_mem _ m)) _
theorem look_in {X Z : Type} [DecidableEq X] {a : Table X Z} {x y} (h : look a x = some y) : (x, y) ∈ a := by
  induction a with
  | nil => cases h
  | cons e a ih =>
    unfold look at h; split at h
    · next q => cases h; rw [← q]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
theorem look_at {a : Tb} (nd : (a.map (·.1)).Nodup) {e} (m : e ∈ a) : look a e.1 = some e.2 := by
  induction a with
  | nil => cases m
  | cons f a ih =>
    have q := List.nodup_cons.1 nd
    unfold look
    rcases List.mem_cons.1 m with rfl | m
    · exact if_pos rfl
    · rw [if_neg fun z : f.1 = e.1 => q.1 (List.mem_map.2 ⟨e, m, z.symm⟩)]; exact ih q.2 m
theorem zip_take {α β : Type} : ∀ (l : List α) (c : List β), (l.take c.length).zip c = l.zip c
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: l, y :: c => by simp only [List.length_cons, List.take_succ_cons, List.zip_cons_cons, zip_take l c]
theorem under_len (t c) : (under' t c).length = c.length := by simp [under']
theorem xor_under {t : Bytes} (h : ∀ x ∈ t, x < 256) (c : List Y) : xorY t (under' t c) = xorY (List.replicate t.length 0) c := by
  rw [under_mask, Su.xor_mask (w := fun a i => t.getD (64 * a + i) 0) (fun _ _ => Su.getD_lt h _) c 0 (List.replicate t.length 0) t (by simp)
    fun a _ i _ => by simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp]
theorem all_le {r ρ} : ∀ (l : List Bytes) {τ s}, Rel E k u lt τ s r ρ → (∀ x ∈ l, Lk x) → ∀ (F : List Y × Tb → Rat)
    (G : (List Y × SE) × StS × Tb → Rat), (∀ a, F a ≤ 1) → (∀ y τ' s', Rel E k u lt τ' s' r ρ → F (y, τ') ≤ G ((y, s'), r, ρ)) →
    ((askAll l).run lz τ).E F ≤ rv E k n u lt (ownAll l s) (r, ρ) G
  | [], τ, s, h, _, F, G, _, e => by simp only [askAll, run, E_pure]; exact e _ _ _ h
  | x :: l, τ, s, h, m, F, G, one, e => by
    simp only [askAll, askH, E_run_bind, E_run_map, run, E_bind, E_pure, ownAll, rv_bind, rv_map]
    exact own_le h (m x List.mem_cons_self) _ _ (fun a => E_le_const _ (by decide) fun _ _ => one _) fun y τ' tb q =>
      all_le l q (fun z w => m z (List.mem_cons_of_mem _ w)) _ _ (fun _ => one _) fun _ _ _ w => e _ _ _ w
theorem key_len (s : SE) (σ : Str) : (s.key lt σ).length = 10 := by unfold SE.key keyO; exact len_tab ..
theorem open_part {y : Data} {j : Nat} (h0 : 0 < j) (h : y.Open (j + 5)) : sOf y.js j / 3 = j := by
  have n1 : (1 : FP) ≠ 0 := by decide
  unfold Data.Open cf pos PW.sgn at h
  rw [if_neg (show ¬ j + 5 < 6 by omega), if_neg (show ¬ j + 5 < 6 by omega), ite_self] at h
  revert h
  cases y.js with
  | none => simp only [sOf]; omega
  | some c => simp only [sOf]; unfold cOf; grind

end E2E.AW.En.La
