import Model.SKC.Defs
import Model.SR.FrB
namespace E2E.SKC
open Lean.Grind MM Fields Classical Skel E2E E2E.RO E2E.SR Skel.Dist Skel.Prog
attribute [local irreducible] unifT

section Gen
variable {σ Q A R B α : Type} [DecidableEq R] (u : List B) (st : Step σ Q A) (f : α × σ × Table R B → Rat)
noncomputable def val (T : Prog (Q ⊕ R) (A ⊕ B) α) (s : σ) (tb : Table R B) : Rat := (T.run (ext u st) (s, tb)).E f
theorem val_ret (a : α) (s : σ) (tb : Table R B) : val u st f (.ret a) s tb = f (a, s, tb) := by simp only [val, run, E_pure]
theorem val_coin {β : Type} (d : Dist β) (k) (s : σ) (tb : Table R B) :
    val u st f (.coin d k) s tb = d.E fun b => val u st f (k b) s tb := by simp only [val, run, E_bind]
theorem val_inl (q : Q) (k) (s : σ) (tb : Table R B) :
    val u st f (.ask (.inl q) k) s tb = (st s q).E fun r => val u st f (k (.inl r.1)) r.2 tb := by
  simp only [val, run, E_bind, ext, E_map]
theorem val_inr (p : R) (k) (s : σ) (tb : Table R B) :
    val u st f (.ask (.inr p) k) s tb = (lazy u tb p).E fun r => val u st f (k (.inr r.1)) s r.2 := by
  simp only [val, run, E_bind, ext, E_map]
variable {u st f} (hf : ∀ a t tb tb', (∀ p z, look tb p = some z → look tb' p = some z) → f (a, t, tb) ≤ f (a, t, tb'))
include hf
theorem val_ext (T : Prog (Q ⊕ R) (A ⊕ B) α) (s : σ) (tb tb' : Table R B) (h : ∀ p, look tb p = look tb' p) :
    val u st f T s tb = val u st f T s tb' := by
  induction T generalizing s tb tb' with
  | ret a => rw [val_ret, val_ret]; exact Rat.le_antisymm (hf _ _ _ _ fun p _ e => h p ▸ e) (hf _ _ _ _ fun p _ e => (h p).symm ▸ e)
  | coin d k ih => rw [val_coin, val_coin]; exact E_congr _ fun b => ih b s tb tb' h
  | ask q k ih =>
    cases q with
    | inl q => rw [val_inl, val_inl]; exact E_congr _ fun r => ih _ _ tb tb' h
    | inr p =>
      rw [val_inr, val_inr]
      cases hx : look tb p with
      | some y => rw [E_lazy_some hx, E_lazy_some (h p ▸ hx)]; exact ih _ s tb tb' h
      | none =>
        rw [E_lazy_none hx, E_lazy_none (h p ▸ hx)]
        exact E_congr _ fun y => ih _ s _ _ fun z => by simp only [look, h z]
theorem ahead (hu : (unif u).mass = 1) (T : Prog (Q ⊕ R) (A ⊕ B) α) (s : σ) (tb : Table R B) (x₀ : R) (h₀ : look tb x₀ = none) :
    val u st f T s tb ≤ (unif u).E fun y => val u st f T s ((x₀, y) :: tb) := by
  induction T generalizing s tb with
  | ret a =>
    simp only [val_ret]
    refine Rat.le_trans (le_of_eq' (PF.E_one hu _).symm) (E_mono _ fun y => hf _ _ _ _ fun p z e => ?_)
    have : ¬ x₀ = p := fun c => by rw [← c, h₀] at e; cases e
    simp only [look, if_neg this]; exact e
  | coin d k ih => simp only [val_coin]; rw [E_comm]; exact E_mono _ fun b => ih b s tb h₀
  | ask q k ih =>
    cases q with
    | inl q => simp only [val_inl]; rw [E_comm]; exact E_mono _ fun r => ih _ _ tb h₀
    | inr x =>
      simp only [val_inr]
      by_cases e : x₀ = x
      · subst e
        rw [E_lazy_none h₀]
        exact E_mono _ fun y => le_of_eq' (by rw [E_lazy_some (y := y) (by simp [look])])
      · have hl : ∀ y, look ((x₀, y) :: tb) x = look tb x := fun y => by simp [look, e]
        cases hx : look tb x with
        | some y =>
          rw [E_lazy_some hx]
          exact Rat.le_trans (ih _ s tb h₀) (E_mono _ fun y₀ => le_of_eq' (by rw [E_lazy_some ((hl y₀).trans hx)]))
        | none =>
          rw [E_lazy_none hx]
          have h1 : ∀ y, look ((x, y) :: tb) x₀ = none := fun y => by
            have : ¬ x = x₀ := fun z => e z.symm
            simp [look, this, h₀]
          refine Rat.le_trans (E_mono _ fun y => ih _ s _ (h1 y)) ?_
          rw [E_comm]
          refine E_mono _ fun y₀ => ?_
          rw [E_lazy_none ((hl y₀).trans hx)]
          refine E_mono _ fun y => le_of_eq' (val_ext hf _ s _ _ fun z => ?_)
          by_cases a : x₀ = z <;> by_cases b : x = z <;> simp [look, a, b]
          exact absurd (a.trans b.symm) e
omit hf in
theorem look_zip (ks : List R) (zs : List B) (tb : Table R B) {p : R} (h : p ∉ ks) : look (ks.zip zs ++ tb) p = look tb p := by
  induction ks generalizing zs with
  | nil => rfl
  | cons k ks ih =>
    cases zs with
    | nil => rfl
    | cons z zs =>
      have : ¬ k = p := fun e => h (e ▸ List.mem_cons_self)
      simp only [List.zip_cons_cons, List.cons_append, look, if_neg this]
      exact ih zs fun m => h (List.mem_cons_of_mem _ m)
theorem ahead_all (hu : (unif u).mass = 1) (T : Prog (Q ⊕ R) (A ⊕ B) α) (s : σ) (tb : Table R B) (ks : List R) (nd : ks.Nodup)
    (h : ∀ k ∈ ks, look tb k = none) :
    val u st f T s tb ≤ (iid (unif u) ks.length).E fun zs => val u st f T s (ks.zip zs ++ tb) := by
  induction ks with
  | nil => simp only [List.length_nil, iid, E_pure, List.zip_nil_left, List.nil_append]; exact Rat.le_refl
  | cons k ks ih =>
    have nk := List.nodup_cons.1 nd
    simp only [List.length_cons, iid, E_bind, E_map, List.zip_cons_cons, List.cons_append]
    rw [E_comm]
    exact Rat.le_trans (ih nk.2 fun x m => h x (List.mem_cons_of_mem _ m)) (E_mono _ fun zs =>
      ahead hf hu T s _ k ((look_zip ks zs tb nk.1).trans (h k List.mem_cons_self)))
end Gen

theorem iid_len {B : Type} {d : Dist B} : ∀ {n : Nat} {l : List B}, (iid d n).Supp l → l.length = n
  | 0, _, h => by rw [supp_pure h]; rfl
  | n + 1, _, h => by
    obtain ⟨_, _, h⟩ := supp_bind h
    obtain ⟨l, hl, rfl⟩ := supp_map h
    rw [List.length_cons, iid_len hl]

def setB (z : Big) (r : Fin 3840 → Fin 256) : Big := (fun n => if h : n.val < 3840 then r ⟨n.val, h⟩ else z.1 n, z.2)
def rowOf (z : Big) : Fin 3840 → Fin 256 := fun n => z.1 ⟨n.val, by omega⟩
def setV (V : VB) (l : Fin 86) (r : Fin 3840 → Fin 256) : VB := fun l' => if l' = l then r else V l'
theorem rowOf_setB (z : Big) (r : Fin 3840 → Fin 256) : rowOf (setB z r) = r := funext fun n => dif_pos n.isLt
theorem setB_back (z : Big) (r : Fin 3840 → Fin 256) : setB (setB z r) (rowOf z) = z := by
  refine Prod.ext (funext fun n => ?_) rfl
  show (if h : n.val < 3840 then rowOf z ⟨n.val, h⟩ else if h : n.val < 3840 then r ⟨n.val, h⟩ else z.1 n) = z.1 n
  by_cases h : n.val < 3840
  · rw [dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h]
theorem byte_setB (z : Big) (r : Fin 3840 → Fin 256) (n : Fin 3840) : (r n).val = (setB z r).byte n := by
  have h : n.val < 2 ^ 25 := by omega
  unfold Big.byte; rw [dif_pos h]
  exact congrArg Fin.val (dif_pos n.isLt : (if h' : n.val < 3840 then r ⟨n.val, h'⟩ else z.1 ⟨n.val, h⟩) = r n).symm
def fillV (V : VB) (ls : List (Fin 86)) (zs : List Big) : List Big := List.zipWith (fun l z => setB z (V l)) ls zs
theorem fillV_set (V : VB) (l : Fin 86) (r) : ∀ (ls : List (Fin 86)) (zs : List Big), l ∉ ls → fillV (setV V l r) ls zs = fillV V ls zs
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: ls, z :: zs, h => by
    have : ¬ a = l := fun e => h (e ▸ List.mem_cons_self)
    have ih := fillV_set V l r ls zs fun m => h (List.mem_cons_of_mem _ m)
    unfold fillV at *
    rw [List.zipWith_cons_cons, List.zipWith_cons_cons, ih]; unfold setV; rw [if_neg this]
instance : Nonempty VB := ⟨fun _ _ => 0⟩
theorem fill_all (ls : List (Fin 86)) (nd : ls.Nodup) (G : List Big → Rat) :
    (iid (unifT Big) ls.length).E G = (unifT VB).E fun V => (iid (unifT Big) ls.length).E fun zs => G (fillV V ls zs) := by
  induction ls generalizing G with
  | nil => simp only [List.length_nil, iid, E_pure]; exact (PF.E_one PF.unifT_mass _).symm
  | cons l ls ih =>
    have nl := List.nodup_cons.1 nd
    simp only [List.length_cons, iid, E_bind, E_map]
    rw [E_congr _ fun z => ih nl.2 fun zs => G (z :: zs), Fr.swap2 (α := Big) (β := VB)
      (fun x => (setB x.1 (x.2 l), setV x.2 l (rowOf x.1))) (fun x => Prod.ext ?_ ?_)
      fun z V => (iid (unifT Big) ls.length).E fun zs => G (z :: fillV V ls zs), E_comm]
    · refine E_congr _ fun V => E_congr _ fun z => E_congr _ fun zs => ?_
      rw [fillV_set V l _ ls zs nl.1]; rfl
    · show setB (setB x.1 (x.2 l)) (setV x.2 l (rowOf x.1) l) = x.1
      unfold setV; rw [if_pos rfl]; exact setB_back _ _
    · funext l'
      show setV (setV x.2 l (rowOf x.1)) l (rowOf (setB x.1 (x.2 l))) l' = x.2 l'
      rw [rowOf_setB]; unfold setV
      by_cases e : l' = l
      · rw [if_pos e, e]
      · rw [if_neg e, if_neg e]
theorem enc_inj {y y' : Y} (h : enc y = enc y') : y = y' := funext fun j => Fin.ext (by
  have := congrFun (congrArg Rid.ns h) ⟨j.val, by omega⟩
  have e : Fin.ofNat 64 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simp only [enc, e] at this; exact this)

def keys (y : Y) (sd : List FP) (ls : List (Fin 86)) : List TP := ls.map fun l => (y, sd, l.val)
theorem look_fill (y : Y) (sd : List FP) (V : VB) (tb : Table TP Big) : ∀ (ls : List (Fin 86)) (zs : List Big), zs.length = ls.length →
    ∀ l ∈ ls, ∃ z, look ((keys y sd ls).zip (fillV V ls zs) ++ tb) (y, sd, l.val) = some (setB z (V l))
  | [], _, _, _, m => nomatch m
  | _ :: _, [], h, _, _ => nomatch h
  | a :: ls, z :: zs, h, l, m => by
    by_cases e : a = l
    · subst e; exact ⟨z, by simp [keys, fillV, look]⟩
    · obtain ⟨w, hw⟩ := look_fill y sd V tb ls zs (by simpa using h) l ((List.mem_cons.1 m).resolve_left fun c => e c.symm)
      have ne : ¬ ((y, sd, a.val) : TP) = (y, sd, l.val) := fun c => e (Fin.ext (by injection c with _ c; injection c))
      refine ⟨w, Eq.trans ?_ hw⟩
      show look (((y, sd, a.val), setB z (V a)) :: _) _ = _
      simp only [look, if_neg ne]; rfl
def big0 : Big := (fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0)
variable {Q A α : Type}
noncomputable def conv : Prog (Q ⊕ TP) (A ⊕ Big) α → Table TP Big → Prog (Q ⊕ TK) (A ⊕ VB) α
  | .ret x, _ => .ret x
  | .coin d k, tb => .coin d fun b => conv (k b) tb
  | .ask q k, tb => match q with
    | .inl q => .ask (.inl q) fun a => match a with | .inl a => conv (k (.inl a)) tb | .inr _ => Prog.fail
    | .inr p => match look tb p with
      | some z => conv (k (.inr z)) tb
      | none => if p.2.2 < 86 then .ask (.inr (enc p.1, p.2.1)) fun a => match a with
          | .inr V => .coin (iid (unifT Big) (List.finRange 86).length) fun zs =>
              let tb' := (keys p.1 p.2.1 (List.finRange 86)).zip (fillV V (List.finRange 86) zs) ++ tb
              conv (k (.inr ((look tb' p).getD big0))) tb'
          | .inl _ => Prog.fail
        else .coin (unifT Big) fun z => conv (k (.inr z)) ((p, z) :: tb)
theorem conv_budget (T : Prog (Q ⊕ TP) (A ⊕ Big) α) (tb : Table TP Big) (n : Nat) (h : Budget isR T n) : Budget isR (conv T tb) n := by
  induction T generalizing tb n with
  | ret x => trivial
  | coin d k ih => exact fun b hb => ih b tb n (h b hb)
  | ask q k ih =>
    cases q with
    | inl q =>
      unfold conv; dsimp only
      refine ⟨Nat.zero_le _, fun a => ?_⟩
      cases a with
      | inl a => exact ih _ tb _ (h.2 _)
      | inr _ => exact fun b _ => b.elim
    | inr p =>
      unfold conv; dsimp only
      split
      · exact (ih _ tb _ (h.2 _)).mono (Nat.sub_le _ _)
      · split
        · refine ⟨h.1, fun a => ?_⟩
          cases a with
          | inl _ => exact fun b _ => b.elim
          | inr V => exact fun zs _ => ih _ _ _ (h.2 _)
        · exact fun z _ => (ih _ _ _ (h.2 _)).mono (Nat.sub_le _ _)

def Both (tb : Table TP Big) (tab : TieTab) : Prop := ∀ y sd,
  (look tab (enc y, sd) = none ∧ ∀ l, l < 86 → look tb (y, sd, l) = none) ∨
  ∃ V, look tab (enc y, sd) = some V ∧ ∀ l : Fin 86, ∃ z, look tb (y, sd, l.val) = some z ∧ ∀ n : Fin 3840, (V l n).val = z.byte n
theorem Both.rows {tb : Table TP Big} {tab : TieTab} (h : Both tb tab) : Rows tb tab := fun y sd all => by
  rcases h y sd with ⟨_, c⟩ | ⟨V, a, b⟩
  · have := all 0 (by omega); rw [c 0 (by omega)] at this; cases this
  · refine ⟨V, a, fun l z e => ?_⟩
    obtain ⟨z', e', c⟩ := b l
    cases e.symm.trans e'; exact c
theorem unif_vb : Dist.unif (univ VB) = unifT VB := by unfold unifT; rfl
theorem unif_bg : Dist.unif (univ Big) = unifT Big := by unfold unifT; rfl
theorem conv_le {σ : Type} (st : Step σ Q A) (f : α × σ × Table TP Big → Rat) (g : α × σ × TieTab → Rat)
    (hf : ∀ a t tb tb', (∀ p z, look tb p = some z → look tb' p = some z) → f (a, t, tb) ≤ f (a, t, tb'))
    (hg : ∀ a t tb tab, Rows tb tab → f (a, t, tb) ≤ g (a, t, tab)) (T : Prog (Q ⊕ TP) (A ⊕ Big) α) (s : σ) (tb : Table TP Big)
    (tab : TieTab) (h : Both tb tab) : val (univ Big) st f T s tb ≤ val (univ VB) st g (conv T tb) s tab := by
  induction T generalizing s tb tab with
  | ret a => rw [val_ret]; exact Rat.le_trans (hg _ _ _ _ h.rows) (le_of_eq' (val_ret ..).symm)
  | coin d k ih =>
    rw [val_coin]; exact Rat.le_trans (E_mono _ fun b => ih b s tb tab h) (le_of_eq' (val_coin ..).symm)
  | ask q k ih =>
    cases q with
    | inl q => unfold conv; dsimp only; rw [val_inl, val_inl]; exact E_mono _ fun r => ih _ r.2 tb tab h
    | inr p =>
      obtain ⟨y, sd, l⟩ := p
      unfold conv; dsimp only
      cases hp : look tb (y, sd, l) with
      | some z => rw [val_inr, E_lazy_some hp]; exact ih _ s tb tab h
      | none =>
        dsimp only
        by_cases c : l < 86
        · rw [if_pos c]
          have fresh := (h y sd).resolve_right fun ⟨_, _, b⟩ => by
            obtain ⟨z, e, _⟩ := b ⟨l, c⟩
            rw [show look tb (y, sd, l) = some z from e] at hp; cases hp
          have nd : (List.finRange 86).Nodup := by decide +kernel
          have := ahead_all (st := st) hf (unif_bg ▸ Fr.mass_big) (.ask (.inr (y, sd, l)) k) s tb (keys y sd (List.finRange 86))
            (List.pairwise_map.2 (nd.imp fun ne e => ne (Fin.ext (by injection e with _ e; injection e)))) fun x m => by
              obtain ⟨a, _, rfl⟩ := List.mem_map.1 m; exact fresh.2 _ a.isLt
          rw [show (keys y sd (List.finRange 86)).length = (List.finRange 86).length from List.length_map _, unif_bg,
            fill_all _ nd] at this
          refine Rat.le_trans this ?_
          rw [val_inr, E_lazy_none fresh.1, unif_vb]
          refine E_mono _ fun V => ?_
          dsimp only
          rw [val_coin]
          refine E_mono_supp fun zs hz => ?_
          have all := look_fill y sd V tb _ zs (iid_len hz)
          obtain ⟨z, e⟩ := all ⟨l, c⟩ (List.mem_finRange _)
          have e : look ((keys y sd (List.finRange 86)).zip (fillV V (List.finRange 86) zs) ++ tb) (y, sd, l) = _ := e
          rw [val_inr, E_lazy_some e, e]
          refine ih _ s _ _ fun y' sd' => ?_
          by_cases q : (y', sd') = (y, sd)
          · cases q
            exact .inr ⟨V, by simp [look], fun a => let ⟨w, hw⟩ := all a (List.mem_finRange _); ⟨_, hw, byte_setB w (V a)⟩⟩
          · have n1 : ¬ ((enc y, sd) : TK) = (enc y', sd') := fun x => q (by
              injection x with x1 x2; rw [enc_inj x1, x2])
            have n2 : ∀ a, look ((keys y sd (List.finRange 86)).zip (fillV V (List.finRange 86) zs) ++ tb) (y', sd', a) =
                look tb (y', sd', a) := fun a => look_zip _ _ _ fun m => by
              obtain ⟨_, _, x⟩ := List.mem_map.1 m
              injection x with x1 x2; injection x2 with x2 _
              exact q (by rw [x1, x2])
            simp only [look, if_neg n1, n2]
            exact h y' sd'
        · rw [if_neg c, val_inr, E_lazy_none hp, unif_bg, val_coin]
          refine E_mono _ fun z => ih _ s _ tab fun y' sd' => ?_
          have n : ∀ a, a < 86 → look (((y, sd, l), z) :: tb) (y', sd', a) = look tb (y', sd', a) := fun a ha => by
            have : ¬ ((y, sd, l) : TP) = (y', sd', a) := fun x => by injection x with _ x; injection x with _ x; omega
            simp only [look, if_neg this]
          rcases h y' sd' with ⟨a, b⟩ | ⟨V, a, b⟩
          · exact .inl ⟨a, fun j hj => (n j hj).trans (b j hj)⟩
          · exact .inr ⟨V, a, fun j => let ⟨w, hw, x⟩ := b j; ⟨w, (n j j.isLt).trans hw, x⟩⟩

theorem hopRows : StmtRows := fun _ _ _ T n h => ⟨conv T [], conv_budget T [] n h, fun _ st s f g hf hg _ =>
  conv_le st f g hf hg T s [] [] fun _ _ => .inl ⟨rfl, fun _ _ => rfl⟩⟩

end E2E.SKC
