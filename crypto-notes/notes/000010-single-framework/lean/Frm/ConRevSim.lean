import Frm.ConOffStep
import Frm.ConRevAlg
namespace Frm.Con
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (P : Pol Pt) (Z : Shr Pt K)
  (uY : List HY)

def Drawn (t : RSt Pt In X Y) (x : X) (τ : Table HX HY) (s : Sess Pt In) (k : Pt → X) (w : Y × X × (Pt → X)) : Prop :=
  ∃ k0 h d, w.1 = S.φ k0 ∧ w.2.1 = k0 + smul (S.chal h) x ∧ Parts (hon P s.2.1) (Z.ν s.2.1) k k0 w.2.2 ∧
    look τ (S.enc (S.φ x) (S.φ k0 + msum K (bad P s.2.1) d) s.2.2) = some h ∧ ∀ j ∈ hon P s.2.1, (t.st s j).list = some d
structure J (t : RSt Pt In X Y) (x : X) (τ : Table HX HY) (w : Sess Pt In → Option (Y × X × (Pt → X))) : Prop where
  act : ∀ s i, t.st s i ≠ .idle → P.cor i = false ∧ P.ok s.2.1 ∧ i ∈ s.2.1 ∧ Approved t.appr i s.2.1 s.2.2
  gv : t.x = none → t.given = []
  ses : ∀ s, (t.k s = none ∧ w s = none) ∨ ∃ k v, t.k s = some k ∧ w s = some v ∧ Drawn S P Z t x τ s k v
inductive RevRel : CrSt Pt In X Y HX HY → QSt Pt In X Y × Con.Off.St Pt In X HX HY → Prop
  | mk (n a gv ap k st w x τ) (h : J S P Z ⟨if n = true then some x else none, a, gv, ap, k, st⟩ x τ w) :
    RevRel (⟨if n = true then some x else none, a, gv, ap, k, st⟩, x, τ) (⟨n, a, gv, st, w⟩, x, τ, ap, gv)

variable {S P Z}
theorem mem_hon {W : List Pt} {i : Pt} (h : P.cor i = false) (hi : i ∈ W) : i ∈ hon P W := by simp [hon, h, hi]
theorem J.same {t t' : RSt Pt In X Y} {x τ τ' w} (h : J S P Z t x τ w) (e1 : t'.st = t.st) (e2 : t'.k = t.k)
    (e3 : ∀ a ∈ t.appr, a ∈ t'.appr) (e4 : ∀ z y, look τ z = some y → look τ' z = some y)
    (e5 : t'.x = none → t'.given = [] := by first | exact nofun | simp) : J S P Z t' x τ' w := by
  refine ⟨fun s i c => ?_, e5, fun s => ?_⟩
  · obtain ⟨a, b, c, d⟩ := h.act s i (e1 ▸ c); exact ⟨a, b, c, d.imp (e3 _) (e3 _)⟩
  · rw [e2]
    exact (h.ses s).imp id fun ⟨k, v, a, b, k0, y, d, c1, c2, c3, c4, c5⟩ => ⟨k, v, a, b, k0, y, d, c1, c2, c3, e4 _ _ c4, e1 ▸ c5⟩
theorem J.to {t : RSt Pt In X Y} {x τ w} (h : J S P Z t x τ w) (s : Sess Pt In) (i : Pt) (g : Stage Pt Y)
    (ha : P.cor i = false ∧ P.ok s.2.1 ∧ i ∈ s.2.1 ∧ Approved t.appr i s.2.1 s.2.2)
    (hg : ∀ d, (t.st s i).list = some d → g.list = some d) : J S P Z (t.to s i g) x τ w := by
  have st : ∀ s' j, (t.to s i g).st s' j = if s' = s ∧ j = i then g else t.st s' j := fun s' j => by
    by_cases e : s' = s
    · subst e; by_cases e' : j = i <;> simp [RSt.to, put, e']
    · simp [RSt.to, put, e]
  refine ⟨fun s' j c => ?_, h.gv, fun s' => (h.ses s').imp id fun ⟨k, v, a, b, k0, y, d, c1, c2, c3, c4, c5⟩ =>
    ⟨k, v, a, b, k0, y, d, c1, c2, c3, c4, fun j hj => ?_⟩⟩
  · rw [st] at c; split at c
    · next e => rw [e.1, e.2]; exact ha
    · exact h.act s' j c
  · rw [st]; split
    · next e => exact hg d (e.1 ▸ e.2 ▸ c5 j hj)
    · exact c5 j hj
theorem J.draw {t : RSt Pt In X Y} {x τ w} (h : J S P Z t x τ w) (s : Sess Pt In) {k v} (hd : Drawn S P Z t x τ s k v) :
    J S P Z { t with k := put t.k s (some k) } x τ (put w s (some v)) := by
  refine ⟨h.act, h.gv, fun s' => ?_⟩
  by_cases e : s' = s
  · subst e; exact .inr ⟨k, v, put_self _ _ _, put_self _ _ _, hd⟩
  · simp only [put_ne _ _ e]; exact h.ses s'

variable (S P)
noncomputable def oadv : Step (Con.Off.St Pt In X HX HY) (OA Pt In Y HX) (OC Pt In X Y HY) := (offs S P uY).adv
theorem ask_appr {α : Type} (k) (o : Con.Off.St Pt In X HX HY) (G : α × _ → Rat) :
    ((Prog.ask .appr k).run (oadv S P uY) o).E G = ((k (.appr o.2.2.1)).run (oadv S P uY) o).E G :=
  (E_ask _ _ _ _ _).trans (E_pure _ _)
theorem ask_pub {α : Type} (k) (o : Con.Off.St Pt In X HX HY) (G : α × _ → Rat) :
    ((Prog.ask .pub k).run (oadv S P uY) o).E G = ((k (.pub (S.φ o.1))).run (oadv S P uY) o).E G :=
  (E_ask _ _ _ _ _).trans (E_pure _ _)
theorem ask_give {α : Type} (i k) (o : Con.Off.St Pt In X HX HY) (G : α × _ → Rat) :
    ((Prog.ask (.give i) k).run (oadv S P uY) o).E G = ((k .unit).run (oadv S P uY) (o.1, o.2.1, o.2.2.1, i :: o.2.2.2)).E G :=
  (E_ask _ _ _ _ _).trans (E_pure _ _)
theorem ask_hash {α : Type} (z k) (o : Con.Off.St Pt In X HX HY) (G : α × _ → Rat) :
    ((Prog.ask (.hash z) k).run (oadv S P uY) o).E G =
      (lazy uY o.2.1 z).E fun r => ((k (.y r.1)).run (oadv S P uY) (o.1, r.2, o.2.2)).E G := by
  refine (E_ask _ _ _ _ _).trans ?_
  simp only [oadv, offs, E_map]
theorem ask_sign {α : Type} (m d k) (o : Con.Off.St Pt In X HX HY) (h : P.Signed true o.2.2.1 m) (G : α × _ → Rat) :
    ((Prog.ask (.sign m d) k).run (oadv S P uY) o).E G = (unif S.uX).E fun k0 =>
      (lazy uY o.2.1 (S.enc (S.φ o.1) (S.φ k0 + d) m)).E fun r =>
        ((k (.sig (S.φ k0) (k0 + smul (S.chal r.1) o.1))).run (oadv S P uY) (o.1, r.2, o.2.2)).E G := by
  refine (E_ask _ _ _ _ _).trans ?_
  simp only [oadv, offs, if_pos h, E_bind, E_map]

variable {S P}
theorem sim_net (hs : ∀ (t : X) (G : X → Rat), (unif S.uX).E (fun z => G (z + t)) = (unif S.uX).E G) (hZ : Z.Ok X P)
    {u : CrSt Pt In X Y HX HY} {v} (h : RevRel S P Z u v) (q : RA Pt In X Y) (f : RC Pt In X Y × _ → Rat) (f' : RC Pt In X Y × _ → Rat)
    (hf : ∀ a t t', RevRel S P Z t t' → f (a, t) ≤ f' (a, t')) :
    (stp S P Z uY false u q).E f ≤ ((simNet S P Z v.1 q).run (oadv S P uY) v.2).E fun r => f' (r.1.1, (r.1.2, r.2)) := by
  obtain ⟨n, a, gv, ap, k, st, w, x, τ, h⟩ := h
  have keep := fun c => hf c _ _ (.mk n a gv ap k st w x τ h)
  cases n with
  | false =>
    cases q <;> simp only [stp, simNet, Bool.false_eq_true, if_false, false_and, E_pure] at keep ⊢
    case appr => rw [ask_appr]; dsimp only; rw [E_ret]; exact keep _
    case name a' => rw [E_ret]; exact hf _ _ _ (.mk true a' gv ap k st w x τ (h.same rfl rfl (fun _ c => c) (fun _ _ c => c) nofun))
    case reveal i s => cases st s i <;> simp only [] <;> rw [E_ret] <;> exact keep _
    case resp i s => cases st s i <;> cases w s <;> simp only [] <;> rw [E_ret] <;> exact keep _
    all_goals (rw [E_ret]; exact keep _)
  | true =>
    have mv : ∀ c s i g, (P.cor i = false ∧ P.ok s.2.1 ∧ i ∈ s.2.1 ∧ Approved ap i s.2.1 s.2.2) →
        (∀ d, (st s i).list = some d → g.list = some d) → f (c, (RSt.to ⟨some x, a, gv, ap, k, st⟩ s i g, x, τ)) ≤
          f' (c, (QSt.to ⟨true, a, gv, st, w⟩ s i g, x, τ, ap, gv)) :=
      fun c s i g ha hg => hf c _ _ (.mk true a gv ap k _ w x τ (h.to s i g ha hg))
    cases q <;> simp only [stp, simNet, if_true, true_and, E_pure] at keep ⊢
    case appr => rw [ask_appr]; dsimp only; rw [E_ret]; exact keep _
    case pub => rw [ask_pub]; dsimp only; rw [E_ret]; exact keep _
    case name a' => rw [E_ret]; exact keep _
    case give i => rw [ask_give, E_ret]; exact hf _ _ _ (.mk true a (i :: gv) ap k st w x τ (h.same rfl rfl (fun _ c => c) (fun _ _ c => c) nofun))
    case begin i s =>
      rw [ask_appr]; simp only []
      by_cases c : P.cor i = false ∧ i ∈ gv ∧ P.ok s.2.1 ∧ i ∈ s.2.1 ∧ Approved ap i s.2.1 s.2.2 ∧ st s i = .idle
      · rw [if_pos c, if_pos c, if_neg (by simp), E_pure, E_ret]
        exact mv _ s i _ ⟨c.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1⟩ fun d e => by rw [c.2.2.2.2.2] at e; cases e
      · rw [if_neg c, if_neg c, E_pure, E_ret]; exact keep _
    case list i s d =>
      by_cases c : st s i = .com
      · rw [if_pos c, if_pos c, E_pure, E_ret]
        exact mv _ s i _ (h.act s i (by simp [c])) fun d e => by rw [c] at e; cases e
      · rw [if_neg c, if_neg c, E_pure, E_ret]; exact keep _
    case reveal i s =>
      cases hst : st s i
      case listed d =>
        have ha := h.act s i (by simp [hst])
        have hi := mem_hon ha.1 ha.2.2.1
        have h1 := (hZ _ ha.2.1).2 (List.ne_nil_of_mem hi)
        by_cases c : ∀ j ∈ hon P s.2.1, (st s j).list = some d
        · rcases h.ses s with ⟨e1, e2⟩ | ⟨kk, v, e1, e2, k0, y, d', c1, c2, c3, c4, c5⟩
          · simp only [] at e1
            simp only [e1, e2, if_pos c, E_bind, E_map]
            rw [ask_sign S P uY _ _ _ _ ⟨s.2.1, ha.2.1, by
              simp only [Pol.Gate, if_true]
              exact fun j hj hc => (h.act s j fun z => by have := c j (mem_hon hc hj); simp only [] at z; rw [z] at this; cases this).2.2.2⟩]
            refine Rat.le_trans (coins_parts hs (H := hon P s.2.1) (ν := Z.ν s.2.1) ((hZ _ ha.2.1).1.filter _) (List.ne_nil_of_mem hi) h1 _ (fun k0 u =>
              (lazy uY τ (S.enc (S.φ x) (S.φ k0 + msum K (bad P s.2.1) d) s.2.2)).E fun r => f' (.img (S.φ (u i) + smul (Z.ν s.2.1 i) (S.φ k0)),
                (QSt.to ⟨true, a, gv, st, put w s (some (S.φ k0, k0 + smul (S.chal r.1) x, u))⟩ s i (.shown d), x, r.2, ap, gv)))
              fun kk k0 u hp => ?_) (E_mono _ fun k0 => ?_)
            · rw [total, hp.total S h1]
              refine E_mono_supp fun r hr => ?_
              rw [hp.1 i hi, S.lin]
              have j1 := (h.same (t' := ⟨some x, a, gv, ap, k, st⟩) rfl rfl (fun _ c => c) (lazy_keep hr).2 nofun).draw s
                (k := kk) (v := (S.φ k0, k0 + smul (S.chal r.1) x, u)) ⟨k0, r.1, d, rfl, rfl, hp, (lazy_keep hr).1, c⟩
              exact hf _ _ _ (.mk true a gv ap _ _ _ x r.2 (j1.to s i (.shown d) ha fun d' e => by simp only [hst] at e; exact e))
            · rw [E_comm]
              refine le_of_eq' (E_congr _ fun r => ?_)
              simp only []
              rw [E_coin]; exact E_congr _ fun u => by rw [E_ret]
          · simp only [] at e1
            simp only [e1, e2, if_pos c, E_pure]
            rw [E_ret, c3.1 i hi, S.lin, c1]
            exact mv _ s i _ ha fun d' e => by rw [hst] at e; exact e
        · cases k s <;> simp only [if_neg c, E_pure] <;> rw [E_ret] <;> exact keep _
      all_goals (cases k s <;> simp only [E_pure] <;> rw [E_ret] <;> exact keep _)
    case resp i s =>
      cases hst : st s i
      case shown d =>
        have ha := h.act s i (by simp [hst])
        have hi := mem_hon ha.1 ha.2.2.1
        rcases h.ses s with ⟨e1, e2⟩ | ⟨kk, v, e1, e2, k0, y, d', c1, c2, c3, c4, c5⟩
        · simp only [] at e1
          simp only [e1, e2, E_pure]; rw [E_ret]; exact keep _
        · simp only [] at e1 c5
          obtain rfl : d = d' := by have := c5 i hi; rw [hst] at this; exact Option.some.inj this
          simp only [e1, e2]
          by_cases c : ∀ j ∈ hon P s.2.1, (st s j).open = true
          · rw [if_pos c, if_pos c, ask_pub]
            simp only []
            rw [ask_hash, E_map, total, c3.total S ((hZ _ ha.2.1).2 (List.ne_nil_of_mem hi)), c1, E_lazy_some c4, E_lazy_some c4]
            simp only []
            rw [E_ret, c3.1 i hi, c2, Shr.ν, resp_eq]
            exact mv _ s i _ ha fun d' e => by rw [hst] at e; exact e
          · rw [if_neg c, if_neg c, E_pure, E_ret]; exact keep _
      all_goals (cases k s <;> cases w s <;> simp only [E_pure] <;> rw [E_ret] <;> exact keep _)

end Frm.Con
