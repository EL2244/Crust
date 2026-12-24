import Frm.ConNetSimLink
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Lss
variable {K X Y V In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (early : Bool) (P : Pol Pt)
  (Z : Shr Pt K) (f : V → Y) (uY : List HY)

noncomputable def lcA : Step (LC Pt In X Y HX HY) (RA Pt In X V ⊕ (Empty ⊕ HX)) (RC Pt In X Y ⊕ (Empty ⊕ HY)) := (lateC S P Z f uY).adv
theorem lc_inl (q) (c) : lcA S P Z f uY c (.inl q) = (lateNet S P Z uY c (q.under f)).map fun r => (.inl r.1, r.2) := rfl
theorem lc_hash (z) (c) : lcA S P Z f uY c (.inr (.inr z)) = (lazy uY c.τ z).map fun r => (.inr (.inr r.1), { c with τ := r.2 }) := rfl
theorem lc_net {α : Type} (q) (k : _ → VP Pt In X V Y HX HY α) (c) (G) : ((Prog.ask (.inl q) k).run (lcA S P Z f uY) c).E G =
    (lateNet S P Z uY c (q.under f)).E fun r => ((k (.inl r.1)).run (lcA S P Z f uY) r.2).E G := by
  rw [E_ask, lc_inl, E_map]
inductive LRel : LR Pt In X Y HX HY → WSt Pt In X V Y × LC Pt In X Y HX HY → Prop
  | mk (F kk key gv ap τ pre st kc a0) (ha : ∀ k, key = some k → a0 = k.1) (hg : key = none → gv = [])
    (fi : FI S early P f F kk pre gv ap) (li : LI P f F kk pre st kc) :
    LRel ⟨F, kk, key, gv, ap, τ⟩ (⟨F, key.map (·.1), gv, pre⟩, ⟨key.map (·.2), a0, gv, ap, st, kc, τ⟩)

theorem setup_run (s : Sess Pt In) (e : Pt → V) (l : List Pt) (x a gv ap st kc τ)
    (h : ∀ j ∈ l, P.cor j = false ∧ j ∈ gv ∧ P.ok s.2.1 ∧ j ∈ s.2.1 ∧ Approved ap j s.2.1 s.2.2) :
    ∃ st', (∀ G, ((setup s e l).run (lcA S P Z f uY) ⟨some x, a, gv, ap, st, kc, τ⟩).E G = G ((), ⟨some x, a, gv, ap, st', kc, τ⟩)) ∧
      ∀ s' j, st' s' j = if s' = s ∧ j ∈ l ∧ (st s' j = .idle ∨ st s' j = .com) then .listed fun j => f (e j) else st s' j := by
  induction l generalizing st with
  | nil => exact ⟨st, fun G => E_ret _ _ _ _, fun _ _ => by simp⟩
  | cons i l ih =>
    have hi := h i List.mem_cons_self
    have ih := fun st => ih st fun j hj => h j (List.mem_cons_of_mem _ hj)
    by_cases c : st s i = .idle ∨ st s i = .com
    · obtain ⟨st', a1, a2⟩ := ih (put st s (put (st s) i (.listed fun j => f (e j))))
      refine ⟨st', fun G => ?_, fun s' j => ?_⟩
      · rw [setup, lc_net, ← a1 G]
        rcases c with c | c
        · simp only [lateNet, RA.under]
          rw [if_pos ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2, c⟩, E_pure, lc_net]
          simp only [lateNet, RA.under, LC.to, put_self, if_true, E_pure, put_twice]
        · simp only [lateNet, RA.under]
          rw [if_neg fun z => by simp [c] at z, E_pure, lc_net]
          simp only [lateNet, RA.under, LC.to, c, if_true, E_pure]
      · rw [a2, put2]
        by_cases z : s' = s ∧ j = i
        · obtain ⟨rfl, rfl⟩ := z; simp [c]
        · rw [if_neg z]; by_cases y : s' = s
          · have : j ≠ i := fun w => z ⟨y, w⟩
            simp [this]
          · simp [y]
    · obtain ⟨st', a1, a2⟩ := ih st
      refine ⟨st', fun G => ?_, fun s' j => ?_⟩
      · rw [setup, lc_net, ← a1 G]
        simp only [lateNet, RA.under]
        rw [if_neg fun z => c (.inl z.2.2.2.2.2), E_pure, lc_net]
        simp only [lateNet, RA.under]
        rw [if_neg fun z => c (.inr z), E_pure]
      · rw [a2]
        by_cases z : s' = s ∧ j = i
        · obtain ⟨rfl, rfl⟩ := z; simp [c]
        · by_cases y : s' = s
          · have : j ≠ i := fun w => z ⟨y, w⟩
            simp [this]
          · simp [y]

variable {S early P f} in
/-- At a response the list is genuine, all honest members are open in cr, and the images add up to the sum in cr. -/
theorem resp_ready {F : Front Pt In Y} {kk pre gv ap st kc} (fi : FI S early P f F kk pre gv ap) (li : LI P f F kk pre st kc) {s i L B}
    (c0 : F.st s i = .shown () L) (c1 : early = true → F.Echoed P s L) (c2 : F.Values s L B) :
    ∃ d, st (sub s L) i = .shown d ∧ (∀ j ∈ hon P s.2.1, (st (sub s L) j).open = true) ∧ kc (sub s L) i = kk s i ∧
      total S P s.2.1 (kc (sub s L)) d = msum K s.2.1 B := by
  have ec : F.Echoed P s L := by
    cases early with
    | true => exact c1 rfl
    | false => exact fi.ech rfl s i L (by rw [c0]; rfl) (by rw [c0]; rfl)
  have gn := fi.echoed ec
  have ac := fi.act s i (by rw [c0]; nofun)
  have all : ∀ j ∈ hon P s.2.1, (st (sub s L) j).open = true ∧ S.φ (kc (sub s L) j) = B j ∧ kc (sub s L) j = kk s j := fun j hj => by
    obtain ⟨L', a, b⟩ := fi.genuine ec hj
    obtain ⟨l, v⟩ := c2 j (hon_mem.1 hj).1
    have o := fi.own s j _ (gn j hj)
    rw [v] at o
    cases z : (F.st s j).opn with
    | false => rw [z] at o; cases o
    | true =>
      rw [z] at o
      have := li.op s j L' a z fun j' hj' => by rw [gn j' hj', List.map_inj_left.1 b j' (hon_mem.1 hj').1]
      rw [sub_congr b] at this
      exact ⟨this.1, by rw [this.2]; exact (Option.some.inj (Prod.mk.inj (Option.some.inj o)).2).symm, this.2⟩
  obtain ⟨d, hd⟩ := li.sh s i L c0 gn
  have hi : i ∈ hon P s.2.1 := hon_mem.2 ⟨ac.2.2.2.1, ac.1⟩
  refine ⟨d, hd, fun j hj => (all j hj).1, (all i hi).2.2, ?_⟩
  rcases li.one s L with a | ⟨d', a, b⟩
  · rw [a i hi] at hd; cases hd
  · have := a i hi
    rw [hd] at this; cases this
    rw [msum_split P, total]
    refine congr (congrArg _ (msum_congr fun j hj => (all j hj).2.1)) (msum_congr fun j hj => ?_)
    obtain ⟨l, v⟩ := c2 j (bad_mem.1 hj).1
    have lb := fi.lab s i L (by rw [c0]; rfl) j (bad_mem.1 hj).1
    rw [v] at lb; cases lb
    rw [(b j hj).1]; exact (Option.some.inj (fi.adv _ _ v (bad_mem.1 hj).2)).symm

theorem act_sim {F kk a x gv ap τ pre st kc} (fi : FI S early P f F kk pre gv ap) (li : LI P f F kk pre st kc) {i : Pt}
    (h1 : P.cor i = false) (h2 : i ∈ gv) (q : NA Pt In Y) (g : NC X Y × LR Pt In X Y HX HY → Rat)
    (g' : (NC X Y × WSt Pt In X V Y) × LC Pt In X Y HX HY → Rat)
    (hf : ∀ o u t c, LRel S early P f u (t, c) → g (o, u) ≤ g' ((o, t), c)) :
    (lateAct S early P Z uY ⟨F, kk, some (a, x), gv, ap, τ⟩ a x i q).E g ≤
      ((simAct S early P ⟨F, some a, gv, pre⟩ i q).run (lcA S P Z f uY) ⟨some x, a, gv, ap, st, kc, τ⟩).E g' := by
  have rel : ∀ o {F kk τ st kc}, FI S early P f F kk pre gv ap → LI P f F kk pre st kc →
      g (o, ⟨F, kk, some (a, x), gv, ap, τ⟩) ≤ g' ((o, ⟨F, some a, gv, pre⟩), ⟨some x, a, gv, ap, st, kc, τ⟩) := fun o _ _ _ _ _ p r =>
    hf _ _ _ _ (.mk _ _ (some (a, x)) _ _ _ _ _ _ a (fun _ e => by cases e; rfl) nofun p r)
  have no := le2 (E_pure (NC.no, _) g) (E_ret (lcA S P Z f uY) _ _ g') (rel .no (τ := τ) fi li)
  cases q with
  | begin s =>
    simp only [lateAct, simAct]
    rw [lc_net]; simp only [lateNet, RA.under, E_pure]
    split
    · next c => exact le2 (E_pure _ _) (E_ret _ _ _ _) (rel _ (fi.begin c.1 ⟨h1, h2, c.2⟩) (li.begin fi c.1))
    · exact no
  | list s L =>
    simp only [lateAct, simAct]
    cases c0 : F.st s i <;> simp only [] <;> try exact no
    split
    · next c => obtain ⟨c, rfl⟩ := c; exact le2 (E_pure _ _) (E_ret _ _ _ _) (rel _ (fi.list c0 c) (li.list c0))
    · exact no
  | opn s =>
    simp only [lateAct, simAct]
    cases c0 : F.st s i <;> simp only [] <;> try exact no
    next u L =>
    split
    · next c =>
      split
      · next gn =>
        obtain ⟨st', a1, a2⟩ := setup_run S P Z f uY (sub s L) (fun j => pre (L j)) (hon P s.2.1) x a gv ap st kc τ fun j hj =>
          fi.act s j fun z => by have := gn j hj; rw [z] at this; cases this
        obtain ⟨li', d, hd⟩ := li.setup (fi.lab s i L (by rw [c0]; rfl)) a2
        have hi : i ∈ hon P s.2.1 := hon_mem.2 ⟨(fi.act s i (by rw [c0]; nofun)).2.2.2.1, h1⟩
        have hl : st' (sub s L) i = .listed d := by
          have p := hd i hi
          have r := li'.back s i L
          rw [c0] at r
          cases z : st' (sub s L) i <;> rw [z] at p r <;> first | (cases p; rfl) | (cases p; done) | exact nomatch r rfl
        rw [E_run_bind, a1, lc_net]
        simp only [lateNet, RA.under, hl]
        rw [if_pos (show ∀ j ∈ hon P (sub s L).2.1, (st' (sub s L) j).list = some d from hd), E_map, E_map]
        refine E_mono _ fun k => le2 rfl (E_ret _ _ _ _) (rel _ (fi.show c0 c k) ?_)
        exact li'.loud (g := .shown () L) (g' := .shown d) (st_to F i s _) (by rw [c0]; rfl) rfl rfl (by simp [Front.show])
          (fun s' j => by rw [put2]; split <;> simp_all) rfl (by rw [hl]; rfl) nofun (fun _ => ⟨d, rfl⟩)
          (by simp only [put_self]) (fun s' j z => by rw [put2, if_neg z]) fun s' j z => (put2 kc _ _ _ _ _).trans (if_neg z)
      · next gn =>
        rw [E_map, E_coin]
        exact E_mono _ fun k => le2 rfl (E_ret _ _ _ _) (rel _ (fi.show c0 c k) (li.fake c0 gn _ k))
    · exact no
  | resp s B =>
    simp only [lateAct, simAct]
    cases c0 : F.st s i <;> simp only [] <;> try exact no
    next u L =>
    split
    · next c =>
      obtain ⟨d, hd, ho, hk, ht⟩ := resp_ready fi li c0 c.1 c.2
      rw [lc_net]
      simp only [lateNet, RA.under, hd]
      rw [if_pos (show ∀ j ∈ hon P (sub s L).2.1, (st (sub s L) j).open = true from ho), E_map, E_map, hk]
      rw [← ht]
      refine (E_mono _ fun r => le2 rfl (E_ret _ _ _ _) (rel _ (fi.done c0) ?_))
      exact li.loud (g := .done L) (g' := .done d) (st_to F i s _) (by rw [c0]; rfl) rfl rfl rfl
        (fun s' j => by rw [put2]; split <;> simp_all) rfl (by rw [hd]; rfl) nofun nofun hk (fun _ _ _ => rfl) fun _ _ _ => rfl
    · exact no

end Frm.Con
