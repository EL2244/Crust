import Frm.AdStill
namespace Frm.Ad
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Run
variable {Pt Pb In Sl X O HX HY A C : Type}
variable (Γ : Prg Pt Pb In Sl X O HX HY) (ok fit : List Pt → Prop) (x0 : X) (uY : List HY) (S : Src Pt Pb X A C)

abbrev AL (Pt In : Type) := List (Appr Pt In)
abbrev LA := (AL Pt In × List Pt) × (List Pt × (ESt Pt Pb In Sl X O × ZT S HX HY))
abbrev LB := AL Pt In × (ESt Pt Pb In Sl X O × ZT S HX HY)
noncomputable def nA : Step (LA (In := In) (Sl := Sl) (O := O) (HX := HX) (HY := HY) S) (QA Pt In Sl HX A) (AA Pt Pb In O HY C) :=
  wrap noteA (sA Γ ok fit x0 uY S)
noncomputable def nB : Step (LB (In := In) (Sl := Sl) (O := O) (HX := HX) (HY := HY) S) (SH Pt In HX ⊕ IA Pt In Sl HX A)
    (SB Pb HY ⊕ IC Pt Pb In O HY C) := wrap note (sB Γ ok x0 uY S)
theorem E_nA (l s q G) : (nA Γ ok fit x0 uY S (l, s) q).E G = (sA Γ ok fit x0 uY S s q).E fun r => G (r.1, (nxt l q, r.2)) := by
  unfold nA; rw [E_wrap]; simp only [noteA, E_ask, E_ret]
def nx (l : AL Pt In) : SH Pt In HX ⊕ A → AL Pt In | .inl (.approve x) => x :: l | _ => l
theorem E_nB (l s q G) : (nB Γ ok x0 uY S (l, s) q).E G = (sB Γ ok x0 uY S s q).E fun r => G (r.1, (nx l q, r.2)) := by
  unfold nB; rw [E_wrap]; simp only [note, E_ask, E_ret]
  rcases q with (_ | _ | _) | _ <;> rfl
theorem E_pass (l s q k G) : ((pass q k).run (nB Γ ok x0 uY S) (l, s)).E G =
    (sB Γ ok x0 uY S s q).E fun r => G ((lf r.1, k r.1), (nx l q, r.2)) := by simp only [pass, E_ask, E_ret, E_nB]
def wa (e : ESt Pt Pb In Sl X O) (l : AL Pt In) : ESt Pt Pb In Sl X O := { e with appr := l }
def inj (m : In) : List Pt → AL Pt In → AL Pt In | [], l => l | i :: c, l => inj m c ((i, m, none) :: l)
theorem mem_inj {m : In} {x} : ∀ {c : List Pt} {l : AL Pt In}, x ∈ inj m c l ↔ x ∈ l ∨ ∃ i ∈ c, x = (i, m, none)
  | [], l => by simp [inj]
  | i :: c, l => by simp only [inj, mem_inj (c := c), List.mem_cons, exists_eq_or_imp]; grind
theorem E_all (m : In) (e : ESt Pt Pb In Sl X O) (z G) : ∀ (c : List Pt) (l : AL Pt In),
    ((approveAll m c).run (nB Γ ok x0 uY S) (l, (wa e l, z))).E G = G ((), (inj m c l, (wa e (inj m c l), z)))
  | [], l => E_ret _ _ _ _
  | i :: c, l => by
    simp only [approveAll, E_ask, E_nB, sB_hon]
    exact (E_ret _ _ _ _).trans (E_all m e z G c _)
def tOf (e : ESt Pt Pb In Sl X O) (c : List Pt) : TS Pt Pb In := ⟨e.appr, c, fun g => (e.c g).map (·.1), e.held⟩
def Lk (a : LA (In := In) (Sl := Sl) (O := O) (HX := HX) (HY := HY) S)
    (b : TS Pt Pb In × LB (In := In) (Sl := Sl) (O := O) (HX := HX) (HY := HY) S) : Prop :=
  ∃ l c e z l', a = ((l, c), (c, (e, z))) ∧ b = (tOf e c, (l', (wa e l', z))) ∧ (∀ x ∈ e.appr, x.1 ∉ c → x ∈ l') ∧
    ∀ x ∈ l', (Γ.once = true ∧ x.1 ∈ c) ∨ x ∈ l
theorem mem_false {c : List Pt} {i} : mem c i = false ↔ i ∉ c := by simp [mem]
theorem cor_nil (i : Pt) : (pol ok []).cor i = false := (mem_false (c := []) (i := i)).2 List.not_mem_nil
theorem ready_iff (e : ESt Pt Pb In Sl X O) (c a m) : (tOf e c).Ready Γ ok a m ↔ e.Ready Γ (pol ok c) a m := by
  unfold TS.Ready ESt.Ready tOf; simp only [pubs_pc]; rfl
theorem ready_still {e : ESt Pt Pb In Sl X O} {c a m} {l' : AL Pt In} (h1 : ∀ x ∈ e.appr, x.1 ∉ c → x ∈ l')
    (h : e.Ready Γ (pol ok c) a m) : (wa e (inj m (if Γ.once then c else []) l')).Ready Γ (pol ok []) a m := by
  obtain ⟨p, W, a1, a2, ⟨V, o, g⟩, i, _, a4⟩ := h
  have ap : ∀ j, j ∉ c → Approved e.appr j V m → Approved (inj m (if Γ.once then c else []) l') j V m := fun j n x =>
    x.imp (fun y => mem_inj.2 (.inl (h1 _ y n))) fun y => mem_inj.2 (.inl (h1 _ y n))
  refine ⟨p, W, a1, a2, ⟨V, o, ?_⟩, i, cor_nil ok i, a4⟩
  unfold Pol.Gate at g ⊢
  cases ho : Γ.once
  · rw [ho] at g ap; obtain ⟨j, b1, b2, b3⟩ := g
    exact ⟨j, b1, cor_nil ok j, ap j (mem_false.1 b2) b3⟩
  · rw [ho] at g ap
    intro j hj _
    by_cases n : j ∈ c
    · exact .inl (mem_inj.2 (.inr ⟨j, n, rfl⟩))
    · exact ap j n (g j hj (mem_false.2 n))

theorem still_step (a b q) (h : Lk Γ S a b) (f f') (hf : ∀ x t t', Lk Γ S t t' → f (x, t) ≤ f' (x, t')) (h0 : ∀ r, 0 ≤ f' r) :
    (nA Γ ok fit x0 uY S a q).E f ≤ (wrap (still Γ ok fit) (nB Γ ok x0 uY S) b q).E f' := by
  obtain ⟨l, c, e, z, l', rfl, rfl, h1, h2⟩ := h
  rw [E_nA, E_wrap]
  have same : ∀ x z', f (x, ((l, c), (c, (e, z')))) ≤ f' (x, (tOf e c, (l', (wa e l', z')))) := fun x z' =>
    hf _ _ _ ⟨l, c, e, z', l', rfl, rfl, h1, h2⟩
  rcases q with ((x | x | i) | i) | (((_ | ⟨i, g⟩ | ⟨a, m⟩ | ⟨a, m⟩) | q) | u)
  · simp only [still, E_pass, sA_hon, sB_hon, xH, exec, E_run_map, E_hp', E_call]
    exact E_mono _ fun r => same _ _
  · simp only [still, sA_hon, xH, exec, E_ret]
    by_cases n : x.1 ∈ c
    · rw [if_pos (show x.1 ∈ (tOf e c).c from n), E_ret]
      refine hf _ _ _ ⟨l, c, { e with appr := x :: e.appr }, z, l', by simp [nxt, n], rfl, fun y hy ny => ?_, h2⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact absurd n ny
      · exact h1 y hy ny
    · rw [if_neg (show ¬ x.1 ∈ (tOf e c).c from n)]
      simp only [E_pass, sB_hon, xH, exec, E_ret]
      refine hf _ _ _ ⟨x :: l, c, { e with appr := x :: e.appr }, z, x :: l', by simp [nxt, n], rfl, fun y hy ny => ?_, fun y hy => ?_⟩
      · exact (List.mem_cons.1 hy).elim (fun e => e ▸ List.mem_cons_self) fun hy => List.mem_cons_of_mem _ (h1 y hy ny)
      · exact (List.mem_cons.1 hy).elim (fun e => .inr (e ▸ List.mem_cons_self)) fun hy => (h2 y hy).imp id (List.mem_cons_of_mem _)
  · simp only [still, E_pass, sA_hon, sB_hon, xH, exec, E_run_map, E_rd]
    refine E_mono _ fun r => hf _ _ _ ⟨l, c, { e with c := (rd e.c 0 r.1).2 }, _, l', rfl, ?_, h1, h2⟩
    simp only [tOf, pc_rd]; rfl
  · simp only [still, sA_fall]
    by_cases n : fit (i :: c)
    · rw [if_pos n, if_pos (show fit (i :: (tOf e c).c) from n), E_ret]
      exact hf _ _ _ ⟨l, i :: c, e, z, l', rfl, rfl, fun y hy ny => h1 y hy fun n => ny (List.mem_cons_of_mem _ n),
        fun y hy => (h2 y hy).imp (fun k => ⟨k.1, List.mem_cons_of_mem _ k.2⟩) id⟩
    · rw [if_neg n]; exact E_nonneg _ fun _ => h0 _
  · simp only [still, sA_net, xN, exec, E_ret]; exact same _ _
  · simp only [still, E_pass, sA_net, sB_net, xN, exec, E_run_map, E_rd]
    refine E_mono _ fun r => hf _ _ _ ⟨l, c, after e i g r.1, _, l', rfl, ?_, h1, h2⟩
    simp only [tOf, after, pc_rd]; rfl
  · simp only [still, sA_net, xN, exec, ready_iff]
    by_cases rd : e.Ready Γ (pol ok c) a m
    · have rs := ready_still Γ ok h1 rd
      have k1 : ∀ x ∈ e.appr, x.1 ∉ c → x ∈ inj m (if Γ.once then c else []) l' := fun y hy ny => mem_inj.2 (.inl (h1 y hy ny))
      have k2 : ∀ x ∈ inj m (if Γ.once then c else []) l', (Γ.once = true ∧ x.1 ∈ c) ∨ x ∈ l := fun y hy =>
        (mem_inj.1 hy).elim (h2 y) fun ⟨j, hj, ey⟩ => .inl (by
          cases ho : Γ.once <;> rw [ho] at hj
          · cases hj
          · exact ⟨rfl, ey ▸ hj⟩)
      rw [if_pos rd, E_run_bind]
      refine Rat.le_trans ?_ (le_of_eq' (E_all Γ ok x0 uY S m e z _ _ l').symm)
      simp only [E_pass, sB_net, xN, exec]
      by_cases n : e.ph (Γ.name a m) = none
      · rw [if_pos ⟨n, rd⟩, if_pos ⟨n, rs⟩, E_ret, E_ret]
        exact hf _ _ _ ⟨l, c, { e with ph := put e.ph (Γ.name a m) (some (m, [])) }, z, _, rfl, rfl, k1, k2⟩
      · rw [if_neg fun k => n k.1, if_neg fun k => n k.1, E_ret, E_ret]
        exact hf _ _ _ ⟨l, c, e, z, _, rfl, rfl, k1, k2⟩
    · rw [if_neg rd, if_neg fun k => rd k.2, E_ret, E_ret]; exact same _ _
  · simp only [still, E_pass, sA_net, sB_net, xN, exec, wa]
    split
    · simp only [E_run_map, E_hp']
      refine E_mono _ fun r => ?_
      rcases r with ⟨_ | φ, τ⟩
      · exact same _ _
      · exact hf _ _ _ ⟨l, c, _, _, l', rfl, rfl, h1, h2⟩
    · simp only [E_ret]; exact same _ _
  · simp only [still, E_pass, sA_low, sB_low]; exact E_mono _ fun r => same _ _
  · simp only [still, sA_who, E_ret]; exact same _ _

end Frm.Ad
