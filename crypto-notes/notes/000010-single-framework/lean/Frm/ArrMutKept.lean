import Frm.ArrMutPads
import Frm.ArrMutLate
import Frm.DlArr
namespace Frm.Arr.Mut
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
variable {Pt In Sl X O Z : Type}

/-- Late signer sets, and quorums of two, at degree 0 with one corrupt party. -/
abbrev lateFew : Arr := ⟨⟨false, false, false, true, true, false⟩, .late, .tags, 2, 2, 0, 1, 0, 2, false⟩
abbrev quorumFew : Arr := ⟨⟨false, false, false, true, true, false⟩, .quorum 2, .quorumTags, 2, 2, 0, 1, 0, 2, false⟩

/-- Conditional release among three parties at degree 0, one corrupt. -/
def gateFew : Arr := ⟨⟨true, false, true, false, true, false⟩, .gated, .covers, 3, 3, 0, 1, 0, 3, false⟩

/-- **The source vault with records that the adversary creates**: the call inl g creates record g, and a guess creates record 0. -/
noncomputable def kept (Pt : Type) (d : Dist Z) (val : Z → Nat → X) : Src Pt Unit X (Nat ⊕ Z) Unit where
  σ := (Z × Option Z) × List Nat
  init := d.map fun x => ((x, none), [])
  hon s q := .pure (if q.2 ∈ s.2 then rd val s.1 q.2 else none, s)
  adv s a := .pure ((), match a with | .inl g => (s.1, g :: s.2) | .inr v => ((s.1.1, s.1.2.or (some v)), 0 :: s.2))
variable (d : Dist Z) (val : Z → Nat → X)
theorem kept_adv {s a r} (h : ((kept Pt d val).adv s a).Supp r) : r.2.1.1 = s.1.1 ∧ r.2.2 = a.elim id (fun _ => 0) :: s.2 := by
  rw [supp_pure h]; cases a <;> exact ⟨rfl, rfl⟩
noncomputable def keptBorn : Dl.Born (kept Pt d val).init (kept Pt d val).hon (kept Pt d val).adv where
  entry s g := some ((), val s.1.1 g)
  val s g := some (val s.1.1 g)
  Live s g := g ∈ s.2
  born a _ := some (a.elim id fun _ => 0)
  Ok _ := True
  ok0 _ _ := trivial
  okS _ _ _ _ _ := trivial
  start s g h := by obtain ⟨_, _, rfl⟩ := supp_map h; exact List.not_mem_nil
  read s i g _ := ⟨_, rfl, fun z e => by
    split at e
    · next m => unfold rd at e; split at e <;> cases e; exact ⟨rfl, m⟩
    · cases e⟩
  keep s a r g z h e := by rw [(kept_adv d val h).1]; exact e
  live s a r g h m := by rw [(kept_adv d val h).2] at m; exact (List.mem_cons.1 m).elim (fun e => .inr (congrArg some e.symm)) .inl
  link s g z e := by cases e; rfl
  stay s a r g x h e := by rw [(kept_adv d val h).1]; exact e
  fixed _ _ _ _ _ _ := rfl
/-- The simulator step records the created records, and lets parties load only these. -/
noncomputable def keepStep (l : List Nat) : IA Pt In Sl Empty (Nat ⊕ Z) →
    Prog (IA Pt In Sl Empty Z) (IC Pt Unit In O Empty Unit) (IC Pt Unit In O Empty Unit × List Nat)
  | .inl (.hold i g) => if g ∈ l then .ask (.inl (.hold i g)) fun b => .ret (b, l) else .ret (.inl (.pub none), l)
  | .inl q => .ask (.inl q) fun b => .ret (b, l)
  | .inr (.inl (.inl g)) => .ret (.inr (.inl ()), g :: l)
  | .inr (.inl (.inr v)) => .ask (.inr (.inl v)) fun b => .ret (b, 0 :: l)
  | .inr (.inr x) => x.elim
noncomputable def keeper (Pt In Sl O Z : Type) : Simu (IA Pt In Sl Empty (Nat ⊕ Z)) (IC Pt Unit In O Empty Unit) (IA Pt In Sl Empty Z)
    (IC Pt Unit In O Empty Unit) := ⟨List Nat, [], keepStep⟩
section
variable {d val} {Γ : Prg Pt Unit In Sl X O Empty Empty} {P : Pol Pt} {x0 : X} (e : ESt Pt Unit In Sl X O)
/-- The calls of the ideal adversary other than hold do not read the source. -/
theorem no_read (q : EA Pt In Sl) (n : ∀ i g, q ≠ .hold i g) : ∃ U : Prog Empty Empty (EC Pt Unit In O × ESt Pt Unit In Sl X O),
    ∀ {A C : Type} (S : Src Pt Unit X A C) s τ F, (Sum.idl S [] Γ P x0 (e, s, τ) (.inl q)).E F =
      (U.run (@lazy _ _ (fun a b => propDecidable (a = b)) []) τ).E fun r => F (.inl r.1.1, (r.1.2, s, r.2)) := by
  rcases q with _ | ⟨i, g⟩ | ⟨a, m⟩ | ⟨a, m⟩
  · exact ⟨.ret (.appr e.appr, e), fun S s τ F => by simp only [E_ret, Sum.idl_net, Sum.exN, exec]⟩
  · exact absurd rfl (n i g)
  · by_cases c : e.ph (Γ.name a m) = none ∧ e.Ready Γ P a m
    · exact ⟨.ret (.bit true, _), fun S s τ F => by simp only [Sum.idl_net, Sum.exN, exec, if_pos c, E_ret]; rfl⟩
    · exact ⟨.ret (.bit false, e), fun S s τ F => by simp only [Sum.idl_net, Sum.exN, exec, if_neg c, E_ret]⟩
  · cases x : e.ph (Γ.name a m) with
    | none => exact ⟨.ret (.val none, e), fun S s τ F => by simp only [Sum.idl_net, Sum.exN, exec, x, E_ret]⟩
    | some y => cases z : pubs e.c (Γ.G a) with
      | none => exact ⟨.ret (.val none, e), fun S s τ F => by simp only [Sum.idl_net, Sum.exN, exec, x, z, E_ret]⟩
      | some p => exact ⟨(Γ.next a p y.1 y.2).prog.map fun o => match o with
          | some φ => (.val (some (φ (e.c.val x0))), { e with ph := put e.ph (Γ.name a m) (some (y.1, y.2 ++ [φ (e.c.val x0)])) })
          | none => (.val none, e), fun S s τ F => by simp only [Sum.idl_net, Sum.exN, exec, x, z, E_run_map, Sum.E_lowR]; rfl⟩
variable (s : Z × Option Z) (l : List Nat) (τ : Table Empty Empty) (h : s.2 ≠ none → 0 ∈ l)
include h
theorem kept_hon (q) (f : _ × Sum.ES Pt Unit In Sl X O Empty Empty (kept Pt d val).σ → Rat)
    (f' : _ × Sum.ES Pt Unit In Sl X O Empty Empty (vault Pt d val).σ → Rat) (hf : ∀ a e, f (a, (e, (s, l), τ)) ≤ f' (a, (e, s, τ))) :
    (Sum.idH (kept Pt d val) [] Γ P x0 (e, (s, l), τ) q).E f ≤ (Sum.idH (vault Pt d val) [] Γ P x0 (e, s, τ) q).E f' := by
  cases q with
  | hash x => exact x.elim
  | approve a => exact le2 (Sum.idH_appr (kept Pt d val) [] e a _ f) (Sum.idH_appr (vault Pt d val) [] e a _ f') (hf _ _)
  | key i =>
    have : (if 0 ∈ l then rd val s 0 else none) = rd val s 0 := by
      split
      · rfl
      · next n => exact (if_pos ⟨rfl, fun e => n (h (by rw [e]; nofun))⟩).symm
    refine le2 ((Sum.idH_key (kept Pt d val) [] e (s, l) τ i f).trans (E_pure _ _))
      ((Sum.idH_key (vault Pt d val) [] e s τ i f').trans (E_pure _ _)) ?_
    simp only [this]; exact hf _ _
theorem kept_net (q) (f : _ × Sum.ES Pt Unit In Sl X O Empty Empty (kept Pt d val).σ → Rat)
    (f' : (_ × List Nat) × Sum.ES Pt Unit In Sl X O Empty Empty (vault Pt d val).σ → Rat)
    (hf : ∀ a e (s : Z × Option Z) l τ, (s.2 ≠ none → 0 ∈ l) → f (a, (e, (s, l), τ)) ≤ f' ((a, l), (e, s, τ))) :
    (Sum.idl (kept Pt d val) [] Γ P x0 (e, (s, l), τ) q).E f ≤ ((keepStep l q).run (Sum.idl (vault Pt d val) [] Γ P x0) (e, s, τ)).E f' := by
  rcases q with q | (g | v) | x
  · by_cases n : ∀ i g, q ≠ .hold i g
    · obtain ⟨U, k⟩ := no_read (Γ := Γ) (P := P) (x0 := x0) e q n
      rw [show keepStep l (.inl q) = .ask (.inl q) fun b => .ret (b, l) by cases q <;> first | rfl | exact absurd rfl (n _ _)]
      exact le2 (k (kept Pt d val) (s, l) τ f) ((E_ask _ _ _ _ _).trans (k (vault Pt d val) s τ _))
        (E_mono _ fun r => le2 rfl (E_ret _ _ _ _) (hf _ _ _ _ _ h))
    · obtain ⟨i, g, rfl⟩ : ∃ i g, q = .hold i g := by simpa using n
      refine le2 ((Sum.idl_hold (kept Pt d val) [] e (s, l) τ i g f).trans (E_pure _ _)) rfl ?_
      simp only [keepStep]
      split
      · exact le2 rfl ((E_ask _ _ _ _ _).trans ((Sum.idl_hold (vault Pt d val) [] e s τ i g _).trans ((E_pure _ _).trans
          (E_ret _ _ _ _)))) (hf _ _ _ _ _ h)
      · exact le2 rfl (E_ret _ _ _ _) (hf _ _ _ _ _ h)
  · exact le2 ((Sum.idl_low (kept Pt d val) [] e _ _ f).trans ((E_map _ _ _).trans (E_pure _ _))) (E_ret _ _ _ _)
      (hf _ _ _ _ _ fun n => List.mem_cons_of_mem _ (h n))
  · refine le2 ((Sum.idl_low (kept Pt d val) [] e _ _ f).trans ((E_map _ _ _).trans (E_pure _ _)))
      ((E_ask _ _ _ _ _).trans ((Sum.idl_low (vault Pt d val) [] e _ _ _).trans ((E_map _ _ _).trans (E_pure _ _)))) ?_
    exact le2 rfl (E_ret _ _ _ _) (hf _ _ _ _ _ fun _ => List.mem_cons_self)
  · exact x.elim
end
theorem kept_ideal (Γ : Prg Pt Unit In Sl X O Empty Empty) (P : Pol Pt) (x0 : X) :
    Realizes 0 (ideal Γ P x0 [] (kept Pt d val)) (keeper Pt In Sl O Z) (ideal Γ P x0 [] (vault Pt d val)) := by
  refine Le.of_sim (R := ideal Γ P x0 [] (kept Pt d val)) (R' := (keeper Pt In Sl O Z).on (ideal Γ P x0 [] (vault Pt d val)))
    (fun s s' => s' = (s.2.1.2, s.1, s.2.1.1, s.2.2) ∧ (s.2.1.1.2 ≠ none → 0 ∈ s.2.1.2)) (fun f f' hf _ => ?_)
    (fun ⟨e, ⟨s, l⟩, τ⟩ _ q ⟨h0, h⟩ f f' hf _ => ?_) fun ⟨e, ⟨s, l⟩, τ⟩ _ q ⟨h0, h⟩ f f' hf _ => ?_
  · refine le2 ((E_map ..).trans ((ora_init _ [] _).trans (E_map (fun x => (((x, none), []) : (Z × Option Z) × List Nat)) d _)))
      ((E_map ..).trans ((E_map ..).trans ((ora_init _ [] _).trans (E_map (fun z => ((z, none) : Z × Option Z)) d _)))) ?_
    exact E_mono _ fun x => hf (_, ((x, none), []), []) (_, _, (x, none), []) ⟨rfl, fun n => absurd rfl n⟩
  · cases h0
    exact Rat.le_trans (kept_hon e s l τ h q f (fun r => f' (r.1, (l, r.2))) fun a e => hf a (e, (s, l), τ) (l, e, s, τ) ⟨rfl, h⟩)
      (le_of_eq' (E_map _ _ _).symm)
  · cases h0
    exact Rat.le_trans (kept_net e s l τ h q f (fun r => f' (r.1.1, (r.1.2, r.2))) fun a e s l τ k => hf a (e, (s, l), τ) (l, e, s, τ) ⟨rfl, k⟩)
      (le_of_eq' (E_wrap keepStep (Sum.idl (vault Pt d val) [] Γ P x0) l (e, s, τ) q f').symm)

variable {K : Type} [CommRing K]
/-- MAC openings at degree 0 with one corrupt party. -/
abbrev macFew (lam q : Nat) : Arr := ⟨⟨false, false, false, true, true, false⟩, .echo, .macs lam q, 2, 2, 0, 1, 0, 2, false⟩
/-- Create record 1, and guess the share of the corrupt party 1. -/
def lookM : Prog (SH (Fin 2) Unit Empty ⊕ ((Fin 2 × Act Unit Unit) ⊕ (Mac.EA (Fin 2) (Fin 2) (Lab Unit Unit) K K ((Nat × Fin 2) ⊕ (Nat ⊕ K)) ⊕ Empty)))
    (SB Unit Empty ⊕ (Unit ⊕ (Mac.EC (Fin 2) (Fin 2) (Lab Unit Unit) K K (Mac.Peek (Fin 2) (Fin 2) K K ⊕ Unit) ⊕ Empty))) Unit :=
  .ask (.inr (.inr (.inl (.inr (.inl (.inr (.inl 1))))))) fun _ => .ask (.inr (.inr (.inl (.inr (.inl (.inl (1, 1))))))) fun a =>
  .ask (.inr (.inr (.inl (.inr (.inl (.inr (.inr (match a with
    | .inr (.inr (.inl (.inr (.inl (.inl (some (_, some h))))))) => h.1 1 | _ => 0)))))))) fun _ => .ret ()
/-- **f ≤ g is needed for MAC openings**, on the dealer of shares and MACs: the share of the corrupt party is the value. -/
theorem macFew_breaks {lam q} (E : Env (macFew lam q) K K K) (hK : (E.keys lam).mass = 1) {u : List K} (hn : u.Nodup) (hu : u ≠ []) :
    let w : World (macFew lam q) := ⟨[1], [], Nat.le_refl 1, Nat.zero_le _⟩
    let Γ := prog false [1] [0, 1] leak 0
    let S := kept (Fin 2) (unif u) fun x _ => x
    Fits (macFew lam q) K (Lin K) Γ ∧ ∀ σ δ, Realizes δ (Dl.onDealer w E S (keptBorn _ _) Γ [] u (fun e => Form.noConfusion e) fun e => Form.noConfusion e).R σ
      (ideal Γ (target _ w) 0 [] S) → 1 - (u.length : Rat)⁻¹ ≤ δ := by
  intro w Γ S
  refine ⟨leak_fits (a := macFew lam q) rfl _, fun σ δ h => ?_⟩
  have k := h.trans (kept_ideal _ _ Γ _ 0)
  rw [Rat.add_zero] at k
  refine fails false [1] [0, 1] 0 0 (unif u) (L := []) 0 (T := lookM) (by simp [lookM, Only, any]) (leak_hidden hn _ _ _ _)
    (le_of_eq' (Eq.symm ?_)) k
  have hD := Mac.dealLaw_mass (K := K) (List.finRange 2) (List.finRange 2) hu 0 lam
  show ((check 0 lookM).out (scheme Γ (pol _ w) [] (Mac.engine (sh _ w E) (par _ w K (Big _)) lam q (Mac.dealer (sh _ w E) (cor _ w) (E.keys lam)
    (Mac.dealLaw (Lss.coins K (unif u) 0) (Mac.betaLaw K (List.finRange 2) (List.finRange 2) u lam)) (keptBorn _ _)))).sys).E ind = 1
  generalize Mac.dealLaw _ _ = D at hD
  have c : cor _ w 1 = true := (cor_iff w _).2 (List.mem_singleton.2 rfl)
  have e : ∀ (x : K) ρ, Dl.plain (sh _ w E) x ρ 1 1 = x := fun x ρ => (if_pos (List.mem_singleton.2 rfl)).trans (by
    show 1 * x + 0 = x; grind)
  simp [check, lookM, Prog.out, scheme, Res.sys, Proto.on, Res.par, oracle, run, wrap, Prog.run, Prog.map, Prog.bind, kept, keptBorn,
    inL, read1, put, Cache.keep, Dist.map, Mac.engine, Mac.parties, Mac.onCall, Mac.oH, Mac.oA, Mac.held, Lss.tags, Lss.who, rd, c, e,
    E_const, mass_unif hu, hK, hD]

end Frm.Arr.Mut
