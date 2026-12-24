import Frm.MacCap
namespace Comp
variable {H B A C A' C' : Type} {δ δ' : Rat} {n : Nat} {c' : A' → Nat} {c : A → Nat}
theorem LeB.then {R : Res H B A' C'} {S : Simu A' C' A C} {I J : Res H B A C} (h : LeB c' n δ R (S.on I)) (hS : S.Cost c' c)
    (k : LeB c n δ' I J) : LeB c' n (δ + δ') R (S.on J) := fun α T b => (h α T b).trans
  ((k α (S.absorb T) (Simu.Cost.absorb (c' := advCost H c') (c := advCost H c) hS (fun _ => Nat.le_refl _) b)).congr
    (out_absorb S I T).symm (out_absorb S J T).symm)
end Comp

namespace Frm.Tag
open Skel Skel.Prog Comp Classical Lean.Grind Frm.Lss
section
variable {Pt K Z I M Ky T A C N D : Type} [CommRing K] [Mod K T]
/-- The simulator passes on at most one delivery for each delivery. -/
theorem sim_cost (c : Code Z I M Ky T) (cor : Pt → Bool) (d : Dist T) (Ω : Dist (Keys Pt Ky)) (s : Shape Pt Z N D) :
    (sim K c cor d Ω s A C).Cost (s.cost _) (Sum.elim (fun q => if (s.rcv q).isSome then 1 else 0) fun _ => 0) := by
  have st : ∀ u q, Budget (Sum.elim (fun q => if (s.rcv q).isSome then 1 else 0) fun _ => 0) (step K c cor d s A C u q)
      (s.cost (T := T) _ q) := fun u q => by
    have z : ∀ {α : Type} (P : Prog (A ⊕ Unit) (C ⊕ List (Pt × Z)) α), Budget (Sum.elim (fun q => if (s.rcv q).isSome then 1 else 0)
        fun _ => 0) (inR P : Prog (N ⊕ _) (D ⊕ _) α) 0 := fun P => budget_inR (budget_free (fun _ => rfl) _ _)
    rcases q with q | a | q
    · have one := fun (f : D → (D ⊕ (C ⊕ MC Pt Z Ky T)) × (Keys Pt Ky × Tab Pt I T)) => budget_map (budget_inL (X₂ := C ⊕ List (Pt × Z))
        (c := Sum.elim (fun q => if (s.rcv q).isSome then 1 else 0) fun _ : A ⊕ Unit => 0) (budget_call _ q.1)) f
      simp only [step]
      split
      · exact one _
      · split
        · trivial
        · exact Nat.zero_add (s.cost (T := T) (A ⊕ MA Pt I) (.inl q)) ▸ Prog.Budget.bind (z _) fun l r _ => by
            dsimp only; split; exact one _; trivial
    · exact budget_map (z _) _
    · exact Prog.Budget.bind (m := 0) (z _) fun l r _ => trivial
  rintro (_ | u) q
  · exact fun u _ => budget_map (st u q) _
  · exact budget_map (st u q) _
end

variable {Pt R K Pb L X O : Type} [CommRing K] [Mod K X] [Mod K O] (S : Par Pt R K) (B : BoxPar Pt X O)
/-- The receiver checks the other members of the quorum. -/
noncomputable def quoShape (Pt R L X O : Type) : Shape Pt (Msg Pt R L X O) (Quo.QD Pt R L X O) Bool :=
  ⟨fun q => some q.1, fun q => q.2.2.1.filter (· ≠ q.1), fun q j => (q.2.1, q.2.2.2 j), false⟩
theorem fits_quorum (quo) : Fits (Quo.parties (Pb := Pb) S B quo) (quoShape Pt R L X O) :=
  ⟨asks_paH S B, fun t ⟨i, r, V, e⟩ => by
    show Asks _ (Quo.take Pb S B quo t (i, r, V, e))
    simp only [Quo.take]
    split
    · exact (asks_check _ fun j m _ _ e => by cases e; exact ⟨nofun, m, rfl⟩).inR.map _
    · trivial⟩
/-- The receiver checks the other members of W on the request and their opening shares, without the MAC values. -/
noncomputable def macShape (Pt R L X O : Type) : Shape Pt (Mac.Msg Pt R L X O) (Mac.Dlv Pt R L X O) Bool :=
  ⟨fun q => some q.1, fun q => q.2.1.W.filter (· ≠ q.1), fun q j => (q.2.1, q.2.2.1 j, none), false⟩
theorem fits_mac (lam : Nat) : Fits (Mac.partiesU (Pb := Pb) S B lam) (macShape Pt R L X O) :=
  ⟨fun t q => by
    refine Asks.map ?_ _
    cases q with
    | info i g => exact (asks_inL (fun _ => nofun) _).map _
    | opn i r =>
      simp only [Mac.onCall]; split
      · exact (asks_inL (fun _ => nofun) _).bind fun x => by
          split; exact ((asks_call nofun).bind fun _ => asks_call nofun).inR.map _; trivial
      · trivial
    | get i r => trivial,
   fun t q => by
    simp only [Mac.partiesU]
    split
    · trivial
    · refine Asks.map ((asks_inL (fun _ => nofun) _).bind fun α => ?_) _
      split
      · exact (asks_check _ fun j m _ _ e => by cases e; exact ⟨nofun, m, rfl⟩).inR.map _
      · trivial⟩
end Frm.Tag

namespace Frm.Tag
open Skel.Dist Comp Classical Lean.Grind Frm.Lss Frm.Dl
variable {Pt F Pb L X O A C : Type} [Field F] [Mod F X] [Mod F O] {lam f : Nat} {all : List Pt} {uK : List F}
  {w : List (Fin lam → Pt → O)} {pt : Pt → F} (B : BoxPar Pt X O) {u : List X}
  {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv) (h : Full F all uK w) (j₀ : Pt) (n : Nat)
/-- The index of a payload is the request with the MAC values, if it has them, and the message is the opening share. -/
def macCode (F : Type) [Field F] [Mod F O] (lam : Nat) (L X : Type) :=
  linear (Z := Mac.Msg Pt Pt L X O) F lam (fun x => (x.1, x.2.2)) fun x => x.2.1
include h j₀
/-- **Openings from quorums of 2f + 1 from uniform dealt values alone** realize F_open with delivery by quorums, with error
n |K|^(-lam) for n deliveries. -/
theorem quorums_ordinary {inv : Pt → F} {bad : List Pt} (hn : u.Nodup) (hm : ∀ x, x ∈ u) (quo : List Pt → List Pt → Prop)
    (few : Few f pt inv bad B.cor) (hQ : ∀ W V, B.Q W → quo W V → Big (2 * f + 1) V) (hL : Linear F B) :
    LeB ((quoShape Pt Pt L X O).cost _) n (n * ((uK.length : Rat)⁻¹) ^ lam + 0)
      ((withMacs B.cor (Quo.parties (sham f pt inv []) B quo) (quoShape Pt Pt L X O)).on ((ordinary f pt inv B.cor u Z).par
        (macs F (linear F lam Prod.fst Prod.snd) B.cor (unif w) (Mac.keyLaw all uK lam))))
      ((sim F (linear F lam Prod.fst Prod.snd) B.cor (unif w) (Mac.keyLaw all uK lam) (quoShape Pt Pt L X O) _ _).on
        (((((simO F f B.cor u Z.born).left _ _).right _ _).comp (Quo.sim (sham f pt inv bad) B.cor quo A C)).on
          ((Late.qbox B quo).on Y))) :=
  (macs_le (sound_field B.cor h (fun _ _ => Prod.ext) j₀) (Rat.pow_nonneg (natInv_nonneg _)) (fits_quorum _ B quo) _ n).trans
    (Le.simu _ (quorum_ordinary hn hm Z B quo few hQ hL))
/-- **MAC openings among f + 1 parties from uniform dealt values alone**, with no cap, realize F_open with error 2 n |K|^(-lam) for n
deliveries: shares, MAC keys, values β, keys of tags and one-time values come from dealers that do not read the corrupt set. -/
theorem macOpens_ordinary (hs : Mac.Setting f pt B all uK u) :
    LeB ((macShape Pt Pt L X O).cost _) n (n * ((uK.length : Rat)⁻¹) ^ lam + (0 + n * ((uK.length : Rat)⁻¹) ^ lam))
      ((withMacs B.cor (Mac.partiesU (shamir (fun _ => 0) (fun _ => f) pt (fun i => (pt i)⁻¹) fun _ => []) B lam)
        (macShape Pt Pt L X O)).on ((Mac.shamirDealer f lam pt B.cor all uK u Z).par
          (macs F (macCode F lam L X) B.cor (unif w) (Mac.keyLaw all uK lam))))
      ((sim F (macCode F lam L X) B.cor (unif w) (Mac.keyLaw all uK lam) (macShape Pt Pt L X O) _ _).on
        ((Mac.simOpenings f lam pt B all uK u Z L n).on ((box B).on Y))) :=
  (macs_le (sound_field B.cor h (fun _ _ a b => Prod.ext (Prod.mk.inj a).1 (Prod.ext b (Prod.mk.inj a).2)) j₀)
    (Rat.pow_nonneg (natInv_nonneg _)) (fits_mac _ B lam) _ n).then (sim_cost _ _ _ _ _) (Mac.openings_le lam Z hs n)
end Frm.Tag

namespace Frm
open Skel.Prog Comp
variable {Pt L X O R T H A Z : Type} [Nonempty Z] {lam : Nat}
/-- **The budgets count deliveries**: a list l of deliveries is within the budget n exactly if it has at most n members, for MAC
openings, verified sums and tags from dealt keys. -/
theorem deliveries_count (n : Nat) :
    (∀ l : List (Mac.Dlv Pt R L X O), Budget (advCost H (Mac.deliveries (A := A)))
      (Lss.calls (Z := Z) (l.map fun q => .inr (.inl q))) n ↔ l.length ≤ n) ∧
    (∀ l : List (Pt × Req Pt L X O × O × (Fin lam → O)), Budget (advCost H (Mac.Vs.deliveries (A := A)))
      (Lss.calls (Z := Z) (l.map fun q => .inr (.inl (.inl q)))) n ↔ l.length ≤ n) ∧
    ∀ l : List (Lss.Dlv Pt R L X O × (Pt → Nat × T)), Budget (advCost H ((Tag.openShape Pt R L X O).cost A))
      (Lss.calls (Z := Z) (l.map fun q => .inr (.inl q))) n ↔ l.length ≤ n := by
  have one : ∀ {α : Type} (l : List α), (l.map fun _ => 1).sum = l.length := fun l => by induction l <;> simp_all <;> omega
  exact ⟨fun l => by rw [budget_calls, List.map_map, ← one l]; rfl, fun l => by rw [budget_calls, List.map_map, ← one l]; rfl,
    fun l => by rw [budget_calls, List.map_map, ← one l]; rfl⟩
end Frm
