import MoulinCores.Statement.Engine.KeyedSecond
import MoulinCores.Proof.Engine.Keyed.Tools
import MoulinCores.Proof.Engine.Keyed.Points

/-! # Second kind: the message on pieces and pads, as the message on marks, secrets and a row of pads -/
noncomputable section
namespace MoulinCores.Run.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine Common.Prog Tabled
open MoulinCores.Wire (Label Tested Rings With look cover)
open GyreHelped.Links (eachOf)
variable {p : Profile} {R : Rings p} (C' : Sets p.Party p.f) {Q σ : Type} {A : Q → Type}

variable (R) in
/-- Each slot differs from the position of each holder by a unit. -/
def Slotted : Prop := ∀ t s, (R.pts t).Slot (R.slot t s)
/-- The sums of the known pieces. -/
def sums (c : p.Crew) (P₀ : Sets p.Party p.f → R.Secrets) : R.Secrets := fun t n =>
  (∑ U, without (R.keeper c n) (fun U => (P₀ U t n).1) U, ∑ U, (P₀ U t n).2)
/-- The pieces that `j` reads, with `v` under the hidden seed. -/
def read' (j : p.Party) (P₀ : Sets p.Party p.f → R.Secrets) (v : R.Secrets) (U : Sets p.Party p.f) : R.Secrets :=
  if j ∈ U.1 then 0 else if U = C' then v else P₀ U
variable {C'} {P₀ : Sets p.Party p.f → R.Secrets} {v : R.Secrets} {j : p.Party} {c : p.Crew}
theorem keys_sum (n t) : R.keys C'.1 c (v + sums c P₀) (marks c P₀) n t =
    (if R.keeper c n ∈ C'.1 then 0 else (v t n).1) + ∑ U, without (R.keeper c n) (fun U => (P₀ U t n).1) U := by
  unfold Rings.keys; split
  exacts [(zero_add _).symm, rfl]
theorem keys_eq (h₀ : P₀ C' = 0) {n} (e : R.keeper c n = j) (t) :
    ∑ U : Sets p.Party p.f with j ∉ U.1, (read' C' j P₀ v U t n).1 = R.keys C'.1 c (v + sums c P₀) (marks c P₀) n t := by
  rw [keys_sum, e]
  convert sum_hidden C' (P := fun U => (read' C' j P₀ v U t n).1) (P₀ := fun U => (P₀ U t n).1) (v := (v t n).1) (j := j) (by rw [h₀]; rfl) fun U m => by
    rw [read', if_neg m]; split <;> rfl
theorem term_eq (slots : Slotted R) (h₀ : P₀ C' = 0) (holds lead x y χ) (l : Label) (O) :
    term c holds lead x y (read' C' j P₀ v) χ j l O = ownTerm C'.1 ⟨c, holds, marks c P₀, lead⟩ x y (v + sums c P₀, χ) j l O := by
  cases l <;> try rfl
  have blind (u n a) : (R.pts u).point (R.slot u a) (fun U => (read' C' j P₀ v U u n).2) j =
      R.pointOf C'.1 j u (a, (marks c P₀ u n).2.2 a) ((v + sums c P₀) u n).2 :=
    point_hidden _ (slots u a) C' (P₀ := fun U => (P₀ U u n).2) (by rw [h₀]; rfl) fun U m => by rw [read', if_neg m]; split <;> rfl
  have key (t n) : (R.pts t).point (R.slot t default) (without (R.keeper c n) fun U => (read' C' j P₀ v U t n).1) j =
      R.pointOf C'.1 j t (marks c P₀ t n).2.1 (R.keys C'.1 c (v + sums c P₀) (marks c P₀) n t) := by
    rw [keys_sum]
    refine point_hidden _ (slots t default) C' (P₀ := without (R.keeper c n) fun U => (P₀ U t n).1) (by simp [without, h₀]) fun U m => ?_
    by_cases e : U = C'
    · subst e; simp [without, read', m]
    · simp [without, read', m, e]
  simp only [term, ownTerm, blind, key]
  rfl

variable (C') in
/-- The message from secrets, weights and one pad for each other sender. -/
def formed (s : MoulinCores.Wire.Setting R) (x : R.Values) (y : Vec 5 Fq) (j : p.Party) (l : Label) (sχ : R.Secrets × R.Weights) (pads : p.Party → l.Msg R) :
    With (R := R) Q A (l.Msg R) :=
  cover C'.1 s sχ.1 j l (l.gather s.crew j fun O => ownTerm C'.1 s x y sχ j l O + ∑ i ∈ O.erase j, signed j i (pads i))
/-- The secrets and weights of a Release, where `get` gives the secrets. -/
def secretsBy (get : With (R := R) Q A R.Secrets) : Label → With (R := R) Q A (R.Secrets × R.Weights)
  | .release a v => do pure (← get, ← look (.hash (.weights a v)))
  | _ => pure (0, Classical.arbitrary _)

theorem cover_via {Q' : Type} {A' : Q' → Type} {g : (c : Q ⊕ MoulinCores.Wire.Table R) → With (R := R) Q' A' (Two A MoulinCores.Wire.Table.Val c)}
    (e : ∀ z, g (.inr z) = look z) (s x) (l : Label) (m) : (cover C'.1 s x j l m).via g = cover C'.1 s x j l m := by
  cases l <;> try rfl
  simp only [cover]
  split
  · refine (via_bind _ _ _).trans (congr (congrArg _ ((via_call _ _).trans (e _))) (funext fun _ => ?_))
    exact (via_bind _ _ _).trans (congr (congrArg _ ((via_call _ _).trans (e _))) rfl)
  · rfl
theorem cover_add (s x) (l : Label) (m k) : (· + k) <$> cover (R := R) (Q := Q) (A := A) C'.1 s x j l m = cover C'.1 s x j l (m + k) := by
  cases l <;> try rfl
  simp only [cover]
  split
  · refine congrArg (Prog.ask _) (funext fun wrap => congrArg (Prog.ask _) (funext fun lock => congrArg Prog.ret (Prod.ext (funext fun t => ?_) ?_)))
    · show update m.1 _ _ t + k.1 t = update (m.1 + k.1) _ _ t
      by_cases e : t = .pass
      · subst e; simp only [update_self]; exact add_right_comm ..
      · simp only [update_of_ne e]; rfl
    · exact add_right_comm ..
  · rfl
theorem gather_add (l : Label) (g g' : Finset p.Party → l.Msg R) : l.gather c j g + l.gather c j g' = l.gather c j fun O => g O + g' O := by
  cases l
  · funext e; simp only [Label.gather, Pi.add_apply]; split <;> simp
  · refine Prod.ext (funext fun i => ?_) ?_
    · simp only [Label.gather, Prod.fst_add, Pi.add_apply]; split <;> simp
    · simp only [Label.gather, Prod.snd_add]; split <;> simp
  · rfl
/-- The pads of an honest sender: those with honest senders, and those with corrupt ones. -/
theorem pads_split {M : Type} [AddCommGroup M] {C : Finset p.Party} (hj : j ∉ C) (ρ : Sym2 p.Party → M) (k : p.Party → M) (O : Finset p.Party) :
    ∑ i ∈ O.erase j, signed j i (if s(j, i) ∈ Frame.Supply.quiet C then ρ s(j, i) else k i) =
      ∑ i ∈ (O \ C).erase j, signed j i (ρ s(j, i)) + ∑ i ∈ O.erase j ∩ C, signed j i (k i) := by
  rw [← sum_filter_add_sum_filter_not (O.erase j) (· ∉ C)]
  congr 1
  · refine sum_congr (by ext i; simp [and_assoc]) fun i hi => ?_
    rw [if_pos]
    simp only [mem_erase, mem_sdiff] at hi
    simp [Frame.Supply.quiet, hj, hi.2.2, Ne.symm hi.1]
  · refine sum_congr (by ext i; simp [and_assoc]) fun i hi => ?_
    rw [if_neg]
    simp [Frame.Supply.quiet, (mem_inter.1 hi).2]

variable {H : (c : Q ⊕ MoulinCores.Wire.Table R) → σ → PMF (Two A MoulinCores.Wire.Table.Val c × σ)}
/-- **The message on keys reads one cell for the hidden pieces and one for the pads.** -/
theorem send_blurs (slots : Slotted R) (h₀ : P₀ C' = 0) (holds lead x y) (l : Label) {pad : p.Party → With (R := R) Q A (l.Msg R)}
    {seed : Sets p.Party p.f → With (R := R) Q A R.Secrets} {cD cR : Q} (iD : Idle H (.inl cD)) (iR : Idle H (.inl cR)) (gD : A cD → R.Secrets)
    (gR : A cR → p.Party → l.Msg R)
    (hD : ∀ s, ∀ r ∈ (H (.inl cD) s).support, ∀ U, lawWith H (seed U) r.2 = .pure (if U = C' then gD r.1 else P₀ U, r.2))
    (hR : ∀ s, ∀ r ∈ (H (.inl cR) s).support, ∀ i, lawWith H (pad i) r.2 = .pure (gR r.1 i, r.2)) :
    Blurs H (send c holds lead x y j l pad seed) (secretsBy ((fun a => gD a + sums c P₀) <$> call (R := Two A _) (.inl cD)) l >>= fun sχ =>
      call (R := Two A _) (.inl cR) >>= fun ρ => formed C' ⟨c, holds, marks c P₀, lead⟩ x y j l sχ (gR ρ)) := by
  have pads : Blurs H (each p.N fun i => if i = j then pure 0 else pad i) ((fun ρ i => if i = j then 0 else gR ρ i) <$> call (R := Two A _) (.inl cR)) :=
    .of_idle iR fun s r hr => each_fixed fun i => by split; exacts [rfl, hR s r hr i]
  have sum (ρ O) : ∑ i ∈ Finset.erase O j, signed j i (if i = j then 0 else gR ρ i) = ∑ i ∈ O.erase j, signed j i (gR ρ i) :=
    sum_congr rfl fun i hi => by rw [if_neg (ne_of_mem_erase hi)]
  have plain {β : Type} (g : (p.Party → l.Msg R) → With (R := R) Q A β) : Blurs H ((each p.N fun i => if i = j then pure 0 else pad i) >>= g)
      (call (R := Two A _) (.inl cR) >>= fun ρ => g fun i => if i = j then 0 else gR ρ i) := by
    have := pads.left g; rwa [bind_map_left] at this
  cases l with
  | top a m => exact (plain _).trans (.right _ fun ρ => by simp only [sum]; exact .refl _)
  | stage a n w => exact (plain _).trans (.right _ fun ρ => by simp only [sum]; exact .refl _)
  | release a w =>
    have seeds : Blurs H (eachOf fun U : Sets p.Party p.f => if j ∈ U.1 then pure 0 else seed U)
        ((fun a => read' C' j P₀ (gD a)) <$> call (R := Two A _) (.inl cD)) := .of_idle iD fun s r hr => by
      rw [eachOf, lawWith_map, each_fixed (v := fun k => read' C' j P₀ (gD r.1) ((Fintype.equivFin _).symm k)) fun k => by
        unfold read'; split; exacts [rfl, hD s r hr _], PMF.pure_map]
      simp
    refine (seeds.left _).trans ?_
    simp only [secretsBy, bind_map_left, LawfulMonad.bind_assoc, pure_bind]
    refine .right _ fun a => .right _ fun χ => (plain _).trans (.right _ fun ρ => ?_)
    simp only [sum, term_eq slots h₀, formed, cover]
    split
    · next h => rw [show (fun u => ∑ U : Sets p.Party p.f with j ∉ U.1, (read' C' j P₀ (gD a) U u h.choose).1) = _ from funext (keys_eq h₀ h.choose_spec)]; exact .refl _
    · exact .refl _

end MoulinCores.Run.Keyed
