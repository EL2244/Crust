import Model.AK.SplitB
import Model.SB.Draw
namespace E2E.AK.Sp
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {nk cm : Nat} {cd : Codec}

theorem by_table {α : Type} (R : NP K α) (g : OSt K → Rat) : ∀ (τ : Table (Slot K) Big) (o : OSt K),
    (R.run (off (kstep K nk cm)) (look τ, o)).E (fun r => g r.2.2) = ((R.via slotsBy τ).run (kstep K nk cm) o).E fun r => g r.2 := by
  induction R with
  | ret x => intro τ o; simp only [Prog.via, Prog.run, E_pure]
  | coin d k ih => intro τ o; simp only [Prog.via, Prog.run, E_bind]; exact E_congr _ fun b => ih b τ o
  | ask q k ih =>
    intro τ o
    rcases q with (⟨b, j⟩ | ⟨b, l⟩ | j) | q <;> simp only [Prog.via, Prog.run, E_bind, off, slotsBy, Prog.bind, E_pure, E_map]
    · exact ih ..
    · exact ih ..
    · cases e : look τ j with
      | some x => rw [E_lazy_some e, E_pure]; exact ih ..
      | none =>
        rw [E_lazy_none e, E_map, D.unifT_big]
        refine E_congr _ fun x => ?_
        rw [show setAt (look τ) j (some x) = look ((j, x) :: τ) from funext fun i => by
          rw [D.look_cons]; by_cases z : j = i
          · rw [if_pos z, z, setAt_self]
          · rw [if_neg z, setAt_ne _ _ (Ne.symm z)]]
        exact ih ..
    · exact E_congr _ fun r => ih ..
noncomputable def gd (cd : Codec) (h : List (BQA K × BAA K)) (T : AP K Bool) : AP K Bool := (T.via (fairA cd) h).map (·.1)
noncomputable def wonN (cd : Codec) (nk cm : Nat) (T : AP K Bool) (s : NSt K) (t : Tab (Slot K)) (o : OSt K) : Rat :=
  ((runN cd true T s).run (off (kstep K nk cm)) (t, o)).E fun r => ind r.2.2.won
theorem run_le {δ γ : Rat} (hK : K.toKem.Good δ γ) (hγ : 0 ≤ γ) (e : Nat) (T : AP K Bool) : ∀ h (s : NSt K) t (o : OSt K) n,
    T.Budget (BQA.cost isKem 0) n → s.decd.length + n ≤ e → KI nk cm s.made.length o.k →
    vof (kstep K nk cm) (runN cd true (gd cd h T) s) t o ≤ vof (kstep K nk cm) (runN cd false (gd cd h T) s) t o + wonN cd nk cm T s t o +
      pot (nk * cm) ((nk * cm + e : Nat) * γ) s.made.length := by
  have pn : ∀ m, 0 ≤ pot (nk * cm) ((nk * cm + e : Nat) * γ) m := fun m => D.cast_nn _ (D.cast_nn _ hγ)
  have wn : ∀ (T : AP K Bool) s t o, 0 ≤ wonN cd nk cm T s t o := fun _ _ _ _ => E_nonneg _ fun _ => ind_nonneg _
  induction T with
  | ret x =>
    intro h s t o n _ _ _
    have := pn s.made.length; have := wn (.ret x) s t o
    show vof _ (.ret x) t o ≤ vof _ (.ret x) t o + _ + _
    grind
  | coin d k ih =>
    intro h s t o n hn he H
    have g : gd cd h (.coin d k) = .coin d fun b => gd cd h (k b) := rfl
    simp only [g, vof, wonN, runN, Prog.run, E_bind]
    rw [← E_add]
    exact D.E_le_add d (pn _) fun b hb => ih b h s t o n (hn b hb) he H
  | ask q k ih =>
    intro h s t o n hn he H
    by_cases c : FairA cd h q
    · have g : gd cd h (.ask q k) = .ask q fun a => gd cd ((q, a) :: h) (k a) := by
        simp only [gd, Prog.via, fairA, if_pos c, Prog.bind, Prog.map]
      have n1 := hn.1
      have st := step_le (nk := nk) (cm := cm) (s := s) (o := o) (e := e) hK hγ cd q H (Nat.le_refl _) (by omega) t
      simp only [g, vof, wonN, runN, Prog.E_run_bind]
      refine Rat.le_trans ?_ (Rat.add_le_add_left.2 st)
      rw [← E_add, ← E_add]
      refine E_mono _ fun ⟨⟨a, s'⟩, t', o'⟩ => ?_
      have ok : isHalt a = false → vof (kstep K nk cm) (runN cd true (gd cd ((q, a) :: h) (k a)) s') t' o' ≤
          vof (kstep K nk cm) (runN cd false (gd cd ((q, a) :: h) (k a)) s') t' o' + wonN cd nk cm (k a) s' t' o' +
          rest nk cm (s.decd.length + q.cost isKem 0) ((nk * cm + e : Nat) * γ) (a, s') o' := fun z => by
        simp only [rest, z]; rw [if_neg (by decide)]; split
        · rename_i y; exact ih a _ s' t' o' _ (hn.2 a) (by omega) y.1
        · have a1 : vof (kstep K nk cm) (runN cd true (gd cd ((q, a) :: h) (k a)) s') t' o' ≤ 1 := E_le_const _ (by decide) fun _ _ => ind_le_one _
          have a2 : 0 ≤ vof (kstep K nk cm) (runN cd false (gd cd ((q, a) :: h) (k a)) s') t' o' := E_nonneg _ fun _ => ind_nonneg _
          have := wn (k a) s' t' o'
          grind
      cases a
      case halt =>
        simp only [Prog.run, E_pure, rest, isHalt, if_true]
        show (1 : Rat) ≤ 0 + _ + _
        grind
      all_goals exact ok rfl
    · have g : ∀ b, vof (kstep K nk cm) (runN cd b (gd cd h (.ask q k)) s) t o = 0 := fun b => by
        simp only [gd, Prog.via, fairA, if_neg c, Prog.fail, Prog.bind, Prog.map, runN, vof, Prog.run, E_bind, E_zero_dist]
      have := pn s.made.length; have := wn (.ask q k) s t o
      rw [g, g]; grind

end E2E.AK.Sp
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB Sp
theorem hopSplit (K : Kem1) : StmtSplit K := by
  intro cd δ γ hK nk cm e T he
  have hγ : 0 ≤ γ := by
    obtain ⟨x, hx⟩ := D.some_supp hK.gen_mass
    obtain ⟨r, _⟩ := D.some_supp (hK.enc_mass x.1)
    exact Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) (hK.spread x hx r.1)
  have a := run_le (nk := nk) (cm := cm) (cd := cd) hK hγ e T [] {} (fun _ => none) {} e he (Nat.le_of_eq (Nat.zero_add e))
    ⟨fun _ _ h => (nomatch h), fun _ => Nat.zero_le _, Nat.zero_le _, [], rfl, fun _ _ h => (nomatch h), Nat.le_refl _⟩
  have b : wonN cd nk cm T {} (fun _ => none) {} = advOpen K nk cm (kemProgA cd T) :=
    (by_table (runN cd true T {}) (fun o => ind o.won) [] {}).trans
      (Prog.E_run_map (kstep K nk cm) _ (fun _ => ()) {} fun r => ind r.2.won).symm
  rw [b] at a
  refine Rat.le_trans a (le_of_eq' ?_)
  unfold pot; rw [Rat.natCast_add, Rat.mul_assoc]; rfl

end E2E.AK
