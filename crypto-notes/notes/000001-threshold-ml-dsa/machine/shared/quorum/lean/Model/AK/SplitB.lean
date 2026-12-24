import Model.AK.SplitA
namespace E2E.AK.Sp
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {nk cm : Nat} {s : NSt K} {o : OSt K}

def pot (c : Nat) (w : Rat) (m : Nat) : Rat := ((c - m : Nat) : Rat) * w
def isHalt : BAA K → Bool | .halt => true | _ => false
/-- What is still to be paid after a step, if d more ciphertexts may be named. -/
noncomputable def rest (nk cm d : Nat) (w : Rat) (r : BAA K × NSt K) (o : OSt K) : Rat :=
  if isHalt r.1 then 1 - ind o.won else if KI nk cm r.2.made.length o.k ∧ r.2.decd.length ≤ d then pot (nk * cm) w r.2.made.length else 1
theorem clash_le {δ γ : Rat} (hK : K.toKem.Good δ γ) {x} (hx : K.gen.Supp x) (l : List K.CT) :
    P (unifT Ky) (fun m => (K.encI x.1 m).1 ∈ l) ≤ l.length * γ := by
  refine Rat.le_trans (P_mono _ (q := fun m => ∃ c ∈ l, (K.encI x.1 m).1 = c) fun m h => ⟨_, h, rfl⟩) (P_exists _ l _ fun c _ => ?_)
  have := hK.spread x hx c
  rw [K.enc_eq, Dist.Pr, E_map] at this
  exact Rat.le_trans (le_of_eq' (E_congr _ fun m => I_eq _)) this
theorem enc_eq (p) : kstep K nk cm o (.enc p) = withKey K.toKem nk o.k p fun t x => if cm ≤ t.cnt p then .zero else (unifT Ky).map fun m =>
    let r := K.encI x.1 m; let e : Made K := ⟨p, r.1, m, r.2⟩; let t := { t with cnt := upd t.cnt p (t.cnt p + 1) }
    if K.dec x.2 r.1 ≠ r.2 ∨ (p ∉ o.corrupted ∧ (r.1, bytesOf r.2) ∈ o.tests) then (.won, { o with won := true })
    else if p ∈ o.corrupted then (.ct x.1 r.1 (some e), { o with k := t }) else (.ct x.1 r.1 none, { o with k := t, shut := e :: o.shut }) := by
  simp only [kstep, kemO]
theorem step_le {δ γ : Rat} (hK : K.toKem.Good δ γ) (hγ : 0 ≤ γ) (cd : Codec) {e d : Nat} (q : BQA K) (H : KI nk cm s.made.length o.k)
    (hd : s.decd.length + q.cost isKem 0 ≤ d) (he : d ≤ e) :
    Bd nk cm (rest nk cm d ((nk * cm + e : Nat) * γ)) (pot (nk * cm) ((nk * cm + e : Nat) * γ) s.made.length) (boxN cd s q) o := by
  have hw := D.cast_nn (nk * cm + e) hγ
  have hle := fun (a : Nat) (h : a ≤ nk * cm + e) => D.cast_le h hγ
  generalize ((nk * cm + e : Nat) : Rat) * γ = w at *
  have hB : 0 ≤ pot (nk * cm) w s.made.length := D.cast_nn _ hw
  have hh : ∀ {B : Rat}, 0 ≤ B → ∀ o : OSt K, o.won = true → Bd nk cm (rest nk cm d w) B (.ret (.halt, s)) o := fun h o e =>
    bd_ret (by simp only [rest, isHalt, e, if_true]; exact Rat.le_trans (by decide +kernel) h)
  have ok : ∀ {a s'} {o' : OSt K}, isHalt a = false → s'.made = s.made → s'.decd.length ≤ d → KI nk cm s.made.length o'.k →
      Bd nk cm (rest nk cm d w) (pot (nk * cm) w s.made.length) (.ret (a, s')) o' := fun a b c k =>
    bd_ret (by simp only [rest, a, b]; rw [if_neg (by decide), if_pos ⟨k, c⟩]; exact Rat.le_refl)
  have d0 : s.decd.length ≤ d := by omega
  have sm : ∀ {a s'} {o' : OSt K}, isHalt a = false → Sm s o s' o' →
      Bd nk cm (rest nk cm d w) (pot (nk * cm) w s.made.length) (.ret (a, s')) o' := fun a b => ok a b.1 (b.2.1 ▸ d0) (b.2.2 ▸ H)
  have r0 : Sm s o s o := ⟨rfl, rfl, rfl⟩
  have nw : ∀ n, Bd nk cm (rest nk cm d w) (pot (nk * cm) w s.made.length) (if n ∈ s.names then s.give n else born s n fun s => s.give n) o :=
    fun n => by
      split
      · exact sm rfl r0
      · exact bd_born hB (sm rfl r0)
  rcases q with q | c | p
  · cases q <;> unfold boxN <;> dsimp only
    case hash x => exact fun t => by simp only [Prog.run, E_bind]; exact E_le_const _ hB fun y _ => sm (a := .a (.y y.1)) (s' := { s with τ := y.2 }) rfl r0 t
    case ro c => exact bd_call hB (hh hB) fun _ _ _ => sm rfl
    case ek p => exact bd_ek hB H fun _ _ k => ok rfl rfl d0 k
    case hedge p => exact bd_sask hB fun _ => nw _
    case derive a c =>
      split
      · exact bd_sask hB fun _ => nw _
      · split
        · exact bd_sask hB fun _ => bd_sask hB fun _ => sm rfl r0
        · exact bd_at hB (hh hB) fun _ _ _ => sm rfl
    case enc sv tk i j p =>
      split
      · exact sm rfl r0
      · intro t
        rw [kask_eq, enc_eq, D.E_withKey]
        refine E_le_const _ hB fun y hy => ?_
        obtain ⟨H', y1⟩ := H.key hy
        by_cases cc : cm ≤ y.1.cnt p
        · rw [if_pos cc, E_zero_dist]; exact hB
        obtain ⟨k1, k2⟩ := H'.bump y1 cc
        have hB' : 0 ≤ pot (nk * cm) w (s.made.length + 1) := D.cast_nn _ hw
        have c1 := clash_le hK (H'.1 p _ y1) (s.made.map (·.2.1) ++ s.decd)
        have c2 := hle (s.made.map (·.2.1) ++ s.decd).length (by rw [List.length_append, List.length_map]; omega)
        have c3 : pot (nk * cm) w s.made.length = w + pot (nk * cm) w (s.made.length + 1) := by
          unfold pot; rw [show nk * cm - s.made.length = 1 + (nk * cm - (s.made.length + 1)) by omega, Rat.natCast_add, Rat.add_mul]
          exact congrArg (· + _) (Rat.one_mul w)
        rw [if_neg cc, E_map, c3]
        refine Rat.le_trans (D.E_le_add _ (Z := fun m => I ((K.encI y.2.1 m).1 ∈ s.made.map (·.2.1) ++ s.decd)) hB' fun m _ => ?_)
          (Rat.add_le_add_right.2 (Rat.le_trans c1 c2))
        have hI := Rat.add_nonneg (I_nonneg ((K.encI y.2.1 m).1 ∈ s.made.map (·.2.1) ++ s.decd)) hB'
        have go : ∀ (o' : OSt K) (X : NP K (BAA K × NSt K)), Bd nk cm (rest nk cm d w) (pot (nk * cm) w (s.made.length + 1)) X o' →
            Bd nk cm (rest nk cm d w) (I ((K.encI y.2.1 m).1 ∈ s.made.map (·.2.1) ++ s.decd) + pot (nk * cm) w (s.made.length + 1))
              (if (K.encI y.2.1 m).1 ∈ s.made.map (·.2.1) ∨ (K.encI y.2.1 m).1 ∈ s.decd then .ret (.halt, s) else X) o' := fun o' X h => by
          split
          · rename_i z
            rw [I_pos (List.mem_append.2 z)]
            refine bd_ret ?_
            have := ind_nonneg o'.won
            simp only [rest, isHalt, if_true]; grind
          · rename_i z
            rw [I_neg fun u => z (List.mem_append.1 u), Rat.zero_add]; exact h
        dsimp only
        by_cases w1 : K.dec y.2.2 (K.encI y.2.1 m).1 ≠ (K.encI y.2.1 m).2 ∨ (p ∉ o.corrupted ∧ ((K.encI y.2.1 m).1, bytesOf (K.encI y.2.1 m).2) ∈ o.tests)
        · rw [if_pos w1]; exact hh hI _ rfl t
        · rw [if_neg w1]
          by_cases w2 : p ∈ o.corrupted
          · rw [if_pos w2]
            exact go _ _ (bd_sask hB' fun _ => bd_sask hB' fun _ => bd_ret (le_of_eq' ((if_neg (by exact Bool.false_ne_true)).trans (if_pos ⟨k1, d0⟩)))) t
          · rw [if_neg w2]
            exact go _ _ (bd_sask hB' fun _ => bd_sask hB' fun _ => bd_ret (le_of_eq' ((if_neg (by exact Bool.false_ne_true)).trans (if_pos ⟨k1, d0⟩)))) t
    case encTo => exact bd_sask hB fun _ => ok rfl rfl hd H
    case dec p ct =>
      refine bd_dec hB H fun _ _ k => ?_
      split
      · exact ok rfl rfl hd k
      · exact ok rfl rfl hd k
      · exact bd_fail hB
    case pair =>
      split
      · exact sm rfl r0
      · refine bd_half hB (hh hB) fun _ _ _ a => bd_half hB (hh hB) fun _ _ _ b => ?_
        split
        · exact bd_sask hB fun _ => bd_sask hB fun _ => bd_sask hB fun _ => bd_born hB (sm rfl (a.trans b))
        · split
          · exact sm rfl (a.trans b)
          · exact bd_mark hB fun _ c => sm rfl ((a.trans b).trans c)
    case eval => exact bd_at hB (hh hB) fun _ _ _ => sm rfl
    case check => exact bd_at hB (hh hB) fun _ _ _ => sm rfl
    case vkey => exact bd_tags hB (hh hB) _ fun _ _ _ => sm rfl
    case «seal» => exact bd_at hB (hh hB) fun _ _ _ => sm rfl
    all_goals exact sm rfl r0
  · exact bd_call hB (hh hB) fun _ _ _ => sm rfl
  · refine bd_corruption hB H fun _ _ k => ?_
    split
    · exact bd_sask hB fun _ => bd_born hB (bd_label hB _ fun _ a => ok rfl a.1 (a.2.1 ▸ d0) k)
    · exact bd_fail hB

end E2E.AK.Sp
