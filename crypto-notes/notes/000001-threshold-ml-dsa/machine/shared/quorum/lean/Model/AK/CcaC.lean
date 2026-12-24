import Model.AK.CcaB
/-! The solver on the true key. -/
namespace E2E.AK.Cca
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {nk cm u t : Nat} {x : K.EK × K.DK} {m : Ky} {bad : Option K.CT}

def Dead (t : Nat) (x : K.EK × K.DK) (s : HS K) : Prop :=
  s.tgt = none ∧ ∃ p, s.k.2 = some p ∧ s.k.1.keys p = some x ∧ (t < s.k.1.cnt p ∨ p ∈ s.corrupted)
theorem dead (ok : K.dec x.2 (K.encI x.1 m).1 = (K.encI x.1 m).2) (D) :
    ∀ s : HS K, Dead t x s → W (one (.pure x) (.pure m) bad nk cm u t) D s ≤ 0 := by
  induction D with
  | ret y => intro s _; rw [W_ret]; exact Rat.le_refl
  | coin e f ih => intro s h; rw [W_coin]; exact E_le_const _ Rat.le_refl fun b _ => ih b s h
  | ask q f ih =>
    intro s ⟨h, a, h1, h2, h3⟩
    rw [W_ask]
    have go : ∀ r, isWon r.1 = false → Dead t x r.2 → nx (one (.pure x) (.pure m) bad nk cm u t) f r ≤ 0 := fun r y z => by
      unfold nx; rw [if_neg (by simp [y])]; exact ih _ _ z
    cases e : who q with
    | none =>
      cases q <;> cases e
      simp only [one, E_pure]
      exact go _ (by simp [h, isWon]) ⟨h, a, h1, h2, h3⟩
    | some p =>
      rw [one_key e]
      refine E_le_const _ Rat.le_refl fun y b => ?_
      obtain ⟨k1, k2, k3, k4⟩ := key_supp b
      have c1 : y.1.2 = some a := (k4.resolve_right fun z => by rw [z.1.2.1] at h1; cases h1).1.trans h1
      have c2 : y.1.1.keys a = some x := (k3 a (by rw [h2]; nofun)).trans h2
      rw [← k1] at h3
      cases q <;> cases e <;> dsimp only [after]
      · rw [E_pure]; exact go _ rfl ⟨h, a, c1, c2, h3⟩
      · split
        · simp
        · have z : ∀ m', (encH t s p y.1 y.2 m').2.tgt = none → Dead t x (encH t s p y.1 y.2 m').2 := fun m' v =>
            ⟨v, a, c1, c2, h3.imp (Nat.lt_of_lt_of_le · (bump_le ..)) id⟩
          split
          · rename_i w
            obtain rfl : a = p := Option.some.inj (c1.symm.trans w.1)
            have fl : a ∈ s.corrupted := h3.resolve_left (by omega)
            obtain rfl : x = y.2 := Option.some.inj (c2.symm.trans k2)
            rw [E_map, E_pure]
            exact go _ (by simp [encH, ok, fl, isWon]) (z _ (by simp [encH, w, fl]))
          · rename_i w
            rw [E_map]
            exact E_le_const _ Rat.le_refl fun m' _ => go _ (by simp only [encH]; rw [if_neg fun v => w v.1]; rfl) (z _ ((if_neg w).trans h))
      · split
        · simp
        · rw [E_pure]; exact go _ (by dsimp only; split <;> rfl) ⟨h, a, c1, c2, h3⟩
      · rw [E_pure]; exact go _ rfl ⟨by simp [h], a, c1, c2, h3.imp id (List.mem_cons_of_mem _)⟩
noncomputable def orc (dk : K.DK) (ct : K.CT) : Step Unit K.CT Ky := fun _ c => if c = ct then .zero else .pure (K.dec dk c, ())
def KR (x : K.EK × K.DK) (k k' : KS K) : Prop := k'.1.nk = k.1.nk ∧ k'.1.cnt = k.1.cnt ∧ k'.2 = k.2 ∧
  ∀ p, if k.2 = some p then k.1.keys p = some x ∧ ∃ d, k'.1.keys p = some (x.1, d) else k'.1.keys p = k.1.keys p
theorem key_rel (hg : K.gen.mass = 1) {k k' : KS K} (h : KR x k k') (p) (F G : KS K × (K.EK × K.DK) → Rat)
    (hz : ∀ y y', KR x y.1 y'.1 → y.1.1.cnt = k.1.cnt → (∀ a, k.2 = some a → y.1.2 = some a) → y'.2.1 = y.2.1 →
      (if y.1.2 = some p then y.2 = x else y'.2 = y.2) → F y ≤ G y') :
    (keyAt (.pure x) nk u k p).E F ≤ (keyAt (K.gen.map fun z => (x.1, z.2)) nk u k' p).E G := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hp := h4 p
  unfold keyAt; rw [h1, h3]
  split at hp
  · rename_i c
    obtain ⟨a, d, b⟩ := hp
    simp only [a, b, E_pure]; exact hz _ _ ⟨h1, h2, h3, h4⟩ rfl (fun _ z => z) rfl (by rw [if_pos c])
  · rename_i c
    rw [hp]
    cases e : k.1.keys p with
    | some z => simp only [E_pure]; exact hz _ _ ⟨h1, h2, h3, h4⟩ rfl (fun _ z => z) rfl (by rw [if_neg c])
    | none =>
      dsimp only; split
      · simp
      · split <;> simp only [E_map, E_pure]
        · rename_i w
          rw [← PF.E_one hg (F _)]
          refine E_mono _ fun z => hz _ _ ⟨congrArg (· + 1) h1, h2, rfl, fun a => ?_⟩ rfl (fun a v => by rw [w.1] at v; cases v) rfl (by rw [if_pos rfl])
          have := h4 a
          by_cases v : a = p
          · simp [v, newKey, upd]
          · simpa [newKey, upd, v, Ne.symm v, w.1] using this
        · refine E_mono _ fun z => hz _ _ ⟨congrArg (· + 1) h1, h2, rfl, fun a => ?_⟩ rfl (fun _ v => v) rfl (by rw [if_neg c])
          have := h4 a
          by_cases v : a = p
          · simp [v, newKey, upd, c]
          · simpa [newKey, upd, v] using this
structure Rel (t : Nat) (x : K.EK × K.DK) (m : Ky) (s : HS K) (c : CS K) : Prop where
  k : KR x s.k c.k
  corrupted : c.corrupted = s.corrupted
  tests : ∀ e ∈ s.tests, bytesOf (K.encI x.1 m).2 ≠ e.2
  shut : (s.tgt = none ∧ c.on = false ∧ c.shut = s.shut) ∨ ∃ p l l', s.k.2 = some p ∧ t < s.k.1.cnt p ∧ c.on = true ∧ c.shut = l ++ l' ∧
    s.tgt = some ⟨p, (K.encI x.1 m).1, m, (K.encI x.1 m).2⟩ ∧ s.shut = l ++ ⟨p, (K.encI x.1 m).1, m, (K.encI x.1 m).2⟩ :: l'
noncomputable def Z (dk : K.DK) (ct : K.CT) (T : Prog K.CT Ky Bool) : Rat := (T.run (orc dk ct) ()).E fun r => ind r.1
theorem kr_bump {k k' : KS K} (h : KR x k k') (p) : KR x (bump k.1 p, k.2) (bump k'.1 p, k'.2) :=
  ⟨h.1, by simp only [bump, h.2.1], h.2.2⟩
theorem real (hg : K.gen.mass = 1) (ok : K.dec x.2 (K.encI x.1 m).1 = (K.encI x.1 m).2) (D) : ∀ (s : HS K) (c : CS K), Rel t x m s c →
    W (one (.pure x) (.pure m) (some (K.encI x.1 m).1) nk cm u t) D s ≤
      Z x.2 (K.encI x.1 m).1 (play nk cm u t x.1 (K.encI x.1 m).1 (K.encI x.1 m).2 D c) := by
  induction D with
  | ret y => intro s c _; rw [W_ret]; exact E_nonneg _ fun _ => ind_nonneg _
  | coin e f ih => intro s c h; rw [W_coin]; simp only [Z, play, Prog.run, E_bind]; exact E_mono _ fun b => ih b s c h
  | ask q f ih =>
    intro s c h
    unfold play; split
    · simp only [Z, Prog.run, E_pure]; exact W_le ..
    rename_i nm
    rw [W_ask, Z, Prog.E_run_bind]
    suffices ∀ (F : OA K × HS K → Rat) (G : (OA K × CS K) × Unit → Rat), (∀ r, 0 ≤ G r) → (∀ r, isWon r.1 = false → Dead t x r.2 → F r ≤ 0) →
        (∀ a s c, isWon a = false → Rel t x m s c → F (a, s) ≤ G ((a, c), ())) →
        (one (.pure x) (.pure m) (some (K.encI x.1 m).1) nk cm u t s q).E F ≤
          ((serve nk cm u t x.1 (K.encI x.1 m).1 c q).run (orc x.2 (K.encI x.1 m).1) ()).E G from
      this _ _ (fun _ => E_nonneg _ fun _ => ind_nonneg _) (fun r y z => by unfold nx; rw [if_neg (by simp [y])]; exact dead ok _ _ z)
        fun a s c y z => by unfold nx; rw [if_neg (by simp [y])]; exact ih a s c z
    intro F G g0 dd go
    cases e : who q with
    | none =>
      cases q <;> cases e
      simp only [one, serve, Prog.run, E_pure]
      rw [if_neg fun ⟨e, a, b⟩ => h.shut.elim (fun z => by rw [z.1] at a; cases a) fun ⟨_, _, _, z⟩ => by rw [z.2.2.2.2.1] at a; cases a; exact nm b]
      exact go _ _ _ rfl { h with tests := fun e he => (List.mem_cons.1 he).elim (fun z => z ▸ nm) (h.tests e) }
    | some p =>
      rw [one_key e]
      have up : ∀ {y y' : KS K}, KR x y y' → (∀ a, s.k.1.cnt a ≤ y.1.cnt a) → (∀ a, s.k.2 = some a → y.2 = some a) →
          Rel t x m { s with k := y } { c with k := y' } := fun a b d =>
        ⟨a, h.corrupted, h.tests, h.shut.imp id fun ⟨p, l, l', z1, z2, z⟩ => ⟨p, l, l', d _ z1, Nat.lt_of_lt_of_le z2 (b _), z⟩⟩
      cases q <;> cases e <;> dsimp only [serve] <;> rw [Prog.run, E_bind] <;>
        refine key_rel hg h.k _ _ _ fun y y' a b d e1 e2 => ?_ <;> dsimp only [after] <;> have H := up a (fun _ => b ▸ Nat.le_refl _) d
      · rw [Prog.run, E_pure, E_pure, e1]; exact go _ _ _ rfl H
      · have H' := up (kr_bump a p) (fun _ => b ▸ bump_le ..) d
        rw [a.2.1, e1, h.corrupted]; split
        · rw [E_zero_dist]; exact E_nonneg _ g0
        · rw [a.2.2.1] at H' ⊢
          split
          · rename_i w
            rw [if_pos w.1] at e2
            have kx := a.2.2.2 p
            rw [if_pos w.1] at kx
            rw [E_map, E_pure, Prog.run, E_pure, e2]
            have nw : ¬ ((y.1.2 = some p ∧ y.1.1.cnt p = t) ∧ (K.dec x.2 (K.encI x.1 m).1 ≠ (K.encI x.1 m).2 ∨
                (p ∉ s.corrupted ∧ ((K.encI x.1 m).1, bytesOf (K.encI x.1 m).2) ∈ s.tests))) := fun v => v.2.elim (· ok) fun v => h.tests _ v.2 rfl
            simp only [encH]; rw [if_neg nw, if_pos w]
            by_cases fl : p ∈ s.corrupted
            · exact Rat.le_trans (dd _ rfl ⟨if_pos fl, p, w.1, kx.1, .inr fl⟩) (g0 _)
            · simp only [if_neg fl]
              rcases H.shut with z | ⟨p', _, _, z1, z2, _⟩
              · exact go _ _ _ rfl ⟨H'.k, rfl, h.tests, .inr ⟨p, [], s.shut, w.1, by simp [bump, upd, w.2], rfl, z.2.2, rfl, rfl⟩⟩
              · cases w.1.symm.trans z1; exact absurd z2 (by rw [← w.2]; exact Nat.lt_irrefl _)
          · rename_i w
            simp only [E_map, Prog.run, E_bind, E_pure]
            refine E_mono _ fun m' => ?_
            simp only [encH]; rw [if_neg fun v => w v.1, if_neg w]
            split
            · exact go _ _ _ rfl ⟨H'.k, rfl, h.tests, H'.shut⟩
            · exact go _ _ _ rfl ⟨H'.k, rfl, h.tests, H'.shut.imp (fun z => ⟨z.1, z.2.1, congrArg _ z.2.2⟩)
                fun ⟨p, l, l', z1, z2, z3, z4, z5, z6⟩ => ⟨p, _ :: l, l', z1, z2, z3, congrArg _ z4, z5, congrArg _ z6⟩⟩
      · rename_i ct
        have sh : (∃ e ∈ s.shut, e.p = p ∧ e.ct = ct) ↔
            (c.on = true ∧ y'.1.2 = some p ∧ ct = (K.encI x.1 m).1) ∨ ∃ e ∈ c.shut, e.p = p ∧ e.ct = ct := by
          rw [a.2.2.1]
          rcases h.shut with z | ⟨p', l, l', z1, _, z3, z4, _, z6⟩
          · simp [z.2.1, z.2.2]
          · simp only [z3, z4, z6, d _ z1, List.mem_append, List.mem_cons, or_and_right, exists_or, exists_eq_left, true_and,
              Option.some.injEq, eq_comm (a := ct), or_left_comm]
        split
        · rw [E_zero_dist]; exact E_nonneg _ g0
        · rename_i w
          rw [E_pure]; split
          · rename_i v; rw [if_pos (sh.1 v), Prog.run, E_pure]; exact go _ _ _ rfl H
          · rename_i v
            rw [if_neg fun z => v (sh.2 z)]
            have kx := a.2.2.2 p
            by_cases st : y.1.2 = some p
            · rw [if_pos st] at e2 kx
              rw [if_pos (a.2.2.1.trans st), e2]
              by_cases eq : ct = (K.encI x.1 m).1
              · refine Rat.le_trans (dd _ rfl ⟨?_, p, st, kx.1, .inl (Nat.lt_of_not_le fun z => w ⟨st, z, eq ▸ rfl⟩)⟩) (E_nonneg _ g0)
                exact h.shut.elim (·.1) fun ⟨_, _, _, z⟩ => (v (sh.2 (.inl ⟨z.2.2.1, a.2.2.1.trans st, eq⟩))).elim
              · simp only [Prog.run, orc, if_neg eq, E_bind, E_pure]; exact go _ _ _ rfl H
            · rw [if_neg st] at e2
              rw [if_neg fun z => st (a.2.2.1.symm.trans z), e2, Prog.run, E_pure]; exact go _ _ _ rfl H
      · rename_i cs
        rw [Prog.run, E_pure, E_pure]
        have kx := a.2.2.2
        rcases H.shut with z | ⟨p', l, l', z1, z2, z3, z4, z5, z6⟩
        · dsimp only at z
          by_cases st : y.1.2 = some p
          · exact Rat.le_trans (dd _ rfl ⟨by simp [z.1], p, st, by have := kx p; rw [if_pos st] at this; exact this.1, .inr List.mem_cons_self⟩) (g0 _)
          · rw [if_neg st] at e2
            rw [e2, z.2.2]; exact go _ _ _ rfl ⟨a, congrArg _ h.corrupted, h.tests, .inl ⟨by simp [z.1], z.2.1, rfl⟩⟩
        · dsimp only at z1 z2 z3 z4 z5 z6
          by_cases op : p' = p ∨ (K.encI x.1 m).1 ∈ cs
          · exact Rat.le_trans (dd _ rfl ⟨by simp only [z5, Option.filter, op]; rfl, p', z1,
              by have := kx p'; rw [if_pos z1] at this; exact this.1, .inl z2⟩) (g0 _)
          · rw [if_neg fun v => op (.inl (Option.some.inj (z1.symm.trans v)))] at e2
            simp only [e2, z4, z5, z6, List.partition_eq_filter_filter, List.filter_append, List.filter_cons, Option.filter, Function.comp, op,
              decide_false, Bool.not_false, if_true, Bool.false_eq_true, if_false, not_false_eq_true, decide_true]
            exact go _ _ _ rfl ⟨a, congrArg _ h.corrupted, h.tests, .inr ⟨p', _, _, z1, z2, z3, rfl, rfl, rfl⟩⟩

end E2E.AK.Cca
