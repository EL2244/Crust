import Model.AK.OneDefs
import Model.SB.Main
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
variable {K : Kem1} {cd : Codec} {nk cm : Nat}

theorem von_then {J Q A σ α β : Type} {b z} {st : Step σ Q A} {F : β → Tab J → List J → σ → Rat} (T : SP J Q A α) (k : α → SP J Q A β) :
    ∀ t u s, von b z st F (T.bind k) t u s = von b z st (fun x => von b z st F (k x)) T t u s := by
  induction T with
  | ret x => exact fun _ _ _ => rfl
  | coin d f ih => intro t u s; simp only [Prog.bind, von, ih]
  | ask q f ih => intro t u s; rcases q with (⟨b', j⟩ | ⟨b', l⟩ | j) | q <;> simp only [Prog.bind, von, ih]
noncomputable def fairFrom (cd : Codec) (T : AP K Bool) (h : HA K) : AP K Bool := (T.via (fairA cd) h).map (·.1)
theorem fair_ask {q h} (k : BAA K → AP K Bool) (f : FairA cd h q) : fairFrom cd (.ask q k) h = .ask q fun a => fairFrom cd (k a) ((q, a) :: h) := by
  simp only [fairFrom, Prog.via, fairA, if_pos f]; rfl
noncomputable def VA (cd : Codec) (nk cm : Nat) (T : AP K Bool) (h : HA K) (r : D.RS K) : Rat :=
  ((fairFrom cd T h).run (stepRA cd nk cm) r).E fun y => ind y.1
noncomputable def VN (cd : Codec) (nk cm : Nat) (T : AP K Bool) (h : HA K) (s : NSt K) :=
  V nk cm (fun x _ _ _ => ind x) (runN cd true (fairFrom cd T h) s)
theorem VA_le (T : AP K Bool) (h r) : VA cd nk cm T h r ≤ 1 := E_le_const _ (by decide) fun _ _ => ind_le_one _
theorem V_bd (T : NP K Bool) (t u o) : 0 ≤ V nk cm (fun x _ _ _ => ind x) T t u o ∧ V nk cm (fun x _ _ _ => ind x) T t u o ≤ 1 :=
  von_bd (by decide) (by decide) (fun x _ _ _ => ⟨ind_nonneg x, ind_le_one x⟩) T t u o
theorem VA_unfair {q h} (k : BAA K → AP K Bool) (f : ¬ FairA cd h q) (r) : VA cd nk cm (.ask q k) h r = 0 := by
  simp [VA, fairFrom, Prog.via, fairA, if_neg f, Prog.fail, Prog.map, Prog.bind, Prog.run]
theorem VA_ask {q h} (k : BAA K → AP K Bool) (f : FairA cd h q) (r) :
    VA cd nk cm (.ask q k) h r = (stepRA cd nk cm r q).E fun y => VA cd nk cm (k y.1) ((q, y.1) :: h) y.2 := by
  unfold VA; rw [fair_ask k f]; simp only [Prog.run, E_bind]
theorem VA_coin {β : Type} (d : Dist β) (k : β → AP K Bool) (h r) : VA cd nk cm (.coin d k) h r = d.E fun y => VA cd nk cm (k y) h r := by
  show ((Prog.coin d fun y => fairFrom cd (k y) h).run _ r).E _ = _
  simp only [Prog.run, E_bind, VA]
theorem VA_never {T : AP K Bool} (n : Never T) : ∀ h r, VA cd nk cm T h r ≤ 0 := by
  induction T with
  | ret b => intro h r; cases n; show ((Prog.ret false).run _ r).E _ ≤ 0; simp only [Prog.run, E_pure]; exact Rat.le_refl
  | coin d k ih => intro h r; rw [VA_coin]; exact E_le_const _ Rat.le_refl fun b _ => ih b (n b) h r
  | ask q k ih =>
    intro h r
    by_cases f : FairA cd h q
    · rw [VA_ask k f]; exact E_le_const _ Rat.le_refl fun y _ => ih _ (n _) _ _
    · rw [VA_unfair k f]; exact Rat.le_refl
theorem one_run (S : ∀ q, Step1 K q) {T T' : AP K Bool} (ct : CutsA T T') :
    ∀ h s t u κ r o, Full1 h s t u κ r o → VA cd nk cm T h r ≤ VN cd nk cm T' h s t u o := by
  induction ct with
  | win T => exact fun _ _ _ _ _ _ _ _ => VA_le ..
  | lose T' n => exact fun _ _ _ _ _ _ _ _ => Rat.le_trans (VA_never n ..) (V_bd ..).1
  | coin _ ih => intro h s t u κ r o H; rw [VA_coin]; exact E_mono_supp fun b hb => ih b hb h s t u κ r o H
  | @ask q k k' _ e ih =>
    intro h s t u κ r o H
    by_cases f : FairA cd h q
    · rw [VA_ask k f]; unfold VN V; rw [fair_ask k' f, runN, von_then]
      refine S q cd nk cm h _ _ s t u κ r o ⟨f, fun _ => VA_le .., fun _ _ _ _ => V_bd .., fun _ _ _ _ => Rat.le_refl,
        fun y _ _ _ _ => by dsimp only; rw [e y]; exact Rat.le_refl, fun a r s t u κ o H' => ?_⟩ H
      cases a <;> first | exact ih _ _ _ _ _ _ _ _ H' | exact VA_le ..
    · rw [VA_unfair k f]; exact (V_bd ..).1
theorem full_init (κ : Nat → Made K) : Full1 [] {} (fun _ => none) [] κ ({}, {}) {} := by
  have n : ∀ {m : KN K} {p : Prop}, Nm {} m → p := fun y => y.1.elim (fun z => nomatch z) fun z => absurd rfl z
  exact ⟨⟨⟨fun _ _ => n, nofun, fun _ _ => rfl, fun _ _ => n, nofun, nofun, fun _ _ _ y => absurd rfl y, fun _ => n,
      fun _ _ => ⟨fun y => absurd rfl y, n⟩, nofun, nofun, fun _ _ _ y => absurd rfl y, nofun, fun _ _ y => absurd rfl y, fun _ _ _ _ y => absurd rfl y⟩, fun _ => n⟩,
    ⟨D.HF.nil, nofun, fun _ y => absurd rfl y, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, fun _ => n, ⟨rfl, nofun⟩,
      fun _ _ _ _ _ _ _ => n, rfl⟩,
    ⟨⟨fun _ _ _ _ _ _ _ => n, fun _ _ y => absurd rfl y⟩, ⟨nofun, nofun, nofun⟩, fun _ _ y => absurd rfl y, fun _ _ y => absurd rfl y,
      fun _ y => absurd rfl y, fun _ => n, nofun⟩, nofun, rfl, rfl, fun _ => rfl, rfl, rfl⟩
theorem one_of (S : ∀ q, Step1 K q) : StmtOne K := fun ⟨c⟩ cd nk cm T T' ct => by
  have := one_run (cd := cd) (nk := nk) (cm := cm) S ct _ _ _ _ _ _ _ (full_init fun _ => ⟨(0, 0), c, fun _ => 0, fun _ => 0⟩)
  simp only [Dist.Pr, Prog.out, boxRA, E_map, E_bind, E_pure, id]
  exact this

end E2E.AK
