import Cost.Proof.Circuit.Trace
import Rime.Counted.Kept.Proof.Library.SoundValue
open Cost Cost.Kept
noncomputable section
namespace Rime.Counted.Kept.Library.Sound
open Classical Shared.Games Shared.GamesRime Common Cost.Val Cost.Circuit Cost.Circuit.Shape
variable {L : Lent} {a g : ℕ} {E : Library} {w w' : Table}

def Fit (L : Lent) (w : Table) : Prop := ∀ j t u v, L.out j t = some u → t.Holds v → ∀ r ∈ w (point j v), u.Holds r
def Total (L : Lent) (w : Table) : Prop := ∀ j t u v, L.out j t = some u → t.Holds v → ∃ r, w (point j v) = some r
def within (L : Lent) (w : Table) (j : Option ℕ) (t : Shape) (v : Val) : Val :=
  ((w (point j v)).filter fun _ => t.Holds v).getD (if h : ∃ p, ∀ u, L.out j t = some u → u.Holds p then h.choose else num 0)
theorem within_eq {j t v r} (s : Shape.Holds t v) (e : w (point j v) = some r) : within L w j t v = r := by simp [within, e, s, Option.filter]
theorem within_hold (F : Fit L w) (U : L.Full) : L.Hold (within L w) := fun j t u e v => by
  by_cases c : t.Holds v ∧ ∃ r, w (point j v) = some r
  · obtain ⟨s, r, q⟩ := c
    exact within_eq s q ▸ F j t u v e s r q
  have : (w (point j v)).filter (fun _ => t.Holds v) = none := by
    rw [Option.filter_eq_none_iff]; exact fun r q => by simpa using fun s => c ⟨s, r, q⟩
  rw [within, this, Option.getD_none]
  split_ifs with k
  · exact k.choose_spec u e
  · obtain ⟨p, hp⟩ := U j t u e
    exact (k ⟨p, fun _ e' => Option.some.inj (e.symm.trans e') ▸ hp⟩).elim
theorem value_seen (F : Fit L w) (U : L.Full) : ∀ {c : Code} {t : Shape} {z : Laid} {v : Val}, lay L a g c t = some z → t.Holds v →
    (∀ x ∈ Kept.value E w c v, x = seen L a g (within L w) cells c t v) ∧ (Total L w → ∃ x, Kept.value E w c v = some x) := by
  have H := within_hold F U
  intro c
  induction c with intro t z v h s
  | id | fst | snd | num => exact ⟨fun _ e => (Option.some.inj e).symm, fun _ => ⟨_, rfl⟩⟩
  | op o =>
    refine ⟨fun _ e => (Option.some.inj e).symm.trans ?_, fun _ => ⟨_, rfl⟩⟩
    obtain ⟨T, u, rfl, e, e', q⟩ | q := seen_op (L := L) (a := a) (g := g) (o := o) (t := t) <;> rw [q]
    have p : (Shape.table T u).Holds v.fst := e ▸ (sides' (lay_read h e e').1 s).1
    rw [← p.1]; rfl
  | ask =>
    obtain ⟨u, e, -⟩ := lay_call h
    rw [value_ask]; exact ⟨fun _ q => (within_eq (j := none) s q).symm, fun T => T _ _ _ _ e s⟩
  | keep j =>
    obtain ⟨u, e, -⟩ := lay_call h
    rw [value_keep]; exact ⟨fun _ q => (within_eq (j := some j) s q).symm, fun T => T _ _ _ _ e s⟩
  | pair c c' ih ih' =>
    obtain ⟨x, y, hx, hy, -⟩ := lay_pair h
    rw [value_pair]
    refine ⟨fun r e => ?_, fun T => ?_⟩
    · obtain ⟨p, e₁, e₂⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨q, e₃, rfl⟩ := Option.map_eq_some_iff.1 e₂
      exact congrArg₂ pair ((ih hx s).1 p e₁) ((ih' hy s).1 q e₃)
    · obtain ⟨p, e⟩ := (ih hx s).2 T; obtain ⟨q, e'⟩ := (ih' hy s).2 T
      exact ⟨_, by rw [e, e']; rfl⟩
  | comp c c' ih ih' =>
    obtain ⟨x, y, hx, hy, -⟩ := lay_comp h
    have k := ih hy (seen_holds H cells_reads hx s)
    rw [value_comp, seen, hx]
    refine ⟨fun r e => ?_, fun T => ?_⟩
    · obtain ⟨p, e₁, e₂⟩ := Option.bind_eq_some_iff.1 e
      obtain rfl := (ih' hx s).1 p e₁
      exact k.1 r e₂
    · obtain ⟨p, e⟩ := (ih' hx s).2 T
      obtain rfl := (ih' hx s).1 p e
      rw [e]; exact k.2 T
  | ite b c c' ib ih ih' =>
    obtain ⟨k, hk, K⟩ := lay_ite h
    have p := seen_holds H cells_reads hk s
    have go : (∀ x ∈ (if seen L a g (within L w) cells b t v = num 0 then Kept.value E w c' v else Kept.value E w c v),
        x = seen L a g (within L w) cells (.ite b c c') t v) ∧
        (Total L w → ∃ x, (if seen L a g (within L w) cells b t v = num 0 then Kept.value E w c' v else Kept.value E w c v) = some x) := by
      rw [seen]
      obtain ⟨_, _, _, x, y, -, hx, hy, -⟩ | ⟨y, q, hy, -⟩ | ⟨x, q, hx, -⟩ := K
      · split_ifs; exacts [ih' hy s, ih hx s]
      · rw [if_pos (q _ p), if_pos (q _ p)]; exact ih' hy s
      · rw [if_neg (q _ p), if_neg (q _ p)]; exact ih hx s
    rw [value_ite]
    refine ⟨fun r e => ?_, fun T => ?_⟩
    · obtain ⟨q, e₁, e₂⟩ := Option.bind_eq_some_iff.1 e
      obtain rfl := (ib hk s).1 q e₁
      exact go.1 r e₂
    · obtain ⟨q, e⟩ := (ib hk s).2 T
      obtain rfl := (ib hk s).1 q e
      rw [e]; exact go.2 T
  | _ => cases h
variable {c : Code} {t : Shape} {z : Laid} {v v' x x' : Val} {d : Need}
theorem value_holds (F : Fit L w) (U : L.Full) (h : lay L a g c t = some z) (s : t.Holds v) (e : Kept.value E w c v = some x) : z.out.Holds x :=
  (value_seen F U h s).1 x e ▸ seen_holds (within_hold F U) cells_reads h s
theorem value_traced (F : Fit L w) (F' : Fit L w') (U : L.Full) (h : lay L a g c t = some z) (s : t.Holds v) (s' : t.Holds v')
    (e : (z.back d).2.Same v v') (N : ∀ j t' u e, Spot.call j t' u e ∈ trace L a g c t d → ∀ k, t'.Holds k →
      Option.Rel e.Same (w (point j k)) (w' (point j k))) (q : Kept.value E w c v = some x) (q' : Kept.value E w' c v' = some x') : d.Same x x' := by
  rw [(value_seen F U h s).1 x q, (value_seen F' U h s').1 x' q']
  refine trace_back (within_hold F U) (within_hold F' U) cells_reads cells_reads h s s' (fun y hy => ?_) e
  rcases y with ⟨j, t', u, e⟩ | _
  · intro k p
    have := N j t' u e hy k p
    unfold within
    generalize w (point j k) = o, w' (point j k) = o' at this
    cases this with
    | none => exact .refl ..
    | some r => simpa [p, Option.filter] using r
  · exact fun _ => .refl ..
end Rime.Counted.Kept.Library.Sound
