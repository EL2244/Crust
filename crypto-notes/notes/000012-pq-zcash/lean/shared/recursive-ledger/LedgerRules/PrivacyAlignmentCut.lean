import LedgerRules.BirthCut
import LedgerRules.ShowMatchedEntries
/-! The cut at the level of Cx: alignment, Cov, XM. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.DeliverySim
def Cx.cut (c : Cx) (E N E' N' : Nat → Prop) : Cx :=
  { c with X := c.X.cut E N, Y := c.Y.cut E' N', rh := fun r r' => c.rh r r' ∧ E r ∧ E' r', pf := fun r r' => c.pf r r' ∧ E r ∧ E' r', kf := fun _ _ => False
           lk := fun r j r' j' => c.lk r j r' j' ∧ E r ∧ E' r', cd := fun r j r' j' => c.cd r j r' j' ∧ E r ∧ E' r' }
variable {c : Cx} {E N E' N' : Nat → Prop}
theorem and_two {a e b a' e' b' : Prop} : (((a ∧ e) ∧ b) ∧ (a' ∧ e') ∧ b') = (((a ∧ b) ∧ a' ∧ b') ∧ e ∧ e') :=
  propext ⟨fun h => ⟨⟨⟨h.1.1.1, h.1.2⟩, h.2.1.1, h.2.2⟩, h.1.1.2, h.2.1.2⟩, fun h => ⟨⟨⟨h.1.1.1, h.2.1⟩, h.1.1.2⟩, ⟨h.1.2.1, h.2.2⟩, h.1.2.2⟩⟩
theorem and_three {a e b d a' e' b' d' : Prop} : ((((a ∧ e) ∧ b) ∧ d) ∧ ((a' ∧ e') ∧ b') ∧ d') = ((((a ∧ b) ∧ d) ∧ (a' ∧ b') ∧ d') ∧ e ∧ e') := by
  rw [and_assoc (b := b), and_assoc (b := b'), and_two, and_assoc (b := b), and_assoc (b := b')]
theorem halves {p p' q q' e e' : Prop} (a : e → e' → (p ↔ q)) (a' : e' → e → (p' ↔ q')) (b : p → e) (b' : p' → e') : (p ∧ p') = ((q ∧ q') ∧ e ∧ e') :=
  propext ⟨fun h => ⟨⟨(a (b h.1) (b' h.2)).1 h.1, (a' (b' h.2) (b h.1)).1 h.2⟩, b h.1, b' h.2⟩, fun h => ⟨(a h.2.1 h.2.2).2 h.1.1, (a' h.2.2 h.2.1).2 h.1.2⟩⟩
theorem hd_iff {a e b : Prop} (x : e) : (a ∧ e) ∧ b ↔ a ∧ b := and_congr_left' (and_iff_left x)
theorem fe_cut {r r'} (a : E r) (b : E' r') : (c.cut E N E' N').fe r r' ↔ c.fe r r' :=
  and_congr (and_iff_left a) (and_congr .rfl (and_congr .rfl (or_congr (exists_congr fun _ => and_congr (hd_iff a) (hd_iff b)) (or_congr (hd_iff a) .rfl))))
theorem cl_cut {r j r' j'} (a : E r) (b : E' r') : (c.cut E N E' N').cl r j r' j' ↔ c.cl r j r' j' :=
  and_congr .rfl (and_congr (hd_iff a) (imp_congr .rfl (and_congr (and_congr (fe_cut a b) (fe_cut (c := c.symm) b a)) .rfl)))
theorem al_cut : (c.cut E N E' N').al = c.al.cut E N E' N' := by
  simp only [Cx.al, Al.cut, Al.mk.injEq]
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_, rfl, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩ <;> funext
  · exact and_two
  · exact halves cl_cut (cl_cut (c := c.symm)) (·.2.1.1.2) (·.2.1.1.2)
  · exact halves (fun a b => or_congr (and_iff_left ⟨a, b⟩) (and_congr (hd_iff a) (and_congr (hd_iff b) .rfl)))
      (fun b a => or_congr (and_iff_left ⟨a, b⟩) (and_congr (hd_iff b) (and_congr (hd_iff a) .rfl))) (·.elim (·.2.1) (·.1.1.2)) (·.elim (·.2.2) (·.1.1.2))
  · exact and_three
  · exact and_two
  · exact halves fe_cut (fe_cut (c := c.symm)) (·.1.2) (·.1.2)
  · exact and_two
  · exact and_three
  · exact and_two
  · exact and_two
def Erl (E : Nat → Prop) (x : LEv) : Prop := ∀ p ∈ plans x, E p.f ∧ E p.me
theorem fee_cut {p p'} (h : Fee c p p') : Fee (c.cut E N E' N') p p' := fun u u' => by
  rw [al_cut]; exact ⟨h ⟨u.1.1, u.2⟩ ⟨u'.1.1, u'.2⟩, u.1.2, u'.1.2⟩
theorem foc_cut {f f'} (h : FoC c f f') (a : E f.p.f) (b : E' f'.p.f) : FoC (c.cut E N E' N') f f' := fun e => by
  obtain ⟨m, fe, F, A, sk, ff⟩ := h e
  have am : ∀ x y, AM c f f' x y → AM (c.cut E N E' N') f f' x y := fun x y k => ⟨k.1, k.2.1, fun t t' l l' s => by
    rw [al_cut]; exact ⟨k.2.2 t t' ⟨l.1.1, l.2⟩ ⟨l'.1.1, l'.2⟩ s, l.1.2, l'.1.2⟩⟩
  refine ⟨m, fe, fee_cut F, ⟨fun x k => (A.1 x k).imp fun y => .imp_right (am x y), fun o o' => MoveVerdicts.imp (A.2 o o') fun i _ j _ r => ?_⟩, sk,
    fun x y z => by rw [al_cut]; exact ⟨ff x y z, a, b⟩⟩
  unfold SlotM at r ⊢; generalize f.p.acts[i]? = x at r; generalize f'.p.acts[j]? = y at r
  cases x <;> cases y <;> first | exact r | exact am _ _ r
theorem stc_cut {s s'} (h : StC c s s') (a : ∀ f ∈ s.forms, E f.p.f) (b : ∀ f ∈ s'.forms, E' f.p.f) : StC (c.cut E N E' N') s s' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.imp fun f m f' m' k => ⟨k.1, foc_cut k.2 (a f m) (b f' m')⟩⟩
theorem ord_cut {p p'} (a : E p.me) (b : E' p'.me) (h : Ord (c.cut E N E' N') p p') : Ord c p p' :=
  h.imp_right fun k t t' m => k t t' (by rw [al_cut]; exact ⟨m, a, b⟩)
theorem cov_cut {x y} (h : Cov c x y) (a : Erl E x) (b : Erl E' y) : Cov (c.cut E N E' N') x y := by
  refine ⟨h.1, ?_⟩; have k := h.2
  cases x with
  | send t s => obtain ⟨_, _, rfl, k⟩ := k; exact ⟨_, _, rfl, stc_cut k (fun f m => (a _ (List.mem_map_of_mem m)).1) fun f m => (b _ (List.mem_map_of_mem m)).1⟩
  | block =>
    obtain ⟨_, _, _, _, rfl, p, k⟩ := k
    exact ⟨_, _, _, _, rfl, p, MoveVerdicts.imp k fun s m s' m' k => stc_cut k (fun f n => (a _ (List.mem_map_of_mem (List.mem_flatMap.2 ⟨s, m, n⟩))).1)
      fun f n => (b _ (List.mem_map_of_mem (List.mem_flatMap.2 ⟨s', m', n⟩))).1⟩
  | held => obtain ⟨_, rfl, k⟩ := k; exact ⟨_, rfl, k.imp fun f m f' m' k => foc_cut k (a _ (List.mem_map_of_mem m)).1 (b _ (List.mem_map_of_mem m')).1⟩
  | job =>
    obtain ⟨_, _, rfl, e, k⟩ := k; have a := (a _ (.head _)).2; have b := (b _ (.head _)).2
    exact ⟨_, _, rfl, e, fun O => let z := k (ord_cut a b O); ⟨by rw [al_cut]; exact ⟨z.1, a, b⟩, z.2⟩⟩
  | plan =>
    obtain ⟨_, _, _, rfl, m, A, F, k⟩ := k; have a := (a _ (.head _)).2; have b := (b _ (.head _)).2
    exact ⟨_, _, _, rfl, m, A, fun v => fee_cut (F v), fun n => ⟨(k n).1, fun O => let z := (k n).2 (ord_cut a b O); ⟨by rw [al_cut]; exact ⟨z.1, a, b⟩, z.2⟩⟩⟩
  | notes => obtain ⟨_, rfl, k⟩ := k; exact ⟨_, rfl, k.imp fun n _ m _ k s s' => by rw [al_cut]; exact ⟨k s.1 s'.1, s.2, s'.2⟩⟩
  | list =>
    obtain ⟨_, _, _, rfl, k⟩ := k
    exact ⟨_, _, _, rfl, fun v m => (k v m).imp fun _ => .imp_right fun q => MoveVerdicts.imp q fun _ _ _ _ r m m' e p q s s' l => by
      rw [al_cut]; exact ⟨r m m' e p q ⟨s.1.1, s.2⟩ ⟨s'.1.1, s'.2⟩ l, s.1.2, s'.1.2⟩⟩
  | _ => exact k
theorem xm_cut {s s' t t' : CoreLeakView.S} {z z' e e'} (h : XM c s s' z z' e e') (a : ∀ k r, e = .opened k r → (t.t.plan r).q = (s.t.plan r).q ∧ E (s.t.plan r).q.me)
    (b : ∀ k r, e' = .opened k r → (t'.t.plan r).q = (s'.t.plan r).q ∧ E' (s'.t.plan r).q.me) : XM (c.cut E N E' N') t t' z z' e e' := by
  cases e <;> cases e' <;> try exact h
  have a := a _ _ rfl; have b := b _ _ rfl
  unfold XM; dsimp only; rw [a.1, b.1]
  exact ⟨h.1, h.2.1, h.2.2.1, fun k => ⟨⟨(h.2.2.2 k).1, a.2, b.2⟩, (h.2.2.2 k).2⟩⟩
end LedgerRules.Priv.TallyMatch
