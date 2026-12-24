import Model.PW.ShutC
/-! Over the ideal pool the dealer needs the shown data only. -/
namespace E2E.PW.Su
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2
attribute [local irreducible] serveY batchDraw keyTab wsOf psiAns pickP rowsOf text Same iid finish form datOf shownOf

def Le (n : Nat) (O : Bytes → Y) (T T' : TP (AH × SD)) (m m' : Memo) : Prop := ∀ (f f' : (AH × SD) × Memo → Rat),
  (∀ a t u t' u', Rel (t, u) (t', u') → f ((a, t), u) ≤ f' ((a, t'), u')) → (∀ r, 0 ≤ f' r) →
    (T.run (st n O) m).E f ≤ (T'.run (st n O) m').E f'
variable {n : Nat} {O : Bytes → Y} {m m' : Memo} {α : Type}
theorem le_fail {T'} : Le n O Prog.fail T' m m' := fun _ _ _ h => by rw [E_run_fail]; exact E_nonneg _ h
theorem le_ret {a t t'} (h : Rel (t, m) (t', m')) : Le n O (.ret (a, t)) (.ret (a, t')) m m' := fun _ _ hf _ => by
  simp only [run, E_pure]; exact hf _ _ _ _ _ h
theorem le_bind {P : TP α} {K K'} (h : Free n O P) (hK : ∀ a, Le n O (K a) (K' a) m m') : Le n O (P.bind K) (P.bind K') m m' :=
  fun f f' hf h0 => by rw [E_run_bind, E_run_bind]; exact h.le fun a => hK a f f' hf h0
theorem le_map {P : TP α} {g g' : α → AH × SD} (h : Free n O P) (hg : ∀ a, Le n O (.ret (g a)) (.ret (g' a)) m m') :
    Le n O (P.map g) (P.map g') m m' := le_bind h hg
theorem le_coin (d : Dist α) {K K'} (hK : ∀ a, Le n O (K a) (K' a) m m') : Le n O (.coin d K) (.coin d K') m m' :=
  fun f f' hf h0 => by simp only [run, E_bind]; exact E_mono _ fun a => hK a f f' hf h0
theorem le_if {c : Prop} {i : Decidable c} {T T' S'} (h : c → Le n O T T' m m') : Le n O (@ite _ c i T Prog.fail) (@ite _ c i T' S') m m' := by
  by_cases q : c
  · rw [if_pos q, if_pos q]; exact h q
  · rw [if_neg q]; exact le_fail
theorem le_unless {c : Prop} {i : Decidable c} {T T' S'} (h : ¬ c → Le n O T T' m m') : Le n O (@ite _ c i Prog.fail T) (@ite _ c i S' T') m m' := by
  by_cases q : c
  · rw [if_pos q]; exact le_fail
  · rw [if_neg q, if_neg q]; exact h q
noncomputable def lateP (s : SD) (b : Nat) (B : HBat) (V : Views) (i : Id) (w : Job) : TP (AH × SD) :=
  match datAt s b w.codes with
  | some y => if ¬ w.Late then Prog.fail else (serveY B V b y i w).map fun r => (r.1, s.back b w.codes r.2)
  | none => Prog.fail

variable (hb : StBits) (hT : StText) {E : Env} {k : FKey} {s : SD} (v : Inv s) (h : Mem s m m')
section
variable {b : Nat} {B : HBat} {V : Views} {κ : Nat → List FP} (hB : s.bats[b]? = some B) (hV : s.rd b = some (V, κ)) (sh : Nat → Fq) (i : Id)
include hT v h hB hV in
theorem late_step (w : Job) : Le n O (lateP s b B V i w) (lateP (pubS s) b B V i w) m m' := by
  unfold lateP
  rw [dat_pub]
  cases e : datAt s b w.codes with
  | none => exact le_fail
  | some y =>
    refine le_unless fun c f f' hf _ => ?_
    obtain ⟨φ, u, -, p1, -, p3, p4⟩ := dat_get e
    obtain ⟨C, a, ok⟩ := v.rd b V κ hV
    rw [hB] at a; cases a
    rw [E_run_map, E_run_map]
    refine late_le hT (v.bat B (List.mem_of_getElem? hB)) ok ((v.ph φ p1).2 y p4) (h.both v e hB hV i)
      (f := fun r => f ((r.1.1, s.back b w.codes r.1.2), r.2)) (f' := fun r => f' ((r.1.1, (pubS s).back b w.codes r.1.2), r.2))
      (fun r => ?_) (fun r c l l' q => ?_) w rfl (nonces_le3 (p3 ▸ (v.ph φ p1).1)) (Classical.not_not.1 c)
    · exact hf _ _ _ _ _ (rel_back v h b w.codes r.2)
    · have k : Kept s ((b, phNo w.codes), i, c) l l' := ⟨w.codes, y, B, V, κ, rfl, e, hB, hV, q⟩
      exact hf _ _ _ _ _ (rel_back v (h.cons k) b w.codes r.2)
include v h in
theorem psi_step (I M) : Le n O (serve (srcV datOf) E k sh s b B V κ i (.psi I M)) (serve (srcV shownOf) E k sh (pubS s) b B V κ i (.psi I M)) m m' := by
  unfold serve
  dsimp only
  rw [at_pub, keys_pub]
  cases s.at b I with
  | some x => exact le_if fun _ => le_ret ⟨rfl, v, h⟩
  | none => exact le_unless fun c => le_map (free_coin _) fun er => le_ret (rel_add v h M er (Classical.not_not.1 c))
include hb v h in
theorem test_step (I cs) :
    Le n O (serve (srcV datOf) E k sh s b B V κ i (.test I cs)) (serve (srcV shownOf) E k sh (pubS s) b B V κ i (.test I cs)) m m' := by
  unfold serve
  dsimp only
  rw [at_pub]
  cases e : s.at b I with
  | none => exact le_fail
  | some x =>
    obtain ⟨⟨b0, I0, M0, er, y⟩, u⟩ := x
    refine le_bind (free_lift _) fun o => le_unless fun _ => ?_
    cases y with
    | some y => exact le_if fun _ => le_ret ⟨rfl, v, h⟩
    | none =>
      refine le_map (free_tb datOf b I) fun T => ?_
      dsimp only [srcV, toP]
      rw [shown_eq]
      exact le_ret (rel_set v h e rfl (hb ..))
end
include hb hT v h in
theorem step (q : QH) : Le n O (deal (srcV datOf) E k n s q) (deal (srcV shownOf) E k n (pubS s) q) m m' := by
  cases q with
  | hash x => exact le_map (free_lift _) fun _ => le_ret ⟨rfl, v, h⟩
  | kg q => exact le_coin _ fun _ => le_ret ⟨rfl, ⟨v.bat, v.rd, v.ph, v.one⟩, h⟩
  | sample f K H xk =>
    refine le_unless fun c => le_coin _ fun d => le_ret (rel_sample v h ?_)
    have c := Classical.not_not.1 c
    exact ⟨c.1, c.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1⟩
  | ready b V =>
    unfold deal
    dsimp only
    rw [show (pubS s).bats = s.bats from rfl]
    cases hB : s.bats[b]? with
    | none => exact le_fail
    | some B =>
      refine le_unless fun c => le_coin _ fun κ => ?_
      have c := Classical.not_not.1 c
      exact le_ret (rel_ready v h κ hB c.1 c.2)
  | job b i w =>
    unfold deal
    dsimp only
    rw [show (pubS s).bats = s.bats from rfl, show (pubS s).rd = s.rd from rfl, show (pubS s).kr = s.kr from rfl]
    cases hB : s.bats[b]? with
    | none => exact le_fail
    | some B =>
      cases hV : s.rd b with
      | none => exact le_fail
      | some x =>
        cases s.kr.e with
        | none => exact le_fail
        | some sh =>
          refine le_if fun _ => ?_
          cases w with
          | psi I M => exact psi_step v h sh i I M
          | test I cs => exact test_step hb v h sh i I cs
          | row I => exact late_step hT v h hB hV i (.row I)
          | part I j => exact late_step hT v h hB hV i (.part I j)
          | encResp I g => exact late_step hT v h hB hV i (.encResp I g)
          | key I g z => exact late_step hT v h hB hV i (.key I g z)
          | chk I j ys => exact late_step hT v h hB hV i (.chk I j ys)
theorem rel_init : Rel ({}, []) ({}, []) :=
  ⟨rfl, ⟨fun _ a => absurd a List.not_mem_nil, fun _ _ _ a => (by cases a), fun _ a => absurd a List.not_mem_nil,
    fun _ a => absurd a List.not_mem_nil⟩, fun _ => .inl ⟨rfl, rfl⟩⟩
theorem ideal_eq (dat) (E : Env) (k : FKey) (A : AdvH) : (under O (idealV dat E k n A)).E ind =
    (A.run (wrap (deal (srcV dat) E k n) (st n O)) ({}, [])).E fun r => (under O (finish E k r.2.1.kr r.1 r.2.1.msgs)).E ind := by
  rw [← E_run_via]
  unfold idealV TPool.idealGame play
  rw [under_map, under_via, E_run_bind]
  exact E_congr _ fun r => run_lift ..
end E2E.PW.Su

namespace E2E.PW
open Skel Skel.U Skel.Dist Skel.Prog PF2 Su
theorem toShut : StShut := fun hb hT E k n A O => by
  rw [ideal_eq, ideal_eq]
  refine run_sim Rel (fun z z' q r f f' hf h0 => ?_) A _ _ rel_init _ _
    (fun o t t' r => by rw [r.1]; exact Rat.le_refl) fun _ => E_nonneg _ ind_nonneg
  unfold wrap
  rw [E_map, E_map, r.1]
  exact step hb hT r.2.1 r.2.2 q _ _ (fun a t u t' u' c => hf a (t, u) (t', u') c) fun _ => h0 _

end E2E.PW
