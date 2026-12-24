import Frm.CmaAbs
namespace Frm.Ev
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In HX HY K Out A C A' C' Y α β : Type}

/-- **Weak chosen-message attack** on a deterministic signer sg: the messages ms are fixed before the key is drawn, B gets the
public key and their signatures, and wins on a message outside ms. -/
noncomputable def weak (gen : Dist K) (pub : K → Pb) (sg : K → In → Out) (vf : Pb → In → Out → Prog HX HY Bool) (uY : List HY)
    (ms : List In) (B : Pb → Table In Out → Prog HX HY (In × Out)) : Rat :=
  gen.E fun k => (((B (pub k) (ms.map fun m => (m, sg k m))).bind fun r =>
    if r.1 ∈ ms then .ret false else vf (pub k) r.1 r.2).run (lazy uY) []).Pr (·.1)
/-- The verifier that rejects the messages ms. -/
noncomputable def outside (ms : List In) (vf : Pb → In → Out → Prog HX HY Bool) (p : Pb) (m : In) (o : Out) : Prog HX HY Bool :=
  if m ∈ ms then .ret false else vf p m o
/-- T approves messages of ms only. -/
def Only (ms : List In) : Prog (SH Pt In HX ⊕ A) Y α → Prop
  | .ret _ => True
  | .ask q k => (∀ a, q = .inl (.approve a) → a.2.1 ∈ ms) ∧ ∀ b, Only ms (k b)
  | .coin _ k => ∀ b, Only ms (k b)
/-- One call of T, with signatures read from the table sigs. -/
noncomputable def weakImpl (pt : In → HX) (p : Pb) (sigs : Table In Out) (t : List (Appr Pt In) × List Pt) :
    TQ Pt In HX → Prog HX HY (TA Pt Pb In Out HY × (List (Appr Pt In) × List Pt))
  | .inl (.hash x) => (call x).map fun y => (.inl (.y y), t)
  | .inl (.approve a) => .ret (.inl .unit, (a :: t.1, t.2))
  | .inl (.key i) => .ret (.inl (.key (if i ∈ t.2 then some p else none)), t)
  | .inr (.hash x) => (call x).map fun y => (.inr (.y y), t)
  | .inr .appr => .ret (.inr (.appr t.1), t)
  | .inr .pub => .ret (.inr (.pub p), t)
  | .inr (.give i) => .ret (.inr .unit, (t.1, i :: t.2))
  | .inr (.eval m) => match look sigs m with
    | some o => (call (pt m)).map fun _ => (.inr (.out o), t)
    | none => Prog.fail
/-- **The adversary in the weak game**: it runs T once. -/
noncomputable def toWeak (pt : In → HX) (T : Prog (TQ Pt In HX) (TA Pt Pb In Out HY) (Pt × In × Out)) (p : Pb) (sigs : Table In Out) :
    Prog HX HY (In × Out) := (T.via (weakImpl pt p sigs) ([], [])).map fun r => r.1.2

variable {ms : List In}
theorem Only.bind {T : Prog (SH Pt In HX ⊕ A) Y α} {f : α → Prog (SH Pt In HX ⊕ A) Y β} (h : Only ms T) (k : ∀ x, Only ms (f x)) :
    Only ms (T.bind f) := by
  induction T with
  | ret x => exact k x
  | ask q c ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
  | coin d c ih => exact fun b => ih b (h b)
theorem only_inR {B : Type} (U : Prog A C α) : Only ms (inR U : Prog (SH Pt In HX ⊕ A) (B ⊕ C) α) := by
  induction U with
  | ret x => simp only [inR]; trivial
  | ask q c ih => simp only [inR]; exact ⟨nofun, fun b => by cases b with | inl _ => exact nofun | inr y => exact ih y⟩
  | coin d c ih => simp only [inR]; exact ih
theorem Only.absorb (S : Simu A' C' A C) {T : Prog (SH Pt In HX ⊕ A') (SB Pb HY ⊕ C') α} (h : Only ms T) : Only ms (S.absorb T) := by
  rw [absorb_eq]
  refine Only.bind ?_ fun _ => trivial
  generalize S.t0 = t
  induction T generalizing t with
  | ret x => trivial
  | ask q c ih =>
    refine Only.bind ?_ fun r => ih _ (h.2 _) _
    cases q with
    | inl q =>
      refine Only.bind ?_ fun _ => trivial
      simp only [call, inL]
      exact ⟨fun a e => h.1 a (by cases e; rfl), fun b => by cases b with | inl _ => trivial | inr _ => exact nofun⟩
    | inr q => exact (only_inR _).bind fun _ => trivial
  | coin d c ih => exact fun b => ih b (h b) t
theorem look_sigs (f : In → Out) {m : In} : ∀ {l : List In}, m ∈ l → look (l.map fun m => (m, f m)) m = some (f m)
  | a :: l, h => by
    simp only [List.map_cons, look]; split
    · next e => rw [e]
    · next e => exact look_sigs f ((List.mem_cons.1 h).resolve_left fun c => e c.symm)

variable (F : Alg K Pb In Out HX HY) (P : Pol Pt) (once : Bool) (uY : List HY) (vf : Pb → In → Out → Prog HX HY Bool)
  (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) {pt : In → HX} {sg : K → In → Out}
  (hF : ∀ k m τ G, ((F.eval k m).run (lazy uY) τ).E G = (lazy uY τ (pt m)).E fun r => G (sg k m, r.2))
include hP in
theorem signed_mem {l : List (Appr Pt In)} (hl : ∀ a ∈ l, a.2.1 ∈ ms) {m} (h : P.Signed once l m) : m ∈ ms := by
  obtain ⟨W, o, g⟩ := h
  cases once
  · obtain ⟨i, -, -, a⟩ := g; exact a.elim (hl _) (hl _)
  · obtain ⟨i, a, b⟩ := hP W o; exact (g i a b).elim (hl _) (hl _)
include hP hF
theorem weak_run (k : K) (T : Prog (TQ Pt In HX) (TA Pt Pb In Out HY) (Pt × In × Out)) (h : Only ms T) : ∀ l τ gv, (∀ a ∈ l, a.2.1 ∈ ms) →
    (T.run (wrap note (sS F P once uY)) (l, (k, τ, l, gv))).E (lastL F P once uY (outside ms vf)) ≤
      ((T.via (weakImpl pt (F.pub k) (ms.map fun m => (m, sg k m))) (l, gv)).run (lazy uY) τ).E fun r =>
        ((outside ms vf (F.pub k) r.1.1.2.1 r.1.1.2.2).run (lazy uY) r.2).E fun z => ind z.1 := by
  induction T with
  | ret o =>
    intro l τ gv _
    have := last_le F P once uY (outside ms vf) k o (l, (k, τ, l, gv)) ((l, gv), ([], τ)) ⟨rfl, rfl, rfl, rfl, nofun⟩
    simpa only [via, E_ret, lastR, List.not_mem_nil, if_false] using this
  | coin d c ih => intro l τ gv hl; simp only [via, E_coin]; exact E_mono _ fun b => ih b (h b) l τ gv hl
  | ask q c ih =>
    intro l τ gv hl
    rw [via, E_ask, E_run_bind, E_note]
    rcases q with (x | a | i) | (x | _ | _ | i | m)
    · rw [s_hashL]; simp only [weakImpl, E_run_map, E_call]; exact E_mono _ fun r => ih _ (h.2 _) l r.2 gv hl
    · rw [s_approve]; simp only [weakImpl, E_ret]
      exact ih _ (h.2 _) (a :: l) τ gv fun b hb => (List.mem_cons.1 hb).elim (fun e => e ▸ h.1 a rfl) (hl b)
    · rw [s_key]; simp only [weakImpl, E_ret]; exact ih _ (h.2 _) l τ gv hl
    · rw [s_hashR]; simp only [weakImpl, E_run_map, E_call]; exact E_mono _ fun r => ih _ (h.2 _) l r.2 gv hl
    · rw [s_appr]; simp only [weakImpl, E_ret]; exact ih _ (h.2 _) l τ gv hl
    · rw [s_pub]; simp only [weakImpl, E_ret]; exact ih _ (h.2 _) l τ gv hl
    · rw [s_give]; simp only [weakImpl, E_ret]; exact ih _ (h.2 _) l τ (i :: gv) hl
    · rw [s_eval]; split
      · next s =>
        simp only [weakImpl, look_sigs (sg k) (signed_mem P once hP hl s), E_run_map, E_call, hF]
        exact E_mono _ fun r => ih _ (h.2 _) l r.2 gv hl
      · exact E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
/-- **Weak attacks transfer.** If R realizes a deterministic signer, allowed sets have an honest member and T approves messages of
ms only, a forgery outside ms is one in the weak game. -/
theorem realizes_weak {δ : Rat} {R : Res (SH Pt In HX) (SB Pb HY) A C} {σ} (h : Realizes δ R σ (F.res P once uY)) {T} (hT : Only ms T) :
    forge P once (outside ms vf) R T ≤ weak F.gen F.pub sg vf uY ms (toWeak pt (σ.absorb T)) + δ := by
  refine ar_le (forge_mono P once _ h T) (forge_absorb P once _ σ _ T ▸ ?_)
  rw [forge_eq]
  refine E_mono _ fun k => Rat.le_trans (weak_run F P once uY vf hP hF k _ (hT.absorb σ) [] [] [] nofun) (le_of_eq' ?_)
  simp only [Pr, toWeak, E_run_bind, E_run_map, outside]

omit hP hF
/-- The weak game is lost on a message of ms, and on another message it is won as often as the verifier accepts. -/
theorem weak_pins (gen : Dist K) (pub : K → Pb) (sg : K → In → Out) (m : In) (o : Pb → Table In Out → Out) :
    (m ∈ ms → weak gen pub sg vf uY ms (fun p s => .ret (m, o p s)) = 0) ∧
    (m ∉ ms → weak gen pub sg vf uY ms (fun p s => .ret (m, o p s)) =
      gen.E fun k => ((vf (pub k) m (o (pub k) (ms.map fun m => (m, sg k m)))).run (lazy uY) []).Pr (·.1)) :=
  ⟨fun h => by simp only [weak, Prog.bind, if_pos h, Pr, E_ret, ind_false, E_zero], fun h => by simp only [weak, Prog.bind, if_neg h]⟩
end Frm.Ev
