import Frm.ArrMain
namespace Frm.Arr
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
variable {Pt Pb In Sl X O HX HY A C A' C' : Type}

/-- It binds each slot to one input, which all honest members of an allowed set approved. -/
noncomputable def spendStep (P : Pol Pt) (t : Sl → Option In) : IA Pt In Sl HX A →
    Prog (IA Pt In Sl HX A) (IC Pt Pb In O HY C) (IC Pt Pb In O HY C × (Sl → Option In))
  | .inl (.bind a m) => .ask (.inl .appr) fun b => match b with
    | .inl (.appr l) => if t a = none ∧ P.Signed true l m then .ask (.inl (.bind a m)) fun b =>
        .ret (b, match b with | .inl (.bit true) => put t a (some m) | _ => t) else .ret (.inl (.bit false), t)
    | _ => Prog.fail
  | .inl (.opn a _) => match t a with
    | some m => .ask (.inl (.opn a m)) fun b => .ret (b, t)
    | none => .ret (.inl (.val none), t)
  | q => .ask q fun b => .ret (b, t)
noncomputable def spend (P : Pol Pt) (Pb Sl O HX HY A C : Type) :
    Simu (IA Pt In Sl HX A) (IC Pt Pb In O HY C) (IA Pt In Sl HX A) (IC Pt Pb In O HY C) := ⟨_, fun _ => none, spendStep P⟩
structure Spent (e : ESt Pt Pb In Sl X O) (t : Sl → Option In) (e' : ESt Pt Pb In Sl X O) : Prop where
  c : e.c = e'.c
  appr : e.appr = e'.appr
  held : e.held = e'.held
  free : ∀ a, t a = none → e.ph (a, none) = none ∧ ∀ m, e'.ph (a, some m) = none
  used : ∀ a m, t a = some m → ∃ vs, e.ph (a, none) = some (m, vs) ∧ e'.ph (a, some m) = some (m, vs)
theorem Spent.set {e : ESt Pt Pb In Sl X O} {t e'} (h : Spent e t e') (a m vs) :
    Spent { e with ph := put e.ph (a, none) (some (m, vs)) } (put t a (some m)) { e' with ph := put e'.ph (a, some m) (some (m, vs)) } := by
  have ne : ∀ {b : Sl} {x y : Option In}, b ≠ a → (b, x) ≠ (a, y) := fun n e => n (Prod.mk.inj e).1
  refine ⟨h.c, h.appr, h.held, fun b k => ?_, fun b m' k => ?_⟩ <;> by_cases c : b = a
  · rw [c, put_self] at k; cases k
  · rw [put_ne _ _ c] at k; simp only [put_ne _ _ (ne c)]; exact h.free b k
  · rw [c, put_self] at k; cases k; exact ⟨vs, by simp only [c, put_self], by simp only [c, put_self]⟩
  · rw [put_ne _ _ c] at k; simp only [put_ne _ _ (ne c)]; exact h.used b m' k
section
variable {Γ : Prg Pt Pb In Sl X O HX HY} {P : Pol Pt} {x0 : X} {uY : List HY} {S : Src Pt Pb X A C} {e e' : ESt Pt Pb In Sl X O} {t}
  (h : Spent e t e') (s : S.σ) (τ : Table HX HY)
include h
theorem spent_hon (q) (f : _ × Sum.ES Pt Pb In Sl X O HX HY S.σ → Rat) (f' : _ × ((Sl → Option In) × Sum.ES Pt Pb In Sl X O HX HY S.σ) → Rat)
    (H : ∀ a e t e' z, Spent e t e' → f (a, (e, z)) ≤ f' (a, (t, e', z))) :
    (Sum.idH S uY { Γ with once := true } P x0 (e, s, τ) q).E f ≤ (Sum.idH S uY Γ P x0 (e', s, τ) q).E fun r => f' (r.1, (t, r.2)) := by
  cases q with
  | hash x => simp only [Sum.idH_hash]; exact E_mono _ fun r => H _ _ _ _ _ h
  | approve x => simp only [Sum.idH_appr]; exact H _ _ _ _ _ ⟨h.c, congrArg (x :: ·) h.appr, h.held, h.free, h.used⟩
  | key i => simp only [Sum.idH_key, h.c]; exact E_mono _ fun r => H _ _ _ _ _ ⟨rfl, h.appr, h.held, h.free, h.used⟩
theorem spent_adv (ho : Γ.once = false) (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (q) (f : _ × Sum.ES Pt Pb In Sl X O HX HY S.σ → Rat)
    (f' : _ × ((Sl → Option In) × Sum.ES Pt Pb In Sl X O HX HY S.σ) → Rat) (H : ∀ a e t e' z, Spent e t e' → f (a, (e, z)) ≤ f' (a, (t, e', z))) :
    (Sum.idl S uY { Γ with once := true } P x0 (e, s, τ) q).E f ≤
      ((spendStep P t q).run (Sum.idl S uY Γ P x0) (e', s, τ)).E fun r => f' (r.1.1, (r.1.2, r.2)) := by
  have nm : ∀ a m, Γ.name a m = (a, some m) := fun a m => by simp [Prg.name, ho]
  have nm' : ∀ a m, ({ Γ with once := true } : Prg _ _ _ _ _ _ _ _).name a m = (a, none) := fun _ _ => rfl
  rcases q with (_ | ⟨i, g⟩ | ⟨a, m⟩ | ⟨a, m⟩) | q
  · simp only [spendStep, E_ask, E_ret, Sum.idl_net, Sum.exN, exec, h.appr]; exact H _ _ _ _ _ h
  · simp only [spendStep, E_ask, E_ret, Sum.idl_hold, Sum.heldE, h.c, h.held]
    exact E_mono _ fun r => H _ _ _ _ _ ⟨rfl, h.appr, rfl, h.free, h.used⟩
  · simp only [spendStep, E_ask, E_ret, Sum.idl_net, Sum.exN, exec, nm, nm']
    have rd : e.Ready { Γ with once := true } P a m ↔ P.Signed true e'.appr m ∧ e'.Ready Γ P a m := by
      unfold ESt.Ready; rw [h.c, h.appr, h.held, ho]
      exact ⟨fun ⟨p, W, a1, a2, ⟨V, ok, g⟩, a4⟩ => ⟨⟨V, ok, g⟩, p, W, a1, a2, ⟨V, ok, let ⟨i, x, y⟩ := hP V ok; ⟨i, x, y, g i x y⟩⟩, a4⟩,
        fun ⟨k, p, W, a1, a2, _, a4⟩ => ⟨p, W, a1, a2, k, a4⟩⟩
    by_cases k : t a = none ∧ P.Signed true e'.appr m
    · simp only [k, and_self, if_true, E_ask, E_ret, Sum.idl_net, Sum.exN, exec, nm, rd, (h.free a k.1).1, (h.free a k.1).2, true_and]
      split <;> simp only [E_ret]
      · exact H _ _ _ _ _ (h.set a m [])
      · exact H _ _ _ _ _ h
    · rw [if_neg k, if_neg fun z => k ⟨?_, (rd.1 z.2).1⟩, E_ret, E_ret]
      · exact H _ _ _ _ _ h
      · cases y : t a with
        | none => rfl
        | some m' => obtain ⟨_, w, _⟩ := h.used a m' y; rw [w] at z; cases z.1
  · cases y : t a with
    | none => simp only [spendStep, y, E_ret, Sum.idl_net, Sum.exN, exec, nm', (h.free a y).1]; exact H _ _ _ _ _ h
    | some m' =>
      obtain ⟨vs, w, w'⟩ := h.used a m' y
      simp only [spendStep, y, E_ask, E_ret, Sum.idl_net, Sum.exN, exec, nm, nm', w, w', h.c]
      cases pubs e'.c (Γ.G a) with
      | none => simp only [E_ret]; exact H _ _ _ _ _ h
      | some p =>
        simp only [E_run_map, Sum.E_lowR]
        refine E_mono _ fun r => ?_
        cases r.1 with
        | none => exact H _ _ _ _ _ h
        | some φ =>
          have := h.set a m' (vs ++ [φ (e'.c.val x0)])
          rw [show put t a (some m') = t from y ▸ put_id t a, h.c] at this
          exact H _ _ _ _ _ this
  · simp only [spendStep, E_ask, E_ret, Sum.idl_low]; exact E_mono _ fun r => H _ _ _ _ _ h
end
/-- **The ideal execution with one-time slots realizes the one with reusable slots**, if each allowed set has an honest member. -/
theorem once_reusable (Γ : Prg Pt Pb In Sl X O HX HY) (ho : Γ.once = false) (P : Pol Pt) (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false)
    (x0 : X) (uY : List HY) (S : Src Pt Pb X A C) :
    Realizes 0 (ideal { Γ with once := true } P x0 uY S) (spend P Pb Sl O HX HY A C) (ideal Γ P x0 uY S) := by
  refine Le.of_sim (R := ideal { Γ with once := true } P x0 uY S) (R' := (spend P Pb Sl O HX HY A C).on (ideal Γ P x0 uY S))
    (fun s s' => s.2 = s'.2.2 ∧ Spent s.1 s'.1 s'.2.1) (fun f f' hf _ => ?_) (fun ⟨e, s, τ⟩ ⟨t, e', _⟩ q ⟨h0, h⟩ f f' hf _ => ?_)
    fun ⟨e, s, τ⟩ ⟨t, e', _⟩ q ⟨h0, h⟩ f f' hf _ => ?_
  · exact le2 (E_map _ _ _) ((E_map _ _ _).trans (E_map _ _ _)) (E_mono _ fun z => hf (_, z) (_, _, z)
      ⟨rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩, nofun⟩)
  · cases h0
    exact Rat.le_trans (spent_hon h s τ q f f' fun a e t e' z k => hf a (e, z) (t, e', z) ⟨rfl, k⟩) (le_of_eq' (E_map _ _ _).symm)
  · cases h0
    exact Rat.le_trans (spent_adv h s τ ho hP q f f' fun a e t e' z k => hf a (e, z) (t, e', z) ⟨rfl, k⟩)
      (le_of_eq' (E_wrap (spendStep P) (Sum.idl S uY Γ P x0) t (e', s, τ) q f').symm)

variable {K : Type} [CommRing K] [Mod K X] [Mod K O] {a : Arr} {w : World a} {E : Env a K X O} {Γ : Prg (Fin a.N) Pb In Sl X O HX HY}
  {uY : List HY} {S : Src (Fin a.N) Pb X A C} {Y : Src (Fin a.N) Pb (Fin a.N → X) A' C'} {τ} {δ : Rat}
theorem honest_in (hT : a.f < a.T) (W) (h : (pol a w).ok W) : ∃ i ∈ W, (pol a w).cor i = false := by
  have c := honest_count (p := cor a w) (l := w.bad) h.1 fun _ k => of_decide_eq_true k
  have := h.2; have := w.few
  obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (l := W.filter fun i => !cor a w i) (by omega)
  exact ⟨j, (List.mem_filter.1 hj).1, show cor a w j = false by simpa using (List.mem_filter.1 hj).2⟩
/-- The systems with sums or conditional release do not read the kind of slot. -/
theorem build_once (hf : a.form = .sum ∨ a.form = .gated) (G : a.form = .gated → Gate a K In Sl X O E.pad) :
    build a w E { Γ with once := true } uY S Y τ G = build a w E Γ uY S Y τ G := by
  unfold build
  rcases hf with h | h
  · rw [dif_neg (by rw [h]; nofun), dif_neg (by rw [h]; nofun), h]; rfl
  · rw [dif_pos h, dif_pos h]; rfl
/-- **Sums and conditional release on reusable slots.** The system of a configuration for one-time slots, run with a program whose
slots are reusable, realizes the ideal execution of the reusable program with error `err a E δ`. A slot serves one input only. -/
theorem sums_reusable (hs : a.Secure) (hf : a.form = .sum ∨ a.form = .gated) (hT : a.f < a.T) (ho : Γ.once = false)
    (hΓ : Fits a K (Lin K) { Γ with once := true }) (hY : Realizes δ Y τ ((Lss.deal (sh a w E) (cor a w) 0).on S))
    (G : a.form = .gated → Gate a K In Sl X O E.pad)
    (hG : ∀ h, a.cls.masked = true → Steerable { Γ with once := true } (G h).kind 0 (G h).mask S) :
    let p := build a w E Γ uY S Y τ G
    Realizes (err a E δ) p.R (p.σ.comp (spend (pol a w) Pb Sl O HX HY A C)) (ideal Γ (target a w) 0 uY S) := by
  have t : target a w = pol a w := by unfold target; rcases hf with h | h <;> rw [h]
  have := Realizes.trans (arrangement_of_secure (uY := uY) hs hΓ hY G hG) (t ▸ once_reusable Γ ho (pol a w) (honest_in hT) 0 uY S)
  rw [Rat.add_zero, build_once hf] at this; exact t ▸ this

end Frm.Arr
