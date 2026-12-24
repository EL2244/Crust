import Sylvanite.Proof.Math.Passwords.HardenRogueInv
import Sylvanite.Proof.Math.Passwords.BridgeCostHarden
import Sylvanite.Proof.Math.Passwords.Meter
import Sylvanite.Proof.Math.Passwords.Rom
import Sylvanite.Proof.Math.Passwords.Qrom
import Sylvanite.Proof.Math.Final.ClientDefs
/-! Binding of hardening records, for any scheme. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Sylvanite.Comp

/-- A program of cost `T` finds a string whose hash lies in a set of density at most `lam` with probability at
most `loss T lam`. -/
def SearchB (M : Model Bytes H) (loss : ℕ → ℝ≥0∞ → ℝ≥0∞) : Prop :=
  ∀ (good : Bytes → Block → Prop) (lam : ℝ≥0∞), (∀ s, Pr (PMF.uniformOfFintype Block) (good s) ≤ lam) →
    ∀ (c : M.Prog Bytes) (T : ℕ), c.Cost (Sum.elim M.cost fun _ => 1) T →
      Pr (M.run (c >>= fun s => hon (.query s fun b => .pure (s, b)))) (fun o => good o.1 o.2) ≤ loss T lam

theorem searchB_rom : SearchB (rom Bytes H) Loss.rom.search := fun good lam hg c T hc => by
  have := out_search (R := H) (ι := id) Function.injective_id good hg (c := plain c) (T := T) (Cost.subst (by
    rintro (e | q); exacts [e.elim, Cost.ask (w := fun _ => 1) q]) hc)
  rw [rom_run]
  refine le_of_eq_of_le ?_ this
  unfold plain
  erw [subst_bind, out_bind, out_bind, pr_bind_ex, pr_bind_ex]
  refine ex_congr _ fun o _ => ?_
  erw [out_query, out_query, pr_bind_ex, pr_bind_ex]
  refine ex_congr _ fun o _ => ?_
  erw [out_pure, out_pure, Privacy.Pr_pure, Privacy.Pr_pure]

theorem searchB_qrom (M : Quantum.Reg Bytes) : SearchB (qrom H M) Loss.qrom.search := fun good lam hg c T hc =>
  (qrom_hit (R := H) (bad := good) hg (c := c) (hc.mono_weight (by rintro ((_ | _) | _) <;> exact le_rfl)) id
    (fun s b => (s, b)) fun _ _ e => e).trans_eq (by push_cast; rfl)

theorem _root_.Sylvanite.Comp.SP.sim_le {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {w fit w' fit'}
    {h : ∀ q, σ → Comp Q' R' (R q × σ)} {B : ℕ} (hh : ∀ q s, w q ≤ B → SP w' fit' (fun o => fit q o.1) (h q s) (w q))
    {P : α → Prop} {c : Comp Q R α} {n} (hc : SP w fit P c n) (hn : n ≤ B) (s) :
    SP w' fit' (fun o => P o.1) (c.sim h s) n := by
  induction c generalizing n s with
  | pure a => exact hc
  | query q k ih => exact (hh q s (hc.1.trans hn)).bind (fun o e => ih _ (hc.2 _ e) (by omega) _) hc.1
  | sample p k ih => exact fun b e => ih b (hc b e) hn s

namespace Harden
variable {Leak : Type} (S : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes) {M : Model Bytes H}
  (shape : Bytes → Option Shape)

abbrev Noted (Leak : Type) := List Leak × List (Bytes × Block)

def mark {K St SK} : ∀ q : Call K St SK, q.Ans → List (Bytes × Block) → List (Bytes × Block)
  | .block b, r, l => (domain ++ b, r) :: l
  | _, _, l => l

/-- The real calls, with a list of the parties' hashes. -/
noncomputable def noting (q : Call S.CK S.St S.SK) (s : Noted Leak) : Comp Bytes H (q.Ans × Noted Leak) :=
  (fun o => (o.1, o.2, mark q o.1 s.2)) <$> world S hard q s.1

noncomputable def shopStep : ∀ q : (M.E ⊕ Bytes) ⊕ (Rogue ⊕ Unit), Shop S.CK S.St × Noted Leak →
    M.Prog (SumR (SumR M.RE H) (SumR Rogue.Ans fun _ => List Leak) q × (Shop S.CK S.St × Noted Leak))
  | .inl q, s => (·, s) <$> Comp.ask q
  | .inr (.inl q), s => hon ((fun o => (o.1.1, o.1.2, o.2)) <$> (s.1.step shape q).sim (noting S hard) s.2)
  | .inr (.inr _), s => .pure (s.2.1, s)

noncomputable def shopRun (A : Adv M Leak Rogue Rogue.Ans Unit) : M.Prog (Shop S.CK S.St × Noted Leak) :=
  Prod.snd <$> A.sim (shopStep S hard shape) ({}, [], [])

theorem play_eq (win) (A : Adv M Leak Rogue Rogue.Ans Unit) :
    (rogue shape win).play S hard A = M.run ((fun o => win o.1) <$> shopRun S hard shape A) := by
  refine congrArg M.run (Bis.eq ?_)
  rw [shopRun, Functor.map_map]
  refine Bis.map (c := A.sim _ (({} : Shop S.CK S.St), [])) (Bis.sim (fun (a : Shop S.CK S.St × List Leak)
    (b : Shop S.CK S.St × Noted Leak) => a = (b.1, b.2.1)) ?_ A rfl) ?_
  · rintro (q | q | q) _ s rfl
    · exact Bis.both _ fun _ => ⟨rfl, rfl⟩
    · refine Bis.subst ?_ _
      refine (Bis.sim (fun (a : List Leak) (b : Noted Leak) => a = b.1) ?_ _ rfl).map ?_
      · rintro q _ s rfl
        simpa [noting] using Bis.both (Ψ := fun o (o' : q.Ans × Noted Leak) => o.1 = o'.1 ∧ o.2 = o'.2.1) (world S hard q s.1)
          (f := id) (f' := fun o => (o.1, o.2, mark q o.1 s.2)) fun _ => ⟨rfl, rfl⟩
      · rintro a b ⟨e, e'⟩; exact ⟨congrArg Prod.fst e, Prod.ext (congrArg Prod.snd e) e'⟩
    · exact .pure ⟨rfl, rfl⟩
  · rintro a b ⟨-, e⟩; rw [e]; rfl

def real (f : Bytes → Block) : Contract S.CK S.St (Noted Leak) where
  f s := f (domain ++ s)
  hard := hard
  seen w s := (domain ++ s, f (domain ++ s)) ∈ w.2
  key _ _ _ := True
  st _ _ _ _ _ := True
  out _ _ _ _ := True

def fits (f : Bytes → Block) : ∀ q : M.E ⊕ Bytes, SumR M.RE H q → Prop | .inl _, _ => True | .inr s, r => r = f s

theorem shopRun_inv (f) (A : Adv M Leak Rogue Rogue.Ans Unit) : SP (fun _ => 0) (fits f)
    (fun o => (real S hard f).Inv o.1 o.2 ∧ ∀ e ∈ o.2.2, e.2 = f e.1) (shopRun S hard shape A) 0 := by
  refine SP.map (SP.sim (w := fun _ => 0) (fit := fun _ _ => True) (fun s : Shop S.CK S.St × Noted Leak =>
    (real S hard f).Inv s.1 s.2 ∧ ∀ e ∈ s.2.2, e.2 = f e.1) ?_ (.of_cost (Cost.zero A))
    ⟨Contract.inv_init, by simp⟩) fun _ e => e.2
  rintro (q | q | q) s h
  · exact SP.map (SP.ask _) fun _ _ => ⟨trivial, h⟩
  · refine SP.subst (w := fun _ => 0) (fit := fun s r => r = f s) (fun s => SP.ask (fit := fits f) (.inr s)) ?_
    refine SP.map (Contract.WP.sound (fun w => ∀ e ∈ w.2, e.2 = f e.1) ?_ (Contract.step_wp shape q h.1) h.2)
      fun _ e => ⟨trivial, e⟩
    intro q w _ hw
    have R : ∀ l, (real S hard f).Le w (l, w.2) := fun _ => ⟨fun _ => id, fun _ _ => id, fun _ _ _ _ => id⟩
    rcases q with b | n | _ | q
    · exact ⟨le_rfl, fun _ e => ⟨⟨fun _ m => .tail _ m, fun _ _ => id, fun _ _ _ _ => id⟩,
        ⟨e, by subst e; exact .head _⟩, List.forall_mem_cons.2 ⟨e, hw⟩⟩⟩
    · exact SP.map (SP.map (SP.coin _) (T := fun o : Bytes × List Leak => o.1.length = n) (n := 0) fun _ e => length_bytes e) fun _ e => ⟨R _, e, hw⟩
    · exact ⟨R _, rfl, hw⟩
    · exact SP.map (.of_cost (Cost.zero _)) fun _ _ => ⟨R _, by cases q <;> simp [Contract.Gives, real], hw⟩
  · exact And.intro trivial h

theorem shopRun_cost {cL cB cF qH q : ℕ} (hS : S.ClientCosts cL cB cF) {A : Adv M Leak Rogue Rogue.Ans Unit}
    (hH : Hashes A qH) (hq : Calls A (Sum.elim (fun _ => 1) fun _ => 0) q) :
    SCost (Sum.elim M.cost fun _ => 1) (shopRun S hard shape A) (qH + (cL + 2 * cB + 2 * cF + 4) * q) := by
  set B := cL + 2 * cB + 2 * cF + 4
  let a : Price := { block := 1, load := cL, start := cB, fin := cF, gen := B + 1, eval := B + 1 }
  refine SP.map (SP.sim (fit := fun _ _ => True) (fun s : Shop S.CK S.St × Noted Leak => s.1.Small) ?_
    (.of_cost (hH.add (hq.smul B))) ⟨by simp, by simp⟩) fun _ _ => trivial
  rintro (q | q | q) s h
  · exact SP.map (SP.ask _) (fun _ _ => ⟨trivial, h⟩) (by simp)
  · have le : q.cost a ≤ B := by cases q <;> simp [Rogue.cost, a, B] <;> omega
    have le' : q.cost a ≤ 0 + B * 1 := by omega
    refine SP.subst (n := 0 + B * 1) (w := fun _ => 1) (fit := fun _ _ => True) (fun s => SP.ask (w := Sum.elim M.cost fun _ => 1) (Sum.inr s)) ?_
    refine SP.mono (n := q.cost a) ?_ (fun _ => id) le'
    refine SP.map (SP.sim_le (fit' := fun _ _ => True) (B := B) ?_ (Shop.step_cost shape q h) le s.2)
      (fun _ e => ⟨trivial, e⟩) le_rfl
    rintro (b | n | _ | _ | _ | _ | _ | _ | _) s hb
    · exact SP.map (SP.map (SP.ask _) (T := fun _ => True) (fun _ _ => trivial) le_rfl) (fun _ _ => trivial) le_rfl
    · exact SP.map (SP.map (SP.coin _) (T := fun o : Bytes × List Leak => o.1.length = n) (n := 0) fun _ e => length_bytes e) fun _ e => e
    · trivial
    · exact absurd hb (Nat.not_succ_le_self _)
    · trivial
    · exact absurd hb (Nat.not_succ_le_self _)
    · exact SP.map (.of_cost ((hS.validate ..).map _)) (fun _ _ => trivial) le_rfl
    · exact SP.map (.of_cost ((hS.blind ..).map _)) (fun _ _ => trivial) le_rfl
    · exact SP.map (.of_cost ((hS.finalize ..).map _)) (fun _ _ => trivial) le_rfl
  · exact And.intro trivial h

open Classical in
noncomputable def pair (l : List (Bytes × Block)) : Bytes × Bytes :=
  if h : ∃ p : Bytes × Bytes, ∃ a b, (p.1, a) ∈ l ∧ (p.2, b) ∈ l ∧ p.1 ≠ p.2 ∧ first num(digestBytes) a = first num(digestBytes) b then h.choose else ([], [])
open Classical in
noncomputable def zero (l : List (Bytes × Block)) : Bytes :=
  if h : ∃ s a, (s, a) ∈ l ∧ first num(digestBytes) a = List.replicate num(digestBytes) 0 then h.choose else []

/-- **Binding.** For any scheme and service, a record stands for one tenant, account, password and data key, and a
check without a record fails, up to a collision and a preimage of zero. -/
theorem binding_le {ok} (hM : M.Pointwise ok) {coll search} (hc : CollB M coll) (hs : SearchB M search)
    {cL cB cF qH q : ℕ} (hS : S.ClientCosts cL cB cF) {A : Adv M Leak Rogue Rogue.Ans Unit}
    (hH : Hashes A qH) (hq : Calls A (Sum.elim (fun _ => 1) fun _ => 0) q) :
    (binding shape).play S hard A true ≤ coll (qH + (cL + 2 * cB + 2 * cF + 4) * q) +
      search (qH + (cL + 2 * cB + 2 * cF + 4) * q) (1 / 2 ^ num(digestBits)) := by
  have c := (shopRun_cost S hard shape hS hH hq).prune
  refine le_trans ?_ (add_le_add (hc _ _ (c.map fun o => pair o.2.2))
    (hs (fun _ b => first num(digestBytes) b = List.replicate num(digestBytes) 0) _ (fun _ => pr_first (by decide) _) _ _ (c.map fun o => zero o.2.2)))
  rw [binding, play_eq, ← pr_true_eq]
  refine (hM.pr_le_add (ε := 0) fun f _ τ e t => ?_).trans_eq (add_zero _)
  have I := SP.run (h := (M.at f e t).step) (shopRun_inv S hard shape f A) (by
    rintro (x | s) u o ho
    · trivial
    · simp at ho; rw [ho]; rfl) t
  simp only [Model.run, PMF.pure_bind, map_def, bind_assoc', run_bind, Comp.run_prune, PMF.map_bind, pr_bind_ex, add_zero]
  rw [← ex_add]
  refine ex_mono _ fun o ho => ?_
  obtain ⟨inv, con⟩ := I o ho
  by_cases b : (binding shape).judge (SK := S.SK) () o.1.1 = true
  swap
  · refine (pr_eq_zero fun x hx => ?_).trans_le zero_le
    erw [run_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hx
    exact hx ▸ b
  refine (Privacy.Pr_le_one ..).trans ?_
  rcases inv.binding b with ⟨a, a', m, m', d, c⟩ | ⟨a, m, c⟩
  · have h : ∃ p : Bytes × Bytes, ∃ a b, (p.1, a) ∈ o.1.2.2 ∧ (p.2, b) ∈ o.1.2.2 ∧ p.1 ≠ p.2 ∧ first num(digestBytes) a = first num(digestBytes) b :=
      ⟨(_, _), _, _, m, m', by simpa using d, c⟩
    obtain ⟨x, y, m, m', d, c⟩ := h.choose_spec
    refine le_add_right (ge_of_eq ?_)
    rw [show x = f h.choose.1 from con _ m, show y = f h.choose.2 from con _ m'] at c
    erw [run_pure, ex_pure]
    rw [← show pair o.1.2.2 = h.choose from dif_pos h] at d c
    simp [hon, ex_pure, d, c, PMF.pure_map, Comp.ask, Comp.subst]
  · have h : ∃ s a, (s, a) ∈ o.1.2.2 ∧ first num(digestBytes) a = List.replicate num(digestBytes) 0 := ⟨_, _, m, c⟩
    obtain ⟨x, m, c⟩ := h.choose_spec
    refine le_add_left (ge_of_eq ?_)
    rw [show x = f h.choose from con _ m] at c
    erw [run_pure, ex_pure]
    rw [← show zero o.1.2.2 = h.choose from dif_pos h] at c
    simp [-List.reduceReplicate, hon, c, Comp.bind, PMF.pure_map, Comp.ask, Comp.subst]

end Harden
end Sylvanite.Pw
