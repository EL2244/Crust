import Sylvanite.Proof.Math.Passwords.RaidFreeLift
import Sylvanite.Proof.Math.Passwords.RaidCost
import Sylvanite.Proof.Math.Passwords.BridgeCostRun
import Sylvanite.Proof.Math.Passwords.LawsMore
import Sylvanite.Proof.Math.Passwords.Enc
/-! On cells the password is among the candidates, or is named, with probability at most `p`. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Uc Final.Model
open Harden (Par Bounded Setting)
variable [Channel]

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  (hard : Stretch → Bytes → Bytes → Bytes) {Leak α β : Type} {M : Model Bytes H} (S : Scheme Bytes H Leak)
  (X : Uc.Simulator M (ef.world ob blank) Leak) (ver : Bool) (π : Par) (shape : Bytes → Option Shape) (rates : Rate × Rate)

def inStr (w : Bytes) : Bytes := domain ++ frame "input" [w]
noncomputable def reads {G RG} (l : List Bytes) : (ef.model blank).Adv G RG (List Bytes) := l.mapM fun s => first num(digestBytes) <$> blk _ s

variable {hard S X ver π shape rates}

theorem run_reads {G RG ρ} {h : ∀ q : ((ef.model blank).E ⊕ Pw.X) ⊕ G, ρ → PMF (SumR (SumR (ef.model blank).RE (RX O)) RG q × ρ)}
    {f : Bytes → Block} (e : ∀ s t, h (.inl (.inr (.inl s))) t = PMF.pure (f s, t)) (l t) :
    (reads l).run h t = PMF.pure (l.map fun s => first num(digestBytes) (f s), t) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [reads, blk, alone, hon, Comp.subst_ask] at ih
    simp [reads, List.mapM_cons, blk, alone, hon, e, ih]

theorem free_hashes {a c qH q : ℕ} {w : M.E ⊕ Bytes → ℕ} (hx : Harden.XCost X a c w) {A : Adv M Leak Op Op.Ans α}
    (hA : Bounded A qH q w) :
    Hashes (A.sim (fstep hard S X ver π shape rates) ({}, [], X.init, {}, {})).prune (a * qH + (12 * c + 14) * q) := by
  refine (((Comp.SP.sim (w' := wt ef blank 1 0) (fit := fun _ _ => True) (fit' := fun _ _ => True)
    (fun s : GS ef ob blank X => s.1.Short ∧ Single s.2.2.2.1) (fun z s hs => ?_)
    (.of_cost ((hA.1.smul (1 * a)).add (Comp.Cost.smul (1 * (12 * c + 14) + 0 * 4) hA.2)))
    ⟨⟨by simp, by simp, by simp⟩, by simp [Single]⟩).prune.mono_weight (by rintro (x | x | x) <;> simp [wt])).mono
      (le_of_eq (by ring)))
  by_cases e : s.1.pw = none → ∀ D, z ≠ .inr (.inl (.draw D))
  · rw [fstep_eq e]; exact tstep_cost hard S ver shape rates π hx true false 1 0 z s hs
  · simp only [not_forall, not_not] at e
    obtain ⟨e, D, rfl⟩ := e
    rw [fstep, if_pos e]
    exact Comp.SP.pure' ⟨trivial, hs⟩

theorem free_guess {L : Loss} {a c qH q : ℕ} {A : Adv M Leak Op Op.Ans α} {b : Bool}
    {w : M.E ⊕ Bytes → ℕ} (h : Setting ef ob blank S X L a c w) (hA : Bounded A qH q w) (name : α → Option Bytes)
    (hg : π.g + 1 ≤ π.g' ∨ (π.g ≤ π.g' ∧ ∀ x, name x = none)) :
    Pr (runIdeal ef blank (top ef ob blank hard S X ver shape rates π true b A))
      (fun o => (¬ o.2.aux.spent ∧ ∃ w ∈ name o.1, o.2.1.pw.map Prod.snd = some w) ∨ ¬ o.2.aux.Good) ≤
      π.p + twinErr L π.g' (rtotal a c qH q) + (q : ℝ≥0∞) ^ 2 / 2 ^ 256 := by
  classical
  let free := A.sim (fstep hard S X ver π shape rates) ({}, [], X.init, {}, {})
  let find : (ef.model blank).Adv Empty (fun _ => Unit) (Unit × List Bytes) := wrap cellW free.prune [] >>= fun o =>
    (fun x => ((), [inStr x.1, inStr x.2])) <$> Comp.coin (two (o.1.2.1.pw.map Prod.fst))
  have t2 : rtotal a c qH q - 2 + 2 = rtotal a c qH q := Nat.sub_add_cancel (by unfold rtotal; nlinarith)
  have hf : Hashes find (rtotal a c qH q - 2) := by
    refine ((Comp.Cost.sim ?_ (free_hashes h.cost hA) _).bind (m := 0) fun _ => (Comp.Cost.coin _ _).map _).mono
      (Nat.le_sub_of_add_le (by unfold rtotal; nlinarith))
    rintro (z | z) _
    · exact (Comp.Cost.ask (R := SumR (SumR (ef.model blank).RE (RX O)) fun _ : Empty => Unit) (.inl z)).map _
    · exact .coin _ _
  have hc := coll_list h.laws (n := 2) hf
  rw [t2] at hc
  rw [runIdeal_eq, add_right_comm]
  refine le_rt (Privacy.Pr_le_one ..) hc fun δ h0 h1 => transfer_mul fun ω => ?_
  let C : Ctx ef blank := ctxOf ω q
  let g := Comp.compose (fstep hard S X ver π shape rates) (prodH C.g cellH)
  let s₀ : GS ef ob blank X × C.ρ × Cells := (({}, [], X.init, {}, {}), ctx0 ω q, [])
  let law (o : α × GS ef ob blank X × C.ρ × Cells) := o.2.1.1.pw.map Prod.fst
  let ts (o : α × GS ef ob blank X × C.ρ × Cells) : List (Bytes → Prop) :=
    (name o.1).toList.map (fun u w => w = u) ++ o.2.1.aux.cand.toList.map fun x w => inp C w = x
  let E (o : α × GS ef ob blank X × C.ρ × Cells) (w : Bytes) : Prop :=
    (∀ D ∈ law o, Dict π.g' π.p D) ∧ (ts o).length ≤ π.g' ∧ ∃ t ∈ ts o, t w
  have e2 : ef.ev blank ω (do
      let o ← find
      let ks ← o.2.mapM fun s => first num(digestBytes) <$> blk _ s
      pure (o, ks)) = (A.run g s₀).bind fun o => (two (law o)).map fun x =>
        (((), [inStr x.1, inStr x.2]), [inp C x.1, inp C x.2]) := by
    simp only [Effect.ev, find, free, Comp.run_bind, Comp.run_map, run_cellW, Comp.run_prune, PMF.bind_map, PMF.map_bind,
      Function.comp_def, Comp.run_sim, Comp.run_coin, PMF.bind_bind]
    refine congrArg₂ _ rfl (funext fun o => ?_)
    rw [← PMF.bind_pure_comp]
    refine congrArg₂ _ rfl (funext fun x => ?_)
    erw [run_reads C.fixed]
    simp [PMF.pure_map]; rfl
  have e3 : Ex (A.run g s₀) (fun o => (law o).elim 0 fun D => Pr D (E o)) ≤ (4 * δ)⁻¹ *
      Pr ((A.run g s₀).bind fun o => (two (law o)).map fun x =>
        (((), [inStr x.1, inStr x.2]), [inp C x.1, inp C x.2])) (fun r => r.1.2.length ≤ 2 ∧ Clash r.1.2 r.2) +
      (π.p + π.g' * δ) := by
    rw [pr_bind_ex, mul_comm, ← ex_mul_const]
    refine ex_le_add _ fun o _ => ?_
    rcases hl : law o with _ | D
    · exact zero_le
    by_cases hE : Dict π.g' π.p D ∧ (ts o).length ≤ π.g'
    swap
    · rw [Option.elim, pr_eq_zero]; · exact zero_le
      exact fun w _ z => hE ⟨z.1 D hl, z.2.1⟩
    refine (Privacy.Pr_mono _ fun w _ z => z.2.2).trans ((tests_le h0 h1 hE.1 hE.2).trans ?_)
    rw [mul_comm, Privacy.Pr_map]
    refine add_le_add (mul_le_mul_left (Privacy.Pr_mono _ ?_) _) le_rfl
    rintro x - ⟨ne, t, ht, y, z⟩
    rcases List.mem_append.1 ht with ht | ht <;> obtain ⟨u, -, rfl⟩ := List.mem_map.1 ht
    · exact (ne (y.trans z.symm)).elim
    · exact ⟨le_rfl, (_, _), .head _, (_, _), .tail _ (.head _),
        fun e => ne (by simpa using frame_same.1 (List.append_cancel_left e)), y.trans z.symm⟩
  rw [ev_cellW ω q, e2, run_top]
  simp only [PMF.map_comp, Privacy.Pr_map, Function.comp_def]
  refine le_trans ?_ ((add_le_add ((ghost_defer g drawOf law E A s₀).trans e3)
    (le_refl ((q : ℝ≥0∞) ^ 2 / 2 ^ 256))).trans_eq (by ring))
  rw [sq, mul_div_assoc]
  refine (free_lift hA b name ω).pr_le ?_
  rintro ⟨r, s, _⟩ ⟨r', ⟨s', t', L'⟩, d⟩ hc e
  obtain ⟨D, w, rfl, -, hD, -, hl, hcard, hit⟩ := hc e
  dsimp only at hl hcard hit ⊢
  refine ⟨D, w, rfl, hl, by simpa [law, hl] using hD, ?_, ?_⟩ <;> simp only [ts]
  · simp only [List.length_append, List.length_map, Finset.length_toList]
    rcases hg with hg | ⟨hg, hn⟩
    · have : (name r').toList.length ≤ 1 := by cases name r' <;> simp
      omega
    · simp only [hn, Option.toList_none, List.length_nil]; omega
  · rcases hit with hu | g
    · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem (a := w) (by simpa using hu)), rfl⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem (a := inp C w) (by simpa using g)), rfl⟩

end Sylvanite.Pw.Raid
