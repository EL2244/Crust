import Adaptive.JTop
import Adaptive.Model
import Adaptive.Side
import Model.AS.Stmt
import Moulin.LkTry
/-! The join for ends without the verifier, and tools for last calls. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {Z : Size} {ν : Nat} {γ : Rat}

/-- m bounds the queries of play and end; the last program costs what e commands cost. -/
theorem joined_last (hR : Refines code room Rep) (hB : Blind Rep) (hN : StmtCountA K) {α β τ : Type} {A : AdvA (Cmd XQ) α} (h : Within some W A Z ν γ)
    {f} {t₀ : τ} {I : Env → Orc.Pad → (Pt → Big) → _} (hI : ∀ E pad Ω, envLaw.Supp E → Orc.goodPads.Supp pad →
      Beside code room Rep E pad Ω Z.lim f (I E pad Ω) ∧ I E pad Ω W (start _) t₀ .init {}) (fin : α → State Lang.Store τ → Orc Bool) {m e : Nat}
    (hm : Budget (fun _ => 1) ((A.via ((over1 f).adaptive (step (codeMachine code))) (W, start _, t₀)).bind fun r => fin r.1 r.2) m)
    (lm : m ≤ 2 ^ 256) (last : Env → Orc.Pad → α → Shade → RCA β) {fin' : EndA K β} (hf : OnlyHA fin')
    (hl : ∀ pad o x, WithinA (last · pad o x) (2 ^ 32 * e) (2 ^ 32 * e) (2 * e) e)
    (he : ∀ E pad Ω o w t x h0 z b gs fs u v, envLaw.Supp E → Orc.goodPads.Supp pad → RelA code Rep E pad Ω w x h0 z b gs fs u v → u.le Z.lim →
      v ≤ Z.u → I E pad Ω x.W0 w t x.s z.s → (under Ω (onto (askE E pad) (fin o (x.W, w, t)))).E ind ≤
        (under Ω (endA Z E BorneA fin' (last E pad o x) z b)).E fun r => ind r.1 + ind (decide (Coll r.2.1.ro))) :
    JoinedA (chance ((over1 f).adaptive (step (codeMachine code))) (W, start _, t₀) fin A) W Z e (advLate code room W A last) fin' := by
  obtain ⟨hW, -, hq, hn, h0, h1, h2, h3, h4, h5⟩ := h
  have b := fun pad E => padA_within (room := room) hR.cost W A h0 h1 pad E
  refine .of (m := 0) (Rat.le_trans (to_ptA _ code W t₀ A (fun d => (hW d).1) _ hm) (Rat.le_trans (Rat.add_le_add_right.2 (times_le lm
    (to_typed hR hB hN (fun d => (hW d).1) hI A (n := Z.n) (e := 0) (Nat.le_refl _) h0 h1 h2 h3 h4 h5 fin last BorneA hf
      (fun E pad o x => ⟨(hl pad o x E).2.1, (hl pad o x E).2.2.1⟩) fun E pad Ω o w t x h0 z b gs fs u v hE hp r a _ =>
        he E pad Ω o w t x h0 z b gs fs u v hE hp r a))) (le_add_nn (by decide +kernel)))) (by unfold Size.all; omega) (Nat.zero_le _) fun E =>
    ⟨fun pad _ => ((b pad E).1.bind fun _ => (hl _ _ _ E).1).mono (by omega), fun pad _ => ((b pad E).2.1.bind fun _ => (hl _ _ _ E).2.1).mono (by omega),
     fun pad _ => ((b pad E).2.2.1.bind fun _ => (hl _ _ _ E).2.2.1).mono (by omega),
     fun pad _ => ((b pad E).2.2.2.bind fun _ => (hl _ _ _ E).2.2.2).mono (by omega)⟩
/-- An end that reads the state only. -/
theorem endA_one {β : Type} {E Ω} {fin : EndA K β} {o z} {b : BK} {p : Prop} [Decidable p] (e : fin E o z.U z.s = .ret (decide p))
    (h : ¬ Coll b.1.ro → BorneA z.U z.s ∧ p) : 1 ≤ (under Ω (endA Z E BorneA fin (.ret o) z b)).E fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  have one : ∀ v : Bool, v = true ∨ Coll b.1.ro → 1 ≤ ind v + ind (decide (Coll b.1.ro)) := fun v k => by
    have := ind_nonneg v; have := ind_nonneg (decide (Coll b.1.ro))
    rcases k with rfl | k
    · simp only [ind, if_true] at *; grind
    · rw [decide_eq_true k] at *; simp only [ind, if_true] at *; grind
  rw [endA, playA_ret, Prog.bind]
  dsimp only
  split
  · rw [e, AX.up, via, under_ret]
    exact one _ (Classical.or_iff_not_imp_right.2 fun c => decide_eq_true (h c).2)
  · next n => rw [via, under_ret]; exact one _ (.inr (Classical.byContradiction fun c => n (h c).1))
theorem mem_muted {U : Setup} {s : RWorld K} {P : RProc K} (m : P ∈ s.procs) (h : ¬ Cor U P.p) : P ∈ (AS.muted U s).procs :=
  List.mem_map.2 ⟨P, m, if_neg h⟩
theorem mem_stand {σ τ α : Type} {s : State σ τ} {h : α → Nat} {l : List α} {x : α} {Q} (m : x ∈ s.stand h l) (e : s.2.1.procs[h x]? = some Q) :
    Honest s.1 Q.who := by
  have := (List.mem_filter.1 m).2
  rw [e] at this; exact of_decide_eq_true this
theorem PartySlots.standing {O w x h0 z v} (s : PartySlots x h0 z v) (k : Kept code O w x) {p : Id} (h : Honest x.W p) : ¬ Cor z.U (party p) := fun c => by
  have := (s.cor p.1 (party p).2).symm.trans c
  rw [st_party_val k.fit h.1] at this
  exact h.2 (of_decide_eq_true this)
/-- The holders that are not corrupted are honest places of the model. -/
theorem Sits.good_two {hW : ∀ d, (W d).Fit} {β : Num → List Nat} {κ gk Ω b t Q P rid} (h : Sits W (setup W hW) Ω b t Q P rid) {r ns} (i : Q.In W Q.who r ns)
    (cor : ∀ (d : Num) (i : Fin 128), κ d.val i = decide (i.val ∈ β d)) :
    ∀ j ∈ Moulin.good (rebad W β) r, j ∈ (((setup W hW).recor κ gk).par P.hd).hon ((setup W hW).par P.hd).S := fun j m => by
  have F := facts hW h.hon h.started
  have eH : holders r.2.2.2 = P.hd.W.map (·.val) := by rw [← i.2.1, F.run.2.2.2.2]; exact (F.sign h.batch).1
  obtain ⟨k, m0, rfl⟩ := List.mem_map.1 m
  obtain ⟨m1, m2⟩ := List.mem_filter.1 m0
  rw [eH] at m1
  obtain ⟨q, m3, rfl⟩ := List.mem_map.1 m1
  rw [ofNat_old]
  exact List.mem_filter.2 ⟨List.mem_map_of_mem m3, by rw [F.honest_two cor (by rw [idOf_old, i.2.1]; exact of_decide_eq_true m2)]; rfl⟩
end Threshold.Moulin
