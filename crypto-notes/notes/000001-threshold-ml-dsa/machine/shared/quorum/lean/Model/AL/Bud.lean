import Model.AL.Walk
/-! Budgets of the parties, and the sum over the key generations. -/
namespace E2E.AL
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E.PG

theorem liftA_bud {c : VQA → Nat} {α : Type} (N : Nat × Nat) {T : Prog VQ VA α} {n : Nat} (h : Budget (fun x => c (.q x N)) T n) :
    Budget c (liftA N T) n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih =>
    simp only [liftA]
    refine ⟨h.1, fun r => ?_⟩
    cases r with
    | a y => exact ih y (h.2 y)
    | opened => exact budget_fail _ _
  | coin d k ih => exact fun x hx => ih x (h x hx)
theorem out_bud {c : VQ → Nat} {b n : Nat} {q : VQ} (hq : c q ≤ b) {k : RunOut → CP} (h : ∀ o, Budget c (k o) n) :
    Budget c (askOut q k) (b + n) :=
  ⟨by omega, fun r => by
    cases r with
    | out o => exact (h o).mono (by omega)
    | _ => exact budget_fail _ _⟩
/-- a for a call of H, L a + b for a string, b for each other call but the last. -/
structure Cost (c : VQA → Nat) (L a b : Nat) : Prop where
  at' : ∀ N n i, LighterL (fun x => c (.q x N)) L a b n i
  new : ∀ N R, c (.q (.new R) N) ≤ b
  join : ∀ N n i l k p, c (.q (.join n i l k p) N) ≤ b
  peek : ∀ N n i l k, c (.q (.peek n i l k) N) ≤ b
  corruption : ∀ pl ps, c (.corruption pl ps) ≤ 2 * b
section
variable {c : VQA → Nat} {L a b : Nat} (H : Cost c L a b) (hL : 101 ≤ L)
include H hL
theorem ctrl1_bud (N : Nat × Nat) (U : Setup) (cap : Caps) (E : Env) (named : Bool) (s : World) (x : Cmd) :
    Budget (fun x => c (.q x N)) (ctrl1 U cap E named s x) (a * x.isHash + (L * a + 2 * b) * x.isMsg) := by
  by_cases ho : Opens' x
  case neg => exact (walkL U cap E named s x _ L a b hL ho (H.at' N 0 0).hash fun P n _ _ _ => H.at' N n P.i).budget
  have two : ∀ R (T : CP), Budget (fun x => c (.q x N)) T (b + 0) → Budget (fun x => c (.q x N)) (.ask (.new R) fun _ => T) (b + b) :=
    fun R T h => have := H.new N R; ⟨by dsimp only; omega, fun _ => h.mono (by dsimp only; omega)⟩
  refine bud_ite (fun _ => trivial) fun _ => ?_
  cases x with
  | peek hd name ns i link known =>
    refine Budget.mono (n := b + b) ?_ (by simp [Cmd.isMsg]; omega)
    simp only [ctrl, preview]
    refine bud_ite (fun _ => trivial) fun _ => ?_
    split
    · exact out_bud (H.peek ..) fun _ => trivial
    · exact bud_ite (fun _ => budget_fail _ _) fun _ => two _ _ (out_bud (H.peek ..) fun _ => trivial)
  | first h ns intact known =>
    refine Budget.mono (n := b + b) ?_ (by simp [Cmd.isMsg]; omega)
    simp only [ctrl]; split
    · refine bud_ite (fun _ => trivial) fun _ => bud_ite (fun _ => trivial) fun _ => ?_
      split
      · exact out_bud (H.join ..) fun _ => trivial
      · exact bud_ite (fun _ => budget_fail _ _) fun _ => two _ _ (out_bud (H.join ..) fun _ => trivial)
    · trivial
  | _ => exact ho.elim
theorem ctrlA_bud (cap : Caps) (E : Env) (named : Bool) (z : Setup × World) (x : CmdA) :
    Budget c (ctrlA cap E named z x) (a * x.isHash + (L * a + 2 * b) * x.isMsg) := by
  cases x with
  | c x => exact bud_map (liftA_bud _ (ctrl1_bud H hL ..)) _
  | corrupt D i =>
    refine ⟨Nat.le_trans (H.corruption ..) (by simp [CmdA.isMsg]; omega), fun r => ?_⟩
    cases r with
    | a => exact budget_fail _ _
    | opened => trivial
/-- For any end that costs at most g. -/
theorem progA_bud (U : Setup) (cap : Caps) (named : Bool) (E : Env) {α : Type} (A : AdvA α) (fin : FinA α) {g qH qM : Nat}
    (hf : ∀ o U s, Budget (fun x => c (.q x (0, 0))) (fin o U s) g) (hH : Budget CmdA.isHash (A E) qH) (hM : Budget CmdA.isMsg (A E) qM) :
    Budget c (progA U cap named A fin E) (a * qH + (L * a + 2 * b) * qM + g) :=
  (BI.via (I := fun _ => True) (fun z q _ => BI.of_budget (ctrlA_bud H hL cap E named z q)) ((hH.scale a).add (hM.scale (L * a + 2 * b)))
    (U, {}) trivial).budget.bind fun _ => liftA_bud _ (hf ..)
end
theorem forgedA_bud {c : VQ → Nat} (h : ∀ n k M σ, c (.forge n k M σ) = 0) (G o U s) : Budget c (forgedA G o U s) 0 := by
  unfold forgedA forgedN forged; split
  · exact bud_ite (fun _ => trivial) fun _ => (askBit_bud _ _).mono (Nat.le_of_eq (h ..))
  · trivial

theorem cost_hash : Cost VQA.isHash 272 1 0 :=
  ⟨fun _ _ _ => ⟨fun _ => .refl, fun _ x h => by show max 268 (shutLen x) ≤ _; omega, fun _ => .refl, fun _ _ _ => .refl, fun _ => .refl, .refl⟩,
   fun _ _ => .refl, fun _ _ _ _ _ _ => .refl, fun _ _ _ _ _ => .refl, fun _ _ => .refl⟩
theorem cost_msg : Cost VQA.isMsg 268 0 1 :=
  ⟨fun _ _ _ => ⟨fun _ => .refl, fun _ _ _ => .refl, fun _ => .refl, fun _ _ _ => .refl, fun _ => .refl, .refl⟩,
   fun _ _ => .refl, fun _ _ _ _ _ _ => .refl, fun _ _ _ _ _ => .refl, fun _ _ => .step .refl⟩
theorem hopCA : StmtC := fun G U cap named E A _ _ hH hM =>
  ⟨(progA_bud cost_hash (by decide) U cap named E A _ (forgedA_bud (fun _ _ _ _ => rfl) G) hH hM).mono (by omega),
   (progA_bud cost_msg (by decide) U cap named E A _ (forgedA_bud (fun _ _ _ _ => rfl) G) hH hM).mono (by omega)⟩

/-- An event that lies in one of n events. -/
theorem valA_sum (G : End) (E : Env) (nC : Nat) (cap : Caps) (S : Sys VQA VAA) {W : VHA → Prop} (V : Nat → VHA → Prop) (n : Nat)
    (hW : ∀ h, W h → ∃ j, j < n ∧ V j h) {α : Type} (T : Prog VQA VAA α) :
    valA G E nC cap S W T ≤ Skel.lsum (List.range n) fun j => valA G E nC cap S (V j) T := by
  have e : Skel.lsum (List.range n) (fun j => valA G E nC cap S (V j) T) = (guardA G E nC cap S).init.E fun s =>
      (T.run (guardA G E nC cap S).step s).E fun r => Skel.lsum (List.range n) fun j => ind (decide (V j r.2.1)) := by
    simp only [valA, Pr, E_lsum]
  rw [e]
  refine E_mono _ fun s => E_mono _ fun r => ?_
  by_cases w : W r.2.1
  · obtain ⟨j, hj, hv⟩ := hW _ w
    have := le_lsum_of_mem (u := List.range n) (f := fun j => ind (decide (V j r.2.1))) (fun _ _ => ind_nonneg _) (List.mem_range.2 hj)
    simp only [decide_eq_true hv] at this
    simp only [decide_eq_true w]; exact this
  · simp only [decide_eq_false w]; exact lsum_nonneg fun _ _ => ind_nonneg _
theorem hopSum : StmtSum := fun G E nC cap S _ T => valA_sum G E nC cap S WonA cap.kg (fun _ h => h) T

end E2E.AL
