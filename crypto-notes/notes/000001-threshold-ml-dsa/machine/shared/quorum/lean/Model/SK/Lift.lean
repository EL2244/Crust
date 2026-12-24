import Model.SK.Kem
namespace E2E.RO
open MM Classical Skel Skel.Dist Skel.Prog E2E
variable {K : Kem1}

/-- The guard on fair calls and the ideal store, as one program over the KEM. -/
noncomputable def fairBox (cd : Codec) (kem : Bool) (s : List (BQ K × BA K) × ISt K) (q : BQ K) :
    KP K (BA K × (List (BQ K × BA K) × ISt K)) :=
  if Fair cd s.1 q then (boxI cd kem s.2 q).map fun r => (r.1, ((q, r.1) :: s.1, r.2)) else Prog.fail
/-- The whole game above the KEM as one program: draw E, then run adversary, honest parties and store. -/
noncomputable def kemProg (cd : Codec) (T : Env → BP K Bool) : KP K Bool :=
  .coin envLaw fun E => ((T E).via (fairBox cd false) ([], {})).map Prod.fst

attribute [local irreducible] boxI Fair in
theorem run_fairBox (cd : Codec) (kem : Bool) (S : Sys (KemQ K.toKem) (KemA K.toKem)) {α : Type} (T : BP K α)
    (h : List (BQ K × BA K)) (b : ISt K) (s : S.σ) (g : α → Rat) :
    (T.run (fair cd (over (boxI cd kem) {} S)).step (h, (b, s))).E (fun r => g r.1)
      = ((T.via (fairBox cd kem) (h, b)).run S.step s).E fun r => g r.1.1 := by
  induction T generalizing h b s with
  | ret x => simp only [via, run, E_pure]
  | ask q k ih =>
    simp only [via, run, E_run_bind, E_bind]
    by_cases c : Fair cd h q
    · have e1 : (fair cd (over (boxI cd kem) {} S)).step (h, (b, s)) q =
          (Prog.wrap (boxI cd kem) S.step (b, s) q).map fun r => (r.1, ((q, r.1) :: h, r.2)) := if_pos c
      have e2 : fairBox cd kem (h, b) q = (boxI cd kem b q).map fun r => (r.1, ((q, r.1) :: h, r.2)) := if_pos c
      rw [e1, e2, E_run_map]
      refine (E_map _ (Prog.wrap (boxI cd kem) S.step (b, s) q) _).trans ?_
      unfold Prog.wrap
      rw [E_map]
      exact E_congr _ fun r => ih r.1.1 _ _ _
    · have e1 : (fair cd (over (boxI cd kem) {} S)).step (h, (b, s)) q = .zero := if_neg c
      have e2 : fairBox cd kem (h, b) q = Prog.fail := if_neg c
      rw [e1, e2]
      refine (E_zero_dist _).trans ?_
      simp only [Prog.fail, run, E_bind, E_zero_dist]
  | coin d k ih => simp only [via, run, E_bind]; exact E_congr _ fun x => ih x _ _ _

theorem play_kem (cd : Codec) (T : Env → BP K Bool) (nk cm : Nat) (real : Bool) :
    (envLaw.E fun E => ((T E).out (fair cd (boxISys K cd nk cm false real))).Pr id)
      = ((kemProg cd T).out (kemSys K.toKem nk cm real)).Pr id := by
  unfold kemProg boxISys
  generalize kemSys K.toKem nk cm real = S
  have e : ∀ E, ((T E).out (fair cd (over (boxI cd false) {} S))).Pr id =
      S.init.E fun s => (((T E).via (fairBox cd false) ([], {})).run S.step s).E fun r => ind r.1.1 := fun E => by
    unfold Dist.Pr Prog.out
    rw [E_map, E_bind]
    refine ((E_map _ (over (boxI cd false) {} S).init _).trans (E_map _ S.init _)).trans ?_
    exact E_congr _ fun s => run_fairBox cd false S (T E) [] {} s fun b => ind b
  simp only [e]
  simp only [Dist.Pr, out, run, E_map, E_bind, E_run_map, id]
  rw [E_comm]

section
variable {α : Type} {c : KemQ K.toKem → Nat} {n : Nat}
theorem under_bud (s : ISt K) (x : KN K) (y : KCall K) {f : ISt K → Big → KP K α} (h : ∀ s b, Budget c (f s b) n) :
    Budget c (s.under x y f) n := fun _ _ => h _ _
theorem call_bud (s : ISt K) (x : Call K) {f : ISt K → Big → KP K α} (h : ∀ s b, Budget c (f s b) n) : Budget c (s.call x f) n := by
  unfold ISt.call
  split
  · exact under_bud _ _ _ h
  · exact h _ _
  · exact fun b _ => by dsimp only; split; exact budget_fail _ _; exact h _ _
  · exact fun b _ => by dsimp only; split; exact budget_fail _ _; exact h _ _
  · exact fun b _ => h _ _
theorem half_bud (s : ISt K) (x : KN K) (y : KCall K) {f : ISt K → KN K → KP K α} (h : ∀ s b, Budget c (f s b) n) :
    Budget c (s.half x y f) n := by
  unfold ISt.half
  split
  · exact call_bud _ _ fun _ _ => h _ _
  · exact h _ _
theorem tags_bud (th : Y) (i : Id) (w : Wt) (l : List (Id × KN K)) (s : ISt K) {f : ISt K → List (Id × KN K) → KP K α}
    (h : ∀ s b, Budget c (f s b) n) : Budget c (ISt.comps th i w l s f) n := by
  induction l generalizing s f with
  | nil => exact h _ _
  | cons x l ih =>
    obtain ⟨j, m⟩ := x
    cases m <;> first
      | exact call_bud _ _ fun _ _ => ih _ fun _ _ => h _ _
      | exact ih _ fun _ _ => h _ _
theorem reveal_bud (l : List (KN K × Bytes)) (s : ISt K) {f : ISt K → KP K α} (h : ∀ s, Budget c (f s) n) :
    Budget c (ISt.reveal l s f) n := by
  induction l generalizing s with
  | nil => exact h _
  | cons x l ih =>
    unfold ISt.reveal
    split
    · exact budget_fail _ _
    · exact ih _
theorem expose_bud (s : ISt K) (x : KN K) {f : ISt K → KP K α} (h : ∀ s, Budget c (f s) n) : Budget c (s.expose x f) n := by
  unfold ISt.expose
  split
  · exact h _
  · exact fun _ _ => reveal_bud _ _ h
theorem exposeAll_bud (l : List (KN K)) (s : ISt K) {f : ISt K → KP K α} (h : ∀ s, Budget c (f s) n) :
    Budget c (ISt.exposeAll l s f) n := by
  induction l generalizing s with
  | nil => exact h _
  | cons x l ih => exact expose_bud s x fun s => ih s
theorem tie_bud (s : ISt K) (x y : KN K) {f : ISt K → Bytes → KP K α} (h : ∀ s b, Budget c (f s b) n) : Budget c (s.tie x y f) n := by
  unfold ISt.tie
  split
  · exact h _ _
  · split
    · exact fun _ _ => h _ _
    · exact expose_bud _ _ fun _ => expose_bud _ _ fun _ => h _ _
theorem tieAll_bud (l : List (KN K × KN K)) (s : ISt K) {f : ISt K → List Bytes → KP K α} (h : ∀ s b, Budget c (f s b) n) :
    Budget c (ISt.tieAll l s f) n := by
  induction l generalizing s f with
  | nil => exact h _ _
  | cons x l ih => exact tie_bud s _ _ fun s _ => ih s fun _ _ => h _ _
theorem unlock_bud (cd : Codec) (s : ISt K) (x : KN K) {f : ISt K → KP K α} (h : ∀ s, Budget c (f s) n) :
    Budget c (s.unlock cd x f) n := by
  unfold ISt.unlock
  split
  · refine exposeAll_bud _ _ fun s => ?_
    split
    · exact budget_fail _ _
    · exact h _
  · exact h _
theorem unlockAll_bud (cd : Codec) (l : List (KN K)) (s : ISt K) {f : ISt K → KP K α} (h : ∀ s, Budget c (f s) n) :
    Budget c (ISt.unlockAll cd l s f) n := by
  induction l generalizing s with
  | nil => exact h _
  | cons x l ih => exact unlock_bud cd s x fun s => ih s
theorem send_bud (cd : Codec) (s : ISt K) (x : KN K) (y : KCall K) {f : ISt K → Big → KP K α} (h : ∀ s b, Budget c (f s b) n) :
    Budget c (s.send cd x y f) n := by
  unfold ISt.send
  split
  · exact h _ _
  · exact fun _ _ => reveal_bud _ _ fun _ => unlockAll_bud _ _ _ fun _ => h _ _
theorem sendAll_bud (cd : Codec) (l : List (KN K × KCall K)) (s : ISt K) {f : ISt K → KP K α} (h : ∀ s, Budget c (f s) n) :
    Budget c (ISt.sendAll cd l s f) n := by
  induction l generalizing s with
  | nil => exact h _
  | cons x l ih => exact send_bud cd s _ _ fun s _ => ih s
end

theorem boxI_dec (cd : Codec) (kem : Bool) (s : ISt K) (q : BQ K) : Budget (KemQ.isDec K.toKem) (boxI cd kem s q) q.isDec := by
  cases q with
  | hash x => exact fun _ _ => trivial
  | ro c => simp only [boxI]; exact call_bud _ _ fun _ _ => trivial
  | ek p => exact ⟨Nat.le_refl _, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
  | mention y => trivial
  | hedge p => trivial
  | derive h c =>
    simp only [boxI]; split
    · exact call_bud _ _ fun _ _ => trivial
    · split
      · trivial
      · exact under_bud _ _ _ fun _ _ => trivial
    · split <;> trivial
    · trivial
  | enc cv tk i j p =>
    simp only [boxI]; split
    · trivial
    · refine ⟨Nat.le_refl _, fun a => ?_⟩
      cases a <;> first | exact budget_fail _ _ | skip
      dsimp only; split
      · exact budget_fail _ _
      · trivial
  | encTo cv tk i j e =>
    simp only [boxI]; split
    · trivial
    · exact fun _ _ => trivial
  | dec p ct =>
    refine ⟨Nat.le_refl _, fun a => ?_⟩
    dsimp only; split
    · trivial
    · trivial
    · exact budget_fail _ _
  | pair a b i j cx lo hi =>
    simp only [boxI]
    refine half_bud _ _ _ fun s u => half_bud _ _ _ fun s v => ?_
    split <;> trivial
  | eval h c =>
    simp only [boxI]; split
    · exact call_bud _ _ fun _ _ => trivial
    · exact send_bud _ _ _ _ fun _ _ => trivial
    · split
      · trivial
      · refine fun x _ => ?_
        dsimp only; split
        · exact budget_fail _ _
        · trivial
    · exact under_bud _ _ _ fun _ _ => trivial
  | check h c n tag =>
    simp only [boxI]; split
    · exact call_bud _ _ fun _ _ => trivial
    · trivial
  | vkey th i w l =>
    simp only [boxI]
    refine tags_bud _ _ _ _ _ fun _ _ => ?_
    (try dsimp only); split
    · trivial
    · split
      · trivial
      · exact sendAll_bud _ _ _ fun _ => trivial
  | «seal» sk th i w m hs =>
    simp only [boxI]; split
    · exact exposeAll_bud _ _ fun _ => call_bud _ _ fun _ _ => trivial
    · trivial
    · exact fun _ _ => trivial
    · split
      · exact tieAll_bud _ _ fun _ _ => trivial
      · exact exposeAll_bud _ _ fun _ => trivial
  | sum sk b => trivial
  | tell k => trivial

theorem kemProg_dec (cd : Codec) (T : Env → BP K Bool) {nd : Nat} (h : ∀ E, Budget BQ.isDec (T E) nd) :
    Budget (KemQ.isDec K.toKem) (kemProg cd T) nd := fun E _ =>
  (Budget.via (fun s q => by
    unfold fairBox; split
    · exact (boxI_dec cd false s.2 q).bind (m := 0) fun _ => trivial
    · exact budget_fail _ _) (h E) _).bind (m := 0) fun _ => trivial

/-- One advantage against single-challenge IND-CCA, one failure and the chance to meet the challenge, for each party and each
ciphertext below the caps. nd bounds the calls of dec. -/
noncomputable def kemLoss (cd : Codec) (T : Env → BP K Bool) (δ γ : Rat) (nk cm nd : Nat) : Rat :=
  Skel.lsum (List.range nk) (fun u => Skel.lsum (List.range cm) fun t => advCCA K.toKem (ccaOf K.toKem nk cm (kemProg cd T) u t)) +
    nk * cm * (δ + ((cm : Rat) + nd) * γ)
theorem liftKem {δ γ : Rat} (G : K.toKem.Good δ γ) (cd : Codec) (T : Env → BP K Bool) (nk cm nd : Nat)
    (h : ∀ E, Budget BQ.isDec (T E) nd) :
    (envLaw.E fun E => ((T E).out (fair cd (boxISys K cd nk cm false true))).Pr id) ≤
      (envLaw.E fun E => ((T E).out (fair cd (boxISys K cd nk cm false false))).Pr id) + kemLoss cd T δ γ nk cm nd := by
  rw [play_kem, play_kem, kemLoss, ← Rat.add_assoc]
  exact hopKem K.toKem δ γ G nk cm nd _ (kemProg_dec cd T h)

end E2E.RO
