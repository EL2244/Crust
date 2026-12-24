import RangeKeys.Proof.QuantumCount
import RangeKeys.Proof.Counts
import RangeKeys.Proof.Compose
/-! # The reductions of range keys are quantum programs around a quantum adversary -/
noncomputable section
namespace RangeKeys.Solver
open Common Common.Hop Quantum ShortLived ShortLived.Layers Classical Finset Function
variable {G : Setting} {E : Fin G.f ↪ Party G} {w : ℕ} {Q Z I' α' α C T : Type} {R : Q → Type} {V : Z → Type}

theorem ends_one {A : Type} [AddCommGroup A] {o : Q → Bool} {enc : (x : Q) → R x → A} {x : Q} (h : o x)
    (f : R x → A) : Ends o enc (.ask x fun r => .ret (f r)) 2 :=
  ⟨h, (if_neg (by decide)).mpr ⟨one_lt_two, fun _ => trivial⟩⟩
theorem ends_two {A : Type} [AddCommGroup A] {o : Q → Bool} {enc : (x : Q) → R x → A} {x : Q} (h : o x)
    {y : R x → Q} (h' : ∀ r, o (y r)) : Ends o enc (.ask x fun r => .ask (y r) fun s => .ret (enc _ s)) 2 :=
  ⟨h, (if_neg (by decide)).mpr ⟨one_lt_two, fun r => ⟨h' r, (if_pos rfl).mpr ⟨0, fun _ => by rw [zero_add]⟩⟩⟩⟩
/-- The reduction `F` is the run of a layer that is ready to be read as a quantum program, alone or under another layer. -/
def Prepared {V : Z → Type} (o' : Q → Bool) (F : Adversary G → I' → Prog Q R α') (fits : T → Prop)
    (ans : T → (x : Move G) → Prog (Q ⊕ Z) (Two R V) x.Reply) (k n c : ℕ) : Prop :=
  ∃ (σ : Type) (ν : _) (first : _) (host : _) (last : _) (data : σ → T), F = Layer.run ⟨σ, Z, V, ν, first, host, last⟩ ∧
    Compose.Ready ⟨σ, Z, V, ν, first, host, last⟩ Move.isHash o' data fits ans (kinds G) k n c
theorem prepared_of (L : Layer ((Rho × Mat) × Keys G) (Move.Reply (G := G)) (Forgery G) I' R α') {o' : Q → Bool}
    {F : Adversary G → I' → Prog Q R α'} {data : L.σ → T} {fits ans k n c} (e : ∀ 𝒜, F 𝒜 = L.run 𝒜)
    (h : Compose.Ready L Move.isHash o' data fits ans (kinds G) k n c) : Prepared o' F fits ans k n c :=
  ⟨L.σ, L.ν, L.first, L.host, L.last, data, funext e, h⟩
theorem small_moves : Hop.Small Move.isHash (Move.Reply (G := G)) :=
  small_of_kinds [Out, Dig × Cover G] (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, nofun⟩ <;> infer_instance)
    fun x hx => by cases x <;> first | (cases hx; done) | simp
theorem Prepared.solves [Nonempty α'] {o' : Q → Bool} {F : Adversary G → I' → Prog Q R α'} {fits : T → Prop}
    {ans : T → (x : Move G) → Prog (Q ⊕ Z) (Two R V) x.Reply} {k n c} (h : Prepared o' F fits ans k n c) :
    Solves o' F fits ans k n c := by
  obtain ⟨σ, ν, first, host, last, data, rfl, h⟩ := h
  exact ⟨σ, ν, first, host, last, data, h.reduction small_moves⟩
theorem serve_cut {σ : Type} (m : ℕ) (h : (x : Move G) → σ → Prog Q R (x.Reply × σ)) (𝒜 : Adversary G) (i s) :
    (cut m 𝒜 i).serve h s = (fun r => ({ r.1 with sigs := r.1.sigs.take m }, r.2)) <$> (𝒜 i).serve h s := Common.serve_map ..

/-! ## Reductions that play the protocol -/
section Playing
variable {o' : Q → Bool} {h : Bytes → Prog Q R Out}
abbrev markG (o' : Q → Bool) : Q ⊕ Point G → Bool := Sum.elim o' fun z => true && decide (IsCommit z)
theorem apart_one (hh : ∀ x, (h x).Calls o' 1) (z : Point G) :
    (apart h z).Calls (markG o') (1 * (match z with | .coins _ => false | _ => true).toNat) := by
  cases z with
  | h x => exact Prog.Calls.via (k := 1) (fun y => (Prog.Calls.call _).mono (by simp)) (hh x)
  | g e op => exact .call_one _
  | coins e => exact ⟨by simp [decide_eq_false (show ¬ IsCommit (Point.coins e) from id)], fun _ => trivial⟩
theorem apart_calls (hh : ∀ x, (h x).Calls o' 1) {p : O G α} {n : ℕ}
    (hp : p.Calls (fun z => match z with | .coins _ => false | _ => true) n) : (p.via (apart h)).Calls (markG o') n := by
  simpa using Prog.Calls.via (apart_one hh) hp
theorem hash_calls {p : P α} {n : ℕ} (hp : p.Calls (fun _ => true) n) :
    (p.via (hash (G := G))).Calls (fun z => match z with | .coins _ => false | _ => true) n := by
  simpa using Prog.Calls.via (k := 1) (g := hash (G := G)) (fun _ => Prog.Calls.call_one _) hp
theorem real_calls (A : Mat) (y : Need G) :
    (real A y).Calls (fun z => match z with | .coins _ => false | _ => true) (price 1 0 1 y) := by
  have sh (κ l) (π : Plan G) (w) : (shares κ l π w).Calls (fun z => match z with | .coins _ => false | _ => true) 0 :=
    Count.quiet_each fun _ => .ite (.pure _ 0) (.map (.call_zero rfl 0))
  cases y with
  | hash x => exact .call_one _
  | commit e op => exact (Prog.Calls.call_one _).mono one_le_two
  | test e op => exact .map ((Prog.Calls.call_one _).mono one_le_two)
  | sealed e => exact .bind_le (.call_zero rfl 0) (fun _ => .bind (.call_one _) fun _ => .pure _ 0) le_rfl
  | points e => exact .map (.call_zero rfl _)
  | spare e l => exact .map (.call_zero rfl _)
  | openings κ π w l => exact .map ((sh ..).mono (Nat.zero_le _))
  | response κ π v l c => exact .bind_le (sh ..) (fun _ => .bind (sh ..) fun _ => .pure _ 0) (Nat.zero_le _)
theorem flat_commit : Flat fun z : {z : Point G // IsCommit z} => z.1.law := by
  rintro ⟨_ | _ | _, h⟩
  exacts [h.elim, ⟨_, inferInstance, rfl⟩, h.elim]
variable (first : I' → Under R (Point.Ans (G := G)) (((Rho × Mat) × Keys G) × C × Unit)) (mat : C → Rho × Mat)
  (low : C → (x : Need G ⊕ Party G × Bytes) → Under R (Point.Ans (G := G)) (Below G x)) (last : C → Forgery G → Under R (Point.Ans (G := G)) α')
/-- The layer that plays the protocol and draws the coins itself. -/
def playing := inward (framed Point.law first mat (fun c x u => (·, u) <$> low c x) last) IsCommit
theorem playing_run (𝒜 : Adversary G) (i : I') : (playing first mat low last).run 𝒜 i = aside Point.law (first i >>= fun y =>
    ((𝒜 y.1).serve (host (mat y.2.1)) .empty).via (low y.2.1) >>= fun r => last y.2.1 r.1) := by
  refine (congrFun (inward_run _ _ 𝒜) i).trans ((framed_run ..).trans ?_)
  simp only [serve_still, bind_map_left]
theorem kinds_commit (z : {z : Point G // IsCommit z}) : z.1.Ans ∈ kinds G := by
  obtain ⟨_ | _ | _, h⟩ := z
  exacts [h.elim, by simp [kinds], h.elim]
theorem ready_playing (hG : G.Fit E w) {y : Bytes → Q} (m : ∀ x, R (y x) = Out) (ho : ∀ x, o' (y x))
    (hh : ∀ x, h x = .ask (y x) fun r => .ret (cast (m x) r)) (fin : Hop.Small o' R)
    (hl : ∀ c x, low c (.inl x) = (real (mat c).2 x).via (apart h)) {n : ℕ}
    (h1 : ∀ i, (first i).Calls (markG o') n) (h3 : ∀ c x, (low c (.inr x)).Calls (markG o') w)
    (h4 : ∀ c f, (last c f).Calls (markG o') n) (l : perMove G w ≤ n) :
    Compose.Ready (playing first mat low last) Move.isHash o' (fun _ => ()) (fun _ => True)
      (passing fun x => .ask (.inl (y x)) fun r => .ret (cast (m x) r)) (kinds G) 1 n 1 := by
  have one (x) : (h x).Calls o' 1 := hh x ▸ ⟨Bool.toNat_le _, fun _ => trivial⟩
  have hw : w ≤ G.N * w := Nat.le_mul_of_pos_left _ hG.size.1
  have r : (playing first mat low last).Reads Move.isHash o' (fun _ => ())
      (passing fun x => .ask (.inl (y x)) fun r => .ret (cast (m x) r)) fun k => max k 1 := by
    refine inward_reads (data := fun _ => ()) (fun s x hx => ?_) fun _ x k hx => ?_
    · refine (framed_calls (h := fun _ x => (h x).via fun y => call (Sum.inl y)) (g := fun _ e op => call (Sum.inr (Point.g e op)))
        _ _ _ _ _ (fun c x u => by rw [hl]; exact congrArg _ (via_call (apart h) (.h x))) (fun c e op u => by rw [hl]; rfl)
        s x hx).trans (congrArg _ (Eq.trans ?_ (via_onCalls ..).symm))
      congr 1
      funext x; rw [hh]; rfl
    · cases x with
      | hash x => exact ⟨ho x, le_max_left _ _, fun _ => trivial⟩
      | commit e op => exact weigh_side _ (le_max_right _ _)
      | _ => cases hx
  refine ⟨_, fun _ => True, rfl, le_rfl, r,
    (inward_steps (b := true) (framed_costs _ _ _ _ _ hG.size.1 (h := 1) (m := 0) (o := 1) h1
      (fun c x _ => .map (hl c x ▸ apart_calls one (real_calls _ x))) (fun c x _ => .map (h3 c x)) h4
      (le_trans (by unfold perMove; omega) l))),
    fun _ _ => trivial, ⟨flat_commit, kinds_commit⟩, fin, .inr (.inr ⟨fun _ x hx => ?_, le_rfl⟩)⟩
  cases x with
  | hash x => exact .inr ⟨.inl (y x), m x, ho x, rfl⟩
  | commit e op => exact .inr ⟨.inr ⟨.g e op, trivial⟩, rfl, rfl, rfl⟩
  | _ => cases hx
end Playing

/-! ## The forger of an identity key -/
abbrev Signing (G : Setting) := Two (fun _ : Bytes => Out) fun _ : Bytes => Option G.Γ.Sig
def askH (G : Setting) (x : Bytes) : Prog _ (Signing G) Out := call (Sum.inl x)
def eufLayer (i : Party G) := playing (R := Signing G) (C := (Rho × Mat) × Pairs G)
  (fun pk : G.Γ.PK => do
    let a ← sample (unif (Rho × Mat)); let k ← (each G.N fun _ => G.Γ.keygen.via hash).via (apart (askH G))
    pure ((a, update (fun j => (k j).1) i pk), (a, k), ())) Prod.fst
  (fun c x => match x with
    | .inr (j, m) => if j = i then call (Sum.inl (Sum.inr m))
      else (below c.1.2 (fun j => (c.2 j).2) (.inr (j, m))).via (apart (askH G))
    | .inl y => (real c.1.2 y).via (apart (askH G)))
  fun _ f => pure (G.str f.pk f.terms, f.vouches (if e : ∃ n, f.who n = i then e.choose else 0))
theorem prepared_euf (hG : G.Fit E w) (i : Party G) :
    Prepared Sum.isLeft (toEuf · i) (fun _ => True) (passing (G := G) fun x => call (Sum.inl (Sum.inl x))) 1 (perMove G w) 1 := by
  have one (x) : (askH G x).Calls Sum.isLeft 1 := .call_one _
  refine prepared_of (eufLayer i) (fun 𝒜 => funext fun pk => ?_) (ready_playing _ _ _ _ hG (h := askH G) (y := Sum.inl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ (fun _ _ => rfl) (fun _ => ?_) ?_ (fun _ _ => trivial) le_rfl)
  · rw [eufLayer, playing_run]
    simp only [LawfulMonad.bind_assoc, pure_bind]
    rfl
  · exact small_of_kinds [Out] (fun _ h => List.mem_singleton.1 h ▸ inferInstance)
      fun | .inl _, _ => List.mem_singleton_self _ | .inr _, h => nomatch h
  · exact .sample_bind fun _ => .bind_le (apart_calls one (.each fun _ => hash_calls hG.calls.1)) (fun _ => .pure _ 0)
      (by unfold perMove; omega)
  · rintro c ⟨j, m⟩
    exact .ite (.call_zero rfl _) (apart_calls one (hash_calls (hG.calls.2.1 _ _)))

/-! ## The solver of MSIS -/
def msisEnd (a : Rho × Mat) (f : Forgery G) : P (Vec 5 Fq × Vec 6 Fq) := do
  let w ← f.sigs.mapM fun σ => do pure (σ.z, (← recompute call f.pk f.msg σ).2.1)
  let x := epsilon fun x => ∃ y ∈ w, ∃ y' ∈ w, y.1 ≠ y'.1 ∧ y.2 = y'.2 ∧ x = y.1 - y'.1
  pure (x, -a.2.app x)
def msisLayer (G : Setting) (m : ℕ) := playing (G := G) (R := fun _ : Bytes => Out) (C := (Rho × Mat) × Pairs G)
  (fun a : Rho × Mat => do
    let k ← (each G.N fun _ => G.Γ.keygen.via hash).via (apart call)
    pure ((a, fun j => (k j).1), (a, k), ())) Prod.fst
  (fun c x => (below c.1.2 (fun j => (c.2 j).2) x).via (apart call))
  fun c f => let f' : Forgery G := { f with sigs := f.sigs.take m }
    ((passes c.1 (fun j => (c.2 j).1) f').via hash).via (apart call) >>= fun _ => up (msisEnd c.1 f')
theorem calls_up' {a : Q → Bool} {b : Z → Bool} {p : Prog Q R α} {n : ℕ} (h : p.Calls a n) :
    (up p : Prog (Q ⊕ Z) (Two R V) α).Calls (Sum.elim a b) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem prepared_msis (hG : G.Fit E w) (m : ℕ) : Prepared (fun _ : Bytes => true) (fun 𝒜 : Adversary G => toMsis (cut m 𝒜))
    (fun _ => True) (passing fun x => call (Sum.inl x)) 1 (perMove G w + 7 * m) 1 := by
  have one (x : Bytes) : (call x : P Out).Calls (fun _ => true) 1 := .call_one _
  refine prepared_of (msisLayer G m) (fun 𝒜 => funext fun a => ?_) (ready_playing _ _ _ _ hG (h := call) (y := id)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (small_const _) (fun _ _ => rfl)
    (fun _ => ?_) (fun _ _ => apart_calls one (hash_calls (hG.calls.2.1 _ _))) (fun c f => ?_) (by omega))
  · rw [msisLayer, playing_run]
    refine (aside_bind_up Point.law _ fun e : Ending G => msisEnd a e.f).symm.trans (congrArg (aside _) ?_)
    show ((play a (cut m 𝒜)).via (apart (call : Bytes → P Out)) >>= fun e => up (msisEnd a e.f)) = _
    simp only [play, Common.via_bind, Common.via_map, Common.via_pure, LawfulMonad.bind_assoc, pure_bind,
      serve_cut, bind_map_left, Common.via_via]
  · exact .bind_le (apart_calls one (.each fun _ => hash_calls hG.calls.1)) (fun _ => .pure _ 0) (by unfold perMove; omega)
  · have len := List.length_take_le m f.sigs
    have hD : G.D * w ≤ G.N * w := by have := hG.three; gcongr; unfold Setting.D; omega
    refine .bind_le (a := G.D * w + 4 * m) (b := 3 * m) (apart_calls one (hash_calls (.bind (.each fun _ => hG.calls.2.2 _ _ _)
      fun _ => .bind_le (b := 0) (calls_list (c := 4 * 1) fun s => .accepts one 55 _ _ s) (fun _ => trivial) (by simp only; omega))))
      (fun _ => calls_up' (.bind_le (b := 0) (calls_list (c := 3 * 1) fun s => .bind (b := 0) (.recompute one _ _ s) fun _ => trivial)
        (fun _ => trivial) (by simp only; omega))) (by unfold perMove; omega)

/-! ## The solvers of MLWE and SelfTargetMSIS -/
variable (E)
def toSigner (x : Bytes) : Lower G Out := call (Sum.inl (ShortLived.Move.hash x : ToSigner G))
def oneFrame (τ : Fin G.U) := framed (R' := ShortLived.Move.Reply) (C := (Rho × Mat) × Pairs G) Own.law
  (fun a : Rho × Mat => (fun k => ((a, fun j => (k j).1), (a, k), (fun _ => none : Shown G))) <$>
    each G.N fun _ => G.Γ.keygen.via toSigner) Prod.fst
  (fun c => meetAll toSigner (fun A x u => simulated E A (some τ) x u) c.1.2 c.2) fun _ f => pure (f.msg, f.sigs)
def oneInward (τ : Fin G.U) := inward (oneFrame E τ) IsFlat
theorem toOne_inward (𝒜 : Adversary G) (τ) : toOne E 𝒜 τ = (oneInward E τ).run 𝒜 := funext fun a => by
  refine Eq.trans ?_ ((congrFun (inward_run _ _ 𝒜) a).trans (framed_run ..)).symm
  rw [bind_map_left, toOne]
  refine congrArg (aside _) (congrArg (Prog.bind _) (funext fun k => congrArg (fun h => Prog.serve h _ _ >>= _) ?_))
  funext x K
  rcases x with y | y <;> rfl
/-- The routine of `toOne`. -/
def oneAns (u : Shown G) : (x : Move G) →
    Prog (ToSigner G ⊕ {z : Own G // IsFlat z}) (Two ShortLived.Move.Reply (On IsFlat Own.Ans)) x.Reply :=
  onCalls (fun x => call (Sum.inl (ShortLived.Move.hash x : ToSigner G))) (readG (fun z h => call (Sum.inr (Subtype.mk z h))) u)
theorem answerG_readG (e : Label G) (op : Op) (u : Shown G) :
    answerG e op u = (·, u) <$> (readG (fun z _ => call (Sum.inr z)) u e op : Lower G _) := by
  show (match (u e).filter (·.1 = op) with | some y => _ | none => _ : Sim G _) u = _
  unfold readG
  cases (u e).filter (fun y : Op × Cover G => y.1 = op) <;> rfl
theorem one_reads (τ) : (oneInward E τ).Reads Move.isHash ShortLived.Move.isHash (fun s => s.1.2.2) oneAns fun k => max k 2 := by
  refine inward_reads (L := oneFrame E τ) (p := IsFlat) (data := fun s => s.2.2) (fun s x hx => ?_) fun u x k hx => ?_
  · refine (framed_calls (h := fun _ => toSigner) (g := fun u => readG (fun z _ => call (Sum.inr z)) u) _ _ _ _ _
      (fun _ _ _ => rfl) (fun _ e op u => answerG_readG e op u) s x hx).trans (congrArg _ ?_)
    refine Eq.trans ?_ (via_onCalls ..).symm
    congr 1
    funext e op; refine Eq.trans ?_ (via_readG _ _ _ e op).symm; rfl
  · have two : 2 ≤ max k 2 := le_max_right ..
    cases x with
    | hash y => exact weigh_below rfl (le_max_left ..)
    | commit e op =>
      simp only [oneAns, onCalls, readG]
      split
      · exact weigh_map _ (weigh_side _ (by omega))
      · exact ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩
    | _ => cases hx
variable {E}
theorem one_steps (hG : G.Fit E w) (τ) {c : ToSigner G → Bool} {b : Bool} {h m o n : ℕ}
    (M : Marks (Sum.elim c fun z => b && decide (IsFlat z)) h m o) (l : (4 * G.N * G.Λ + 2) * o + 2 * h + m + G.N * (h * w) ≤ n) :
    (oneInward E τ).Steps Move.isHash (Sum.elim c fun _ => b) (fun _ => True) n := by
  have onH {β : Type} {p : P β} (hp : p.Calls (fun _ => true) w) :
      (p.via toSigner).Calls (Sum.elim c fun z : Own G => b && decide (IsFlat z)) (h * w) :=
    Prog.Calls.via (fun x => (Prog.Calls.call _).mono (by simpa using M.hash x)) hp
  have hw : h * w ≤ G.N * (h * w) := Nat.le_mul_of_pos_left _ hG.size.1
  exact inward_steps (framed_costs _ _ _ _ _ hG.size.1 (w := h * w)
    (fun _ => .map ((Prog.Calls.each fun _ => onH hG.calls.1).mono (by omega))) (fun _ y u => Within.simulated E M _ _ y u)
    (fun _ _ _ => .map (onH (hG.calls.2.1 _ _))) (fun _ _ => trivial) (by omega))
theorem flat_own : Flat fun z : {z : Own G // IsFlat z} => z.1.law := by
  rintro ⟨_ | _ | _ | _ | _, h⟩
  exacts [⟨_, inferInstance, rfl⟩, ⟨_, inferInstance, rfl⟩, ⟨_, inferInstance, rfl⟩, ⟨_, inferInstance, rfl⟩, h.elim]
/-- The code of a pad is that of the commitment's whole value. -/
def sideOf {A : Type} (code : (β : Type) → β → A) : (z : {z : Own G // IsFlat z}) → z.1.Ans → A
  | ⟨.pad _ d, _⟩ => fun pad => code (Dig × Cover G) (d, pad)
  | z => code z.1.Ans
theorem one_coded : Coded Move.isHash ShortLived.Move.isHash (oneAns (G := G)) 2 := fun A _ code => by
  refine ⟨sideOf code, fun u z v => ?_, fun t x hx => ?_⟩
  · obtain ⟨z, hz⟩ := z
    cases z with
    | pad e d => exact fun _ _ x => (Prod.mk.inj (u (.commit e 0) rfl x)).2
    | _ => exact v
  · cases x with
    | hash y => exact .inl ⟨.hash y, id, rfl, rfl, fun _ => rfl⟩
    | commit e op =>
      refine .inr ?_
      simp only [oneAns, onCalls, readG]
      split
      · exact ends_one rfl _
      · exact ends_two (R := Two ShortLived.Move.Reply (On IsFlat Own.Ans)) (o := onSide fun _ => true)
          (x := Sum.inr ⟨.cm e op, trivial⟩) rfl (y := fun d => Sum.inr ⟨.pad e d, trivial⟩) fun _ => rfl
    | _ => cases hx
theorem kinds_own (z : {z : Own G // IsFlat z}) : z.1.Ans ∈ kinds G := by
  obtain ⟨_ | _ | _ | _ | _, h⟩ := z
  iterate 4 simp [kinds]
  exact h.elim
theorem prepared_lattice (hG : G.Fit E w) (τ) {fix : (Rho × Mat) × Vec 6 Fq → Prg Fixed}
    {fin : (Rho × Mat) × Vec 6 Fq → Bytes × List Sig → ShortLived.Sim → Prg α'}
    {F : ShortLived.Adversary G.signer → (Rho × Mat) × Vec 6 Fq → Prg α'} {k : ℕ} (h2 : 2 ≤ k)
    (hF : ∀ 𝒜, F 𝒜 = (simLayer G.signer Prod.fst fix fin).run 𝒜) (hf : ∀ i, (fix i).Calls (fun _ => true) k)
    (hl : ∀ i out st, (fin i out st).Calls (fun _ => true) k) :
    Prepared (fun _ : Bytes => true) (fun 𝒜 => F (toOne E 𝒜 τ)) (fun t : Tables G => {x | t.2 x ≠ none}.encard ≤ G.L)
      reading 2 (perMove G w + 2 * k) 3 := by
  let L := oneInward E τ
  let L' := simLayer G.signer Prod.fst fix fin
  have r' := Layers.reads G.signer Prod.fst fix fin (c := id) fun _ => le_rfl
  have s' : L'.Steps ShortLived.Move.isHash (Sum.elim (fun _ => true) fun _ => true) (fun s => Layers.Small G.signer s.2) k :=
    ⟨fun i => spends_of (P := fun y : _ × (_ × Fixed) × ShortLived.Sim => Layers.Small G.signer y.2.2) (Layers.calls_up (hf i).map.law)
        (leaves_up (Hop.leaves_map _ fun _ => by simp [Layers.Small, Sim.empty])),
      fun x s _ hs => spends_of (P := fun y : _ × (_ × Fixed) × ShortLived.Sim => Layers.Small G.signer y.2.2)
        (Layers.calls_up ((step_calls G.signer _ _ x s.2).mono h2).map.law) (leaves_up (leaves_fmap (step_small G.signer _ _ x hs))),
      fun out s _ => Layers.calls_up (hl _ out s.2).law⟩
  have all := one_steps hG τ (c := ShortLived.Move.isHash) (b := true) (h := 1) (m := 0) (o := 1) (n := perMove G w)
    ⟨fun _ => le_rfl, fun x hx => by simp [hx], fun _ => Bool.toNat_le _, fun _ => decide_eq_false id⟩ (by simp only [perMove, one_mul, mul_one]; omega)
  have msg := one_steps hG τ (c := (!ShortLived.Move.isHash ·)) (b := false) (h := 0) (m := 1) (o := 0) (n := 1)
    ⟨fun _ => le_rfl, fun _ _ => Bool.toNat_le _, fun _ => le_rfl, fun _ => rfl⟩ (by simp)
  have r := (Made.solves _ _ _ _ _ _ _ _ _ L _ _ _ _ _ (one_reads E τ)).2.1 _ _ _ _ _ L' _ _ _ _ r'
  have s := Made.steps _ _ _ _ _ _ _ _ _ _ _ _ L L' _ _ _ _ _ _ _ _ _ (Made.solves _ _ _ _ _ _ _ _ _ L' _ _ _ _ _ r').1 all msg s'
  have e : (fun (t : Tables G) x => (oneAns t.1 x).via (readsBoth (Layers.reading G.signer) t.2)) = reading := by
    funext t x
    rw [oneAns, via_onCalls, reading]
    congr 1
    · funext y
      show right (up (look t.2 y)) >>= _ = _
      unfold look; cases t.2 y <;> rfl
    · funext e op; rw [via_readG]; rfl
  refine prepared_of (L.comp L') (data := fun s => (s.1.1.2.2, s.2.2.table)) (fun 𝒜 => ?_) ?_
  · rw [hF, toOne_inward, composes]
  rw [← e, show perMove G w + 2 * k = perMove G w * max 1 (id 1) + (1 + 1) * k by simp]
  refine ⟨_, _, rfl, one_le_two, r, s, fun s hs => hs.2.trans (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (by simp))),
    ⟨?_, ?_⟩, small_const _, .inr (.inl ⟨fun A _ code => ?_, le_rfl, le_rfl⟩)⟩
  · rintro (z | z)
    exacts [flat_own z, z.elim]
  · rintro (z | z)
    exacts [kinds_own z, z.elim]
  · obtain ⟨side, i, b⟩ := one_coded (G := G) A code
    obtain ⟨side', i', b'⟩ := added_of one_le_two (coded G.signer 2) A code
    refine ⟨codes side side', fun u z v => ?_,
      ((lasts.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ one_le_two b).2 _ _ _ _ _ _ _ side' _).1 b'⟩
    rcases z with z | z
    exacts [i u z v, z.elim]

theorem pointwise (a : Rho × Mat) (sk) :
    Law.Pointwise Move.isHash (fun _ => true) 1 fun x s => (host a x s).via (below (G := G) a.2 sk) := fun x s hx => by
  cases x with
  | hash y => exact ⟨hash y, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | commit e op => exact ⟨commit e op, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | _ => cases hx
theorem prepared_key (hG : G.Fit E w) (W : Widths) (m : ℕ) (τ) : Prepared (fun _ : Bytes => true)
    (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toKey W (ShortLived.cut m (toOne E 𝒜 τ)) i.1 i.2)
    (fun t => {x | t.2 x ≠ none}.encard ≤ G.L) reading 2 (perMove G w + 2 * (G.L + 7 * m + 2)) 3 :=
  prepared_lattice hG τ (by omega) (toKey_eq W m) (fun i => (calls_keyFix W i).mono (by show G.L ≤ _; omega)) fun i out st =>
    (calls_keyEnd m i out st).mono (by omega)
theorem prepared_sis (hG : G.Fit E w) (W : Widths) (m : ℕ) (τ) : Prepared (fun _ : Bytes => true)
    (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toSis W (ShortLived.cut m (toOne E 𝒜 τ)) i.1 i.2)
    (fun t => {x | t.2 x ≠ none}.encard ≤ G.L) reading 2 (perMove G w + 2 * (G.L + 3 * m + 2)) 3 :=
  prepared_lattice hG τ (by omega) (toSis_eq W m) (fun i => (calls_sisFix W i).mono (by show G.L ≤ _; omega)) fun i out st =>
    (calls_sisEnd m i out st).mono (by omega)
theorem cuts {m : ℕ} (𝒜 : Adversary G) (h : ∀ i, Leaves (·.sigs.length ≤ m) (𝒜 i)) :
    cut m 𝒜 = 𝒜 ∧ ∀ τ, ShortLived.cut m (toOne E 𝒜 τ) = toOne E 𝒜 τ :=
  ⟨funext fun i => map_fixed (leaves_weaken (h i) fun r hr => by rw [List.take_of_length_le hr]),
    fun τ => cut_eq m _ (Count.toOne_leaves h τ)⟩
theorem solvers : Solvers := fun _ _ _ hG W m =>
  ⟨pointwise, cuts, fun _ i => (prepared_euf hG i).solves, (prepared_msis hG m).solves, fun τ =>
    ⟨(prepared_key hG W m τ).solves, (prepared_sis hG W m τ).solves⟩⟩
end RangeKeys.Solver
