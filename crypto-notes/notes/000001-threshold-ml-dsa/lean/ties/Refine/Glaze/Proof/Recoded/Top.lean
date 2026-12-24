import Refine.Glaze.Proof.Recoded.Moves
/-! # The run and the counts -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Common.Hop (calls_add calls_le leaves_bind leaves_true)
open Common.Law (calls_mono)
variable {Y : Setup} {α : Type} {K : Calls Y} {g : Y.Tables} {V : Hash → Input → Bytes → Option Bool} {pub : Public × Pair}
  {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G} {i : Party Y.ρ} {S : Finset (Party Y.ρ)}

theorem yields_passedIn (g : Y.Tables) (φ : Form) (o : Option Pool) (S i) (x : Request) : ∃ x', Yields g (o.elim (pure x) (passedIn (Y := Y) φ S i · x)) x' := by
  rcases o with _ | p
  · exact ⟨x, rfl⟩
  rw [Option.elim_some]
  unfold passedIn
  (repeat' split) <;> first | exact ⟨_, rfl⟩ | skip
  have one (t b a ct c sent raw j) : ∃ u, Yields g (rewritten (Y := Y) φ p t b a ct c sent raw j) u := by
    unfold rewritten
    cases partsOf (Y := Y) p raw with
    | none => exact ⟨_, rfl⟩
    | some r =>
      obtain ⟨o, eo, -⟩ := brief_leaves (rebuilt_shape (Y := Y) _ _ _ _ r.proof) (argued g)
      exact ⟨_, Yields.next _ (Yields.look _) (Yields.next o (Yields.argued (rebuilt_shape ..).cheap.1 eo) (Yields.pure _))⟩
  choose u hu using one
  exact ⟨_, Yields.over _ (Yields.members _ fun j _ => hu ..) rfl⟩
/-- A request that makes and reads no proof runs alike. -/
theorem told_other {x : Request} (h1 : ¬ (x matches .prove _)) (h2 : ¬ (x matches .answer _)) (s : Hosted Y) :
    hostTold (K.toFuns.recode V) g dealt (.inr (.send i S x)) s = hostTold K.toFuns g dealt (.inr (.send i S x)) s := by
  have one (seed B σ s) : runsTold (K.toFuns.recode V) g dealt i S x seed B σ s = runsTold K.toFuns g dealt i S x seed B σ s := by
    unfold runsTold
    simp only [Funs.recode, step_recode σ h1 h2]
  have del (B) : delivered g dealt ((K.toFuns.recode V).X g B) = delivered g dealt (K.X g B) := rfl
  rw [hostTold, hostTold]
  cases x <;> simp only [one, del]
theorem told_both (hg : Y.Drawn g) (hV : Vets g (V (K.X g 0).H)) {s w} (m : Mirrored g pub dealt s) (ws : Watches w s) (hi : HasSigner i S) (x : Request) :
    ∃ x', Yields g ((w.pool i S).elim (pure x) (passedIn K.φ S i · x)) x' ∧ hostTold (K.toFuns.recode V) g dealt (.inr (.send i S x)) s =
      (hostTold K.toFuns g dealt (.inr (.send i S x')) s).map fun r =>
        (r.1.map (·.map fun out => (w.pool i S).elim out (shownOut (Y := Y) K.φ · x out)), r.2) := by
  obtain ⟨t, c, sim⟩ := m
  have same {x : Request} (h : ¬ (x matches .prove _)) (u : PMF (Option (Except Abort Bytes) × Hosted Y)) :
      u.map (fun r => (r.1.map (·.map fun out => (w.pool i S).elim out (shownOut (Y := Y) K.φ · x out)), r.2)) = u := by
    refine (congrArg (PMF.map · u) (funext fun r => ?_)).trans (PMF.map_id u)
    have : (fun out => (w.pool i S).elim out (shownOut (Y := Y) K.φ · x out)) = id := funext fun out => by
      cases w.pool i S <;> cases x <;> first | exact (h rfl).elim | rfl
    rw [this]
    rcases r with ⟨_ | _ | _, _⟩ <;> rfl
  have pools := ws.pools i S hi
  by_cases h1 : x matches .prove _
  · obtain ⟨m, rfl⟩ : ∃ m, x = .prove m := by cases x <;> first | exact ⟨_, rfl⟩ | cases h1
    refine ⟨.prove m, by cases w.pool i S <;> exact rfl, ?_⟩
    rw [hostTold, hostTold, if_neg (not_not.2 hi), if_neg (not_not.2 hi), PMF.map_bind]
    refine congrArg _ (funext fun seed => ?_)
    simp only [runsTold, Bool.false_eq_true, if_false, PMF.pure_map, Request.call, Signer.step, Signer.onPool]
    rcases ep : (s.signers i S).pool with _ | p <;> rw [ep] at pools <;> rcases ea : w.pool i S with _ | a <;> rw [ea] at pools <;> cases pools
    · rfl
    rename_i sh
    have := prove_both (K := K) (V := V) hg sim hi ep sh m (str seed) fun _ => 0
    dsimp only
    erw [this]
    rcases p.prove _ _ _ m (str seed) with _ | ⟨_ | _, _⟩ <;> rfl
  by_cases h2 : x matches .answer _
  swap
  · refine ⟨x, ?_, by rw [same h1, told_other h1 h2]⟩
    cases w.pool i S <;> cases x <;> first | exact (h2 rfl).elim | exact rfl
  obtain ⟨m, rfl⟩ : ∃ m, x = .answer m := by cases x <;> first | exact ⟨_, rfl⟩ | cases h2
  simp only [same (x := .answer m) h1]
  rw [hostTold, if_neg (not_not.2 hi)]
  rcases ep : (s.signers i S).pool with _ | p <;> rw [ep] at pools <;> rcases ea : w.pool i S with _ | a <;> rw [ea] at pools <;> cases pools
  · refine ⟨.answer m, rfl, ?_⟩
    rw [hostTold, if_neg (not_not.2 hi)]
    simp only [runsTold, Bool.false_eq_true, if_false, Request.call, Signer.step, Signer.onPool, ep]
  rename_i sh
  obtain ⟨m', y, e1, e2, e3⟩ := answer_both (K := K) hg hV sim hi ep sh m
  refine ⟨.answer m', y, ?_⟩
  rw [hostTold, if_neg (not_not.2 hi)]
  simp only [runsTold, Bool.false_eq_true, if_false, Request.call, Signer.step, Signer.onPool, ep, e1, e2]
  erw [e3]
  refine congrArg _ (funext fun seed => ?_)
  split
  swap; · rfl
  rw [PMF.pure_map, PMF.pure_map]
  rcases p.answer _ _ _ m' with _ | ⟨_ | _, _⟩ <;> simp only [Option.map, e1, e2]
/-- On each move, recoding over the host has the law of the host with proofs in the crate's bytes. -/
theorem recoded_move (hf : ∀ y, Heeded K g pub dealt y) (hg : Y.Drawn g) (hV : Vets g (V (K.X g 0).H)) (y : Y.Point ⊕ Move Y) (s w) (m : Mirrored g pub dealt s)
    (ws : Watches w s) : ∃ p : PMF (Tells Y y × Watch Y × Hosted Y), hostTold (K.toFuns.recode V) g dealt y s = p.map (fun a => (a.1, a.2.2)) ∧
      lawWith (host K.toFuns g dealt) (recoding K.φ pub.1 y w) s = p.map (fun a => ((a.1, a.2.1), a.2.2)) ∧
      ∀ a ∈ p.support, Mirrored g pub dealt a.2.2 ∧ Watches a.2.1 a.2.2 := by
  rcases y with z | ⟨i, S, x⟩ | ⟨c, x⟩
  · exact hf (.inl z) s w m ws
  swap; · exact hf (.inr (.coins c x)) s w m ws
  obtain ⟨x', y, e⟩ : ∃ x', lawWith (host K.toFuns g dealt) ((w.pool i S).elim (pure x) (passedIn K.φ S i · x)) s = .pure (x', s) ∧
      hostTold (K.toFuns.recode V) g dealt (.inr (.send i S x)) s = (hostTold K.toFuns g dealt (.inr (.send i S x')) s).map fun r =>
        (r.1.map (·.map fun out => (w.pool i S).elim out (shownOut (Y := Y) K.φ · x out)), r.2) := by
    by_cases hi : HasSigner i S
    · obtain ⟨x', y, e⟩ := told_both hg hV m ws hi x
      exact ⟨x', y.law K g dealt s, e⟩
    · obtain ⟨x', y⟩ := yields_passedIn g K.φ (w.pool i S) S i x
      exact ⟨x', y.law K g dealt s, by rw [hostTold, hostTold, if_pos hi, if_pos hi, PMF.pure_map]; rfl⟩
  obtain ⟨p, e1, e2, hp⟩ := hf (.inr (.send i S x')) s w m ws
  refine ⟨p.map fun a => (a.1.map (·.map fun out => (w.pool i S).elim out (shownOut (Y := Y) K.φ · x out)), a.2), ?_, ?_, fun a ha => ?_⟩
  · rw [e, e1, PMF.map_comp, PMF.map_comp]; rfl
  · rw [recoding, law_bind, y, PMF.pure_bind, law_bind, e2, PMF.bind_map, PMF.map_comp]; rfl
  · obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
    exact hp b hb
theorem recoded_run (hf : ∀ y, Heeded K g pub dealt y) (hg : Y.Drawn g) (hV : Vets g (V (K.X g 0).H)) (p : Prog (Y.Point ⊕ Move Y) (Tells Y) α) :
    ∀ s w, Mirrored g pub dealt s → Watches w s → lawWith (hostTold (K.toFuns.recode V) g dealt) p s =
      lawWith (host K.toFuns g dealt) (Prod.fst <$> p.serve (recoding K.φ pub.1) w) s := by
  induction p with
  | ret a => exact fun _ _ _ _ => rfl
  | draw l k ih => exact fun s w m ws => congrArg l.bind (funext fun b => ih b s w m ws)
  | ask x k ih =>
    intro s w m ws
    obtain ⟨p, e1, e2, hp⟩ := recoded_move hf hg hV x s w m ws
    rw [lawWith, show (Prog.ask x k).serve (recoding K.φ pub.1) w = recoding K.φ pub.1 x w >>= fun r => (k r.1).serve (recoding K.φ pub.1) r.2 from rfl,
      map_bind, law_bind, e1, e2, PMF.bind_map, PMF.bind_map]
    exact bind_same fun a ha => ih _ _ _ (hp a ha).1 (hp a ha).2

/-! ## Counts -/
theorem looks_passedIn (hρ : Y.ρ ∈ rows) (φ : Form) (o : Option Pool) (S i) (x : Request) : Looks (o.elim (pure x) (passedIn (Y := Y) φ S i · x)) 7640 := by
  rcases o with _ | p
  · exact .pure _ _
  rw [Option.elim_some]
  unfold passedIn
  (repeat' split) <;> first | exact .pure _ _ | skip
  refine ((Looks.members (n := 382) (row_small hρ).1 fun j => ?_).map _).mono le_rfl
  unfold rewritten
  cases partsOf (Y := Y) p _ with
  | none => exact .pure _ _
  | some r =>
    exact (Looks.look _).bind fun _ => (Looks.via (Common.Ladder.law_calls_of_calls (rebuilt_shape ..).cheap.2)).bind (m := 0) fun _ => .pure _ _
theorem recoding_counts (hρ : Y.ρ ∈ rows) (φ : Form) (k : Public) (y : Y.Point ⊕ Move Y) (w : Watch Y) (h : Small w) :
    Common.Law.Calls Sum.isLeft (recoding φ k y w) (y.isLeft.toNat + 2 ^ 23 * y.isRight.toNat) ∧
    Common.Law.Calls Sum.isRight (recoding φ k y w) y.isRight.toNat ∧ Common.Leaves (fun r => Small r.2) (recoding φ k y w) := by
  have base (y) := listen_counts hρ φ k y w h
  have up (y : Y.Point ⊕ Move Y) : y.isLeft.toNat + 2 ^ 22 * y.isRight.toNat ≤ y.isLeft.toNat + 2 ^ 23 * y.isRight.toNat := by omega
  rcases y with z | ⟨i, S, x⟩ | ⟨c, x⟩
  · exact ⟨calls_mono (base (.inl z)).1 (up _), (base (.inl z)).2⟩
  swap; · exact ⟨calls_mono (base (.inr (.coins c x))).1 (up _), (base (.inr (.coins c x))).2⟩
  have l := looks_passedIn hρ φ (w.pool i S) S i x
  have sum {n : ℕ} (e : n = 2 ^ 22) : 7640 + n ≤ 2 * n := by omega
  obtain ⟨n, e⟩ : ∃ n : ℕ, n = 2 ^ 22 := ⟨_, rfl⟩
  have b1 (x') : Common.Law.Calls Sum.isLeft (listen φ k (.inr (.send i S x')) w) n := calls_mono (base (.inr (.send i S x'))).1 (by simp [e])
  rw [recoding]
  refine ⟨calls_le (m := n) l.1 (fun x' => calls_le (m := 0) (b1 x') (fun _ => trivial) (Nat.add_zero n).le) ((sum e).trans (by simp [e])),
    calls_le (m := 1) l.2 (fun x' => calls_add (m := 0) (base (.inr (.send i S x'))).2.1 fun _ => trivial) (by simp),
    leaves_bind (leaves_true _) fun x' _ => leaves_bind (base (.inr (.send i S x'))).2.2 fun _ a => a⟩
theorem recoded_counts (hρ : Y.ρ ∈ rows) (φ : Form) (k : Public) (p : Prog (Y.Point ⊕ Move Y) (Tells Y) α) : ∀ q M w, Small w →
    Common.Law.Calls Sum.isLeft p q → Common.Law.Calls Sum.isRight p M →
    Common.Law.Calls Sum.isLeft (p.serve (recoding φ k) w) (q + 2 ^ 23 * M) ∧ Common.Law.Calls Sum.isRight (p.serve (recoding φ k) w) M := by
  have step {o : Y.Point ⊕ Move Y → Bool} {γ δ : Type} {p : Above₅ Y γ} {f : γ → Above₅ Y δ} {P : γ → Prop} {n m : ℕ} (h : Common.Law.Calls o p n)
      (l : Common.Leaves P p) (e : ∀ a, P a → Common.Law.Calls o (f a) m) : Common.Law.Calls o (p.bind f) (n + m) := by
    induction p generalizing n with
    | ret a => exact calls_mono (e a l) (Nat.le_add_left ..)
    | draw p c ih => exact fun b hb => ih b (h b hb) (l b)
    | ask x c ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => calls_mono (ih r (h.2 r) (l r)) (by have := h.1; omega)⟩
  induction p with
  | ret a => exact fun _ _ _ _ _ _ => ⟨trivial, trivial⟩
  | draw l c ih => exact fun q M w h a b => ⟨fun v hv => (ih v q M w h (a v hv) (b v hv)).1, fun v hv => (ih v q M w h (a v hv) (b v hv)).2⟩
  | ask x c ih =>
    intro q M w h a b
    obtain ⟨c1, c2, c3⟩ := recoding_counts hρ φ k x w h
    have a1 := a.1; have b1 := b.1
    exact ⟨calls_mono (step c1 c3 fun r hr => (ih r.1 _ _ r.2 hr (a.2 r.1) (b.2 r.1)).1) (by omega),
      calls_mono (step c2 c3 fun r hr => (ih r.1 _ _ r.2 hr (a.2 r.1) (b.2 r.1)).2) (by omega)⟩

theorem recoded_of (h : Handles fun _ => True) (s : Sees fun x => ¬ (x matches .start _)) : Recoded := fun Y K A R hr hs => by
  refine ⟨fun g V hg hV => ?_, fun q M hA x => ?_⟩
  swap
  · have := recoded_counts hr K.φ x.1.1 (A x) q M {} nofun (hA x).1 (hA x).2
    exact ⟨Common.Law.calls_map.2 this.1, Common.Law.calls_map.2 this.2⟩
  unfold winsTold wins
  refine congrFun (congrArg _ (bind_same fun x hx => ?_)) _
  rw [setup_law] at hx
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
  obtain ⟨a, -, d, hd, P, -, rfl⟩ := hx
  refine congrArg _ (recoded_run (pub := ((a, Common.image a.2 d.secret), d.estimate ∅)) (heeded_all h s hg ⟨hr, fun i S ⟨_, hi, hS, hl⟩ => ?_⟩) hg hV _ _ _
    ⟨{}, ⟨⟨((a, Common.image a.2 d.secret), d.estimate ∅), Y.C.toList.map .corrupt⟩,
      fun i => (((Glaze.Game.dealt (Γ := Y.G) (a, Common.image a.2 d.secret) d P i, fun _ => none), 0, fun _ => none), {}), {}⟩, ?_⟩
    ⟨fun _ _ _ => .none, fun _ => rfl, rfl, rfl⟩)
  · have : Y.Δ.rest (d.heldBy i) S i = Y.Δ.rest d S i := by unfold Dealer.rest; rw [held_twice]
    show Short (Y.Δ.shape (Y.Δ.rest (d.heldBy i) S i)) ∧
      (Y.ρ.checked (Y.Δ.rest (d.heldBy i) S i) (Y.Δ.shape (Y.Δ.rest (d.heldBy i) S i))).Passes 49 44.76 0.0159925
    rw [this]
    exact hs.check d (passes hs hd) S hS hl i hi
  · refine ⟨rfl, rfl, fun i => by simp [Log.Corrupt], rfl, ?_, ?_, ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩, nofun, ?_, nofun, fun _ _ _ => ⟨rfl, rfl⟩⟩
    · simp [joinsOf, List.filterMap_map]
    · simp [answersOf, List.filterMap_map]
    · rintro i run x ⟨o, n, m⟩; simp at m
    · rintro i - id (n | n | ⟨_, n⟩ | ⟨_, n⟩)
      exacts [(n rfl).elim, n.elim, n.elim, nomatch n]

end Refine.Glaze.Play
