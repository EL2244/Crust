import Refine.GlazeNamed.Proof.Recoded.Moves
import Refine.GlazeNamed.Proof.Watched.Top
import Refine.GlazeNamed.Proof.Watched.Count
import Refine.GlazeNamed.Proof.Carried.Top
import Refine.GlazeNamed.Argument.Same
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
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Common.Hop (calls_add calls_le)
open Common.Law (calls_mono)
open Common.Threshold.Witness (drawn)
open Answer
variable {Y : Setup} {α : Type} {K : Calls Y} {g : Y.Tables} {V : Y.Tables → Order Y.G → Input → Bytes → Option Bool} {pub : Public × Pair}
  {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G} {i : Party Y.ρ} {e : Seat Y}

theorem yields_passedIn (g : Y.Tables) (φ : Form) (B) (o : Option Pool) (S i) (x : Request) : ∃ x', Yields g (o.elim (pure x) (passedIn (Y := Y) φ B · S i x)) x' := by
  rcases o with _ | p
  · exact ⟨x, rfl⟩
  cases x <;> first | exact ⟨_, rfl⟩ | exact ⟨_, (passed_keeps g φ B p S i _).choose_spec.1⟩
/-- A request that makes and reads no proof runs alike. -/
theorem host_other {x : Request} (h1 : ¬ (x matches .prove _)) (h2 : ¬ (x matches .answer _)) (s : Hosted Y) :
    host (K.toFuns.recode V) g dealt (.inr (.send i e x)) s = host K.toFuns g dealt (.inr (.send i e x)) s := by
  have one (seed B σ s) : runs (K.toFuns.recode V) g dealt i e x seed B σ s = runs K.toFuns g dealt i e x seed B σ s := by
    unfold runs
    simp only [Funs.recode, step_recode σ h1 h2]
  have del (B) : delivered g dealt ((K.toFuns.recode V).X g B) = delivered g dealt (K.X g B) := rfl
  rw [host, host]
  cases x <;> simp only [one, del]
theorem host_both (hg : Y.Drawn g) (hV : ∀ B, Vets g B (V g B)) {s w} (m : Mirrored K.toFuns g pub dealt s) (ws : Watches w s) (hi : HasSigner i e) (x : Request) :
    ∃ x', Yields g ((w.pool i e).elim (pure x) (passedIn K.φ (w.order i e) · e.1 i x)) x' ∧ host (K.toFuns.recode V) g dealt (.inr (.send i e x)) s =
      (host K.toFuns g dealt (.inr (.send i e x')) s).map fun r =>
        (r.1.map fun out => (w.pool i e).elim out (shownOut K.φ (w.order i e) · x out), r.2) := by
  obtain ⟨t, c, sim⟩ := m
  have same {x : Request} (h : ¬ (x matches .prove _)) (u : PMF (Option Bytes × Hosted Y)) :
      u.map (fun r => (r.1.map fun out => (w.pool i e).elim out (shownOut K.φ (w.order i e) · x out), r.2)) = u := by
    refine (congrArg (PMF.map · u) (funext fun r => ?_)).trans (PMF.map_id u)
    have : (fun out => (w.pool i e).elim out (shownOut K.φ (w.order i e) · x out)) = id := funext fun out => by
      cases w.pool i e <;> cases x <;> first | exact (h rfl).elim | rfl
    rw [this]
    rcases r with ⟨_ | _, _⟩ <;> rfl
  have pools := ws.pools i e hi
  rw [ws.order hi] at same ⊢
  by_cases h1 : x matches .prove _
  · obtain ⟨m, rfl⟩ : ∃ m, x = .prove m := by cases x <;> first | exact ⟨_, rfl⟩ | cases h1
    refine ⟨.prove m, by cases w.pool i e <;> exact rfl, ?_⟩
    rw [host, host, if_neg (not_not.2 hi), if_neg (not_not.2 hi), PMF.map_bind]
    refine congrArg _ (funext fun seed => ?_)
    simp only [runs, Bool.false_eq_true, if_false, PMF.pure_map, Request.call, Signer.step, Signer.onPool]
    rcases ep : (s.signers i e).pool with _ | p
    · rfl
    obtain ⟨a, ea, sh⟩ := pools p ep
    obtain ⟨id, B, hd, r, M, z, -, -, -, big, eo⟩ := sim.living hi ep
    rw [show w.pool i e = _ from ea, eo]
    have := prove_both (V := V g (idle B)) (dl := dealt i) (K.reads g (idle B) hg) z big (sim.keys i).2.2.1 sh m (str seed) fun _ => 0
    dsimp only
    erw [this]
    rcases p.prove _ _ _ m (str seed) with _ | ⟨_ | _, _⟩ <;> rfl
  by_cases h2 : x matches .answer _
  swap
  · refine ⟨x, ?_, by rw [same h1, host_other h1 h2]⟩
    cases w.pool i e <;> cases x <;> first | exact (h2 rfl).elim | exact rfl
  obtain ⟨m, rfl⟩ : ∃ m, x = .answer m := by cases x <;> first | exact ⟨_, rfl⟩ | cases h2
  simp only [same (x := .answer m) h1]
  rw [host, if_neg (not_not.2 hi)]
  rcases ep : (s.signers i e).pool with _ | p
  · obtain ⟨m', y, e1, e2⟩ : ∃ m', Yields g ((w.pool i e).elim (pure (.answer m)) (passedIn K.φ (e.order 0 (s.file i e)) · e.1 i (.answer m))) (.answer m') ∧
        m'.take 32 = m.take 32 ∧ blockIn m' = blockIn m := by
      rcases w.pool i e with _ | a
      · exact ⟨m, rfl, rfl, rfl⟩
      · exact (passed_keeps g _ _ a _ i m).imp fun _ u => ⟨u.1, u.2.1, u.2.2.1⟩
    refine ⟨.answer m', y, ?_⟩
    rw [host, if_neg (not_not.2 hi)]
    simp only [runs, Bool.false_eq_true, if_false, Request.call, Signer.step, Signer.onPool, ep, e1, e2, PMF.pure_map]
  obtain ⟨a, ea, sh⟩ := pools p ep
  obtain ⟨id, B, hd, r, M, z, rs, -, -, big, eo⟩ := sim.living hi ep
  obtain ⟨m', y, e1, e2, e3⟩ := answer_both (dl := dealt i) hg (K.reads g (idle B) hg) (hV (idle B)) z big rs hi.2.1 sh m
  rw [show w.pool i e = _ from ea, eo]
  refine ⟨.answer m', y, ?_⟩
  rw [host, if_neg (not_not.2 hi)]
  simp only [runs, Bool.false_eq_true, if_false, Request.call, Signer.step, Signer.onPool, ep, e1, e2, eo]
  erw [e3]
  refine congrArg _ (funext fun seed => ?_)
  split
  swap; · rfl
  rw [PMF.pure_map, PMF.pure_map]
  rcases p.answer _ _ _ m' with _ | ⟨_ | _, _⟩ <;> simp only [Option.map, e1, e2]

theorem law_call (K : Funs Y) (y : Y.Point ⊕ Move Y) (s : Hosted Y) : lawWith (host K g dealt) (call (R := Replies Y) y) s = host K g dealt y s := by
  rw [call, lawWith]; exact PMF.bind_pure _
/-- A move that is passed on, shown through F and noted. -/
theorem noted_move (h : Handles fun _ => True) (hg : Y.Drawn g) (hk : Keys dealt) (y : Y.Point ⊕ Move Y) {β : Type} (F : Replies Y y → β) (s w)
    (m : Mirrored K.toFuns g pub dealt s) (ws : Watches w s) : ∃ p : PMF (β × Watch Y × Hosted Y),
      (host K.toFuns g dealt y s).map (fun r => (F r.1, r.2)) = p.map (fun a => (a.1, a.2.2)) ∧
      lawWith (host K.toFuns g dealt) (do let r ← call (R := Replies Y) y; pure (F r, ← noting pub.1 y r w)) s = p.map (fun a => ((a.1, a.2.1), a.2.2)) ∧
      ∀ a ∈ p.support, Mirrored K.toFuns g pub dealt a.2.2 ∧ Watches a.2.1 a.2.2 := by
  choose W hW using watch_move h hg hk y s w m ws
  let W' (a) := if c : a ∈ (host K.toFuns g dealt y s).support then W a c else w
  refine ⟨(host K.toFuns g dealt y s).map fun a => (F a.1, W' a, a.2), ?_, ?_, fun a ha => ?_⟩
  · rw [PMF.map_comp]; rfl
  · rw [law_bind, law_call, PMF.map_comp]
    refine bind_same fun a ha => ?_
    rw [law_bind, Yields.law K.toFuns g dealt (hW a ha).1 a.2, PMF.pure_bind]
    simp only [Function.comp, W', dif_pos ha]; rfl
  · obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
    simp only [W', dif_pos hb]
    exact (hW b hb).2
/-- On each move, recoding over the host has the law of the host with proofs in the crate's bytes. -/
theorem recoded_move (h : Handles fun _ => True) (hg : Y.Drawn g) (hk : Keys dealt) (hV : ∀ B, Vets g B (V g B)) (y : Y.Point ⊕ Move Y) (s w)
    (m : Mirrored K.toFuns g pub dealt s) (ws : Watches w s) : ∃ p : PMF (Replies Y y × Watch Y × Hosted Y),
      host (K.toFuns.recode V) g dealt y s = p.map (fun a => (a.1, a.2.2)) ∧
      lawWith (host K.toFuns g dealt) (recoding K.φ pub.1 y w) s = p.map (fun a => ((a.1, a.2.1), a.2.2)) ∧
      ∀ a ∈ p.support, Mirrored K.toFuns g pub dealt a.2.2 ∧ Watches a.2.1 a.2.2 := by
  have plain (y) := noted_move h hg hk y id s w m ws
  rcases y with z | ⟨i, e, x⟩ | ⟨i, r, file, kept⟩ | ⟨c, x⟩
  · exact (plain (.inl z)).imp fun p u => ⟨(PMF.map_id _).symm.trans u.1, u.2⟩
  swap; · exact (plain (.inr (.install i r file kept))).imp fun p u => ⟨(PMF.map_id _).symm.trans u.1, u.2⟩
  swap; · exact (plain (.inr (.coins c x))).imp fun p u => ⟨(PMF.map_id _).symm.trans u.1, u.2⟩
  obtain ⟨x', y, e'⟩ : ∃ x', Yields g ((w.pool i e).elim (pure x) (passedIn K.φ (w.order i e) · e.1 i x)) x' ∧
      host (K.toFuns.recode V) g dealt (.inr (.send i e x)) s = (host K.toFuns g dealt (.inr (.send i e x')) s).map fun r =>
        (r.1.map fun out => (w.pool i e).elim out (shownOut K.φ (w.order i e) · x out), r.2) := by
    by_cases hi : HasSigner i e
    · exact host_both hg hV m ws hi x
    · obtain ⟨x', y⟩ := yields_passedIn g K.φ (w.order i e) (w.pool i e) e.1 i x
      exact ⟨x', y, by rw [host, host, if_pos hi, if_pos hi, PMF.pure_map]; rfl⟩
  obtain ⟨p, e1, e2, hp⟩ := noted_move h hg hk (.inr (.send i e x'))
    (fun r : Option Bytes => r.map fun out => (w.pool i e).elim out (shownOut K.φ (w.order i e) · x out)) s w m ws
  exact ⟨p, e'.trans e1, by rw [recoding, law_bind, y.law K.toFuns g dealt s, PMF.pure_bind]; exact e2, hp⟩
theorem serve_run {Q σ τ : Type} {A : Q → Type} {h h' : (y : Q) → σ → PMF (A y × σ)} {F : (y : Q) → τ → Prog Q A (A y × τ)} {I : σ → τ → Prop}
    (step : ∀ y s w, I s w → ∃ p : PMF (A y × τ × σ), h' y s = p.map (fun a => (a.1, a.2.2)) ∧
      lawWith h (F y w) s = p.map (fun a => ((a.1, a.2.1), a.2.2)) ∧ ∀ a ∈ p.support, I a.2.2 a.2.1) (p : Prog Q A α) :
    ∀ s w, I s w → lawWith h' p s = lawWith h (Prod.fst <$> p.serve F w) s := by
  induction p with
  | ret a => exact fun _ _ _ => rfl
  | draw l k ih => exact fun s w m => congrArg l.bind (funext fun b => ih b s w m)
  | ask x k ih =>
    intro s w m
    obtain ⟨p, e1, e2, hp⟩ := step x s w m
    rw [lawWith, show (Prog.ask x k).serve F w = F x w >>= fun r => (k r.1).serve F r.2 from rfl, map_bind, law_bind, e1, e2, PMF.bind_map, PMF.bind_map]
    exact bind_same fun a ha => ih _ _ _ (hp a ha)
theorem recoded_run (h : Handles fun _ => True) (hg : Y.Drawn g) (hk : Keys dealt) (hV : ∀ B, Vets g B (V g B)) (p : Prog (Y.Point ⊕ Move Y) (Replies Y) α)
    (s w) (m : Mirrored K.toFuns g pub dealt s) (ws : Watches w s) : lawWith (host (K.toFuns.recode V) g dealt) p s =
      lawWith (host K.toFuns g dealt) (Prod.fst <$> p.serve (recoding K.φ pub.1) w) s :=
  serve_run (I := fun s w => Mirrored K.toFuns g pub dealt s ∧ Watches w s) (fun y s w u => recoded_move h hg hk hV y s w u.1 u.2) p s w ⟨m, ws⟩

/-! ## Counts -/
theorem looks_passedIn (hρ : Y.ρ ∈ rows) (φ : Form) (B) (o : Option Pool) (S i) (x : Request) : Looks (o.elim (pure x) (passedIn (Y := Y) φ B · S i x)) 9550 := by
  rcases o with _ | p
  · exact .pure _ _
  rw [Option.elim_some]
  unfold passedIn
  (repeat' split) <;> first | exact .pure _ _ | skip
  refine ((Looks.members (n := 382) (row_small hρ).1 fun j => ?_).map _).mono le_rfl
  unfold rewritten
  cases partsOf B p _ with
  | none => exact .pure _ _
  | some r =>
    exact (Looks.look _).bind fun _ => (Looks.via (Common.Ladder.law_calls_of_calls (rebuilt_shape ..).cheap.2)).bind (m := 0) fun _ => .pure _ _
theorem recoding_counts (hρ : Y.ρ ∈ rows) (ho : Y.Δ.OnRows) (φ : Form) (k : Public) (y : Y.Point ⊕ Move Y) (w : Watch Y) :
    Common.Law.Calls Sum.isLeft (recoding φ k y w) (y.isLeft.toNat + 2 ^ 17 * y.isRight.toNat) ∧
    Common.Law.Calls Sum.isRight (recoding φ k y w) y.isRight.toNat := by
  obtain ⟨n, e⟩ : ∃ n : ℕ, n = 2 ^ 16 := ⟨_, rfl⟩
  have move (y : Move Y) {β : Type} (F : y.Reply → β) :
      Common.Law.Calls Sum.isLeft (do let r ← call (R := Replies Y) (.inr y); pure (F r, ← noting k (.inr y) r w) : Above₅ Y _) n ∧
      Common.Law.Calls Sum.isRight (do let r ← call (R := Replies Y) (.inr y); pure (F r, ← noting k (.inr y) r w) : Above₅ Y _) 1 := by
    have l (r) : Looks (do pure (F r, ← noting k (.inr y) r w) : Above₅ Y _) n :=
      (e ▸ looks_noting hρ ho k (.inr y) r w : Looks _ n).bind (m := 0) fun _ => .pure _ _
    exact ⟨⟨Nat.zero_le _, fun r => (l r).1⟩, ⟨le_rfl, fun r => (l r).2⟩⟩
  have up : n ≤ 0 + 2 ^ 17 * 1 := by omega
  rcases y with z | ⟨i, a, x⟩ | ⟨i, r, file, kept⟩ | ⟨c, x⟩
  · exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩⟩
  swap; · exact ⟨calls_mono (move (.install i r file kept) id).1 up, (move (.install i r file kept) id).2⟩
  swap; · exact ⟨calls_mono (move (.coins c x) id).1 up, (move (.coins c x) id).2⟩
  have l := looks_passedIn hρ φ (w.order i a) (w.pool i a) a.1 i x
  rw [recoding]
  exact ⟨calls_le (m := n) l.1 (fun x' => (move (.send i a x') _).1) (show 9550 + n ≤ 0 + 2 ^ 17 * 1 by omega),
    calls_le (m := 1) l.2 (fun x' => (move (.send i a x') _).2) (by simp)⟩
theorem recoded_counts (hρ : Y.ρ ∈ rows) (ho : Y.Δ.OnRows) (φ : Form) (k : Public) (p : Prog (Y.Point ⊕ Move Y) (Replies Y) α) : ∀ q M w,
    Common.Law.Calls Sum.isLeft p q → Common.Law.Calls Sum.isRight p M →
    Common.Law.Calls Sum.isLeft (p.serve (recoding φ k) w) (q + 2 ^ 17 * M) ∧ Common.Law.Calls Sum.isRight (p.serve (recoding φ k) w) M := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => ⟨trivial, trivial⟩
  | draw l c ih => exact fun q M w a b => ⟨fun v hv => (ih v q M w (a v hv) (b v hv)).1, fun v hv => (ih v q M w (a v hv) (b v hv)).2⟩
  | ask x c ih =>
    intro q M w a b
    obtain ⟨c1, c2⟩ := recoding_counts hρ ho φ k x w
    have a1 := a.1; have b1 := b.1
    exact ⟨calls_le c1 (fun r => (ih r.1 _ _ r.2 (a.2 r.1) (b.2 r.1)).1) (by omega),
      calls_le c2 (fun r => (ih r.1 _ _ r.2 (a.2 r.1) (b.2 r.1)).2) (by omega)⟩

theorem wins_played (K : Funs Y) (g : Y.Tables) (A : Player Y) : wins K g A = ((played K g A).map fun z => Wins g z.1 z.2.1 z.2.2) True := by
  unfold wins played
  simp only [PMF.map_bind, PMF.map_comp]; rfl
theorem chance_mono {K K' : Funs Y} {A A' : Player Y} (h : ∀ g, Y.Drawn g → wins K g A = wins K' g A') : chance K A ≤ chance K' A' := by
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ?_) (le_iInf fun u => le_iInf fun mu => le_iInf fun le => ?_)
  · exact (iInf_le _ fun _ => 1).trans ((iInf_le _ measurable_const).trans ((iInf_le _ fun g => PMF.coe_le_one _ _).trans (by simp)))
  refine (iInf_le _ fun g => if Y.Drawn g then u g else 1).trans ((iInf_le _ (Measurable.ite measurable_drawn mu measurable_const)).trans
    ((iInf_le _ fun g => ?_).trans (lintegral_congr_ae (drawn_ae.mono fun g hg => if_pos hg)).le))
  dsimp only
  split
  · exact (h g ‹_›).le.trans (le g)
  · exact PMF.coe_le_one _ _

theorem recoded_of (h : Handles fun _ => True) : Recoded := fun Y K V R hr ho hs => by
  have law (g) (hg : Y.Drawn g) (hV : ∀ B, Vets g B (V g B)) (α A) : played (α := α) (K.toFuns.recode V) g A = played K g (recoded K.φ A) := by
    unfold played
    refine bind_same fun x hx => ?_
    rw [setup_law] at hx
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
    obtain ⟨a, -, d, hd, P, -, rfl⟩ := hx
    exact congrArg _ (recoded_run h hg (keys_dealt hr ho hs hd _ P) hV _ _ _ ⟨_, _, sim_first K g _ _ d P⟩ Watches.first)
  have win (g) (hg : Y.Drawn g) (hV : ∀ B, Vets g B (V g B)) (A : Player Y) : wins (K.toFuns.recode V) g A = wins K g (recoded K.φ A) := by
    rw [wins_played, wins_played, law g hg hV]
  refine ⟨fun g hg hV => ⟨law g hg hV, win g hg hV⟩, fun hV A => chance_mono fun g hg => win g hg (hV g · hg) A, fun A q M hA x => ?_⟩
  have := recoded_counts hr ho K.φ x.1.1 (A x) q M {} (hA x).1 (hA x).2
  exact ⟨Common.Law.calls_map.2 this.1, Common.Law.calls_map.2 this.2⟩
theorem vetted : Vetted := fun _ g B H tree ho h X k r s d x π hb hn hs hw => accepts_text ho g H tree B h X k r s d x π hs hb hn hw

end Refine.Glaze.Play
