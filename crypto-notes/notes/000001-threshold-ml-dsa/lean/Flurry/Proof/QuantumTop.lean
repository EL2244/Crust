import Flurry.Proof.QuantumRun
import Flurry.Proof.QuantumGrow
import Flurry.Proof.SetupCount
import Flurry.Proof.StrongTop
/-! # The reductions of the full game are quantum programs -/
noncomputable section
open Common
namespace Flurry.Setup
open Classical Finset Function Strong Hop
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {w qI j : ℕ}
  {Q' X I' T J α α' : Type} {R' : Q' → Type} {Y : X → Type}

theorem small_move : Small (Move.isHash (G := G) (I := I) (K := K)) Move.Reply := by
  refine small_of_kinds [Option Out, Option (Dig × Cover), Option Dig, Option Share, Option Tag, Option (Fin G.N → ZMod 512)]
    (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> infer_instance) fun x hx => ?_
  rcases x with x | _ | _ | _ | _ <;> try cases hx
  cases x with
  | h y => simp
  | g x =>
    cases x with
    | pair p x => cases x <;> simp
    | _ => simp
  | _ => cases hx
theorem small_left : Small Sum.isLeft (Side X Y) :=
  small_of_kinds [Out] (by simp only [List.forall_mem_cons]; exact ⟨inferInstance, nofun⟩) fun
    | .inl _, _ => List.mem_singleton_self _
    | .inr _, h => nomatch h
theorem solves_of [Nonempty α'] {o' : Q' → Bool} {F : Adversary G I K w → I' → Prog Q' R' α'} {fits : T → Prop} {k n n' : ℕ}
    {L : Layer _ (Move.Reply (G := G) (I := I) (K := K)) (Output G I w) I' R' α'} {data : L.σ → T} {c} {size : T → ℕ∞}
    (h : Shaped L Move.isHash o' data fits c n' k False) (hc : c 1 = k) (l : n' ≤ n) (hF : ∀ A, F A = L.run A)
    (u : Uniform L.ν (kinds G)) (sm : Small o' R') (f : ∀ t, fits t → size t < ⊤)
    (g : Fills L Move.isHash (fun s => size (data s)) 2) {same} (p : Local L Move.isHash data same) : Solves o' F size same k n :=
  have ⟨ans, r⟩ := (h.mono l f).reduction hF hc u small_move sm (.inl le_rfl)
  ⟨L, data, ans, r, fun _ 𝒜 _ h𝒜 i => g.run 𝒜 h𝒜 i, p.answers r.2.1⟩
theorem local_unit (L : Layer I' (Move.Reply (G := G) (I := I) (K := K)) α J R' α') :
    Local L Move.isHash (fun _ => ()) fun _ _ _ => True := fun _ s _ _ _ => ⟨s, rfl, rfl⟩
theorem adds_zero (L : Layer I' (Move.Reply (G := G) (I := I) (K := K)) α J R' α') : Fills L Move.isHash (fun _ => 0) 2 :=
  ⟨fun _ => leaves_mono (leaves_true' _) fun _ _ => rfl, fun _ _ => leaves_mono (leaves_true' _) fun _ _ => zero_le⟩

/-! ## The layers above the simulator -/
variable (S : Strings G K)
abbrev idealL := layerOf (firstOf (I := I)) (hostOf S) (lastOf (w := w) S)
theorem run_idealL (𝒜 : Adversary G I K w) : (idealL S).run 𝒜 = fun a => toIdeal S 𝒜 a.1 a.2 :=
  (run_layerOf ..).trans (funext fun a => (toIdeal_eq S 𝒜 a).symm)
theorem run_over (L : Layer (Rho × Mat) (Call.Reply (G := G)) (Many G w) I' R' α') (𝒜 : Adversary G I K w) (i : I') :
    ((idealL S).comp L).run 𝒜 i = L.run (fun a => toIdeal S 𝒜 a.1 a.2) i := by rw [composes, run_idealL]
theorem above_idealL (N0 : 0 < G.N) (bd : Bounded I K qI) : ShapedAbove (idealL (I := I) (w := w) S) Move.isHash Call.isHash
    (fun _ => ()) (fun _ => True) id (2 * G.N ^ 2 * (qI + 1)) 2 j False := by
  have l1 : G.N ≤ G.N ^ 2 := Nat.le_self_pow two_ne_zero _
  have l2 := Nat.mul_le_mul_right qI l1
  refine above_layerOf (fun x hx => ?_) ?_
  · rcases x with x | _ | _ | _ | _ <;> try cases hx
    refine ⟨x, id, hx, fun s => ?_⟩
    cases x with
    | g y => simp [hostOf, host, below, act_run_bind, Keys.down, down]
    | h y => simp [hostOf, host, below, act_run_bind, Keys.down, down]
    | _ => cases hx
  · rintro c n (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have ht y (_ : y.isHash) : (Call.isHash (G := G) y).toNat ≤ 1 := Bool.toNat_le _
      refine ⟨fun _ => ((calls_draws ht bd).map.mono (by nlinarith)).law, fun x s hx =>
        (((costs_host (b := 0) ht bd S True _ 0 (fun _ h _ _ => by simp [h]) N0 x s.1).mono ?_).map).law,
        fun x s => ((costs_certified ht bd S x _).map.mono (by nlinarith)).law⟩
      cases x with
      | core x => simp [show x.isHash = false by simpa [Move.isHash] using hx]
      | _ => simp
    · have ht y (h : y.isHash) : (!Call.isHash (G := G) y).toNat ≤ 0 := by simp [h]
      refine ⟨fun _ => ((calls_draws (o := (!·.isHash)) ht bd).map.mono (by simp)).law, fun x s hx =>
        (((costs_host (o := (!·.isHash)) (b := 1) ht bd S True _ 0 (fun _ _ _ _ => Bool.toNat_le _) N0 x s.1).mono ?_).map).law,
        fun x s => ((costs_certified (o := (!·.isHash)) ht bd S x _).map.mono (by simp)).law⟩
      cases x with
      | core x => exact (Bool.toNat_le _).trans one_le_two
      | _ => simp
theorem sending_idealL (N0 : 0 < G.N) (bd : Bounded I K qI) : Sending (idealL (I := I) (w := w) S) Move.isHash Call.isHash 2 := by
  have ht y (h : y.isHash) : (!Call.isHash (G := G) y).toNat ≤ 0 := by simp [h]
  refine sending_layerOf (fun _ => (calls_draws (o := (!·.isHash)) ht bd).map.mono (by simp)) fun x s =>
    ((costs_host (o := (!·.isHash)) (b := 1) ht bd S True _ 0 (fun _ _ _ _ => Bool.toNat_le _) N0 x s.1).mono ?_).map
  cases x with
  | core x => exact Nat.le_mul_of_pos_left _ two_pos
  | _ => simp [Move.isHash]
theorem local_idealL {L : Layer (Rho × Mat) (Call.Reply (G := G)) (Many G w) I' R' α'} {data : L.σ → Tables G}
    (h : Local L Call.isHash data sameAt) : Local ((idealL (I := I) S).comp L) Move.isHash (fun s => data s.2) Tables.Same := by
  refine .lower (fun x hx => ?_) h
  rcases x with x | _ | _ | _ | _ <;> try cases hx
  have E (s) : hostOf (I := I) S (.core x) s = (·, s) <$> call x := by
    cases x with
    | g y => simp [hostOf, host, below, act_run_bind, Keys.down, down]
    | h y => simp [hostOf, host, below, act_run_bind, Keys.down, down]
    | _ => cases hx
  refine ⟨x, id, hx, fun t t' e => ?_, fun s => congrArg inLayer (E s)⟩
  cases x with
  | g y => cases y <;> exact e
  | h y => exact e
  | _ => trivial
abbrev wrapL (G : Setting) (w : ℕ) := layerOf (R := Call.Reply (G := G)) (R' := Call.Reply (G := G)) (fun i : Rho × Mat => pure (i, i))
  (fun x s => (·, s) <$> call x) fun (f : Many G w) s => after s.1 s.2 f
theorem run_wrapL (ℬ : Rho × Mat → Prog (Call G) Call.Reply (Many G w)) :
    (wrapL G w).run ℬ = fun a => wrap (fun r A => ℬ (r, A)) a.1 a.2 := by
  rw [run_layerOf]; funext i
  show (ℬ i).serve _ i >>= _ = _
  rw [serve_still, via_self, wrap_eq]; simp
theorem above_wrapL : ShapedAbove (wrapL G w) Call.isHash Call.isHash (fun _ => ()) (fun _ => True) id (7 * w) 1 j False := by
  refine above_layerOf (fun x hx => ⟨x, id, hx, fun _ => rfl⟩) ?_
  rintro c n (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨fun _ => trivial, fun x _ hx => ⟨by simp [hx], fun _ => trivial⟩,
      fun f s => ((after_calls (k := 1) (fun _ => Bool.toNat_le _) s.1 s.2 f).mono (by omega)).law⟩
  · exact ⟨fun _ => trivial, fun x _ hx => ⟨Bool.toNat_le _, fun _ => trivial⟩,
      fun f s => ((after_calls (o := (!·.isHash)) (k := 0) (fun _ => le_rfl) s.1 s.2 f).mono (by omega)).law⟩
theorem sending_wrapL : Sending (wrapL G w) Call.isHash Call.isHash 1 :=
  sending_layerOf (fun _ => trivial) fun _ _ => ⟨(one_mul _).ge, fun _ => trivial⟩

/-! ## The simulator beside a game on vectors -/
/-- The whole reduction for a core that calls H on the left and a game on the right. -/
theorem solves_beside {Q τ σ β : Type} {R : Q → Type} [∀ x, Nonempty (R x)] (N0 : 0 < G.N) (bd : Bounded I K qI)
    (A : J → Mat) (core : J → Core G (Side Q R)) (E : Forgery G → Prop → Read → Mem G → Kept G → Prop)
    (eh : ∀ j y, (core j).h y = call (Sum.inl (Sum.inl y)))
    (hc : ∀ (m : (Bytes ⊕ Q) ⊕ Own G → Bool) j, (∀ t, Within m Fin' 0 _ (act ((core j).key t))) ∧
      (∀ i, Within m Fin' 1 _ (act ((core j).early i))) ∧ ∀ τ i c, Within m Fin' 1 _ (act ((core j).last τ i c)))
    (hs : ∀ j, Still (core j)) (l : I' → PMF β) (start : I' → β → J × τ × σ) (h : τ → (x : Q) → σ → PMF (R x × σ)) {F : Adversary G I K w → I' → P Prop}
    (hF : ∀ 𝒜 i, F 𝒜 i = sample (l i) >>= fun b => beside (h (start i b).2.1)
      (simulate (A (start i b).1) (core (start i b).1) (wrap (toIdeal S 𝒜)) E) (start i b).2.2) :
    Solves (fun _ => true) F Tables.size Tables.Same 2 (8 * (G.N + 4) * (G.N ^ 2 * (qI + 1) + 6) + 42 * w) := by
  have one (m : (Bytes ⊕ Q) ⊕ Own G → Bool) (y n) (l : (m (.inl (.inl y))).toNat ≤ n) :
      Law.Calls (R := Over G (Side Q R)) m (call (Sum.inl (Sum.inl y))) n := ⟨l, fun _ => trivial⟩
  have s := above_sim (o' := Sum.isLeft) (A := A) (core := core) (last := fun j => reading (sim (A j) (core j)) (A j) E) (w := 7 * 1)
    (j := 2) _ eh (fun _ _ => ⟨rfl, le_rfl, fun _ => trivial⟩) hc (fun y => one _ y _ le_rfl) (fun y => one _ y _ le_rfl)
    (fun j rho f s => reading_calls (fun y K => Count.readF_calls (fun y => eh j y ▸ one _ y _ le_rfl) y K) _ _ _ _ _)
    fun j rho f s => reading_calls (n := 0) (fun y K => Count.readF_calls (fun y => eh j y ▸ one _ y _ le_rfl) y K) _ _ _ _ _
  have all := Shaped.comp one_le_two (above_idealL (w := w) S N0 bd) (Shaped.comp one_le_two above_wrapL
    (Shaped.comp one_le_two s (shaped_besideL (α := Prop) l start h 2)))
  refine solves_of (Shaped.recode all (fun t => t.2.2.1) (fun t => ((), (), t, ())) (fun _ => rfl) fun _ h => h.2.2.1) rfl
    (by simp only [id, show max 1 2 = 2 from rfl, max_self]; ring_nf; omega) (fun 𝒜 => funext fun i => ?_)
    (uniform_comp (uniform_layerOf ..) (uniform_comp (uniform_layerOf ..) (uniform_comp uniform_own (uniform_layerOf ..))))
    (small_const _) (fun _ h => Tables.Finite.size h)
    (Fills.lower (sending_idealL S N0 bd) (Fills.lower sending_wrapL (Fills.upper (adds_sim hs _))))
    (local_idealL S (.lower (fun x hx => ⟨x, id, hx, fun _ _ e => e, fun _ => rfl⟩) (.upper (local_sim _))))
  rw [composes, composes, composes, run_besideL, hF, run_idealL, run_wrapL]
  simp only [run_playL]
  rfl

/-- The host of the reduction for one deferred nonce. -/
def turn {L : Type} (row : L → Row) (ν : ℕ) (A : Mat) (b : Vec 6 Fq) : (x : Pool.Call L) → Pool.State L → PMF (x.Reply × Pool.State L)
  | .early i, s => if s.turn = ν then do
      let g := s.off i + 1; let r ← (row i).wide (g + 1)
      let v := (← Pool.rest (row i).σ1 64 g r.1, ← Pool.rest (row i).σ2 64 g r.2)
      pure (b + image A v, { s with turn := s.turn + 1, ahead := update s.ahead i (some r) })
    else Pool.world row ν A (.early i) s
  | x, s => Pool.world row ν A x s
theorem solvers : Solvers := by
  intro G I _ K S qI w N0 bd n all free
  have l1 : G.N ≤ G.N ^ 2 := Nat.le_self_pow two_ne_zero _
  have pre {X : Type} {Y : X → Type} {β γ} (l : PMF β) (f : _ → _ → β → γ) : Law.Calls (R := Side X Y) Sum.isLeft (do
      let id ← (each G.N fun _ => I.keygen).via fun y => call (Sum.inl y)
      let kem ← (each G.N fun _ => K.keygen).via fun y => call (Sum.inl y)
      let u ← sample l; pure (f id kem u)) (2 * (G.N * qI)) :=
    Law.calls_mono (calls_add (on_left (.each fun _ => bd.1)) fun _ => calls_add (b := 0) (on_left (.each fun _ => bd.2.2.2.1))
      fun _ _ _ => trivial) (by omega)
  have big : 4 * (G.N + 2) + 2 * G.N ^ 2 * ((G.N + 2) * (qI + 1)) + 7 * w ≤ n := by simp only [n]; ring_nf; omega
  refine ⟨fun p => ?_, fun x => ?_, ?_, fun τ => ⟨?_, fun a1 a2 => ?_, ?_⟩⟩
  · refine solves_of (shaped_runL S False (fun pk => _) (fun t => fun i => (t.2.2.1 i).1) (fun t => t.2.2.2)
      (fun t => update (fun i => (t.2.1 i).1) p t.1) (fun t => fun
        | .sign i m => if i = p then call (Sum.inr m) else
          (keyed (fun i => (t.2.1 i).2) (fun i => (t.2.2.1 i).2) (.sign i m)).via fun y => call (Sum.inl y)
        | x => (keyed (fun i => (t.2.1 i).2) (fun i => (t.2.2.1 i).2) x).via fun y => call (Sum.inl y))
      (fun y _ _ => ((y.2.2.passed.find? fun x => x.1 = p ∧ (p, x.2.1) ∉ y.2.2.signed).map (·.2)).getD default) N0 bd
      (fun pk => pre (unif _) fun id kem own => (pk, id, kem, own)) (fun t y => ?_) 1) rfl big (fun 𝒜 => funext fun pk => ?_)
      uniform_gin small_left (fun _ _ => ENat.top_pos) (adds_zero _) (local_unit _)
    · cases y with
      | sign i u => dsimp only; split_ifs; exacts [⟨Nat.zero_le _, fun _ => trivial⟩, on_left (keyed_calls bd _ _ _)]
      | _ => exact on_left (keyed_calls bd _ _ _)
    · rw [run_runL]; simp only [toEuf, LawfulMonad.bind_assoc, pure_bind]; rfl
  · refine solves_of (shaped_runL S True (fun ch : K.EK × K.CT × PairKey => _) (fun t => update (fun i => (t.2.2.1 i).1) x.2 t.1.1)
      (fun t j => t.2.2.2 j j) (fun t i => (t.2.1 i).1) (fun t => fun
        | .encaps n i j k => if (i, j) = x then pure t.1.2 else
          (fun c => (c.1, if (i, j) ∈ pairs G ∧ toLex (i, j) < toLex x then t.2.2.2 i j else c.2)) <$>
            (keyed (fun i => (t.2.1 i).2) (fun i => (t.2.2.1 i).2) (.encaps n i j k)).via fun y => call (Sum.inl y)
        | .decaps n i j c => if j = x.2 then (·.getD 0) <$> call (Sum.inr c) else
          (keyed (fun i => (t.2.1 i).2) (fun i => (t.2.2.1 i).2) (.decaps n i j c)).via fun y => call (Sum.inl y)
        | y => (keyed (fun i => (t.2.1 i).2) (fun i => (t.2.2.1 i).2) y).via fun y => call (Sum.inl y))
      (fun y => Beyond y.1) N0 bd (fun ch => pre (unif (Party G → Party G → PairKey)) fun id kem u => (ch, id, kem, u))
      (fun t y => ?_) 1) rfl big (fun 𝒜 => funext fun ch => ?_) uniform_gin small_left
      (fun _ _ => ENat.top_pos) (adds_zero _) (local_unit _)
    · cases y with
      | sign i u => exact on_left (keyed_calls bd _ _ _)
      | encaps n i j k =>
        dsimp only; split_ifs
        exacts [trivial, Law.calls_map.2 (on_left (keyed_calls bd _ _ _)), Law.calls_map.2 (on_left (keyed_calls bd _ _ _))]
      | decaps n i j c =>
        dsimp only; split_ifs; exacts [Law.calls_map.2 ⟨Nat.zero_le _, fun _ => trivial⟩, on_left (keyed_calls bd _ _ _)]
    · rw [run_runL]; simp only [toKem, LawfulMonad.bind_assoc, pure_bind]; rfl
  · let L := playL (J := Rho × Mat) (V := fun _ : Bytes => Out) GIn.law (·.2) (fun a => real (G := G) a.2)
      (fun _ => (fun p => ⟨(pairKey · p), 0, 0, 0⟩) <$> sample (unif _)) fun a => readingAll (w := w) (real a.2) a.2 fun f _ x _ _ =>
        let d := epsilon fun d => ∃ i j, i ≠ j ∧ (x i).2.1 = (x j).2.1 ∧ d = (f.sig i).z - (f.sig j).z
        (d, -a.2.app d)
    have e : (Sum.elim all fun _ => true : Bytes ⊕ GIn G → Bool) = fun _ => true := funext fun x => by cases x <;> rfl
    have t : L.Steps Call.isHash (fun _ => true) (fun _ => True) (2 * G.N + 4 + 7 * w) :=
      steps_playL (I := fun _ => True) (fun _ _ _ => trivial) (fun a => real_within a.2)
        (fun x _ => by cases x <;> simp only [Costs.step] <;> omega) fun a _ _ _ => Law.calls_mono
        (readingAll_calls (o := fun _ => true) (c := real _) (a := 1) (fun _ _ => And.intro le_rfl fun _ => trivial) _ _ _ _ _)
        (by omega)
    have s : Shaped L Call.isHash all (fun _ => ()) (fun _ => True) (max · 1) (2 * G.N + 4 + 7 * w) 1 False :=
      ⟨_, fun _ => True, reads_playL (fun _ => ()) (fun _ x => call (Sum.inr x)) (fun _ y => call (Sum.inl y)) (fun _ _ _ => rfl)
        (fun _ _ _ => rfl) (fun _ _ _ => ⟨le_max_right .., fun _ => trivial⟩) fun _ _ _ => ⟨rfl, le_max_left .., fun _ => trivial⟩,
        e ▸ t, fun _ _ => trivial, False.elim⟩
    refine solves_of (fits := fun _ => True) (Shaped.recode (Shaped.comp le_rfl (above_idealL (w := w) S N0 bd) s) (fun _ => ()) (fun _ => ((), ()))
      (fun _ => rfl) fun _ _ => trivial) rfl (by simp only [n, max_self]; ring_nf; omega) (fun 𝒜 => funext fun a => ?_)
      (uniform_comp (uniform_layerOf ..) uniform_gin) (small_const _) (fun _ _ => ENat.top_pos) (adds_zero _) (local_unit _)
    refine Eq.symm ((run_over ..).trans ((run_playL ..).trans ?_)); rfl
  · have : ∀ x : Pool.Call (Slot G), Nonempty x.Reply := fun | .early _ => ⟨0⟩ | .last _ => ⟨0⟩
    exact solves_beside S N0 bd (J := Mat) id pooled (won Past) (fun _ _ => rfl)
      (fun m A => ⟨fun _ => .act fun _ h _ _ => h, fun _ => .act fun _ h => ⟨Bool.toNat_le _, fun _ => h⟩,
        fun _ _ _ => .act fun _ h => ⟨Bool.toNat_le _, fun _ => h⟩⟩)
      (fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩) (fun _ => Ladder.restAt 64 64 0) (fun i r => (i.1.2, (i.1.2, i.2 + image i.1.2 r), .empty))
      (fun u => turn (fun i => G.row i.2) τ u.1 u.2) fun _ _ => by
        unfold toNonce Pool.toMlwe Ladder.widenM Ladder.widen Pool.solver toPool; rfl
  · exact solves_beside S N0 bd (J := Mat × Vec 6 Fq) (·.1) (fun j => leaking j.1 τ j.2) (wonAt Past τ) (fun _ _ => rfl)
      (fun m j => ⟨fun _ => .act fun K h => by dsimp only [leaking]; split_ifs; exacts [h, fun _ _ _ _ => h],
        fun _ => putOff_within _ _, fun _ _ _ => .act fun K h => by
          dsimp only [leaking]; split_ifs; exacts [⟨Bool.toNat_le _, fun _ => h⟩, fun _ _ => h]⟩)
      (fun j => still_leaking j.1 τ j.2) (fun _ => (G.machine a1 a2).opening) (fun i x => ((i.1.2, i.2 + image i.1.2 (x.1 + x.2)), (), (G.machine a1 a2).first,
        ((G.machine a1 a2).opened x Set.univ)⁻¹ • (G.machine a1 a2).opened x)) (fun _ => (G.machine a1 a2).answer) fun _ _ => by
        unfold toKey Machine.toMlwe toLeak; rfl
  · have one (m : Bytes ⊕ Own G → Bool) (y n) (l : (m (.inl y)).toNat ≤ n) :
        Law.Calls (R := Over G fun _ => Out) m (call (Sum.inl y)) n := ⟨l, fun _ => trivial⟩
    have s := above_sim (o' := all) (J := (Rho × Mat) × Vec 6 Fq) (A := (·.1.2)) (core := fun i => solo (target i.1.2 i.2 τ))
      (last := fun i => readingAll (w := w) (sim i.1.2 (solo (target i.1.2 i.2 τ))) i.1.2 fun f _ x _ K =>
        (((List.ofFn fun i => ((x i).1, (x i).2.1, (f.sig i).z)).find? fun y => K.set (y.1 ++ w1Encode y.2.1) = none).getD
          ([], 0, 0) : World.Target)) (w := 7 * 1 * w) (j := 2) _ (fun _ _ => rfl) (fun _ _ => ⟨rfl, le_rfl, fun _ => trivial⟩)
      (fun m i => ⟨fun _ => ownKey_within _ _, fun _ => putOff_within _ _, fun _ _ _ => ownHint_within _ _ _ _⟩)
      (fun y => one _ y _ le_rfl) (fun y => one _ y _ le_rfl)
      (fun i rho f s => readingAll_calls (fun y K => Count.readF_calls (fun y => one _ y _ le_rfl) y K) _ _ _ _ _)
      fun i rho f s => Law.calls_mono (readingAll_calls (a := 0) (fun y K => Count.readF_calls (fun y => one _ y _ le_rfl) y K)
        _ _ _ _ _) (by simp)
    refine solves_of (Shaped.recode (Shaped.comp one_le_two (above_idealL (w := w) S N0 bd) (shaped_of_above s)) (·.2)
      (fun t => ((), t)) (fun _ => rfl) fun _ h => h.2) rfl (by simp only [n, show max 1 2 = 2 from rfl]; ring_nf; omega)
      (fun 𝒜 => funext fun i => ?_) (uniform_comp (uniform_layerOf ..) uniform_own) (small_const _)
      (fun _ h => Tables.Finite.size h) (Fills.lower (sending_idealL S N0 bd)
        (adds_sim (fun _ => ⟨ownKey_still _, putOff_still, ownHint_still⟩) _)) (local_idealL S (local_sim _))
    refine Eq.symm ((run_over ..).trans ((run_playL ..).trans ?_)); rfl
end Flurry.Setup
