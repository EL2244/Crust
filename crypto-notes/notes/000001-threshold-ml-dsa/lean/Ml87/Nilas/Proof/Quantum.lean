import Ml87.Nilas.Proof.QuantumCore
-- A copy of `Nilas.Proof.Quantum` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The forger of an identity key and the solver of MSIS as quantum programs -/
noncomputable section
namespace Nilas.Layers
open Common Common.Hop Quantum ShortLived ShortLived.Layers Nilas.Plan Classical Function
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {qI : ℕ}

/-! ## A layer that plays the game, with the protocol's points private -/
section Playing
variable {I' Q α' C : Type} {R : Q → Type}
  (first : I' → Prog (Q ⊕ Point I.PK P.b) (Two R Point.Ans) (((Rho × Mat) × List I.PK) × C × State P I))
  (step : C → (x : Move P I) → State P I → Prog (Q ⊕ Point I.PK P.b) (Two R Point.Ans) (x.Reply × State P I))
  (last : C → Output I → Prog (Q ⊕ Point I.PK P.b) (Two R Point.Ans) α')
def playing : Layer ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) I' R α' :=
  ⟨C × State P I, Point I.PK P.b, Point.Ans, Point.law, first, fun x s => (fun r => (r.1, s.1, r.2)) <$> step s.1 x s.2,
    fun out s => last s.1 out⟩
theorem playing_run (𝒜 : Adversary P I) (i : I') : (playing first step last).run 𝒜 i =
    aside Point.law (first i >>= fun y => (𝒜 y.1).serve (step y.2.1) y.2.2 >>= fun r => last y.2.1 r.1) := by
  refine congrArg (aside _) (congrArg (Prog.bind _) (funext fun y => ?_))
  exact (congrArg (Prog.bind · _) (ShortLived.Layers.serve_const step y.2.1 (𝒜 y.1) y.2.2)).trans (Law.map_bind ..)
variable {o' : Q → Bool} {f : (x : Point I.PK P.b) → Prog (Q ⊕ Point I.PK P.b) (Two R Point.Ans) x.Ans}
theorem shaped_playing {c : ℕ → ℕ} {w j : ℕ} {adds : Prop} (hp : ∀ k x g, step k (.point x) g = (·, g) <$> f x)
    (hw : ∀ x k, Weigh o' k (f x) (c k)) (h1 : ∀ i, (first i).Calls (Sum.elim o' fun _ => true) w)
    (h2 : ∀ k x g, ¬ x.isOracle → (step k x g).Calls (Sum.elim o' fun _ => true) w)
    (h3 : ∀ k out, Law.Calls (Sum.elim o' fun _ => true) (last k out) w)
    (ha : adds → Added Move.isOracle o' (fun _ : Unit => onPoint (P := P) (I := I) f) j) :
    Shaped (playing first step last) Move.isOracle o' (fun _ => ()) (fun _ : Unit => True) c w j adds := by
  refine ⟨fun _ => onPoint f, fun _ => True, ⟨fun s x hx => ?_, fun _ x k hx => ?_⟩,
    ⟨fun i => spends_of (P := fun _ => True) (h1 i).law (leaves_true _),
      fun x s hx _ => spends_of (P := fun _ => True) (h2 _ x _ hx).map.law (leaves_true _), fun out s _ => h3 _ out⟩,
    fun _ _ => trivial, ha⟩
  · cases x with
    | point x =>
      show (fun r => (r.1, s.1, r.2)) <$> step s.1 (.point x) s.2 = _
      rw [hp]
      exact Functor.map_map ..
    | _ => cases hx
  · cases x with
    | point x => exact hw x k
    | _ => cases hx
theorem point_playing (hp : ∀ k x g, step k (.point x) g = (·, g) <$> f x) (x s) :
    (playing first step last).host (.point x) s = (·, s) <$> f x := by
  show (fun r => (r.1, s.1, r.2)) <$> step s.1 (.point x) s.2 = _
  rw [hp]
  exact Functor.map_map ..
/-- A layer with its routine named. -/
theorem pinned {T : Type} (L : Layer ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) I' R α')
    (data : L.σ → T) {F fits route k n c} (h : ∀ x s, L.host (.point x) s = (·, s) <$> route (data s) x)
    (r : ∃ ans, Hop.Reduction L Move.isOracle o' F data fits ans (kinds P) k n c) : Solves P I L.ν o' F fits route k n c :=
  let ⟨ans, r⟩ := r; ⟨L.σ, L.first, L.host, L.last, data, ans, h, r⟩
theorem forwards_playing (hp : ∀ k x g, step k (.point x) g = (·, g) <$> f x)
    (hf : ∀ x, ∃ (y : Q ⊕ Point I.PK P.b) (e : Two R Point.Ans y = x.Ans), Sum.elim o' (fun _ => true) y = true ∧
      f x = .ask y fun r => .ret (cast e r)) : Forwards (playing first step last) Move.isOracle o' := fun x s hx => by
  cases x with
  | point x =>
    obtain ⟨y, e, hy, h⟩ := hf x
    refine .inr ⟨y, e, hy, ?_⟩
    show (fun r => (r.1, s.1, r.2)) <$> step s.1 (.point x) s.2 = _
    rw [hp, h]; rfl
  | _ => cases hx
end Playing
theorem serve_cut {Q σ β : Type} {R : Q → Type} (w : ℕ) (h : (x : Move P I) → σ → Prog Q R (x.Reply × σ)) (𝒜 : Adversary P I) (i s)
    (f : Output I × σ → Prog Q R β) :
    (cut w 𝒜 i).serve h s >>= f = (𝒜 i).serve h s >>= fun r => f ({ r.1 with sigs := r.1.sigs.take w }, r.2) :=
  (congrArg (Prog.bind · f) (Law.serve_bind ..)).trans (Law.bind_assoc ..)
theorem point_via {Q : Type} {R : Q → Type}
    (f : (x : Point I.PK P.b ⊕ ℕ × Bytes) → Prog Q R (Two Point.Ans (fun _ => Option I.Sig) x)) (a x) (g : State P I) :
    (host P I a (.point x) g).via f = (·, g) <$> f (.inl x) := rfl

/-! ## The solver of MSIS -/
variable (P I) in
def msisFirst (n : ℕ) (a : Rho × Mat) : Prog (Bytes ⊕ Point I.PK P.b) (Two (fun _ => Out) Point.Ans)
    (((Rho × Mat) × List I.PK) × ((Rho × Mat) × List (I.PK × I.SK)) × State P I) :=
  up ((fun ks => ((a, (List.ofFn ks).map (·.1)), (a, List.ofFn ks), ⟨List.ofFn ks, [], fun _ => none, 0, []⟩)) <$>
    each n fun _ => I.keygen)
def msisEnd (w : ℕ) (a : Rho × Mat) (out : Output I) : Prg (Vec 7 Fq × Vec 8 Fq) := do
  let pts ← (out.sigs.take w).mapM fun s => (fun x => (x.2.1, s)) <$> recompute call (out.c.pk a) (formatted out.ctx out.M) s
  let pair := (pts.product pts).find? fun x => x.1.1 = x.2.1 ∧ x.1.2 ≠ x.2.2
  pure (pair.elim 0 fun x => (x.1.2.z - x.2.2.z, -(a.2.app (x.1.2.z - x.2.2.z))))
variable (P I) in
def msisLayer (n w : ℕ) := playing (msisFirst P I n) (fun c x g => (host P I c.1 x g).via (plainly P I c.2))
  fun c out => up (msisEnd w c.1 out)
theorem toMsis_eq (n w : ℕ) (𝒜 : Adversary P I) : toMsis P I n (cut w 𝒜) = (msisLayer P I n w).run 𝒜 := funext fun a => by
  refine Eq.trans ?_ (playing_run ..).symm
  refine Eq.trans ?_ ((aside_up_bind ..).trans (Law.map_bind ..)).symm
  refine congrArg (Prog.bind _) (funext fun ks => ?_)
  refine (aside_bind_up ..).symm.trans (congrArg (aside _) ?_)
  rw [Hop.via_serve]
  exact serve_cut w ..
theorem calls_plainly (hI : Bounded I qI) (keys : List (I.PK × I.SK)) {c} : (∀ x, (plainly P I keys (.inl x)).Calls c 1) ∧
    ∀ y, (plainly P I keys (.inr y)).Calls c qI := by
  refine ⟨fun x => by cases x <;> exact Prog.Calls.call_one _, fun y => ?_⟩
  unfold plainly
  dsimp only
  split
  · simpa using Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) (hI.2.1 _ _)
  · trivial
theorem calls_up' {Q Z α : Type} {R : Q → Type} {V : Z → Type} {a : Q → Bool} {b : Z → Bool} {p : Prog Q R α} {n : ℕ}
    (h : p.Calls a n) : (up p : Prog (Q ⊕ Z) (Two R V) α).Calls (Sum.elim a b) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem solves_msis (hI : Bounded I qI) (n w : ℕ) : Solves P I Point.law (fun _ : Bytes => true)
    (fun 𝒜 => toMsis P I n (cut w 𝒜)) (fun _ : Unit => True) (fun _ x => plainly P I [] (.inl x)) 1 (perMove P n qI + 3 * w) 1 := by
  have hp (k : (Rho × Mat) × List (I.PK × I.SK)) (x) (g : State P I) :
      (host P I k.1 (.point x) g).via (plainly P I k.2) = (·, g) <$> plainly P I [] (.inl x) := by
    rw [point_via]; cases x <;> rfl
  refine pinned (msisLayer P I n w) (fun _ => ()) (point_playing _ _ _ hp) (Shaped.reduction (c := fun k => max k 1) (adds := False) (shaped_playing _ _ _
    (f := fun x => plainly P I [] (.inl x)) hp (fun x k => ?_) (fun a => calls_up' ?_) (fun k x g hx => ?_)
    (fun k out => (calls_up' ?_).law) False.elim) (toMsis_eq n w) rfl ⟨uniform_point, kinds_point⟩ small_moves (small_const _)
    (.inr (.inr ⟨forwards_playing _ _ _ hp fun x => ?_, le_rfl⟩)))
  · cases x with
    | h y => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
    | _ => exact ⟨by omega, fun _ => trivial⟩
  · exact (Prog.Calls.each fun _ => hI.1).map.mono (by unfold perMove; nlinarith)
  · exact (calls_answered (calls_plainly hI _).1 (calls_plainly hI _).2 _ hx g n).mono (by omega)
  · exact Prog.Calls.bind_le (b := 0) (calls_list (c := 3 * 1) fun s =>
      (Prog.Calls.recompute (fun _ => Prog.Calls.call_one _) _ _ s).map) (fun _ => trivial)
      (by have := List.length_take_le w out.sigs; omega)
  · cases x with
    | h y => exact ⟨.inl y, rfl, rfl, rfl⟩
    | _ => exact ⟨.inr _, rfl, rfl, rfl⟩

/-! ## The forger of an identity key -/
section Forger
variable (P I) [Inhabited I.Sig] (n p : ℕ)
abbrev Below := Two (Two (fun _ : Bytes => Out) fun _ : Bytes => Option I.Sig) (Point.Ans (IK := I.PK) (b := P.b))
def eufFirst (pk : I.PK) : Prog ((Bytes ⊕ Bytes) ⊕ Point I.PK P.b) (Below P I)
    (((Rho × Mat) × List I.PK) × (I.PK × (Rho × Mat) × List (I.PK × I.SK)) × State P I) := do
  let a ← sample (unif (Rho × Mat))
  let made ← each n fun _ => I.keygen.via fun y => call (R := Below P I) (.inl (.inl y))
  let keys := List.ofFn fun i => if i.val = p then (pk, (made i).2) else made i
  pure ((a, keys.map (·.1)), (pk, a, keys), ⟨keys, [], fun _ => none, 0, []⟩)
def eufHost (a : Rho × Mat) (x : Move P I) (g : State P I) : Full P I (x.Reply × State P I) := match x with
  | .corrupt q => if q = p then pure (none, g) else host P I a (.corrupt q) g
  | x => host P I a x g
def eufEnd (c : I.PK × (Rho × Mat) × List (I.PK × I.SK)) (out : Output I) :
    Prog ((Bytes ⊕ Bytes) ⊕ Point I.PK P.b) (Below P I) (Bytes × I.Sig) := do
  let h ← call (R := Below P I) (.inr (Point.list out.L))
  let v : Vouch := ⟨h, out.c.S, out.c.pk c.2.1, out.c.terms⟩
  let place := (out.c.S.zip out.c.vouches).find? fun x => out.L.key x.1 = some c.1
  pure (formatted vouchContext v.bytes, place.elim default (·.2))
def eufLayer := playing (eufFirst P I n p) (fun c x g => (eufHost P I p c.2.1 x g).via (byOracle P I p c.2.2)) (eufEnd P I)
variable {P I}
theorem toEuf_eq (𝒜 : Adversary P I) : toEuf P I n p 𝒜 = (eufLayer P I n p).run 𝒜 := funext fun pk => by
  refine Eq.trans ?_ (playing_run ..).symm
  refine congrArg (aside _) (Eq.trans ?_ (Law.bind_assoc ..).symm)
  refine congrArg (Prog.bind _) (funext fun a => Eq.trans ?_ (Law.bind_assoc ..).symm)
  refine congrArg (Prog.bind _) (funext fun made => ?_)
  exact congrArg (Prog.bind · _) (Hop.via_serve ..)
theorem solves_euf (hI : Bounded I qI) :
    Solves P I Point.law Sum.isLeft (toEuf P I n p) (fun _ : Unit => True) (fun _ x => byOracle P I p [] (.inl x))
      1 (perMove P n qI) 1 := by
  have one (keys x) : (byOracle P I p keys (.inl x)).Calls (Sum.elim Sum.isLeft fun _ => true) 1 := by
    cases x <;> exact Prog.Calls.call_one _
  have two (keys y) : (byOracle P I p keys (.inr y)).Calls (Sum.elim Sum.isLeft fun _ => true) qI := by
    unfold byOracle
    dsimp only
    refine Prog.Calls.ite (Prog.Calls.call_zero rfl _) ?_
    split
    · simpa using Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) (hI.2.1 _ _)
    · trivial
  have hp (k : I.PK × (Rho × Mat) × List (I.PK × I.SK)) (x) (g : State P I) :
      (eufHost P I p k.2.1 (.point x) g).via (byOracle P I p k.2.2) = (·, g) <$> byOracle P I p [] (.inl x) := by
    refine (point_via _ k.2.1 x g).trans ?_; cases x <;> rfl
  refine pinned (eufLayer P I n p) (fun _ => ()) (point_playing _ _ _ hp) (Shaped.reduction (c := fun k => max k 1) (adds := False) (shaped_playing _ _ _
    (f := fun x => byOracle P I p [] (.inl x)) hp (fun x k => ?_) (fun a => ?_) (fun k x g hx => ?_)
    (fun k out => ?_) False.elim) (toEuf_eq n p) rfl ⟨uniform_point, kinds_point⟩ small_moves
    (small_of_kinds [Out] (fun _ h => List.mem_singleton.1 h ▸ inferInstance) fun | .inl _, _ => List.mem_singleton_self _ | .inr _, h => nomatch h)
    (.inr (.inr ⟨forwards_playing _ _ _ hp fun x => ?_, le_rfl⟩)))
  · cases x with
    | h y => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
    | _ => exact ⟨by omega, fun _ => trivial⟩
  · exact Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (b := 0) (Prog.Calls.each fun _ =>
      Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) hI.1) (fun _ => trivial) (by unfold perMove; nlinarith)
  · cases x with
    | corrupt q =>
      unfold eufHost
      dsimp only
      split
      · trivial
      · exact calls_answered (one _) (two _) k.2.1 hx g n
    | _ => exact calls_answered (one _) (two _) k.2.1 hx g n
  · exact ⟨by unfold perMove; simp; omega, fun _ => trivial⟩
  · cases x with
    | h y => exact ⟨.inl (.inl y), rfl, rfl, rfl⟩
    | _ => exact ⟨.inr _, rfl, rfl, rfl⟩
end Forger

/-! ## The claims -/
theorem pointwise (a keys) :
    Law.Pointwise Move.isOracle (fun _ => true) 1 fun x g => (host P I a x g).via (signing P I keys) := fun x s hx => by
  cases x with
  | point y => exact ⟨call y, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | _ => cases hx
theorem cut_same {w : ℕ} (𝒜 : Adversary P I) (h : ∀ i, Leaves (fun o => o.sigs.length ≤ w) (𝒜 i)) : cut w 𝒜 = 𝒜 :=
  funext fun i => map_fixed (leaves_weaken (h i) fun r hr => by rw [List.take_of_length_le hr])
end Nilas.Layers
