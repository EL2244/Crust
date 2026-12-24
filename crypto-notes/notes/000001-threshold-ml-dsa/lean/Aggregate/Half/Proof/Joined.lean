import Aggregate.Half.Proof.Bounds
import Aggregate.Half.Proof.Lattices
import Aggregate.Half.Statement.Joined
import Common.Threshold.Proof.Average
open Aggregate.Reader

/-! # The forgers of the half aggregate as programs on the oracle -/

noncomputable section
namespace Aggregate.Half
open Classical Common Fips204 Fips204.Derived Aggregate.Form Function MeasureTheory Finset Digest.Family Aggregate.Iop
open Aggregate.Flat (Addr addr)
open Common.Threshold.Witness
open Aggregate.Flat3 (Val cv)
set_option maxRecDepth 10000
variable {Q α β σ τ : Type} {R : Q → Type} {U : ℕ} {Place : Type} [Fintype Place] {D : DigestScheme Place} {b : Bound}

/-! ## Programs -/
theorem reads (T : Bytes → Long) (p : LongProg α) :
    (p.via fun y => (pure (T y) : Prog Q R Long)).Same (sample (fixed T p)) := by
  induction p with
  | ret a => exact (Prog.Same.sample_pure a pure).symm.trans (.of_eq (bind_pure _))
  | draw d k ih =>
    exact (Prog.Same.right (sample d) ih).trans ((Prog.Same.of_eq (by simp only [bind_pure])).trans
      ((Prog.Same.sample_bind d _ pure).symm.trans (.of_eq (bind_pure _))))
  | ask y k ih => exact ih _
theorem serve_maps {Q' : Type} {R' : Q' → Type} (abs : σ → τ) {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} (e : ∀ x s, ((fun r => (r.1, abs r.2)) <$> h x s).Same (h' x (abs s)))
    (p : Prog Q R α) (s : σ) : ((fun r => (r.1, abs r.2)) <$> p.serve h s).Same (p.serve h' (abs s)) := by
  induction p generalizing s with
  | ret a => exact .refl _
  | draw d k ih => exact Prog.Same.right (sample d) fun c => ih c s
  | ask x k ih =>
    refine (Prog.Same.of_eq (_root_.map_bind ..)).trans ((Prog.Same.right _ fun r : R x × σ => ih r.1 r.2).trans ?_)
    have := (e x s).left fun r : R x × τ => (k r.1).serve h' r.2
    rwa [bind_map_left] at this
theorem same_each {n : ℕ} {f g : Fin n → Prog Q R α} (e : ∀ i, (f i).Same (g i)) : (each n f).Same (each n g) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact (e 0).bind fun _ => (ih fun i => e i.succ).left _
theorem calls_each' {o : Q → Bool} {n c : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, (f i).Calls o c) : (each n f).Calls o (c * n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact calls_mono (calls_bind (h 0) fun _ => calls_bind (b := 0) (ih fun i => h _) fun _ => trivial) (by ring_nf; omega)
theorem calls_two {Q' : Type} {R' : Q' → Type} {o₁ o₂ : Q → Bool} {o' : Q' → Bool} {c : ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, (h x s).Calls o' ((o₁ x).toNat + c * (o₂ x).toNat)) {p : Prog Q R α} {m n : ℕ} (h1 : p.Calls o₁ m)
    (h2 : p.Calls o₂ n) (s : σ) : (p.serve h s).Calls o' (m + c * n) := by
  induction p generalizing s m n with
  | ret a => trivial
  | draw μ k ih => exact fun x => ih x (h1 x) (h2 x) s
  | ask x k ih =>
    refine calls_mono (calls_bind (hh x s) fun r => ih r.1 (h1.2 r.1) (h2.2 r.1) r.2) ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h2.1
    have := h1.1
    rw [Nat.add_sub_cancel_left, Nat.mul_add]; omega

/-! ## The check reads four values for each signer -/
def four (T : Bytes → Long) (x : Shown) (i : ℕ) : List Bytes :=
  let y₁ := first (T (x.key i)) 64 ++ x.message i; let y₂ := first (T y₁) 64 ++ x.w₁ i
  [x.key i, y₁, y₂, first (T y₂) 48]
theorem points_via (T : Bytes → Long) (x : Shown) (l : List ℕ) : ((points x l).via fun y => (pure (T y) : Prog Q R Long)) =
    pure ((l.flatMap (four T x)).map fun y => (y, T y)) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [points, via_bind, via_call, pure_bind, ih, via_pure]; rfl
theorem points_calls (x : Shown) (l : List ℕ) : (points x l).Calls (fun _ => true) (4 * l.length) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    refine calls_mono (a := 1 + (1 + (1 + (1 + (4 * l.length + 0))))) ?_ (by rw [List.length_cons]; omega)
    have c (y) : (call y : LongProg Long).Calls (fun _ => true) 1 := ⟨le_rfl, fun _ => trivial⟩
    exact calls_bind (c _) fun _ => calls_bind (c _) fun _ => calls_bind (c _) fun _ => calls_bind (c _) fun _ =>
      calls_bind ih fun _ => trivial
theorem tableOf_mem (T : Bytes → Long) {l : List Bytes} {y} (h : y ∈ l) : tableOf (l.map fun y => (y, T y)) y = T y := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    by_cases e : y = a
    · simp [tableOf, e]
    · have := ih ((List.mem_cons.1 h).resolve_left e)
      rwa [tableOf, List.map_cons, List.lookup_cons, show (y == a) = false by simpa using e]
/-- The two hashes agree on what the check reads. -/
def Agrees (S S' : Shake) (x : Shown) : Prop := ∀ i ∈ x.signers, @Shown.rep S x i = @Shown.rep S' x i ∧
  @Shown.tilde S x i = @Shown.tilde S' x i ∧ @challenge S (@Shown.tilde S' x i) = @challenge S' (@Shown.tilde S' x i)
theorem agrees (T : Bytes → Long) (x : Shown) :
    Agrees (shakeAt (tableOf (((x.signers.sort (· ≤ ·)).flatMap (four T x)).map fun y => (y, T y)))) (shakeAt T) x := by
  intro i hi
  generalize hT : tableOf _ = T'
  have e (y) (hy : y ∈ four T x i) : (xofOf T' real.G).H y = (xofOf T real.G).H y := by
    have : T' y = T y := hT ▸ tableOf_mem T (List.mem_flatMap.2 ⟨i, (mem_sort _).2 hi, hy⟩)
    simp only [xofOf, this]
  have r : @Shown.rep (shakeAt T') x i = @Shown.rep (shakeAt T) x i := by
    show (xofOf T' real.G).h ((xofOf T' real.G).h _ 64 ++ _) 64 = _
    rw [h_congr (e _ List.mem_cons_self)]
    exact h_congr (e _ (.tail _ (.head _))) _
  refine ⟨r, ?_, sampleInBall_congr (e _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩
  show (xofOf T' real.G).h (@Shown.rep (shakeAt T') x i ++ _) 48 = _
  rw [r]
  exact h_congr (e _ (.tail _ (.tail _ (.head _)))) _
theorem oracle_via {Q' : Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) (c log) :
    (system.oracle c log : Prog Q R _).via g = system.oracle c log := by
  simp only [ProofSystem.oracle, keeps]; split <;> rfl
theorem closing_via {Q' : Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) (v) (e : Seen → α) (log) :
    (closing v e log : Prog Q R _).via g = closing v e log := by
  rw [closing, via_bind, via_serve]
  exact congrArg (fun h => Prog.serve h v log >>= _) (funext₂ fun c l => oracle_via g c l)
theorem closing_seq (v) (e : Seen → α) (log) (f : Prop × α → Prog Q R β) :
    closing v e log >>= f = v.serve system.oracle log >>= fun r => f (r.1, e r.2) := Hops.seq_assoc ..
theorem finish_via {Q' : Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) (S y π log) :
    (finish S y π log : Prog Q R _).via g = finish S y π log := closing_via ..
section
variable {S S' : Shake} {x : Shown}
theorem known_eq (h : Agrees S S' x) : @Shown.known S x = @Shown.known S' x := funext fun id => by
  have m (j) (hj : j ∈ List.range #x.signers) := h _ (Flat.index_nth (List.mem_range.1 hj)).2
  unfold Shown.known
  rw [List.flatMap_congr fun j hj => congrArg wordsOf (m j hj).1,
    List.flatMap_congr fun j hj => congrArg (wordsOf · ++ wordsOf (x.w₁ (x.index j))) (m j hj).2.1]
theorem data_eq (h : Agrees S S' x) (y M key w ct) : @dataOf S y M #x.signers key (fun j => @Shown.tilde S x (x.index j)) w ct =
    @dataOf S' y M #x.signers key (fun j => @Shown.tilde S' x (x.index j)) w ct := by
  refine congrArg (fun c => ({ toDigested := _, c := c, w₁ := _ } : Data)) (funext₂ fun j u => ite_congr rfl (fun hj => ?_) fun _ => rfl)
  obtain ⟨-, a, c⟩ := h _ (Flat.index_nth hj).2
  beta_reduce
  rw [a, c]
theorem verify_eq (h : Agrees S S' x) (M) : @verify S M x = @verify S' M x := by
  funext π id
  have e : (∀ i ∈ x.signers, (x.w₁ i).length = 768 ∧ (@challenge S (@Shown.tilde S x i)).isSome) =
      ∀ i ∈ x.signers, (x.w₁ i).length = 768 ∧ (@challenge S' (@Shown.tilde S' x i)).isSome :=
    propext (forall₂_congr fun i hi => by rw [(h i hi).2.1, (h i hi).2.2])
  simp only [verify, known_eq h, data_eq h, e]
theorem extract_eq (h : Agrees S S' x) (M π) :
    (fun log rec => @extract S log rec (M, x) π) = fun log rec => @extract S' log rec (M, x) π := by
  funext log rec i
  simp only [extract, known_eq h, data_eq h, flat_at S S' M M]

theorem finish_eq (h : Agrees S S' x) (M π log) : (finish S (M, x) π log : Prog Q R _) = finish S' (M, x) π log := by
  have v : (@system S).verify (M, x) π = (@system S').verify (M, x) π := by
    simp only [system, Outer.Compiled.system, compiled, Outer.Check.named, Outer.Check.under, Outer.Check.keyed, core,
      known_eq h, verify_eq h]
  have e (l) : (@system S).extract l (M, x) π = (@system S').extract l (M, x) π := by
    have e' (a c) := congrFun₂ (extract_eq h M π) a c
    simp only [system, Outer.Compiled.system, compiled, Outer.Check.named, Outer.Check.under, Outer.Check.keyed, core, known_eq h]
    exact congrArg₂ (Option.elim _) (e' _ _) (funext fun _ => congrArg₂ (Option.elim _) (e' _ _) (funext fun _ => e' _ _))
  exact congrArg₂ (closing · · log) v (funext e)
end

/-! ## Both forms as one shape -/
variable (P : Shape D)
def toCalls (T : Bytes → Long) (F : Form (relaxedAt (xofOf T real.G) b) D) : (c : Ask U) → Prog (F.Call U) Call.Answer (Answer U c)
  | .inl y => pure (T y)
  | .inr (.inl r) => call (Call.sign r.1 r.2)
  | .inr (.inr u) => call (Call.corrupt u)
theorem tail_via (T : Bytes → Long) (g : (c : Ask U) → Prog Q R (Answer U c)) (hg : ∀ y, g (.inl y) = pure (T y)) (x : Shown) (M π log) :
    (((points x (x.signers.sort (· ≤ ·))).via fun y => call (R := Answer U) (.inl y)) >>= fun L =>
      finish (shakeAt (tableOf L)) (M, x) π log >>= fun f => pure (x, f)).via g =
    finish (shakeAt T) (M, x) π log >>= fun f => pure (x, f) := by
  rw [via_bind, via_via]
  simp only [via_call, hg]
  rw [points_via, pure_bind, via_bind, finish_via, finish_eq (agrees T _)]
  rfl
theorem oracle_any (S S' : Shake) : ((@system S).oracle : _ → _ → Prog Q R _) = (@system S').oracle := by
  unfold ProofSystem.oracle
  rfl
theorem tail_form (S : Shake) (t s o π log) : (Prog.serve (P.form S b).proof.oracle ((P.form S b).proof.verify
    ((P.form S b).stmt t s o) π) log >>= fun r => pure (o, r.1, (P.form S b).proof.extract r.2 ((P.form S b).stmt t s o) π) :
      Prog Q R _) = finish S (P.matrices t o, o) π log >>= fun f => pure (o, f) :=
  (congrArg (fun h => Prog.serve h ((@system S).verify (P.matrices t o, o) π) log >>= _) (oracle_any S instShake)).trans
    (closing_seq _ (fun l => (@system S).extract l (P.matrices t o, o) π) log fun f => pure (o, f)).symm
theorem machine_eq (T : Bytes → Long) (A : Asker U D.Table) (pk t s) :
    Adversary.machine (F := P.form (shakeAt T) b) (fun pk t _ => (A pk t).via (route T _)) pk t s =
      (asking P A pk t).via (toCalls T (P.form (shakeAt T) b)) := by
  refine Eq.trans ?_ (via_bind ..).symm
  refine congrArg₂ (· >>= ·) ((serve_via ..).trans ((congrArg (fun h => Prog.serve h (A pk t) _)
    (funext₂ fun c l => ?_)).trans (via_serve ..).symm)) (funext fun r => ?_)
  · rcases c with (y | r | u) | c
    · rfl
    · rfl
    · rfl
    · exact (serve_call ..).trans (oracle_via _ c l).symm
  · obtain ⟨⟨o, π⟩, log⟩ := r
    exact (tail_form P (shakeAt T) t s o π log).trans (tail_via T _ (fun _ => rfl) o _ π log).symm

/-! ## The forger -/
variable (aim : (Fin U → Bytes) → Place) (u : Fin U)
theorem out_any (S S' : Shake) (pk K t r) : out P aim u S b pk K t r = out P aim u S' b pk K t r :=
  Eq.trans (b := ((List.finRange U ×ˢ r.1.1.pairs).find? fun y => @decide _ (@instDecidableAnd (y.1 = u)
    (((r.1.2.1 ∧ P.admitted t r.1.1) ∧ y.2 ∈ r.1.1.pairs ∧ y.2.1 = pk y.1 ∧ y.1 ∉ r.2.2 ∧ (y.1, y.2.2) ∉ r.2.1) ∧
      P.place r.1.1 y.2 = aim pk) (propDecidable _) (@instDecidableAnd _ _ (propDecidable _) (propDecidable _)))).elim ([], [], 0)
    fun y => (y.2.2, P.unpack y.2.1 y.2.2 (D.decode K t (P.cover r.1.1 y.2) (P.digest r.1.1 r.1.2.2 y.2)))) rfl rfl
theorem play_eq (S S' : Shake) (M : (P.form S b).Machine U) (keys : Fin U → Bytes × Bytes) (K t s sign) :
    (play (Q := Q) (R := R) M keys t s sign >>= fun r => pure ((r.target aim (· = u) (pub keys)).elim default fun y =>
      (y.2.2, Form.decoded K t r.sub r.wit y.2))) = out P aim u S' b (fun i => (keys i).1) K t <$>
      (fun r => (r.1, r.2.signed, r.2.corrupt)) <$> (M (fun i => (keys i).1) t s).serve
        (Form.host (fun i => (keys i).2) sign fun _ => sample (unif Unit)) ⟨[], [], []⟩ := by
  refine (Hops.seq_assoc ..).trans (Eq.trans ?_ (Hops.map_twice ..).symm)
  refine congrArg (Prog.bind _) (funext fun ⟨⟨_, _, _⟩, _⟩ => congrArg Prog.ret (.trans ?_ (out_any P aim u S S' ..)))
  unfold out Run.target Run.Forges Form.decoded
  rfl
abbrev Given := Prog (Empty ⊕ Bytes) (Two (fun _ => Unit) fun _ => Option Loose)
def given (T : Bytes → Long) : (c : Bytes ⊕ Bytes) → Given (Two (fun _ => Long) (fun _ => Option Loose) c)
  | .inl y => pure (T y)
  | .inr m => call (Sum.inr m)
theorem up_given (T : Bytes → Long) (p : LongProg α) : ((up p).via (given T)).Same (sample (fixed T p)) := by
  rw [via_via]; simp only [via_call]; exact reads T p
theorem same_drawn {γ : Type} (d : PMF γ) (f : γ → α) : (sample (d.map f) : Prog Q R α).Same (f <$> sample d) :=
  (Prog.Same.of_eq (bind_pure _).symm).trans (.sample_map d f pure)
theorem key_given (T : Bytes → Long) :
    ((up (keyH b)).via (given T)).Same (inside (relaxedAt (xofOf T real.G) b).keygen) := by
  have c (y : Bytes) : fixed (V := fun _ => Long) T (call y) = .pure (T y) := rfl
  refine (up_given T _).trans (.trans (.of_eq (congrArg sample ?_)) (same_drawn (unif (Fin 32 → Fin 256))
    fun xi => (keyGenInternal ml65 (xofOf T real.G) b (List.ofFn xi)).getD ([], [])))
  exact congrArg (PMF.bind _) (funext fun xi => (fixed_map ..).trans (by rw [keyGenP_val c c, PMF.pure_map]; rfl))
theorem sign_given (T : Bytes → Long) (sk m) :
    ((up (signH b sk m)).via (given T)).Same (inside ((relaxedAt (xofOf T real.G) b).sign sk m)) := by
  have c (y : Bytes) : fixed (V := fun _ => Long) T (call y) = .pure (T y) := rfl
  refine (up_given T _).trans (.trans (.of_eq (congrArg sample ?_)) (same_drawn (unif (Fin 32 → Fin 256))
    fun r => (signInternal ml65 (xofOf T real.G) b sk m (List.ofFn r)).map (·, 0)))
  exact congrArg (PMF.bind _) (funext fun r => (fixed_map ..).trans (by rw [signP_val c c, PMF.pure_map]; rfl))
theorem caller_same (A : Asker U D.Table) (T pk) :
    (forger (Adversary.machine (F := P.form (shakeAt T) b) fun pk t _ => (A pk t).via (route T _)) aim (· = u) u pk).Same
      ((caller P aim u b A pk).via (given T)) := by
  refine .trans ?_ (.of_eq (via_bind ..).symm)
  refine Prog.Same.bind ((Prog.Same.of_eq (via_each ..)).trans ((same_each fun _ => (key_given T).symm).trans
    (.of_eq (via_each ..).symm))) fun made => ?_
  refine .trans ?_ (.of_eq (via_bind ..).symm)
  refine Prog.Same.right (sample D.world) fun z => (Prog.Same.sample_right _ (f' := fun _ => _) fun s _ => ?_).trans (.sample_const _ _)
  let keys : Fin U → Bytes × Bytes := update made u (pk, (made u).2)
  let t := D.shift (aim fun i => (keys i).1) z.2
  let abs (v : (P.form (shakeAt T) b).View U) : Kept U := (v.signed, v.corrupt)
  let H := Form.host (F := P.form (shakeAt T) b) (Q := Empty ⊕ Bytes) (R := Two (fun _ => Unit) fun _ => Option Loose)
    (fun i => (keys i).2) (fun i m => if i = u then call (Sum.inr m) else
      inside ((relaxedAt (xofOf T real.G) b).sign (keys i).2 m)) fun _ => sample (unif Unit)
  refine .trans ?_ (.of_eq ((via_map ..).trans (congrArg (_ <$> ·) (via_serve ..))).symm)
  refine .trans (.of_eq ?_) ((serve_maps abs (h := fun c v => (toCalls T (P.form (shakeAt T) b) c).serve H v)
    (fun c v => ?_) (asking P A (fun i => (keys i).1) t) ⟨[], [], []⟩).map _)
  · refine (play_eq P aim u (shakeAt T) inferInstance _ keys z.1 t s _).trans (congrArg (_ <$> ·) (congrArg (_ <$> ·) ?_))
    exact (congrArg (Prog.serve H · _) (machine_eq P T A _ t s)).trans (serve_via ..)
  · rcases c with y | r | i
    · exact .refl _
    · refine .trans (.of_eq (congrArg (_ <$> ·) (serve_call ..))) (.trans (.of_eq (_root_.map_bind ..))
        (.trans (Prog.Same.left ?_ _) (.of_eq (via_map ..).symm)))
      by_cases e : r.1 = u
      · exact .of_eq ((if_pos e).trans ((congrArg (Prog.via (given T)) (if_pos e)).trans (via_call (given T) (.inr r.2))).symm)
      · exact (Prog.Same.of_eq (if_neg e)).trans ((sign_given T _ _).symm.trans
          (.of_eq (congrArg (Prog.via (given T)) (if_neg e)).symm))
    · exact .refl _

theorem up_left {p : LongProg α} {n} (hp : p.Calls (fun _ => true) n) : (up p).Calls (·.isLeft) n :=
  calls_mono (Lazy.Proof.calls_via (c := 1) (g := fun y => (call (Sum.inl y) : Asked Long)) (o' := (·.isLeft))
    (fun _ => ⟨le_rfl, fun _ => trivial⟩) hp) (by omega)
theorem up_right {p : LongProg α} {n} (hp : p.Calls (fun _ => true) n) : (up p).Calls (·.isRight) 0 :=
  calls_mono (Lazy.Proof.calls_via (c := 0) (g := fun y => (call (Sum.inl y) : Asked Long)) (o' := (·.isRight))
    (fun _ => ⟨le_rfl, fun _ => trivial⟩) hp) (by omega)
theorem one_call (y) : (call y : LongProg Long).Calls (fun _ => true) 1 := ⟨le_rfl, fun _ => trivial⟩
theorem key_calls : (keyH b).Calls (fun _ => true) 13 := fun _ => (calls_keyGenP one_call one_call _).map
theorem sign_calls (sk m) : (signH b sk m).Calls (fun _ => true) (7 * b.tries + 2) := fun _ =>
  calls_mono (calls_signP one_call one_call sk m _).map (by omega)
theorem host_left {keys} (c : Ask U) (s) : (hostH b keys u c s).Calls (·.isLeft)
    (c.isLeft.toNat + (7 * b.tries + 2) * (c matches .inr (.inl _)).toNat) := by
  rcases c with y | r | i
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine Prog.Calls.map ?_
    split
    exacts [⟨Nat.zero_le _, fun _ => trivial⟩, calls_mono (up_left (sign_calls _ _)) (by simp)]
  · trivial
theorem host_right {keys} (c : Ask U) (s) : (hostH b keys u c s).Calls (·.isRight) (c matches .inr (.inl _)).toNat := by
  rcases c with y | r | i
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine Prog.Calls.map ?_
    split
    exacts [⟨le_rfl, fun _ => trivial⟩, calls_mono (up_right (sign_calls _ _)) (Nat.zero_le _)]
  · trivial
theorem caller_calls {A : Asker U D.Table} {qH qS : ℕ} (h : A.Counts qH qS) (k) :
    (caller P aim u b A k).Calls (·.isLeft) (qH + 13 * U + (7 * b.tries + 2) * qS + 4096) ∧
      (caller P aim u b A k).Calls (·.isRight) qS := by
  have fin (o : Ask U → Bool) (S y π log) : (finish S y π log : Prog (Ask U) (Answer U) _).Calls o 0 :=
    finish_via (Q := Empty) (R := fun _ => Unit) (·.elim) S y π log ▸ calls_inside o _
  have ask (o : Ask U → Bool) (w n) (ho : ∀ y, (o (.inl y)).toNat ≤ w) (pk t) (hA : (A pk t).Calls (Sum.elim o fun _ => false) n) :
      (asking P A pk t).Calls o (n + w * 4096) := by
    refine Lazy.Proof.calls_bind' (calls_serve (fun x s => ?_) hA _) (Lazy.Proof.leaves_serve _ (h pk t).2.2 _) fun r hr =>
      calls_mono (calls_bind (Lazy.Proof.calls_via (c := w) (g := fun y => call (R := Answer U) (.inl y)) (o' := o)
        (fun y => ⟨by simpa using ho y, fun _ => trivial⟩) (points_calls _ _))
        (b := 0) fun _ => calls_bind (b := 0) (fin o _ _ _ _) fun _ => trivial) ?_
    · cases x with
      | inl x => exact ⟨le_rfl, fun _ => trivial⟩
      | inr i => simp only [keeps]; split <;> first | trivial | exact fun _ => trivial
    · rw [length_sort]; exact Nat.mul_le_mul_left _ (by omega)
  have a1 (pk t) := ask (·.isLeft) 1 qH (fun _ => le_rfl) pk t (by
    convert (h pk t).1 using 2 with c; rcases c with (_ | _) | _ <;> rfl)
  have a2 (pk t) := ask (· matches .inr (.inl _)) 0 qS (fun _ => le_rfl) pk t (by
    convert (h pk t).2.1 using 2 with c; rcases c with (_ | _ | _) | _ <;> rfl)
  exact ⟨calls_mono (calls_bind (calls_each' fun _ => up_left key_calls) fun made z =>
      (calls_two (c := 7 * b.tries + 2) (host_left u) (a1 _ _) (a2 _ _) _).map) (by simp only [zero_mul, add_zero]; omega),
    calls_mono (calls_bind (calls_each' fun _ => up_right key_calls) fun made z =>
      (calls_serve (host_right u) (a2 _ _) _).map) (by omega)⟩

omit [Fintype Place] in
theorem reduces_of (hb : b.ball ≤ 256) (hs : b.bounded ≤ 1024) (ht : b.tries ≤ 13107) {q qS : ℕ} {f} (B : Caller)
    (same : ∀ T pk, Prog.Same (f T pk) ((B pk).via (given T)))
    (calls : ∀ k, (B k).Calls (·.isLeft) q ∧ (B k).Calls (·.isRight) qS) : Reduces b q qS B f := by
  have g (T) : given T = fun | .inl y => pure (T y) | .inr m => call (Sum.inr m) := funext fun c => by cases c <;> rfl
  refine ⟨fun T pk => g T ▸ same T pk, calls, ?_⟩
  have e (T) : (relaxedAt (xofOf T real.G) b).euf .closed (f T) = (relaxedAt (xofOf T real.G) b).euf .closed fun pk =>
      (B pk).via fun | .inl y => pure (T y) | .inr m => call (Sum.inr m) :=
    (Prog.Same.right _ fun k => ((g T ▸ same T k.1).serve _ _).left _).pr _
  have e' := funext fun T => congrArg ENNReal.ofReal (e T)
  refine ⟨e' ▸ ?_, (congrArg (fun f => (∫⁻ T, f T ∂tables).toReal) e').trans_le (Proof.fromLattices real.G b _ _ _ hb hs ht calls).1⟩
  exact (funext fun T => (congrArg _ (fixed_told (G := real.G) (b := b) (B := B) T)).trans
    (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _))).symm ▸ Common.Threshold.Witness.measurable_fixed _ _

/-! ## On demand -/
variable (W : Lazy.Pointwise D) (names : Shown → List Place)
abbrev GivenOn := Prog ((Empty ⊕ Bytes) ⊕ Place) (Two (Two (fun _ => Unit) fun _ => Option Loose) fun _ => W.Coins)
def givenOn (T : Bytes → Long) : (c : (Bytes ⊕ Bytes) ⊕ Place) →
    GivenOn W (Two (Two (fun _ => Long) fun _ => Option Loose) (fun _ => W.Coins) c)
  | .inl c => (given T c).via fun x => call (Sum.inl x)
  | .inr β => call (Sum.inr β)
theorem lift_given (T) (p : Asked α) : (lift W p).via (givenOn W T) = (p.via (given T)).via fun x => call (Sum.inl x) := by
  rw [via_via, via_via]; exact congrArg p.via (funext fun c => via_call ..)
theorem inside_via {Q' : Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) (p : Closed α) :
    (inside p : Prog Q R α).via g = inside p := (via_via ..).trans (congrArg p.via (funext fun x => x.elim))
theorem look_via {Q' E : Type} {R' : Q' → Type} [Nonempty E] (g : (x : Q) → Prog Q' R' (R x)) (read : Place → Prog Q R E) (l) :
    (Lazy.look read l).via g = Lazy.look (fun β => (read β).via g) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [Lazy.look, via_bind, ih, via_pure]
theorem aside_given (T) (p : AskedOn W α) : (aside (fun _ => unif W.Coins) p).via (given T) =
    aside (fun _ => unif W.Coins) (p.via (givenOn W T)) := by
  rw [aside, aside, via_map, via_serve, serve_via]
  refine congrArg (fun h => Prod.fst <$> Prog.serve h p _) (funext₂ fun c l => ?_)
  rcases c with (y | m) | β
  · rfl
  · rfl
  · refine Eq.trans ?_ (serve_call (keeps fun _ => unif W.Coins) (Sum.inr β) l).symm
    simp only [keeps]; split <;> rfl
theorem join_run_eq (S S' : Shake) (B : Lazy.Reader (P.form S b) U) (keys : Fin U → Bytes × Bytes) (K s read sign) :
    (Lazy.run (Q := Q) (R := R) names B keys s read sign >>= fun r => pure ((r.1.target aim (· = u) (pub keys)).elim default
      fun y => (y.2.2, Form.decoded K r.2 r.1.sub r.1.wit y.2))) =
    ((B (fun i => (keys i).1) s).serve (keeps fun _ => unif (P.form S b).proof.Out) fun _ => none).serve
      (Lazy.parties (fun i => (keys i).2) sign (fun _ => sample (unif Unit)) read) ⟨[], [], []⟩ >>= fun r =>
      Lazy.look read (names r.1.1.1) >>= fun t => finish S (P.matrices t r.1.1.1, r.1.1.1) r.1.1.2 r.1.2 >>= fun f =>
        pure (out P aim u S' b (fun i => (keys i).1) K t ((r.1.1.1, f), r.2.signed, r.2.corrupt)) := by
  refine (Hops.seq_assoc ..).trans (congrArg (Prog.bind _) (funext fun ⟨⟨⟨o, π⟩, log⟩, v⟩ => (Hops.seq_assoc ..).trans
    (congrArg (Prog.bind _) (funext fun t => (Hops.seq_assoc ..).trans (Eq.trans ?_ (closing_seq ..).symm)))))
  refine congrArg₂ Prog.bind (congrArg (fun h => Prog.serve h ((@system S).verify (P.matrices t o, o) π) log)
    (oracle_any S instShake)) (funext fun ⟨_, _⟩ => congrArg Prog.ret (.trans ?_ (out_any P aim u S S' ..)))
  unfold out Run.target Run.Forges Form.decoded
  rfl
def toCallsOn (T : Bytes → Long) (F : Form (relaxedAt (xofOf T real.G) b) D) : (c : Ask U ⊕ Place) →
    Prog (F.Call U ⊕ Place) (Two Call.Answer fun _ => D.Entry) (Two (Answer U) (fun _ => D.Entry) c)
  | .inl (.inl y) => pure (T y)
  | .inl (.inr (.inl r)) => call (Sum.inl (Call.sign r.1 r.2))
  | .inl (.inr (.inr i)) => call (Sum.inl (Call.corrupt i))
  | .inr β => call (Sum.inr β)
theorem tail_on (T) (x : Shown) (M) (π : List Word) (log) (g : _ → α) :
    (lift W (up (points x (x.signers.sort (· ≤ ·)))) >>= fun L => finish (shakeAt (tableOf L)) (M, x) π log >>= fun f =>
      pure (g f)).via (givenOn W T) = finish (shakeAt T) (M, x) π log >>= fun f => pure (g f) := by
  rw [via_bind, lift_given, via_via, via_via]
  simp only [via_call, given, via_pure]
  rw [points_via, pure_bind, via_bind, finish_via, finish_eq (agrees T _)]
  rfl
theorem callerOn_same (A : Looker U D) (T pk) :
    (Lazy.forger (F := P.form (shakeAt T) b) W names (fun pk _ => (A pk).via (routeOn T _)) aim (· = u) u pk).Same
      ((callerOn P aim u W names b A pk).via (given T)) := by
  refine .trans ?_ (.of_eq (via_bind ..).symm)
  refine Prog.Same.right (sample (unif W.Secret)) fun k => .trans (Prog.Same.map (Prog.Same.serve ?_ _ _) _)
    (.of_eq (aside_given W T _).symm)
  refine .trans ?_ (.of_eq (via_bind ..).symm)
  refine Prog.Same.bind (.trans (.of_eq (inside_via (fun x => call (Sum.inl x)) _).symm) (.trans (Prog.Same.via
    ((Prog.Same.of_eq (via_each ..)).trans ((same_each fun _ => (key_given T).symm).trans (.of_eq (via_each ..).symm))) _)
    (.of_eq (lift_given W T _).symm))) fun made => ?_
  refine (Prog.Same.sample_right _ (f' := fun _ => _) fun s _ => ?_).trans (.sample_const _ _)
  let keys : Fin U → Bytes × Bytes := update made u (pk, (made u).2)
  let read (β : Place) : GivenOn W D.Entry := (fun c => W.at (aim fun i => (keys i).1) β (W.make k c)) <$> call (Sum.inr β)
  let abs (v : (P.form (shakeAt T) b).View U) : Kept U := (v.signed, v.corrupt)
  let H := Lazy.parties (F := P.form (shakeAt T) b) (fun i => (keys i).2) (fun i m => if i = u then call (Sum.inl (Sum.inr m)) else
      inside ((relaxedAt (xofOf T real.G) b).sign (keys i).2 m)) (fun _ => sample (unif Unit)) read
  let A' := (A fun i => (keys i).1).serve (keeps fun _ => unif system.Out) fun _ => none
  refine .trans (.of_eq (join_run_eq P aim u names (shakeAt T) inferInstance _ keys _ s read _)) ?_
  refine .trans ?_ (.of_eq ((via_bind ..).trans (congrArg (· >>= _) (via_serve ..))).symm)
  have e : (((A fun i => (keys i).1).via (routeOn T (P.form (shakeAt T) b))).serve
      (keeps fun _ => unif (P.form (shakeAt T) b).proof.Out) fun _ => none) = A'.via (toCallsOn T (P.form (shakeAt T) b)) := by
    refine (serve_via ..).trans ((congrArg (fun h => Prog.serve h (A _) _) (funext₂ fun c l => ?_)).trans (via_serve ..).symm)
    rcases c with ((y | r | i) | β) | c
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (serve_call ..).trans (oracle_via _ c l).symm
  refine .trans (.of_eq (congrArg (· >>= _) ((congrArg (Prog.serve H · _) e).trans (serve_via ..)))) ?_
  let fin (r : ((Shown × system.Pf) × Seen) × Kept U) : GivenOn W (Bytes × Loose) := Lazy.look read (names r.1.1.1) >>= fun t =>
    finish (shakeAt T) (P.matrices t r.1.1.1, r.1.1.1) r.1.1.2 r.1.2 >>= fun f =>
      pure (out P aim u inferInstance b (fun i => (keys i).1) (W.trapdoor k) t ((r.1.1.1, f), r.2))
  refine .trans (.of_eq (Hops.seq_map (fun r : _ × (P.form (shakeAt T) b).View U => (r.1, abs r.2)) _ fin).symm)
    (Prog.Same.bind (f := fin) (serve_maps abs
    (h := fun c v => (toCallsOn T (P.form (shakeAt T) b) c).serve H v) (fun c v => ?_) A' ⟨[], [], []⟩) fun r => .of_eq ?_)
  · rcases c with (y | r | i) | β
    · exact .refl _
    · refine .trans (.of_eq (congrArg (_ <$> ·) (serve_call ..))) (.trans (.of_eq (_root_.map_bind ..))
        (.trans (Prog.Same.left ?_ _) (.of_eq ((lift_given W T _).trans ((congrArg (Prog.via _) (via_map ..)).trans
          (via_map ..))).symm)))
      by_cases e : r.1 = u
      · refine .of_eq ((if_pos e).trans ?_)
        rw [if_pos e]; rfl
      · exact (Prog.Same.of_eq ((if_neg e).trans (inside_via _ _).symm)).trans (((sign_given T _ _).symm.via _).trans
          (.of_eq (congrArg (fun p => (Prog.via (given T) p).via _) (if_neg e)).symm))
    · exact .refl _
    · exact .refl _
  · refine Eq.symm ((via_bind ..).trans (congrArg₂ Prog.bind ((look_via (E := D.Entry) (Place := Place) (givenOn W T) _ _).trans
      (congrArg (Lazy.look · _) (funext fun _ => rfl))) (funext fun t => ?_)))
    exact tail_on W T r.1.1.1 (P.matrices t r.1.1.1) r.1.1.2 r.1.2 fun f =>
      out P aim u inferInstance b (fun i => (keys i).1) (W.trapdoor k) t ((r.1.1.1, f), r.2)
theorem callerOn_calls {A : Looker U D} {qH qS : ℕ} (h : A.Counts qH qS) (pk) :
    (callerOn P aim u W names b A pk).Calls (·.isLeft) (qH + 13 * U + (7 * b.tries + 2) * qS + 4096) ∧
      (callerOn P aim u W names b A pk).Calls (·.isRight) qS := by
  have side (o : Bytes ⊕ Bytes → Bool) {n} {p : AskedOn W (Bytes × Loose)} (hp : p.Calls (Sum.elim o fun _ => false) n) :
      (aside (fun _ => unif W.Coins) p).Calls o n := (calls_serve (fun x s => by
    cases x with
    | inl x => exact ⟨le_rfl, fun _ => trivial⟩
    | inr i => simp only [keeps]; split <;> first | trivial | exact fun _ => trivial) hp _).map
  have lf (o : Bytes ⊕ Bytes → Bool) {γ n} {p : Asked γ} (hp : p.Calls o n) : (lift W p).Calls (Sum.elim o fun _ => false) n :=
    calls_mono (Lazy.Proof.calls_via (c := 1) (g := fun c => call (R := Two _ fun _ => W.Coins) (Sum.inl c))
      (o' := Sum.elim o fun _ => false) (fun _ => ⟨by simp, fun _ => trivial⟩) hp) (by omega)
  have inner (o : Ask U ⊕ Place → Bool) {n pk} (hA : (A pk).Calls (Sum.elim o fun _ => false) n) :
      ((A pk).serve (keeps fun _ => unif system.Out) fun _ => none).Calls o n := calls_serve (fun x s => by
    cases x with
    | inl x => exact ⟨le_rfl, fun _ => trivial⟩
    | inr i => simp only [keeps]; split <;> first | trivial | exact fun _ => trivial) hA _
  have a1 (pk) := inner (Sum.elim (·.isLeft) fun _ => false) (pk := pk) (by
    convert (h pk).1 using 2 with c; rcases c with ((_ | _) | _) | _ <;> rfl)
  have a2 (pk) := inner (Sum.elim (· matches .inr (.inl _)) fun _ => false) (pk := pk) (by
    convert (h pk).2.1 using 2 with c; rcases c with ((_ | _ | _) | _) | _ <;> rfl)
  have look (o : Bytes ⊕ Bytes → Bool) (g : Place → W.Coins → D.Entry) (l) : (Lazy.look (fun β => (g β <$> call (Sum.inr β) :
      AskedOn W D.Entry)) l).Calls (Sum.elim o fun _ => false) 0 := by
    induction l with
    | nil => trivial
    | cons a l ih => exact calls_bind (a := 0) (b := 0) ⟨le_rfl, fun _ => trivial⟩ fun _ => calls_bind (a := 0) (b := 0) ih fun _ => trivial
  have fin (o : (Bytes ⊕ Bytes) ⊕ Place → Bool) (S y π log) : (finish S y π log : AskedOn W _).Calls o 0 :=
    finish_via (Q := Empty) (R := fun _ => Unit) (·.elim) S y π log ▸ calls_inside o _
  have lv (pk keys read) := Lazy.Proof.leaves_serve (hostOn u W b keys read) (Lazy.Proof.leaves_serve
    (keeps fun _ => unif system.Out) (h pk).2.2 fun _ => none) ([], [])
  refine ⟨fun k => side _ (calls_mono (calls_bind (lf _ (calls_each' fun _ => up_left key_calls)) fun made =>
      Lazy.Proof.calls_bind' (b := 4096) (calls_two (c := 7 * b.tries + 2) ?_ (a1 _) (a2 _) _) (lv _ _ _) fun r hr =>
        calls_mono (calls_bind (look _ _ _) fun _ => calls_bind (lf _ (up_left (points_calls _ _))) (b := 0) fun _ =>
          calls_bind (b := 0) (fin _ _ _ _ _) fun _ => trivial) (by rw [length_sort]; omega)) (by omega)),
    fun k => side _ (calls_mono (calls_bind (lf _ (calls_each' fun _ => up_right key_calls)) fun made =>
      calls_bind (b := 0) (calls_serve ?_ (a2 _) _) fun r =>
        calls_bind (b := 0) (look _ _ _) fun _ => calls_bind (lf _ (up_right (points_calls _ _))) (b := 0) fun _ =>
          calls_bind (b := 0) (fin _ _ _ _ _) fun _ => trivial) (by omega))⟩
  · rintro (c | β) s
    exacts [lf _ (host_left u c s), ⟨le_rfl, fun _ => trivial⟩]
  · rintro (c | β) s
    exacts [lf _ (host_right u c s), ⟨le_rfl, fun _ => trivial⟩]

theorem Proof.joined : Joined := fun b U qH qS u hb hs ht => by
  refine ⟨fun A h => ?_, fun M A h => ?_, fun A h => ?_⟩
  · exact reduces_of hb hs ht _ (caller_same (digestShape b) (fun pk => addr (pk u)) u A) (caller_calls _ _ u h)
  · exact reduces_of hb hs ht _ (caller_same (plainShape b M) (fun _ => ()) u A) (caller_calls _ _ u h)
  · exact reduces_of hb hs ht _ (callerOn_same (digestShape b) (fun pk => addr (pk u)) u planted (fun x => x.places) A)
      (callerOn_calls _ _ u _ _ h)
theorem Proof.averaged : Averaged := fun b U qH qS n hb hs ht M A hA hn => by
  intro q W F
  have J := fun u => ((joined b U qH qS u hb hs ht).2.1 M A hA).2.2
  haveI : IsProbabilityMeasure tables := by unfold tables; infer_instance
  let uf (u : Fin U) (T : Bytes → Long) : ENNReal := ENNReal.ofReal ((relaxedAt (xofOf T real.G) b).euf .closed
    (forger (Adversary.machine (F := @byExtraction (shakeAt T) b M) fun pk t _ =>
      (A pk t).via (route T (@byExtraction (shakeAt T) b M))) (fun _ => ()) (· = u) u))
  have one (u T) : uf u T ≤ 1 := ENNReal.ofReal_le_one.2 (ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _))
  have fin (u) : ∫⁻ T, uf u T ∂tables ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono (one u)).trans (by simp))
  have he : 0 ≤ Flat3.error n := by unfold Flat3.error; positivity
  have step (T) := ((@classical (shakeAt T) b) U n).2 M (fun pk t _ => (A pk t).via (route T (@byExtraction (shakeAt T) b M)))
    fun pk t _ => calls_mono (Lazy.Proof.calls_via (c := 1) (g := route T _) (o' := (·.isRight))
      (fun c => by rcases c with (_ | _ | _) | _ <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩) (hn pk t)) (by omega)
  refine ⟨fun T => ENNReal.ofReal (Flat3.error n) + ∑ u, uf u T,
    measurable_const.add (Finset.measurable_sum _ fun u _ => (J u).1), fun T => ?_, ?_⟩
  · refine (ENNReal.ofReal_le_ofReal (step T)).trans (ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_))
    exact (ENNReal.ofReal_sum_of_nonneg fun u _ => ENNReal.toReal_nonneg).le
  · have pos (u) := ENNReal.toReal_nonneg.trans (J u).2
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_finset_sum _ fun u _ => (J u).1,
      ENNReal.ofReal_add he (sum_nonneg fun u _ => pos u), ENNReal.ofReal_sum_of_nonneg fun u _ => pos u]
    exact add_le_add le_rfl (sum_le_sum fun u _ => (ENNReal.le_ofReal_iff_toReal_le (fin u) (pos u)).2 (J u).2)

end Aggregate.Half
