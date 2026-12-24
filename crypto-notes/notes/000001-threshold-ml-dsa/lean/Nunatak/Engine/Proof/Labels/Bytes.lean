import Nunatak.Engine.Proof.Labels.Local
import Nunatak.Engine.Proof.Labels.Games
import Fips204.Proof.Keccak
/-! # The solver under random bytes and under keyed bytes

The inputs of distinct names, labels and items are distinct. So under a random function the solver reads fresh uniform bytes at
each new key and name, and the same bytes again at a later call. Under a keyed function it reads the start of the streams that
the design reads. -/
noncomputable section
namespace Nunatak.Engine.Labels
open Classical Finset Function Common Nunatak.Protocol Common.Channels
open Nunatak.Adder (Bit)
open Fips204.Keccak (leftEncode)
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-! ## Distinct inputs -/
theorem text_inj : ∀ l l' : Label, ascii l.text = ascii l'.text → l = l' := by decide +kernel
theorem text_length : ∀ l : Label, 0 < (ascii l.text).length ∧ (ascii l.text).length < 256 := by decide +kernel
theorem byte_inj (y y' : Fin 8 → Bit)
    (h : Fin.ofNat 256 (∑ b : Fin 8, (y b).val * 2 ^ b.val) = Fin.ofNat 256 (∑ b : Fin 8, (y' b).val * 2 ^ b.val)) : y = y' := by
  have a := fun b => ZMod.val_lt (y b)
  have a' := fun b => ZMod.val_lt (y' b)
  have h := congrArg Fin.val h
  simp only [Fin.val_ofNat, Fin.sum_univ_eight] at h
  norm_num at h
  have := a 0; have := a 1; have := a 2; have := a 3; have := a 4; have := a 5; have := a 6; have := a 7
  have := a' 0; have := a' 1; have := a' 2; have := a' 3; have := a' 4; have := a' 5; have := a' 6; have := a' 7
  funext b
  apply ZMod.val_injective
  fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
theorem bytesOf_inj {n : ℕ} {x x' : Fin (8 * n) → Bit} (h : bytesOf x = bytesOf x') : x = x' := by
  funext t
  have := congrFun (byte_inj _ _ (congrFun (List.ofFn_injective h) ⟨t.val / 8, by omega⟩)) ⟨t.val % 8, by omega⟩
  simpa only [Nat.div_add_mod] using this
theorem leftEncode_length {x : ℕ} (h : 0 < x ∧ x < 256) : (leftEncode x).length = 2 := by
  simp [leftEncode, h.1.ne', Nat.digits_of_lt 256 x h.1.ne' h.2]
theorem input_inj {s s' : Sid} {l l' : Label} {n n' : ℕ} (hn : n < 2 ^ 32) (hn' : n' < 2 ^ 32) (h : input s l n = input s' l' n') :
    s = s' ∧ l = l' ∧ n = n' := by
  unfold input at h
  obtain ⟨h1, h2⟩ := List.append_inj' h (by simp)
  rw [List.append_assoc, List.append_assoc] at h1
  obtain ⟨h3, h4⟩ := List.append_inj h1 (by simp [bytesOf])
  obtain ⟨-, h5⟩ := List.append_inj h4 (by rw [leftEncode_length (text_length l), leftEncode_length (text_length l')])
  refine ⟨bytesOf_inj (n := 64) h3, text_inj _ _ h5, ?_⟩
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil, List.cons_append,
    List.cons.injEq, Fin.ext_iff, Fin.val_ofNat] at h2
  omega
theorem items_le (l : Label) : l.items ≤ 64 := by cases l <;> simp [Label.items]
/-- The call for the byte at a place. -/
def addr (x : Party × Sid) (u : Place) : Party × Bytes × ℕ := (x.1, input x.2 u.1 u.2.1, u.2.2.val)
theorem addr_inj {x x' : Party × Sid} {u u' : Place} (h : addr x u = addr x' u') : x = x' ∧ u = u' := by
  obtain ⟨l, n, i⟩ := u
  obtain ⟨l', n', i'⟩ := u'
  simp only [addr, Prod.mk.injEq] at h
  have := items_le l; have := items_le l'
  obtain ⟨a, rfl, b⟩ := input_inj (by omega) (by omega) h.2.1
  exact ⟨Prod.ext h.1 a, by rw [Fin.ext b, Fin.ext h.2.2]⟩

/-! ## Many calls in a row -/
section Each
variable {O Z Y ω : Type} {RO : O → Type} (g : (x : O) → ω → PMF (RO x × ω))
theorem each_old (ν : Z → PMF Y) {n : ℕ} {a : Fin n → Z} {T : Z → Option Y} {y : Fin n → Y} (h : ∀ j, T (a j) = some (y j)) (w : ω) :
    lawWith (under g (keeps (V' := fun _ => Y) ν)) (each n fun j => call (R := Two RO fun _ => Y) (.inr (a j))) (T, w) =
      .pure (y, T, w) := by
  induction n with
  | zero => exact congrArg (fun v => PMF.pure (v, T, w)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, lawWith_call_seq, under_keeps_some _ _ (h 0), PMF.pure_bind, lawWith_seq, ih fun j => h j.succ, PMF.pure_bind]
    exact congrArg (fun v => PMF.pure (v, T, w)) (Fin.cons_self_tail y)
theorem each_new [Fintype Y] [Nonempty Y] {n : ℕ} {a : Fin n → Z} (inj : Injective a) {T : Z → Option Y} (h : ∀ j, T (a j) = none)
    (w : ω) : ∃ put : (Fin n → Y) → Z → Option Y, (∀ v j, put v (a j) = some (v j)) ∧ (∀ v z, (∀ j, z ≠ a j) → put v z = T z) ∧
      lawWith (under g (keeps (V' := fun _ => Y) fun _ => unif Y)) (each n fun j => call (R := Two RO fun _ => Y) (.inr (a j))) (T, w) =
        (U (Fin n → Y)).map fun v => (v, put v, w) := by
  induction n generalizing T with
  | zero =>
    refine ⟨fun _ => T, fun _ j => j.elim0, fun _ _ _ => rfl, ?_⟩
    rw [show (fun v : Fin 0 → Y => (v, T, w)) = const _ (Fin.elim0, T, w) from funext fun v => by rw [Subsingleton.elim v Fin.elim0]; rfl,
      PMF.map_const]
    rfl
  | succ n ih =>
    choose put h1 h2 h3 using fun b : Y => ih (a := fun j => a j.succ) (inj.comp (Fin.succ_injective n))
      (T := update T (a 0) (some b)) fun j => by rw [update_of_ne (inj.ne (Fin.succ_ne_zero j))]; exact h _
    refine ⟨fun v => put (v 0) (Fin.tail v), fun v j => ?_, fun v z hz => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => h1 _ _ j) j
      exact (h2 _ _ _ fun j => inj.ne (Fin.succ_ne_zero j).symm).trans (update_self ..)
    · exact (h2 _ _ _ fun j => hz j.succ).trans (update_of_ne (hz 0) ..)
    · rw [each_succ, lawWith_call_seq, under_keeps_none _ _ (h 0), PMF.bind_map, Rd.U_cons, PMF.map_bind, ← unif_eq_U Y]
      refine congrArg _ (funext fun b => ?_)
      simp only [comp_apply]
      rw [lawWith_seq, h3, PMF.bind_map, PMF.map_comp]
      rfl
variable {H K X : Type} [Fintype K] [Nonempty K] (G : K → X → Y)
theorem under_keys_inl (y : O) (T : H → Option K) (w : ω) :
    under g (underKeys G) (.inl y) (T, w) = (g y w).map fun r => (r.1, T, r.2) := by
  simp only [under, underKeys]
  rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem under_keys_some {p : H} {T : H → Option K} {k : K} (h : T p = some k) (x : X) (w : ω) :
    under g (underKeys G) (.inr (p, x)) (T, w) = .pure (G k x, T, w) := by
  simp only [under, underKeys, Suite.lookup, h, map_pure, lawWith_pure, PMF.pure_map]
theorem under_keys_none {p : H} {T : H → Option K} (h : T p = none) (x : X) (w : ω) :
    under g (underKeys G) (.inr (p, x)) (T, w) = (unif K).map fun k => (G k x, update T p (some k), w) := by
  simp only [under, underKeys, Suite.lookup, h]
  rw [lawWith_map, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
theorem each_keyed {n : ℕ} (x : Fin n → X) {p : H} {T : H → Option K} {k : K} (h : T p = some k) (w : ω) :
    lawWith (under g (underKeys G)) (each n fun j => call (R := Two RO fun _ => Y) (.inr (p, x j))) (T, w) =
      .pure (fun j => G k (x j), T, w) := by
  induction n with
  | zero => exact congrArg (fun v => PMF.pure (v, T, w)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, lawWith_call_seq, under_keys_some _ _ h, PMF.pure_bind, lawWith_seq, ih, PMF.pure_bind]
    exact congrArg (fun v => PMF.pure (v, T, w)) (Fin.cons_self_tail fun j => G k (x j))
theorem each_unkeyed {n : ℕ} (hn : 0 < n) (x : Fin n → X) {p : H} {T : H → Option K} (h : T p = none) (w : ω) :
    lawWith (under g (underKeys G)) (each n fun j => call (R := Two RO fun _ => Y) (.inr (p, x j))) (T, w) =
      (unif K).map fun k => (fun j => G k (x j), update T p (some k), w) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [each_succ, lawWith_call_seq, under_keys_none _ _ h, PMF.bind_map]
  refine congrArg _ (funext fun k => ?_)
  simp only [comp_apply]
  rw [lawWith_seq, each_keyed g G _ (update_self p (some k) T), PMF.pure_bind]
  exact congrArg (fun v => PMF.pure (v, update T p (some k), w)) (Fin.cons_self_tail fun j => G k (x j))
/-- Two hosts that give equal answers until the second reaches a state that it never leaves. -/
theorem run_until {Q σ τ α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    {Inv : σ → τ → Prop} {Bad : τ → Prop} (stays : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2)
    (step : ∀ x s t, Inv s t → Coupled (fun r r' => Bad r'.2 ∨ (r.1 = r'.1 ∧ Inv r.2 r'.2)) 1 0 (h x s) (h' x t))
    (p : Prog Q R α) {s : σ} {t : τ} (i : Inv s t) :
    Coupled (fun r r' => Bad r'.2 ∨ r.1 = r'.1) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure (.inr rfl)
  | draw d k ih => exact Cp.draw (G₁ := h) (G₂ := h') d fun c => ih c i
  | ask x k ih =>
    refine Cp.seq0 (G₁ := h) (G₂ := h') (Cp.call (step x s t i)) ?_
    rintro a u a' u' (b | ⟨e, j⟩)
    · exact Coupled.of_forall _ fun r hr _ => .inl (lawWith_inv stays _ b r hr)
    · obtain rfl : a = a' := e
      exact ih a j
end Each

variable {F : Field₂} {M : EtaMac} (e : B32 ≃ F.E) (e' : B32 ≃ M.F) {O ω τ : Type} {RO : O → Type}
theorem under_answer_inl (g : (x : O ⊕ Party × Bytes × ℕ) → τ → PMF (Two RO (fun _ => Fin 256) x × τ)) (y : O) (past : Prop) (t : τ) :
    under g (answer e e') (.inl y) (past, t) = (g (.inl y) t).map fun r => (r.1, past, r.2) := by
  simp only [under, answer]
  rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
/-- The record and the note that bytes in the order of the enumeration give. -/
def record (past : Prop) (v : Fin (Fintype.card Place) → Fin 256) : Seed F M × Prop :=
  (seedOf e e' (streamsOf (v ∘ Fintype.equivFin Place)), past ∨ ¬ Within e (streamsOf (v ∘ Fintype.equivFin Place)))
theorem record_back (y : Place → Fin 256) : (fun j => y ((Fintype.equivFin Place).symm j)) ∘ Fintype.equivFin Place = y :=
  funext fun u => congrArg y (Equiv.symm_apply_apply _ u)
theorem under_answer_inr (g : (x : O ⊕ Party × Bytes × ℕ) → τ → PMF (Two RO (fun _ => Fin 256) x × τ)) (x : Party × Sid)
    (past : Prop) (t : τ) : under g (answer e e') (.inr x) (past, t) =
      (lawWith g (each _ fun j => call (R := Two RO fun _ => Fin 256) (.inr (addr x ((Fintype.equivFin Place).symm j)))) t).map
        fun r => ((record e e' past r.1).1, (record e e' past r.1).2, r.2) := by
  obtain ⟨p, s⟩ := x
  simp only [under, answer, readAll]
  rw [lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp]; rfl

/-! ## Under a keyed function -/
theorem record_design (G : PairKey → Bytes × ℕ → Fin 256) (k : PairKey) (x : Party × Sid) (past : Prop) :
    (record e e' past fun j => G k (addr x ((Fintype.equivFin Place).symm j)).2).2 ∨
      design e e' G k x.2 = (record e e' past fun j => G k (addr x ((Fintype.equivFin Place).symm j)).2).1 := by
  have back := record_back fun u => G k (addr x u).2
  unfold record
  rw [back]
  by_cases c : Within e (streamsOf fun u => G k (addr x u).2)
  · refine .inr (seedOf_same e e' (fun l n hn i hi => ?_) c).symm
    exact dif_pos (And.intro hn hi)
  · exact .inl (.inr c)
theorem keyed_le (g : (x : O) → ω → PMF (RO x × ω)) (G : PairKey → Bytes × ℕ → Fin 256)
    (D : Prog (O ⊕ Party × Sid) (Two RO fun _ => Seed F M) Prop) (w : ω) :
    Coupled (fun r r' => r'.2.1 ∨ r.1 = r'.1) 1 0 (lawWith (under g (underKeys (design e e' G))) D (fun _ => none, w))
      (lawWith (under (under g (underKeys G)) (answer e e')) D (False, fun _ => none, w)) := by
  refine run_until (Inv := fun s (t : Prop × (Party → Option PairKey) × ω) => s = t.2)
    (Bad := fun t : Prop × (Party → Option PairKey) × ω => t.1) ?_ ?_ D rfl
  · rintro (y | x) ⟨past, t⟩ b r hr
    · rw [under_answer_inl] at hr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact b
    · rw [under_answer_inr] at hr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact .inl b
  · rintro (y | ⟨p, sd⟩) _ ⟨past, T, w⟩ rfl
    · rw [under_answer_inl, ← PMF.map_id (under g (underKeys (design e e' G)) _ _), under_keys_inl, under_keys_inl]
      exact Coupled.map ((Coupled.refl _).mono (fun _ _ r => .inr ⟨by rw [r]; rfl, by rw [r]; rfl⟩) le_rfl le_rfl)
    have key := fun k => record_design e e' G k (p, sd) past
    rw [under_answer_inr]
    rcases h : T p with _ | k
    · rw [under_keys_none _ _ h, show (fun j => call (R := Two RO fun _ => Fin 256) (.inr (addr (p, sd) ((Fintype.equivFin Place).symm j)))) =
        fun j => call (R := Two RO fun _ => Fin 256) (.inr (p, (addr (p, sd) ((Fintype.equivFin Place).symm j)).2)) from rfl,
        each_unkeyed g G (Fintype.card_pos_iff.2 ⟨⟨.salt, only, ⟨0, by decide⟩⟩⟩) _ h, PMF.map_comp]
      exact Coupled.map ((Coupled.refl _).mono (fun k _ r => r ▸ (key k).imp_right fun c => ⟨c, rfl⟩) le_rfl le_rfl)
    · rw [under_keys_some _ _ h, show (fun j => call (R := Two RO fun _ => Fin 256) (.inr (addr (p, sd) ((Fintype.equivFin Place).symm j)))) =
        fun j => call (R := Two RO fun _ => Fin 256) (.inr (p, (addr (p, sd) ((Fintype.equivFin Place).symm j)).2)) from rfl,
        each_keyed g G _ h, PMF.pure_map]
      exact Coupled.pure ((key k).imp_right fun c => ⟨c, rfl⟩)

/-! ## Under a random function -/
/-- The solver's state under random bytes and the table of uniform seeds hold the same pairs: no sampler ran past its bytes,
and at each key and name either no byte was read, or all were and give the first seed of the pair. -/
def Holds (u₁ : Prop × (Party × Bytes × ℕ → Option (Fin 256)) × ω) (u₂ : (Party × Sid → Option (Seed F M)) × ω)
    (T : Pairs F M) : Prop :=
  u₁.2.2 = u₂.2 ∧ ¬ u₁.1 ∧ (∀ x, u₂.1 x = (T x).map Prod.snd) ∧ ∀ x, (T x = none → ∀ u, u₁.2.1 (addr x u) = none) ∧
    ∀ v v', T x = some (v, v') → ∃ y : Place → Fin 256, (∀ u, u₁.2.1 (addr x u) = some (y u)) ∧ Within e (streamsOf y) ∧
      v = seedOf e e' (streamsOf y)
theorem seed_step (g : (x : O) → ω → PMF (RO x × ω)) (x : Party × Sid) (K : Piece) (rq : Request) (past : Prop)
    (TB : Party × Bytes × ℕ → Option (Fin 256)) (TS : Party × Sid → Option (Seed F M)) (T : Pairs F M) (w w' : ω)
    (ok : K = 1 → rq.plan.Ok) (h : Holds e e' (past, TB, w) (TS, w') T) :
    Coupled (fun r r' => (∃ T', Holds e e' r.2 r'.2 T' ∧ Next T T' x K rq r.1 r'.1) ∧ ∀ z, (∀ u, z ≠ addr x u) → r.2.2.1 z = TB z)
      1 (260 * Rd.eps)
      (under (under g (keeps (V' := fun _ : Party × Bytes × ℕ => Fin 256) fun _ => unif _)) (answer e e') (.inr x) (past, TB, w))
      (under g (keeps (V' := fun _ : Party × Sid => Seed F M) fun _ => unif _) (.inr x) (TS, w')) := by
  obtain ⟨a, h1, h2, h3⟩ := h
  obtain rfl : w = w' := a
  dsimp only at h1 h2 h3
  rw [under_answer_inr]
  rcases hT : T x with _ | ⟨v, v'⟩
  · obtain ⟨put, p1, p2, p3⟩ := each_new g (a := fun j => addr x ((Fintype.equivFin Place).symm j))
      (fun j j' c => (Fintype.equivFin Place).symm.injective (addr_inj c).2) (fun j => (h3 x).1 hT _) w
    rw [p3, under_keeps_none _ _ (by rw [h2, hT]; rfl), PMF.map_comp, unif_eq_U]
    refine Coupled.map ((near_from (near_record e e' ok) (push_comp (Fintype.equivFin Place).injective)).mono
      (fun y v' r => ⟨⟨_, ⟨rfl, fun c => c.elim h1 fun c => c r.1, fun x' => ?_, fun x' => ?_⟩, .inr (.inr ⟨hT, r.2, rfl⟩)⟩,
        fun z hz => p2 _ _ fun j => hz _⟩)
      le_rfl le_rfl)
    · dsimp only
      by_cases c : x' = x
      · subst c; simp only [update_self]; rfl
      · exact (@update_of_ne _ _ (_) _ _ c _ _).trans ((h2 x').trans (congrArg _ (update_of_ne c _ _).symm))
    · by_cases c : x' = x
      · subst c
        rw [update_self]
        refine ⟨fun c => absurd c (by simp), fun a a' c => ⟨_, fun u => ?_, r.1, (Prod.mk.inj (Option.some.inj c)).1.symm⟩⟩
        have := p1 y (Fintype.equivFin Place u)
        rwa [Equiv.symm_apply_apply] at this
      · rw [update_of_ne c]
        have far : ∀ u, put y (addr x' u) = TB (addr x' u) := fun u => p2 _ _ fun j c' => c (addr_inj c').1
        exact ⟨fun t u => (far u).trans ((h3 x').1 t u), fun a a' t => ((h3 x').2 a a' t).imp fun y' t' =>
          ⟨fun u => (far u).trans (t'.1 u), t'.2⟩⟩
  · obtain ⟨y, y1, y2, rfl⟩ := (h3 x).2 v v' hT
    rw [each_old g _ (y := fun j => y ((Fintype.equivFin Place).symm j)) (fun j => y1 _), PMF.pure_map,
      under_keeps_some _ _ (by rw [h2, hT]; rfl)]
    have back := record_back y
    refine (Coupled.pure ⟨⟨T, ⟨rfl, fun c => c.elim h1 fun c => c ?_, h2, h3⟩, .inr (.inl ⟨?_, rfl⟩)⟩, fun _ _ => rfl⟩).mono (fun _ _ r => r) le_rfl zero_le
    · rwa [back]
    · simp only [record, back]; exact hT
theorem random_hosts (W : World) : Hosts (W := W)
    (under (under W.env.answer (keeps (V' := fun _ : Party × Bytes × ℕ => Fin 256) fun _ => unif _)) (answer e e'))
    (under W.env.answer (keeps (V' := fun _ : Party × Sid => Seed F M) fun _ => unif _)) (Holds e e') (260 * Rd.eps) where
  world := by
    rintro y ⟨past, TB, w⟩ ⟨TS, w'⟩ T ⟨a, b⟩
    obtain rfl : w = w' := a
    rw [under_answer_inl, under_keeps_inl, under_keeps_inl, PMF.map_comp]
    exact Coupled.map ((Coupled.refl _).mono (fun _ _ r => ⟨by rw [r]; rfl, by rw [r]; rfl, b⟩) le_rfl le_rfl)
  seed := by
    rintro x K rq ⟨past, TB, w⟩ ⟨TS, w'⟩ T ok h
    exact (seed_step e e' _ x K rq past TB TS T w w' ok h).mono (fun _ _ r => r.1) le_rfl le_rfl
end Nunatak.Engine.Labels
