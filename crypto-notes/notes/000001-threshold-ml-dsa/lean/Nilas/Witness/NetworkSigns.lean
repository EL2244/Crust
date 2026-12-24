import Nilas.Witness.NetworkRun
import Nilas.Proof.Calls
/-! # The network signs: the counts of its calls, and the tests at the end -/
noncomputable section
namespace Nilas.Network
open Common ShortLived ShortLived.Witness Classical Function FitsProof
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {α : Type} {j : Job}

/-! ## Counts -/
section Counts
variable {o : Move P I → Bool} {c₀ c₁ c₂ : ℕ}
theorem calls_round {S : List ℕ} {f : ℕ × ℕ → Net P I (Except Abort α)} {c : ℕ} (h : ∀ x, (f x).Calls o c) :
    (round S f).Calls o (S.length * c) := by
  simpa only [round, List.length_zipIdx] using (Plan.calls_mapM (l := S.zipIdx) fun x _ => h x).map
theorem calls_learn (h₀ : ∀ x, (o (.point x)).toNat ≤ c₀) {l : List (Point I.PK P.b)} {m : ℕ} (hl : l.length ≤ m) (T) :
    (learn l T).Calls o (m * c₀) := by
  induction l generalizing T m with
  | nil => trivial
  | cons x l ih =>
    exact (((Prog.Calls.call _).mono (h₀ x)).bind fun _ => ih le_rfl _).mono (by
      rw [List.length_cons] at hl; nlinarith)
variable (h₀ : ∀ x, (o (.point x)).toNat ≤ c₀) (h₁ : ∀ p L i, (o (.offer p L i)).toNat ≤ c₁)
  (h₂ : ∀ x, ¬ x.isOracle → ¬ x.isOffer → (o x).toNat ≤ c₂)
include h₀ h₂
theorem calls_session (a k) : (session j a k : Net P I _).Calls o (3 * j.S.length * c₂ + (j.S.length + 5) * c₀) := by
  have r (x : Move P I) (h : ¬ x.isOracle) (h' : ¬ x.isOffer) : (move x).Calls o c₂ := (Prog.Calls.call _).mono (h₂ _ h h')
  refine Prog.Calls.mono (a := j.S.length * c₂ + (1 * c₀ + (1 * c₀ + (1 * c₀ + (j.S.length * c₂ + (j.S.length * c₀ +
    (1 * c₀ + (1 * c₀ + (j.S.length * c₂ + 0))))))))) ?_ (by ring_nf; omega)
  unfold session
  refine .bind (calls_round fun _ => r (.commit _) nofun nofun) ?_
  rintro (_ | cms)
  · trivial
  refine .sample_bind fun salt => (calls_learn h₀ le_rfl _).bind fun _ => (calls_learn h₀ le_rfl _).bind fun _ =>
    (calls_learn h₀ le_rfl _).bind fun _ => ?_
  split
  swap; · trivial
  refine .bind (calls_round fun _ => r (.reveal ..) nofun nofun) ?_
  rintro (_ | ops)
  · trivial
  refine (calls_learn h₀ (by simp) _).bind fun _ => ?_
  split
  swap; · trivial
  refine (calls_learn h₀ le_rfl _).bind fun _ => (calls_learn h₀ le_rfl _).bind fun _ => ?_
  split
  swap; · trivial
  refine .bind (calls_round fun _ => r (.answer ..) nofun nofun) ?_
  rintro (_ | zs)
  · trivial
  dsimp only
  split <;> trivial
include h₁
theorem calls_makeKey (a L) :
    (makeKey j a L : Net P I _).Calls o (j.S.length * c₁ + 2 * j.S.length * c₂ + (j.S.length + 3) * c₀) := by
  have r (x : Move P I) (h : ¬ x.isOracle) (h' : ¬ x.isOffer) : (move x).Calls o c₂ := (Prog.Calls.call _).mono (h₂ _ h h')
  refine Prog.Calls.mono (a := j.S.length * c₁ + (1 * c₀ + (1 * c₀ + (1 * c₀ + (j.S.length * c₂ + (j.S.length * c₀ +
    (j.S.length * c₂ + 0))))))) ?_ (by ring_nf; omega)
  unfold makeKey
  refine .bind (calls_round fun _ => (Prog.Calls.call (Move.offer ..)).mono (h₁ ..)) ?_
  rintro (_ | offers)
  · trivial
  refine .sample_bind fun salt => (calls_learn h₀ le_rfl _).bind fun _ => (calls_learn h₀ le_rfl _).bind fun _ =>
    (calls_learn h₀ le_rfl _).bind fun _ => ?_
  split
  swap; · trivial
  refine .bind (calls_round fun _ => r (.open ..) nofun nofun) ?_
  rintro (_ | ops)
  · trivial
  refine (calls_learn h₀ (by simp) _).bind fun _ => ?_
  split
  swap; · trivial
  refine .bind (calls_round fun _ => r (.finish ..) nofun nofun) ?_
  rintro (_ | vouches)
  · trivial
  dsimp only
  split <;> trivial
theorem calls_network (i) :
    (network j i : Net P I _).Calls o (j.S.length * c₁ + 5 * j.S.length * c₂ + (2 * j.S.length + 8) * c₀) := by
  refine ((calls_makeKey h₀ h₁ h₂ _ _).bind (b := 3 * j.S.length * c₂ + (j.S.length + 5) * c₀ + 0) ?_).mono (by ring_nf; omega)
  rintro (_ | ⟨k, c⟩)
  · trivial
  refine (calls_session h₀ h₂ _ _).bind ?_
  rintro (_ | σ) <;> trivial
end Counts
theorem counted (h : j.S.length = P.T) : Counted P I (network j) (2 * P.T + 8) (6 * P.T) P.T 1 := fun i => by
  refine ⟨(calls_network (c₀ := 1) (c₁ := 0) (c₂ := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun x a _ => by simp [a]) i).mono
    (by omega), (calls_network (c₀ := 0) (c₁ := 1) (c₂ := 1) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun _ _ _ => Bool.toNat_le _) i).mono (by omega), (calls_network (c₀ := 0) (c₁ := 1) (c₂ := 0) (fun _ => le_rfl)
    (fun _ _ _ => le_rfl) (fun x _ a => by simp [a]) i).mono (by omega), leaves_any _ _ ?_⟩
  rintro (_ | ⟨k, c⟩)
  · exact Nat.zero_le _
  refine leaves_any _ _ ?_
  rintro (_ | σ)
  exacts [Nat.zero_le _, le_rfl]

/-! ## The tests at the end -/
variable {O : Oracles I.PK P.b} {a : Rho × Mat} {keys : List (I.PK × I.SK)} {d : Draws} {L : Committee I.PK} {k : KeyState}
  {c : Certificate I.Sig} {r : ℕ → Run I.PK P.b} {g : State P I}
theorem Made.pk (m : Made j O a d L k c r) : c.pk a = PK.of a k.t := by rw [m.shape]; simp [Certificate.pk, PK.of]
theorem Made.signers (m : Made j O a d L k c r) : c.S = j.S ∧ c.terms = j.terms := by rw [m.shape]; exact ⟨m.S, m.terms⟩
/-- A party whose key stands at place `i` is party `i - 1`, if the keys are distinct. -/
theorem party_eq (nd : (keys.map (·.1)).Nodup) {T p i : ℕ} {x} (hp : keys[p]? = some x)
    (hi : (j.list T (keys.map (·.1))).key i = some x.1) : p = i - 1 := by
  simp only [Job.list, Committee.key] at hi
  split_ifs at hi
  exact (List.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.1 hp).1) nd).1 (by rw [hi, List.getElem?_map, hp]; rfl)
theorem leaves_places {f : ℕ × I.Sig → Code I.PK P.b Prop} : ∀ l : List (ℕ × I.Sig),
    Leaves (fun vs => ∀ x ∈ vs, ∃ y ∈ l, x.1 = y.1) (l.mapM fun x => (x.1, ·) <$> f x)
  | [] => fun _ h => by cases h
  | y :: l => by
    rw [List.mapM_cons, bind_map_left]
    refine leaves_any _ _ fun v => leaves_bind _ _ (leaves_places l) fun vs h x hx => ?_
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨y, by simp, rfl⟩
    · obtain ⟨z, hz, e⟩ := h x hx
      exact ⟨z, by simp [hz], e⟩
/-- If each signer's approval is in the log, the game counts no win. -/
theorem no_win (nd : (keys.map (·.1)).Nodup) (hL : L = j.list P.T (keys.map (·.1))) (m : Made j O a d L k c r) (hk : g.keys = keys)
    (log : ∀ i ∈ j.S, (i - 1, vouchOf O a L k, formatted j.ctx j.M) ∈ g.log) (σ : Sig) :
    ∀ b ∈ (fixed O (wins P I a ⟨L, c, j.now, j.ctx, j.M, [σ]⟩ g)).support, ¬ b := by
  intro b hb
  simp only [wins, fixed_bind, G, fixed_call, PMF.pure_bind, fixed_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hb
  obtain ⟨ok, -, vs, hv, rfl⟩ := hb
  rintro ⟨-, -, p, x, hp, -, ⟨y, hy, -⟩, few⟩
  obtain ⟨z, hz, e⟩ := leaves_fixed O _ (leaves_places _) vs hv y (List.mem_of_find?_eq_some hy)
  have mem : y.1 ∈ j.S := by rw [e, ← m.signers.1]; exact (List.of_mem_zip (List.mem_of_mem_take hz)).1
  have := List.find?_some hy
  obtain rfl := party_eq nd (hk ▸ hp) (hL ▸ of_decide_eq_true this)
  rw [m.pk, m.signers.1, m.signers.2, ← m.S, ← m.terms] at few
  exact absurd (List.count_pos_iff.2 (log _ mem)) (by simp only [State.approvals, List.length_singleton] at few; rw [vouchOf]; omega)
theorem Made.verifies (ok : j.Ok P.T keys.length) (hL : L = j.list P.T (keys.map (·.1))) (m : Made j O a d L k c r) {σ : Sig}
    (hσ : Passes O (accepts call 55 (PK.of a k.t) (formatted j.ctx j.M) σ)) :
    Gives O (verifier P I a ⟨L, c, j.now, j.ctx, j.M, [σ]⟩) True := by
  obtain ⟨h₁, h₂, h₃, -⟩ := ok.list
  rw [← hL] at h₁ h₂ h₃
  exact (certificatePasses P I O a L k c.vouches).2 c _ _ _ _ ((certificate_eq m.count m.pass).trans (congrArg _ m.shape.symm)) h₁
    (by rw [hL]; rfl) (m.S ▸ ok.2.1.1) (m.S ▸ h₂) (m.terms ▸ h₃) (m.terms ▸ ok.2.2.1.1) (m.terms ▸ ok.2.2.1.2.1) ok.2.2.2
    fun _ h => List.mem_singleton.1 h ▸ hσ
theorem At.drew {e} (h : At keys j.S r e g) (h' : ∀ i ∈ j.S, Shows d i (r i)) : Drew j keys d g :=
  ⟨h.keys, h.clean, fun x hx => ⟨_, (h.runs x hx).1, h' _ (List.fst_mem_of_mem_zipIdx hx)⟩⟩
theorem At.logged {r' e} (h : At keys j.S r' e g) {i} (hi : i ∈ j.S) : e i ⊆ g.log := by
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hi
  exact (h.runs (i, n) (List.mem_zipIdx_iff_getElem?.2 hn)).2

/-- The run at any parameters with room for one session, and under any identity scheme whose keys can sign. -/
theorem play_signed {n : ℕ} (ok : j.Ok P.T n) (hP : 0 < P.cap ∧ 2402 ≤ P.B) (ks : Fin n → I.PK × I.SK)
    (hk : ∀ i, ks i ∈ (fixed O (onH P I I.keygen)).support) (nd : Injective fun i => (ks i).1) (hv : Vouches O (List.ofFn ks))
    (hs : ∀ i ∈ j.S, d.s i ∈ P.share.support ∧ d.y i ∈ P.nonce.support) {v}
    (e : v = values j a O P.R (j.list P.T ((List.ofFn ks).map (·.1))) d) (calm : Quiet j a P.R d v) :
    True ∈ (fixed O (play n (network j) (signed j a (List.ofFn ks) d v))).support := by
  have nd : ((List.ofFn ks).map (·.1)).Nodup := by rw [List.map_ofFn]; exact List.nodup_ofFn.2 nd
  have ok' : j.Ok P.T (List.ofFn ks).length := by rwa [List.length_ofFn]
  simp only [play, fixed_bind, fixed_sample, PMF.mem_support_bind_iff]
  refine ⟨a, mem_unif a, ks, mem_each O _ ks hk, ?_⟩
  generalize List.ofFn ks = keys at *
  subst e
  refine May.bind (O := O) (a := a) (keys := keys) (Φ := fun out g => True ∈ (fixed O (signed j a keys d _ a out g)).support)
    ((makeKey_may ok' hv fun i hi => (hs i hi).1).mono ?_)
  rintro _ g ⟨k, c, r, rfl, m, h⟩
  refine .bind ((session_may ok hP (fun i hi => (hs i hi).2) calm m h).mono ?_)
  rintro _ g' ⟨σ, r', e, rfl, pk, z, hσ, h', f⟩
  refine .ret ?_
  obtain ⟨b, hb⟩ := (fixed O (wins P I a ⟨_, c, j.now, j.ctx, j.M, [σ]⟩ g')).support_nonempty
  rw [signed, sure_bind (m.verifies ok' rfl hσ), fixed_bind]
  exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, (PMF.mem_support_pure_iff ..).2 (eq_true ⟨trivial,
    no_win nd rfl m h'.keys (fun i hi => h'.logged hi (f i hi).2) σ b hb,
    ⟨c, σ, rfl, m.signers.1, m.signers.2, m.pk.trans pk.symm, z⟩, rfl, h'.drew fun i hi => (f i hi).1⟩).symm⟩

/-! ## At the rows -/
theorem stock_keys {L n : ℕ} (hL : 0 < L) (O : Oracles (stock L).PK P.b) {ids : Fin n → (Rho × Mat) × Pair}
    (h : ∀ i, (ids i).2 ∈ Stock.key.support) : (∀ i, stockKey (ids i) ∈ (fixed O (onH P (stock L) (stock L).keygen)).support) ∧
    Vouches (I := stock L) O (List.ofFn fun i => stockKey (ids i)) := by
  refine ⟨fun i => (PMF.mem_support_bind_iff ..).2 ⟨(ids i).1, mem_unif _, (PMF.mem_support_bind_iff ..).2
    ⟨(ids i).2, h i, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩, fun k hk m => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hk
  exact stock_signs (g := hashOf O) (hash := call) (fun _ => rfl) (ids i).1 (h i) hL m
theorem rows_room : ∀ w ∈ rows, 0 < w.cap ∧ 2402 ≤ w.B ∧ 9 ≤ w.b ∧ w.R ≤ 250000 := by unfold rows; decide
theorem law_full {IK : Type} {b : ℕ} (O : Oracles IK b) (x) : O x ∈ (Point.law x).support := by cases x <;> exact mem_unif _

theorem signs : Signs := by
  intro w hw T L n j ok hL hL' P 𝒜
  refine ⟨⟨counted (P := P) ok.2.1.1, ?_, by have := ok.1; omega⟩, fun a ids d O hi hs => ?_⟩
  · obtain ⟨-, h₂, h₃, -⟩ := ok.1
    have h₁ : T ≤ 128 := h₂.trans h₃
    show 2 * T + 8 + (6 * T + n + 2) * (20 + 6 * T + (2 * L + 4)) + (1 + T) * (12 + (2 * L + 4)) ≤ _
    exact le_trans (b := 2 * 128 + 8 + (6 * 128 + 128 + 2) * (20 + 6 * 128 + (2 * 2 ^ 64 + 4)) + (1 + 128) * (12 + (2 * 2 ^ 64 + 4)))
      (by gcongr) (by norm_num)
  intro keys v run calm
  have h : True ∈ (fixed O run).support := play_signed (P := P) ok ⟨(rows_room w hw).1, (rows_room w hw).2.1⟩ _
    (stock_keys hL O hi.1).1 hi.2 (stock_keys hL O hi.1).2 hs rfl calm
  exact ⟨(PMF.apply_pos_iff ..).2 h, (PMF.apply_pos_iff ..).2 (mem_lazy _ O (law_full _) _ _ (fun _ _ h => by cases h) h)⟩
theorem met : Met := fun T n => by
  refine ⟨fun h₁ h₂ h₃ => ⟨⟨⟨0, List.range' 1 T, ⟨0, 0, []⟩, 0, [], [], ⟨0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨h₁, h₂, h₃, by norm_num⟩,
    ⟨by simp, List.pairwise_lt_range' .., fun i hi => ?_⟩, by simp, by simp⟩, fun L =>
    ⟨fun i => ((fun _ => ⟨i, by omega⟩, 0), Stock.key.support_nonempty.some), fun _ => Stock.key.support_nonempty.some_mem,
      fun i i' e => ?_⟩⟩, fun w hw j ⟨⟨h₁, h₂, h₃, _⟩, ⟨e, hR, _⟩, _⟩ =>
    ⟨fun s h => ⟨fun i => (rows_small w hw _ (h i).1 (h i).2).1, fun r => ⟨?_, ?_⟩⟩, fun IK O a L d short => ?_⟩⟩
  · have := List.mem_range'_1.1 hi; omega
  · exact Fin.ext (Fin.mk.inj (congrFun (congrArg (·.1.1) e) 0))
  · exact (size_list_sum (B := 1) _ _ fun x _ => (size_rot ..).trans_le (h _).1).trans (by rw [List.length_zipIdx]; omega)
  · exact (size_list_sum (B := 1) _ _ fun x _ => (size_rot ..).trans_le (h _).2).trans (by rw [List.length_zipIdx]; omega)
  obtain ⟨i, S, hS⟩ := List.exists_cons_of_length_pos (l := j.S) (by omega)
  refine ⟨fun x => if x = i then cancel (values j a O w.R L d).g else 0, fun x => ?_, ?_⟩
  · refine (rows_small w hw _ ?_ ?_).2 <;> dsimp only <;> split_ifs
    exacts [size_cancel _, by simp [size_zero], by simp [cancel, size_zero], by simp [size_zero]]
  have calm (o) := quiet (rows_room w hw).2.2.1 (rows_room w hw).2.2.2 a.2 o (values j a O w.R L d).g (values j a O w.R L d).r
    (i := i) (S := S) (List.nodup_cons.1 (hS ▸ hR.imp ne_of_lt)).1 (by rw [← hS]; omega) d.s (hS ▸ short)
  rw [← hS] at calm
  unfold Quiet
  unfold values at calm ⊢
  dsimp only at calm ⊢
  exact calm _

/-! ## The controls -/
section
variable (a keys)
/-- Each result of the program, from any state and on any answers of the oracles, meets `Φ`. -/
def Must (p : Net P I α) (Φ : α → Prop) : Prop :=
  ∀ g, Leaves (fun x => Φ x.1) ((p.serve (host P I a) g).via (signing P I keys))
variable {a keys}
theorem Must.bind {β : Type} {p : Net P I α} {f : α → Net P I β} {Ψ Φ} (h : Must a keys p Ψ) (h' : ∀ x, Ψ x → Must a keys (f x) Φ) :
    Must a keys (p >>= f) Φ := fun g => by
  rw [serve_seq, via_bind]
  exact leaves_bind _ _ (h g) fun x hx => h' _ hx _
theorem Must.any {β : Type} {p : Net P I α} {f : α → Net P I β} {Φ} (h : ∀ x, Must a keys (f x) Φ) : Must a keys (p >>= f) Φ :=
  .bind (Ψ := fun _ => True) (fun _ => leaves_true _) fun x _ => h x
theorem Must.refused {S : List ℕ} (hS : 0 < S.length) {f : ℕ × ℕ → Net P I (Except Abort α)}
    (h : ∀ x, Must a keys (f x) fun y => ∃ e, y = .error e) : Must a keys (round S f) (· = none) := by
  obtain ⟨i, S, rfl⟩ := List.exists_cons_of_length_pos hS
  rw [round, List.zipIdx_cons, List.mapM_cons, _root_.map_bind]
  refine .bind (h _) ?_
  rintro _ ⟨e, rfl⟩
  rw [_root_.map_bind]
  exact .any fun _ _ => rfl
theorem must_finish (never : ∀ k m, Leaves (· = none) (I.sign k m)) (ℓ ops) :
    Must a keys (move (P := P) (.finish ℓ ops)) fun y => ∃ e, y = .error e := fun g => by
  rw [move, serve_call, host, via_bind]
  refine leaves_any _ _ ?_
  rintro ⟨e | m, g'⟩
  · exact ⟨e, rfl⟩
  dsimp only
  rw [via_bind, signBy, via_call]
  refine leaves_bind (Q' := (· = none)) _ _ ?_ ?_
  · simp only [signing]
    split
    exacts [Plan.leaves_via (never ..) _, rfl]
  · rintro _ rfl
    exact ⟨_, rfl⟩
theorem must_fail (hS : 0 < j.S.length) (never : ∀ k m, Leaves (· = none) (I.sign k m)) (i) :
    Must a keys (network (P := P) j i) (·.sigs = []) := by
  refine .bind (Ψ := (· = none)) ?_ (by rintro _ rfl _; rfl)
  unfold makeKey
  refine .any ?_
  rintro (_ | offers)
  · exact fun _ => rfl
  refine .any fun _ => .any fun _ => .any fun _ => .any fun _ => ?_
  split
  swap; · exact fun _ => rfl
  refine .any ?_
  rintro (_ | ops)
  · exact fun _ => rfl
  refine .any fun _ => ?_
  split
  swap; · exact fun _ => rfl
  exact .bind (.refused hS fun _ => must_finish never _ _) (by rintro _ rfl _; rfl)
end
theorem lazy_leaves {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {X : α → Prop} {p : Prog Z V α} (h : Leaves X p) (T) :
    ∀ x ∈ (lazy ν p T).support, X x := by
  rw [lazy_eq_lawWith]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  exact lawWith_leaves h _ y hy
theorem needsVouches : NeedsVouches := fun w _ T n j ok a keys d v => by
  refine (PMF.apply_eq_zero_iff ..).2 fun h => lazy_leaves _ (X := Not) ?_ _ _ h trivial
  refine leaves_any _ _ fun a' => leaves_any _ _ fun ks => leaves_bind _ _ (must_fail (by have := ok.1.1; have := ok.2.1.1; omega)
    (fun k m => leaves_any (Q := (· = none)) (digest call _ m) (fun _ => pure none) fun _ => rfl) _ _) fun x hx => leaves_any _ _ fun _ => leaves_any _ _ fun _ => ?_
  rintro ⟨-, -, ⟨c, σ, e, -⟩, -⟩
  rw [e] at hx
  cases hx
/-- No key takes a signature with an empty commitment hash. -/
theorem empty_fails {Z : Type} {V : Z → Type} (hash : Bytes → Prog Z V Out) (k m) {σ : Sig} (h : σ.ct = []) :
    Leaves Not (accepts hash 55 k m σ) :=
  leaves_bind (Q' := Not) _ _ (leaves_any _ _ fun _ => leaves_any _ _ fun o x => by
    have := congrArg List.length x.2
    rw [h, take, List.length_take, List.length_ofFn] at this
    exact absurd this (by decide)) fun _ a x => a x.1
theorem leaves_fails {Z ι : Type} {V : Z → Type} {f : ι → Prog Z V Prop} {x : ι} (h : Leaves Not (f x)) :
    ∀ l : List ι, x ∈ l → Leaves (fun vs => ¬ ∀ b ∈ vs, b) (l.mapM f)
  | y :: l, m => by
    rw [List.mapM_cons]
    rcases List.mem_cons.1 m with rfl | m
    · exact leaves_bind _ _ h fun b n => leaves_any _ _ fun _ a => n (a b List.mem_cons_self)
    · exact leaves_any _ _ fun _ => leaves_bind _ _ (leaves_fails h l m) fun _ n a => n fun b m => a b (List.mem_cons_of_mem _ m)
theorem testsVouches : TestsVouches := fun P L a out σ h e => by
  unfold verifier
  split_ifs with c
  swap; · exact id
  rcases h with h | h
  · obtain ⟨n, hn⟩ := List.getElem?_of_mem h
    have l : n < out.c.S.length := (List.getElem?_eq_some_iff.1 hn).1.trans_eq (c.2.trans c.1.symm)
    refine leaves_any _ _ fun _ => leaves_bind _ _ (leaves_fails (x := (out.c.S[n], σ)) ?_ _
      (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨List.getElem?_eq_getElem l, hn⟩))) fun _ n =>
      leaves_any _ _ fun _ x => n x.1.2.2.2.2.2.2
    split
    exacts [Plan.leaves_via (empty_fails _ _ _ e) _, id]
  · exact leaves_any _ _ fun _ => leaves_any _ _ fun _ => leaves_bind _ _ (leaves_fails (empty_fails _ _ _ e) _ h) fun _ n x => n x.2.2.2
end Nilas.Network
