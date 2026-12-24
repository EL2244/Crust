import Sylvanite.Witness.Quantum.PrfAsk
import Sylvanite.Witness.Quantum.Premises
/-! POPRF and passwords in the QROM: named attackers beat weakened schemes against every simulator and lose against the API,
and the bounds are small for adversaries that meet the premises, with and without requests. -/
open ENNReal Function
namespace Sylvanite.Witness.QPrfW
open Final Final.Model Final.Scheme Seeding Bridge Quantum Final.QPrf QZero Claim Impl Impl.Code Counts Witness.Live
set_option maxRecDepth 8000
variable {K₁ K₂ K₃ : Type} [LinearOrder K₁] [LinearOrder K₂] [LinearOrder K₃] (s : SuiteId) (twice : Bool) (h : ∀ O, Hashing O)
  (M : Reg Final.Bytes) (pk : s.row.cl.Picks) (π : s.row.Z.pk.Proof) (pick : ∀ u, Nizk.Pick (Suite.QPrf.Tri s.row.Z u))
  (κ₁ : ∀ u, (regE s.q.T (s.q.thin pk).E (u + 1) M).D ↪ K₁) (κ₂ : ∀ u, domO s.row.C _ (u + 1) M ↪ K₂)
  (κ₃ : ∀ u, (M.on (TS.inD s.q.T (u + 1) (s.q.thin pk).E M)).D ↪ K₃)

/-- The games of the API, the simulator of `qprf` for one key and `a` queries, and the two assumption terms for 2^43 stops. -/
noncomputable def api (A) := (s.row.qgame twice h M).servers A
noncomputable def simu (a : ℕ) := ((s.q.thin pk).simulator (M := M) (K := K₃) s.q.T π noAttempt s.tags pick κ₃ 0 a).simulator
noncomputable def terms (A : (Qrom M).Adv Srv (Srv.Ans (Option Bool)) Bool) : ℝ≥0∞ :=
  let t := (s.q.thin pk).stops (K₁ := K₁) (K₂ := K₂) s.q.T π κ₁ κ₂ (.plain s.q.T) 0
    (s.q.T.restS (upA s.q.T.β.lower askStr (seeing (Srv.relabel noAttempt) A))) (2 ^ 43)
  4 * ((2 ^ 43 : ℕ) * rt (s.row.plain.K * t false ⟨2 ^ 43, by norm_num⟩) + (2 ^ 10 : ℕ) * rt (s.row.plain.K * t true ⟨2 ^ 10, by norm_num⟩))

theorem loss_le : s.row.plain.K ≤ 16 := Nat.cast_le (α := ℝ≥0∞) (n := 16).2 (by cases s <;> decide +kernel)

theorem heard_le {x e v : ℕ} (hx : x ≤ 2 ^ 42) (he : e ≤ 2 ^ 10) (hv : v ≤ 1) : (few x e v 0).heard ≤ 2 ^ 43 :=
  Nat.sqrt_lt'.2 (lt_of_lt_of_le (Nat.mul_lt_mul'' (c := 2 ^ 43) (d := 2 ^ 43)
    (by simp only [Count.loud]; omega) (by simp only [Count.proved, Count.few]; omega)) (by norm_num))

/-- `qprf` (i) at up to 2^42 queries and 2^10 requests. -/
theorem gap_le {A x e v} (a : AtServers A (few x e v 0)) (hx : x ≤ 2 ^ 42) (he : e ≤ 2 ^ 10) (hv : v ≤ 1) :
    gap (api s twice h M A) (s.row.qspec.ideal (simu s M pk π pick κ₃ (2 ^ 43)) A true) ≤
      terms (K₁ := K₁) (K₂ := K₂) s M pk π κ₁ κ₂ A + 1 / 2 ^ 51 :=
  ((((qprf s).choose_spec twice h M pk π).1 pick κ₁ κ₂ κ₃).1.2 A _ x 0 ⟨2 ^ 10, by norm_num⟩ ⟨2 ^ 43, by norm_num⟩ (2 ^ 50) a
    (aims_of_hashes a.hash) rfl he (by simp only [Count.aim, PNat.mk_coe]; omega) (by simp only [Count.work]; omega)).2.1.trans
    (prf_le (loss_le s) _ _ rfl rfl le_rfl le_rfl (by simp only [Count.few]; omega) (heard_le hx he hv) le_rfl)

theorem terms_zero {A} (q : Only (Quiet s.q.T Mute) A) : terms (K₁ := K₁) (K₂ := K₂) s M pk π κ₁ κ₂ A = 0 := by
  have z := prf_zero s.q.T (s.q.thin pk) π κ₁ κ₂ (.plain s.q.T) noAttempt q 0 (2 ^ 43)
  have : ∀ {x y k a b : ℝ≥0∞}, a = 0 → b = 0 → 4 * (x * rt (k * a) + y * rt (k * b)) = 0 := fun e e' => by simp [e, e']
  exact this (z _ _) (z _ _)

variable {Q' : Type} {R' : Q' → Type} {M' : Model Q' R'} (Y : Simulator (Qrom M) M' (Option Bool))

/-- H2 leaves out the symbol: one hash call predicts an output against every simulator, the terms are zero, and against the API
the same attacker gains at most 2^-51. -/
theorem sep_noField : let A := ofRomAdv M (predict (offline (askThree s.C [] [])) (0, [], []))
    AtServers A (few 1 0 1 0) ∧ 1 / 2 ≤ ((noField s.setting).mapLeak noAttempt).poprfAdv Y A ∧
    terms (K₁ := K₁) (K₂ := K₂) s M pk π κ₁ κ₂ A = 0 ∧
    gap (api s twice h M A) (s.row.qspec.ideal (simu s M pk π pick κ₃ (2 ^ 43)) A true) ≤ 1 / 2 ^ 51 := by
  intro A
  have a : AtServers A (few 1 0 1 0) := within_ofRomAdv M (((does_offline _).thenValue _).atServers
    (hashes_predict (hashes_offline (n := 1) fun _ _ => ((Comp.Cost.ask _).map _).map _) _) le_rfl)
  have z := terms_zero (K₁ := K₁) (K₂ := K₂) s M pk π κ₁ κ₂ (A := A) (quiet_three s.setting)
  exact ⟨a, (wins_of noAttempt (noField s.setting) (seeing_offline ..) (offline_free ..) (offline_free ..) (out_le s.setting.W s.setting.Good s.setting.β) (sim₀ s.D)
    (s.noField_won _ (allowed_rep (n := 1) [] (by simp))) Y).2, z,
    (gap_le s twice h M pk π pick κ₁ κ₂ κ₃ a (by omega) (by omega) le_rfl).trans_eq (by rw [z, zero_add])⟩

/-- Without tickets no simulator, quantum or not, stands an honest client. -/
theorem noTicket_won : let S := spec s.setting; let xs := [] :: List.replicate (s.P.nMain - 1) []
    1 / 2 ≤ (Scheme.mapLeak { S with nOut := 0 } noAttempt).poprfAdv Y
      (ofRomAdv M (predict (viaTag [] (clientStart S [] xs) (clientFin S)) (0, [], []))) :=
  (wins_of noAttempt { spec s.setting with nOut := 0 } (seeing_viaTag ..) (viaTag_free ..) (viaTag_free ..) (out_le s.setting.W s.setting.Good s.setting.β) (sim₀ s.D)
    (s.noTicket_won _ (by cases s <;> exact allowed_rep [] (by simp))) Y).2

theorem api_gap (A) (Y : Simulator (Qrom M) M' (Option Bool)) : gap (api s twice h M A) (s.row.qspec.ideal Y A true) =
    ((spec s.setting).mapLeak noAttempt).poprfAdv Y A :=
by
  have e : s.row.qgame twice h M = s.D.qplay noAttempt M := qapiPlay_eq (D := s.D) (fun O h => @SuiteId.code O h s _) twice h M
  have e' : spec s.setting = s.D.spec := rfl
  rw [api, e, e']; rfl

/-- The terms are needed: an attacker without a time bound, who computes the function of the public key, brings their weighted
sum to `1/2 - 2^-51` or more. -/
theorem needed {t x} (ok : Allowed 1 s.tagged t [x]) : 1 / 2 ≤ terms (K₁ := K₁) (K₂ := K₂) s M pk π κ₁ κ₂
    (ofRomAdv M (predict (offline fun pk ref => (spec s.setting).fn pk ref t x) (0, t, x))) + 1 / 2 ^ 51 := by
  have a : AtServers (predict (offline (M := Rom) (Leak := Option Bool) fun pk ref => (spec s.setting).fn pk ref t x) (0, t, x))
      (few (2 ^ 42) 0 1 0) := ((does_offline _).thenValue _).atServers
    (hashes_predict (hashes_offline fun _ _ => s.ready.fn ..) _) le_rfl
  have w := fun Y : Simulator (Qrom M) Rom (Option Bool) => (wins_of noAttempt (spec s.setting) (seeing_offline ..) (offline_free ..)
    (offline_free ..) (out_le s.setting.W s.setting.Good s.setting.β) (sim₀ s.D) (s.fn_won _ ok) Y).2
  generalize predict (offline (M := Rom) (Leak := Option Bool) fun pk ref => (spec s.setting).fn pk ref t x) (0, t, x) = A at a w ⊢
  have g := gap_le s false Hashing.oracle M pk π (QPremises.picks s).some κ₁ κ₂ (fun _ => (QPremises.emb _).some)
    (within_ofRomAdv M a) le_rfl (Nat.zero_le _) le_rfl
  rw [api_gap] at g
  exact (w _).trans g

/-- An adversary that makes a key and a superposition query on strings of up to 64 bytes, asks for a value and measures. -/
noncomputable def prober (ψ) (I : Instr (QPremises.M ψ).W) (f : Fin I.n → Bool) :
    (Qrom (QPremises.M ψ)).Adv Srv (Srv.Ans (Option Bool)) Bool :=
  .query (.inr (.key none)) fun _ => .query (.inl (.inl (.query (xorQuery 64 Unit ψ)))) fun _ =>
  .query (.inr (.value 0 [] [])) fun _ => .query (.inl (.inl (.act I))) fun i => .pure (f i)

/-- For it both terms of `qprf` (i) are zero, and the distance is at most 2^-51. -/
theorem prober_close (ψ I f pk π pick κ₁ κ₂ κ₃) : terms (K₁ := K₁) (K₂ := K₂) s _ pk π κ₁ κ₂ (prober ψ I f) = 0 ∧
    gap (api s twice h _ (prober ψ I f))
      (s.row.qspec.ideal (simu (K₃ := K₃) s _ pk π pick κ₃ (2 ^ 43)) (prober ψ I f) true) ≤ 1 / 2 ^ 51 := by
  have z := terms_zero (K₁ := K₁) (K₂ := K₂) s _ pk π κ₁ κ₂ (A := prober ψ I f) ⟨trivial, fun _ =>
    ⟨fun w b e => calm_short _ (mem_upTo.1 ((xorQuery 64 Unit ψ).dom w b e)), fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩
  have c : ∀ w m, w (.inr (.key none)) + (w (.inl (.inl (.query (xorQuery 64 Unit ψ)))) + (w (.inr (.value 0 [] [])) +
      (w (.inl (.inl (.act I))) + 0))) = m → (prober ψ I f).Cost w m := fun w m e =>
    e ▸ .query _ _ _ fun _ => .query _ _ _ fun _ => .query _ _ _ fun _ => .query _ _ _ fun _ => .pure _ _
  have a : AtServers (prober ψ I f) (few 1 0 1 0) := by constructor <;> exact c _ _ rfl
  exact ⟨z, (gap_le s twice h _ pk π pick κ₁ κ₂ κ₃ a (by omega) (by omega) le_rfl).trans_eq (by rw [z, zero_add])⟩

/-! ### Requests -/

theorem bits_le : 90 ≤ s.row.plain.b := by cases s <;> decide +kernel

theorem heard_wide {x e v w : ℕ} (hx : x ≤ 2 ^ 73 + 2 ^ 50) (he : e ≤ 2 ^ 10) (hv : v ≤ 1) (hw : w ≤ 1) :
    (few x e v w).heard ≤ 2 ^ 74 :=
  Nat.sqrt_lt'.2 (lt_of_lt_of_le (Nat.mul_lt_mul'' (c := 2 ^ 74) (d := 2 ^ 74)
    (by simp only [Count.loud]; omega) (by simp only [Count.proved, Count.few]; omega)) (by norm_num))

/-- `qprf` (i) where both terms are zero by `prf_asks`: at up to 2^73 queries and 2^10 requests the bound on the distance applies
with `a = 2 ^ 74` and `V = 2 ^ 75`, and its right side is at most 2^-20. -/
theorem asks_close {A x e v} (q : Only (Away s.q.T Direct) A) (a : AtServers A (few x e v 0)) (hx : x ≤ 2 ^ 73) (he : e ≤ 2 ^ 10)
    (hv : v ≤ 1) :
    let n := few x e v 0; let k := s.row.plain
    let B := s.q.T.restS (upA s.q.T.β.lower askStr (seeing (Srv.relabel noAttempt) A))
    let b := 2 * ((s.q.thin pk).dist (K₁ := K₁) (K₂ := K₂) s.q.T π κ₁ κ₂ (.plain s.q.T) k 0 B ⟨2 ^ 10, by norm_num⟩ ⟨2 ^ 74, by norm_num⟩
      n.few n.heard (2 ^ 75) + rt n.key / 2 ^ 115) + k.qseen n (2 ^ 75)
    gap (api s twice h M A) (s.row.qspec.ideal (simu s M pk π pick κ₃ (2 ^ 74)) A true) ≤ b ∧ b ≤ 1 / 2 ^ 20 := by
  have z := prf_asks s.q.T (s.q.thin pk) π κ₁ κ₂ (.plain s.q.T) noAttempt q (2 ^ 74)
  have b := ((((qprf s).choose_spec twice h M pk π).1 pick κ₁ κ₂ κ₃).1.2 A _ x 0 ⟨2 ^ 10, by norm_num⟩ ⟨2 ^ 74, by norm_num⟩ (2 ^ 75) a (aims_of_hashes a.hash)
    rfl he (by simp only [Count.aim, PNat.mk_coe]; omega) (by simp only [Count.work]; omega)).2.1
  have c : ∀ {a₁ a₂}, a₁ = 0 → a₂ = 0 → 2 * (s.row.plain.qaim a₁ a₂ 1 (2 ^ 10) (2 ^ 74) (few x e v 0).few (few x e v 0).heard (2 ^ 75) +
      rt (few x e v 0).key / 2 ^ 115) + s.row.plain.qseen (few x e v 0) (2 ^ 75) ≤ 1 / 2 ^ 20 := by
    rintro _ _ rfl rfl
    exact prf_wide (loss_le s) (bits_le s) rfl (Nat.zero_le _) rfl (by simp only [Count.light]; omega) le_rfl le_rfl
      (by simp only [Count.few]; omega) (heard_wide (by omega) he hv (Nat.zero_le _))
  exact ⟨b, c (z _ _) (z _ _)⟩

/-- An adversary that makes a key, validates it, blinds `xs` and sends the request as the client does, then queries all strings
of up to 64 bytes in superposition and measures. It does not finalize. -/
noncomputable def sender (t : Final.Bytes) (xs : List Final.Bytes) (ψ) (I : Instr (QPremises.M ψ).W) (f : Option Final.Bytes → Fin I.n → Bool) :
    (Qrom (QPremises.M ψ)).Adv Srv (Srv.Ans (Option Bool)) Bool :=
  ofRomAdv _ (viaTag t (clientStart (spec s.setting) t xs) fun _ r => pure (some r)) >>= fun r =>
    .query (.inl (.inl (.query (xorQuery 64 Unit ψ)))) fun _ => .query (.inl (.inl (.act I))) fun i => .pure (f r i)

/-- It meets the premises of `asks_close`, so the distance is at most 2^-20. -/
theorem sender_close (t xs ψ I f pk π pick κ₃) : Only (Away s.q.T Direct) (sender s t xs ψ I f) ∧
    AtServers (sender s t xs ψ I f) (few (2 ^ 41 + 2 ^ 70 + 1) 1 0 0) ∧ gap (api s twice h _ (sender s t xs ψ I f))
    (s.row.qspec.ideal (simu (K₃ := K₃) s _ pk π pick κ₃ (2 ^ 74)) (sender s t xs ψ I f) true) ≤ 1 / 2 ^ 20 := by
  have a : AtServers (viaTag (M := Rom) (Leak := Option Bool) t (clientStart (spec s.setting) t xs) fun _ r => pure (some r))
      (few (2 ^ 41 + 2 ^ 70 + 0) 1 0 0) :=
    (does_viaTag _ _ _).atServers (hashes_viaTag _ (s.ready.client.start _ _) fun _ _ => .pure ..) le_rfl
  have a' := within_ofRomAdv (QPremises.M ψ) a
  have c : ∀ {w m} n, (ofRomAdv (QPremises.M ψ) (viaTag (M := Rom) (Leak := Option Bool) t (clientStart (spec s.setting) t xs)
      fun _ r => pure (some r))).Cost w m → w (.inl (.inl (.query (xorQuery 64 Unit ψ)))) + (w (.inl (.inl (.act I))) + 0) = n →
      (sender s t xs ψ I f).Cost w (m + n) := fun n b e =>
    b.bind fun _ => e ▸ .query _ _ _ fun _ => .query _ _ _ fun _ => .pure _ _
  have n : AtServers (sender s t xs ψ I f) (few (2 ^ 41 + 2 ^ 70 + 0 + 1) 1 0 0) :=
    ⟨c 1 a'.1 rfl, c 0 a'.2 rfl, c 0 a'.3 rfl, c 0 a'.4 rfl, c 0 a'.5 rfl, c 0 a'.6 rfl, c 0 a'.7 rfl, c 0 a'.8 rfl,
      c 0 a'.9 rfl, c 0 a'.10 rfl, c 0 a'.11 rfl⟩
  refine (fun q : Only (Away s.q.T Direct) (sender s t xs ψ I f) => ⟨q, n, (asks_close (K₁ := ℕ) (K₂ := ℕ) s twice h _ pk π pick
    (fun _ => (QPremises.emb _).some) (fun _ => (QPremises.emb _).some) κ₃ q n (by norm_num) (by norm_num) (Nat.zero_le _)).elim
    le_trans⟩) ?_
  refine Only.bind ?_ fun _ =>
    ⟨fun w b e => far_short _ (mem_upTo.1 ((xorQuery 64 Unit ψ).dom w b e)), fun _ => ⟨trivial, fun _ => trivial⟩⟩
  refine Only.subst (p := Sum.elim (Sum.elim (fun _ => True) fun b => Far s.q.T (.inl b)) Direct) (fun x e => ?_) ?_
  · rcases x with (x | b) | q
    exacts [x.elim, Only.ask e, Only.ask e]
  unfold viaTag
  refine (Only.ask trivial).bind ?_
  rintro ⟨_, _ | k⟩; · trivial
  dsimp only
  refine Only.bind ?_ ?_
  · unfold alone Model.hon
    exact Only.subst (p := Sum.elim (fun _ => True) fun b => Far s.q.T (.inl b)) (fun _ e => Only.ask (by exact e))
      ((start_far s.setting ..).subst fun _ e => by exact Only.ask (by exact e))
  rintro (_ | a); · trivial
  exact (Only.ask trivial).bind (by rintro ⟨_, _ | _⟩ <;> trivial)

/-! ### Passwords -/

/-- The proof string of the stand-in key exists. -/
noncomputable def proof : s.row.Z.pk.Proof := ⟨default, [], 0, [], []⟩

/-- `qprf` (ii) where both terms are zero, by `pw_zero` or `pw_asks`, at up to 2^73 + 2^50 queries and 2^10 requests. -/
theorem guess_le {g p A x e v w} (a : Within A Pw.srvCalls Pw.cliCalls (few x e v w)) (l : Calls A (Pw.wLoose g p) 0)
    (q : Only (Quiet s.q.T MutePw) A ∨ Only (Away s.q.T DirectPw) A) (hp : p ≤ 1) (hx : x ≤ 2 ^ 73 + 2 ^ 50) (he : e ≤ 2 ^ 10)
    (hv : v ≤ 1) (hw : w ≤ 1) :
    (s.row.qgame twice h M).pw g p A ≤ p + 1 / 2 ^ 20 := by
  have pk := (QPremises.client_picks s).some
  have π : s.row.Z.pk.Proof := proof s
  have z := fun two m => q.elim
    (pw_zero s.q.T (s.q.thin pk) π (fun _ => (QPremises.emb _).some) (fun _ => (QPremises.emb _).some) (.plain s.q.T) noAttempt g · 0 (2 ^ 74) two m)
    (pw_asks s.q.T (s.q.thin pk) π (fun _ => (QPremises.emb _).some) (fun _ => (QPremises.emb _).some) (.plain s.q.T) noAttempt g · (2 ^ 74) two m)
  have b := ((((qprf (K₁ := ℕ) (K₂ := ℕ) (K₃ := ℕ) s).choose_spec twice h M pk π).1 (QPremises.picks s).some (fun _ => (QPremises.emb _).some)
    (fun _ => (QPremises.emb _).some) (fun _ => (QPremises.emb _).some)).2 g p A _ x 0 ⟨2 ^ 10, by norm_num⟩ ⟨2 ^ 74, by norm_num⟩ (2 ^ 75) a
    (aims_of_hashes a.hash) rfl he (by simp only [Count.aim, PNat.mk_coe]; omega) l (by simp only [Count.work]; omega)).1
  have c : ∀ {a₁ a₂}, a₁ = 0 → a₂ = 0 → (rt p + s.row.plain.qaim a₁ a₂ 1 (2 ^ 10) (2 ^ 74) (few x e v w).few (few x e v w).heard (2 ^ 75)) ^ 2 +
      s.row.plain.qseen (few x e v w) (2 ^ 75) + s.row.plain.qvictim (few x e v w) (2 ^ 75) ≤ p + 1 / 2 ^ 20 := by
    rintro _ _ rfl rfl
    exact pw_le (loss_le s) (bits_le s) rfl hw rfl (by simp only [Count.light]; omega) le_rfl le_rfl
      (by simp only [Count.few]; omega) (heard_wide hx he hv hw) hp
  exact b.trans (c (z _ _) (z _ _))

/-- The client's generator returns a constant: one watched session tells one of eight passwords with no guess. The attacker keeps to
the counts of `qprf` (ii), is in the class for which both terms are zero (`pw_zero`) and gains at most 2^-20 against the API. -/
theorem sep_stuck : let S := stuckRnd (spec s.setting)
    let A := ofRomAdv M (seeing (Pw.relabel fun _ => 0) (watcher S (Pop1.dict (manyInputs 8) (by decide)) [] (manyInputs 8)))
    (Within A Pw.srvCalls Pw.cliCalls (few (8 * (2 ^ 41 + 2 ^ 70)) 0 0 1) ∧ Calls A (Pw.wLoose 0 (1 / (8 : ℕ))) 0 ∧
      Only (Quiet s.q.T MutePw) A) ∧
    1 / (8 : ℕ) + 1 / 2 ≤ (S.mapLeak noAttempt).pwAdv 0 (1 / (8 : ℕ)) A ∧
    (s.row.qgame twice h M).pw 0 (1 / (8 : ℕ)) A ≤ 1 / (8 : ℕ) + 1 / 2 ^ 20 := by
  intro S A
  have w := s.sep_stuck
  have a : Within A Pw.srvCalls Pw.cliCalls (few (8 * (2 ^ 41 + 2 ^ 70)) 0 0 1) := within_ofRomAdv M (w.within.seeing _)
  have q : Only (Quiet s.q.T MutePw) A :=
    quiet_of s.setting _ (watcher_stuck_quiet s.setting (s.setup ·) (fun _ => le_rfl) rfl (fun _ => rfl) rfl ..)
  have l : Calls A (Pw.wLoose 0 (1 / (8 : ℕ))) 0 := by
    refine (classical_embeds (σ := Unit) M _).2.2 _ _ (Calls.seeing _ ((watcher_calls _ _ _ _).mono ?_))
    have : Guessable (Pop1.dict (manyInputs 8) (by decide)) (0 + 1) (1 / (8 : ℕ)) :=
      Pop1.dict_guessable (len := 3) (manyInputs_nodup (by omega)) (by decide)
    simp only [Pw.wLoose, if_pos this]; rfl
  refine ⟨⟨a, l, q⟩, ?_, guess_le s twice h M a l (.inl q) (by simp) (by norm_num) (Nat.zero_le _) (Nat.zero_le _) le_rfl⟩
  rw [pwAdv_ofRomAdv, pwAdv_mapLeak, seeing_watcher]; exact w.wins

/-- An adversary that makes a key, names a law, steals the output, sends a request, queries in superposition and measures. -/
noncomputable def thief (D : PMF Final.Bytes) (req : Final.Bytes) (ψ) (I : Instr (QPremises.M ψ).W) (f : Fin I.n → Final.Bytes) :
    (Qrom (QPremises.M ψ)).Adv Pw (Pw.Ans (Option Bool)) Final.Bytes :=
  .query (.inr (.srv (.key none))) fun _ => .query (.inr (.enrol D)) fun _ => .query (.inr (.steal 0 [])) fun _ =>
  .query (.inr (.srv (.eval 0 [] req))) fun _ =>
  .query (.inl (.inl (.query (xorQuery 64 Unit ψ)))) fun _ => .query (.inl (.inl (.act I))) fun i => .pure (f i)

/-- It meets the premises of `qprf` (ii) and (iii), for every law with the stated mass, and wins with probability at most `p + 2^-20`. -/
theorem thief_premises {D g p} (hD : Guessable D (g + 1) p) (hp : p ≤ 1) (req ψ I f) :
    Within (thief D req ψ I f) Pw.srvCalls Pw.cliCalls (few 1 1 1 0) ∧ Calls (thief D req ψ I f) (Pw.wLoose g p) 0 ∧
    Calls (thief D req ψ I f) (Pw.wOther 0) 0 ∧ (s.row.qgame twice h _).pw g p (thief D req ψ I f) ≤ p + 1 / 2 ^ 20 := by
  have c : ∀ w m, w (.inr (.srv (.key none))) + (w (.inr (.enrol D)) + (w (.inr (.steal 0 [])) + (w (.inr (.srv (.eval 0 [] req))) +
      (w (.inl (.inl (.query (xorQuery 64 Unit ψ)))) + (w (.inl (.inl (.act I))) + 0))))) = m → (thief D req ψ I f).Cost w m := fun w m e =>
    e ▸ .query _ _ _ fun _ => .query _ _ _ fun _ => .query _ _ _ fun _ => .query _ _ _ fun _ => .query _ _ _ fun _ =>
      .query _ _ _ fun _ => .pure _ _
  have a : Within (thief D req ψ I f) Pw.srvCalls Pw.cliCalls (few 1 1 1 0) := by constructor <;> exact c _ _ rfl
  have l : Calls (thief D req ψ I f) (Pw.wLoose g p) 0 := c _ _ (by simp [Pw.wLoose, hD])
  exact ⟨a, l, c _ _ rfl, guess_le s twice h _ a l (.inr ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ =>
    ⟨fun w b e => far_short _ (mem_upTo.1 ((xorQuery 64 Unit ψ).dom w b e)), fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩⟩⟩)
    hp (by omega) (by omega) le_rfl (Nat.zero_le _)⟩

end Sylvanite.Witness.QPrfW
