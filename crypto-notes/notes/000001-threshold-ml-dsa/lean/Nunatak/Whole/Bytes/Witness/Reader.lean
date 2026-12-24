import Nunatak.Engine.Keygen.Main
import Nunatak.Whole.Main
import Nunatak.Whole.Bytes.Proof.Calls
/-! # Which record of a batch key generation's bound can show

`Keygen.Wire.Realizes` asks the PRF to look uniform as one record. At the design's record of a batch its bound is void: an adversary
that follows one run and tests one record of the honest pair drives the bound to about 1 (`void`). `Keygen.Wire.RealizesRead` has an
instance at the design's reader on raw bytes (`atReader`). There the same test tells nothing, since a test of one record that holds
under every function in place of KMAC holds of all raw values (`every_test`). The reading is the design's record if no sampler runs
past the bytes (`reads_design`), and differs from it for some function (`not_exact`), so that condition is needed. -/
noncomputable section
namespace Nunatak.Whole.Bytes.Witness.Reader
open Classical Function Common Nunatak.Protocol Nunatak.Engine
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option exponentiation.threshold 2000

section Twin
open Keygen
variable {G : FieldQ} {κ : Kem} {Yb : Type} {L : ℕ} [Fintype Yb] [Nonempty Yb] (C : Keygen.Wire.Code G L)
  (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Keygen.Wire.Tag) (F : Str32 → Name → (Yb × Keygen.Wire.Link L) × KRec G)
  (c : Party) (expandA : Rho → Mat)
/-- An adversary of the byte game, and after it one read of the honest pair's record in run `k`, tested by `P`. -/
def twin (P : Yb → Prop) (k : ℕ) (y : Str64) (B : Keygen.Wire.Adversary G κ Yb) : Keygen.Wire.Adversary G κ Yb :=
  (bind (m := Prog (Call G κ ⊕ Keygen.Wire.Ask G κ Yb) (Two Call.Reply Keygen.Wire.Ask.Reply)) B fun g =>
    .ask (.inr (.batch k (c + 1) c y)) fun (o : Option Yb) => .ret (g ∧ ∃ v ∈ o, P v))
variable (P : Yb → Prop) (k : ℕ) (y : Str64) (B : Keygen.Wire.Adversary G κ Yb)
theorem real_same (hP : ∀ K x, P (F K (.inl x)).1.1) :
    Keygen.Wire.realPr C nm Mac F c expandA (twin c P k y B) = Keygen.Wire.realPr C nm Mac F c expandA (twin c (fun _ => True) k y B) := by
  let hr := Keygen.Wire.host (G := G) (κ := κ) (X := Empty) (RX := fun e => e.elim) C nm Mac F c expandA (fun _ => .real) (fun _ => .byRecord)
  have e : (twin c P k y B).serve hr [] = (twin c (fun _ => True) k y B).serve hr [] := by
    simp only [twin, serve_seq]
    congr 1; funext r
    have lv : Leaves (fun a : Option Yb × _ => ∀ w ∈ a.1, P w) (hr (.inr (.batch k (c + 1) c y)) r.2) := by
      simp only [hr, Keygen.Wire.host, Keygen.host]
      split
      · intro w hw; cases hw
      · split
        · intro w hw; cases hw
        · simp only [if_true]
          intro w hw; cases hw; exact hP _ _
    refine Whole.bind_congr_leaves lv fun a ha => ?_
    obtain ⟨_ | w, s⟩ := a
    · simp [Prog.serve]
    · simp [Prog.serve, ha w rfl]
  unfold Keygen.Wire.realPr Keygen.Wire.chance Keygen.Wire.play
  rw [e]
/-- The reads of records in the byte game. -/
def isBatch : Call G κ ⊕ Keygen.Wire.Ask G κ Yb → Bool | .inr (.batch ..) => true | _ => false
/-- The reads of records in the game with the ideal link. -/
def isBatch' {Y : Type} : Call G κ ⊕ Keygen.Ask G κ Y → Bool | .inr (.batch ..) => true | _ => false
omit [Fintype Yb] [Nonempty Yb] in
theorem layer_calls (h : B.Calls isBatch 0) : (B.serve (Keygen.Wire.layer C nm Mac F c) []).Calls isBatch' 0 := by
  rw [← one_mul 0]
  refine Prog.Calls.serve (fun x N => ?_) h _
  rcases x with x | ρ | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · exact .map (.call _)
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact Keygen.Wire.deliver_calls C nm Mac F c (e := 0) (f := 0) (fun _ _ => rfl) (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) ..
  all_goals exact .map (.call _)
theorem ideal_fresh {Y Q : Type} {R : Q → Type} (x : IAsk) (f : ℕ → IRun Y) (hf : ∀ k, (f k).table = fun _ => none) :
    Leaves (fun r => ∀ k, (r.2 k).table = fun _ => none) (Keygen.ideal (R := R) expandA x f) := by
  have up : ∀ (k) (ir : IRun Y), ir.table = (f k).table → ∀ j, (update f k ir j).table = fun _ => none := by
    intro k ir h j
    by_cases e : j = k
    · subst e; rw [update_self, h]; exact hf j
    · rw [update_of_ne e]; exact hf j
  cases x with
  | key k =>
    simp only [Keygen.ideal]; split
    · exact hf
    · exact fun _ _ => up k _ rfl
  | name k p q => intro j; dsimp only; split; exacts [up k _ (by rfl) j, hf j]
  | keep k i => intro j; dsimp only; split; exacts [up k _ (by rfl) j, hf j]
/-- No record was read. -/
def Fresh {Y : Type} (s : List (SRun G κ Y) × (ℕ → IRun Y)) : Prop := ∀ k, (s.2 k).table = fun _ => none
theorem fresh_after {Y α : Type} [Fintype Y] [Nonempty Y] (F : Str32 → Name → Y × KRec G)
    (A : Prog (Call G κ ⊕ Keygen.Ask G κ Y) (Two Call.Reply Keygen.Ask.Reply) α) (h : A.Calls isBatch' 0) :
    Leaves (fun r => Fresh r.2) (A.serve (idealHost F c expandA) ([], fun _ => .init)) := by
  refine Whole.leaves_mono (Whole.leaves_serve_calls (Inv := fun m s => m = 0 ∧ Fresh s) (fun x s m hm hs => ?_) h ⟨rfl, fun _ => rfl⟩)
    fun r hr => hr.elim fun _ h => h.2
  obtain ⟨rfl, hs⟩ := hs
  refine Whole.leaves_mono (P := fun r => Fresh r.2) ?_ fun r hr => ⟨by omega, hr⟩
  rcases x with x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · exact fun _ => hs
  · exact Whole.leaves_bind (Whole.leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => hs
  · simp only [idealHost]
    split
    · exact hs
    · refine Whole.leaves_bind (Whole.leaves_serve (Inv := fun f : ℕ → IRun Y => ∀ k, (f k).table = fun _ => none) ?_ _ hs) fun r hr => hr
      rintro (y | y) f hf
      · exact fun _ => hf
      · exact ideal_fresh expandA y f hf
  · exact hs
  · simp [isBatch'] at hm
  · exact hs
theorem ideal_small (h : B.Calls isBatch 0) :
    idealPr F c expandA (Keygen.Wire.toLink C nm Mac F c (twin c P k y B)) ≤ (mean (unif Yb) fun v => ind (P v)).toReal := by
  let hi := idealHost (G := G) (κ := κ) F c expandA
  unfold idealPr idealGame
  rw [Env.pr_eq_mean]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_le _ fun t _ => ?_)
  simp only [Keygen.Wire.toLink, twin, serve_map, serve_seq, mean_lawWith_map, mean_lawWith_seq]
  refine mean_le _ fun r hr => ?_
  have hs : Fresh r.1.2 := lawWith_leaves (fresh_after c expandA F _ (layer_calls C nm Mac F c B h)) t r hr
  obtain ⟨⟨⟨g, N⟩, s⟩, t⟩ := r
  dsimp only at hs ⊢
  have form : hi (.inr (.batch k (c + 1) c y)) s = pure (none, s) ∨ ∃ nx : Yb × Keygen.Wire.Link L → _,
      hi (.inr (.batch k (c + 1) c y)) s = sample (unif (Yb × Keygen.Wire.Link L)) >>= fun v => pure (some v, nx v) := by
    simp only [hi, idealHost]
    split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · try simp only [if_true]
        split
        · rename_i w hw
          have h0 := congrFun (hs k) y
          rw [h0] at hw; cases hw
        · exact .inr ⟨_, rfl⟩
  show mean (lawWith _ (hi (.inr (.batch k (c + 1) c y)) s >>= fun a => pure (((g ∧ ∃ v ∈ a.1.map (·.1), P v), N), a.2)) t) _ ≤ _
  rcases form with e | ⟨nx, e⟩
  · rw [e, pure_bind, mean_lawWith_pure]; simp
  · rw [e]
    simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind, mean_lawWith_sample_seq, mean_lawWith_pure, mean_unif_prod]
    refine mean_mono _ fun v _ => mean_le _ fun _ _ => ?_
    by_cases hv : P v
    · rw [ind_pos hv]; exact mean_ind_le_one _ _
    · simp [hv]
/-- The bound of `Keygen.Wire.Realizes`. -/
def bound (B : Keygen.Wire.Adversary G κ Yb) (n d q : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (κ.fails + |κ.drawn.cca .closed (Keygen.Wire.toCca C nm Mac F c expandA B k)|) +
    |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F (Keygen.Wire.toPrfShared C nm Mac F c expandA B)| +
    |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F (Keygen.Wire.toPrfPair C nm Mac F c expandA B)| +
    |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed Mac (Keygen.Wire.toPrfMac C nm Mac F c expandA B)| +
    d / 2 ^ 256 + slack G n d (q + d)
omit [Fintype Yb] [Nonempty Yb] in
theorem twin_calls (o : Call G κ ⊕ Keygen.Wire.Ask G κ Yb → Bool) (ho : o (.inr (.batch k (c + 1) c y)) = false) {m : ℕ}
    (h : B.Calls o m) : (twin c P k y B).Calls o m :=
  Prog.Calls.bind_le (a := m) (b := 0) h (fun _ => ⟨by simp [ho], fun _ => trivial⟩) le_rfl
theorem swallows (hP : ∀ K x, P (F K (.inl x)).1.1) (h : B.Calls isBatch 0) (n d q : ℕ) (hG : 2 ^ 16 < Fintype.card G.E)
    (hn : B.Calls (fun x => x matches .inr (.start _)) n) (hd : B.Calls (fun x => x matches .inr (.deliver ..)) d)
    (hq : B.Calls Sum.isLeft q) :
    Keygen.Wire.realPr C nm Mac F c expandA (twin c (fun _ => True) k y B) - (mean (unif Yb) fun v => ind (P v)).toReal ≤
      bound C nm Mac F c expandA (twin c P k y B) n d q := by
  have a := wireRealization G κ Yb L C nm Mac F expandA c (twin c P k y B) n d q hG
    ((twin_calls c P k y B _ rfl hn).of_le (by rintro (_ | _ | _ | _ | _ | _) <;> exact id))
    ((twin_calls c P k y B _ rfl hd).of_le (by rintro (_ | _ | _ | _ | _ | _) <;> exact id)) (twin_calls c P k y B _ rfl hq)
  have b := ideal_small C nm Mac F c expandA P k y B h
  rw [← real_same C nm Mac F c expandA P k y B hP]
  have := (abs_le.1 a).2
  unfold bound
  linarith

/-! ## The control on bytes: its counts, and a read after it -/
open Keygen.Wire.Witness Honest Control in
/-- After the control, the read of a record of the honest pair is answered. -/
theorem control_reads (roles : Roles) : 1 - 3 * κ.fails ≤ Keygen.Wire.realPr C nm Mac F c expandA
    (twin c (fun _ => True) 0 y (Keygen.Wire.Witness.control (κ := κ) C nm Mac F c expandA roles)) := by
  have win (g : (x : Call G κ ⊕ Empty) → Two Call.Reply (fun e => e.elim) x) (fr : Str32) (co : Party → κ.Coins)
      (fresh : Party → Str32) (coins : Party → Party → κ.Coins) (key : Str32)
      (hg : Setup.Good ⟨F, expandA, fun x => g (.inl x), update coins c co, update fresh c fr, roles⟩) :
      ∃ (Q : Prop) (s : List (Keygen.Run G κ (Yb × Keygen.Wire.Link L))),
        result g ((twin c (fun _ => True) 0 y (Keygen.Wire.Witness.rounds C nm Mac F c expandA roles fr co)).serve
          (Keygen.Wire.host C nm Mac F c expandA (fun _ => .real) fun _ => .byRecord) [Control.started roles fresh coins key]) =
          some (Q, s) ∧ Q := by
    set w : Setup G κ (Yb × Keygen.Wire.Link L) :=
      ⟨F, expandA, fun x => g (.inl x), update coins c co, update fresh c fr, roles⟩ with hw
    have h : At C nm Mac w c 0 (start w) (Control.started roles fresh coins key) (PState.init c roles fr, fun _ _ => none) :=
      ⟨fun i hi => (update_of_ne hi _ _).symm, fun i hi => congrArg (PState.init i roles) (update_of_ne hi _ _).symm,
        fun _ _ _ => rfl, congrArg (PState.init c roles) (update_self c fr fresh).symm, fun _ _ _ => rfl⟩
    obtain ⟨r, cs, s, e, h', ha⟩ := rounds_run (w := w) (g := g) (fun _ => rfl) (List.range 10) rfl h fine_start (leads hg)
    obtain ⟨h1, h2, h21, -, -, all⟩ := Control.parties c
    rw [show w.coins c = co from update_self ..] at e
    have share (i : Party) (hi : i ≠ c) : result g (Keygen.Wire.host C nm Mac F c expandA (fun _ => .real)
        (fun _ => .byRecord) (.inr (.share 0 i)) [r]) = some ((s.1 i).kept, [r]) := by
      simp only [Keygen.Wire.host, Keygen.host, hi, if_false, List.getElem?_cons_zero, Option.bind_some, h'.party i hi]; rfl
    have kp : ¬ (c + 1 = c ∨ c = c + 1 ∨ (r.party (c + 1)).kept.isNone) := by
      obtain ⟨_, _, hk, -⟩ := ha
      rw [h'.party _ h1, show (s.1 (c + 1)).kept = _ from hk (c + 1)]
      simp [h1, h1.symm]
    have e₀ : result g ((Keygen.Wire.Witness.rounds C nm Mac F c expandA roles fr co).serve
        (Keygen.Wire.host C nm Mac F c expandA (fun _ => .real) fun _ => .byRecord) [Control.started roles fresh coins key]) =
        some (Keygen.Agree expandA s.1, [r]) := by
      simp only [Keygen.Wire.Witness.rounds, serve_seq, serve_call, result_seq]
      refine (congrArg (Option.bind · _) e).trans ?_
      simp only [Option.bind_some, share _ h1, share _ h2, serve_pure, h'.own]
      refine congrArg (fun o => some (AgreeShares expandA o, [r])) (funext fun i => ?_)
      rcases all i with rfl | rfl | rfl <;> simp [*]
    rw [twin, serve_seq, result_seq, e₀, Option.bind_some]
    simp only [Prog.serve, Keygen.Wire.host, Keygen.host, List.getElem?_cons_zero, if_neg kp, if_true]
    exact ⟨_, _, rfl, ha, _, rfl, trivial⟩
  rw [Keygen.Wire.realPr, Keygen.Wire.chance]
  generalize hk : (fun x : Call G κ ⊕ Empty => _) = k
  have ek (g : (x : Call G κ) → x.Reply) (x : Call G κ ⊕ Empty) :
      fixed g (k x) = .pure (match x with | .inl x => g x | .inr e => e.elim) := by
    subst hk; rcases x with x | ⟨⟨⟩⟩; rfl
  generalize hq : Prog.via k _ = p
  have bad : (Env.random Call.law).law (Not <$> p) True ≤ 3 * mean (unif (κ.Coins × κ.Coins)) fun c => ind (Fails κ c) := by
    refine le_trans ?_ (mean_bad κ)
    rw [← mean_update c, ← mean_ind_true, Env.law_map, mean_map]
    have e : p = sample (unif Str32) >>= fun fr => sample (unif (Party → κ.Coins)) >>= fun co =>
          sample (unif (Party → Str32)) >>= fun fresh => sample (unif (Party → Party → κ.Coins)) >>= fun coins =>
            sample (unif Str32) >>= fun key => (Prod.fst <$>
              (twin c (fun _ => True) 0 y (Keygen.Wire.Witness.rounds C nm Mac F c expandA roles fr co)).serve
              (Keygen.Wire.host (X := Empty) (RX := fun e => e.elim) C nm Mac F c expandA (fun _ => .real) fun _ => .byRecord)
                [Control.started roles fresh coins key]).via k := hq.symm
    rw [e, Env.law_sample_seq, mean_bind]
    refine mean_le _ fun fr _ => ?_
    rw [Env.law_sample_seq, mean_bind]
    refine mean_mono _ fun co _ => ?_
    rw [Env.law_sample_seq, mean_bind]
    refine mean_le _ fun fresh _ => ?_
    rw [Env.law_sample_seq, mean_bind]
    refine mean_mono _ fun coins _ => ?_
    rw [Env.law_sample_seq, mean_bind]
    refine mean_le _ fun key _ => mean_le _ fun Q hQ => ind_mono fun hn => ?_
    by_contra hg
    rw [Env.law_random] at hQ
    obtain ⟨g, -, hQ⟩ := lazy_support _ _ _ hQ
    rw [fixed_via g _ k (ek g)] at hQ
    obtain ⟨Q', s, e, h⟩ := win (fun x => match x with | .inl x => g x | .inr e => e.elim) fr co fresh coins key
      fun i j hij => not_not.1 fun hne => hg ⟨i, j, hij, hne⟩
    rw [fixed_of_result _ _ (a := Q') (by rw [result_map, e]; rfl)] at hQ
    exact hn (((PMF.mem_support_pure_iff _ _).1 hQ).symm ▸ h)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (mean_ind_ne_top _ _)) bad
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  have h' := (Env.random Call.law).pr_not p
  have : (Env.random Call.law).Pr (Not <$> p) ≤ 3 * κ.fails := h
  linarith
omit [Fintype Yb] [Nonempty Yb] in
open Keygen.Wire.Witness in
theorem control_calls {o : Call G κ ⊕ Keygen.Wire.Ask G κ Yb → Bool} {e f a : ℕ} (he : ∀ x, (o (.inl x)).toNat ≤ e)
    (hf : ∀ k i b h xs, (o (.inr (.deliver k i b h xs))).toNat ≤ f) (hs : ∀ k i, o (.inr (.share k i)) = false)
    (ha : ∀ ρ, (o (.inr (.start ρ))).toNat ≤ a) (roles : Roles) :
    (Keygen.Wire.Witness.control (κ := κ) C nm Mac F c expandA roles).Calls o (a + 10 * (2 * f + 216 * e)) := by
  have ow (co : Party → κ.Coins) (x : PCall G κ) : (own F co x).Calls o (e * (Sound.isOracle x).toNat) := by
    cases x with
    | oracle x => exact (Prog.Calls.call _).mono (by simpa [Sound.isOracle] using he x)
    | _ => trivial
  have ln (co : Party → κ.Coins) (st : PState G κ) (rd : ℕ) (j v : Party) (x : Keygen.Wire.LCall G) :
      (ownLink Mac F c co st rd j v x).Calls o (e * 8 * (Keygen.Wire.isHeads x).toNat) := by
    rcases x with y | y | b
    · trivial
    · trivial
    simpa [Keygen.Wire.isHeads, ownLink] using Prog.Calls.via (ow co) (heads_calls ..)
  have rd (co : Party → κ.Coins) (s) :
      (Keygen.Wire.Witness.controlRound C nm Mac F c expandA co s).Calls o (2 * f + 216 * e) := by
    obtain ⟨st, z⟩ := s
    have tk (j : Party) : (if st.stage ≤ 2 then pure (some ((z j c).bind Sum.getLeft?)) else
        (Keygen.Wire.arrive C nm st.roles st.sid (st.stage - 1) j c ((z j c).bind Sum.getRight?)).via
          (ownLink Mac F c co st (st.stage - 1) j j) : Keygen.Wire.Witness.Below G κ Yb (Option (Option (Msg G κ)))).Calls o (e * 8) :=
      .ite trivial (by simpa using Prog.Calls.via (ln co _ _ _ _) (Keygen.Wire.arrive_calls C nm ..))
    have pt (s : PState G κ) (m : Option (Msg G κ)) (n) (j : Party) :
        ((Keygen.Wire.travel C nm s.sid m).via (ownLink Mac F c co s n j c)).Calls o 0 := by
      simpa using Prog.Calls.via (ln co _ _ _ _) (Keygen.Wire.travel_calls C nm ..)
    unfold Keygen.Wire.Witness.controlRound
    refine .bind_le ((Prog.Calls.call _).mono (hf ..)) (b := f + 216 * e) (fun _ => ?_) (by omega)
    refine .bind_le ((Prog.Calls.call _).mono (hf ..)) (b := 216 * e) (fun _ => ?_) (by omega)
    refine .bind_le (tk _) (b := 208 * e) (fun a => ?_) (by omega)
    refine .bind_le (tk _) (b := 200 * e) (fun b => ?_) (by omega)
    refine .bind_le (a := e * 200) (b := 0) ?_ (fun r => .bind_le (a := 0) (b := 0) ?_ (fun _ => trivial) le_rfl) (by omega)
    · cases (a.bind fun a => b.map (Keygen.Wire.pairUp (c + 1) c a))
      exacts [trivial, Prog.Calls.via (ow co) (Sound.step_calls ..)]
    · cases r
      exacts [trivial, .bind_le (pt ..) (b := 0) (fun _ => .bind_le (pt ..) (b := 0) (fun _ => trivial) le_rfl) le_rfl]
  have fold (co : Party → κ.Coins) (l : List ℕ) (s) :
      (l.foldlM (fun s _ => Keygen.Wire.Witness.controlRound C nm Mac F c expandA co s) s).Calls o
        (l.length * (2 * f + 216 * e)) := by
    induction l generalizing s with
    | nil => trivial
    | cons x l ih =>
      rw [List.foldlM_cons]
      exact .bind_le (rd co s) (fun _ => ih _) (by rw [List.length_cons]; exact le_of_eq (by ring))
  unfold Keygen.Wire.Witness.control Keygen.Wire.Witness.rounds
  exact .sample_bind fun _ => .sample_bind fun _ => .bind_le ((Prog.Calls.call _).mono (ha _)) (b := 10 * (2 * f + 216 * e))
    (fun _ => .bind_le (fold ..) (b := 0) (fun _ => .bind_le (.call_zero (hs ..) 0) (b := 0)
      (fun _ => .bind_le (.call_zero (hs ..) 0) (b := 0) (fun _ => trivial) le_rfl) le_rfl) (by simp)) le_rfl
end Twin

/-! ## The design's record -/
variable {F : Field₂} {M : EtaMac} {L' : ℕ}
/-- The test that all 1,280 coordinates of one unread slot are zero. -/
def zeros (v : Wire.Record F M L') : Prop := ∀ j, v.1.halvesB .nonce 0 j (.carry ⟨0, by norm_num⟩) = 0
/-- Adds `δ` to that slot. -/
def shift (δ : Fin 1280 → ZMod 2) : Wire.Record F M L' ≃ Wire.Record F M L' where
  toFun v := ({ v.1 with halvesB := v.1.halvesB + fun | .nonce => fun _ j _ => δ j | .commit => 0 }, v.2)
  invFun v := ({ v.1 with halvesB := v.1.halvesB - fun | .nonce => fun _ j _ => δ j | .commit => 0 }, v.2)
  left_inv v := by simp
  right_inv v := by simp
/-- That slot. -/
def plane (v : Wire.Record F M L') : Fin 1280 → ZMod 2 := fun j => v.1.halvesB .nonce 0 j (.carry ⟨0, by norm_num⟩)
theorem zeros_rare : (mean (unif (Wire.Record F M L')) fun v => ind (zeros v)) * 2 ^ 1280 ≤ 1 := by
  have e : ∀ δ : Fin 1280 → ZMod 2, (mean (unif (Wire.Record F M L')) fun v => ind (zeros v)) =
      mean (unif (Wire.Record F M L')) fun v => ind (plane v = -δ) := fun δ => by
    rw [← mean_unif_equiv (shift (F := F) (M := M) (L' := L') δ) (fun v => ind (zeros v))]
    congr 1; funext v; congr 1
    refine propext ⟨fun h => funext fun j => eq_neg_of_add_eq_zero_left (h j), fun h j => ?_⟩
    show plane v j + δ j = 0
    rw [h]; exact neg_add_cancel (δ j)
  have s : ∑ δ : Fin 1280 → ZMod 2, (mean (unif (Wire.Record F M L')) fun v => ind (plane v = -δ)) ≤ 1 := by
    rw [← mean_sum]
    refine mean_le _ fun v _ => ?_
    rw [Finset.sum_eq_single (-plane v)]
    · exact ind_le_one _
    · intro b _ hb; exact ind_neg fun h => hb (by rw [h]; simp)
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [← e, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul] at s
  rw [mul_comm]
  exact_mod_cast s
variable (e : B32 ≃ F.E) (e' : B32 ≃ M.F) {G : Keygen.FieldQ} {κ : Keygen.Kem} {L : ℕ} (C : Keygen.Wire.Code G L)
  (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
/-- **Control: the bound is void at the design's record.** Let the records of the batches be the design's, under any function `K`
in place of KMAC. An adversary follows one run, with 20 deliveries and at most 2,160 calls, and tests one record of the honest
pair. For it the bound of `Keygen.Wire.Realizes` is at least 1, less three failures of ML-KEM and `2^-1280`. -/
theorem void (prf : Keygen.Str32 → Keygen.Name → (Wire.Record F M L' × Keygen.Wire.Link L) × Keygen.KRec G) (c : Party)
    (expandA : Rho → Mat) (K : PairKey → Bytes × ℕ → Fin 256)
    (hd : ∀ k x, (prf k (.inl x)).1.1 = Labels.wireDesign e e' L' K k x) (y : Keygen.Str64) (roles : Roles)
    (hG : 2 ^ 16 < Fintype.card G.E) :
    let B := twin c zeros 0 y (Keygen.Wire.Witness.control (κ := κ) C nm Mac prf c expandA roles)
    B.Calls (fun x => x matches .inr (.start _)) 1 ∧ B.Calls (fun x => x matches .inr (.deliver ..)) 20 ∧ B.Calls Sum.isLeft 2160 ∧
      1 - 3 * κ.fails - 1 / 2 ^ 1280 ≤ bound C nm Mac prf c expandA B 1 20 2160 := by
  have n := control_calls (κ := κ) C nm Mac prf c expandA (o := fun x => x matches .inr (.start _)) (e := 0) (f := 0) (a := 1)
    (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) (fun _ _ => rfl) (fun _ => le_rfl) roles
  have d := control_calls (κ := κ) C nm Mac prf c expandA (o := fun x => x matches .inr (.deliver ..)) (e := 0) (f := 1) (a := 0)
    (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) (fun _ _ => rfl) (fun _ => le_rfl) roles
  have q := control_calls (κ := κ) C nm Mac prf c expandA (o := Sum.isLeft) (e := 1) (f := 0) (a := 0)
    (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) (fun _ _ => rfl) (fun _ => le_rfl) roles
  refine ⟨twin_calls c _ 0 y _ _ rfl n, twin_calls c _ 0 y _ _ rfl d, twin_calls c _ 0 y _ _ rfl q, ?_⟩
  have a := swallows C nm Mac prf c expandA zeros 0 y (Keygen.Wire.Witness.control (κ := κ) C nm Mac prf c expandA roles)
    (fun k x => by rw [hd]; exact fun _ => rfl)
    (control_calls C nm Mac prf c expandA (e := 0) (f := 0) (a := 0) (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) (fun _ _ => rfl)
      (fun _ => le_rfl) roles) 1 20 2160 hG
    (n.of_le (by rintro (_ | _ | _ | _ | _ | _) <;> exact id)) (d.of_le (by rintro (_ | _ | _ | _ | _ | _) <;> exact id)) q
  have r : (mean (unif (Wire.Record F M L')) fun v => ind (zeros v)).toReal ≤ 1 / 2 ^ 1280 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (zeros_rare (F := F) (M := M) (L' := L'))
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one] at this
    rw [le_div_iff₀ (by positivity)]; exact this
  have b := control_reads (κ := κ) C nm Mac prf c expandA y roles
  linarith

/-! ## The design's reader on raw bytes -/
open Keygen.Wire (through readBy)
/-- The design's reader on the bytes that the batches read. -/
def reader (y : Raw L') : Wire.Record F M L' := (Labels.seedOf e e' (Labels.streamsOf y.1), y.2)
/-- **`RealizesRead` at the design's reader**, with the bound of `Realizes` on raw bytes. -/
theorem atReader (K : PairKey → Bytes × ℕ → Fin 256) (kg : PairKey → Keygen.Str64 → Keygen.Wire.Link L × Keygen.KRec G)
    (c : Party) (expandA : Rho → Mat) (B : Keygen.Wire.Adversary G κ (Wire.Record F M L')) (n d q : ℕ)
    (hG : 2 ^ 16 < Fintype.card G.E) (hn : B.Calls (fun x => x matches .inr (.start _)) n)
    (hd : B.Calls (fun x => x matches .inr (.deliver ..)) d) (hq : B.Calls Sum.isLeft q) :
    |Keygen.Wire.realPr C nm Mac (readBy (reader e e') (joint L' K kg)) c expandA B -
      Keygen.idealPr (joint L' K kg) c expandA (Keygen.Wire.toLink C nm Mac (joint L' K kg) c (through (reader e e') B))| ≤
      bound C nm Mac (joint L' K kg) c expandA (through (reader e e') B) n d q :=
  Keygen.wireRealizationRead G κ _ _ (reader e e') L C nm Mac _ expandA c B n d q hG
    (hn.of_le (by rintro (_ | _ | _ | _ | _ | _) <;> exact id)) (hd.of_le (by rintro (_ | _ | _ | _ | _ | _) <;> exact id)) hq
/-- **The reading is the design's record**, unless a sampler runs past the bytes. -/
theorem reads_design (K : PairKey → Bytes × ℕ → Fin 256) (kg : PairKey → Keygen.Str64 → Keygen.Wire.Link L × Keygen.KRec G)
    (k : PairKey) (s : Sid) (h : Labels.Within e (Labels.streamsOf (rawOf L' K k s).1)) :
    (readBy (reader e e') (joint L' K kg) k (.inl s)).1.1 = Labels.wireDesign e e' L' K k s :=
  Prod.ext (((exact' F M e e' L').2 K k s).1 h) ((exact' F M e e' L').2 K k s).2
/-- **No test of one record that holds under every function is rare in the ideal game**: it holds of all raw values. -/
theorem every_test (P : Wire.Record F M L' → Prop) (k : PairKey) (s : Sid) (h : ∀ K, P (reader e e' (rawOf L' K k s)))
    (y : Raw L') : P (reader e e' y) := by
  have inj : Injective (address (L := L') s) := fun a b hab =>
    (Prod.mk.inj ((exact' F M e e' L').1 (a₁ := (s, a)) (a₂ := (s, b)) hab)).2
  let f : Labels.Place ⊕ Signer × Fin 1025 × Fin L' → Fin 256 := Sum.elim y.1 fun x => y.2 x.1 x.2.1 x.2.2
  have := h fun _ => extend (address (L := L') s) f 0
  have eq : rawOf L' (fun _ => extend (address (L := L') s) f 0) k s = y :=
    Prod.ext (funext fun u => inj.extend_apply f 0 (.inl u))
      (funext fun i => funext fun j => funext fun t => inj.extend_apply f 0 (.inr (i, j, t)))
  rwa [eq] at this
theorem residue_late (a : Fin 256) (ha : a.val ≤ 1) (f : Labels.Flow) (hf : ∀ i, f i = if i < 1176 then 255 else a) :
    Labels.residue f 0 = ((65793 * a.val : ℕ) : Fq) := by
  have v : Labels.low23 f (0 + 3 * 392) = 65793 * a.val := by
    simp only [Labels.low23, hf]; norm_num; omega
  have k : Labels.belowQ.keeps f (0 + Labels.belowQ.width * 392) := by
    show Labels.low23 f (0 + 3 * 392) < q
    rw [v, q]; omega
  have h : Labels.belowQ.Finds f 0 := ⟨392, k⟩
  have r : Labels.belowQ.refused f 0 = 392 := by
    rw [Labels.Rule.refused, dif_pos h]
    refine (Nat.find_eq_iff _).2 ⟨k, fun t ht => ?_⟩
    show ¬ Labels.low23 f (0 + 3 * t) < q
    simp only [Labels.low23, hf, if_pos (show 0 + 3 * t < 1176 by omega), if_pos (show 0 + 3 * t + 1 < 1176 by omega),
      if_pos (show 0 + 3 * t + 2 < 1176 by omega), q]
    decide
  have s : Labels.belowQ.spot f 0 0 = 0 + 3 * 392 := by
    show 0 + 3 * Labels.belowQ.refused f 0 = _
    rw [r]
  rw [Labels.residue, s, v]
/-- **Control: the condition on the samplers is needed.** For some function in place of KMAC, the reading off the fixed start of
the streams differs from the design's record at every key and name. -/
theorem not_exact : ∃ K : PairKey → Bytes × ℕ → Fin 256, ∀ k s,
    reader e e' (rawOf L' K k s) ≠ Labels.wireDesign e e' L' K k s := by
  refine ⟨fun _ x => if x.2 < 1176 then 255 else 1, fun k s h => ?_⟩
  have h1 := congrArg (fun v : Wire.Record F M L' => (v.1.attemptKey 0).1 0) h
  have a := residue_late 0 (by decide)
    (Labels.streamsOf (rawOf L' (fun _ x => if x.2 < 1176 then 255 else 1) k s).1 .tagMasks 0) fun i => by
      unfold Labels.streamsOf
      by_cases hi : i < 1176
      · rw [dif_pos ⟨by decide, hi⟩, if_pos hi]; exact if_pos hi
      · rw [dif_neg fun h => hi h.2, if_neg hi]
  have b := residue_late 1 (by decide) (fun i => if i < 1176 then 255 else 1) fun _ => rfl
  have : ((65793 * (0 : Fin 256).val : ℕ) : Fq) = ((65793 * (1 : Fin 256).val : ℕ) : Fq) := a.symm.trans (h1.trans b)
  revert this; decide
end Nunatak.Whole.Bytes.Witness.Reader
