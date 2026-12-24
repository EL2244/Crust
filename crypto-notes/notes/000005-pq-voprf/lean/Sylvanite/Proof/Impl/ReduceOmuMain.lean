import Sylvanite.Proof.Impl.ReduceOmuFront
import Sylvanite.Proof.Impl.ReduceRouted
import Sylvanite.Proof.Math.Cost.LayerMain
import Sylvanite.Spec.Cost.Claims
/-! The machines of Spec/Cost/Omu have the laws of the reductions on strings, and bounded time. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Matrix Function ENNReal
set_option linter.unusedSectionVars false

namespace Sylvanite.Impl
open Params Cost Nizk Consts Seeding Final _root_.Sylvanite.Comp

theorem bind_onList {α β} {p : Sampler α} {n} (h : p.Reads n) (k : α → PMF β) :
    ((Sampler.words n).dist.bind fun ws => k (onList p ws)) = p.dist.bind k := by
  rw [← onList_law h, PMF.bind_map]; rfl

def tickU {X : Type} : TOp ⊕ X → Prop | .inl (.tick n) => 1 ≤ n | _ => False

theorem tableEnv_paid {X : Type} {RX : X → Type} (P dec) (enc : ∀ x, RX x → List Bytes) :
    (tableEnv P dec enc).Paid tickU := by
  refine ⟨fun _ => .ask _, .ask _, fun _ => .ask _, fun b f => Words.subst ?_ (det_tree ..),
    fun _ _ => (Words.ask _).map _, (Words.ask _).map _, (Words.ask _).map _, fun m => ?_⟩
  · rintro (n | s)
    · exact .ask _
    · dsimp only; split
      · exact (Words.ask _).bind fun _ => by split <;> exact .ask _
      · exact .ask _
  · change Words tickU ((dec m).elim _ _)
    cases dec m; exacts [.pure _, (Words.ask _).map _]

theorem words_compile {X α : Type} {RX : X → Type} {U : Upper X RX (Option α)} (h : Words tickU U) :
    Words Machines.isStep U.compile := by
  refine (Words.sim (t := tickU) ?_ ?_ h _).map _
  · rintro (q | x) s; exacts [.of_det (det_table ..), (Words.ask _).map _]
  · rintro ((n | _ | _ | _ | _ | _ | _) | x) s e
    · exact ⟨.inl (.tick n), fun _ => ((), s), e, rfl⟩
    all_goals exact e.elim

/-- If the forger's coins are paid words, so are the machine's. -/
theorem omuMachine_words {S : Suite} {X : Type} {RX : X → Type} (o dec) (enc : ∀ x, RX x → List Bytes) (cf cx x)
    {A : Forger S} (hA : ∀ pk, Words isTick (A pk)) :
    Words Machines.isStep (omuMachine o dec enc cf cx x A) := by
  have h := tableEnv_paid (omuProgram cf cx) dec enc
  have fd : ∀ ms s, Words tickU ((tableEnv (omuProgram cf cx) dec enc).feed (omuProgram cf cx) ms s) := by
    intro ms
    induction ms with
    | nil => exact fun _ => .pure _
    | cons m ms ih => exact fun _ => Env.Paid.andThen (h.go ..) fun _ => (ih _).map _
  refine words_compile (Words.map (Env.Paid.andThen (h.go ..) fun o =>
    (Words.sim (h.serve _ _) ?_ (hA _) _).bind ?_) _)
  · rintro ((n | b) | q) s e
    · exact ⟨.inl (.tick n), fun _ => ((), s), e, rfl⟩
    all_goals exact e.elim
  · rintro ⟨_ | a, _ | s⟩ <;> first | exact .pure _ | exact fd ..

variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {e : ℕ} [NeZero e] {b₀ : ZMod P.q}
  [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C b₀))] [Fintype (Kx e b₀)]
  {c : ClientCfg P (Kx e b₀)} {kc : KeyCfg P} {wf : Ctx.WF cx C} {h : C.Fits} {f : ProofFits c kc}
  (F : Links wf h f) {cf : omu.Conf}
  {X : Type} {RX : X → Type} {dec : List Bytes → Option X} {enc : ∀ x, RX x → List Bytes}
  {A : Forger (C.full c kc)}

variable (wf cf dec enc A) in
/-- From `Undone` or `Dead` on, the weights `w` add up to at most `Φ` and a verdict is returned. -/
def Back (w : TOp ⊕ X → ℕ) (Φ : ℕ) : Prop :=
  (∀ st k₀ k₁ M mat, Reduce.StartRep wf st k₀ k₁ M mat → ∀ n ≥ 2 ^ 24,
    ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) n (.Undone st) false (0#u8, []) [] >>=
      rest cx cf dec enc A).Bound w Φ (·.isSome)) ∧
  (rest cx cf dec enc A (some (.Dead, []))).Bound w Φ (·.isSome)

variable (wf cf dec enc A) in
/-- What is needed of the second half: `t` steps and `v` oracle calls. -/
structure Backs (t v : ℕ) : Prop where
  time : Back wf cf dec enc A (wU opCost) t
  fit : Back wf cf dec enc A (Sum.elim opUse fun _ => 0) 0
  plain : Back wf cf dec enc A wMark 0
  calls : Back wf cf dec enc A (Sum.elim (fun _ => 0) fun _ => 1) v
  pub : ∀ k₀ k₁ M mat, PubFine c kc wf cf k₀ k₁ M mat
  fine : ∀ k k₀ k₁, F.Fine cf k k₀ k₁

/-- The steps before the key is published. -/
def frontCost (x n N₀ N h b : ℕ) : ℕ := x + 2 * n + 2 * N₀ + 9 + 256 * (num(2 * digestWords + 8432) + N + 697 * b + 8276 * h)

variable {F} {x n g N₀ N hh b t v} (hK : KeyOk wf cf x n g) (hF : FrontOk cx cf x n N₀) (hT : TryOk cx N hh b)
  (hB : Backs wf F cf dec enc A t v)
include hK hF hT hB

theorem upper_fit : (upper cx cf dec enc A x).Fit :=
  ⟨_, by norm_num, (rates_fit.front hK hF hT hB.fit.1 hB.fit.2).cost⟩

theorem machine_runs : (omuMachine (S := C.full c kc) encD dec enc cf cx x A).Runs
    (frontCost x.length n N₀ N hh b + t) := by
  rw [omuMachine_eq]
  exact Upper.compile_runs (upper_fit hK hF hT hB) ((rates_time.front hK hF hT hB.time.1 hB.time.2).mono
    (by unfold frontCost; omega) fun _ h => h)

theorem machine_calls : (omuMachine (S := C.full c kc) encD dec enc cf cx x A).Calls v := by
  rw [omuMachine_eq]
  exact Upper.compile_calls ((rates_calls.front hK hF hT hB.calls.1 hB.calls.2).cost.mono (by omega))

theorem machine_law {l qE} (hW : ∀ pk, (omuCodec (S := C.full c kc) encD).Writes (omuOut (S := C.full c kc) encD) (A pk) l)
    (hE : ∀ pk, Model.Calls (A pk) WOQ.wE qE) (hq : qE < 2 ^ 64) (ok : ConfOk (kc := kc) cf) (Gx : ∀ x, RX x)
    (G : List Word → P.F → P.F) (hG : ∀ ws, Symbols cf (g ws).1 dec enc Gx (G ws)) :
    ((omuMachine (S := C.full c kc) encD dec enc cf cx x A).prog.eval Gx).map (fun o => decide (o = some true)) =
      (Sampler.words n).dist.bind fun ws => (midPlay (wc C c kc) (bridge h (proofBytes h f)) (partsOf C c kc cf)
        (attempt cx) (settled A) (g ws).2.1 (g ws).2.2.1 (g ws).2.2.2).eval (G ws) := by
  rw [omuMachine_eq, Upper.compile_eval Gx (upper_fit hK hF hT hB),
    out_upper F Gx hW hE ok hq hK hT hF.words.2 (fun xv w a b => (hF.key xv w a b).2) G hG hB.pub hB.fine
      (fun st k₀ k₁ M mat s n hn => (hB.plain.1 st k₀ k₁ M mat s n hn).cost) hB.plain.2.cost, PMF.map_bind]
  congr 1; funext ws
  unfold midPlay
  rw [PMF.map_comp]
  refine ((congrArg (PMF.map · _) (funext fun b => by cases b <;> rfl)).trans (PMF.map_id _)).trans
    ((Upper.ideal_eval ..).symm.trans (eval_subst_of _ _ _ (fun _ => rfl) _).symm)

omit hK hF hB in
theorem codeLaw (F : Links wf h f) : CodeLaw (bridge h (proofBytes h f)) (attempt cx) (fun ws => digestOf ws 0)
    ⟨0, by rw [show (C.full c kc).P.keyTries = 256 from wf.num.tries.2]; decide⟩ hh := by
  refine ⟨attempt_bound hT, fun ws O l => ?_⟩
  let _ := Hashing.oracle O
  obtain ⟨-, e2⟩ := vecOf_spec (ws := ws) (by omega)
  obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (Reduce.try_key_spec (F.env O) ⟨0, _⟩ rfl (vecOf ws).deref
    (by simp [Slice.length, e2, l]))
  rw [attempt_eval hT l O e]
  simp only [Trie.dval, e2, wordsV_u64s] at hr
  exact (eval_of_val ((Link.val_env (F.L O) _).symm.trans hr)).symm

omit hK hF hT hB

theorem dec_encF (wf : Ctx.WF cx C) (x : P.F) : ((Nat.ofDigits 256 ((encF x).map (·.toNat)) : ℕ) : P.F) = x := by
  have := bytesVal_of_encF (l := u8s (encF x)) wf.p_le (bytesV_u8s _)
  rw [bytesVal, u8s, List.map_map] at this
  exact (congrArg Nat.cast this).trans (ZMod.natCast_zmod_val x)

theorem confOf_kind {n} (cs : Array U64 n) (bits) {k} (col) (hk : k < 256) : (confOf cs bits k col).kind.val = k :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hk)
theorem confOf_col {n} (cs : Array U64 n) (bits k) {col} (hc : col < 2 ^ 32) : (confOf cs bits k col).col.val = col :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (hc.trans_le (Nat.pow_le_pow_right two_pos
    (by rcases System.Platform.numBits_eq with e | e <;> simp [e]))))

variable {Lk : Type} (M : Machines (C.full c kc) Lk) {nc : Usize} (cs : Array U64 nc) (bits : U32)

variable (cx) in
/-- The constants of the machines. -/
structure Named : Prop where
  o : M.o = encD
  cx : M.cx = cx
  conf : M.conf = confOf cs bits

variable (F A) in
/-- What the code must satisfy: bounds on its calls and on the numbers of coins. -/
structure OmuSized (N₀ N hh b t v : ℕ) : Prop where
  q : P.q ≤ 2 ^ 64
  coins : colBW P ≤ 2 ^ 23 ∧ colUVW P ≤ 2 ^ 23 ∧ uniKeyW P ≤ 2 ^ 23
  conf : ∀ k col, ConfOk (kc := kc) (confOf cs bits k col)
  attempt : TryOk cx N hh b
  front : ∀ {cf x n g}, KeyOk wf cf x n g → x.length ≤ 2 ^ 20 → n ≤ 2 ^ 23 → FrontOk cx cf x n N₀
  backM : ∀ k ≤ 1, ∀ i, Backs wf F (confOf cs bits k i) (X := Empty) (RX := Empty.elim) (fun _ => none)
    (fun x => x.elim) A t v
  backP : Backs wf F (confOf cs bits 2 0) (X := P.F) (RX := fun _ => P.F)
    (fun m => m.head?.map fun b => ((Nat.ofDigits 256 (b.map (·.toNat)) : ℕ) : P.F)) (fun _ y => [encF y]) A t v

variable {M cs bits} (hM : Named cx M cs bits) (hS : OmuSized F A cs bits N₀ N hh b t v)
include hM hS

theorem length_challenge {r} (hr : r ≤ P.n + P.m) (Mx : Fin r → Fin P.n → P.Rq) (y : Fin r → P.Rq) :
    (rowWords Mx ++ coeffWords y).length ≤ 2 ^ 20 := by
  have a := (coefs2_words hS.q Mx).len; have b := (coefs_words hS.q y).len
  obtain ⟨s1, s2, s3, -⟩ := wf.num.small
  have : r * P.n * P.N ≤ 32 * 16 * 1024 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) s2) s1
  have : r * P.N ≤ 32 * 1024 := Nat.mul_le_mul (by omega) s1
  simp only [length_u64s, List.length_append] at *; omega

theorem keyB (i : Fin P.m) (Mx y) : KeyOk wf (confOf cs bits 0 i) (rowWords Mx ++ coeffWords y) (colBW P)
    fun ws => let o := onList (colB i Mx y) ws; (o.1 0, Fin.tail o.1, Mx, o.2) :=
  keyOk_b wf hS.q (confOf_kind _ _ _ (by decide)) (confOf_col _ _ _ (by
    have := wf.num.small; have := i.2; omega)) (hS.coins.1.trans_lt (by decide)) Mx y

theorem keyUV (j : Fin ((P.e + 1) * P.m)) (Mx : Matrix (Fin P.n ⊕ Fin P.m) (Fin P.n) P.Rq) (y) :
    KeyOk wf (confOf cs bits 1 j) (rowWords (fun r => Mx (finSumFinEquiv.symm r)) ++
      coeffWords fun r => y (finSumFinEquiv.symm r)) (colUVW P)
      fun ws => let o := onList (colUV j Mx y) ws; (o.1 0, Fin.tail o.1, o.2.1, o.2.2) :=
  keyOk_uv wf hS.q (confOf_kind _ _ _ (by decide)) (confOf_col _ _ _ (by
    have := wf.num.small; have := j.2
    have : (P.e + 1) * P.m ≤ 2 * 16 := Nat.mul_le_mul (by omega) (by omega)
    omega)) (hS.coins.2.1.trans_lt (by decide)) Mx y

theorem keyPrf : KeyOk wf (confOf cs bits 2 0) [] (uniKeyW P)
    fun ws => let o := onList (uniKey P) ws; (0, o.1, o.2.1, o.2.2) :=
  keyOk_prf wf (confOf_kind _ _ _ (by decide)) (hS.coins.2.2.trans_lt (by decide))

/-- **Time.** -/
theorem machines_run : let t := frontCost (2 ^ 20) (2 ^ 23) N₀ N hh b + t
    (∀ i x y, (M.onB A i x y).Runs t) ∧ (∀ j x y, (M.onUV A j x y).Runs t) ∧ (M.onPrf A).Runs t ∧ (M.onPrf A).Calls v := by
  obtain ⟨o, cx', conf, _, _, _⟩ := M
  obtain ⟨rfl, rfl, rfl⟩ := hM
  have hM : Named cx' (⟨encD, cx', confOf cs bits, ‹_›, ‹_›, ‹_›⟩ : Machines (C.full c kc) Lk) cs bits := ⟨rfl, rfl, rfl⟩
  have mono : ∀ {x n}, x ≤ 2 ^ 20 → n ≤ 2 ^ 23 →
      frontCost x n N₀ N hh b + t ≤ frontCost (2 ^ 20) (2 ^ 23) N₀ N hh b + t := fun _ _ => by
    unfold frontCost; omega
  refine ⟨fun i Mx y => ?_, fun j Mx y => ?_, ?_, ?_⟩
  · exact (machine_runs (keyB hM hS i Mx y) (hS.front (keyB hM hS i Mx y) (length_challenge hM hS (by omega) ..) hS.coins.1)
      hS.attempt
      (hS.backM 0 (by decide) i)).mono (mono (length_challenge hM hS (by omega) ..) hS.coins.1) fun _ h => h
  · exact (machine_runs (keyUV hM hS j Mx y) (hS.front (keyUV hM hS j Mx y) (length_challenge hM hS le_rfl ..) hS.coins.2.1)
      hS.attempt
      (hS.backM 1 le_rfl j)).mono (mono (length_challenge hM hS le_rfl ..) hS.coins.2.1) fun _ h => h
  · exact (machine_runs (keyPrf hM hS) (hS.front (keyPrf hM hS) (Nat.zero_le _) hS.coins.2.2) hS.attempt hS.backP).mono
      (mono (Nat.zero_le _) hS.coins.2.2) fun _ h => h
  · exact machine_calls (keyPrf hM hS) (hS.front (keyPrf hM hS) (Nat.zero_le _) hS.coins.2.2) hS.attempt hS.backP

/-- **Law.** The machines have the advantages of the reductions on strings. -/
theorem machines_solve {l qE} (hW : ∀ pk, (omuCodec M.o).Writes (omuOut M.o) (A pk) l)
    (hE : ∀ pk, Model.Calls (A pk) WOQ.wE qE) (hq : qE < 2 ^ 64) :
    let B := midPlay (wc C c kc) (bridge h (proofBytes h f)) (partsOf C c kc (confOf cs bits 0 0))
      (attempt cx) (settled A)
    M.solves A = ∑ i, mlweAdv P (cbdElt P) (Fin P.n) (redB B i)
      + ∑ j, mlweAdv P (cbdElt P) (Fin P.n ⊕ Fin P.m) (redUV B j)
      + prfAdv P (redPrf B) := by
  obtain ⟨o, cx', conf, _, _, _⟩ := M
  obtain ⟨rfl, rfl, rfl⟩ := hM
  have hM : Named cx' (⟨encD, cx', confOf cs bits, ‹_›, ‹_›, ‹_›⟩ : Machines (C.full c kc) Lk) cs bits := ⟨rfl, rfl, rfl⟩
  intro B
  have sy : ∀ k ≤ 1, ∀ i k₀, Symbols (confOf cs bits k i) k₀ (X := Empty) (RX := Empty.elim) (fun _ => none)
      (fun x => x.elim) (fun e => e.elim) fun a => P.chi (k₀ + a) := fun k hk i k₀ x => by
    rw [confOf_kind _ _ _ (by omega), if_neg (by omega)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun Mx => funext fun y => ?_)
    refine (machine_law (keyB hM hS i Mx y) (hS.front (keyB hM hS i Mx y) (length_challenge hM hS (by omega) ..) hS.coins.1)
      hS.attempt
      (hS.backM 0 (by decide) i) hW hE hq (hS.conf ..) _ _ fun ws => sy 0 (by decide) _ _).trans ?_
    exact bind_onList (reads_colB i Mx y) fun o => B.key o.1 Mx o.2
  · refine Finset.sum_congr rfl fun j _ => congrArg _ (funext fun Mx => funext fun y => ?_)
    refine (machine_law (keyUV hM hS j Mx y) (hS.front (keyUV hM hS j Mx y) (length_challenge hM hS le_rfl ..) hS.coins.2.1)
      hS.attempt
      (hS.backM 1 le_rfl j) hW hE hq (hS.conf ..) _ _ fun ws => sy 1 le_rfl _ _).trans ?_
    exact bind_onList (reads_colUV j Mx y) fun o => B.key o.1 o.2.1 o.2.2
  · have : ∀ G : P.F → P.F, Comp.eval G ((fun o => decide (o = some true)) <$> (prfMachine (S := C.full c kc) encD
        (confOf cs bits 2 0) cx' A).prog) = (redPrf B).eval G := fun G => by
      refine (eval_map ..).trans <| (machine_law (keyPrf hM hS) (hS.front (keyPrf hM hS) (Nat.zero_le _) hS.coins.2.2) hS.attempt hS.backP hW hE hq (hS.conf ..) G (fun _ => G)
        fun ws x => ?_).trans ?_
      · rw [confOf_kind _ _ _ (by decide), if_pos (by decide)]
        exact ⟨x, congrArg some (dec_encF wf x), rfl⟩
      · exact bind_onList reads_uniKey fun o => (B o.1 o.2.1 o.2.2).eval G
    exact congrArg₂ adv (congrArg _ (funext fun _ => this _)) (congrArg _ (funext fun _ => this _))

end Sylvanite.Impl
