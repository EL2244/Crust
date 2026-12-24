import Sylvanite.Proof.Impl.ReduceOmuInv
import Sylvanite.Spec.Cost.Omu
import Sylvanite.Proof.Math.Cost.DriveRule
/-! The driver, from the state `Ready` on, plays `Cost.serve` under fixed functions. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Matrix Function

namespace Sylvanite
/-- Two deterministic handlers that give the same answers while the budget `v` lasts. -/
theorem Comp.sim_det {Q Q₁ Q₂ σ τ ξ ζ α β : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
    {h : ∀ q, σ → Comp Q₁ R₁ (R q × σ)} {h' : ∀ q, τ → Comp Q₂ R₂ (R q × τ)}
    {g : ∀ q, ξ → PMF (R₁ q × ξ)} {g' : ∀ q, ζ → PMF (R₂ q × ζ)} {x : ξ} {x' : ζ} {v : Q → ℕ}
    (Φ : ℕ → σ → τ → Prop)
    (step : ∀ q m s t, Φ (v q + m) s t → ∃ r s' t', (h q s).run g x = PMF.pure ((r, s'), x) ∧
      (h' q t).run g' x' = PMF.pure ((r, t'), x') ∧ Φ m s' t')
    {p : α → Prop} {k : α × σ → Comp Q₁ R₁ β} {k' : α × τ → Comp Q₂ R₂ β}
    (fin : ∀ a m s t, p a → Φ m s t →
      ((k (a, s)).run g x).map Prod.fst = ((k' (a, t)).run g' x').map Prod.fst)
    {c : Comp Q R α} {m s t} (hc : c.Bound v m p) (hs : Φ m s t) :
    ((c.sim h s >>= k).run g x).map Prod.fst = ((c.sim h' t >>= k').run g' x').map Prod.fst := by
  induction c generalizing m s t with
  | pure a => exact fin a m s t hc hs
  | query q f ih =>
    obtain ⟨r, s', t', e1, e2, h3⟩ := step q (m - v q) s t (by rwa [Nat.add_sub_cancel' hc.1])
    simp only [Comp.sim_query, bind_assoc]
    rw [Comp.run_bind g (h q s), Comp.run_bind g' (h' q t), e1, e2, PMF.pure_bind, PMF.pure_bind]
    exact ih r (hc.2 r) h3
  | sample d f ih =>
    change (PMF.bind _ _).map _ = (PMF.bind _ _).map _
    simp only [PMF.map_bind]
    exact congrArg _ (funext fun b => ih b (hc b) hs)

namespace Impl
open Params Hash Cost Nizk Consts Seeding _root_.Sylvanite.Comp
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {e : ℕ} [NeZero e] {b₀ : ZMod P.q}
  [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C b₀))] [Fintype (Kx e b₀)]
  {c : ClientCfg P (Kx e b₀)} {kc : KeyCfg P} {wf : Ctx.WF cx C} {h : C.Fits} {f : ProofFits c kc}
  (F : Links wf h f) (cf : omu.Conf) (k : (C.full c kc).Pub) (k₀ : P.F) (k₁ : Fin P.e → P.F)
  {X : Type} {RX : X → Type} (dec : List Bytes → Option X) (enc : ∀ x, RX x → List Bytes)
  (Gx : ∀ x, RX x) (G : P.F → P.F)

/-- No step hashes more than `fuel` strings. -/
def Links.Fine : Prop := ∀ n l d r s o m w O, F.Inv k k₀ k₁ n l d r s o (ofMsg m) → Cost.Short (ofMsg m) →
  ((omuProgram cf cx).code s o m w O).asked.length ≤ Env.fuel

/-- The symbols are `G`: the challenger's answers, or those of the key `k₀`. -/
def Symbols : Prop := ∀ x, if 1 < cf.kind.val then ∃ x', dec [encF x] = some x' ∧ enc x' (Gx x') = [encF (G x)]
  else G x = P.chi (k₀ + x)

/-- The run of `go` under the functions `H`. -/
noncomputable abbrev goF (cx) (H : Fun2) (n s) (m : Msg) :=
  ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) n s false m []).run (semF Gx) H
noncomputable abbrev nextF (cx) (H : Fun2) (n) (r : omu.Phase × act.Act) :=
  ((tableEnv (omuProgram cf cx) dec enc).next (omuProgram cf cx) n r).run (semF Gx) H

variable {F cf k k₀ k₁ dec enc Gx G} (hF : F.Fine cf k k₀ k₁) (hG : Symbols cf k₀ dec enc Gx G) (H : Fun2)

include hF in
theorem go_step {n v d r s o l} (i : F.Inv k k₀ k₁ n v d r s o l) (hl : Cost.Short l)
    {p : RMsg → omu.Phase × act.Act → Prop}
    (hp : ∀ m w, ofMsg m = l → WP.spec (@omu.step (Hasher.oracle H.1) cf cx s o m w) (p m)) :
    ∃ m x, ofMsg m = l ∧ p m x ∧ ∀ j, goF cf dec enc Gx cx H (j + 1) s (o, l) = nextF cf dec enc Gx cx H j x := by
  obtain ⟨m, e1, e2⟩ := toMsg_some hl
  obtain ⟨w, e3, -⟩ := toVec_some (l := u64s []) (by simp)
  obtain ⟨x, e4, e5⟩ := WP.spec_imp_exists (hp m w e2)
  exact ⟨m, x, e2, e5, fun j => runF_go _ Gx e1 e3 (code_total fun O => i.step O m e2 w) H
    (hF _ _ _ _ _ _ _ _ _ (e2 ▸ i) (e2 ▸ hl)) e4⟩

theorem next_return (j s r) : nextF cf dec enc Gx cx H j (s, .Return r) = PMF.pure (some (s, ofMsg r), H) := by
  simp only [nextF, Env.next, run_map, runF_tick, PMF.pure_map]

include hG in
theorem next_asks {x a} (ha : Asks cf k₀ x a) (j s) :
    nextF cf dec enc Gx cx H j (s, a) = goF cf dec enc Gx cx H j s (0#u8, [encF (G x)]) := by
  obtain ⟨m, hm⟩ := ha
  have := hG x
  split_ifs at hm this
  · obtain ⟨rfl, e⟩ := hm
    obtain ⟨x', e1, e2⟩ := this
    have : ((tableEnv (omuProgram cf cx) dec enc).ask [encF x]).run (semF Gx) H =
        PMF.pure (some [encF (G x)], H) := by
      simp only [tableEnv, e1, Option.elim, run_map, Upper.call, run_ask, semF, PMF.pure_map, e2]
    simp only [nextF, Env.next, Comp.run_bind, runF_tick, PMF.pure_bind, run_andThen, e, this]
    rfl
  · obtain ⟨rfl, e⟩ := hm
    simp only [nextF, Env.next, e, this]

theorem short_encF (y : P.F) : Cost.Short [encF y] := ⟨by simp, by simp⟩

include hF hG in
theorem go_tested {n l sv last b x} (g : F.Good k k₀ k₁ n l sv)
    (h : @Tested H.1 (Hashing.oracle H.1) (F.env H.1) cf sv k₀ G last b x.1 x.2) (j) : nextF cf dec enc Gx cx H (j + 1) x =
      PMF.pure (some (.Ready { sv with right := sv.right && (b || !last) }, yes b), H) := by
  obtain ⟨ph, ac⟩ := x
  rcases h with ⟨rfl, m, rfl, rfl, e⟩ | ⟨info, input, out, x, rfl, h, hl, hj⟩
  · rw [next_return, e]; rfl
  · rw [next_asks hG H h]
    let _ := Hashing.oracle H.1
    obtain ⟨_, ⟨_, _⟩, -, ⟨r, rfl, rfl, e⟩, e'⟩ := go_step (dec := dec) (enc := enc) (Gx := Gx) hF H
      (.judging (o := 0#u8) g hl) (short_encF _) fun m w hm => step_judging cf _ m w hm hj
    rw [e', next_return, e]

open Classical in
include hF hG in
theorem go_asked {n l sv t msg sl pts tag rq p xs} (g : F.Good k k₀ k₁ n l sv) (hs : F.Sv k k₀ k₁ sv t)
    (hn : n < 2 ^ 64) (ht : t.1 tag.1.1 < 2 ^ 64)
    (hM : @Mid H.1 (Hashing.oracle H.1) (F.env H.1) msg sl pts tag rq p xs) (d : ℕ) :
    ∀ i x j, i + d = P.nMain + P.nChk → d ≤ j →
      @Asked H.1 (Hashing.oracle H.1) (F.env H.1) (Ix C c kc) cf sv k k₀ k₁ t msg sl pts tag rq p xs
        (fun j => G (xs j)) i x.1 x.2 →
      ∃ y, @Asked H.1 (Hashing.oracle H.1) (F.env H.1) (Ix C c kc) cf sv k k₀ k₁ t msg sl pts tag rq p xs
        (fun j => G (xs j)) (P.nMain + P.nChk) y.1 y.2 ∧
        nextF cf dec enc Gx cx H j x = nextF cf dec enc Gx cx H (j - d) y := by
  induction d with
  | zero => intro i x j e _ h; exact ⟨x, (show i = _ from e) ▸ h, rfl⟩
  | succ d ih =>
    rintro i ⟨ph, ac⟩ j e hj h
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hi : i < P.nMain + P.nChk := by omega
    unfold Asked at h
    obtain ⟨ans, j', rfl, e1, e2, e3⟩ := (dif_pos hi).mp h
    rw [next_asks hG H e3]
    let _ := Hashing.oracle H.1
    obtain ⟨_, x, -, h1, e'⟩ := go_step (dec := dec) (enc := enc) (Gx := Gx) hF H
      (.asking (a := fun j => G (xs j)) (o := 0#u8) hi g hn (F.mid hM) e1 e2) (short_encF _)
      fun m w hm => step_asking (E := F.env H.1) cf (hs.st _) hs.k0 hM ht _ _ hi e1 e2 _ m w hm
    obtain ⟨y, h2, h3⟩ := ih (i + 1) x j (by omega) (by omega) h1
    exact ⟨y, h2, (e' j).trans (by rw [h3, Nat.add_sub_add_right])⟩

theorem fuel_eq : Env.fuel = (2 ^ 64 - 2 + 1) + 1 := by norm_num [Env.fuel]

variable {nZ : ℕ} {zS : Sampler (Fin (kc.J + 0) → ZMod P.q)}

/-- The codec of the suite. -/
noncomputable abbrev wc (C : Consts P) (c : ClientCfg P (Kx e b₀)) (kc : KeyCfg P) : (C.full c kc).Codec :=
  C.codec (proofs C.hashes c kc) (C.clCodec c).words (C.pkCodec kc).words

theorem Links.codec (O) : @Env.codec O (Hashing.oracle O) (F.env O) = wc C c kc :=
  @Link.codec_env O (Hashing.oracle O) _ _ _ _ _ _ _ _ _ _ _ _ (F.L O)

/-- One for a blind evaluation, and more than the budget for a string of 2^31 bytes. -/
noncomputable def wServe {S : Suite} : (timed.E ⊕ Bytes) ⊕ WOQ S → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr b) => if b.length < 2 ^ 31 then 0 else 2 ^ 64
  | .inr (.eval i r) => if i.length < 2 ^ 31 ∧ r.length < 2 ^ 31 then 1 else 2 ^ 64
  | .inr (.check i x _) => if i.length < 2 ^ 31 ∧ x.length < 2 ^ 31 then 0 else 2 ^ 64

variable (F k k₀ k₁) in
/-- The machine is ready, with room for `m` more evaluations. -/
def Links.Rel (m : ℕ) (s : Option omu.Phase) (t : Cost.St (C.full c kc)) : Prop :=
  ∃ sv n, s = some (.Ready sv) ∧ n + m < 2 ^ 64 ∧ F.Sv k k₀ k₁ sv t ∧ (∀ b, t.1 b ≤ n) ∧ sv.count.ok = false

include hF hG in
theorem serve_step (q m s t) (r : F.Rel k k₀ k₁ (wServe q + m) s t) : ∃ a s' t',
    ((tableEnv (omuProgram cf cx) dec enc).serve (omuProgram cf cx) (omuCodec (S := C.full c kc) encD) q s).run
      (semF Gx) H = PMF.pure ((a, s'), H) ∧
    (handler (wc C c kc) (bridge h (proofBytes h f)) (C.parts c kc nZ zS) k q t).run
      (semF (shifted G k₁)) H = PMF.pure ((a, t'), H) ∧ F.Rel k k₀ k₁ m s' t' := by
  obtain ⟨sv, n, rfl, hn, hs, ht, hc⟩ := r
  have g : F.Good k k₀ k₁ n 0 sv := ⟨⟨t, hs, ht⟩, .inl hc⟩
  let _ := Hashing.oracle H.1
  have ans : ∀ q ph l, goF cf dec enc Gx cx H Env.fuel (.Ready sv) ((omuCodec (S := C.full c kc) encD).enc q) =
      PMF.pure (some (ph, l), H) → ((tableEnv (omuProgram cf cx) dec enc).answer (omuProgram cf cx)
        (omuCodec (S := C.full c kc) encD) q (some (.Ready sv))).run (semF Gx) H =
      PMF.pure (((omuCodec (S := C.full c kc) encD).dec q l, some ph), H) := fun q ph l e => by
    exact (run_map ..).trans ((congrArg (PMF.map _) e).trans (PMF.pure_map ..))
  rcases q with (j | b) | ⟨info, req⟩ | ⟨info, input, out⟩
  · refine ⟨(), _, t, ?_, ?_, sv, n, rfl, by simpa [wServe] using hn, hs, ht, hc⟩
    · exact (run_map ..).trans (by erw [runF_tick]; exact PMF.pure_map ..)
    · exact (run_map ..).trans (by erw [run_ask]; exact PMF.pure_map ..)
  · have l : b.length < 2 ^ 31 := by by_contra c; simp only [wServe, if_neg c] at hn; omega
    simp only [wServe, if_pos l, zero_add] at hn
    obtain ⟨_, ⟨_, _⟩, -, ⟨s, r, rfl, rfl, e1, e2⟩, e⟩ := go_step (dec := dec) (enc := enc) (Gx := Gx) hF H
      (.hash (b := b) g) ⟨by simp, by simpa using l⟩
      fun m w hm => on_hash_spec cf (extLink F.ha (F.L H.1) (F.ok _) nZ zS) (hs.st _) m w hm
    refine ⟨H.1 b, _, _, ?_, ?_, { sv with s }, n, rfl, hn, ⟨.of e2, hs.k0⟩, ht, hc⟩
    · refine (ans (.inl b) _ _ (by rw [fuel_eq]; exact (e _).trans (next_return ..))).trans ?_
      rw [e1]; congr 3; funext i
      exact (wordAt_bytes _ i).trans (by simp [-List.ofFn_succ])
    · exact (run_map ..).trans (by erw [run_ask]; exact PMF.pure_map ..)
  · have l : info.length < 2 ^ 31 ∧ req.length < 2 ^ 31 := by
      by_contra c; simp only [wServe, if_neg c] at hn; omega
    simp only [wServe, if_pos l] at hn
    have hn' : n < 2 ^ 64 := by omega
    obtain ⟨msg, x, -, h1, e⟩ := go_step (dec := dec) (enc := enc) (Gx := Gx) hF H
      (.eval (info := info) (req := req) g hn') ⟨by simp, by simpa using l⟩
      fun m w hm => step_eval cf (extLink F.ha (F.L H.1) (F.ok _) nZ zS) (F.L _).wfCl (hs.st _) hs.k0 m w hm
        ((ht _).trans_lt hn')
    obtain ⟨ph, ac⟩ := x
    rw [← F.codec H.1]
    rcases h1 with ⟨rfl, ⟨r, rfl, e1⟩, rej⟩ | ⟨sl, pts, tag, rq, hv, p, rfl, rfl, ho, hM, ha⟩
    · refine ⟨none, _, t, ?_, handler_rej (E := F.env H.1) (F.hH _) G H.2 rej, sv, n, rfl, by omega, hs, ht, hc⟩
      refine (ans (.inr (.eval info req)) _ _ (by rw [fuel_eq]; exact (e _).trans (next_return ..))).trans ?_
      rw [e1]; rfl
    · have := wf.num.small
      obtain ⟨⟨ph', ac'⟩, h2, e2⟩ := go_asked hF hG H g hs hn' ((ht _).trans_lt hn') hM _ 0 (ph, ac)
        (2 ^ 64 - 2 + 1) (zero_add _) (by omega) (ha _)
      unfold Asked at h2
      obtain ⟨s, m', r, rfl, rfl, e3, e4, e5⟩ := (dif_neg (lt_irrefl _)).mp h2
      refine ⟨_, _, _, ?_, handler_acc (E := F.env H.1) (F.hH _) G H.2 ho e4, { sv with s }, n + 1, rfl, by omega,
        ⟨.of e5, hs.k0⟩, fun b => ?_, hc⟩
      · refine (ans (.inr (.eval _ _)) _ _ (by rw [fuel_eq]; exact (e _).trans (e2.trans (next_return ..)))).trans ?_
        rw [e3]; rfl
      · dsimp only; rw [update_apply]; split_ifs
        exacts [Nat.succ_le_succ (ht _), (ht _).trans (Nat.le_succ _)]
  · have l : info.length < 2 ^ 31 ∧ input.length < 2 ^ 31 := by
      by_contra c; simp only [wServe, if_neg c] at hn; omega
    simp only [wServe, if_pos l, zero_add] at hn
    obtain ⟨msg, x, -, h1, e⟩ := go_step (dec := dec) (enc := enc) (Gx := Gx) hF H
      (.check (info := info) (input := input) (d := out) g) ⟨by simp, by simpa [length_encD out] using l⟩
      fun m w hm => step_check (E := F.env H.1) cf (F.hH _) G (hs.st _) hs.k0 m w hm
    have e1 := go_tested (dec := dec) (enc := enc) (Gx := Gx) hF hG H g h1 (2 ^ 64 - 2)
    rw [F.codec] at e1
    refine ⟨_, _, t, ?_, (run_map ..).trans (by rw [run_check]; exact PMF.pure_map ..),
      { sv with right := sv.right && (checkVal (bridge h (proofBytes h f)) (shifted G k₁) (wc C c kc) H.1 k.kid
        info input out || !false) }, n, rfl, hn, ⟨hs.st, hs.k0⟩, ht, hc⟩
    refine (ans (.inr (.check info input out)) _ _ (by rw [fuel_eq]; exact (e _).trans e1)).trans ?_
    have : ∀ b, (omuCodec (S := C.full c kc) encD).dec (.inr (.check info input out)) (yes b) = b := by
      rintro (_ | _) <;> rfl
    rw [this]; rfl

theorem feed_cons {s m ms ph l rs} (e : goF cf dec enc Gx cx H Env.fuel s m = PMF.pure (some (ph, l), H))
    (e' : ((tableEnv (omuProgram cf cx) dec enc).feed (omuProgram cf cx) ms ph).run (semF Gx) H =
      PMF.pure (some rs, H)) :
    ((tableEnv (omuProgram cf cx) dec enc).feed (omuProgram cf cx) (m :: ms) s).run (semF Gx) H =
      PMF.pure (some (l :: rs), H) := by
  rw [Env.feed, run_andThen]
  refine (congrArg (PMF.bind · _) e).trans ((PMF.pure_bind ..).trans ((run_map ..).trans ?_))
  exact (congrArg (PMF.map _) e').trans (PMF.pure_map ..)

open Classical in
include hF hG in
theorem feed_pairs {t n N info} (ht : ∀ b, t.1 b ≤ n) (b : List (Bytes × Digest))
    (hb : ∀ io ∈ b, io.1.length < 2 ^ 31) : ∀ (a : List (Bytes × Digest)) sv, F.Sv k k₀ k₁ sv t →
    bytesV sv.tag.val = info →
    (info.length < 65535 ∧ TallyRep sv.count N (a.map Prod.fst).reverse ∧ (sv.right = true ↔ ∀ io ∈ a,
        checkVal (bridge h (proofBytes h f)) (shifted G k₁) (wc C c kc) H.1 k.kid info io.1 io.2 = true)) ∨
      (sv.count.ok = false ∧
        ¬ Wins (bridge h (proofBytes h f)) (shifted G k₁) (wc C c kc) H.1 k.kid N (info, a ++ b)) →
    ∃ rs, ((tableEnv (omuProgram cf cx) dec enc).feed (omuProgram cf cx)
        (b.map (fun io => (5#u8, [io.1, encD io.2])) ++ [(6#u8, [])]) (.Ready sv)).run (semF Gx) H =
      PMF.pure (some (rs ++ [yes (decide (Wins (bridge h (proofBytes h f)) (shifted G k₁) (wc C c kc) H.1
        k.kid N (info, a ++ b)))]), H) := by
  let _ := Hashing.oracle H.1
  have good : ∀ {sv : omu.Server} {a p q}, F.Sv k k₀ k₁ sv t → bytesV sv.tag.val = info →
      (info.length < 65535 ∧ TallyRep sv.count N a ∧ p) ∨ (sv.count.ok = false ∧ q) → F.Good k k₀ k₁ n (N + 1) sv :=
    fun hs e h => ⟨⟨t, hs, ht⟩, h.symm.imp And.left fun h => ⟨by rw [← length_bytesV, e]; exact h.1,
      by have := h.2.1.left; omega, _, _, h.2.1⟩⟩
  induction b with
  | nil =>
    intro a sv hs e h
    obtain ⟨_, ⟨_, _⟩, -, ⟨r, rfl, rfl, e1⟩, e2⟩ := go_step (dec := dec) (enc := enc) (Gx := Gx) hF H
      (.done (m := []) (good hs e h)) ⟨by simp, by simp⟩ fun m w _ => step_end cf m w
    refine ⟨[], (feed_cons H (by rw [fuel_eq]; exact (e2 _).trans (next_return ..)) rfl).trans ?_⟩
    rw [e1, List.append_nil]; congr 5
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    rcases h with ⟨-, h1, h2⟩ | ⟨h1, h2⟩
    · have := wins_iff (E := F.env H.1) (β := (bridge (P := P) h (proofBytes (P := P) h f) :)) (G' := shifted G k₁) (O := H.1)
        (kid := k.kid) (info := info) h1
      rw [F.codec] at this
      refine Iff.trans ?_ this.symm
      simp only [h1.ok, Bool.true_and, Bool.and_eq_true, decide_eq_true_iff, h2]; rfl
    · simpa [h1] using h2
  | cons io b ih =>
    obtain ⟨x, d⟩ := io
    intro a sv hs e h
    have ih := ih (fun io m => hb io (.tail _ m)) (a ++ [(x, d)])
    simp only [List.append_assoc, List.singleton_append] at ih
    have sh : Cost.Short [x, encD d] := ⟨by simp, by simpa [length_encD] using hb (x, d) (.head _)⟩
    have g := good hs e h
    rcases h with ⟨h0, h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨_, ⟨ph, ac⟩, -, ⟨count, h3⟩, e2⟩ := go_step (dec := dec) (enc := enc) (Gx := Gx) hF H (.pair g) sh
        fun m w hm => step_pair (E := F.env H.1) cf (F.hH _) G (hs.st _) hs.k0 h1 m w hm
      split_ifs at h3 with hc
      · have e3 := go_tested (dec := dec) (enc := enc) (Gx := Gx) hF hG H (sv := { sv with count }) (x := (ph, ac))
          (good (p := True) (q := True) ⟨hs.st, hs.k0⟩ e (.inl ⟨h0, h3.1, trivial⟩)) h3.2 (2 ^ 64 - 2)
        rw [F.codec, e] at e3
        obtain ⟨rs, e4⟩ := ih { sv with count, right := sv.right && (checkVal (bridge h (proofBytes h f))
          (shifted G k₁) (wc C c kc) H.1 k.kid info x d || !true) } ⟨hs.st, hs.k0⟩ e
          (.inl ⟨h0, by simpa using h3.1, by simp [h2, or_imp, forall_and]⟩)
        exact ⟨_ :: rs, feed_cons H (by rw [fuel_eq]; exact (e2 _).trans e3) e4⟩
      · obtain ⟨r, rfl, rfl, -, e3⟩ := h3
        have := not_wins_enter (E := F.env H.1) (β := (bridge (P := P) h (proofBytes (P := P) h f) :)) (G' := shifted G k₁) (O := H.1)
          (kid := k.kid) (info := info) (b := b) (y := d) hc
        rw [F.codec] at this
        obtain ⟨rs, e4⟩ := ih { sv with count } ⟨hs.st, hs.k0⟩ e (.inr ⟨e3, this⟩)
        exact ⟨_ :: rs, feed_cons H (by rw [fuel_eq]; exact (e2 _).trans (next_return ..)) e4⟩
    · obtain ⟨_, ⟨ph, ac⟩, -, ⟨count, r, rfl, rfl, -, e3⟩, e2⟩ := go_step (dec := dec) (enc := enc) (Gx := Gx) hF H
        (.pair g) sh fun m w hm => step_pair_dead cf h1 m w hm
      obtain ⟨rs, e4⟩ := ih { sv with count } ⟨hs.st, hs.k0⟩ e (.inr ⟨e3, h2⟩)
      exact ⟨_ :: rs, feed_cons H (by rw [fuel_eq]; exact (e2 _).trans (next_return ..)) e4⟩

/-- All strings of the forgery are below 2^31 bytes. -/
def ShortOut {S : Suite} (fg : WForgery S) : Prop := fg.1.length < 2 ^ 31 ∧ ∀ io ∈ fg.2, io.1.length < 2 ^ 31

open Classical in
include hF hG in
theorem feed_out {m s t} (r : F.Rel k k₀ k₁ m s t) {fg : WForgery (C.full c kc)} (hfg : ShortOut fg) :
    ∃ rs, (s.elim (Pure.pure none) ((tableEnv (omuProgram cf cx) dec enc).feed (omuProgram cf cx)
        (omuOut (S := C.full c kc) encD fg))).run (semF Gx) H =
      PMF.pure (some (rs ++ [yes (decide (Wins (bridge h (proofBytes h f)) (shifted G k₁) (wc C c kc) H.1
        k.kid (t.1 fg.1 * P.nMain + 1) fg))]), H) := by
  obtain ⟨sv, n, rfl, hn, hs, ht, hc⟩ := r
  obtain ⟨info, l⟩ := fg
  let _ := Hashing.oracle H.1
  obtain ⟨_, ⟨_, _⟩, -, ⟨tag, count, r, rfl, rfl, -, e1, e2⟩, e3⟩ := go_step (dec := dec) (enc := enc) (Gx := Gx) hF H
    (.tag (info := info) (l := 0) ⟨⟨t, hs, ht⟩, .inl hc⟩ (by omega)) ⟨by simp, by simpa using hfg.1⟩
    fun m w hm => step_tag (E := F.env H.1) cf (hs.st _) m w hm ((ht _).trans_lt (by omega))
  obtain ⟨rs, e4⟩ := feed_pairs (dec := dec) (enc := enc) (Gx := Gx) (N := t.1 info * P.nMain + 1) hF hG H ht l hfg.2 []
    { sv with tag, count, right := true } ⟨hs.st, hs.k0⟩ e1 (by
      split_ifs at e2 with c
      · exact .inl ⟨c, e2, by simp⟩
      · have := not_wins_tag (E := F.env H.1) (β := (bridge (P := P) h (proofBytes (P := P) h f) :)) (G' := shifted G k₁) (O := H.1)
          (kid := k.kid) (n := t.1 info * P.nMain) (l := l) c
        rw [F.codec] at this
        exact .inr ⟨e2, this⟩)
  exact ⟨_ :: rs, feed_cons H (by rw [fuel_eq]; exact (e3 _).trans (next_return ..)) e4⟩

variable (cf cx dec enc) in
/-- What `omuMachine` does with the machine's first reply. -/
noncomputable def cont {S : Suite} (o : S.H.Out → Bytes) (A : Bytes → timed.Adv (WOQ S) WOR (Option (WForgery S)))
    (x : (omuProgram cf cx).σ × List Bytes) : Upper X RX (Option Bool) :=
  Option.map (fun r => !(r.getLastD []).isEmpty) <$> (do
    let (a, s) ← (A (x.2.headD [])).sim ((tableEnv (omuProgram cf cx) dec enc).serve
      (omuProgram cf cx) (omuCodec o)) (some x.1)
    match a, s with
    | some a, some s => (tableEnv (omuProgram cf cx) dec enc).feed (omuProgram cf cx) (omuOut o a) s
    | _, _ => Pure.pure none)

/-- Fewer than 2^64 evaluations, no string of 2^31 bytes, and an output on every path. -/
def Tame {S : Suite} (A : Bytes → timed.Adv (WOQ S) WOR (Option (WForgery S))) : Prop :=
  ∀ b, ∃ m < 2 ^ 64, (A b).Bound wServe m fun a => ∃ x, a = some x ∧ ShortOut x

include hF hG in
/-- **The serving half of the driver is `Cost.serve`.** -/
theorem serve_eq {A : Bytes → timed.Adv (WOQ (C.full c kc)) WOR (Option (WForgery (C.full c kc)))} (hA : Tame A)
    {g : Option (WForgery (C.full c kc)) → WForgery (C.full c kc)} (hg : ∀ x, g (some x) = x) {sv}
    (hs : F.Sv k k₀ k₁ sv (fun _ => 0, fun _ _ => none, [])) (hc : sv.count.ok = false) :
    (cont cx cf dec enc (S := C.full c kc) encD A (.Ready sv, [(wc C c kc).pk (k.pk, k.π)])).outF Gx H =
    Upper.outF (shifted G k₁) (some <$> Cost.serve (wc C c kc) (bridge h (proofBytes h f))
      (C.parts c kc nZ zS) (fun b => g <$> A b) k) H := by
  obtain ⟨m, hm, hA⟩ := hA ((wc C c kc).pk (k.pk, k.π))
  simp only [cont, Cost.serve, _root_.map_bind, Upper.outF, sim_map, bind_map_left]
  refine sim_det (F.Rel k k₀ k₁) (serve_step hF hG H) ?_ hA ⟨sv, 0, rfl, by omega, hs, fun _ => le_rfl, hc⟩
  rintro _ m s t ⟨a, rfl, ha⟩ r
  obtain ⟨rs, e⟩ := feed_out hF hG H r ha
  obtain ⟨sv, -, rfl, -⟩ := r
  dsimp only
  rw [hg, run_map, run_map, run_verdict]; erw [e]
  simp only [PMF.pure_map, Option.map_some, List.getLastD_concat]
  congr 1
  have : ∀ b, (!(yes b).isEmpty) = b := by rintro (_ | _) <;> rfl
  exact congrArg some (this _)

end Impl
end Sylvanite
