import Refine.Stateless.Witness.Moves
import Refine.Stateless.Witness.Keys
import Fips204.Proof.Derived.Values
import Stateless.Proof.CanComplete
/-!
# Honest parties of the crate sign

A courier runs a session for nonce 0, gives each evaluator its own report back as a cookie, and runs a session for attempt 0
through steps 6 to 9. With both evaluators honest, each move is answered and no forgery is noted. If the attempt signs, step 9
gives a signature that the crate mldsa's verifier accepts, and that does not count as a win. Sessions.CanComplete says that
some pieces sign. That the challenge has its 49 coefficients is a premise on SHAKE256, which Witness/Skip meets at one key. The
control: under a constant MAC, a session for attempts starts on a rounding that nobody reported, and a forgery is noted.
-/
noncomputable section
namespace Refine.Stateless.Witness
open Aeneas Aeneas.Std Result Common Rust _root_.Stateless _root_.Stateless.Sessions Code Classical Function Finset
open _root_.Nunatak (cOf ctOf)
open Refine.Nunatak (H sigBytes Accepts)
open nunatak_stateless

/-- The reports of a reply to a session for nonces. -/
def reportsIn : Said (List (Vec 5 (ZMod 8)) × List Bytes) → List Bytes | some (.ok y) => y.2 | _ => []
/-- The session for attempt 0 with these facts for E₁ and E₂. -/
def attemptOn (msg f₁ f₂ : Bytes) : Move := .attempts (slice (startBytes true msg [f₁])) (slice (startBytes true msg [f₂])) 0
abbrev Heard := Said (List (Vec 6 (ZMod 16) × (Poly → Tag))) × Said Bytes × Said (Bytes × List Bytes) ×
  Said (Bytes × List Bytes) × Said (List Bytes × Option Bytes)
def courier (msg : Bytes) : Prog Move Move.Reply Heard :=
  .ask (.nonces (slice (startBytes false msg []))) fun y =>
    .ask (attemptOn msg (cookieIn (reportsIn y)[0]!) (cookieIn (reportsIn y)[1]!)) fun w => .ask (.step6 0) fun m₆ =>
    .ask (.step7 0 unnamed) fun m₇ => .ask (.step8 0 unnamed) fun m₈ => .ask (.step9 0 unnamed unnamed) fun m₉ =>
    .ret (w, m₆, m₇, m₈, m₉)
/-- The dealt values are those of a run of the game with a short key. -/
structure Fair (M : Names) (D : Live) : Prop where
  key : D.K.a.2 = expand D.K.a.1 ∧ D.K.t = image D.K.a.2 D.s ∧ size D.s.1 ≤ 4 ∧ size D.s.2 ≤ 4 ∧
    ∑ j, D.K.piece j = (modq D.s.1, modq D.s.2)
  names : M.Ok ∧ D.K.seed = M.seed ∧ D.K.rules = M.rules.val ∧ D.K.Z.kd = M.kd ∧ D.K.Z.mac = M.mac
  tags : (D.K.U = fun P W _ => keyTags (D.κ P W) (D.K.piece W)) ∧ D.K.M = .full M.named
  stored : ∀ e, HoldsKeys D.K e (D.stored e)
/-- A program of moves through the relay, against the model's parties. -/
def relayed {β : Type} (J : Party) (D : Dealt) (A : Prog Move Move.Reply β) : world.Prog ((β × Notes) × Book) :=
  (A.serve (relay D.K.a (image D.K.a.2 D.s) J ⟨D.K.piece, D.F, D.κ⟩ D.K.Z True) ⟨[], 0, [], false⟩).serve
    (bookHost D.K.a D.s J D.K.piece D.F D.κ) ⟨∅, ∅, ∅⟩

/-- **Honest parties sign.** -/
def Signs : Prop := Words64 → ∀ (C : Outside) M J (D : Live) (msg : Bytes), Fair M D → J ≠ 1 → J ≠ 2 → msg.length ≤ 2 ^ 16 →
  let mu := muOf H (.of D.K.a D.K.t) msg
  ∃ w m₆ m₇ m₈ m₉ st, let y : Heard := (some (.ok w), some (.ok m₆), some (.ok m₇), some (.ok m₈), some (.ok m₉))
    (courier msg).serve (@host J (C.X (oracles M D.F D.κ)) (some D)) ⟨[], ∅, false⟩ = pure (y, st) ∧
    (∃ N b, relayed J D.toDealt (courier msg) = pure ((y, N), b) ∧ N.forged = false) ∧
    (Sessions.Signs H D.K.a.2 D.s D.F mu (0, 0) →
      #{k | cOf H mu (trueView H D.K.a.2 D.s D.F mu (0, 0)).1 k ≠ 0} = 49 → ∃ σ ∈ m₉.2, ∀ pk m sig : Slice U8,
      bytes pk.val = (PK.of D.K.a D.K.t).encode → bytes m.val = msg → bytes sig.val = σ →
      mldsa.verify.verify_internal .MlDsa65 pk m sig = ok true ∧ ∀ cap, ¬ wins J D.toDealt cap ⟨m, sig⟩ st)
/-- **Control.** Under a constant MAC, both evaluators take a rounding g that nobody reported, and a forgery is noted. -/
def Forges : Prop := ∀ J (D : Dealt) (msg : Bytes) (g : Vec 5 (ZMod 8)), J ≠ 1 → J ≠ 2 → msg.length ≤ 2 ^ 16 →
  D.K.Z.mac = (fun _ _ _ _ => 0) → (∃ n, D.K.M = .full n) → let f := (Told.rounding 0 g).bytes ++ 0 :: List.replicate 32 0
  (∀ e, ∃ γ, starts D.K (once true msg) e [⟨.rounding 0 g, .inl (List.replicate 32 0)⟩] = .ok γ) ∧
  ∃ y N b, relayed J D (call (attemptOn msg f f)) = pure ((y, N), b) ∧ N.forged = true
/-- The premises of Signs on the dealt values hold together, for each MAC, and with pieces that sign. -/
def Met : Prop := ∀ mac msg, ∃ M D, M.mac = mac ∧ Fair M D ∧
  Sessions.Signs H D.K.a.2 D.s D.F (muOf H (.of D.K.a D.K.t) msg) (0, 0)

theorem met : Met := by
  intro mac msg
  obtain ⟨rho, h⟩ := seed_ends
  let z (n : ℕ) : Bytes := List.replicate n 0
  let seed (j : Party) : Bytes := List.replicate 32 (j.castLE (by norm_num))
  obtain ⟨F, hF⟩ := canComplete H (expand rho) 0 (muOf H (.of (rho, expand rho) (image (expand rho) 0)) msg)
    (by simp [size]) (by simp [size])
  let K : Keys := ⟨(rho, expand rho), image (expand rho) 0, 0, seed, 1, fun P W _ => keyTags (0 : TagKey) 0,
    ⟨mac, z 64, fun _ => z 32, fun _ _ => z 32⟩, .full 0⟩
  obtain ⟨stored, hs⟩ := (stored_iff (K := K) rfl (by simp [K, z]) (by simp [K, seed]) (by simp [K, z]) (by simp [K, z])
    1#u32 rfl rfl).2 h
  refine ⟨⟨seed, z 64, 1#u32, mac, 0⟩, ⟨⟨K, 0, F, 0⟩, stored⟩, rfl, ⟨⟨rfl, rfl, by simp [size], by simp [size], ?_⟩,
    ⟨⟨fun i j e => ?_, by simp [seed], by simp [z]⟩, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, hs⟩, hF⟩
  · ext i <;> simp [K, modq]
  · simpa [seed, Fin.ext_iff] using congrArg (·[0]!) e

/-- The crate mldsa's verifier takes a signature that passes the stock checks under a whole challenge, and reads it back. -/
theorem verified {a : Rho × Mat} {t : Vec 6 Fq} (hA : a.2 = expand a.1) (h : Expands a.1) {msg : Bytes} {σ : Sig}
    {w1 : Vec 6 (ZMod 16)} (whole : #{k | cOf H (muOf H (.of a t) msg) w1 k ≠ 0} = 49)
    (ct : σ.ct = ctOf H (muOf H (.of a t) msg) w1)
    (hh : ∀ k, σ.h k = true ↔ highBits (a.2.app σ.z - scale (cOf H (muOf H (.of a t) msg) w1) (scaleUp (high t))) k ≠ w1 k)
    (back : ∀ k, useHint (σ.h k) ((a.2.app σ.z - scale (cOf H (muOf H (.of a t) msg) w1) (scaleUp (high t))) k) = w1 k)
    (acc : Accepts a t msg σ) {pk m sig : Slice U8} (e : bytes pk.val = (PK.of a t).encode) (em : bytes m.val = msg)
    (e' : bytes sig.val = sigBytes σ) :
    mldsa.verify.verify_internal .MlDsa65 pk m sig = ok true ∧ Output.signature ⟨m, sig⟩ = σ := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 h
  have hm : muOf H (.of a t) msg = Nunatak.muOf a t msg := rfl
  rw [hm] at whole ct hh back
  have asm := Nunatak.assemble_model (msg := msg) (σ := σ) (rho_of a t ▸ hT) (by rw [hA, expand, ← Mldsa.expandA_total hT])
    (ch := Nunatak.challengeAt (Nunatak.muOf a t msg) w1) rfl (by rw [ct, Nunatak.challengeAt])
    (by rw [Nunatak.challengeAt]; dsimp only; exact hh)
  rw [if_pos (by rw [Nunatak.challengeAt]; dsimp only; exact ⟨by convert whole, back, acc⟩)] at asm
  have ver := Fips204.Main.assembleSound Fips204.ml65 (Mldsa.par_stock .MlDsa65) Fips204.real Mldsa.used _
    (Nunatak.muOf a t msg) _ _ _ _ (PK.length_encode _)
    (by rw [Nunatak.w1Encode_cells, Nunatak.real_h _ (by decide)]; exact Nunatak.challenge_ct _ _) asm
  obtain ⟨y, ey, hy⟩ := WP.spec_imp_exists (Mldsa.verifies .MlDsa65 pk pk m sig default).2.2
  constructor
  · rw [ey, hy.2]
    change Fips204.verifyInternal Fips204.ml65 _ _ _ _ _ = _
    rw [e, e', em, Fips204.verifyInternal, Nunatak.real_h _ (by norm_num), Nunatak.real_h _ (by norm_num)]
    exact ver
  · obtain ⟨⟨z, -⟩, wt⟩ := (Nunatak.accepts_iff ..).1 acc
    have d := (Fips204.Derived.decode_of_valid (s := σ) ⟨by rw [ct]; exact Nunatak.take_length _, z, wt⟩).2
    have : Fips204.sigDecode Fips204.ml65 (bytes sig.val) = _ := (congrArg _ e').trans d
    simp only [Output.signature, this, Option.getD_some, Fips204.toSig, Fips204.Derived.toVec_ofVec]
    rw [show modq (centred σ.z) = σ.z from funext fun i => ZMod.coe_valMinAbs _]

theorem forges : Forges := by
  intro J D msg g h₁ h₂ h hm hw f
  have c (mu) (e : ℕ) : List.replicate 32 0 = D.K.Z.cookieOf mu e (.rounding 0 g) := by rw [Seals.cookieOf, hm]; rfl
  refine ⟨fun e => ⟨_, by rw [starts_whole hw, if_neg (not_not.2 (once_valid ..)), if_pos (by rfl), c _ e, once_needed]; rfl⟩, ?_⟩
  obtain ⟨r, e, -⟩ := (ret_answer D.K.a (image D.K.a.2 D.s) J ⟨D.K.piece, D.F, D.κ⟩ D.K.Z (attemptOn msg f f)).out
    ⟨[], 0, [], false⟩ (⟨∅, ∅, ∅⟩ : Book)
  have forged : r.1.2.forged = true := by
    have l : (List.replicate 32 0 : Bytes).length = 32 := by simp
    have e' := (relay_attempts (a := D.K.a) (s := D.s) (J := J) (n := ⟨D.K.piece, D.F, D.κ⟩) (Z := D.K.Z) (key := D.K.piece)
      (F := D.F) (κ := D.κ) (N := ⟨[], 0, [], false⟩) (b := ⟨∅, ∅, ∅⟩) (g := g) h l l 0).symm.trans e
    have x := takes_forged (a := D.K.a) (s := D.s) (Z := D.K.Z) (key := D.K.piece) (F := D.F) (κ := D.κ) (msg := msg)
      (N := ⟨[], 0, [], false⟩) (b := ⟨∅, ∅, ∅⟩) (g := g) h₁.symm rfl
    rw [← c] at x
    rw [if_pos h₁.symm, semB, sem_bind_ok _ _ _ x] at e'
    exact (Ret.out (.bind (.ite (ret_takes ..) (.pure _)) fun _ => (Ret.need _ (.ask _)).bind fun _ =>
      (Ret.modify (by exact fun _ h => h)).bind fun _ => .pure _) _ _).elim fun r' x => pure_inj.1 (x.1.symm.trans e') ▸ x.2 rfl
  refine ⟨said r.1.1, r.1.2, r.2, ?_, forged⟩
  rw [relayed, serve_serve_pair, serve_call]
  exact congrArg _ (joint_alive trivial _ (_, _) e)

section Run
variable {a : Rho × Mat} {s : Pair} {J : Party} {n : Named} {M : Names} {Z : Seals} {key : Party → KeyPiece} {F : Sessions.Pieces}
  {κ : Party → Party → TagKey} [nunatak_stateless.Ext] (hM : M.Ok) (kd : Z.kd = M.kd) (T : Truth s J n key F κ) (RD : Reads)
  {stored : Party → keys.Keys} (ST : ∀ e, Steps (oracles M F κ) (dealtAt a s M Z key F κ).K e (stored e))
include hM kd T RD ST in
/-- A move that notes no forgery has the same reply on the code. -/
theorem both (m : Move) {st N b y N' b'} (k : Sane st) (I : Code.Inv a s J M Z key F κ st N b)
    (e : joint a s J n Z key F κ True m (N, b) = pure (y, N', b')) (nf : N'.forged = false) :
    ∃ st', host J (some ⟨dealtAt a s M Z key F κ, stored⟩) m st = pure (y, st') ∧
      joint a s J n Z key F κ True m (N, b) = pure (y, N', b') ∧ Sane st' ∧ Code.Inv a s J M Z key F κ st' N' b' := by
  obtain ⟨x, x', e₁, e₂, c⟩ := move_step (alive := True) hM kd T RD (.inr ⟨trivial, stored, rfl, ST⟩) m k I
  obtain ⟨y, e₃, k'⟩ := host_sane (J := J) (alive := True) RD (.inr ⟨trivial, stored, rfl, ST⟩) m k
  obtain rfl := pure_inj.1 (e₂.symm.trans e)
  obtain rfl := pure_inj.1 (e₁.symm.trans e₃)
  obtain ⟨c₁, c₂⟩ := c.resolve_left (by simp [nf])
  exact ⟨x.2, e₁.trans (congrArg pure (Prod.ext c₁ rfl)), e, k', c₂⟩
end Run

theorem signs (ev : Evaluates) : Signs := by
  rintro W C M J ⟨⟨⟨a, t, key, seed, rules, U, Z, marks⟩, s, F, κ⟩, stored⟩ msg
    ⟨⟨hA, ht, s₁, s₂, sum⟩, ⟨hM, e₁, e₂, kd, hm⟩, ⟨e₃, e₄⟩, hk⟩ h₁ h₂ h mu
  dsimp only at hA ht s₁ s₂ sum e₁ e₂ kd hm e₃ e₄ hk mu ⊢
  subst ht e₁ e₂ e₃ e₄
  letI := C.X (oracles M F κ)
  obtain ⟨RD, ev⟩ := ev W
  have ST (e) := (ev (oracles M F κ) _ e _ (C.runs _) hm (hk e)).1
  let n : Named := ⟨key, F, κ⟩
  have T : Truth s J n key F κ := ⟨fun _ _ => rfl, sum, fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩, fun _ _ _ => rfl⟩
  have I₀ : Code.Inv a s J M Z key F κ ⟨[], ∅, false⟩ ⟨[], 0, [], false⟩ ⟨∅, ∅, ∅⟩ :=
    ⟨.nil, rfl, by simp, fun _ _ _ h => absurd h List.not_mem_nil⟩
  have step := @both a s J n M Z key F κ _ hM kd T RD stored ST
  -- the session for nonce 0
  obtain ⟨N₁, b₁, r₁, f₁, p₁, m₁, m₂, -⟩ := relay_nonces (a := a) (s := s) (n := n) (Z := Z) (key := key) (F := F) (κ := κ)
    (N := ⟨[], 0, [], false⟩) (b := ⟨∅, ∅, ∅⟩) h h₁ h₂
  obtain ⟨st₁, H₁, J₁, k₁, I₁⟩ := step _ ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩ I₀ (joint_alive trivial _ (_, _) r₁) f₁
  -- the session for attempt 0
  let g := (truthAt a s key F κ mu).g 0
  let c (e : ℕ) := (Told.rounding 0 g).bytes ++ 0 :: Z.cookieOf mu e (.rounding 0 g)
  have v := once_valid true msg
  have hold (e : Party) (he : e = 1 ∨ e = 2) (m : (e.val, mu, Told.rounding 0 g) ∈ N₁.made) :=
    (facts_hold (J := J) (Z := Z) I₁.made v (by rcases he with rfl | rfl; exacts [h₁.symm, h₂.symm]) he
      (once_needed Z mu msg e g) (by
        rintro ⟨-, y, hy, o, ho, -, no⟩
        obtain rfl := List.mem_singleton.1 hy
        obtain rfl := List.mem_singleton.1 ho
        exact no m)).1
  have starts : Starts H (.of a (image a.2 s)) J b₁ (once true msg).model := ⟨v.distinct, fun e he _ => by
    rcases Finset.mem_insert.1 he with rfl | he
    · exact hold 1 (.inl rfl) m₁
    · obtain rfl := Finset.mem_singleton.1 he; exact hold 2 (.inr rfl) m₂⟩
  obtain ⟨w, p, b₂, r₂, ps, pe, ap⟩ : ∃ w p b₂, semB a s J key F κ (answer a (image a.2 s) J n Z (attemptOn msg (c 1) (c 2))) N₁ b₁ =
      pure ((.ok w, { N₁ with passed := [p] }), b₂) ∧ p.s = once true msg ∧ p.err = 0 ∧ msg ∈ b₂.approved := by
    rw [attemptOn, relay_attempts h (by simp [Seals.cookieOf]) (by simp [Seals.cookieOf]) 0, if_pos h₁.symm, if_pos h₂.symm,
      semB]
    erw [sem_bind_ok _ _ _ (takes_own (e := 1) m₁), sem_bind_ok _ _ _ (takes_own (e := 2) m₂)]
    rw [sem_bind, sem_need, sem_bookHost_ask, respond, if_pos starts]
    simp only [pure_bind, sem_bind, sem_modify, sem_pure, p₁, List.nil_append]
    refine ⟨_, _, _, by rfl, ?_⟩
    exact ⟨rfl, rfl, Set.mem_insert _ _⟩
  obtain ⟨st₂, H₂, J₂, k₂, I₂⟩ := step _ k₁ I₁ (joint_alive trivial _ (_, _) r₂) f₁
  -- steps 6 to 9
  have good {st N b} (I : Code.Inv a s J M Z key F κ st N b) (e : N.passed = [p]) : N.passed[0]? = some p ∧ Good a s key F κ p N b := by
    rcases I.entry 0 with ⟨-, x⟩ | ⟨_, q, -, x, y⟩ <;> rw [e] at x
    · cases x
    · cases x; exact ⟨by rw [e]; rfl, y.2.1⟩
  let X : Ctx := ⟨a, s, J, n, key, F, κ, p⟩
  have x₁ : X.S.E₁ ≠ J := by show p.s.model.E₁ ≠ J; rw [ps]; exact h₁.symm
  have x₂ : X.S.E₂ ≠ J := by show p.s.model.E₂ ≠ J; rw [ps]; exact h₂.symm
  obtain ⟨hk₂, G₂⟩ := good I₂ rfl
  obtain ⟨f₇, o, y₇, ho⟩ := seven_ok (C := X) T G₂ x₁ x₂ fun _ => pe
  obtain ⟨f₈, y₈⟩ := eight_ok (C := X) T G₂ x₁ x₂ fun _ => pe
  obtain ⟨f₉, y₉⟩ := nine_ok (C := X) T G₂ x₁ x₂ (fun _ => pe) ⟨s₁, s₂⟩ ho
  have z₆ (x) : heard a s J key F κ p x = X.L₂.step6 := if_neg x₂
  have z₇ (x) : heard7 a s J key F κ p x = some (bytes7 a X.t J n p (m7 X)) := by
    rw [heard7, if_neg x₁, z₆, show (settingAt a s J key F κ p p.s.model.E₁).step7 _ = _ from y₇]
  obtain ⟨st₃, H₃, J₃, k₃, I₃⟩ := step _ k₂ I₂ (joint_alive trivial _ (_, _) (answer_step6 (Z := Z) T hk₂ G₂ x₂)) f₁
  obtain ⟨b₄, r₄, g₄⟩ := answer_step7 (Z := Z) T hk₂ G₂ x₁ unnamed
  rw [z₆, show (settingAt a s J key F κ p p.s.model.E₁).step7 _ = _ from y₇] at r₄
  obtain ⟨st₄, H₄, J₄, k₄, I₄⟩ := step _ k₃ I₃ (joint_alive trivial _ (_, _) r₄) f₁
  obtain ⟨hk₄, G₄⟩ := good I₄ rfl
  obtain ⟨b₅, r₅, g₅⟩ := answer_step8 (Z := Z) T hk₄ G₄ x₂ unnamed
  rw [z₇] at r₅
  dsimp only at r₅
  rw [show (settingAt a s J key F κ p p.s.model.E₂).step8 _ = _ from y₈] at r₅
  obtain ⟨st₅, H₅, J₅, k₅, I₅⟩ := step _ k₄ I₄ (joint_alive trivial _ (_, _) r₅) f₁
  obtain ⟨hk₅, G₅⟩ := good I₅ rfl
  obtain ⟨b₆, r₆, -, g₆, -⟩ := answer_step9 (Z := Z) T hk₅ G₅ x₁ unnamed unnamed
  rw [z₆, show (settingAt a s J key F κ p p.s.model.E₁).step7 _ = _ from y₇, if_neg x₂, z₇, Option.bind_some,
    show (settingAt a s J key F κ p p.s.model.E₂).step8 _ = _ from y₈] at r₆
  dsimp only [Except.toOption, Option.map_some] at r₆
  rw [show (settingAt a s J key F κ p p.s.model.E₁).step9 _ _ = _ from y₉] at r₆
  obtain ⟨st₆, H₆, J₆, k₆, I₆⟩ := step _ k₅ I₅ (joint_alive trivial _ (_, _) r₆) f₁
  have ask {β σ : Type} (hst : (m : Move) → σ → world.Prog (m.Reply × σ)) (m : Move) (k : m.Reply → Prog Move Move.Reply β)
      {u y u'} (e : hst m u = pure (y, u')) : (Prog.ask m k).serve hst u = (k y).serve hst u' := by
    show (hst m u).bind _ = _
    rw [e]; rfl
  have given (e : ℕ) : cookieIn (Z.report mu e (.rounding 0 g)) = c e := cookieIn_report ..
  refine ⟨w, X.L₂.step6, (bytes7 a X.t J n p (m7 X), f₇.map (Z.report X.mu X.S.E₁)),
    (bytes8 a X.t J n p (m8 X), f₈.map (Z.report X.mu X.S.E₂)),
    (f₉.map (Z.report X.mu X.S.E₁), (X.items.findSome? (m9 X)).map sigBytes), st₆, ?_,
    ⟨((Notes.told { N₁ with passed := [p] } X.mu X.S.E₁ f₇).told X.mu X.S.E₂ f₈).told X.mu X.S.E₁ f₉, b₆, ?_, f₁⟩,
    fun sg whole => ?_⟩
  · rw [courier, ask _ _ _ H₁]
    show (Prog.ask (attemptOn msg (cookieIn (Z.report mu 1 _)) (cookieIn (Z.report mu 2 _))) _).serve _ _ = _
    rw [given, given]
    exact (ask _ _ _ H₂).trans <| (ask _ _ _ H₃).trans <| (ask _ _ _ H₄).trans <| (ask _ _ _ H₅).trans (ask _ _ _ H₆)
  · rw [relayed, serve_serve_pair, courier]
    show _ <$> (Prog.ask _ _).serve (joint a s J n Z key F κ True) _ = _
    rw [ask _ _ _ J₁]
    show _ <$> (Prog.ask (attemptOn msg (cookieIn (Z.report mu 1 _)) (cookieIn (Z.report mu 2 _))) _).serve _ _ = _
    rw [given, given]
    refine (congrArg _ (ask _ _ _ J₂)).trans ?_
    refine (congrArg _ (ask _ _ _ J₃)).trans ?_
    refine (congrArg _ (ask _ _ _ J₄)).trans ?_
    refine (congrArg _ (ask _ _ _ J₅)).trans ?_
    exact (congrArg _ (ask _ _ _ J₆)).trans rfl
  · have em : X.mu = mu := by show muAt a _ p.s = mu; rw [ps]; rfl
    have eg : X.p.s.msg = msg := by show p.s.msg = msg; rw [ps]; rfl
    obtain ⟨σ, e₉, sig, ct, hh, back, acc⟩ := nine_signs (C := X) ⟨s₁, s₂⟩
      ((lists_iff G₂.valid.1).2 (by rw [ps]; exact List.mem_singleton.2 rfl)) (em ▸ sg)
    have ew : X.V.w1 (0, 0) = (trueView H a.2 s F mu (0, 0)).1 := em ▸ rfl
    rw [em, ew] at ct hh back
    rw [em] at sig
    refine ⟨sigBytes σ, ?_, fun pk m y ep e ey => ?_⟩
    · show (X.items.findSome? (m9 X)).map sigBytes = _
      rw [show X.items = [(0, 0)] by show p.s.listed = _; rw [ps]; rfl, List.findSome?_cons, e₉]; rfl
    obtain ⟨ok, back⟩ := verified hA (expands_of_key (hk 0).key.1) whole ct hh back (eg ▸ acc) ep e ey
    refine ⟨ok, fun cap => ?_⟩
    rintro (x | ⟨-, x | x, -⟩)
    · rw [k₆.1] at x; cases x
    · exact x (by rw [Output.message, e, I₆.approved, g₆, g₅.2.1, g₄.2.1]; exact ap)
    · exact x (by rw [Output.message, e, back]; exact sig)

end Refine.Stateless.Witness
