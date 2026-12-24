import Refine.Stateless.Witness.Play
import Refine.Stateless.Witness.Second
import Refine.Nunatak.Witness.Whole
/-!
# Under a constant MAC, a skipped attempt signs

The rule on facts is what keeps a message to one signature. The skipper learns the rounding of nonce 0, tells both honest
evaluators under a cookie of zeros that attempt 0 has failed, and asks for step 9 of attempt 1. Under a constant MAC the crate's
evaluators start, and if attempt 1 passes with another response, step 9 gives a signature other than the message's own (Skips).
The twin: where that cookie does not hold, the crate refuses the same request (Refuses). These two tell a broken MAC from a
sound one, run by run. The premises of Skips are met on a path of the game, at ρ = 0 and the zero key, with pieces that exist by
counting and are not constructed (Won). That path has a chance above 0 and far below one guess of a cookie. It draws the keys of
cookies as zero, so the cookie would also pass under a MAC with zeros under the zero key alone; Won states the constant MAC only. The message's own signature is the model's: no run shows that the crate's
verifier takes it. Under a constant MAC the term for a forged cookie is at least the chance that ExpandA ends (Loud), which
has no figure: single values of ρ are shown, each of the chance of one guess. At ρ = 0 and the zero key, all premises of the honest run hold together (Whole).
-/
noncomputable section
namespace Refine.Stateless.Witness
open Aeneas Aeneas.Std Result Common Rust _root_.Stateless _root_.Stateless.Sessions Code Classical Function Finset
open _root_.Nunatak (cOf ctOf)
open Refine.Nunatak (H sigBytes Accepts)
open nunatak_stateless

/-- The request Start for attempt 1 of nonce 0, with the fact f and a cookie of zeros on the failure of attempt 0. -/
def laterBytes (msg f : Bytes) : Bytes :=
  let s := [1, 0, 0, 1, 2] ++ (le 4 msg.length ++ (msg ++ (le 4 1 ++ (le 4 0 ++ le 4 1))))
  List.replicate 32 0 ++ 0 :: (le 4 s.length ++ (s ++ (le 4 2 ++ (f ++ ((Told.low 0 0).bytes ++ 0 :: List.replicate 32 0)))))
def skipTo (msg : Bytes) (y : Said (List (Vec 5 (ZMod 8)) × List Bytes)) : Move :=
  .attempts (slice (laterBytes msg (cookieIn (reportsIn y)[0]!))) (slice (laterBytes msg (cookieIn (reportsIn y)[1]!))) 0
def signatureIn : Said (List Bytes × Option Bytes) → Bytes | some (.ok (_, some σ)) => σ | _ => []
def skipper (msg : Bytes) : Prog Move Move.Reply Output :=
  .ask (.nonces (slice (startBytes false msg []))) fun y => .ask (skipTo msg y) fun _ => .ask (.step9 0 unnamed unnamed) fun m =>
    .ret ⟨slice msg, slice (signatureIn m)⟩
/-- The skipper on the empty message, which names zero keys and the pieces F. -/
def skipping (F : Sessions.Pieces) : Adversary Output := ⟨Unit, fun _ => .pure (⟨0, F, 0⟩, 0, ()), fun _ _ => skipper [0, 0]⟩
/-- Each call returned, and the verifier accepts, on an approved message, another signature than that of its μ. -/
def Second (J : Party) (D : Dealt) (o : Output) (st : State) : Prop := st.broke = false ∧ o.message ∈ st.approved ∧
  (∀ pk : Slice U8, bytes pk.val = (PK.of D.K.a D.K.t).encode →
    mldsa.verify.verify_internal .MlDsa65 pk o.formatted o.sig = ok true) ∧
  ¬ IsSignature H D.K.a.2 D.s J D.F (muOf H (.of D.K.a D.K.t) o.message) o.signature

/-- **A skipped attempt gives a signature other than that of μ**, if attempt 1 passes under a challenge of 49 coefficients, with
another signature than that of μ. -/
def Skips : Prop := Words64 → ∀ (C : Outside) M J (D : Live) (msg : Bytes), Fair M D → M.mac = (fun _ _ _ _ => 0) → J ≠ 1 → J ≠ 2 →
  msg.length ≤ 2 ^ 16 → let mu := muOf H (.of D.K.a D.K.t) msg; let v := trueView H D.K.a.2 D.s D.F mu (0, 1)
  Passes (image D.K.a.2 D.s) (cOf H mu v.1) v → #{k | cOf H mu v.1 k ≠ 0} = 49 →
  (∀ σ ∈ (settle H D.K.a.2 D.s J (D.F (label mu) 0).1 ((D.F (label mu) 0).2 1) mu).2, ¬ IsSignature H D.K.a.2 D.s J D.F mu σ) →
  ∃ o st, (skipper msg).serve (@host J (C.X (oracles M D.F D.κ)) (some D)) ⟨[], ∅, false⟩ = pure (o, st) ∧ Second J D.toDealt o st
/-- Under a constant MAC the skipper, with some pieces F, gets such a signature in the game with a chance above 0. -/
def Won : Prop := Words64 → ∃ F, ∀ (C : Outside) (M : Names) J, M.Ok → M.mac = (fun _ _ _ _ => 0) → J ≠ 1 → J ≠ 2 →
  0 < world.Pr ((fun r => Second J r.1 r.2.1 r.2.2) <$> run J C M (skipping F))
/-- **Control.** Under a constant MAC the skipper's term for a forged cookie is at least the chance that ExpandA ends. -/
def Loud : Prop := ∀ F (M : Names) J, M.mac = (fun _ _ _ _ => 0) → J ≠ 1 → J ≠ 2 →
  world.Pr (Expands <$> sample (unif Rho)) ≤ forgery J M (skipping F)
/-- **The twin.** If the cookie of E₁ on that fact is not zero, the crate refuses the skipper's session. -/
def Refuses : Prop := Words64 → ∀ (C : Outside) M J (D : Live) (msg : Bytes), Fair M D → J ≠ 1 → J ≠ 2 → msg.length ≤ 2 ^ 16 →
  D.K.Z.cookieOf (muOf H (.of D.K.a D.K.t) msg) 1 (.low 0 0) ≠ List.replicate 32 0 →
  let host := @host J (C.X (oracles M D.F D.κ)) (some D)
  ∃ y st st', host (.nonces (slice (startBytes false msg []))) ⟨[], ∅, false⟩ = pure (y, st) ∧
    host (skipTo msg y) st = pure (some (.error .Fact), st') ∧ st'.passed = []
/-- All premises of Signs on the dealt values and the challenge hold together on the empty message, for each MAC. -/
def Whole : Prop := ∀ mac, ∃ M D, M.mac = mac ∧ Fair M D ∧ let mu := muOf H (.of D.K.a D.K.t) [0, 0]
  Sessions.Signs H D.K.a.2 D.s D.F mu (0, 0) ∧ #{k | cOf H mu (trueView H D.K.a.2 D.s D.F mu (0, 0)).1 k ≠ 0} = 49

/-! ## The request -/

def later (msg : Bytes) : Listing := ⟨true, 0, 0, 1, 2, msg, [(0, 1)]⟩
abbrev offers (g : Vec 5 (ZMod 8)) (c : Bytes) : List Offered := [⟨.rounding 0 g, .inl c⟩, ⟨.low 0 0, .inl (List.replicate 32 0)⟩]
theorem later_valid (msg : Bytes) : (later msg).Valid := by
  simp [Listing.Valid, later]
  intro ν; exact (List.length_filter_le _ _).trans (by simp)
theorem started_later {msg : Bytes} (h : msg.length ≤ 2 ^ 16) (g : Vec 5 (ZMod 8)) {c : Bytes} (hc : c.length = 32) :
    started true (slice (laterBytes msg ((Told.rounding 0 g).bytes ++ 0 :: c))) = some (later msg, offers g c) := by
  have one (y) : readOffered.run ((Told.rounding 0 g).bytes ++ 0 :: c ++ y) = some (⟨.rounding 0 g, .inl c⟩, y) := by
    have told : readTold.run ((Told.rounding 0 g).bytes ++ 0 :: (c ++ y)) = some (.rounding 0 g, 0 :: (c ++ y)) := by
      rw [readTold, Told.bytes, List.cons_append, List.append_assoc, run_ok (byte_run _ _), run_ok (word_run (by norm_num) _)]
      refine (map_run _ (take_run _ _ (by rw [bitPack_length]))).trans ?_
      congr 3; funext i
      have := Nunatak.bitsAt_pack (b := 3) [] [] (fun i => (g i).val) 0 rfl (fun i => ZMod.val_lt _) (by norm_num) i
      simp only [List.nil_append, List.append_nil] at this
      rw [this, ZMod.natCast_zmod_val]
    rw [List.append_assoc, List.cons_append, readOffered, run_ok told, run_ok (byte_run _ _)]
    exact map_run _ (take_run c y hc)
  have two : readOffered.run ((Told.low 0 0).bytes ++ 0 :: List.replicate 32 0) =
      some (⟨.low 0 0, .inl (List.replicate 32 0)⟩, []) := by
    have told (y) : readTold.run ((Told.low 0 0).bytes ++ y) = some (.low 0 0, y) := by
      rw [readTold, Told.bytes, List.cons_append, List.append_assoc, run_ok (byte_run _ _), run_ok (word_run (by norm_num) _)]
      exact map_run _ (word_run (by norm_num) _)
    rw [readOffered, run_ok (told _), run_ok (byte_run _ _)]
    exact map_run _ (by simpa using take_run (List.replicate 32 0) [] (by simp))
  have session (y) : let s := [1, 0, 0, 1, 2] ++ (le 4 msg.length ++ (msg ++ (le 4 1 ++ (le 4 0 ++ le 4 1))))
      readSession.run (le 4 s.length ++ (s ++ y)) = some (later msg, y) := by
    intro s
    have l : s.length = msg.length + 21 := by simp [s]; omega
    have e : readListing.run s = some (later msg, []) := by
      have item : (do pure (← word, ← word) : Reader (ℕ × ℕ)).run (le 4 0 ++ le 4 1) = some ((0, 1), []) := by
        rw [run_ok (word_run (by norm_num) _), ← List.append_nil (le 4 1), run_ok (word_run (by norm_num) _)]; rfl
      rw [readListing, show s = 1 :: 0 :: 0 :: 1 :: 2 :: (le 4 msg.length ++ (msg ++ (le 4 1 ++ (le 4 0 ++ le 4 1)))) from rfl,
        run_ok (byte_run _ _), if_neg (by decide), run_ok (byte_run _ _), run_ok (byte_run _ _), run_ok (byte_run _ _),
        run_ok (byte_run _ _), run_ok (string_run _ _ h (by omega)), run_ok (times_one (by norm_num) item)]
      rfl
    rw [readSession, run_ok (string_run _ _ (by omega) (by omega)), whole, e]; rfl
  have both : (times 5120 readOffered).run (le 4 2 ++ ((Told.rounding 0 g).bytes ++ 0 :: c ++
      ((Told.low 0 0).bytes ++ 0 :: List.replicate 32 0))) = some (offers g c, []) := by
    rw [times, run_ok (word_run (by norm_num) _), if_neg (by omega), show List.range 2 = [0, 1] from rfl, List.mapM_cons,
      run_ok (one _), List.mapM_cons]
    exact (run_ok ((run_ok two).trans rfl)).trans rfl
  have e : readAsked (laterBytes msg ((Told.rounding 0 g).bytes ++ 0 :: c)) = some (.start (later msg) (offers g c)) := by
    rw [readAsked, whole, laterBytes, run_ok (take_run _ _ List.length_replicate), run_ok (byte_run _ _)]
    show Option.bind ((readSession >>= _).run _) _ = _
    rw [run_ok (session _), run_ok both]; rfl
  rw [started, slice_val (by simp [laterBytes, Told.bytes, bitPack_length, hc]; omega), e]; exact if_pos rfl
theorem later_needed {Z : Seals} (hm : Z.mac = fun _ _ _ _ => 0) (mu msg : Bytes) (e : ℕ) (g : Vec 5 (ZMod 8)) :
    (∀ y ∈ offers g (Z.cookieOf mu e (.rounding 0 g)), Z.Holds mu (later msg) e y) ∧
    Z.needed mu (later msg) e (offers g (Z.cookieOf mu e (.rounding 0 g))) = .ok [g] := by
  have c : List.replicate 32 0 = Z.cookieOf mu e (.low 0 0) := by rw [Seals.cookieOf, hm]; rfl
  have all : ∀ y ∈ offers g (Z.cookieOf mu e (.rounding 0 g)), Z.Holds mu (later msg) e y := by
    intro y hy
    rcases List.mem_pair.1 hy with rfl | rfl
    exacts [rfl, c]
  refine ⟨all, ?_⟩
  rw [Seals.needed, if_pos ⟨all, by simp [Seals.rounding, later, Listing.nonces, Listing.least],
    by simp [later, Listing.nonces]⟩]
  simp [Seals.rounding, later, Listing.nonces]

section Relay
variable {a : Rho × Mat} {s : Pair} {J : Party} {n : Named} {Z : Seals} {key : Party → KeyPiece} {F : Sessions.Pieces}
  {κ : Party → Party → TagKey} {N : Notes} {b : Book} {x : Listing} {e : Party} {l : List Offered}
theorem relay_started {rq₁ rq₂ l₁ l₂} (s₁ : started true rq₁ = some (x, l₁)) (s₂ : started true rq₂ = some (x, l₂)) (v : x.Valid)
    (e₁ : x.model.E₁ ≠ J) (e₂ : x.model.E₂ ≠ J) (err : Errors) :
    semB a s J key F κ (answer a (image a.2 s) J n Z (.attempts rq₁ rq₂ err)) N b =
    semB a s J key F κ (takes a (image a.2 s) J Z x x.model.E₁ l₁ >>= fun _ => takes a (image a.2 s) J Z x x.model.E₂ l₂ >>=
      fun _ => need none (ask (.attempts x.model)) >>= fun shown =>
      (modify fun N => { N with passed := N.passed ++ [⟨x, err, fun i => ((shown i).getD 0).1⟩] } : Run PUnit) >>=
      fun _ => pure (x.listed.map fun i => (shown i).getD 0)) N b := by
  simp only [answer, s₁, s₂, v, e₁, e₂, semB, sem_bind, sem_need, sem_pure, pure_bind, not_true, if_false, ne_eq,
    not_false_eq_true, if_true]
theorem takes_quiet (f : ¬ Code.Forges J Z N (muAt a (image a.2 s) x) x e l) :
    semB a s J key F κ (takes a (image a.2 s) J Z x e l) N b =
      pure (((ofStep (Z.needed (muAt a (image a.2 s) x) x e l)).map fun _ => (), N), b) := by
  unfold Code.Forges at f
  simp only [takes, semB, sem_bind, sem_get, pure_bind, if_neg f, sem_pure]
  cases Z.needed _ _ _ _ <;> rfl
theorem takes_loud (f : Code.Forges J Z N (muAt a (image a.2 s) x) x e l) :
    semB a s J key F κ (takes a (image a.2 s) J Z x e l) N b =
      pure (((ofStep (Z.needed (muAt a (image a.2 s) x) x e l)).map fun _ => (), { N with forged := true }), b) := by
  unfold Code.Forges at f
  simp only [takes, semB, sem_bind, sem_get, pure_bind, if_pos f, sem_set]
  cases Z.needed _ _ _ _ <;> rfl
end Relay

open Honest in
/-- If the first listed attempt of nonce 0 passes, the model's step 9 gives its signature, which passes the stock checks. -/
theorem nine_first {C : Ctx} (hs : Gyre.Online.Short C.s) {i : Index} (hl : C.S.Lists (0, i)) (first : ∀ x < i, ¬ C.S.Lists (0, x))
    (pass : Passes (image C.a.2 C.s) (cOf H C.mu (trueView H C.a.2 C.s C.F C.mu (0, i)).1) (trueView H C.a.2 C.s C.F C.mu (0, i))) :
    ∃ σ, m9 C (0, i) = some σ ∧ (settle H C.a.2 C.s C.J (C.F (label C.mu) 0).1 ((C.F (label C.mu) 0).2 i) C.mu).2 = some σ ∧
      σ.ct = ctOf H C.mu (C.V.w1 (0, i)) ∧
      (∀ k, σ.h k = true ↔ highBits (C.a.2.app σ.z - scale (cOf H C.mu (C.V.w1 (0, i))) (scaleUp (high C.t))) k ≠ C.V.w1 (0, i) k) ∧
      (∀ k, useHint (σ.h k) ((C.a.2.app σ.z - scale (cOf H C.mu (C.V.w1 (0, i))) (scaleUp (high C.t))) k) = C.V.w1 (0, i) k) ∧
      Accepts C.a C.t C.p.s.msg σ := by
  have hw : ∀ j, C.V.w1 j = (trueView H C.a.2 C.s C.F C.mu j).1 := fun _ => rfl
  have ht : ∀ j, C.V.total j = polys (trueView H C.a.2 C.s C.F C.mu j).2.2 (trueView H C.a.2 C.s C.F C.mu j).2.1 := fun _ => rfl
  have hu : UpTo C.S (Pass7 H C.pk C.t C.V C.S (m6 C)) (0, i) := ⟨hl, fun x hx y => absurd y (first x hx)⟩
  have hp : Pass7 H C.pk C.t C.V C.S (m6 C) (0, i) := (pass7_iff hw ht hl).2 pass.1
  have ho : Opens (m7 C) (0, i) := (Honest.opens_iff _).2 ⟨hu, hp⟩
  have h8 : m8 C (0, i) = some (claimOf C.V C.S.E₂ C.S.E₁ (0, i) respPolys, some (C.V.opens C.S.E₁ (0, i))) := by
    rw [m8, send8_eq, if_pos ⟨(upTo_opens _).2 hu, ho⟩, if_neg fun h => (Honest.fails8_iff ht ho).1 h pass.2,
      if_pos (show LowerFailed _ _ _ _ from fun x hx => absurd hx (Fin.not_lt_zero _))]
  have low : LowerFailed C.S (Pass7 H C.pk C.t C.V C.S (m6 C)) (Fails9 C.V C.S (m8 C)) 0 :=
    fun x hx => absurd hx (Fin.not_lt_zero _)
  obtain ⟨-, -, -, hint, acc⟩ := sound9_true H C.a C.s C.key C.F C.κ C.S hs (0, i) _ _ _ h8 hu hp (ok_claimOf ..) rfl low
  have e : (settle H C.a.2 C.s C.J (C.F (label C.mu) 0).1 ((C.F (label C.mu) 0).2 i) C.mu).2 =
      some (sig9 H C.a.2 C.pk C.t C.V C.S (m6 C) (0, i) (claimOf C.V C.S.E₂ C.S.E₁ (0, i) respPolys)
        (C.V.opens C.S.E₁ (0, i)).1 (C.V.opens C.S.E₁ (0, i)).2) := by
    unfold sig9 settle
    dsimp only
    rw [if_pos (by exact pass), low6_eq ht hl, seen_resp _ _ _ _ _ (fun p => resp_mem p), ht, resp_polys,
      update_eq_self C.S.E₁ (fun j => (C.V.opens j (0, i)).1), update_eq_self C.S.E₁ (fun j => (C.V.opens j (0, i)).2)]
    rfl
  have hm : muOf H C.pk C.S.msg = C.mu := rfl
  refine ⟨_, ?_, e, by simp only [sig9, Nunatak.signature, hm], fun k => ?_, hint, accepts_one.2 acc⟩
  · unfold m9 send9
    rw [h8]
    exact if_pos ⟨hu, hp, rfl, fun h => ((Honest.fails9_iff ht _).1 h).2 pass.2, low, acc⟩
  · simp only [sig9, Nunatak.signature, decide_eq_true_eq, chal, hm]

theorem ask_step {β σ : Type} (hst : (m : Move) → σ → world.Prog (m.Reply × σ)) (m : Move) (k : m.Reply → Prog Move Move.Reply β)
    {u y u'} (e : hst m u = pure (y, u')) : (Prog.ask m k).serve hst u = (k y).serve hst u' := by
  show (hst m u).bind _ = _
  rw [e]; rfl
theorem skipTo_eq (Z : Seals) (mu msg : Bytes) (g x) : skipTo msg (some (.ok (x, [Z.report mu 1 (.rounding 0 g), Z.report mu 2 (.rounding 0 g)]))) =
    .attempts (slice (laterBytes msg ((Told.rounding 0 g).bytes ++ 0 :: Z.cookieOf mu 1 (.rounding 0 g))))
      (slice (laterBytes msg ((Told.rounding 0 g).bytes ++ 0 :: Z.cookieOf mu 2 (.rounding 0 g)))) 0 := by
  rw [← cookieIn_report, ← cookieIn_report]; rfl

theorem skips (ev : Evaluates) : Skips := by
  rintro W C M J ⟨⟨⟨a, t, key, seed, rules, U, Z, marks⟩, s, F, κ⟩, stored⟩ msg ⟨⟨hA, ht, s₁, s₂, sum⟩, ⟨hM, e₁, e₂, kd, hm⟩, ⟨e₃, e₄⟩, hk⟩
    zero h₁ h₂ h mu v pass whole other
  dsimp only at hA ht s₁ s₂ sum e₁ e₂ kd hm e₃ e₄ hk mu v pass whole other ⊢
  subst ht e₁ e₂ e₃ e₄
  letI := C.X (oracles M F κ)
  obtain ⟨RD, ev⟩ := ev W
  have ST (e) := (ev (oracles M F κ) _ e _ (C.runs _) hm (hk e)).1
  let n : Named := ⟨key, F, κ⟩
  have T : Truth s J n key F κ := ⟨fun _ _ => rfl, sum, fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩, fun _ _ _ => rfl⟩
  have I₀ : Code.Inv a s J M Z key F κ ⟨[], ∅, false⟩ ⟨[], 0, [], false⟩ ⟨∅, ∅, ∅⟩ :=
    ⟨.nil, rfl, by simp, fun _ _ _ h => absurd h List.not_mem_nil⟩
  have step := @both a s J n M Z key F κ _ hM kd T RD stored ST
  obtain ⟨N₀, b₀, r₁, f₁, p₁, m₁, m₂, -⟩ := relay_nonces (a := a) (s := s) (n := n) (Z := Z) (key := key) (F := F) (κ := κ)
    (N := ⟨[], 0, [], false⟩) (b := ⟨∅, ∅, ∅⟩) h h₁ h₂
  obtain ⟨st₁, H₁, -, k₁, I⟩ := step _ ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩ I₀ (joint_alive trivial _ (_, _) r₁) f₁
  -- The code cannot tell the false fact from a reported one, so it runs as beside notes that hold it.
  let N₁ := (N₀.told mu 1 [.low 0 0]).told mu 2 [.low 0 0]
  let b₁ : Book := { b₀ with cookies := Set.univ }
  have I₁ : Code.Inv a s J M Z key F κ st₁ N₁ b₁ :=
    (I.told (b' := b₁) ⟨rfl, rfl, Set.subset_univ _, fun _ _ => trivial⟩ (by simp [Told.Plain])).told
      ⟨rfl, rfl, subset_rfl, fun _ _ => trivial⟩ (by simp [Told.Plain])
  let g := (truthAt a s key F κ mu).g 0
  have vl := later_valid msg
  have need' (e : ℕ) := later_needed (hm.trans zero) mu msg e g
  have quiet (e : Party) (he : e = 1 ∨ e = 2) :
      ¬ Code.Forges J Z N₁ (muAt a (image a.2 s) (later msg)) (later msg) e (offers g (Z.cookieOf mu e (.rounding 0 g))) := by
    rintro ⟨-, y, hy, o, ho, -, no⟩
    rcases List.mem_pair.1 hy with rfl | rfl <;> obtain rfl := List.mem_singleton.1 ho <;> refine no ?_ <;>
      rcases he with rfl | rfl
    exacts [.tail _ (.tail _ m₁), .tail _ (.tail _ m₂), .tail _ (.head _), .head _]
  have starts : Starts H (.of a (image a.2 s)) J b₁ (later msg).model := ⟨vl.distinct, fun e he x => by
    have he : e = 1 ∨ e = 2 := (Finset.mem_insert.1 he).imp_right Finset.mem_singleton.1
    exact (facts_hold (J := J) (Z := Z) I₁.made vl x he (need' e).2 (quiet e he)).1⟩
  have took (e : Party) (he : e = 1 ∨ e = 2) : semB a s J key F κ (takes a (image a.2 s) J Z (later msg) e
      (offers g (Z.cookieOf mu e (.rounding 0 g)))) N₁ b₁ = pure ((.ok (), N₁), b₁) := by
    rw [takes_quiet (quiet e he)]
    erw [(need' e).2]; rfl
  obtain ⟨w, p, b₂, r₂, ps, pe, ap⟩ : ∃ w p b₂, semB a s J key F κ (answer a (image a.2 s) J n Z (.attempts
      (slice (laterBytes msg ((Told.rounding 0 g).bytes ++ 0 :: Z.cookieOf mu 1 (.rounding 0 g))))
      (slice (laterBytes msg ((Told.rounding 0 g).bytes ++ 0 :: Z.cookieOf mu 2 (.rounding 0 g)))) 0)) N₁ b₁ =
      pure ((.ok w, { N₁ with passed := [p] }), b₂) ∧ p.s = later msg ∧ p.err = 0 ∧ msg ∈ b₂.approved := by
    rw [relay_started (started_later h g (by simp [Seals.cookieOf])) (started_later h g (by simp [Seals.cookieOf])) vl
      h₁.symm h₂.symm, semB]
    erw [sem_bind_ok _ _ _ (took 1 (.inl rfl)), sem_bind_ok _ _ _ (took 2 (.inr rfl))]
    rw [sem_bind, sem_need, sem_bookHost_ask, respond, if_pos starts]
    simp only [pure_bind, sem_bind, sem_modify, sem_pure, show N₁.passed = [] from p₁, List.nil_append]
    refine ⟨_, _, _, by rfl, ?_⟩
    exact ⟨rfl, rfl, Set.mem_insert _ _⟩
  obtain ⟨st₂, H₂, -, k₂, I₂⟩ := step _ k₁ I₁ (joint_alive trivial _ (_, _) r₂) f₁
  obtain ⟨hk₂, G₂⟩ : ({ N₁ with passed := [p] } : Notes).passed[0]? = some p ∧ Good a s key F κ p { N₁ with passed := [p] } b₂ := by
    rcases I₂.entry 0 with ⟨-, x⟩ | ⟨_, q, -, x, y⟩
    · cases x
    · cases x; exact ⟨rfl, y.2.1⟩
  let X : Ctx := ⟨a, s, J, n, key, F, κ, p⟩
  have x₁ : X.S.E₁ ≠ J := by show p.s.model.E₁ ≠ J; rw [ps]; exact h₁.symm
  have x₂ : X.S.E₂ ≠ J := by show p.s.model.E₂ ≠ J; rw [ps]; exact h₂.symm
  obtain ⟨f₇, o, y₇, ho⟩ := seven_ok (C := X) T G₂ x₁ x₂ fun _ => pe
  obtain ⟨f₈, y₈⟩ := eight_ok (C := X) T G₂ x₁ x₂ fun _ => pe
  obtain ⟨f₉, y₉⟩ := nine_ok (C := X) T G₂ x₁ x₂ (fun _ => pe) ⟨s₁, s₂⟩ ho
  have z₆ (x) : heard a s J key F κ p x = X.L₂.step6 := if_neg x₂
  have z₇ (x) : heard7 a s J key F κ p x = some (bytes7 a X.t J n p (m7 X)) := by
    rw [heard7, if_neg x₁, z₆, show (settingAt a s J key F κ p p.s.model.E₁).step7 _ = _ from y₇]
  obtain ⟨b₆, r₆, -, g₆, -⟩ := answer_step9 (Z := Z) T hk₂ G₂ x₁ unnamed unnamed
  rw [z₆, show (settingAt a s J key F κ p p.s.model.E₁).step7 _ = _ from y₇, if_neg x₂, z₇, Option.bind_some,
    show (settingAt a s J key F κ p p.s.model.E₂).step8 _ = _ from y₈] at r₆
  dsimp only [Except.toOption, Option.map_some] at r₆
  rw [show (settingAt a s J key F κ p p.s.model.E₁).step9 _ _ = _ from y₉] at r₆
  obtain ⟨st₆, H₆, -, k₆, I₆⟩ := step _ k₂ I₂ (joint_alive trivial _ (_, _) r₆) f₁
  have em : X.mu = mu := by show muAt a _ p.s = mu; rw [ps]; rfl
  have eg : X.p.s.msg = msg := by show p.s.msg = msg; rw [ps]; rfl
  have lists (i) : X.S.Lists i ↔ i = (0, 1) := (lists_iff G₂.valid.1).trans (by rw [ps]; exact List.mem_singleton)
  obtain ⟨σ, e₉, sig, ct, hh, back, acc⟩ := nine_first (C := X) (i := 1) ⟨s₁, s₂⟩ ((lists _).2 rfl)
    (fun x hx y => hx.ne (congrArg Prod.snd ((lists _).1 y))) (em ▸ pass)
  have ew : X.V.w1 (0, 1) = (trueView H a.2 s F mu (0, 1)).1 := em ▸ rfl
  rw [em, ew] at ct hh back
  rw [em] at sig
  have out : (X.items.findSome? (m9 X)).map sigBytes = some (sigBytes σ) := by
    rw [show X.items = [(0, 1)] by show p.s.listed = _; rw [ps]; rfl, List.findSome?_cons, e₉]; rfl
  have em' : bytes (slice msg).val = msg := slice_val (by omega)
  have es : bytes (slice (sigBytes σ)).val = sigBytes σ := slice_val (by
    obtain ⟨⟨z, -⟩, wt⟩ := (Nunatak.accepts_iff ..).1 acc
    exact (Fips204.Derived.decode_of_valid (s := σ) ⟨by rw [ct]; exact Nunatak.take_length _, z, wt⟩).1.trans_le (by norm_num))
  obtain ⟨pk₀, hp₀⟩ := exists_slice (PK.of a (image a.2 s)).encode (by rw [PK.length_encode]; norm_num)
  have ver {pk : Slice U8} (ep : bytes pk.val = (PK.of a (image a.2 s)).encode) :=
    verified hA (expands_of_key (hk 0).key.1) whole ct hh back (eg ▸ acc) ep em' es
  refine ⟨⟨slice msg, slice (sigBytes σ)⟩, st₆, ?_, k₆.1, ?_, fun pk ep => (ver ep).1, ?_⟩
  · rw [skipper, ask_step _ _ _ H₁]
    erw [skipTo_eq]
    refine (ask_step _ _ _ H₂).trans ((ask_step _ _ _ H₆).trans ?_)
    show (pure (Output.mk _ (slice (signatureIn (some (.ok (_, (X.items.findSome? (m9 X)).map sigBytes))))), st₆) : world.Prog _) = _
    rw [out]; rfl
  · rw [Output.message, em', I₆.approved, g₆]; exact ap
  · rw [Output.message, em', (ver hp₀).2]; exact other σ sig

theorem refuses (ev : Evaluates) : Refuses := by
  rintro W C M J ⟨⟨⟨a, t, key, seed, rules, U, Z, marks⟩, s, F, κ⟩, stored⟩ msg ⟨⟨hA, ht, s₁, s₂, sum⟩, ⟨hM, e₁, e₂, kd, hm⟩, ⟨e₃, e₄⟩, hk⟩
    h₁ h₂ h ne
  dsimp only at hA ht s₁ s₂ sum e₁ e₂ kd hm e₃ e₄ hk ne ⊢
  subst ht e₁ e₂ e₃ e₄
  letI := C.X (oracles M F κ)
  obtain ⟨RD, ev⟩ := ev W
  have ST (e) := (ev (oracles M F κ) _ e _ (C.runs _) hm (hk e)).1
  let n : Named := ⟨key, F, κ⟩
  let mu := muOf H (.of a (image a.2 s)) msg
  have T : Truth s J n key F κ := ⟨fun _ _ => rfl, sum, fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩, fun _ _ _ => rfl⟩
  have I₀ : Code.Inv a s J M Z key F κ ⟨[], ∅, false⟩ ⟨[], 0, [], false⟩ ⟨∅, ∅, ∅⟩ :=
    ⟨.nil, rfl, by simp, fun _ _ _ h => absurd h List.not_mem_nil⟩
  have step := @both a s J n M Z key F κ _ hM kd T RD stored ST
  obtain ⟨N₁, b₁, r₁, f₁, p₁, -⟩ := relay_nonces (a := a) (s := s) (n := n) (Z := Z) (key := key) (F := F) (κ := κ)
    (N := ⟨[], 0, [], false⟩) (b := ⟨∅, ∅, ∅⟩) h h₁ h₂
  obtain ⟨st₁, H₁, -, k₁, I₁⟩ := step _ ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩ I₀ (joint_alive trivial _ (_, _) r₁) f₁
  let g := (truthAt a s key F κ mu).g 0
  have fails : ¬ ∀ y ∈ offers g (Z.cookieOf mu 1 (.rounding 0 g)), Z.Holds mu (later msg) 1 y :=
    fun x => ne (x _ (.tail _ (.head _))).symm
  have r₂ : semB a s J key F κ (answer a (image a.2 s) J n Z (.attempts
      (slice (laterBytes msg ((Told.rounding 0 g).bytes ++ 0 :: Z.cookieOf mu 1 (.rounding 0 g))))
      (slice (laterBytes msg ((Told.rounding 0 g).bytes ++ 0 :: Z.cookieOf mu 2 (.rounding 0 g)))) 0)) N₁ b₁ =
      pure ((.error (some .Fact), N₁), b₁) := by
    rw [relay_started (started_later h g (by simp [Seals.cookieOf])) (started_later h g (by simp [Seals.cookieOf]))
      (later_valid msg) h₁.symm h₂.symm, semB]
    have x := takes_quiet (key := key) (F := F) (κ := κ) (b := b₁) (show ¬ Code.Forges J Z N₁ (muAt a (image a.2 s) (later msg))
      (later msg) 1 (offers g (Z.cookieOf mu 1 (.rounding 0 g))) from fun x => fails x.1)
    rw [Seals.needed, if_neg fun x => fails x.1] at x
    exact sem_bind_error _ _ _ x
  obtain ⟨st₂, H₂, -, -, I₂⟩ := step _ k₁ I₁ (joint_alive trivial _ (_, _) r₂) f₁
  replace H₂ : host J (some ⟨dealtAt a s M Z key F κ, stored⟩) (.attempts
      (slice (laterBytes msg ((Told.rounding 0 g).bytes ++ 0 :: Z.cookieOf mu 1 (.rounding 0 g))))
      (slice (laterBytes msg ((Told.rounding 0 g).bytes ++ 0 :: Z.cookieOf mu 2 (.rounding 0 g)))) 0) st₁ =
      pure (some (.error .Fact), st₂) := H₂
  rw [← cookieIn_report, ← cookieIn_report] at H₂
  exact ⟨_, _, _, H₁, H₂, List.length_eq_zero_iff.1 (I₂.passed.length_eq.trans (congrArg List.length p₁))⟩

/-! ## At ρ = 0 and the zero key -/

open Honest in
theorem whole_at (d) (i : Index) (hi : i ≠ 0) (A : Mat) {mu} (e : mu = muOf H (.of (0, A) (image A 0)) [0, 0]) :
    #{k | cOf H mu (trueView H A 0 (twice d) mu (0, i)).1 k ≠ 0} = 49 := by
  have w : (trueView H A 0 (twice d) mu (0, i)).1 = 0 := by
    funext k
    simp only [trueView, twice, if_neg hi]
    exact (ZMod.val_eq_zero _).1 (commit_Z A k).1
  rw [w, e]
  have := Nunatak.Witness.whole_zero A
  rw [← image_zero A] at this
  unfold Nunatak.Protocol.Whole at this
  rw [show muOf H (.of (0, A) (image A 0)) [0, 0] = Nunatak.muOf (0, A) (image A 0) [0, 0] from rfl]
  convert this
theorem fair_zero {M : Names} (hM : M.Ok) (J : Party) (pair d) (F : Sessions.Pieces) (stored)
    (hs : ∀ e, HoldsKeys (dealtAt (0, expand 0) 0 M (seals M J pair d) 0 F 0).K e (stored e)) :
    Fair M ⟨dealtAt (0, expand 0) 0 M (seals M J pair d) 0 F 0, stored⟩ :=
  ⟨⟨rfl, rfl, by simp [size], by simp [size], by ext i <;> simp [modq]⟩, ⟨hM, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, hs⟩
open Honest in
theorem whole : Whole := by
  intro mac
  let M : Names := ⟨fun j => List.replicate 32 (j.castLE (by norm_num)), List.replicate 64 0, 1#u32, mac, 0⟩
  have hM : M.Ok := ⟨fun i j e => by simpa [M, Fin.ext_iff] using congrArg (·[0]!) e, by simp [M], by simp [M]⟩
  let F : Sessions.Pieces := fun _ _ => (nonceZ, fun _ _ => pieceZ)
  obtain ⟨stored, hs⟩ := (stored_iff (K := (dealtAt (0, expand 0) 0 M (seals M 0 0 0) 0 F 0).K) rfl hM.2.2 hM.2.1
    (fun _ => List.length_ofFn) (fun _ _ => List.length_ofFn) M.rules rfl rfl).2 Nunatak.Witness.seed_zero
  exact ⟨M, _, rfl, fair_zero hM 0 0 0 F stored hs,
    ⟨fun a ha => absurd ha (by simp), passes_Z _ H _ 0 ⟨by simp [size], by simp [size]⟩⟩, whole_at 0 1 (by decide) _ rfl⟩
open Honest in
/-- Under the key 0, the signature of attempt 1 is not the signature of μ, which attempt 0 gives. -/
theorem other_twice (A : Mat) {d : Vec 5 ℤ} (nz : modq d ≠ 0) (hd : ∀ i, -3 ≤ d i ∧ d i ≤ 3)
    (h : ∀ k, ∃ e : ℤ, -2793473 < e ∧ e < 2793473 ∧ 16 * A.app (modq d) k = e) (J : Party) (mu : Bytes) :
    ∀ σ ∈ (settle H A 0 J (twice d (label mu) 0).1 ((twice d (label mu) 0).2 1) mu).2, ¬ IsSignature H A 0 J (twice d) mu σ := by
  have short : Gyre.Online.Short 0 := ⟨by simp [size], by simp [size]⟩
  have resp (P : Party → AttemptPiece) (σ) (e : (settle H A 0 J nonceZ P mu).2 = some σ) : σ.z = nonceOf nonceZ P := by
    unfold settle at e
    dsimp only at e
    split at e <;> cases e
    rename_i ok
    rw [viewOf_eq] at ok
    refine (congrArg Sig.z ((facts (Gyre.Online.bounds _ short _) ok).signature_eq _)).trans ?_
    rw [Prod.fst_zero, modq_zero, scale_zero, add_zero]
  have first (ν : Index) : Sessions.Signs H A 0 (twice d) mu (ν, 0) :=
    ⟨fun a ha => absurd ha (Fin.not_lt_zero _), passes_masked hd A _ h⟩
  rintro σ e ⟨⟨ν, i⟩, sg, -, e'⟩
  obtain rfl : i = 0 := by
    by_contra x
    exact sg.1 0 (Fin.pos_iff_ne_zero.2 x) (first ν).2.1
  exact nz ((nonce_masked hd).symm.trans ((resp _ _ e').symm.trans ((resp _ _ e).trans nonce_Z)))

/-- Some draws of positive chance lead to an end that meets P. -/
def Reach {α : Type} (P : α → Prop) : world.Prog α → Prop
  | .ret a => P a
  | .draw l k => ∃ x ∈ l.support, Reach P (k x)
  | .ask x _ => x.elim
theorem Reach.pos {α : Type} {P : α → Prop} {p : world.Prog α} (h : Reach P p) : 0 < world.Pr (P <$> p) := by
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  induction p with
  | ret a =>
    show world.env.law (pure (P a)) True ≠ 0
    rw [Env.law_pure, eq_true (show P a from h)]; simp
  | draw l k ih =>
    obtain ⟨x, hx, h⟩ := h
    rw [show world.env.law (P <$> Prog.draw l k) True = _ from
      (congrArg (· True) (Env.law_sample_seq world.env l fun x => P <$> k x)).trans (PMF.bind_apply _ _ _)]
    exact fun e => mul_ne_zero hx (ih x h) (ENNReal.tsum_eq_zero.1 e x)
  | ask x => exact x.elim
theorem Reach.mono {α : Type} {P Q : α → Prop} {p : world.Prog α} (h : Reach P p) (i : ∀ a, P a → Q a) : Reach Q p := by
  induction p with
  | ret a => exact i a h
  | draw l k ih => obtain ⟨x, hx, h⟩ := h; exact ⟨x, hx, ih x h⟩
  | ask x => exact x.elim
theorem Reach.map {α β : Type} {P : β → Prop} {p : world.Prog α} (f : α → β) (h : Reach (fun a => P (f a)) p) :
    Reach P (p.bind fun a => pure (f a)) := by
  induction p with
  | ret a => exact h
  | draw l k ih => obtain ⟨x, hx, h⟩ := h; exact ⟨x, hx, ih x h⟩
  | ask x => exact x.elim
theorem mem_unif {γ : Type} [Fintype γ] [Nonempty γ] (x : γ) : x ∈ (unif γ).support := by simp
theorem zero_key : (0 : Pair) ∈ Stock.key.support := by
  have box (n : ℕ) : (0 : Vec n ℤ) ∈ (boxInt n (-4) 8).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨fun _ => 4, mem_unif _, by funext i; rfl⟩
  exact (PMF.mem_support_bind_iff _ _ _).2 ⟨0, box 5, (PMF.mem_support_bind_iff _ _ _).2 ⟨0, box 6, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩

/-- The skipper's run against the model's parties notes a forgery. -/
theorem skipper_forges {a s J n Z key F κ} (hm : Z.mac = fun _ _ _ _ => 0) (h₁ : J ≠ 1) (h₂ : J ≠ 2) {msg : Bytes}
    (h : msg.length ≤ 2 ^ 16) : ∃ r, (skipper msg).serve (joint a s J n Z key F κ True) (⟨[], 0, [], false⟩, ⟨∅, ∅, ∅⟩) = pure r ∧
      r.2.1.forged = true := by
  obtain ⟨N₁, b₁, r₁, -, -, -, -, m⟩ := relay_nonces (a := a) (s := s) (n := n) (Z := Z) (key := key) (F := F) (κ := κ)
    (N := ⟨[], 0, [], false⟩) (b := ⟨∅, ∅, ∅⟩) h h₁ h₂
  let mu := muOf H (.of a (image a.2 s)) msg
  let g := (truthAt a s key F κ mu).g 0
  have need' := later_needed hm mu msg 1 g
  have loud : Code.Forges J Z N₁ (muAt a (image a.2 s) (later msg)) (later msg) 1 (offers g (Z.cookieOf mu 1 (.rounding 0 g))) :=
    ⟨need'.1, _, .tail _ (.head _), 1, .head _, fun x => h₁ (Fin.ext x.symm), by simp [m]⟩
  obtain ⟨r, r₂, f₂⟩ : ∃ r, semB a s J key F κ (answer a (image a.2 s) J n Z (.attempts
      (slice (laterBytes msg ((Told.rounding 0 g).bytes ++ 0 :: Z.cookieOf mu 1 (.rounding 0 g))))
      (slice (laterBytes msg ((Told.rounding 0 g).bytes ++ 0 :: Z.cookieOf mu 2 (.rounding 0 g)))) 0)) N₁ b₁ = pure r ∧
      r.1.2.forged = true := by
    have x := takes_loud (key := key) (F := F) (κ := κ) (b := b₁) loud
    erw [need'.2] at x
    rw [relay_started (started_later h g (by simp [Seals.cookieOf])) (started_later h g (by simp [Seals.cookieOf]))
      (later_valid msg) h₁.symm h₂.symm, semB]
    erw [sem_bind_ok _ _ _ x]
    exact (Ret.out (.bind (ret_takes ..) fun _ => (Ret.need _ (.ask _)).bind fun _ =>
      (Ret.modify (by exact fun _ h => h)).bind fun _ => .pure _) _ _).imp fun _ y => ⟨y.1, y.2 rfl⟩
  obtain ⟨u, r₃, f₃⟩ := joint_ret (a := a) (s := s) (J := J) (n := n) (Z := Z) (key := key) (F := F) (κ := κ) True
    (.step9 0 unnamed unnamed) (r.1.2, r.2)
  refine ⟨(⟨slice msg, slice (signatureIn u.1)⟩, u.2), ?_, f₃ f₂⟩
  rw [skipper, ask_step _ _ _ (joint_alive trivial _ (_, _) r₁)]
  erw [skipTo_eq]
  exact (ask_step _ _ _ (joint_alive trivial _ (_, _) r₂)).trans (ask_step _ _ _ r₃)

set_option synthInstance.maxSize 2048 in
open Honest in
theorem won (ev : Evaluates) : Won := by
  intro W
  obtain ⟨d, nz, hd, h⟩ := short_image (expand 0)
  refine ⟨twice d, fun C M J hM zero h₁ h₂ => ?_⟩
  let own : Dig → Index → Nunatak.NoncePiece × (Index → AttemptPiece) := fun l ν =>
    ((twice d l ν).1 J, fun i => (twice d l ν).2 i J)
  have key : update (0 : Party → KeyPiece) J ((modq (0 : Pair).1, modq (0 : Pair).2) - ∑ j ∈ univ.erase J, (0 : Party → KeyPiece) j) = 0 := by
    rw [update_eq_self_iff]; ext i <;> simp [modq]
  have pieces : (fun l ν => (update (twice d l ν).1 J (own l ν).1, fun i => update ((twice d l ν).2 i) J ((own l ν).2 i)) :
      Sessions.Pieces) = twice d := by simp only [own, update_eq_self]
  have tags : update (0 : Party → Party → TagKey) J 0 = 0 := update_eq_self J _
  have reach : Reach (fun r => Second J r.1 r.2.1 r.2.2) (run J C M (skipping (twice d))) := by
    refine ⟨0, mem_unif _, 0, zero_key, _, (PMF.mem_support_pure_iff _ _).2 rfl, 0, mem_unif _, own, mem_unif _, 0, mem_unif _, ?_⟩
    have ex := (stored_iff (K := (dealtAt (0, expand 0) 0 M (seals M J 0 0) 0 (twice d) 0).K) rfl hM.2.2 hM.2.1
      (fun _ => List.length_ofFn) (fun _ _ => List.length_ofFn) M.rules rfl rfl).2 Nunatak.Witness.seed_zero
    obtain ⟨o, st, e, win⟩ := skips ev W C M J _ [0, 0] (fair_zero hM J 0 0 _ _ ex.choose_spec) zero h₁ h₂ (by simp)
      (passes_Z _ H _ 0 ⟨by simp [size], by simp [size]⟩) (whole_at d 1 (by decide) _ rfl) (other_twice _ nz hd h J _)
    have tail (k F κ) (e₁ : k = 0) (e₂ : F = twice d) (e₃ : κ = 0) :
        let D := dealtAt (0, expand 0) 0 M (seals M J 0 0) k F κ
        let live : Option Live := if h : ∃ stored : Party → keys.Keys, ∀ e, HoldsKeys D.K e (stored e) then
          some ⟨D, h.choose⟩ else none
        Reach (fun r => Second J D r.1 r.2) ((skipper [0, 0]).serve (@host J (C.X (oracles M F κ)) live)
          ⟨[], ∅, decide (live.isSome ≠ decide (Expands 0))⟩) := by
      subst e₁ e₂ e₃
      intro D live
      rw [show live = some ⟨D, ex.choose⟩ from dif_pos ex, show decide ((some _ : Option Live).isSome ≠ decide (Expands 0)) = false by
        simp [show Expands 0 from Nunatak.Witness.seed_zero], e]
      exact win
    exact (tail _ _ _ key pieces tags).map _
  exact reach.pos

/-- All draws lead to an end that meets P. -/
def Always {α : Type} (P : α → Prop) : world.Prog α → Prop
  | .ret a => P a
  | .draw l k => ∀ x ∈ l.support, Always P (k x)
  | .ask x _ => x.elim
theorem Always.one {α : Type} {P : α → Prop} {p : world.Prog α} (h : Always P p) : 1 ≤ world.env.law (P <$> p) True := by
  induction p with
  | ret a =>
    show 1 ≤ world.env.law (pure (P a)) True
    rw [Env.law_pure, eq_true (show P a from h)]; simp
  | draw l k ih =>
    rw [show world.env.law (P <$> Prog.draw l k) True = _ from law_seq l fun x => P <$> k x]
    exact (mean_const l 1).ge.trans (mean_mono _ fun x hx => ih x (h x hx))
  | ask x => exact x.elim
set_option synthInstance.maxSize 2048 in
theorem loud : Loud := by
  intro F M J zero h₁ h₂
  rw [forgery, chance_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [fullRun, matrix_eq, bind_map_left, _root_.map_bind, law_seq, ← bind_pure_comp, law_seq]
  refine mean_mono _ fun rho _ => ?_
  by_cases ex : Expands rho
  swap
  · rw [Env.law_pure, eq_false ex]; simp
  refine (PMF.coe_le_one _ _).trans (Always.one ?_)
  intro s _ y hy
  obtain ⟨_, h1, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 h1
  obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  intro own _ k _
  show Always _ (_ <$> Prog.serve _ _ _)
  dsimp only [Code.through, skipping]
  simp only [eq_true ex]
  rw [serve_serve_pair]
  obtain ⟨r, e, f⟩ := skipper_forges (a := (rho, expand rho)) (s := s) (n := ⟨0, F, 0⟩) (Z := seals M J 0 d)
    (key := update (0 : Party → KeyPiece) J ((modq s.1, modq s.2) - ∑ j ∈ univ.erase J, (0 : Party → KeyPiece) j))
    (F := fun l ν => (update (F l ν).1 J (own l ν).1, fun i => update ((F l ν).2 i) J ((own l ν).2 i)))
    (κ := update (0 : Party → Party → TagKey) J k) zero h₁ h₂ (msg := [0, 0]) (by simp)
  erw [e]
  exact f

end Refine.Stateless.Witness
