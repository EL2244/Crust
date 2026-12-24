import ExactSeeds.Statement.Keys
import ExactSeeds.Statement.Completes
import ExactSeeds.Proof.ValuesExact
import Common.Tools.Verify
import Common.Tools.Law
/-! # The games can be won, and are lost on a signed message

A forger with no bound on its work picks a signature that the verifier accepts, and wins both games with certainty. A forger that
takes its signature from an honest run loses both games, and one that picks a signature on the message of an honest run
loses the ordinary game. The game with many keys holds the game with one key, so the same holds there. -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset ExactSeeds.Proof Protocol Completes
open Common hiding law
open LowerBounds.Exact (law fixedHash)

/-! ## Programs with no calls -/

section Closed
variable {α β : Type}
theorem law_seq (p : Prog Empty (fun _ => Unit) α) (f : α → Prog Empty (fun _ => Unit) β) :
    law (p >>= f) = (law p).bind fun a => law (f a) := by
  induction p using Prog.induction_do with
  | hp a => simp only [pure_bind, law, Env.law_pure, PMF.pure_bind]
  | hs γ l k ih => simp only [law, bind_assoc, Env.law_sample_seq, PMF.bind_bind] at ih ⊢; exact congrArg _ (funext ih)
  | hc x => exact x.elim
theorem mem_seq {p : Prog Empty (fun _ => Unit) α} {f : α → Prog Empty (fun _ => Unit) β} {x : β}
    (h : x ∈ (law (p >>= f)).support) : ∃ a ∈ (law p).support, x ∈ (law (f a)).support := by
  rwa [law_seq, PMF.mem_support_bind_iff] at h
theorem mem_pure {a x : α} (h : x ∈ (law (pure a)).support) : x = a := by
  rwa [law, Env.law_pure, PMF.mem_support_pure_iff] at h
theorem mem_map {p : Prog Empty (fun _ => Unit) α} {f : α → β} {x : β} :
    x ∈ (law (f <$> p)).support ↔ ∃ a ∈ (law p).support, f a = x := by
  rw [law, Env.law_map, PMF.mem_support_map_iff]; rfl
theorem pr_one {p : Prog Empty (fun _ => Unit) Prop} (h : ∀ x ∈ (law p).support, x) : Env.closed.Pr p = 1 := by
  have := mean_congr (Env.closed.law p) (g := ind) (g' := fun _ => 1) fun x hx => ind_pos (h x hx)
  rw [Env.Pr, ← mean_ind_true, this, mean_const]; rfl
theorem pr_zero {p : Prog Empty (fun _ => Unit) Prop} (h : ∀ x ∈ (law p).support, ¬ x) : Env.closed.Pr p = 0 := by
  rw [Env.Pr, (PMF.apply_eq_zero_iff (Env.closed.law p) _).2 fun x => h _ x trivial]; rfl
end Closed

/-! ## Signatures that the verifier accepts -/

/-- The stock verifier accepts, under a fixed function in place of the hash. -/
def Verifies (H : Bytes → Out) (k : PK) (msg : Bytes) (σ : Sig) : Prop := accepts (fixedHash H) 55 k msg σ = pure True
theorem verifies_iff {H : Bytes → Out} {k : PK} {msg : Bytes} {σ : Sig} : Verifies H k msg σ ↔
    (size (centred σ.z) < 524288 - 196 ∧ σ.ct = take 48 (H (take 64 (H (take 64 (H k.encode) ++ msg)) ++
      w1Encode (w1At k σ (H σ.ct))))) ∧ weight σ.h ≤ 55 :=
  ⟨fun h => of_eq_true (Prog.ret.inj h), fun h => congrArg Prog.ret (eq_true h)⟩
theorem accepts_fixed (H : Bytes → Out) (k : PK) (msg : Bytes) (σ : Sig) :
    accepts (fixedHash H) 55 k msg σ = pure (Verifies H k msg σ) := congrArg Prog.ret (propext verifies_iff.symm)
/-- Under every hash, matrix and short key, each message has a signature that the verifier accepts. The nonce 0 gives one. -/
theorem exists_verifies (H : Bytes → Out) (a : Rho × Mat) {s : Pair} (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (msg : Bytes) :
    ∃ σ, Verifies H (.of a (image a.2 s)) msg σ := by
  let ct := take 48 (H (take 64 (H (take 64 (H (PK.of a (image a.2 s)).encode) ++ msg)) ++ w1Encode (highBits 0)))
  have z := size_scale_challenge (H ct) ((size_centred_modq _).trans h1)
  have e := size_scale_challenge (H ct) ((size_centred_modq _).trans h2)
  have e' := size_challenge_low (H ct) (image a.2 s)
  have l : lowBits 0 = 0 := funext fun k => by simp [lowBits_form, decompose_form, modpm]
  have w : w1At (.of a (image a.2 s)) ⟨ct, 0 + scale (sampleInBall (H ct)) (modq s.1), fun _ => false⟩ (H ct) = highBits 0 := by
    refine (funext fun i => (highBits_form _ i).symm).trans ((congrArg highBits (app_response_high a.2 s _ 0)).trans ?_)
    rw [app_zero, sub_add, sub_eq_add_neg]
    refine highBits_stable ?_
    have := size_sub (scale (sampleInBall (H ct)) (modq s.2)) (scale (sampleInBall (H ct)) (modq (low (image a.2 s))))
    rw [l, size_zero, size_neg]; omega
  refine ⟨⟨ct, 0 + scale (sampleInBall (H ct)) (modq s.1), fun _ => false⟩, verifies_iff.2 ⟨⟨?_, by rw [w]⟩, by simp [weight]⟩⟩
  simp only [zero_add]; omega
/-- A triple with all hints set. -/
def heavy : Sig := ⟨[], 0, fun _ => true⟩
theorem heavy_fails (H : Bytes → Out) (k : PK) (msg : Bytes) : ¬ Verifies H k msg heavy := fun h => by
  have := (verifies_iff.1 h).2
  simp [heavy, weight] at this
/-- A signature that the verifier accepts, found with no bound on the work. -/
def pick (H : Bytes → Out) (pk : Online.Key) (msg : Bytes) : Sig :=
  if h : ∃ σ, Verifies H (.of pk.1 pk.2) msg σ then h.choose else heavy
theorem pick_verifies (H : Bytes → Out) (a : Rho × Mat) {s : Pair} (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (msg : Bytes) :
    Verifies H (.of a (image a.2 s)) msg (pick H (a, image a.2 s) msg) := by
  have h := exists_verifies H a h1 h2 msg
  rw [pick, dif_pos h]; exact h.choose_spec

/-! ## One key inside many -/

section Under
variable (W : World) (Γ : Profile) (ρ : Rule)
/-- An ask of the game with one key, as an ask under the first key. -/
def underFirst : (x : W.Q ⊕ Ask Γ.N ρ) →
    Prog (W.Q ⊕ Keys.KeyAsk Γ ρ) (Two W.R fun _ => Keys.KeyAnswer ρ) (Two W.R (fun _ => Answer ρ) x)
  | .inl y => call (R := Two W.R fun _ : Keys.KeyAsk Γ ρ => Keys.KeyAnswer ρ) (Sum.inl y)
  | .inr x => (fun | .inner y => y | _ => .refused) <$>
      call (R := Two W.R fun _ : Keys.KeyAsk Γ ρ => Keys.KeyAnswer ρ) (Sum.inr (.under 0 x))
/-- The forger for many keys that generates one key, has it stored, and runs a forger for one key under it. -/
def oneKey (B : Forger W Γ ρ) : Keys.Forger W Γ ρ := do
  let k ← call (R := Two W.R fun _ : Keys.KeyAsk Γ ρ => Keys.KeyAnswer ρ) (Sum.inr .generate)
  let _ ← call (R := Two W.R fun _ : Keys.KeyAsk Γ ρ => Keys.KeyAnswer ρ) (Sum.inr (.store 0))
  match k with
  | .key pk => (0, ·) <$> (B pk).via (underFirst W Γ ρ)
  | _ => pure (0, [], heavy)
/-- The game with many keys against this forger is the game with one key. -/
theorem keys_oneKey (C : Finset (Fin Γ.N)) (cap : ℕ) (strong : Bool) (B : Forger W Γ ρ) :
    Keys.game W Γ ρ C cap strong (oneKey W Γ ρ B) = Protocol.game W Γ ρ C cap strong B := by
  have e (a : Rho × Mat) (s : Pair) (st) : ((B (a, image a.2 s)).via (underFirst W Γ ρ)).serve (Keys.own W Γ ρ C cap)
      [⟨a, s, some true, st⟩] = (fun r => (r.1, [⟨a, s, some true, r.2⟩])) <$> (B (a, image a.2 s)).serve
        (host Γ ρ C cap (fun y => call y) W.hash (a, image a.2 s) (trueValues Γ.N ρ Γ.σ a.2 s)) st := by
    rw [serve_via]
    refine (serve_abs (fun st => [(⟨a, s, some true, st⟩ : Keys.KeyRec Γ ρ)]) (fun x st => ?_) _ _).symm
    cases x with
    | inl y => simp [underFirst, Keys.own, host]
    | inr x => simp [underFirst, Keys.own]
  simp only [Keys.game, Protocol.game, oneKey, serve_seq, serve_call, Keys.own, bind_assoc, pure_bind, List.nil_append,
    List.getElem?_cons_zero, List.set_cons_zero, serve_map, e, bind_map_left]
end Under

/-! ## Wins and losses -/

variable (H : Bytes → Out) (expandA : Rho → Mat) {Γ : Profile} {ρ : Rule} (C : Finset (Fin Γ.N)) (cap : ℕ)
/-- What a result of the game says: for some matrix and short key, the verdict on an output and a last state of the forger's run. -/
theorem mem_game {strong : Bool} {B : Online.Key → Driver Γ ρ (Bytes × Sig)} {x : Prop}
    (h : x ∈ (law (Protocol.game (.plain H expandA) Γ ρ C cap strong B)).support) :
    ∃ (a : Rho × Mat) (s : Pair), (size s.1 ≤ 4 ∧ size s.2 ≤ 4) ∧ ∃ r ∈ (law ((B (a, image a.2 s)).serve
      (host Γ ρ C cap (fun y => call (R := fun _ : Empty => Unit) y) (fixedHash H) (a, image a.2 s)
        (trueValues Γ.N ρ Γ.σ a.2 s)) (State.start (Held.empty ρ)))).support,
      (x ↔ Verifies H (.of a (image a.2 s)) r.1.1 r.1.2 ∧ if strong then r.1 ∉ r.2.given else r.1.1 ∉ r.2.signed) := by
  obtain ⟨a, -, h⟩ := mem_seq h
  obtain ⟨s, hs, h⟩ := mem_seq h
  obtain ⟨⟨⟨m, σ⟩, st⟩, hr, h⟩ := mem_seq h
  obtain ⟨b, hb, h⟩ := mem_seq h
  replace hs : s ∈ Stock.key.support := Env.law_sample Env.closed Stock.key ▸ hs
  obtain rfl := mem_pure ((congrArg (fun p => b ∈ (law p).support) (accepts_fixed H _ m σ)).mp hb)
  exact ⟨a, s, Stock.key_short hs, _, hr, (mem_pure h).to_iff⟩
/-- The forger that asks nothing and picks a valid signature. -/
def picker (msg : Bytes) : Online.Key → Driver Γ ρ (Bytes × Sig) := fun pk => pure (msg, pick H pk msg)
/-- Both games, with one key and with many, are won with certainty by a forger with no bound on its work. -/
theorem games_won (strong : Bool) (msg : Bytes) :
    let W : World := .plain H expandA
    W.Pr (Protocol.game W Γ ρ C cap strong (picker H msg)) = 1 ∧
      W.Pr (Keys.game W Γ ρ C cap strong (oneKey W Γ ρ (picker H msg))) = 1 := by
  intro W
  refine (and_congr_right' (congrArg (W.Pr · = _) (keys_oneKey ..)).to_iff).2 (and_self_iff.2 ?_)
  refine pr_one fun x hx => ?_
  obtain ⟨a, s, hs, r, hr, e⟩ := mem_game H expandA C cap hx
  obtain rfl := mem_pure hr
  exact e.2 ⟨pick_verifies H a hs.1 hs.2 msg, by cases strong <;> simp [State.start]⟩

variable {H C cap} {x : Session Γ ρ} {k g : ℕ}
/-- After an honest run its message alone is signed, and its output alone is given. -/
theorem signed_given (h : Signs) (hx : Fits C 0 x) (hk : 0 < k) (hg : 0 < g) (hc : k ≤ cap) {a : Rho × Mat} {s : Pair}
    (hs : size s.1 ≤ 4 ∧ size s.2 ≤ 4) {r} (hr : r ∈ (law ((sign H C (a, image a.2 s) x k g).serve
      (host Γ ρ C cap (fun y => call (R := fun _ : Empty => Unit) y) (fixedHash H) (a, image a.2 s)
        (trueValues Γ.N ρ Γ.σ a.2 s)) (State.start (Held.empty ρ)))).support) :
    (∀ m, m ∈ r.2.signed ↔ m = x.msg) ∧ ∀ y, y ∈ r.2.given ↔ ∃ σ ∈ r.1, y = (x.msg, σ) := by
  have m : (r.1, {y | y ∈ r.2.given}, {m | m ∈ r.2.signed}) ∈ (outcome H C cap a s (sign H C · x k g)).support :=
    mem_map.2 ⟨r, hr, rfl⟩
  rw [h H Γ ρ C cap a s x k g { hx with short := hs } hk hg hc] at m
  obtain ⟨o, -, e⟩ := mem_map.1 m
  obtain ⟨rfl, e1, e2⟩ := Prod.ext_iff.1 e |>.imp_right Prod.ext_iff.1
  exact ⟨fun m => (Set.ext_iff.1 e2 m).symm, fun y => (Set.ext_iff.1 e1 y).symm⟩
variable (H C x k g)
/-- The forger that runs the honest coordinator and outputs its signature, or a triple with too many hints if it has none. -/
def replayer : Online.Key → Driver Γ ρ (Bytes × Sig) := fun pk => (fun o => (x.msg, o.getD heavy)) <$> sign H C pk x k g
/-- The forger that runs the honest coordinator and then picks a valid signature on the message `msg`. -/
def repicker (msg : Bytes) : Online.Key → Driver Γ ρ (Bytes × Sig) :=
  fun pk => (fun _ => (msg, pick H pk msg)) <$> sign H C pk x k g
variable {C x k g}
/-- A signature from an honest run loses both games, with one key and with many. -/
theorem replay_lost_of (h : Signs) (hx : Fits C 0 x) (hk : 0 < k) (hg : 0 < g) (hc : k ≤ cap) (strong : Bool) :
    let W : World := .plain H expandA
    W.Pr (Protocol.game W Γ ρ C cap strong (replayer H C x k g)) = 0 ∧
      W.Pr (Keys.game W Γ ρ C cap strong (oneKey W Γ ρ (replayer H C x k g))) = 0 := by
  intro W
  refine (and_congr_right' (congrArg (W.Pr · = _) (keys_oneKey ..)).to_iff).2 (and_self_iff.2 ?_)
  refine pr_zero fun y hy => ?_
  obtain ⟨a, s, hs, r, hr, e⟩ := mem_game H expandA C cap hy
  rw [replayer, serve_map] at hr
  obtain ⟨⟨o, st⟩, hr', rfl⟩ := mem_map.1 hr
  obtain ⟨m, b⟩ := signed_given h hx hk hg hc hs hr'
  rw [e]
  rintro ⟨v, n⟩
  cases strong
  · exact n ((m _).2 rfl)
  · cases o with
    | none => exact heavy_fails _ _ _ v
    | some σ => exact n ((b _).2 ⟨σ, rfl, rfl⟩)
/-- A valid signature on the message of an honest run loses the ordinary game, with one key and with many. -/
theorem signed_lost_of (h : Signs) (hx : Fits C 0 x) (hk : 0 < k) (hg : 0 < g) (hc : k ≤ cap) :
    let W : World := .plain H expandA
    W.Pr (Protocol.game W Γ ρ C cap false (repicker H C x k g x.msg)) = 0 ∧
      W.Pr (Keys.game W Γ ρ C cap false (oneKey W Γ ρ (repicker H C x k g x.msg))) = 0 := by
  intro W
  refine (and_congr_right' (congrArg (W.Pr · = _) (keys_oneKey ..)).to_iff).2 (and_self_iff.2 ?_)
  refine pr_zero fun y hy => ?_
  obtain ⟨a, s, hs, r, hr, e⟩ := mem_game H expandA C cap hy
  rw [repicker, serve_map] at hr
  obtain ⟨r', hr', rfl⟩ := mem_map.1 hr
  exact fun t => (e.1 t).2 (((signed_given h hx hk hg hc hs hr').1 _).2 rfl)
/-- After an honest run, a valid signature on another message still wins both games. -/
theorem other_won_of (h : Signs) (hx : Fits C 0 x) (hk : 0 < k) (hg : 0 < g) (hc : k ≤ cap) (strong : Bool) {msg : Bytes}
    (hm : msg ≠ x.msg) :
    let W : World := .plain H expandA
    W.Pr (Protocol.game W Γ ρ C cap strong (repicker H C x k g msg)) = 1 ∧
      W.Pr (Keys.game W Γ ρ C cap strong (oneKey W Γ ρ (repicker H C x k g msg))) = 1 := by
  intro W
  refine (and_congr_right' (congrArg (W.Pr · = _) (keys_oneKey ..)).to_iff).2 (and_self_iff.2 ?_)
  refine pr_one fun y hy => ?_
  obtain ⟨a, s, hs, r, hr, e⟩ := mem_game H expandA C cap hy
  rw [repicker, serve_map] at hr
  obtain ⟨r', hr', rfl⟩ := mem_map.1 hr
  obtain ⟨m, b⟩ := signed_given h hx hk hg hc hs hr'
  refine e.2 ⟨pick_verifies H a hs.1 hs.2 msg, ?_⟩
  cases strong
  · exact fun n => hm ((m _).1 n)
  · exact fun n => let ⟨_, _, n⟩ := (b _).1 n; hm (congrArg Prod.fst n)
end ExactSeeds.Witness
