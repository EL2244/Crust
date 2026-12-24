import MoulinUnaided.Proof.Controls.ForgedBase
import Common.Tools.Verify
/-! # Key generation, the first message of a batch and the last step of the forgers -/
noncomputable section
namespace MoulinUnaided.Controls.Forged
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle
open IdealSigner (Oracle)
open scoped ENNReal

/-! ## The signature for the nonce 0 -/
def sigOf (H : Bytes → Out) (pk : PK) (msg : Bytes) (s₁ : Vec 5 ℤ) : Sig :=
  let ct := take 48 (H (take 64 (H (take 64 (H pk.encode) ++ msg)) ++ w1Encode 0))
  ⟨ct, modq (scale (sampleInBall (H ct)) s₁), fun _ => false⟩
section
variable {Z : Type} {V : Z → Type} (G : (z : Z) → V z) {hash : Bytes → Prog Z V Out} {H : Bytes → Out} (h : ∀ y, Hop.eval G (hash y) = H y)
include h
theorem eval_signWith (pk msg s₁) : Hop.eval G (signWith hash pk msg s₁) = sigOf H pk msg s₁ := by
  simp only [signWith, challengeOf, digest, Hop.eval_bind, Hop.eval_pure, h, sigOf]
attribute [local irreducible] sampleInBall take w1Encode PK.encode in
theorem eval_accepts (a : Rho × Mat) {s : Pair} (h₁ : size s.1 ≤ 4) (h₂ : size s.2 ≤ 4) (msg) :
    Hop.eval G (accepts hash 55 (.of a (image a.2 s)) msg (sigOf H (.of a (image a.2 s)) msg s.1)) := by
  have key (o : Out) : (fun i => useHint false ((a.2.app (modq (scale (sampleInBall o) s.1)) -
      scale (sampleInBall o) (scaleUp (high (image a.2 s)))) i)) = 0 := by
    have e : a.2.app (modq (scale (sampleInBall o) s.1)) - scale (sampleInBall o) (scaleUp (high (image a.2 s))) =
        0 + modq (scale (sampleInBall o) (low (image a.2 s) - s.2)) := by
      rw [modq_scale, modq_scale, app_scale, ← scale_sub, modq_sub, ← sub_scaleUp_high, zero_add]
      exact congrArg (scale (sampleInBall o)) (by generalize scaleUp _ = u; rw [Common.image]; abel)
    have z : lowBits 0 = 0 := funext fun _ => by simp [lowBits_form, decompose_form, modpm, q]
    have b := (size_centred_modq _).trans ((size_scale_challenge_int o ((size_sub_le _ _).trans (add_le_add (size_low_le (image a.2 s)) h₂))))
    rw [e]
    refine (highBits_stable (by rw [z, size_zero]; omega)).trans (funext fun _ => ?_)
    simp [highBits_form, useHint_form, decompose_form, modpm, q]
  have b (o : Out) := (size_centred_modq _).trans (size_scale_challenge_int o h₁)
  simp only [accepts, verify, recompute, digest, Hop.eval_bind, Hop.eval_pure, h, sigOf]
  refine ⟨⟨(b _).trans_lt (by decide), ?_⟩, by simp [weight]⟩
  exact congrArg (fun w => take 48 (H (_ ++ w1Encode w))) (key _).symm
end
theorem keySigns : KeySigns := fun H a s msg h₁ h₂ => by
  intro pk
  have n : NoDraw (do accepts call 55 pk msg (← signWith call pk msg s.1) : Prog Bytes (fun _ => Out) Prop) := fun _ _ _ _ _ _ _ _ => trivial
  refine (Hop.fixed_eval H n).trans (congrArg _ (eq_true ?_))
  rw [Hop.eval_bind, eval_signWith H (H := H) fun _ => rfl]
  exact eval_accepts H (fun _ => rfl) a h₁ h₂ msg
theorem same : Same := congrArg (fun f : ℕ → ℕ → Command τ ⊕ In → Unit → Machine → Machine.Result => Protocol.onBoard { protocol caps with step := f })
  (funext fun i => funext fun n => funext fun x => funext fun _ => funext fun m => by rcases x with (_ | _ | _ | _ | _) | _ <;> rfl)

/-! ## Key generation -/
variable {keeps : Bool} {e : Fetched → Fetched} {g : Table} {s : Pair} {x : Keying}
/-- The edit leaves the parts of key generation. -/
def Leaves (e : Fetched → Fetched) : Prop := ∀ f, (e f).keying = f.keying ∧ (e f).wide = f.wide ∧ (e f).dealt = f.dealt
variable (e s x) in
def got0 : Machine := fetched .init 0 false (e ⟨x.total s, 0, x.wide, 0, 0, dealt x, 0⟩)
theorem got_0 : (got0 e s x).got 0 false = e ⟨x.total s, 0, x.wide, 0, 0, dealt x, 0⟩ := by simp [got0, fetched_got]
theorem holds₀ (he : Leaves e) : Holds 0 gen s x 0 (got0 e s x) :=
  ⟨by rw [got_0, (he _).1], by rw [got_0, (he _).2.1], fun _ => rfl, fun h => absurd rfl h, owns₀⟩
theorem own_0 (he : Leaves e) : own g 0 gen x (got0 e s x) = own g 0 gen x (Controls.got0 true true s x) := by
  rw [own, own, got_0, Controls.got_0, (he _).2.2]; rfl
variable (e g s x) in
def keyed : Machine := if Stores true true g s x then (got0 e s x).store 0 0 ⟨⟨key g s x, com 0⟩, false, 0, dqOf 0 (conv x).1⟩
  else km 0 gen (got0 e s x) (.committed :: view₅ g 0 gen s x 0)
section
variable {σ : Type} {A : Acts σ} (B : σ) (he : Leaves e)
include he
theorem start₀ : Mixes (RunOn e g 0 A (Machine.init.step 0 0 (.inl cmd₀.2.2)) (Prep.empty.name caps bad 0 gen named0, s) B)
    (law₀ s) fun x r => ∃ z', Before s 0 z' ∧ r = (((none, []), km 0 gen (got0 e s x) []), z',
      (A (.send (place 0 gen []).at (Field.load.of 0 + Field.conv.of (conv x))) B).2) := by
  have name0 : Prep.empty.name caps bad 0 gen named0 = { Prep.empty with named := update Prep.empty.named 0 (gen, named0), count := (1, 0, 0) } :=
    if_pos ⟨rfl, good0.fit, by decide⟩
  refine mixes_fetch ?_ (name0 ▸ rfl) rfl (fun x _ u => ?_) fun x _ u z => ?_
  · rw [name0]; simp [Prep.may, Prep.empty, bad, Task.S, com]
  · rw [name0]; refine ⟨rfl, rfl, fun j h => ?_, fun j h => ?_, fun i j n h => ?_⟩ <;> simp [Prep.give, Prep.empty, h.ne']
  · rw [deliver_lead good0 rfl, deliver_dealt good0 rfl, good0.vanish Fp, good0.vanish Fq]; exact k₀ (holds₀ he) ..
theorem k₆ (z) (p : (A (.passes (place 0 gen (view₅ g 0 gen s x 0)).at) B).1) :
    RunOn e g 0 A ((km 0 gen (got0 e s x) (.committed :: view₅ g 0 gen s x 0)).keying 0 0 0 gen
      (.listed (fun j => if j = 0 then 0 + own g 0 gen x (got0 e s x) else 0) :: .committed :: view₅ g 0 gen s x 0)) z B =
    .pure (((none, if Stores true true g s x then [.key (key g s x)] else []), keyed e g s x), z,
      (A (.passes (place 0 gen (view₅ g 0 gen s x 0)).at) B).2) := by
  rw [own_0 he]
  refine (run_passes p).trans ((run_ora ..).trans ?_)
  unfold keyed
  by_cases ok : Stores true true g s x
  · refine (congrArg (RunOn _ g 0 A · z _) (if_pos ok)).trans ?_
    rw [if_pos ok, if_pos ok, show (km ..).store 0 0 _ = (got0 e s x).store 0 0 _ by simp only [km, Machine.store, set_set]; rfl]; rfl
  · refine (congrArg (RunOn _ g 0 A · z _) (if_neg ok)).trans ?_
    rw [if_neg ok, if_neg ok]; rfl
end
variable {c : Cfg keeps e}
theorem mix_keygen (he : Leaves e) (A : At c [] [] 0 .init .init ((.empty, s), .init _)) :
    Mix g (law₀ s) keygen c fun x o c' => o = some (key g s x, dqOf 0 (conv x).1) ∧ ∃ m B z, Fresh B 16 ∧
      Before s 0 z ∧ Idle m 0 ∧ if Stores true true g s x then Holder m 0 0 (key g s x) x 0 ∧ At c' [cmd₀] [(0, 0, .key (key g s x))] 0 m .init (z, B)
        else m.stored 0 = none ∧ At c' [cmd₀] [] 0 m .init (z, B) := by
  refine (yields_name A 0 gen).mix fun _ A => Mix.must ?_
  rw [keying_eq]
  refine Mix.must ((mix_round (n := 0) (x := .inl cmd₀.2.2) (p := place 0 gen []) A (.inl nofun nofun) (owns₀ _)
    (fun _ _ _ => ⟨rfl, rfl, rfl, fun _ => id⟩) rfl (start₀ _ he)).mono ?_)
  rintro x - _ _ ⟨rfl, B, z, F, K, A⟩
  simp only [Option.elim_some]
  refine yields_keying (holds₀ he) (w' := .init) (z' := z) (l := 0) A F (fun _ _ B _ A p p' F => Must.pure ⟨rfl, B, p, p', F, A⟩)
    (fun B p => (seen_of p).2 ▸ k₆ B he z (seen_of p).1) fun c' B p F A => ?_
  simp only [Option.elim_some]
  refine Must.pure ⟨rfl, keyed e g s x, B, z, F, K, by unfold keyed; split_ifs <;> exact ⟨fun n h => update_of_ne h.ne' .., rfl, rfl⟩, ?_⟩
  split_ifs at A ⊢ with ok
  · exact ⟨by rw [keyed, if_pos ok]; exact ⟨false, store_stored .., (congrArg Fetched.dealt got_0).trans (he _).2.2⟩, A⟩
  · exact ⟨by rw [keyed, if_neg ok]; rfl, A⟩

/-! ## The first message of a batch -/
variable {cmds : List (ℕ × ℕ × Command τ)} {notes : List (ℕ × ℕ × Note τ)} {m w : Machine} {z : Prep × Pair} {B : Board rounds} {k : Key}
theorem must_unheld (A : At c [cmd₀] notes 0 m w (z, B)) (F : Fresh B 32) (no : m.stored 0 = none) : Yields g (opening k) c none fun _ => True :=
  (yields_name A 2 _).bind fun _ A => (yields_silent (m' := m) (x := .inl (cmd₂ 0 0)) A (.inl (by simp) nofun) (owns₂ (old := 0) (k := k) A.good _ _) F le_rfl
    (by simp only [memory, Machine.step, Machine.start, no, Option.elim]; rfl)).stop fun _ _ => ⟨rfl, trivial⟩
theorem mix_opening {v : Batch → Val} {m' : Batch → Machine} (A : At c [cmd₀] notes 0 m w (z, B)) (F : Fresh B 32)
    (r : Mixes (Run0 e g 0 (m.step 0 2 (.inl (cmd₂ 0 0))) (z.1.name caps bad 2 (bat 0 0 k) named0, z.2) B) (Batch.law .small) fun β r =>
      ∃ z', True ∧ r = (((none, []), m' β), z', (B.act bad 0 (.send (Place.at ⟨2, bat 0 0 k, none, []⟩) (v β))).2)) :
    Mix g (Batch.law .small) (opening k) c fun β o c' => o = some (v β) ∧
      ∃ B z, Fresh B 33 ∧ At c' [(0, 2, cmd₂ 0 0), cmd₀] notes 0 (m' β) w (z, B) := by
  refine (yields_name A 2 _).mix fun _ A => Mix.must ((mix_round (n := 2) (x := .inl (cmd₂ 0 0))
    (p := ⟨2, bat 0 0 k, none, []⟩) A (.inl (by simp) nofun) (owns₂ good0 _ _) F rfl r).mono ?_)
  rintro β - _ _ ⟨rfl, B, z, F, -, A⟩
  simp only [Option.elim_some]
  exact Must.pure ⟨rfl, B, z, F, A⟩

/-! ## The goal -/
def start (s : Pair) : Cfg keeps e := ⟨⟨(), ({1, 3} : Finset ℕ).toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩
theorem at_start (s) : At (start (keeps := keeps) (e := e) s) [] [] 0 .init .init ((.empty, s), .init _) :=
  ⟨good0, funext fun i => by simp [start, Log.Corrupt, bad], fun _ _ _ => by simp [start, Log.Started],
    fun _ _ _ => by simp [start, Log.Noted], nofun, rfl, rfl, rfl⟩
abbrev none' : Forgery τ := ⟨⟨default, 0, ∅, 0⟩, [], [], 0, fun _ => false⟩
variable (g) in
/-- The chance that the relay's output is a forgery in the last state. -/
def wins (o : Option (Forgery τ)) (c : Cfg keeps e) : ℝ≥0∞ := fixed g ((capped _ caps).unanswered 4 (o.getD none') c) True
variable (keeps) in
def played (p : Relay e (Forgery τ)) : Prog Oracle Oracle.Answer Prop := let M := capped (varied keeps (edited caps e)) caps
  M.game {1, 3} (M.unanswered 4) fun _ => ((·.getD none') <$> p.run).via carry
theorem game_eq (p : Relay e (Forgery τ)) : fixed g (played keeps p) True =
    mean Stock.key fun s => mean (law g p (start (keeps := keeps) s)) fun r => wins g r.1 r.2 := by
  rw [← mean_ind_true]
  refine (mean_bind ..).trans (mean_congr _ fun s _ => ?_)
  refine (congrArg (mean · _) (fixed_bind' g _ _)).trans ((mean_bind ..).trans ?_)
  show mean (fixed g ((((·.getD none') <$> p.run).via carry).serve _ (start s))) _ = _
  rw [serve_carry, serve_map, fixed_map, mean_map]
  exact mean_congr _ fun r _ => mean_ind_true _
theorem wins_eq (o) (c : Cfg keeps e) : wins g o c = let f := o.getD none'; let M := capped (varied keeps (edited caps e)) caps
    ind ((Hop.eval g ((protocol caps).verify () f.origin.key f.msg f.sig) ∧ M.Protects c.log (strictAt 4) f.origin) ∧
      M.New c.log c.log.Answered true 4 f) := by
  have n : NoDraw ((capped (varied keeps (edited caps e)) caps).unanswered 4 (o.getD none') c) := fun _ _ _ _ _ => trivial
  rw [wins, ← mean_ind_true, Hop.fixed_eval g n]
  exact mean_pure ..
theorem wins_none : wins g none c = 0 := (wins_eq ..).trans (ind_neg fun ⟨⟨_, b, _⟩, _⟩ => b.elim id fun ⟨_, h, _⟩ => nomatch h)
theorem party {w : Log (varied keeps (edited caps e))} {j : ℕ} {P : ℕ → Prop} : w.Party j P ↔ P j := ⟨fun ⟨_, e, p⟩ => e ▸ p, fun p => ⟨j, rfl, p⟩⟩
theorem few {P : ℕ → Prop} {d : DecidablePred P} (h : ∀ c, P c → bad c) : #(@filter _ P d (com 0).parties) ≤ 1 :=
  (card_le_card (t := (com 0).parties.filter bad) fun c hc => mem_filter.2 ⟨(mem_filter.1 hc).1, h c (mem_filter.1 hc).2⟩).trans
    (by rw [good0.filter, card_singleton])
/-- The signature from the true `s₁` is a forgery, if no request named its message and no key was moved. -/
theorem At.wins {y msg} (A : At c cmds notes 0 m w y) (hs : s ∈ Stock.key.support) (K : Kept (testBits s) (maskedImage (A0 g x) s x.κ))
    (h₀ : cmd₀ ∈ cmds) (h₁ : (0, 0, .key (key g s x)) ∈ notes) (h : ∀ j n h new aux, (j, n, .reshare h new aux) ∉ cmds)
    (h' : ∀ j n r, (j, n, .sign r) ∈ cmds → r.msg ≠ msg) :
    wins g (some ⟨⟨key g s x, com 0⟩, msg, sigOf (fun y => g (.hash y)) ⟨(key g s x).1, A0 g x, (key g s x).2⟩ msg s.1⟩) c = 1 := by
  let M := capped (varied keeps (edited caps e)) caps
  have bd {k j} (p : ¬ M.Honest c.log ⟨k, com 0⟩ j) : bad j := by_contra fun b => p ⟨party.2 trivial, fun q => b (A.corrupt ▸ (party.1 q).1)⟩
  have no {b k new} : ¬ M.Agreed c.log b ⟨k, com 0⟩ new := fun ⟨aux, a⟩ => by
    cases b
    · obtain ⟨_, _, p⟩ := a; obtain ⟨n, p⟩ := party.1 p; exact h _ _ _ _ _ ((A.started ..).1 p)
    · exact absurd (le_trans a (few fun j p => p.elim (fun p => let ⟨n, p⟩ := party.1 p; absurd ((A.started ..).1 p) (h _ _ _ _ _)) bd)) (show ¬ 2 ≤ 1 by decide)
  have hpk : (⟨(key g s x).1, A0 g x, (key g s x).2⟩ : PK) = .of (x.sd.rho, A0 g x) (image (A0 g x) s) := by
    rw [← reduceQ_maskedImage (A := A0 g x) (κ := x.κ) (Stock.key_short hs) K.2]; rfl
  refine (wins_eq ..).trans (ind_pos ⟨⟨?_, .inr ⟨0, by simp [com], party.2 ⟨0, _, (A.started ..).2 h₀, (A.noted ..).2 h₁⟩⟩, fun h r => ?_⟩, fun h l => ?_⟩)
  · have := eval_accepts g (hash := (call <| Oracle.hash ·)) (H := fun y => g (.hash y)) (fun _ => rfl) (x.sd.rho, A0 g x)
      (Stock.key_short hs).1 (Stock.key_short hs).2 msg
    rw [← hpk] at this; exact this
  · obtain rfl : h = ⟨key g s x, com 0⟩ := by
      induction r with
      | first => rfl
      | next _ a ih => exact absurd (ih ▸ a) no
    exact ⟨(few fun _ => bd).trans_lt one_lt_two, few fun _ => bd⟩
  · obtain rfl : h = ⟨key g s x, com 0⟩ := by
      induction l with
      | first => rfl
      | next _ a _ _ ih => exact absurd (ih ▸ a) no
    rintro ⟨r, ⟨-, hm⟩, en, -⟩
    exact absurd (le_trans en (few fun j p => p.elim (fun ⟨_, p⟩ => let ⟨n, p, _⟩ := party.1 p; absurd hm (h' _ _ _ ((A.started ..).1 p))) bd)) (show ¬ 2 ≤ 1 by decide)
theorem yields_finish (s₁ msg) : Yields g (finish k s₁ msg) c
    (if size s₁ ≤ 4 then some ⟨⟨k, com 0⟩, msg, sigOf (fun y => g (.hash y)) ⟨k.1, g (.expandA k.1), k.2⟩ msg s₁⟩ else none) (· = c) := by
  refine Eq.mp (congrArg (Yields g _ c · _) ?_) (yields_plain fun _ _ _ _ _ => trivial)
  rw [Hop.eval_bind, Hop.eval_bind, eval_signWith g (H := fun y => g (.hash y)) fun _ => rfl]; rfl
end MoulinUnaided.Controls.Forged
