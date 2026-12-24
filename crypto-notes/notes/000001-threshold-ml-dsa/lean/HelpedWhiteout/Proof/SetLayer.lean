import HelpedWhiteout.Proof.SetMass
import HelpedWhiteout.Proof.Base
import Common.Hops.Main
/-! # The layer into the box of set points, its counts, and the bound of the box -/
noncomputable section
namespace HelpedWhiteout.Sessions.Points
open Common Common.Hop Classical Finset Function
variable {G : Setting} {w : ℕ} {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type}

abbrev Box := Redraw.Call Bytes Pair
abbrev Low (G : Setting) := Two (Redraw.Call.Reply (X := Bytes) (S := Pair) Out) (Pt.Ans (G := G))
abbrev Lay (G : Setting) := Prog (Box ⊕ Pt G) (Low G)
abbrev Held (G : Setting) := Kept G × (Place → Pair)
def ask (y : Bytes) : Lay G Out := call (R := Low G) (Sum.inl (.ask y))
/-- Reads of `H` go to the box, and all others to the layer's own oracles. -/
def route : (z : Pt G) → Lay G z.Ans
  | .inl (.inl y) => ask y
  | .inl (.inr x) => call (R := Low G) (Sum.inr (.inl (.inr x)))
  | .inr x => call (R := Low G) (Sum.inr (.inr x))
/-- All other honest signers have bound the request. -/
def Last (L : Log G) (i : Party G) (β : Shape G) (rq : Request G) : Prop := ∀ j ∈ (β.S \ G.C).erase i, (j, β, rq) ∈ L.bound
def pads (K : Kept G) (β : Shape G) (rq : Request G) : On G (Party G → Pad G.b) :=
  row β.S fun j => if j ∈ G.C then onPad (rq.rid, rq.k, j) (rq.L j) else pure (K.pad (rq.rid, rq.k, j))
/-- The state after the last binding, from the opening, the nonce, the point, its value and the value that gives the challenge. -/
def after (i₀ : Given G) (s : Pair) (i : Party G) (rq : Request G) (sent : Dig × Pad G.b) (K : Held G) (sd : Seed) (y : Pair) (pt : Bytes)
    (out o : Out) : Held G :=
  let c := clip (G := G) (sampleInBall o); let π := (rq.rid, rq.k)
  ({ K.1.write (rq.rid, rq.k, i) sd sent (image i₀.a.2 y) with
    set := update K.1.set pt out, hint := update K.1.hint rq (some (c, modp (Flurry.scale₂ c s + (y + K.2 π)).1)) }, update K.2 π 0)
theorem bind_last (new : Bool) (i₀ : Given G) (s : Pair) {L i β rq} (h : Last L i β rq) (sent) (K : Held G) :
    ((ahead new i₀ s).bind L i β rq sent).run K = (do
      let sd ← sample (unif Seed); let pad ← pads K.1 β rq; let y ← sample (Setting.gauss G)
      let pt := spot i₀.a.2 β.S rq pad i sent.2 y
      let out ← (if new then sample (unif Out) else onH pt : On G Out)
      pure (sd, after i₀ s i rq sent K sd y pt out (← onH (take 48 out)))) := by
  obtain ⟨K, Y⟩ := K
  refine congrArg (Prog.draw (unif Seed)) (funext fun sd => (if_pos h).trans ?_)
  simp only [Kept.write, update_self]; rfl
theorem bind_early (i₀ : Given G) (s : Pair) {L i β rq} (h : ¬ Last L i β rq) (sent) (K : Held G) :
    ∃ f : Seed → Pair → Held G, (∀ sd y, (f sd y).1.set = K.1.set) ∧ ∀ new, ((ahead new i₀ s).bind L i β rq sent).run K = (do
      let sd ← sample (unif Seed); let y ← sample (Setting.gauss G); pure (sd, f sd y)) :=
  let π := (rq.rid, rq.k)
  ⟨fun sd y => ({ K.1.write (rq.rid, rq.k, i) sd sent (image i₀.a.2 y) with early := update K.1.early π (K.1.early π + image i₀.a.2 y) },
    update K.2 π (K.2 π + y)), fun _ _ => rfl, fun _ => congrArg (Prog.draw (unif Seed)) (funext fun _ => if_neg h)⟩
/-- The last binder draws its nonce and its point in the box. -/
def boxed (i₀ : Given G) (s : Pair) (i : Party G) (β : Shape G) (rq : Request G) (sent : Dig × Pad G.b) (K : Held G) :
    Lay G (Seed × Held G) := do
  let sd ← sample (unif Seed); let pad ← (pads K.1 β rq).via route
  let pt := spot i₀.a.2 β.S rq pad i sent.2
  let z : Option (List Bytes × Pair) ← call (R := Low G) (Sum.inl (.set ((Setting.gauss G).map fun y => ([pt y], y))))
  z.elim (pure (sd, K)) fun z => do
    let out ← ask (pt z.2)
    pure (sd, after i₀ s i rq sent K sd z.2 (pt z.2) out (← ask (take 48 out)))
def code (i₀ : Given G) (s : Pair) : Code G (Held G) (Low G) where
  h y K := ((ahead false i₀ s).h y K).via route
  com x sd K := ((ahead false i₀ s).com x sd K).via route
  lend j β k K := (((ahead false i₀ s).lend j β k).run K).via route
  commit x K := (((ahead false i₀ s).commit x).run K).via route
  bind L i β rq sent K := if Last L i β rq then boxed i₀ s i β rq sent K else (((ahead false i₀ s).bind L i β rq sent).run K).via route
  answer i β rq sd K := (((ahead false i₀ s).answer i β rq sd).run K).via route
abbrev State (G : Setting) := (Given G × Pair) × Log G × Held G
/-- The layer runs the sessions on the box, and loses on a matrix that is not good. -/
abbrev layer (G : Setting) (w : ℕ) :
    Layer (Given G) (Call.Reply (G := G)) (Output w) Unit (Redraw.Call.Reply (X := Bytes) (S := Pair) Out) Bool where
  σ := State G
  Z := Pt G
  V := Pt.Ans
  ν := Pt.law
  first _ := (fun x => (x.1, x, .empty, .empty, 0)) <$> sample (keyed (gauss₂ G.π1 G.π2))
  host x s := (fun r => (r.1, s.1, r.2)) <$> step (code s.1.1 s.1.2) x s.2
  last f s := (fun r => decide (Good G s.1.1.a.2 ∧ unset f r.1 r.2 s.1.1 s.2.1 s.2.2)) <$> (verified onH (.of s.1.1.a s.1.1.t) f).via route

/-! ## Counts -/
def isAsk : Box → Bool | .ask _ => true | .set _ => false
def isH : Pt G → Bool | .inl (.inl _) => true | _ => false
theorem calls_route {p : On G α} {n : ℕ} (h : Law.Calls isH p n) : Law.Calls (onBelow isAsk) (p.via route) n := by
  have := calls_via (c' := onBelow isAsk) (r := route) (k := 1) h fun
    | .inl (.inl _) => calls_call _ le_rfl | .inl (.inr _) => calls_call _ le_rfl | .inr _ => calls_call _ le_rfl
  rwa [one_mul] at this
theorem calls_step {o : Q → Bool} {c : Code G σ R} {k : ℕ} (lend : ∀ j β n s, Law.Calls o ((c.lend j β n).run s) k)
    (commit : ∀ x s, Law.Calls o ((c.commit x).run s) k) (bind : ∀ L i β rq t s, Law.Calls o ((c.bind L i β rq t).run s) k)
    (answer : ∀ i β rq sd s, Law.Calls o ((c.answer i β rq sd).run s) k) (x : Call G) (hx : ¬ x.isAsk) (s) : Law.Calls o (step c x s) k := by
  obtain ⟨L, s⟩ := s
  cases x with
  | h y => exact (hx rfl).elim
  | com x sd => exact (hx rfl).elim
  | lend j β n => exact calls_ite (Law.calls_map.2 (lend ..)) trivial
  | commit i β n => exact calls_ite (Law.calls_map.2 (commit ..)) trivial
  | bind i β rq =>
    simp only [step]
    rcases L.token (rq.rid, rq.k, i) with _ | t
    exacts [trivial, calls_ite (Law.calls_map.2 (bind ..)) trivial]
  | answer i β n sd =>
    simp only [step]
    rcases L.token (β.rid, n, i) with _ | ⟨_, _ | rq, _⟩
    exacts [trivial, trivial, calls_ite (Law.calls_map.2 (answer ..)) trivial]
theorem calls_com (cells) (x : Label G) (sd) : Law.Calls isH (onCom cells x sd) 0 := by
  unfold onCom
  rcases cells (x, sd) with _ | v
  exacts [⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, trivial]
theorem calls_pads (K : Kept G) (β rq) : Law.Calls isH (pads K β rq) 0 :=
  calls_row (k := 0) _ fun _ => calls_ite (calls_call _ le_rfl) trivial
theorem calls_challenged (A cells S) (rq : Request G) (sd) : Law.Calls isH (challenged A onH (onCom cells) S rq sd) 2 :=
  calls_le (calls_row (k := 0) _ fun _ => calls_com ..) (m := 2)
    (fun _ => calls_ite (Law.calls_map.2 ⟨Nat.le_succ 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) trivial) (by omega)
theorem calls_verified (pk) (f : Output w) : Law.Calls isH (verified (onH (G := G)) pk f) (7 * w) := by
  have one (y) : Law.Calls isH (onH (G := G) y) 1 := calls_one _
  have three (s) : Law.Calls isH (recompute (onH (G := G)) pk f.msg s) 3 :=
    calls_add (n := 2) (m := 1) (calls_add (n := 1) (m := 1) (one _) fun _ => calls_add (m := 0) (one _) fun _ => trivial)
      fun _ => calls_add (m := 0) (one _) fun _ => trivial
  refine calls_le (calls_each (n := 4) fun _ => calls_add (m := 1) (three _) fun _ => calls_add (m := 0) (one _) fun _ => trivial)
    (fun _ => calls_add (m := 0) (calls_each fun _ => three _) fun _ => trivial) ?_
  have := f.few; omega
theorem calls_code (i₀ : Given G) (s : Pair) (x : Call G) (hx : ¬ x.isAsk) (K) : Law.Calls (onBelow isAsk) (step (code i₀ s) x K) 2 := by
  refine calls_step (c := code i₀ s) (fun _ _ _ _ => ?_) (fun _ _ => ?_) (fun L i β rq t K => ?_) (fun i β rq sd K => ?_) x hx K
  · exact fun _ _ _ _ => trivial
  · exact fun _ _ => trivial
  · show Law.Calls _ (if _ then _ else _) 2
    split_ifs with h
    · refine calls_add (n := 0) (m := 2) (calls_sample _) fun sd => calls_add (n := 0) (m := 2) (calls_route (calls_pads ..)) fun pad => ?_
      refine ⟨Nat.zero_le _, fun z => ?_⟩
      rcases z with _ | z
      exacts [trivial, ⟨Nat.le_succ 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩]
    · obtain ⟨f, -, e⟩ := bind_early i₀ s h t K
      rw [e]; exact fun _ _ _ _ => trivial
  · refine calls_route (calls_add (m := 0) (calls_challenged ..) ?_)
    rintro (_ | ⟨ct, c⟩)
    exacts [trivial, calls_ite trivial (calls_ite trivial fun _ _ => trivial)]
theorem profile : (layer G w).Profile Call.isAsk isAsk (max · 2) := fun x s hx => by
  cases x with
  | h y => exact ⟨ask y, rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
  | com x sd =>
    refine ⟨(onCom s.2.2.1.cells x sd).via route, Functor.map_map .., fun k => ?_⟩
    unfold onCom
    rcases s.2.2.1.cells (x, sd) with _ | v
    exacts [weigh_mono (n := 2) ⟨by omega, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ (le_max_right ..), trivial]
  | _ => cases hx
theorem owned {n : ℕ} {B : Caller G w} (h : Sends Call.isAsk B n) : (layer G w).Own Call.isAsk (onBelow isAsk) B (mine G n w) := by
  obtain ⟨-, a, b⟩ := owns _ _ _ _ _ _ _ _ (layer G w) Call.isAsk (onBelow isAsk) B n h
  refine b (2 * n + 7 * w) _ (by unfold mine; nlinarith [Nat.zero_le (G.N * n), Nat.zero_le G.N])
    (a (fun _ m => 2 * m + 7 * w) _ ⟨fun _ _ _ => le_rfl, fun x s m hx => ?_, fun f s m => ?_⟩)
  · exact Law.spends_of_calls (Law.calls_map.2 (calls_code _ _ x hx _)) (by omega) fun _ _ l => by omega
  · exact Law.calls_map.2 (Law.calls_mono (calls_route (calls_verified ..)) (Nat.le_add_left ..))
/-- The box around the layer. -/
def around (new : Bool) (n : ℕ) (B : Caller G w) : ℝ := (Redraw.game Out new n (1 / 2 ^ 487)).chance ((layer G w).run B)
theorem near {n : ℕ} {B : Caller G w} {v : Gains} (h : Sends Call.isAsk B n) (g : v.Bounds Call.isAsk B) :
    Near (around false n B) (around true n B) (v.freshX 2 (mine G n w) n (1 / 2 ^ 487)) (v.freshE 2 (mine G n w) n (1 / 2 ^ 487)) := by
  have pass := (passes _ _ _ _ _ _ _ _ (layer G w) Call.isAsk isAsk _ profile).1
    ⟨((⟨0, 0, 0⟩, 0), .empty, .empty, 0)⟩ B v _ (owned h) g
  have := redraws Bytes Pair Out ((layer G w).run B) (v.under (max · 2) (mine G n w)) n (1 / 2 ^ 487) false (by positivity)
    (by convert pass using 2 with x; cases x <;> rfl)
  simp only [Gains.under, one_mul, zero_add, show max 1 2 = 2 from rfl] at this; exact this
end HelpedWhiteout.Sessions.Points
