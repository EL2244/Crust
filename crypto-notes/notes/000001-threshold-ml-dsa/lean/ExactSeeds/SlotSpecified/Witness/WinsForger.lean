import ExactSeeds.SlotSpecified.Statement.Claims
import ExactSeeds.SlotSpecified.Witness.WinsMoves
import ExactSeeds.Specified.Witness.WinsBatch
import ExactSeeds.SlotBatch.Witness.JoinControls
import ExactSeeds.SlotBatch.Proof.Joined.CountsPlay
/-! # A forger that runs key generation as an honest coordinator -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Witness
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash Few)
open SeedEngine.Specified (Joint Top)
open SeedEngine.Specified.Witness (untilVerdict untilVerdict_names admitEach untilVerdict_count untilVerdict_only via_none rawChain code_chain pages_count
  pages_chain)
open Joined.Witness.Keygen (Mirror mirror say)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting} {B β : Type} {RB : B → Type}
  (z : S.E.H → P.Dg → Z.Y₀.Beside)
/-- The asks of the game with many keys as calls of this game. -/
def lift : (c : S.Calls) → Prog (Act Z P B) (Act.Ans RB) (S.Answers c)
  | .inl h => (Z.Y₀.expand h).via fun w => call (R := Act.Ans RB) (.hash w)
  | .inr (.fix _) => pure .done
  | .inr (.draw i) => call (R := Act.Ans RB) (.draw i (z (S.holder i)))
  | .inr (.start i x) => call (R := Act.Ans RB) (.start i x)
  | .inr (.join i n y) => call (R := Act.Ans RB) (.join i n y)
  | .inr (.round i n e) => call (R := Act.Ans RB) (.round i n e)
  | .inr (.verdict i n y) => call (R := Act.Ans RB) (.verdict i n y)
  | .inr (.under ..) => pure none
/-- Calls of the plain engine as calls of the engine as specified. -/
def eng : (c : S.E.Call) → Joint Z.top P B RB c.Ans
  | .hash h => (Z.Y₀.expand h).via fun w => call (R := Above.Ans RB) (.inr (.hash w))
  | .fix _ => pure ()
  | .draw j => call (R := Above.Ans RB) (.inr (.draw j (z j)))
  | c => call (R := Above.Ans RB) (.inr (.run c))
/-- The holders of a list admit their runs in turn. -/
def admits (run : S.E.H → P.Id) : List S.E.H → Prog (Act Z P B) (Act.Ans RB) Unit
  | [] => pure ()
  | j :: l => .ask (.admit (S.holder.symm j) (run j)) fun _ => admits run l
/-- The first copy, and the name of the key that the run of the plan's first party gives. -/
def copy₀ (S : Suite Γ G) : Mirror S := ⟨0, 0, fun _ _ => none, fun _ _ => Classical.arbitrary _⟩
def keyOf (p : S.E.Plan) (μ : Mirror S) (a : S.E.Replies) : S.Kid := (μ.name p.lead 1, (S.K.decode a).rho, (S.K.decode a).t.getD 0)
/-- A short key for the public key, and the signature on the nonce 0. -/
def solved (H : Bytes → Out) (kid : S.Kid) : S.Kid × Bytes × Sig :=
  (kid, [], ExactSeeds.Witness.zeroSig H kid.pk.1 (ExactSeeds.Witness.someKey kid.pk) [])
variable (H : Bytes → Out) (p : S.E.Plan) (wrap : S.E.H → ℕ → S.E.Msg → S.E.Str) (pre : Prog B RB β) (run : S.E.H → P.Id)
/-- The forger sends the messages of the set-up, lets all holders admit, runs key generation and finds a short key. -/
def forger : Attacker Z P RB := do
  let _ ← pre.via fun c => call (R := Act.Ans RB) (.setup (.inl c))
  admits run (univ \ S.E.corrupt).toList
  (fun y => solved H (keyOf p y.2 y.1.2.1)) <$> ((untilVerdict S.X p wrap).serve mirror (copy₀ S)).via (lift z)

/-- Calls under a key. -/
def isUnder : S.Calls → Bool
  | .inr (.under ..) => true
  | _ => false
theorem mirror_apart (c : S.E.Call) (μ : Mirror S) : (mirror c μ).Calls isUnder (0 * false.toNat) := by
  cases c <;> simp only [mirror] <;> first | trivial | exact .map (.call_zero rfl _) | skip
  all_goals split <;> first | trivial | exact .map (.call_zero rfl _)

section Serve
variable {τ : Type} (C : Finset G.H)
  (below : (kid : S.Kid) → (G.H → G.Wires) → (x : Under Z (mat kid)) → τ → Joint Z.top P B RB (x.Ans × τ))
theorem pass_serve {Q α : Type} {R : Q → Type} (q : Prog Q R α) (k : (c : Q) → Prog (Act Z P B) (Act.Ans RB) (R c))
    (k' : (c : Q) → Joint Z.top P B RB (R c)) (s : S.Memory × τ)
    (e : ∀ c, (k c).serve (parties call C below) s = (·, s) <$> k' c) :
    (q.via k).serve (parties call C below) s = (·, s) <$> q.via k' := by
  induction q using Prog.induction_do with
  | hp a => rfl
  | hs _ l f ih => simp only [via_bind, via_sample, serve_seq, serve_sample, ih, bind_map_left, _root_.map_bind]
  | hc c f ih => simp only [via_bind, via_call, serve_seq, e, ih, bind_map_left, _root_.map_bind]
theorem lift_serve (x : S.Calls) (hx : isUnder x = false) (m : S.Memory) (w : τ) : (lift z x).serve (parties call C below) (m, w) =
    (fun r => (r.1, r.2.1, w)) <$> (host call C idle x (m, ())).via (eng z) := by
  rcases x with h | x
  · refine (pass_serve C below _ _ (fun w => call (R := Above.Ans RB) (.inr (.hash w))) _ fun _ => serve_call ..).trans ?_
    simp only [host, via_map, via_call, Functor.map_map, eng]
  cases x with
  | under => cases hx
  | fix => rfl
  | draw i =>
    simp only [lift, serve_call, parties, host, via_map, via_call, Functor.map_map, eng]
    exact congrArg (· <$> _) (funext fun a => by cases a <;> rfl)
  | start i y =>
    simp only [lift, serve_call, parties, host, via_map, via_call, Functor.map_map, eng]
    exact congrArg (· <$> _) (funext fun a => by rcases a with _ | ⟨_, _⟩ <;> rfl)
  | join i n y =>
    simp only [lift, serve_call, parties, host]
    split
    · simp only [via_map, via_call, Functor.map_map, eng]
      exact congrArg (· <$> _) (funext fun a => by cases a <;> rfl)
    · rfl
  | round i n y =>
    simp only [lift, serve_call, parties, host]
    split
    · simp only [via_map, via_call, Functor.map_map, eng]
      exact congrArg (· <$> _) (funext fun a => by cases a <;> rfl)
    · rfl
  | verdict i n y =>
    simp only [lift, serve_call, parties, host]
    split
    · simp only [via_bind, via_call, eng, _root_.map_bind]
      exact bind_congr fun _ => bind_congr fun a => by cases a <;> rfl
    · rfl
theorem caller_serve {α : Type} (q : S.Caller α) (hq : q.Calls isUnder 0) (m : S.Memory) (w : τ) :
    (q.via (lift z)).serve (parties call C below) (m, w) =
      (fun r => (r.1, r.2.1, w)) <$> (q.serve (host call C idle) (m, ())).via (eng z) := by
  induction q using Prog.induction_do generalizing m with
  | hp a => rfl
  | hs _ l f ih =>
    simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, _root_.map_bind, via_map]
    exact bind_congr fun b => ih b (hq b) m
  | hc c f ih =>
    have hc : isUnder c = false := by have := hq.1; cases h : isUnder c <;> simp_all
    simp only [via_bind, via_call, serve_seq, serve_call, lift_serve z C below c hc, bind_map_left, _root_.map_bind]
    exact bind_congr fun r => ih r.1 ((hq.2 _).mono (Nat.sub_le ..)) r.2.1
theorem admits_serve (l : List S.E.H) (s : S.Memory × τ) :
    (admits run l).serve (parties call C below) s = (·, s) <$> admitEach run l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    show ((·, s) <$> call (R := Above.Ans RB) (.inr (.admit (S.holder (S.holder.symm j)) (run j)))) >>= _ = _
    rw [S.holder.apply_symm_apply, bind_map_left]
    exact congrArg (Prog.ask _) (funext fun _ => ih)
end Serve

variable (C : Finset G.H) (cap : ℕ) (strong : Bool)
theorem whole_eq : whole H C cap strong (forger z H p wrap pre run) = (do
    let _ ← pre.via fun c => .ask (.inl (.inl c)) .ret
    admitEach run (univ \ S.E.corrupt).toList
    (fun r => let a := solved H (keyOf p r.2.1 r.1.2.1); Wins H C cap strong r.2.2 a.1 (.start _) a.2.1 a.2.2) <$>
      ((untilVerdict S.X p wrap).serve (copied C) (copy₀ S, ⟨0, fun _ => [], fun _ _ => none⟩)).via (eng z) : Joint Z.top P B RB Prop) := by
  have a {α : Type} (q : Prog S.E.Call (Call.Ans S.E) α) (μ : Mirror S) (m : S.Memory) : (q.serve mirror μ).serve (host call C idle) (m, ()) =
      (fun r => ((r.1, r.2.1), r.2.2, ())) <$> q.serve (copied C) (μ, m) := by
    rw [serve_serve_pair, ← serve_abs (fun u : Mirror S × S.Memory × Unit => (u.1, u.2.1)) (h' := copied C)
      (h := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (mirror x u.1).serve (host call C idle) u.2)
      (fun x u => by rw [Functor.map_map]; rfl) q (μ, m, ()), Functor.map_map]
  simp only [whole, forger, serve_seq, serve_map, LawfulMonad.bind_assoc]
  rw [pass_serve C _ pre _ (fun c => .ask (.inl (.inl c)) .ret) _ fun _ => serve_call .., bind_map_left]
  refine bind_congr fun _ => ?_
  rw [admits_serve, bind_map_left]
  refine bind_congr fun _ => ?_
  rw [caller_serve z C _ _ (Prog.Calls.serve (o := fun _ => false) (k := 0) (m := 0) mirror_apart (.none _ 0) _), a]
  simp only [via_map, Functor.map_map, bind_map_left, bind_pure_comp]
  rfl

/-! ## Counts -/

theorem expand_count {Q : Type} {R : Q → Type} {hash : (w : Z.Y₀.Raw) → Prog Q R (Z.Y₀.Ans w)} {o : Q → Bool} {b : ℕ}
    (hh : ∀ w, (hash w).Calls o 1) (hb : ∑ k, Z.Y₀.first.count k ≤ b) (h : S.E.Hash) : ((Z.Y₀.expand h).via hash).Calls o (1 + b) := by
  rcases h with _ | _ | ⟨_, _ | _, _⟩ | _ <;> simp only [SeedEngine.Specified.Hashing.expand, SeedEngine.Specified.Hashing.ask, via_map,
    via_call, via_bind]
  case coin.false => exact .bind (hh _) fun _ => .map ((pages_count (b := 1) (fun _ _ => hh _) _ _).mono (by omega))
  all_goals first | exact (hh _).mono (by omega) | exact .map ((hh _).mono (by omega))
theorem expand_chain (h : S.E.Hash) : (Z.Y₀.expand h).Calls rawChain 1 := by
  rcases h with _ | _ | ⟨_, _ | _, _⟩ | _
  exacts [.call_zero rfl _, .map (.call _), .bind_le (a := 0) (b := 0) (.call _) (fun _ => .map (pages_chain ..)) zero_le_one,
    .map (.call_zero rfl _), .call_zero rfl _]
theorem mirror_one (o : S.Calls → Bool) (c : S.E.Call) (μ : Mirror S) : (mirror c μ).Calls o (1 * true.toNat) := by
  cases c <;> simp only [mirror] <;> first | trivial | exact .map (.call_one _) | skip
  all_goals split <;> first | trivial | exact .map (.call_one _)
variable {z H p wrap pre run}
/-- A class of calls that holds no message of the set-up and no admission. -/
theorem forger_calls (sh : p.prog.Shape S.X) {o : Act Z P B → Bool} {a n : ℕ}
    (h₀ : (pre.via fun c => call (R := Act.Ans RB) (.setup (.inl c))).Calls o n) (h₁ : ∀ i m, o (.admit i m) = false)
    (h₂ : ∀ c, (lift (RB := RB) z c).Calls o a) : (forger z H p wrap pre run).Calls o (n + a * p.calls) := by
  have adm : ∀ l, (admits (Z := Z) (RB := RB) run l).Calls o 0 := fun l => by
    induction l with
    | nil => trivial
    | cons j l ih => exact Prog.Calls.bind (b := 0) (.call_zero (h₁ _ _) 0) fun _ => ih
  refine .bind h₀ fun _ => .bind_le (adm _) (fun _ => .map (.via (o := fun _ => true) (k := a) (fun c => by simpa using h₂ c)
    (Prog.Calls.serve (o := fun _ => true) (mirror_one _) (untilVerdict_count sh _) _))) (by simp)
theorem lift_zero {o : Act Z P B → Bool} (h₁ : ∀ w, o (.hash w) = false) (h₂ : ∀ i y, o (.draw i y) = false)
    (h₃ : ∀ i x, o (.start i x) = false) (h₄ : ∀ i n y, o (.join i n y) = false) (h₅ : ∀ i n y, o (.round i n y) = false)
    (h₆ : ∀ i n y, o (.verdict i n y) = false) (c) : (lift (RB := RB) z c).Calls o 0 := by
  rcases c with h | c
  · exact via_none (fun w => .call_zero (h₁ w) _) _
  · cases c <;> first | trivial | exact .call_zero (by simp [*]) _
theorem lift_one {o : Act Z P B → Bool} (h₁ : ∀ w, o (.hash w) = false) (c) : (lift (RB := RB) z c).Calls o 1 := by
  rcases c with h | c
  · exact (via_none (fun w => .call_zero (h₁ w) _) _).mono zero_le_one
  · cases c <;> first | trivial | exact .call_one _
/-- The parties take one input from the forger. -/
theorem forger_names : Few Act.taken 1 (forger z H p wrap pre run) ∅ := by
  let o : Act Z P B → Bool := fun | .start .. => true | _ => false
  have ho : ∀ c (r : c.Ans RB), (Act.taken c r).isSome → o c := fun c r h => by cases c <;> first | rfl | cases h
  have adm : ∀ l, (admits (Z := Z) (RB := RB) run l).Calls o 0 := fun l => by
    induction l with
    | nil => trivial
    | cons j l ih => exact Prog.Calls.bind (b := 0) (.call_zero rfl 0) fun _ => ih
  have lifted {α : Type} {q : S.Caller α} {T} (h : Few taken 1 q T) : Few (Act.taken (RB := RB)) 1 (q.via (lift z)) T := by
    induction q generalizing T with
    | ret a => exact h
    | draw l k ih => exact fun b => ih b (h b)
    | ask c k ih =>
      show Few _ _ (lift z c >>= fun r => (k r).via (lift z)) T
      by_cases s : ∃ i x, c = .inr (.start i x)
      · obtain ⟨i, x, rfl⟩ := s
        intro r
        cases r <;> exact ih _ (h _)
      · refine .bind ho ?_ fun r => ih r ((h r).mono subset_union_left le_rfl)
        rcases c with w | c
        · exact via_none (fun w => .call_zero rfl _) _
        · cases c <;> first | trivial | exact .call_zero rfl _ | exact absurd ⟨_, _, rfl⟩ s
  refine .bind ho (via_none (fun _ => .call_zero rfl _) _) fun _ => .bind ho (adm _) fun _ => Joined.Proof.few_map (lifted
    (Joined.Proof.few_serve (fun c μ T l hl => ?_) untilVerdict_names _))
  cases c <;> simp only [mirror]
  case start j x u => intro r; cases r <;> exact hl _
  case join | reply | verdict => split <;> first | exact fun _ => hl _ | simpa [Call.taken] using hl _
  all_goals first | exact fun _ => hl _ | simpa [Call.taken] using hl _
/-- The forger keeps to these counts, and it makes no call under a key. -/
theorem forger_keeps (sh : p.prog.Shape S.X) {b n : ℕ} (hb : ∑ k, Z.Y₀.first.count k ≤ b) (le : (1 + b) * p.calls ≤ n) :
    Keeps (forger z H p wrap pre run) ⟨n, n, n, n, 1⟩ ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0⟩ 0 := by
  have low {o : Act Z P B → Bool} (h : ∀ c, o (.setup c) = false) :
      (pre.via fun c => call (R := Act.Ans RB) (.setup (.inl c))).Calls o 0 := via_none (fun _ => .call_zero (h _) _) _
  have one {o : Act Z P B → Bool} (h : ∀ c, o (.setup c) = false) (h₁ : ∀ i m, o (.admit i m) = false) (h₂ : ∀ w, o (.hash w) = false) :
      (forger z H p wrap pre run).Calls o n := (forger_calls sh (low h) h₁ (lift_one h₂)).mono (by nlinarith)
  have zero {o : Act Z P B → Bool} (h : ∀ c, o c → (∃ k x, c = .under k x) ∨ ∃ i n u, c = .clock i n u) :
      (forger z H p wrap pre run).Calls o 0 := by
    have no (c : Act Z P B) (a : ∀ k x, c ≠ .under k x) (b : ∀ i n u, c ≠ .clock i n u) : o c = false := by
      by_contra k
      obtain ⟨_, _, e⟩ | ⟨_, _, _, e⟩ := h c (by simpa using k)
      exacts [a _ _ e, b _ _ _ e]
    exact (forger_calls sh (low fun _ => no _ nofun nofun) (fun _ _ => no _ nofun nofun) (lift_zero (fun _ => no _ nofun nofun)
      (fun _ _ => no _ nofun nofun) (fun _ _ => no _ nofun nofun) (fun _ _ _ => no _ nofun nofun) (fun _ _ _ => no _ nofun nofun)
      fun _ _ _ => no _ nofun nofun)).mono (by simp)
  have under {o : Act Z P B → Bool} (h : ∀ c, o c → ∃ k x, c = .under k x) := zero fun c k => .inl (h c k)
  have asks {o : {A : Mat} → (S.J A).Ask → Bool} := under (o := Act.asks o) fun c k => by cases c <;> first | exact ⟨_, _, rfl⟩ | cases k
  refine ⟨(forger_calls sh (low fun _ => rfl) (fun _ _ => rfl) (a := 1 + b) fun c => ?_).mono (by simpa using le),
    one (fun _ => rfl) (fun _ _ => rfl) fun _ => rfl, one (fun _ => rfl) (fun _ _ => rfl) fun _ => rfl,
    one (fun _ => rfl) (fun _ _ => rfl) fun _ => rfl, ?_, under ?_, asks, under ?_, asks, ?_, under ?_, asks, asks, asks, zero ?_⟩
  · rcases c with h | c
    · exact expand_count (hash := fun w => call (R := Act.Ans RB) (.hash w)) (fun _ => .call_one _) hb h
    · cases c <;> first | trivial | exact (Prog.Calls.call_one _).mono (by omega)
  · exact forger_names
  · intro c k; cases c <;> first | exact ⟨_, _, rfl⟩ | cases k
  · intro c k; cases c <;> first | exact ⟨_, _, rfl⟩ | cases k
  · simpa using Few.of_calls (f := Act.takenUnder) (o := fun | .under .. => true | _ => false)
      (fun c r h => by cases c <;> first | rfl | cases h) (under fun c k => by cases c <;> first | exact ⟨_, _, rfl⟩ | cases k) ∅
  · intro c k; cases c <;> first | exact ⟨_, _, rfl⟩ | cases k
  · intro c k; cases c <;> first | exact .inl ⟨_, _, rfl⟩ | exact .inr ⟨_, _, _, rfl⟩ | cases k
end ExactSeeds.SlotBatch.Joined.Specified.Witness
