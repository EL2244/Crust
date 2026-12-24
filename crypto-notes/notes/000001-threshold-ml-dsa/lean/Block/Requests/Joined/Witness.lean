import Block.Requests.Joined.Proof.PathGame
import Block.Requests.Witness
/-! # The game with lists on the engine can be won

Two honest parties generate a key on the engine, and the forger bets on a fixed signature. The chance is shown to be positive along the path of
`Block.Joined.Path.forges`, on which the key and the matrix are 0 and the hash is constant. No request is played on the engine here. -/
noncomputable section
namespace Block.Listed.Path
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open Block.Joined Block.Joined.Path
open Block.Requests (τ' lists model' toLists bare Strays Twins raise twins_move)
open Block.Witness (caps Relay table com gen oracle look level sig0 mem_pure mem_then mem_true mem_of_eq party)
open Block.Witness.Stops (stopping)
open MoulinUnaided.Many (Sim)
open IdealSigner (Oracle)
set_option linter.unusedSectionVars false
variable [Params] {α β : Type}

/-- The rounds that open the key, and the bet. -/
def rounds (msg : Bytes) : Relay (Forgery τ) := do bet (← keygen) msg
/-- Key generation on the engine, and then these moves in the game with lists. -/
def forger (msg : Bytes) : Player (Forgery τ') := do
  let _ ← session 0 made ⟨0, Witness.key0, 0, 0⟩
  let f := (← ((stopping (rounds msg)).via toLists).via move).getD ⟨⟨default, com⟩, msg, [], 0, fun _ => false⟩
  pure ⟨raise f.origin, f.msg, f.sig⟩
omit [Params] in
/-- **The goal of the claims is no empty event.** -/
def Forges : Prop := ∀ [Params] msg, 0 < forgery caps (Z := pair) (C := ∅) (R := 2) 4 fun _ => forger msg

theorem mem_of_le {p q : Prog Oracle Oracle.Answer Prop} (l : p.Le q) (h : True ∈ (fixed table p).support) : True ∈ (fixed table q).support := by
  have := l.pr (.fixed table)
  rw [Env.Pr, Env.Pr, Env.law_fixed, Env.law_fixed] at this
  exact fun e => h (by rw [e, ENNReal.toReal_zero] at this; exact ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm this ENNReal.toReal_nonneg)).resolve_right (PMF.apply_ne_top _ _))
theorem mem_sim {T : α → β → Prop} {p : Prog Oracle Oracle.Answer α} {q : Prog Oracle Oracle.Answer β} (s : Sim T p q) {b} (h : b ∈ (fixed table q).support) :
    ∃ a ∈ (fixed table p).support, T a b := by
  have := mem_of_le (s.2 (fun y => pure (y = b)) (fun a => pure (T a b)) fun _ _ t => .ret fun e => e ▸ t) (mem_then b h (mem_true rfl))
  rw [show fixed table (Prog.bind p _) = _ from Middle.fixed_bind' table p _] at this
  obtain ⟨a, ha, e⟩ := (PMF.mem_support_bind_iff ..).1 this
  exact ⟨a, ha, of_eq_true ((PMF.mem_support_pure_iff ..).1 e).symm⟩
def naming : Move (scheme caps) → Prop | .ideal _ (.inl (.name ..)) => True | _ => False
/-- Moves that leave the path. -/
def off (x : Move (scheme caps)) : Bool := decide (Strays x ∨ naming x)
/-- The relay reads no notes. -/
def Blind : Relay α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Blind (k b)
  | .ask (.step i n x) k => off (.step i n x) = false ∧ (∀ o l l', k (some (o, l)) = k (some (o, l'))) ∧ ∀ r, Blind (k r)
  | .ask (.oracle z) k => ∀ r, Blind (k r)
  | .ask (.corrupt _) _ => False
  | .ask (.ideal c y) k => off (.ideal c y) = false ∧ ∀ r, Blind (k r)
theorem Blind.bind {p : Relay α} {f : α → Relay β} (h : Blind p) (hf : ∀ a, Blind (f a)) : Blind (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    cases x with
    | step i n y => exact ⟨h.1, fun o l l' => congrArg (Prog.bind · f) (h.2.1 o l l'), fun r => ih r (h.2.2 r)⟩
    | oracle => exact fun r => ih r (h r)
    | corrupt => exact h
    | ideal => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Blind.sim {p : Relay α} (h : Blind p) (live) {bad w r} (H : Twins bad w r) :
    Sim (fun a b => a.1 = b.1 ∧ Twins bad a.2 b.2) (((stopping p).via toLists).serve (gate caps live (model' caps).answer) w)
      ((stopping p).serve (Joined.gate caps live (model caps).answer) r) ∧ ((stopping p).via toLists).Calls isCoin 0 := by
  induction p generalizing w r with
  | ret a => exact ⟨.ret ⟨rfl, H⟩, trivial⟩
  | draw d k ih => exact ⟨.draw _ fun b => (ih b (h b) H).1, fun b => (ih b (h b) H).2⟩
  | ask x k ih =>
    have go (o : off x = false) (b : ∀ r, Blind (k r)) (e : (toLists x).serve (gate caps live (model' caps).answer) w = (toLists x).serve (model' caps).answer w)
        (e' : ∀ F : x.Reply × _ → Prog Oracle Oracle.Answer (Option α × _), F = (fun y => (if Witness.Stops.Missing x y.1 then .ret none else stopping (k y.1)).serve
          (Joined.gate caps live (model caps).answer) y.2) → Joined.gate caps live (model caps).answer x r >>= F = (bare x).serve (model caps).answer r >>= F)
        (c : (toLists x).Calls isCoin 0) : Sim (fun a b => a.1 = b.1 ∧ Twins bad a.2 b.2)
          (((stopping (.ask x k)).via toLists).serve (gate caps live (model' caps).answer) w)
          ((stopping (.ask x k)).serve (Joined.gate caps live (model caps).answer) r) ∧ ((stopping (.ask x k)).via toLists).Calls isCoin 0 := by
      refine ⟨?_, Prog.Calls.bind (a := 0) (b := 0) c fun y => by
        show Prog.Calls _ (Prog.via _ (ite _ _ _)) _
        split_ifs; exacts [trivial, (ih y (b y) H).2]⟩
      show Sim _ (Prog.serve _ (toLists x >>= _) w) (Joined.gate caps live (model caps).answer x r >>= _)
      rw [serve_seq, e, e' _ rfl]
      refine (twins_move H x fun s => by simp [off, s] at o).bind fun ⟨y, w'⟩ ⟨_, r'⟩ ⟨q, H'⟩ => ?_
      obtain rfl : y = _ := q
      dsimp only
      split_ifs; exacts [.ret ⟨rfl, H'⟩, (ih y (b y) H').1]
    rcases x with z | ⟨i, n, x⟩ | _ | ⟨c, y⟩
    · exact go (by simp [off, Strays, naming]) h rfl (fun _ _ => by rw [bare, serve_call]; exacts [rfl, nofun]) ⟨le_rfl, fun _ => trivial⟩
    · have op : Joined.Open caps live (.step i n x) := by
        have := h.1
        rcases x with (_ | _ | ⟨_, _, _, _ | _ | _ | _ | _⟩ | _) | _ <;> first | trivial | simp [off, Strays] at this
      refine go h.1 h.2.2 ?_ (fun F e => ?_) ⟨le_rfl, fun _ => trivial⟩
      · simp only [toLists, serve_map, serve_call]; cases x <;> exact congrArg _ (if_pos trivial)
      · rw [bare, serve_map, serve_call, Joined.gate, if_pos op, bind_map_left, e]
        refine bind_congr fun ⟨y, _⟩ => ?_
        cases y; exacts [rfl, by simp only [Option.map_some, h.2.1 _ _ [], Witness.Stops.Missing, reduceCtorEq]]
    · exact h.elim
    · have := h.1
      rcases c with _ | _ <;> rcases y with (_ | _ | _ | _) | _ | _ | _ | _ | _ <;> first | (simp [off, Strays, naming] at this; done) | skip
      all_goals
        exact go h.1 h.2 (by simp only [toLists, serve_map, serve_call]; first | exact congrArg _ (if_pos trivial) | exact if_pos trivial)
          (fun _ _ => by rw [bare, serve_call]; exacts [congrArg (· >>= _) (if_pos trivial), nofun]) ⟨le_rfl, fun _ => trivial⟩
theorem blind_rounds (msg) : Blind (rounds msg) := by
  have g (i x) (h : off (.step i 0 x) = false) : Blind (go i 0 x) := ⟨h, fun _ _ _ => rfl, fun _ => trivial⟩
  have m (i y) : off (.step i 0 (.inr y)) = false := by simp [off, Strays, naming]
  have l (y) (h : off (.ideal none (.inr (.inr y))) = false) : Blind (look y) := ⟨h, fun _ => trivial⟩
  have r (x L) (h : ∀ i, off (.step i 0 x) = false) : Blind (Joined.Path.round 0 x ⟨0, gen, none, L⟩) :=
    (g _ _ (h _)).bind fun _ => (g _ _ (h _)).bind fun _ => (l _ (by simp [off, Strays, naming, Place.at])).bind fun _ => trivial
  have v (x p) : Blind (vow 0 x p) := (g _ _ (m ..)).bind fun _ => (g _ _ (m ..)).bind fun _ => (l _ (by simp [off, Strays, naming])).bind fun _ =>
    (l _ (by simp [off, Strays, naming])).bind fun _ => (g _ _ (m ..)).bind fun _ => (g _ _ (m ..)).bind fun _ => trivial
  have k : Blind keygen := (r _ _ fun _ => by simp [off, Strays, naming]).bind fun _ => (r _ _ fun _ => m ..).bind fun _ => (v ..).bind fun _ =>
    (r _ _ fun _ => m ..).bind fun _ => (v ..).bind fun _ => .bind ((g _ _ (m ..)).bind fun _ => (g _ _ (m ..)).bind fun _ => trivial) fun _ => trivial
  exact k.bind fun _ _ _ _ _ => trivial
omit [Params] in
theorem forges : Forges := fun msg => chance_pos (win := (model' caps).bearing.unanswered 4) (by
  obtain ⟨e, l, w, he, h1, -, hl, u, hw, go⟩ := leads_passed (t := made) ⟨fun _ h => by cases h; exact on_eq ▸ le_rfl, trivial⟩ nofun on_eq
    (w₀ := ⟨[], [], [], []⟩) (ts := ∅) (κ := 0) ⟨nofun, nofun, nofun, le_rfl⟩ id (fun _ => two_pos) (show 0 + 2 ≤ 4 by decide)
  obtain ⟨f, hf, x, K⟩ := keyed ⟨0, Witness.key0, 0, 0⟩ he (h1 rfl)
  have go := go ⟨0, Witness.key0, 0, 0⟩ (fun _ _ => False) [] 0 (fun _ g => g = (start caps pair ∅ 2).2.1.1) _ f two_pos nofun (fun _ _ _ _ => id) rfl
    (by rintro _ rfl; rw [task_made]; exact ⟨rfl, by erw [name0]; simp⟩) hf
  refine go.then ?_
  rintro _ _ ⟨rfl, _, _, rfl, q, rfl⟩
  obtain rfl := q nofun
  simp only [entered, task_made, start, name0]
  let b : Prep := { Prep.empty with named := update Prep.empty.named 0 (some (gen, ⟨0, 0, 0, 0, 0, 0, 0⟩)), count := (1, 0, 0), drawn := update Prep.empty.drawn 0 (some f) }
  let r : Config (scheme caps) := ⟨⟨(), []⟩, fun _ => .init, (b, 0), .init _⟩
  have can (live) : Can live (rounds msg) r fun f c => True ∈ (fixed table ((model caps).unanswered 4 f c)).support := by
    refine (can_keygen K (one (x := x) (k := level) (a := (0 : Tn)) msg) rfl (N := ⟨0, 0, 0, 0, 0, 0, 0⟩) (by simp [b]) (by simp [b]) rfl
      ⟨⟨funext fun i => by simp [r, Log.Corrupt, clean], fun _ _ _ => by simp [r, Log.Started], fun _ _ _ => by simp [r, Log.Noted]⟩, rfl, rfl⟩).then ?_
    rintro _ g ⟨rfl, B, -, A⟩
    have T := A.told
    have new : (model caps).New g.log g.log.Answered true 4 ⟨hold x, msg, sig0 0⟩ := fun h l ⟨r, _, e, _⟩ => by
      obtain rfl := line T l
      refine absurd e (not_le.2 (bears fun y p => p.elim (fun ⟨y, p⟩ => ?_) (· (honest T _ _))).1)
      obtain ⟨n, -, p⟩ := party.1 p; simpa using (T.noted ..).1 p
    refine (can_oracle _).then ?_; rintro _ _ ⟨rfl, rfl⟩
    refine (can_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).then ?_; rintro _ _ ⟨-, rfl⟩
    refine (can_oracle _).then ?_; rintro _ c ⟨rfl, rfl⟩
    exact .pure (mem_then True (mem_then True (mem_of_eq (fixed_verify _ 0)) (mem_true ⟨trivial, protects T (by simp) (by simp) _⟩))
      (mem_true ⟨trivial, new⟩))
  let live : Lives := update (fun _ _ => False) 0 (Live made (Layout.opened e.told))
  obtain ⟨a, c, hr, win⟩ := can live
  have H : Twins clean (⟨⟨(), (∅ : Finset ℕ).toList.map .corrupt⟩, fun _ => (.init, fun _ => none), (b, 0), .init _⟩ : Config (lists caps)) r :=
    ⟨⟨by funext; simp [Log.Corrupt, clean], by funext; simp [r, Log.Corrupt, clean]⟩, fun _ => rfl, ⟨rfl, ⟨fun _ _ _ => (ite_self _).symm, fun _ _ => rfl,
      fun _ _ => rfl, rfl, fun _ => rfl, fun _ => rfl⟩, rfl⟩, fun _ => ⟨⟨nofun, nofun⟩, nofun⟩, by simp [r, Log.Started], by simp [r, Log.Started], by simp [r, Log.Noted]⟩
  obtain ⟨s, q⟩ := (blind_rounds msg).sim _ H
  obtain ⟨⟨_, c'⟩, m, rfl, H'⟩ := mem_sim s hr
  refine Leads.then (P := fun y t => y = some a ∧ t.2.2.1.1 = c') ⟨(some a, 0, w, (c', live), l ++ []), ?_, rfl, rfl⟩ ?_
  · erw [serve_move q, fixed_map']; exact (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩
  · rintro _ t ⟨rfl, rfl⟩
    exact .pure (mem_of_le (Refused.Proof.unanswered_paired _ 4 _ _).le (mem_of_le (H'.wins a) win)))
end Block.Listed.Path
