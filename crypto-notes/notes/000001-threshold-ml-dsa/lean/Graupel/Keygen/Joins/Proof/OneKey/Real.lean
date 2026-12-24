import Graupel.Keygen.Joins.Proof.OneKey.RealKeys
/-! # The game is the real exchange around the program that leaves it open -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Links.Joins.OneKey
open Classical Function Common Common.Channels Whole MoulinUnaided MoulinUnaided.EngineWire _root_.Graupel.Keygen.Joins
open MoulinUnaided.Joined (serve_calls via_calls serve_hosts)
open Moulin.Engine (Top Crs)
open Program (rules)

variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {α β K₀ P Z : Type} {κ : Capsule K₀}
  {σ : Slots} {F : Opener κ σ P J.late.Hist α} {Q : ℕ} (L : Limits) (n : ℕ) [AddCommGroup Key]
  (party : Fin σ.U → Fin N) (G : K₀ → Written.Input (OnKem.format J) κ → Key) {H : K₀ → P × Fin σ.U × κ.CT → Key} (w : Drawn κ σ)

/-! ## The two hosts -/
variable (loads F Q H) in
abbrev Opened (Z : Type) := Named.Open (Own.Later J loads (real F H) Q) J.engine (Crossed.Asks.Ans J.plan κ σ Z Key)
variable (loads F Q H) in
def out : (y : Oracle ⊕ Channels.Public κ σ P) → Opened loads F Q H (Sender J κ ⊕ P) (Two Oracle.Ans (Exchanged κ σ P) y)
  | .inl z => .ask (.inl (.inl (.inl (.inl z)))) .ret | .inr y => relabeled .inr (fun y => .ask (.inr (.inl (.inl y))) .ret) y
def served (s : Crs (Program.setup T N C R)) : (x : Own.Ask J loads (real F H) Q (Crossed.Asks J.plan κ σ (Sender J κ))) →
    Own.State J loads (real F H) Q → Opened loads F Q H (Sender J κ ⊕ P) (x.Ans (Crossed.Asks.Ans J.plan κ σ (Sender J κ) Key) × Own.State J loads (real F H) Q)
  | .inl (.inl (.base (.inl (.later x)))), ((w, ((m, o, g, k), l), e), p) =>
      (fun r => (some r.1, (w, ((m, o, r.2, k), l), e), p)) <$> (F.answer x g).via (out loads F Q H)
  | .inl x, u => Own.host (RX := Crossed.Asks.Ans J.plan κ σ (Sender J κ ⊕ P) Key) J loads (real F H) Q L n s (.inl x) u
  | .inr (.inl y), u => (·, u) <$> relabeled .inl (fun y => .ask (.inr (.inl (.inl y))) .ret) y
  | .inr (.inr y), u => (·, u) <$> .ask (.inr (.inl (.inr y))) .ret
/-- The later game's own calls, on the real keys. -/
theorem own_calls {h : (y : Oracle ⊕ Channels.Public κ σ P) → Drawn κ σ → Prog Oracle Oracle.Ans (Two Oracle.Ans (Exchanged κ σ P) y × Drawn κ σ)}
    {g : (z : Oracle) → Opened loads F Q H (Sender J κ) z.Ans} (a : ∀ z t, h (.inl z) t = (·, t) <$> call z)
    (b : ∀ y t, h (.inr y) t = pure (opens H t y, t)) (c : ∀ z, g z = .ask (.inl (.inl (.inl (.inl z)))) .ret)
    (p : Prog (Oracle ⊕ Channels.Public κ σ P) (Two Oracle.Ans (Exchanged κ σ P)) β) (t) :
    ((p.serve h w).via g).serve (floor loads F Q party G H w (one party G)) t =
      (fun r => ((r.1, w), r.2)) <$> (p.via (out loads F Q H)).serve (floor loads F Q party G H w (two party G H)) t := by
  obtain rfl := funext c
  induction p generalizing t with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b t)
  | ask x k ih =>
    rw [Prog.serve]
    rcases x with z | y
    · rw [a]; exact congrArg (Prog.ask _) (funext fun r => ih r t)
    · rw [b]; rcases y with _ | _ | _ <;> exact ih _ t
def lifted (u : Own.State J loads (real F H) Q × Gate J κ σ) : Own.State J loads (real F H) Q × Gate J κ σ :=
  (((u.1.1.1, keyed (onKeys F H w) u.1.1.2), u.1.2), u.2)
theorem expected_eq (k a d) (f : Fin N → Key) (l : List (Fin N)) (t) :
    (l.mapM fun j => (· = f j) <$> Own.expected J loads (real F H) Q k a j d).serve (floor loads F Q party G H w (one party G)) t =
      (l.mapM fun j => (· = f j) <$> Own.expected J loads (real F H) Q k a j d).serve (floor loads F Q party G H w (two party G H)) t := by
  induction l generalizing t with
  | nil => rfl
  | cons j l ih =>
    have e (t) : (Own.expected J loads (real F H) Q k a j d).serve (floor loads F Q party G H w (one party G)) t =
        (Own.expected J loads (real F H) Q k a j d).serve (floor loads F Q party G H w (two party G H)) t := by
      unfold Own.expected; dsimp only; split_ifs
      · rfl
      · simp only [Prog.serve, floor_read]
    simp only [List.mapM_cons, serve_seq, serve_map, serve_pure, e, ih]
attribute [local irreducible] Named.lines in
theorem step_same (s : Crs (Program.setup T N C R)) (x) (u : Own.State J loads (real F H) Q × Gate J κ σ) :
    ((fun r => (r.1.1, r.1.2, r.2)) <$> (Own.host J loads (real F H) Q L n s x (lifted w u).1).serve (floor loads F Q party G H w (one party G))
      (lifted w u).2).Same ((fun r => (r.1, lifted w r.2)) <$> (fun r => (r.1.1, r.1.2, r.2)) <$>
        (served L n s x u.1).serve (floor loads F Q party G H w (two party G H)) u.2) := by
  obtain ⟨⟨⟨v, k⟩, p⟩, t⟩ := u
  have net (x) (h : ∀ v, x ≠ .inl (.base (.inl (.later v)))) : ((fun r => (r.1.1, r.1.2, r.2)) <$> ((fun r => (r.1, r.2, p)) <$>
      Named.host J.wider (rules T N C R n) L s (Own.Later J loads (real F H) Q) (.inl x) (v, keyed (onKeys F H w) k)).serve
        (floor loads F Q party G H w (one party G)) t).Same ((fun r => (r.1, lifted w r.2)) <$> (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((fun r => (r.1, r.2, p)) <$> Named.host J.wider (rules T N C R n) L s (Own.Later J loads (real F H) Q) (.inl x) (v, k)).serve
        (floor loads F Q party G H w (two party G H)) t) := by
    rw [serve_map, serve_map, Functor.map_map, Functor.map_map, Functor.map_map]
    exact ((net_same L n party G w (fun _ _ => rfl) s x h v k t).map _).trans (.of_eq (Functor.map_map ..))
  rcases x with ((y | _ | _ | _ | ⟨c, _, tags⟩ | _ | _) | _) | (y | ⟨a, b, c, d⟩)
  case inl.inl.base =>
    rcases y with (y | y | ⟨z, y | y | y | ⟨i, ⟨_, _, _, _⟩ | ⟨_, _, _⟩⟩⟩ | y) | y
    case inl.name => exact .refl _
    case inl.within.inr.inr.inr.begin =>
      simp only [served, Own.host, lifted]
      cases p (z, i)
      exacts [.refl _, net _ nofun]
    case inl.later =>
      obtain ⟨⟨⟨m, o, g, k⟩, l⟩, e⟩ := k
      refine .of_eq ?_
      dsimp only [lifted]
      rw [host_later, served, serve_map]
      show _ <$> Prog.serve _ (_ <$> Prog.via _ (_ <$> (F.answer y g).serve _ w)) t = _
      erw [via_map, serve_map, serve_map, own_calls party G w (fun _ _ => rfl) (fun _ _ => rfl) fun _ => rfl]
      simp only [Functor.map_map]; rfl
    all_goals exact net _ nofun
  case inl.inl.pass =>
    refine .of_eq ?_
    simp only [served, Own.host, lifted]
    rcases v.2.2.1.runs[c]? with _ | a
    · rfl
    dsimp only
    rcases (a.kept.bind fun y => y.out.map (y, ·)) with _ | ⟨_, _⟩
    · rfl
    dsimp only
    by_cases z : a.dg.1.to = none ∧ a.dg.1.old = Finset.univ ∧ p (nameOf a.dg, Fin.ofNat 128 a.party) = none
    swap; · erw [if_neg z, if_neg z]; rfl
    erw [if_pos z, if_pos z, serve_seq, serve_seq, expected_eq]
    refine (_root_.map_bind ..).trans (Eq.trans (congrArg _ (funext fun r => ?_)) ((congrArg _ (_root_.map_bind ..)).trans (_root_.map_bind ..)).symm)
    by_cases y : ∀ ok ∈ r.1, ok
    · erw [if_pos y, if_pos y]; rfl
    · erw [if_neg y, if_neg y]; rfl
  case inr.inl => rcases y with _ | _ | _ <;> exact .refl _
  case inr.inr =>
    refine .of_eq ?_
    simp only [served, Own.host, Named.host, lifted, serve_map, Prog.serve, floor, Own.outward, Crossed.gate]
    split_ifs <;> rfl
  all_goals exact net _ nofun

/-! ## The claims -/
def started (g : (real F H).S) {Z : Type} (h : (s : Crs (Program.setup T N C R)) → (x : Own.Ask J loads (real F H) Q (Crossed.Asks J.plan κ σ (Sender J κ))) →
    Own.State J loads (real F H) Q → Opened loads F Q H Z (x.Ans (Crossed.Asks.Ans J.plan κ σ (Sender J κ) Key) × Own.State J loads (real F H) Q))
    (last : α → Own.State J loads (real F H) Q → Opened loads F Q H Z Prop) (A : Adversary loads F Q H) : Opened loads F Q H Z Prop := do
  let s ← constants
  let r ← (A ((), s)).serve (h s) ((Program.Fixed.start L s, ((J.late.neN.default, none, g), []), []), fun _ => none)
  last r.1 r.2
def lastOne (a : α) (t : Own.State J loads (real F H) Q) : Opened loads F Q H (Sender J κ) Prop :=
  (· = true) <$> ((Own.Later J loads (real F H) Q).last a t.1.2).via fun y => .ask (.inl y) .ret
def lastTwo (a : α) (t : Own.State J loads (real F H) Q) : Opened loads F Q H (Sender J κ ⊕ P) Prop := let u := t.1.2.1
  (fun b => u.1.2.1.isSome ∧ b ∨ Twice N C u.2) <$> (F.last a u.1.2.2.1).via (out loads F Q H)
theorem last_eq (a) (u : Own.State J loads (real F H) Q × Gate J κ σ) :
    (lastOne a (lifted w u).1).serve (floor loads F Q party G H w (one party G)) u.2 =
      (lastTwo a u.1).serve (floor loads F Q party G H w (two party G H)) u.2 := by
  obtain ⟨⟨⟨v, ⟨⟨m, o, g, k⟩, l⟩, e⟩, p⟩, t⟩ := u
  show Prog.serve _ (_ <$> Prog.via _ (_ <$> _ <$> Prog.via _ (Prod.fst <$> (F.last a g).serve _ w))) t = Prog.serve _ (_ <$> _) t
  erw [via_map, via_map, via_via, via_map, serve_map, serve_map, serve_map, serve_map, serve_map, own_calls party G w (fun _ _ => rfl) (fun _ _ => rfl) fun _ => rfl]
  simp only [Functor.map_map, decide_eq_true_eq]; rfl
variable [Fintype K₀] [Inhabited K₀] (A : Adversary loads F Q H)
omit [Fintype K₀] [Inhabited K₀] in
attribute [local irreducible] constants Own.host in
theorem played_eq : played L n party G A = sample drawAll >>= fun w => (Crossed.gated party (named (started L (F.init, w)
    (Own.host J loads (real F H) Q L n) lastOne A))).via (answers party G w (one party G)) := by
  refine congrArg (_ >>= ·) (funext fun w => congrArg (Prog.via · _) (funext ?_))
  rintro ((y | y) | ⟨⟨s, b⟩, p, stored, x⟩) <;> rfl
omit [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] in
attribute [local irreducible] constants Own.host in
theorem reading_eq : reading L n A = named (started L (real F H).init (served L n) lastTwo A) := by
  have o {h : (y : Oracle ⊕ Channels.Public κ σ P) → Opened loads F Q H (Sender J κ ⊕ P) (Two Oracle.Ans (Exchanged κ σ P) y)}
      (a : ∀ z, h (.inl z) = out loads F Q H (.inl z)) (b : ∀ z, h (.inr z) = out loads F Q H (.inr z)) : h = out loads F Q H :=
    funext fun | .inl z => a z | .inr z => b z
  refine congrArg named (congrArg (constants >>= ·) (funext fun s => congrArg₂ (· >>= ·) (congrArg ((A ((), s)).serve · _) (funext₂ ?_))
    (funext fun r => ?_)))
  · rintro (((((_ | _ | _ | x) | _) | _ | _ | _ | _ | _ | _) | _) | (_ | _)) ⟨⟨_, ⟨⟨_, _, g, _⟩, _⟩, _⟩, _⟩
    case inl.inl.base.inl.later => exact congrArg (fun h => _ <$> (F.answer x g).via h) (o (fun _ => rfl) fun _ => rfl)
    all_goals rfl
  · exact congrArg (fun h => _ <$> (F.last r.1 r.2.1.2.1.1.2.2.1).via h) (o (fun _ => rfl) fun _ => rfl)
omit [Fintype K₀] [Inhabited K₀] in
attribute [local irreducible] constants Own.host served in
theorem played_same : (played L n party G A).Same (Crossed.real party (joint party G H) J.prf J.flat (reading L n A)) := by
  have e : Crossed.real party (joint party G H) J.prf J.flat (reading L n A) = sample drawAll >>= fun w =>
      (Crossed.gated party (reading L n A)).via (answers party G w (two party G H)) := by
    refine congrArg (_ >>= ·) (funext fun w => congrArg (Prog.via · _) (funext ?_))
    rintro ((y | _ | _ | _) | ⟨⟨s, b⟩, p, stored, x⟩) <;> rfl
  rw [e, played_eq, reading_eq]
  refine .right _ fun w => ?_
  rw [gated_named, gated_named]
  unfold started
  rw [serve_seq, serve_seq, Join.constants_serve, Join.constants_serve, bind_map_left, bind_map_left]
  refine .map (.right _ fun s => ?_) _
  dsimp only
  rw [serve_seq, serve_seq, serve_serve_pair, serve_serve_pair, bind_map_left, bind_map_left]
  refine ((serve_alike (lifted w) (step_same L n party G w s) (A ((), s)) (((_, ((_, none, (real F H).init), []), []), fun _ => none), _)).left _).trans
    (.of_eq ?_)
  rw [bind_map_left]
  exact congrArg _ (funext fun r => last_eq party G w r.1 r.2)
omit [Fintype K₀] [Inhabited K₀] in
theorem coins_floor (y t) : Law.Calls Sum.isRight (floor loads F Q party G H w (one party G) y t) (Own.coinO y).toNat := by
  have use (b x) (t : Gate J κ σ) {γ : Type} (f : Broad × Gate J κ σ → γ) (k) : Law.Calls Sum.isRight
      (((Crossed.gate (O := Outer J) (RO := Outer.Ans) (Z := Sender J κ) (K := Key) party (.inr (b, x)) t).bind fun r => .ret (f r)).via
        (answers party G w (one party G))) k := by
    simp only [Crossed.gate]; split <;> exact trivial
  rcases y with (z | y | y) | (y | ⟨s, a, u, c⟩) | y
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact use _ _ t _ _
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact trivial
  · by_cases f : Crossed.Free party t.1 s a u <;> simp only [floor, Own.outward, Prog.serve, Crossed.gate, f, if_true, if_false] <;> exact trivial
  · exact use _ _ t _ _
omit [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] in
attribute [local irreducible] constants Own.host in
theorem coins_started {M} (h : ∀ y, Law.Calls (Join.wide Own.moveMark) (A y) M) (g) :
    Law.Calls Own.coinO (started L g (Own.host J loads (real F H) Q L n) lastOne A) M :=
  Hop.calls_le (EngineWire.Apart.constants_free _).law (fun s => Hop.calls_le (m := 0) (serve_calls (Own.coins_host L n s) (h _) _)
    (fun _ => Law.calls_map.2 (Own.coins_left (Law.calls_map.2 (Law.calls_map.2 (Own.coins_public ..))))) le_rfl) (Nat.zero_add _).le
omit [Fintype K₀] [Inhabited K₀] in
attribute [local irreducible] started floor named answers Crossed.gated in
theorem coins_played {qH q₂ M m q₁} (b : Bounded A qH q₂ M m q₁) : Law.Calls Sum.isRight (played L n party G A) M := by
  rw [played_eq]
  refine Hop.calls_le (m := M) (n := 0) (fun _ _ => trivial) (fun w => ?_) (Nat.zero_add _).le
  rw [gated_named]
  exact Law.calls_map.2 (serve_calls (coins_floor party G w) (coins_started L n A b.moves _) _)
omit [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] in
attribute [local irreducible] played reading Crossed.real Law.Calls Prog.Same in
theorem reals : Reals := fun _ _ _ _ _ _ _ _ _ _ _ _ _ L n _ _ _ party G _ A =>
  ⟨played_same L n party G A, fun _ _ _ _ _ b => coins_played L n party G A b⟩
end Graupel.Keygen.Links.Joins.OneKey
