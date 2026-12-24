import Refine.AllLive.Proof.Game.Deal
import Refine.AllLive.Proof.Game.Coins
import Refine.AllLive.Proof.Pack
import Common.Hops.Proof.LawVal
import Common.Hops.Proof.Basic
import Common.Tools.Prog
/-! # From single moves to the whole game on one table, and the counts of the front -/
noncomputable section
namespace AllLive.Tie
open Classical Function Aeneas Aeneas.Std Result Rust all_live
open Common hiding fixed
open AllLive (Row Record Signer Stage State Req Ora Room answer shown merged rows deal encapsulate load commit reveal flag
  respond)
variable {Y : Setup} {α β : Type}

/-! ## The verdict -/
theorem keyIn_record (g : Y.Tables) (rec : Record Y.r) :
    keyIn g (recordBytes Y.r rec) = ⟨rec.rho, g (.inr (.expandA rec.rho)), rec.t1⟩ := by
  have e1 : part (recordBytes Y.r rec) 3 32 = rec.rho := by
    refine List.ofFn_injective ?_
    have l : (bs rec.rho).length = 32 := List.length_ofFn
    obtain ⟨rest, e⟩ : ∃ rest, recordBytes Y.r rec = rowName Y.r ++ (bs rec.rho ++ rest) :=
      ⟨_, by rw [recordBytes, headBytes_form, List.append_assoc, List.append_assoc, List.append_assoc]⟩
    refine (bs_part _ 3 32 (by rw [e, List.length_append, List.length_append, l]; exact Nat.add_le_add_left (Nat.le_add_right _ _) 3)).trans ?_
    rw [e, List.drop_left' (show (rowName Y.r).length = 3 from rfl), List.take_left' l]
  let f (p : ℕ) : ℕ := if h : p < 6 * 256 then (rec.t1 ⟨p, h⟩).val else 0
  have e2 : ∃ rest, (recordBytes Y.r rec).drop 35 = packed 10 6 f ++ rest := by
    refine ⟨bitPack 13 (fun i => (4096 - rec.t0 i).toNat) ++ each rec.digests, ?_⟩
    rw [recordBytes, headBytes_form, List.append_assoc, List.append_assoc, List.drop_left' (by rw [List.length_append, List.length_ofFn]; rfl), packed]
    exact congrArg (fun v => bitPack 10 v ++ _) (funext fun i => by simp only [f, dif_pos i.isLt])
  obtain ⟨rest, e2⟩ := e2
  rw [keyIn, e1]
  refine congrArg (PK.mk _ _) (funext fun i => ?_)
  rw [← Nat.add_zero 35, ← unpackAt_drop, e2, unpackAt_packed 10 6 f (fun p hp => by simp only [f, dif_pos hp]; exact (rec.t1 _).isLt) _ _ i.isLt]
  simp [f]
theorem verdict_law {R : Links Y.r} {s t m} {g : Y.Tables} (h : Sim g R s t m) (o : Bytes × Bytes × Bytes) :
    Common.fixed g (AllLive.verdict (G := Y.G) (o.1, o.2.1, Fips204.decodeSig o.2.2) m) = PMF.pure (decide (Wins g o s)) := by
  have hd := h.dealt
  unfold AllLive.verdict Wins
  generalize s.record = b, m.dealt = d at hd
  cases hd with
  | none => simp [h.sound, fixed_pure]
  | some k =>
    simp only [h.sound, Bool.false_eq_true, false_or, Option.mem_def, Option.some.injEq, exists_eq_left', k.1, keyIn_record, h.bound]
    rfl

/-! ## The run -/
theorem returned_ok (x : α) : returned (ok x) = some x := by
  have h : ∃ a, (ok x : Result α) = ok a := ⟨x, rfl⟩
  rw [returned, dif_pos h]; exact congrArg some (Result.ok_injective h.choose_spec).symm
variable (K : Calls Y) (g : Y.Tables) {R : Links Y.r} (d : Y.Dealings) (seeds : Y.r.Party → Dig) (raw : Dig) (coins : Coins Y)
theorem run_same (hf : ∀ y, @Follows Y (K.X g d) R g seeds raw coins y) (F : α → Play Y → PMF β) (F' : α → Kept Y → PMF β)
    (hF : ∀ a s t m, Sim g R s t m → F a s = F' a (seeds, coins, m)) (p : Prog (Ora Y.r Y.φ.kem ⊕ Move Y) (Replies Y) α) :
    ∀ s t m, Sim g R s t m → (lawWith (host K g d seeds raw) p s).bind (fun z => F z.1 z.2) =
      (below g (p.serve (front (shown (G := Y.G) (ekOf seeds))) t) (seeds, coins, m)).bind fun z => F' z.1.1 z.2 := by
  induction p with
  | ret a => exact fun s t m h => (PMF.pure_bind _ _).trans ((hF a s t m h).trans
      (PMF.pure_bind ((a, t), seeds, coins, m) fun z : (α × Notes Y.r) × Kept Y => F' z.1.1 z.2).symm)
  | draw l k ih =>
    intro s t m h
    exact (PMF.bind_bind _ _ _).trans ((congrArg l.bind (funext fun b => ih b s t m h)).trans (PMF.bind_bind _ _ _).symm)
  | ask x k ih =>
    intro s t m h
    rw [lawWith, Prog.serve, below_bind, PMF.bind_bind, PMF.bind_bind]
    cases x with
    | inl z =>
      rw [show below g (front (shown (G := Y.G) (ekOf seeds)) (.inl z) t) (seeds, coins, m) = PMF.pure ((g z, t), seeds, coins, m) from rfl,
        PMF.pure_bind]
      exact (PMF.pure_bind _ _).trans (ih (g z) s t m h)
    | inr y =>
      obtain ⟨b, e, hb⟩ := hf y s t m h
      rw [e, host, PMF.monad_map_eq_map, PMF.bind_map, PMF.bind_map]
      refine congrArg _ (funext fun f => ?_)
      obtain ⟨s', es, hs⟩ := hb f
      simp only [comp_def, es, returned_ok, Option.getD_some]
      exact ih _ s' _ _ hs
/-- The verdict of the model's game. -/
abbrev judged (o : AllLive.Output) (m : State Y.G) : PMF Bool := Common.fixed g (AllLive.verdict o m)
theorem game_play (A : AllLive.Adversary Y.G) : Common.fixed g ((AllLive.game Y.G).play A) =
    (unif (Y.r.Party → Dig)).bind fun seeds => (unif Dig).bind fun s =>
      ending g seeds (judged g) (A (shown (G := Y.G) (ekOf seeds))) (fun _ => s) State.start := by
  unfold AllLive.game
  rw [Hop.play_on]
  generalize hh : (fun x s => _ : (y : Ora Y.r Y.φ.kem ⊕ Req Y.G) → (Y.r.Party → Dig) × Dig × State Y.G →
    Y.G.Code (AllLive.Reply Y.G y × (Y.r.Party → Dig) × Dig × State Y.G)) = h
  refine congrArg (unif _).bind (funext fun seeds => congrArg (unif _).bind (funext fun s => ?_))
  show Common.fixed g (Prog.bind ((A (shown (G := Y.G) (ekOf seeds))).serve h (seeds, s, State.start)) fun r => AllLive.verdict r.1 r.2.2.2) = _
  generalize A _ = p, State.start = m
  induction p generalizing m with
  | ret a => exact (ending_ret g seeds (judged g) a _ m).symm
  | draw l k ih => rw [ending_draw]; exact congrArg l.bind (funext fun b => ih b m)
  | ask x k ih =>
    subst hh
    rcases x with z | x
    · exact ih _ m
    · rw [ending_ask, Prog.serve, Prog.bind_assoc, fixed_bind', Hop.fixed_map, PMF.bind_map]
      exact congrArg _ (funext fun y => ih _ _)
theorem played_eq (M : ∀ d, ∃ R, Claims (X := K.X g d) Y.φ (K.O g d) R) (hr : Y.r ∈ rows) (B : Y.Dealings → Player Y) :
    played K B g = ((unif (Y.r.Party → Dig)).bind fun seeds => (unif Dig).bind fun raw => (unif Y.Dealings).bind fun d =>
      ending g seeds (judged g) (toModel (B d) (shown (G := Y.G) (ekOf seeds))) (d raw) State.start) true := by
  rw [played]
  refine congrArg (fun p : PMF Bool => p true) (congrArg (unif _).bind (funext fun seeds => congrArg (unif _).bind (funext fun raw =>
    congrArg (unif _).bind (funext fun d => ?_))))
  let _ := K.X g d
  have hg := K.tables g d
  obtain ⟨R, M⟩ := M d
  obtain ⟨own, eo, ho⟩ := enrolled_ok M seeds
  rw [eo, returned_ok, Option.elim_some, show (fun i => if i ∈ Y.C then none else some (bytes (own i).val)) =
    fun i => (shown (G := Y.G) (ekOf seeds) i).map bs from funext fun i => by
      unfold AllLive.shown
      split
      · rfl
      · exact congrArg some (ho i)]
  refine (run_same K g (R := R Y.r) d seeds raw (d raw) (fun y => ?_) (fun o s => PMF.pure (decide (Wins g o s)))
    (fun o k => Common.fixed g (AllLive.verdict (G := Y.G) (o.1, o.2.1, Fips204.decodeSig o.2.2) k.2.2))
    (fun o s t m h => (verdict_law h o).symm) _ ⟨false, none, fun _ => none, [], [], false⟩ ⟨false, none, fun _ => false, [], []⟩ State.start
    ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, rfl, rfl, .none, rfl, fun _ => .none, fun _ => rfl, rfl, rfl, fun _ => trivial⟩).trans ?_
  · cases y
    exacts [follows_deal M hr hg _ _ _ (congrFun (K.dealings g d) raw).symm _, follows_load M hr hg _ _ _ _ _,
      follows_commit M hr hg _ _ _ _, follows_reveal M hr hg _ _ _ _ _ _ _, follows_flag M hr hg _ _ _ _ _, follows_respond M hr hg _ _ _ _ _]
  · symm
    show PMF.bind (below g (Prog.bind _ _) _) _ = _
    rw [below_bind, PMF.bind_bind]
    exact congrArg _ (funext fun _ => PMF.pure_bind _ _)
theorem wins_eq (M : ∀ d, ∃ R, Claims (X := K.X g d) Y.φ (K.O g d) R) (hr : Y.r ∈ rows)
    (A : Player Y) : wins K A g = Common.fixed g ((AllLive.game Y.G).play (toModel A)) true := by
  rw [game_play, wins, played_eq K g M hr]
  refine congrArg (fun p : PMF Bool => p true) (congrArg (unif _).bind (funext fun seeds => ?_))
  simp only [fun raw => unif_at raw fun e : Coins Y => ending g seeds (judged g) (toModel A (shown (G := Y.G) (ekOf seeds))) e State.start,
    once, PMF.bind_const]

/-! ## Counts -/
theorem calls_serve {Q Q' σ : Type} {V : Q → Type} {V' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}
    {h : (x : Q) → σ → Prog Q' V' (V x × σ)} (hh : ∀ x s, Law.Calls o' (h x s) (o x).toNat) (p : Prog Q V α) :
    ∀ n s, Law.Calls o p n → Law.Calls o' (p.serve h s) n := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw l k ih => exact fun n s c b hb => ih b n s (c b hb)
  | ask x k ih => exact fun n s c => Hop.calls_le (hh x s) (fun r => ih r.1 _ r.2 (c.2 r.1)) (by have := c.1; omega)
/-- A host that answers an oracle call by one call and a move by c calls at most. -/
theorem calls_both {Q Q' σ : Type} {V : Q → Type} {V' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {c : ℕ}
    {h : (x : Q) → σ → Prog Q' V' (V x × σ)} (hh : ∀ x s, Law.Calls o' (h x s) (if o x then 1 else c)) (p : Prog Q V α) :
    ∀ n m s, Law.Calls o p n → Law.Calls (!o ·) p m → Law.Calls o' (p.serve h s) (n + c * m) := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => trivial
  | draw l k ih => exact fun n m s a b z hz => ih z n m s (a z hz) (b z hz)
  | ask x k ih =>
    intro n m s a b
    refine Hop.calls_le (hh x s) (fun r => ih r.1 _ _ r.2 (a.2 r.1) (b.2 r.1)) ?_
    have a1 := a.1; have b1 := b.1
    cases e : o x <;> simp only [e] at a1 b1 ⊢
    · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp at b1; omega⟩
      simp [Nat.mul_succ]; omega
    · simp at a1 ⊢; omega
theorem front_requests (ek) (y : Ora Y.r Y.φ.kem ⊕ Move Y) (t) : Law.Calls (!·.isLeft) (front ek y t) (!y.isLeft).toNat := by
  rcases y with z | _ | _ | _ | _ | _ | _ <;> simp only [front] <;> (repeat' split) <;>
    first | trivial | exact ⟨le_rfl, fun _ => trivial⟩ | refine ⟨le_rfl, fun r => ?_⟩
  · cases r; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  · cases r; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · cases r
    · show Law.Calls _ (_ <$> Common.each _ _) 0
      refine Law.calls_map.2 (Law.calls_mono (Hop.calls_each (n := 0) fun _ => ?_) le_rfl)
      exact ⟨le_rfl, fun _ => trivial⟩
    · trivial
theorem front_oracles (hN : 1 ≤ Y.r.N) (ek) (y : Ora Y.r Y.φ.kem ⊕ Move Y) (t) :
    Law.Calls Sum.isLeft (front ek y t) (if y.isLeft then 1 else Y.r.N) := by
  rcases y with z | _ | _ | _ | _ | _ | _ <;> simp only [front, Sum.isLeft_inl, Sum.isLeft_inr, Bool.false_eq_true, if_true, if_false] <;>
    (repeat' split) <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩ | exact ⟨Nat.zero_le _, fun _ => trivial⟩ | refine ⟨Nat.zero_le _, fun r => ?_⟩
  · cases r; exacts [trivial, ⟨hN, fun _ => trivial⟩]
  · cases r; exacts [⟨hN, fun _ => trivial⟩, trivial]
  · cases r
    · show Law.Calls _ (_ <$> Common.each _ _) Y.r.N
      refine Law.calls_map.2 (Law.calls_mono (Hop.calls_each (n := 1) fun _ => ?_) (mul_one _).le)
      exact ⟨le_rfl, fun _ => trivial⟩
    · trivial
theorem counted (hr : Y.r ∈ rows) (A : Player Y) {q M : ℕ} (h : Counted A q M) :
    AllLive.Counted (toModel A) (q + Y.r.N * M) M :=
  ⟨fun ek => Hop.calls_add (m := 0) (calls_both (front_oracles ((tame hr).sizes.1.trans (tame hr).sizes.2.1) ek) _ _ _ _ (h.1 _) (h.2 _))
      fun _ => trivial,
    fun ek => Hop.calls_add (m := 0) (calls_serve (front_requests ek) _ _ _ (h.2 _)) fun _ => trivial⟩
end AllLive.Tie
