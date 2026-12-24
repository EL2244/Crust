import Common.Hops.Proof.On
import Graupel.Proof.Layer.All
import Graupel.Proof.WeightsRanks
open Common.Hop Common.ReprogramMany
noncomputable section
namespace Graupel.Proof.Weights
open Classical Function Common Graupel.Proof.Hops.Tool
open Common (Game Layer Gains onBelow onSide)
open Common.Hop (Caller Seen)
open Graupel.Proof.Hops (tools)
open scoped ENNReal

theorem own_of_calls {Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer Unit R α I' R' α') (o : Q → Bool)
    (c : Q' ⊕ L.Z → Bool) (mark : Q → Bool) (first : ∀ i, Law.Calls c (L.first i) 0)
    (step : ∀ x s, ¬ o x → Law.Calls c (L.host x s) (mark x).toNat) (last : ∀ a s, Law.Calls c (L.last a s) 0)
    {B : Unit → Prog Q R α} {n : ℕ} (h : Law.Calls mark (B ()) n) : L.Own o c B n := by
  have mine (p : Prog Q R α) : ∀ s k, Law.Calls mark p k → L.Mine o c p s k := by
    induction p with
    | ret a => exact fun s k _ => Law.calls_mono (last a s) (Nat.zero_le _)
    | draw q f ih => exact fun s k u b hb => ih b s k (u b hb)
    | ask x f ih =>
      intro s k u; by_cases hx : o x = true
      · exact (if_pos hx).mpr fun r => ih r s k (Law.calls_mono (u.2 r) (Nat.sub_le ..))
      · exact (if_neg hx).mpr (Law.spends_of_calls (step x s hx) u.1 fun r m l => ih r.1 r.2 m (Law.calls_mono (u.2 _) l))
  exact fun i => Law.spends_of_calls (first i) (Nat.zero_le _) fun y m l => mine _ _ _ (Law.calls_mono h l)

variable {S : Setup} {B : Caller (Call.Reply S)} {v : Gains} {n : ℕ}
theorem mass_pos : 0 < mass := by unfold mass; positivity
theorem redrawn (hv : v.Bounds Call.isOra B) (hn : Law.Calls Call.isTest (B ()) n) :
    Near ((game S).chance B) (ReprogramMany.chance true ((layer S).run B ())) (v.freshX 1 n S.cap mass) (v.freshE 1 n S.cap mass) := by
  have fits : (Rule.relayOf (layer S) (.start S)).Fits (Frame.mark Call.isOra) (· matches .ask _) (· matches .ask _)
      (framed B) 1 n := by
    refine Rule.fits_relayOf _ _ ?_ (own_of_calls (layer S) _ _ Call.isTest (fun _ => trivial) ?_ (fun _ _ => trivial) hn)
    · rintro ((z | x) | _ | _) s h
      · exact ⟨.ask (.inr z) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
      · exact ⟨.ask (.inl (.ask x)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
      · cases h
      · cases h
    · rintro (z | ⟨d, i, bad⟩ | x) s h
      · exact (h rfl).elim
      · exact calls_ite ⟨le_rfl, fun _ => trivial⟩ trivial
      · exact ⟨le_rfl, fun _ => trivial⟩
  have rule := ((hv 1 n).1 mass mass_pos.le).2.2.2 S.cap Cell Dig S.Value (Rule.relayOf (layer S) (.start S))
    (by convert fits using 2 <;> rename_i x <;> cases x <;> rfl)
  have e := Rule.run_relayOf (layer S) (.start S) B
  rw [unset, ← e]
  exact (rule (by rw [e, run_layer]; exact sets_player ..)).1

variable (S) in
def ranks : Game Unit (Call.Reply S) Bool :=
  .on (Rank.law S) (pure ((), .start S, fun _ => 0)) ranked fun b _ => pure b
theorem chance_logged (B : Caller (Call.Reply S)) :
    ((ranks S).logged Call.isOra (Rank.watch S) fun _ _ l => ∃ a ∈ l, a.2 ∈ Rank.rare S a.1).chance B =
      (lazy (Rank.law S) (logged (B ()) (.start S) (fun _ => 0) []) (fun _ => none) true).toReal := by
  refine (chance_on ..).trans ?_
  simp only [ranks, Game.on, raise_lower]
  refine congrArg (fun p => (lazy (Rank.law S) p (fun _ => none) true).toReal) ?_
  show ((B ()).serve _ ((State.start S, fun _ => 0), [])).bind _ = _
  generalize State.start S = s
  generalize (fun _ => 0 : Cell → ℕ) = m
  generalize ([] : Seen (Rank.Ans S)) = l
  induction B () generalizing s m l with
  | ret b => exact congrArg Prog.ret (decide_eq_decide.2 Iff.rfl)
  | draw q k ih => exact congrArg _ (funext fun b => ih b s m l)
  | ask c k ih =>
    rcases c with (z | x) | ⟨d, i, bad⟩ | x
    · exact congrArg _ (funext fun r => ih r s m l)
    · exact congrArg _ (funext fun r => ih _ s m l)
    · rw [logged, Prog.serve, if_neg (by simp [Call.isOra]), ranked]; split_ifs
      · exact congrArg _ (funext fun u => ih ..)
      · exact ih ..
    · exact congrArg _ (funext fun r => ih ..)
theorem searched (pos : 0 ≤ S.eps) (hv : v.Bounds Call.isOra B) (hn : Law.Calls Call.isTest (B ()) n) :
    ReprogramMany.chance true ((layer S).run B ()) ≤ max 0 (v.search 1 n S.eps) := by
  have pro : (ranks S).Profile Call.isOra (fun _ => false) fun _ => 1 := by
    rintro ((z | x) | _ | _) s h
    · exact ⟨.ask (.inr (.inl z)) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    · exact ⟨.ask (.inr (.inr (s.2 x, x))) fun r => .ret (turn (s.1.bad x) r), rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    · cases h
    · cases h
  have own : (ranks S).Own Call.isOra (onSide (Rank.watch S)) B n := by
    refine own_of_calls (ranks S) _ _ Call.isTest (fun _ => trivial) ?_ (fun _ _ => trivial) hn
    rintro (z | ⟨d, i, bad⟩ | x) s h
    · exact (h rfl).elim
    · exact calls_via (c := fun _ => true) (k := 1) (n := 0) (calls_ite (fun _ _ => trivial) trivial) fun _ => calls_one _
    · exact ⟨le_rfl, fun _ => trivial⟩
  have := ((tools.collides _ _ _ _ (ranks S) Call.isOra (Rank.watch S) B).2 v 1 n pro hv).2 (Rank.rare S) S.eps pos
    (by rintro (z | z) h
        · cases h
        · exact (exists_top S.Value (.ofReal S.eps)).choose_spec.1) own
  refine le_trans ?_ ((chance_logged B).ge.trans this)
  rw [run_layer]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (law_set _ _ _ _ _ _ _
    ⟨fun _ _ => rfl, fun _ => by simp [State.start, Reshare.Range.chance]⟩
    ⟨fun _ => rfl, fun _ => rfl, fun _ => le_rfl, fun _ _ _ => rfl⟩ (by simp [State.start]))
theorem bound : Bound := fun _ pos _ _ _ hv hn =>
  chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (searched pos hv hn) _) le_rfl (redrawn hv hn)
theorem counted : Counted := fun S pos B q n hq hn => by
  have := bound S pos B (Gains.counted q) n ((tools.meets _ _ _ _ _).1 B q fun _ => hq) hn
  have m := mass_pos.le
  simp only [Near, Gains.counted, add_zero, Nat.cast_one, one_mul] at this
  rw [max_eq_right (by positivity)] at this
  exact (Real.sqrt_le_sqrt_iff (by positivity)).1 this
theorem quantum : Quantum := fun S pos B q d h n c hn => by
  have := bound S pos B.shadow (Gains.quantum q d h) n ((tools.meets _ _ _ _ _).2 B q d h c) hn
  have m := mass_pos.le
  simp only [Gains.quantum, Nat.cast_one, one_mul] at this
  rw [max_eq_right (by positivity)] at this
  refine (chains.2.2.2 _ _ _ _ (chance_nonneg ..) this).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  have e : √((q + (n + h : ℝ)) * S.cap * mass) = √(S.cap * (q + (n + h : ℝ)) * mass) := by ring_nf
  have a : √((n + h : ℝ) * S.eps) + 2 * √(d * q * S.eps) = √S.eps * (2 * √(d * q) + √(n + h)) := by
    rw [Real.sqrt_mul' _ pos, Real.sqrt_mul' _ pos]; ring
  rw [a, ← e]
  generalize hx : √S.eps * (2 * √(d * q : ℝ) + √(n + h)) = x
  have x0 : 0 ≤ x := by rw [← hx]; positivity
  generalize hy : (q + (n + h : ℝ)) * S.cap * mass = y
  have y0 : 0 ≤ y := by rw [← hy]; positivity
  have : √(x ^ 2 + y) ≤ x + √y := Real.sqrt_le_iff.2 ⟨by positivity, by
    nlinarith [Real.sq_sqrt y0, mul_nonneg x0 (Real.sqrt_nonneg y)]⟩
  linarith
theorem host : Host := fun S => by
  have still (d i bad s) : Law.Calls (fun _ => true) ((game S).host (.moment d i bad) s) 0 := by
    exact calls_via (c := fun _ => true) (k := 1) (n := 0) (calls_ite (fun _ _ => trivial) trivial) fun _ => calls_one _
  refine ⟨fun _ _ => rfl, ⟨fun _ => trivial, fun c s h _ => Law.calls_iff.1 ?_, fun _ _ _ => trivial⟩, still⟩
  rcases c with z | ⟨d, i, bad⟩ | x
  · exact (h rfl).elim
  · exact Law.calls_mono (still ..) zero_le_one
  · exact ⟨le_rfl, fun _ => trivial⟩
end Graupel.Proof.Weights
