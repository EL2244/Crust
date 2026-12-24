import Pingo.Robust.Main
import Pingo.Robust.Witness.Late
import Pingo.Robust.Witness.Design.Players
import Pingo.Robust.Witness.Design.Premises
/-! # The game with a late turn, played to a release -/
noncomputable section
namespace Pingo.Robust.Witness.LateRun
open Common Common.KeyOnly Function Classical JointTest JointTest.Test
open Finset hiding image
open Honest.Toy (challenge)
open Witness.Design
open scoped ENNReal
variable {T : Test} {a : Turn T} (P : Naming a) (μ : PMF (T.Member → ZMod 512)) (N : Test.Counts) (κ : T.Known) (k : Key) {α β : Type}

def All {Q α : Type} {R : Q → Type} (G : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ f => ∀ b, All G (f b)
  | .ask x f => G x ∧ ∀ r, All G (f r)
theorem All.seq {Q : Type} {R : Q → Type} {G : Q → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : All G p) (hf : ∀ y, All G (f y)) : All G (p >>= f) := by
  induction p with
  | ret y => exact hf y
  | draw _ g ih => exact fun b => ih b (hp b)
  | ask _ g ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
def NoStart : Bytes ⊕ Robust.Call T → Prop | .inr (.inr (_, x)) => ¬ Starts x | _ => True
theorem all_ask {x : Act T} (h : ¬ Starts x) : All NoStart (Witness.Design.ask x) := ⟨h, fun _ => trivial⟩
theorem all_asks : ∀ L : List (Act T), (∀ x ∈ L, ¬ Starts x) → All NoStart (asks L)
  | [], _ => trivial
  | x :: L, h => (all_ask (h x List.mem_cons_self)).seq fun _ => all_asks L fun y hy => h y (List.mem_cons_of_mem _ hy)
abbrev LCaller (α : Type) := Prog (Bytes ⊕ P.Call) (Two (fun _ => Out) P.Answer) α
def lift : (x : Bytes ⊕ Robust.Call T) → LCaller P (Two (fun _ => Out) (Robust.Answer T) x)
  | .inl y => call (R := Two (fun _ => Out) P.Answer) (.inl y)
  | .inr (.inl u) => call (R := Two (fun _ => Out) P.Answer) (.inr (.inl u))
  | .inr (.inr (n, x)) => call (R := Two (fun _ => Out) P.Answer) (.inr (.inr (n, .other x)))
abbrev lateGame := hostAll (P.signer μ N κ k) ⟨N.a, 64, 0⟩ k
theorem one (x) (h : NoStart x) (s l) : (lift P x).serve (lateGame P μ N κ k) ((s, fun _ => none), l) =
    (fun r => (r.1, (r.2.1, fun _ => none), r.2.2)) <$> Witness.Design.game a N κ k x (s, l) := by
  rcases x with y | u | ⟨n, x⟩
  · rfl
  · rfl
  · have h : ¬ Starts x := h
    rw [lift, Common.serve_call, lateGame, Proof.host_eq, Naming.step, if_neg (by simp [h]), Common.serve_map, Functor.map_map, Witness.Design.game, hostAll, Functor.map_map]
    rfl
/-- Once no attempt waits, the game with the turn is the game of Attempts on all calls but a start. -/
theorem transfer (p : Caller T α) (h : All NoStart p) (s l) : (p.via (lift P)).serve (lateGame P μ N κ k) ((s, fun _ => none), l) =
    (fun r => (r.1, (r.2.1, fun _ => none), r.2.2)) <$> p.serve (Witness.Design.game a N κ k) (s, l) := by
  induction p generalizing s l with
  | ret y => rfl
  | draw q g ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b) s l)
  | ask x g ih =>
    show (lift P x >>= fun r => (g r).via (lift P)).serve _ _ = _ <$> (Witness.Design.game a N κ k x (s, l) >>= fun r => (g r.1).serve (Witness.Design.game a N κ k) r.2)
    rw [Common.serve_seq, one P μ N κ k x h.1, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 (h.2 r.1) r.2.1 r.2.2)

variable (a) in
def tail (A : T.Team) (tw : T.Member → T.Twist) (l : T.Member) (c : Chal) (π : T.Proof) : Caller T (Option Pair) := do
  let others := ((T.crew A).erase l).toList
  asks (others.map fun i => .inl (.draw i (tw i))); let _ ← Witness.Design.ask (.inl (.last l (tw l) [] 0))
  asks (others.map fun i => .inl (.score i (back (a A i) c))); let _ ← Witness.Design.ask (.inl (.score l (back (a A l) c)))
  Witness.Design.ask (.inl (.release π))
theorem tail_all (A tw l c π) : All NoStart (tail a A tw l c π) :=
  (all_asks _ fun x hx => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact id).seq fun _ => (all_ask id).seq fun _ =>
    (all_asks _ fun x hx => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact id).seq fun _ => (all_ask id).seq fun _ => all_ask id
/-- Name, toss, turn, images, steering, scores at the drawn exponents, release. -/
def lateRun (A : P.Named) (e : T.Entries) (tw : T.Member → T.Twist) (l : T.Member) (c : Chal) (π : T.Proof) :
    LCaller P (Option (T.Member → ZMod 512) × Option Pair) := do
  call (R := Two (fun _ => Out) P.Answer) (.inr (.inr (0, .name A)))
  let _ ← call (R := Two (fun _ => Out) P.Answer) (.inr (.inr (0, .other (.inl (.toss e)))))
  let t : Option (T.Member → ZMod 512) ← call (R := Two (fun _ => Out) P.Answer) (.inr (.inr (0, .turn)))
  let r ← (tail a (P.team A (t.getD 0)) tw l c π).via (lift P)
  pure (t, r)
/-- The state in which the attempt 0 alone has started. -/
def st (z : T.Slot) (w : ℕ → Option P.Named) : (Slots T T.Slot × (ℕ → Option P.Named)) × List Bytes :=
  (((update (fun _ : ℕ => none) 0 (some (z, (∅ : Set T.Member))), 0), w), [])
theorem s1 (ha : 0 < N.a) (A) : lateGame P μ N κ k (.inr (.inr (0, .name A))) (((fun _ => none, 0), fun _ => none), []) =
    pure ((), st P { team := P.team A 0 } (update (fun _ => none) 0 (some A))) := by
  rw [lateGame, Proof.host_eq, Naming.step, if_pos ⟨ha, rfl⟩]; rfl
theorem s2 (A e w) : lateGame P μ N κ k (.inr (.inr (0, .other (.inl (.toss e))))) (st P { team := P.team A 0 } w) =
    (fun ω => (some ω, st P { team := P.team A 0, tossed := some (e, ω) } w)) <$> sample (T.toss (P.team A 0)) := by
  rw [lateGame, Proof.host_eq, Naming.step, if_neg (by simp [Starts, Waits]),
    Robust.Proof.route_some (F := id) (z := ({ team := P.team A 0 }, ∅)) (by simp [st]), if_pos ⟨⟨rfl, rfl⟩, nofun⟩]
  simp only [st, update_idem]
  rfl
theorem s3 (A) (z : T.Slot) : lateGame P μ N κ k (.inr (.inr (0, .turn))) (st P z (update (fun _ => none) 0 (some A))) =
    (fun x => (some x, st P { z with team := P.team A x } fun _ => none)) <$> sample μ := by
  have u : update (fun _ : ℕ => (none : Option P.Named)) 0 none = fun _ => none := update_eq_self 0 _
  rw [lateGame, Proof.host_eq, Naming.step]
  simp only [st, update_self, update_idem, Option.elim, u, Option.map_some]
  rfl
theorem opening (ha : 0 < N.a) (A e tw l c π d) : (lateRun P A e tw l c π).serve (lateGame P μ N κ k) (((fun _ => none, 0), fun _ => none), []) =
    sample (T.toss (P.team A 0)) >>= fun ω => sample μ >>= fun x => (fun r => ((some x, r.1), (r.2.1, fun _ => none), r.2.2)) <$>
      (tail a (P.team A x) tw l c π).serve (Witness.Design.game a N κ k) (only (shownBy k (P.team A x) e ω tw d ∅) ∅ 0 []) := by
  simp only [lateRun, Common.serve_seq, Common.serve_call]
  rw [s1 P μ N κ k ha, pure_bind, s2, bind_map_left]
  refine congrArg _ (funext fun ω => ?_)
  rw [s3, bind_map_left]
  refine congrArg _ (funext fun x => ?_)
  simp only [Option.getD_some, st]
  rw [transfer P μ N κ k _ (tail_all ..)]
  simp only [shownBy, none_among, Common.serve_pure, bind_pure_comp, Functor.map_map]

variable {P μ N κ k}
theorem tail_goes (ha : 0 < N.a) (hs : 0 < N.s) {A e ω π} {tw : T.Member → T.Twist} {d : T.Member → T.Latent × Pair}
    {n : T.Member → ℤ × Bool} {E : ℤ × Bool} {l} (hl : l ∈ T.crew A)
    (hd : ∀ i ∈ T.crew A, d i ∈ (T.draw κ k A i (tw i)).support)
    (hn : ∀ i ∈ T.crew A, n i ∈ (T.score κ k A i (d i).1 (back (a A i) challenge)).support) (hE : E ∈ T.coin.support)
    (pass : T.passes A e ω challenge (E.1 + ∑ i ∈ T.crew A, (n i).1) π) :
    Goes a N κ k (tail a A tw l challenge π) (only (shownBy k A e ω tw d ∅) ∅ 0 [])
      (some (∑ i ∈ T.crew A, turned (a A i) (d i).2 + shifted challenge k.2)) := by
  have S : ∅ ∪ {i | i ∈ ((T.crew A).erase l).toList} = (T.crew A : Set T.Member) \ {l} := by ext; simp [and_comm]
  have all : insert l ((T.crew A : Set T.Member) \ {l}) = T.crew A := Set.insert_sdiff_self_of_mem hl
  unfold tail
  refine draws hd _ _ (nodup_toList _) (fun i hi => ⟨mem_of_mem_erase (mem_toList.1 hi), id⟩) ?_
  rw [S]
  refine goes (x := .inl (.last l (tw l) [] 0)) ⟨⟨hl, if_neg (by simp), nofun, rfl⟩, id⟩ nofun _ _ _ (closes (n := n) (log := []) ha hl (hd l hl)) ?_
  refine scores hn hl _ _ (nodup_toList _) id (fun i hi => ⟨mem_of_mem_erase (mem_toList.1 hi), ne_of_mem_erase (mem_toList.1 hi), id⟩) ?_
  rw [S]
  let z := scoredBy a k A e ω tw d n (T.crew A)
  refine goes (x := .inl (.score l (back (a A l) challenge))) ⟨by simp [scoredBy, shownBy, among, hl], if_neg (by simp), (Proof.turns _).2.1 _ Honest.Toy.fit⟩
    nofun (some (E.1 + ∑ i ∈ T.crew A, (n i).1)) { z with shown := some (E.1 + ∑ i ∈ T.crew A, (n i).1), plain := E.2 } [[]] ?_ ?_
  · have o : (scoredBy a k A e ω tw d n (T.crew A \ {l})).Others l ((scoredBy a k A e ω tw d n (T.crew A \ {l})).scored · ≠ none) :=
      fun j hj jl => by simp [scoredBy, shownBy, among] at hj ⊢; exact ⟨hj, jl⟩
    have dr : (scoredBy a k A e ω tw d n (T.crew A \ {l})).drawn l = some (tw l, d l) := if_pos hl
    simp only [act, Test.act, dr, if_pos o]
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨_, hn l hl, drew hE (congrArg (fun z => PMF.pure (z, [[]])) ?_)⟩
    have s : ∑ j ∈ T.crew A, (among (T.crew A) n j).elim 0 (·.1) = ∑ i ∈ T.crew A, (n i).1 :=
      sum_congr rfl fun j hj => by rw [among, if_pos (by exact hj)]; rfl
    simp only [z, scoredBy, shownBy, update_among _ (fun j => back (a A j) challenge), update_among _ n, all, s]
  · rw [← bind_pure (Witness.Design.ask _)]
    refine goes (x := .inl (.release π)) ⟨id, e, ω, challenge, _, rfl, rfl, fun i hi => if_pos hi, rfl, pass⟩ (fun _ => hs) _ _ _
      ((PMF.mem_support_pure_iff _ _).2 rfl) ⟨_, (PMF.mem_support_pure_iff _ _).2 (Prod.ext ?_ rfl)⟩
    exact congrArg (fun u => some (u + _)) (sum_congr rfl fun j hj => by simp [z, scoredBy, shownBy, among] at hj ⊢; simp [hj])

/-- Witness: the game with the turn can be played to a release at the drawn exponents: name, toss, turn, images, steering, scores, release. -/
theorem late_release (ha : 0 < N.a) (hs : 0 < N.s) {A : P.Named} {x e ω π} {tw : T.Member → T.Twist} {d : T.Member → T.Latent × Pair}
    {n : T.Member → ℤ × Bool} {E : ℤ × Bool} {l} (hx : x ∈ μ.support) (hl : l ∈ T.crew (P.team A x)) (hω : ω ∈ (T.toss (P.team A 0)).support)
    (hd : ∀ i ∈ T.crew (P.team A x), d i ∈ (T.draw κ k (P.team A x) i (tw i)).support)
    (hn : ∀ i ∈ T.crew (P.team A x), n i ∈ (T.score κ k (P.team A x) i (d i).1 (back (x i) challenge)).support) (hE : E ∈ T.coin.support)
    (pass : T.passes (P.team A x) e ω challenge (E.1 + ∑ i ∈ T.crew (P.team A x), (n i).1) π) :
    law (Prod.fst <$> (lateRun P A e tw l challenge π).serve (lateGame P μ N κ k) (((fun _ => none, 0), fun _ => none), [])) (fun _ => none)
      (some x, some (∑ i ∈ T.crew (P.team A x), turned (x i) (d i).2 + shifted challenge k.2)) ≠ 0 := by
  obtain ⟨s, h⟩ := tail_goes (a := a) ha hs hl hd (by rw [P.turn]; exact hn) hE pass
  rw [P.turn] at h
  refine mem_law (g := fun _ => Honest.Toy.answer) _ _ nofun ?_
  rw [opening P μ N κ k ha A e tw l challenge π d, fixed_map]
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨(_, (s.1, fun _ => none), s.2), ?_, rfl⟩
  rw [fixed_bind, fixed_sample]
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨ω, hω, ?_⟩
  rw [fixed_bind, fixed_sample]
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨x, hx, ?_⟩
  rw [fixed_map]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, h, rfl⟩

/-- The turn is also answered before the toss. -/
theorem turn_first (P : Naming a) (μ N κ k) (ha : 0 < N.a) (A : P.Named) (e : T.Entries) :
    Prod.fst <$> (show LCaller P (Option (T.Member → ZMod 512) × Option T.Toss) from do
      call (R := Two (fun _ => Out) P.Answer) (.inr (.inr (0, .name A)))
      let t : Option (T.Member → ZMod 512) ← call (R := Two (fun _ => Out) P.Answer) (.inr (.inr (0, .turn)))
      let ω : Option T.Toss ← (Witness.Design.ask (.inl (.toss e))).via (lift P)
      pure (t, ω)).serve (lateGame P μ N κ k) (((fun _ => none, 0), fun _ => none), []) =
    sample μ >>= fun x => sample (T.toss (P.team A x)) >>= fun ω => pure (some x, some ω) := by
  simp only [Common.serve_seq, Common.serve_call]
  rw [s1 P μ N κ k ha, pure_bind, s3, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun x => ?_)
  simp only [st]
  rw [transfer P μ N κ k _ (all_ask id), ← bind_pure (Witness.Design.ask _)]
  erw [serve_allowed (x := .inl (.toss e)) (z := { team := P.team A x }) ⟨rfl, rfl⟩ nofun]
  rfl

/-- A player that names a signer set, tosses and turns. -/
def visitor (P : Naming a) (A : P.Named) (e : T.Entries) : P.Player := fun _ =>
  .ask (.inr (.inr (0, .name A))) fun _ => .ask (.inr (.inr (0, .other (.inl (.toss e))))) fun _ => .ask (.inr (.inr (0, .turn))) fun _ =>
    .ret ([], Witness.Premises.crowded)
/-- Witness: the premises of the end on a ramp hold at the caps on each row, for this player. -/
theorem late_met [Nonempty Scores.KeptWords] : ∀ ρ ∈ rows, ∀ C : Finset (Fin ρ.N), #C ≤ ρ.f →
    ∃ (h : ρ.T < prime) (some : 0 < ρ.active) (U : Finset (Fin ρ.N)), C ⊆ U ∧ #U = ρ.f ∧ Capped ρ Witness.Premises.full (2 ^ 180) (2 ^ 80) 14 1048640 ∧
    let K := rampOf ρ; let shape := Rate.rampRule ρ; let deal := given (K.deal ρ shape) (AllPass ρ)
    let P := sets (design ρ h Scores.printed Pair (deal.map Prod.swap)) C (K.handed shape U C) some 14 1048640
    ∃ A e, (visitor P A e).Calls (2 ^ 180) (2 ^ 80) := by
  intro ρ hr C hC
  obtain ⟨h, some, U, R, cu, u, caps, -, -, -, -, -, ⟨A, -⟩, -⟩ := Witness.Premises.premises_met.2 ρ hr C hC
  exact ⟨h, some, U, cu, u, caps, A.1, fun _ => none, fun _ => ⟨⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩,
    ⟨by norm_num, fun _ => ⟨by norm_num, fun _ => ⟨by norm_num, fun _ => trivial⟩⟩⟩⟩⟩
end Pingo.Robust.Witness.LateRun

