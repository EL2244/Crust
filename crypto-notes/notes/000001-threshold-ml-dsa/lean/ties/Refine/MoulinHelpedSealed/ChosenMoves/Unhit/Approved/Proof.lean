import Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Approved.Statement
import Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Proof
/-! # The layer that drops starts with no approval -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Approved
open Classical Finset Function Common Common.Threshold MoulinHelped Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sessions (types)
open MoulinHelped.Sealed.OnBytes (near_add loss_nonneg nma_nonneg)
open Refine.Helped (Tables Rest upper part)
variable {G : Setup} {α : Type} {K : MoulinHelped.Kem} {X : Tables}

/-- The layer without its empty side. -/
def gated : (x : Ask G) → Words G → Prog (Call G) Call.Reply (x.Reply × Words G)
  | .inr y, l => pure ((), y :: l)
  | .inl (.step i run x), l => (spends l i x).elim (pure (none, l)) fun l' => .ask (.step i run x) fun y => .ret (y, if y.any greeted then l' else l)
  | .inl x, l => .ask x fun y => .ret (y, l)
theorem gate_eq (A : Adversary G α) (y) : (gate G α).run A y = Prod.fst <$> (A y).serve gated [] := by
  have (p : Prog (Ask G) Ask.Reply α) (s : Words G) (U) :
      Prod.fst <$> (p.serve (gate G α).host s >>= fun r => (gate G α).last r.1 r.2).serve (keeps (gate G α).ν) U = Prod.fst <$> p.serve gated s := by
    induction p generalizing s with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
    | ask x k ih =>
      rcases x with (_ | _ | _ | ⟨i, run, x⟩) | y
      case inl.step =>
        rcases c : spends s i x with _ | x' <;> simp only [Prog.serve, gate, gated, c, Option.elim]
        exacts [ih _ _, congrArg (Prog.ask _) (funext fun y => ih _ _)]
      case inr => exact ih _ _
      all_goals exact congrArg (Prog.ask _) (funext fun y => ih _ _)
  exact this _ _ _
theorem gated_calls (o : Ask G → Bool) (p : Prog (Ask G) Ask.Reply α) : ∀ n s, Law.Calls o p n → Law.Calls (fun x => o (.inl x)) (Prod.fst <$> p.serve gated s) n := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw q k ih => exact fun n s u b m => ih b n s (u b m)
  | ask x k ih =>
    intro n s u
    rcases x with (_ | _ | _ | ⟨i, run, x⟩) | y
    case inl.step =>
      rcases c : spends s i x with _ | x' <;> simp only [Prog.serve, gated, c, Option.elim]
      · exact Law.calls_mono (ih _ _ _ (u.2 none)) (Nat.sub_le ..)
      · exact ⟨u.1, fun r => ih _ _ _ (u.2 _)⟩
    case inr => exact Law.calls_mono (ih _ _ _ (u.2 ())) (Nat.sub_le ..)
    all_goals exact ⟨u.1, fun r => ih r _ _ (u.2 r)⟩
theorem spends_length {l l' : Words G} {i x} (run) (h : spends l i x = some l') : l'.length + (Call.makes (.step i run x)).toNat ≤ l.length := by
  rcases x with _ | ⟨p, task, _⟩ | _ | _ | _
  case inr.open =>
    rw [spends] at h; split_ifs at h with a b <;> cases h
    · have := List.length_pos_of_mem b
      exact (Nat.add_le_add_left (Bool.toNat_le _) _).trans (by rw [List.length_erase_of_mem b]; omega)
    · simp [Call.makes, a]
  all_goals cases h; exact le_rfl
/-- Each start of a key run that a machine takes spends an approval. -/
theorem gated_takes (p : Prog (Ask G) Ask.Reply α) : ∀ n s, Law.Calls Sum.isRight p n → Takes (Prod.fst <$> p.serve gated s) (n + s.length) := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw q k ih => exact fun n s u b m => ih b n s (u b m)
  | ask x k ih =>
    intro n s u
    rcases x with (_ | _ | _ | ⟨i, run, x⟩) | y
    case inl.step =>
      rcases c : spends s i x with _ | x' <;> simp only [Prog.serve, gated, c, Option.elim]
      · exact ih _ _ _ (u.2 none)
      · intro r
        have := spends_length run c
        have e := ih r n (if r.any greeted then x' else s) (u.2 r)
        rw [took]
        refine ⟨?_, e.mono ?_⟩ <;> cases r.any greeted <;> simp <;> omega
    case inr =>
      have : 1 ≤ n := u.1
      exact (ih _ (n - 1) (y :: s) (u.2 ())).mono (by rw [List.length_cons]; omega)
    all_goals exact fun r => ⟨Nat.zero_le _, ih r _ _ (u.2 r)⟩
theorem same_law (p : Prog (Ask G) Ask.Reply α) : ∀ (w : World K G) s, (lawWith (fun x w => .pure (move X x w)) p (w, s)).map (fun e => (e.1, e.2.1)) =
    lawWith (fun x w => .pure (Careful.move X x w)) (Prod.fst <$> p.serve gated s) w := by
  induction p with
  | ret a => exact fun _ _ => PMF.pure_map ..
  | draw q k ih => exact fun w s => (PMF.map_bind ..).trans (congrArg (PMF.bind q) (funext fun b => ih b w s))
  | ask x k ih =>
    intro w s
    have e : lawWith (fun x w => .pure (move X x w)) (.ask x k) (w, s) = lawWith (fun x w => .pure (move X x w)) (k (move X x (w, s)).1) (move X x (w, s)).2 := PMF.pure_bind ..
    rw [e]
    rcases x with (z | z | z | ⟨i, run, x⟩) | y
    case inl.step =>
      rcases c : spends s i x with _ | s' <;> simp only [Prog.serve, gated, move, c, Option.elim]
      · exact ih _ _ _
      · exact (ih _ _ _).trans (Careful.law_ask (Careful.move X) (.step i run x) (fun y => Prod.fst <$> (k y).serve gated (if y.any greeted then s' else s)) w).symm
    case inr => exact ih _ _ _
    · exact (ih _ _ _).trans (Careful.law_ask (Careful.move X) (.ora z) (fun y => Prod.fst <$> (k y).serve gated s) w).symm
    · exact (ih _ _ _).trans (Careful.law_ask (Careful.move X) (.fn z) (fun y => Prod.fst <$> (k y).serve gated s) w).symm
    · exact (ih _ _ _).trans (Careful.law_ask (Careful.move X) (.key z) (fun y => Prod.fst <$> (k y).serve gated s) w).symm
theorem chance_eq (r) (win : Goal (layered (wire K G)) α) (A) : chance K r win A = Careful.chance K r win ((gate G α).run A) := by
  refine congrArg Refine.Helped.upper (funext fun d => congrArg (fun p : PMF Prop => p True) ?_)
  refine congrArg (PMF.bind _) (funext fun hedge => congrArg (PMF.bind _) (funext fun seed => ?_))
  rw [gate_eq, ← same_law, PMF.bind_map]; rfl
theorem gate_paced {A : Adversary G α} {M S} (h : Fair A M S) : Paced ((gate G α).run A) M S :=
  ⟨fun i => by rw [gate_eq]; exact gated_calls _ _ _ _ (h.1 i), fun i => (h.2.2 i).1⟩
theorem gate_takes {A : Adversary G α} {M S} (h : Fair A M S) (i) : Takes ((gate G α).run A i) (min G.maxKeys G.maxReshares) := by rw [gate_eq]; exact gated_takes _ _ _ (h.2.1 i)
theorem gate_gains {A : Adversary G α} {M} {v : Gains} (h : Sends Ask.isOra A M) : (v.Bounds Ask.isOra A → v.Bounds Call.isOra ((gate G α).run A)) ∧
    (v.Back Ask.isOra A → v.Back Call.isOra ((gate G α).run A)) := by
  have profile : (gate G α).Profile Ask.isOra Call.isOra id := fun x s u => by
    rcases x with (z | f | _ | _) | _
    · exact ⟨.ask (.inl (.ora z)) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
    · exact ⟨.ask (.inl (.fn f)) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
    all_goals cases u
  have steps : (gate G α).Steps Ask.isOra (onBelow Call.isOra) (fun _ => True) 0 := ⟨fun _ => trivial, fun x (s : Words G) u _ => by
    rcases x with (_ | _ | _ | ⟨i, run, x⟩) | _
    · exact (u rfl).elim
    · exact (u rfl).elim
    · exact ⟨le_rfl, fun _ => trivial⟩
    · rcases c : spends s i x with _ | x' <;> simp only [gate, c, Option.elim]
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
    · trivial, fun _ _ _ => trivial⟩
  have own := (Hop.owns _ _ _ _ _ _ _ _ (gate G α) _ _ A M h).1 _ _ steps
  have same : v.under id 0 = v := by cases v; simp [Gains.under]
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · have := (Hop.passes _ _ _ _ _ _ _ _ (gate G α) _ _ _ profile).1 ⟨[]⟩ A v _ own hv
    rwa [zero_mul, same] at this
  · have := Hop.back.1 _ _ _ _ _ _ _ _ (gate G α) _ _ _ A v _ profile ⟨[]⟩ own hv
    rwa [zero_mul, same] at this
theorem found_le (r) (hT : Suits G K) {A : ChosenMoves.Adversary G (Guess G)} {v : Gains} {M S} (h : ∀ i, Clean (A i) []) (hv : v.Bounds Call.isOra A) (m : Paced A M S)
    {a} (t : ∀ i, Takes (A i) a) (s₁ : a ≤ G.maxKeys) (s₂ : a ≤ G.maxReshares) :
    Careful.chance K r found A ≤ reach K (RealKem.exposed (wire K G)) ((lift K G _).run ((Careful.guard G _).run A)) + v.collide 1 (hashed G M) (1 / 2 ^ 512) :=
  have p := Careful.guard_paced m
  (Careful.chance_le (win' := exposedTrusted) (fun a c f t => by simp only [exposedTrusted, f, t, and_true, bind_pure]) A).trans
    ((all_le r hT (reads_found fun w => Fed w ∧ Trusted w) (fun i => by rw [Careful.guard_eq]; exact clean_kept _ _ _ (h i)) _ (fun i => by rw [Careful.guard_eq]; exact takes_kept _ _ _ (t i))
      fun _ u z => ⟨u, z.trans s₁, z.trans s₂⟩).trans
      ((Making.unhit_borne G K v M hT.laid.ok hT.laid.dense).2 _ ((lift_gains p.1).1 ((Careful.guard_gains m.1).1 hv)) (lift_sends p.1)).2)
theorem unforgeable : Unforgeable := fun G T K r n M S A u c f a h =>
  have a' (i) : Law.Calls Call.isOra ((gate G _).run A i) n := by rw [gate_eq]; exact gated_calls _ _ _ _ (a i)
  ((chance_eq ..).trans_le (plain_le r u (fun i => (h.2.2 i).2) ((Hop.meets _ _ _ _ Call.isOra).1 _ n a') (gate_paced h) (gate_takes h) (min_le_left ..) (min_le_right ..))).trans
    (add_le_add (Making.unforgeable G T K n M S _ u.kem u.even c f (lift_calls (((Careful.guarded G K r).2.2 _ _ n M S).1 a')) (lift_paced (Careful.guard_paced (gate_paced h)))) le_rfl)
theorem secret : Secret := fun G T K r n M S pre A u c f a h =>
  have a' (i) : Law.Calls Call.isOra ((gate G _).run A i) n := by rw [gate_eq]; exact gated_calls _ _ _ _ (a i)
  ((chance_eq ..).trans_le (found_le r u (fun i => (h.2.2 i).2) ((Hop.meets _ _ _ _ Call.isOra).1 _ n a') (gate_paced h) (gate_takes h) (min_le_left ..) (min_le_right ..))).trans
    (add_le_add (Making.secret G T K n M S pre _ u.kem u.even c f (lift_calls (((Careful.guarded G K r).2.2 _ _ n M S).1 a')) (lift_paced (Careful.guard_paced (gate_paced h)))) le_rfl)
theorem quantum : UnforgeableQuantum := fun G T K r n d h M S A u c f a m => by
  have g := (gate_gains m.1).1 ((Hop.meets _ _ _ _ Ask.isOra).2 A n d h a)
  have b := (gate_gains m.1).2 ((Hop.back.2.1 _ _ _ _ Ask.isOra).2 A n d h a)
  have q := gate_paced m
  have p := Careful.guard_paced q
  refine near_add ((chance_eq ..).trans_le (plain_le r u (fun i => (m.2.2 i).2) g q (gate_takes m) (min_le_left ..) (min_le_right ..))) (Making.unforgeable_by G T K n d h M S _ u.kem u.even c f
    ((lift_gains p.1).1 ((Careful.guard_gains q.1).1 g)) ((lift_gains p.1).2 ((Careful.guard_gains q.1).2 b)) (lift_paced p)) ?_ (Making.root_nonneg ..) (by simp only [Gains.quantum]; positivity)
  exact add_nonneg (add_nonneg (add_nonneg (by positivity) (loss_nonneg fun _ => add_nonneg (nma_nonneg _) (search_nonneg' _ _ _ _ _ _))) (collide_nonneg' _ _ _ _ _ _))
    (add_nonneg (add_nonneg (Making.added_nonneg ..) (kem_nonneg ..)) (byte_nonneg n d h M))
theorem secretQuantum : SecretQuantum := fun G T K r n d h M S pre A u c f a m => by
  have g := (gate_gains m.1).1 ((Hop.meets _ _ _ _ Ask.isOra).2 A n d h a)
  have b := (gate_gains m.1).2 ((Hop.back.2.1 _ _ _ _ Ask.isOra).2 A n d h a)
  have q := gate_paced m
  have p := Careful.guard_paced q
  refine near_add ((chance_eq ..).trans_le (found_le r u (fun i => (m.2.2 i).2) g q (gate_takes m) (min_le_left ..) (min_le_right ..))) (Making.secret_by G T K n d h M S pre _ u.kem u.even c f
    ((lift_gains p.1).1 ((Careful.guard_gains q.1).1 g)) ((lift_gains p.1).2 ((Careful.guard_gains q.1).2 b)) (lift_paced p)) ?_ (Making.root_nonneg ..) (by simp only [Gains.quantum]; positivity)
  exact add_nonneg (add_nonneg (by positivity) (loss_nonneg fun _ => add_nonneg (add_nonneg (nma_nonneg _) (by positivity)) (search_nonneg' _ _ _ _ _ _)))
    (add_nonneg (add_nonneg (Making.added_nonneg ..) (kem_nonneg ..)) (byte_nonneg n d h M))
end Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Approved
