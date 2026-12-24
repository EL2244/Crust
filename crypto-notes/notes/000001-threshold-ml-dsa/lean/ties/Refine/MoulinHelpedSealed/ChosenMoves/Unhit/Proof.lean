import Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Statement
import Refine.MoulinHelpedSealed.ChosenMoves.Careful.Proof
import Refine.MoulinHelpedSealed.ChosenMoves.Main
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Unhit.Main
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Tables.Claims
/-! # A clean attacker leaves a record with no hit -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves.Unhit
open Classical Finset Function Common Common.Threshold MoulinHelped Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes (Source)
open MoulinHelped.Sessions (types)
variable {G : Setup} {α : Type}
open MoulinHelped.Sealed.OnBytes (near_add loss_nonneg nma_nonneg)
open scoped ENNReal
variable {K : MoulinHelped.Kem}

theorem ends_in {Q β : Type} {R : Q → Type} {P : β → Prop} {p : Prog Q R β} (h : Leaves P p) (g) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => exact fun b m => (PMF.mem_support_pure_iff ..).1 m ▸ h
  | draw q k ih => exact fun a m => let ⟨b, _, v⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b (h b) a v
  | ask x k ih => exact ih _ (h _)
theorem unhit_serve (g) (p : Prog (Call G) Call.Reply α) : ∀ (s : Used G) (c : Config (onBytes K G)), Clean p s → Making.Unhit c.log →
    (∀ i, ∀ x ∈ seedsAsked c.log i, (i, x) ∈ s) →
    ∀ z ∈ (fixed g ((p.via (passed K)).serve (Model.static fun c => c.T - 1 : Model (onBytes K G)).answer c)).support, Making.Unhit z.2.log := by
  induction p with
  | ret a => exact fun s c _ u _ z m => by cases (PMF.mem_support_pure_iff ..).1 m; exact u
  | draw q k ih => exact fun s c h u v z m => let ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b s c (h b mb) u v z m
  | ask x k ih =>
    intro s c ⟨s', e, h⟩ u v z m
    have e₂ : fixed g (((Prog.ask x k).via (passed K)).serve (Model.static fun c => c.T - 1 : Model (onBytes K G)).answer c) = _ :=
      (congrArg _ (Prog.serve_bind ..)).trans (Hop.fixed_bind ..)
    rw [e₂] at m
    obtain ⟨y, my, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    have sub : s ⊆ s' := by
      unfold after at e; split at e
      · cases e
      · split_ifs at e <;> cases e; exact List.subset_cons_self ..
      · cases e; exact List.Subset.refl _
    suffices Making.Unhit y.2.log ∧ ∀ i, ∀ x ∈ seedsAsked y.2.log i, (i, x) ∈ s' from ih _ s' _ (h _) this.1 this.2 z m
    have still : Making.Unhit c.log ∧ ∀ i, ∀ x ∈ seedsAsked c.log i, (i, x) ∈ s' := ⟨u, fun i x m => sub (v i x m)⟩
    refine ends_in (P := fun y : _ × Config (onBytes K G) => Making.Unhit y.2.log ∧ ∀ i, ∀ x ∈ seedsAsked y.2.log i, (i, x) ∈ s') ?_ g y my
    cases x with
    | ora z => exact fun _ => still
    | fn f => exact fun _ => still
    | key j =>
      refine Hop.leaves_bind (P := fun y : _ × Config (onBytes K G) => Making.Unhit y.2.log ∧ ∀ i, ∀ x ∈ seedsAsked y.2.log i, (i, x) ∈ s') ?_ fun _ h => h
      rw [Model.answer]; split
      exacts [still, still]
    | step i run x =>
      rw [passed]; split
      swap; · exact still
      refine Hop.leaves_bind (P := fun y : _ × Config (onBytes K G) => Making.Unhit y.2.log ∧ ∀ i, ∀ x ∈ seedsAsked y.2.log i, (i, x) ∈ s') ?_ fun _ h => h
      rw [Model.answer]; split
      swap; · exact still
      refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun ⟨⟨w, t⟩, _⟩ _ => ?_
      show Making.Unhit (c.log.add (.step i run x w.1 w.2)) ∧ ∀ j, ∀ y ∈ seedsAsked (c.log.add (.step i run x w.1 w.2)) j, (j, y) ∈ s'
      have plain (a : ∀ p p', x ≠ .inr (.copy p p')) (b : ∀ j, seedsAsked (c.log.add (.step i run x w.1 w.2)) j = seedsAsked c.log j) :
          Making.Unhit (c.log.add (.step i run x w.1 w.2)) ∧ ∀ j, ∀ y ∈ seedsAsked (c.log.add (.step i run x w.1 w.2)) j, (j, y) ∈ s' :=
        ⟨⟨fun _ _ _ _ _ _ m => (List.mem_cons.1 m).elim (fun e => by cases e; exact a _ _ rfl) (u.1 _ _ _ _ _ _), fun j => b j ▸ u.2 j⟩, fun j => b j ▸ still.2 j⟩
      rcases x with _ | ⟨p, task, period, seed, joins, old, new'⟩ | _ | _ | _
      · exact plain nofun fun _ => rfl
      · have new : (i, drawOf task period seed joins) ∉ s ∧ s' = (i, drawOf task period seed joins) :: s := by
          simp only [after] at e; split_ifs at e with n <;> cases e; exact ⟨n, rfl⟩
        have b (j) : seedsAsked (c.log.add (.step i run (.inr (.open p task period seed joins old new')) w.1 w.2)) j =
            if i = j then drawOf task period seed joins :: seedsAsked c.log j else seedsAsked c.log j := by
          split_ifs with n
          exacts [List.filterMap_cons_some (if_pos n), List.filterMap_cons_none (if_neg n)]
        refine ⟨⟨fun _ _ _ _ _ _ m => (List.mem_cons.1 m).elim nofun (u.1 _ _ _ _ _ _), fun j => ?_⟩, fun j y m => ?_⟩
        · rw [b]; split_ifs with n
          exacts [List.nodup_cons.2 ⟨fun m => new.1 (n ▸ v j _ m), u.2 j⟩, u.2 j]
        · rw [b] at m; split_ifs at m with n
          exacts [(List.mem_cons.1 m).elim (fun e => by rw [new.2, e, n]; exact .head _) (still.2 j y), still.2 j y m]
      · cases e
      · exact plain nofun fun _ => rfl
      · exact plain nofun fun _ => rfl
abbrev runsAsked (w : Log (onBytes K G)) : ℕ := w.events.countP fun | .step i run x y _ => keyStart (K := K) (.step i run x) && greeted y | _ => false
/-- The call starts a key run, and the machine takes it. -/
def took : (x : Call G) → x.Reply → Bool | .step i run x, y => Call.makes (.step i run x) && y.any greeted | _, _ => false
/-- On each path the machines take at most n starts of key runs. -/
def Takes : Prog (Call G) Call.Reply α → ℕ → Prop
  | .ret _, _ => True
  | .draw p k, n => ∀ b ∈ p.support, Takes (k b) n
  | .ask x k, n => ∀ r, (took x r).toNat ≤ n ∧ Takes (k r) (n - (took x r).toNat)
theorem Takes.mono {p : Prog (Call G) Call.Reply α} : ∀ {n n'}, Takes p n → n ≤ n' → Takes p n' := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun h u b m => ih b (h b m) u
  | ask x k ih => exact fun h u r => ⟨(h r).1.trans u, ih r (h r).2 (Nat.sub_le_sub_right u _)⟩
theorem takes_of (p : Prog (Call G) Call.Reply α) : ∀ n, Law.Calls Call.makes p n → Takes p n := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun n h b m => ih b n (h b m)
  | ask x k ih =>
    intro n h r
    have : (took x r).toNat ≤ (Call.makes x).toNat := by
      cases x <;> first | exact Nat.zero_le _ | (rw [took]; cases Call.makes _ <;> first | exact le_rfl | exact Bool.toNat_le _)
    exact ⟨this.trans h.1, (ih r _ (h.2 r)).mono (Nat.sub_le_sub_left this n)⟩
theorem takes_kept (p : Prog (Call G) Call.Reply α) : ∀ n l, Takes p n → Takes (Prod.fst <$> p.serve Careful.kept l) n := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw q k ih => exact fun n l h b m => ih b n l (h b m)
  | ask x k ih =>
    intro n l h
    cases x with
    | step i run x =>
      rcases c : Careful.checked l x with _ | x' <;> simp only [Prog.serve, Careful.kept, c, Option.elim]
      · exact (ih _ _ _ (h none).2).mono (Nat.sub_le ..)
      · intro r
        have e : took (.step i run x') r = took (.step i run x) r := by rw [took, took, (Careful.checked_joins c).2.1]
        exact e ▸ ⟨(h r).1, ih _ _ _ (h r).2⟩
    | _ => exact fun r => ⟨(h r).1, ih r _ _ (h r).2⟩
theorem few_serve (g) (p : Prog (Call G) Call.Reply α) : ∀ n (c : Config (onBytes K G)), Takes p n →
    ∀ z ∈ (fixed g ((p.via (passed K)).serve (Model.static fun c => c.T - 1 : Model (onBytes K G)).answer c)).support, runsAsked z.2.log ≤ runsAsked c.log + n := by
  induction p with
  | ret a => exact fun n c _ z m => by cases (PMF.mem_support_pure_iff ..).1 m; exact Nat.le_add_right ..
  | draw q k ih => exact fun n c h z m => let ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b n c (h b mb) z m
  | ask x k ih =>
    intro n c h z m
    have e₂ : fixed g (((Prog.ask x k).via (passed K)).serve (Model.static fun c => c.T - 1 : Model (onBytes K G)).answer c) = _ :=
      (congrArg _ (Prog.serve_bind ..)).trans (Hop.fixed_bind ..)
    rw [e₂] at m
    obtain ⟨y, my, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    suffices runsAsked y.2.log ≤ runsAsked c.log + (took x y.1).toNat by have := ih _ _ _ (h _).2 z m; have := (h y.1).1; omega
    have still (z) : runsAsked c.log ≤ runsAsked c.log + z := Nat.le_add_right ..
    refine ends_in (P := fun y : _ × Config (onBytes K G) => runsAsked y.2.log ≤ runsAsked c.log + (took x y.1).toNat) ?_ g y my
    cases x with
    | ora z => exact fun _ => still _
    | fn f => exact fun _ => still _
    | key j =>
      refine Hop.leaves_bind (P := fun y : _ × Config (onBytes K G) => runsAsked y.2.log ≤ runsAsked c.log + 0) ?_ fun _ h => h
      rw [Model.answer]; split
      exacts [still _, still _]
    | step i run x =>
      rw [passed]; split
      swap; · exact still _
      refine Hop.leaves_bind (P := fun y : Option (Said G × _) × Config (onBytes K G) => runsAsked y.2.log ≤ runsAsked c.log + (took (.step i run x) (y.1.map (·.1))).toNat) ?_ fun _ h => h
      rw [Model.answer]; split
      swap; · exact still _
      refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun ⟨⟨w, t⟩, _⟩ _ => ?_
      have : (keyStart (K := K) (.step i run x) && greeted w.1) = took (.step i run x) (some w.1) := by rcases x with _ | _ | _ | _ | _ <;> rfl
      show List.countP _ (_ :: _) ≤ _ + (took (.step i run x) (some w.1)).toNat
      rw [List.countP_cons, ← this]
      by_cases v : (keyStart (K := K) (.step i run x) && greeted w.1) = true <;> simp only [runsAsked, v, Bool.false_eq_true, if_true, if_false] <;> exact le_rfl
theorem all_le (r) (hT : Suits G K) {win : Goal (layered (wire K G)) α} (hw : Reads win) {A : Adversary G α} (h : ∀ i, Clean (A i) []) (R : Log (onBytes K G) → Prop) {S}
    (hS : ∀ i, Takes (A i) S) (hR : ∀ w, Making.Unhit w → runsAsked w ≤ S → R w) : chance K r win A ≤ reachIn K R win ((lift K G α).run A) := by
  refine upper_le K r _ _ fun d e => (play_le (X := tablesOf K r d) (win := win) wishes using_holds making_holds moving_holds hT hw A e).trans (le_of_eq ?_)
  simp only [Model.game, Model.play, Hop.fixed_bind, PMF.bind_bind, PMF.bind_apply]
  refine tsum_congr fun y => congrArg _ (tsum_congr fun z => ?_)
  by_cases m : z ∈ (fixed (tab (tablesOf K r d) e) (((lift K G α).run A (y.1, fun i => if i ∈ G.corrupt then some (y.2.1 i) else none)).serve
      (Model.static fun c => c.T - 1 : Model (onBytes K G)).answer ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, y.2.1, y.2.2⟩)).support
  swap; · exact (mul_eq_zero_of_left ((PMF.apply_eq_zero_iff _ _).2 m) _).trans (mul_eq_zero_of_left ((PMF.apply_eq_zero_iff _ _).2 m) _).symm
  rw [lift_eq] at m
  have no (i) : seedsAsked (K := K) ⟨y.1, G.corrupt.toList.map .corrupt⟩ i = [] := by
    simp only [seedsAsked, List.filterMap_map]; exact List.filterMap_eq_nil_iff.2 fun _ _ => rfl
  have := unhit_serve (K := K) _ _ [] ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, y.2.1, y.2.2⟩ (h _) ⟨fun _ _ _ _ _ _ m => (let ⟨_, _, e⟩ := List.mem_map.1 m; nomatch e), fun i => no i ▸ .nil⟩
    (fun i x m => nomatch (no i ▸ m : x ∈ [])) z m
  have few := few_serve (K := K) _ _ S ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, y.2.1, y.2.2⟩ (hS _) z m
  have e' : R z.2.log = True := eq_true (hR _ this (few.trans_eq (by simp [runsAsked, List.countP_map, Function.comp_def])))
  refine congrArg _ (congrArg (fun f => fixed _ (f <$> _) True) (funext fun b => ?_))
  exact ((congrArg _ e').trans (and_true _)).symm
theorem lift_sends {A : Adversary G α} {M} (m : Sends Call.isOra A M) : Sends Threshold.Move.isOracle ((lift K G α).run A) M := fun i => by
  rw [lift_eq]; exact passed_calls _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) _ _ (m _)
theorem makes_le (p : Prog (Call G) Call.Reply α) : ∀ n, Law.Calls (!Call.isOra ·) p n → Law.Calls Call.makes p n := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun n h b m => ih b n (h b m)
  | ask x k ih =>
    intro n h
    have : (Call.makes x).toNat ≤ (!Call.isOra x).toNat := by cases x <;> first | exact Nat.zero_le _ | exact Bool.toNat_le _
    exact ⟨this.trans h.1, fun r => Law.calls_mono (ih r _ (h.2 r)) (Nat.sub_le_sub_left this n)⟩
theorem transfer : Transfer := fun G K r v M hT =>
  have b := Making.unhit_borne G K v M hT.laid.ok hT.laid.dense
  ⟨fun _ h hv m => (all_le r hT (reads_log fun f w => Stored w f.1 ∧ ¬ Excused w f.1 f.2.1 ∧ Capped w) h _ (fun i => takes_of _ _ (makes_le _ _ (m i))) fun _ u _ => u).trans
      (b.1 _ ((lift_gains m).1 hv) (lift_sends m)).1,
    fun _ h hv m => (all_le r hT (reads_found Capped) h _ (fun i => takes_of _ _ (makes_le _ _ (m i))) fun _ u _ => u).trans (b.2 _ ((lift_gains m).1 hv) (lift_sends m)).1⟩
theorem Clean.mono {p : Prog (Call G) Call.Reply α} : ∀ {s s' : Used G}, Clean p s → s' ⊆ s → Clean p s' := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun h u b m => ih b (h b m) u
  | ask x k ih =>
    intro s s' ⟨t, e, h⟩ u
    unfold after at e; split at e
    · cases e
    · split_ifs at e with n <;> cases e
      exact ⟨_, if_neg fun m => n (u m), fun r => ih r (h r) (List.cons_subset_cons _ u)⟩
    · rename_i a b
      cases e
      refine ⟨s', ?_, fun r => ih r (h r) u⟩
      unfold after; split
      exacts [(a _ _ _ _ rfl).elim, (b _ _ _ _ _ _ _ _ _ rfl).elim, rfl]
theorem clean_kept (p : Prog (Call G) Call.Reply α) : ∀ s l, Clean p s → Clean (Prod.fst <$> p.serve Careful.kept l) s := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw q k ih => exact fun s l h b m => ih b s l (h b m)
  | ask x k ih =>
    intro s l ⟨t, e, h⟩
    cases x with
    | step i run x =>
      rcases c : Careful.checked l x with _ | x' <;> simp only [Prog.serve, Careful.kept, c, Option.elim]
      · refine (ih _ _ _ (h none)).mono ?_
        unfold after at e; split at e
        · cases e
        · split_ifs at e <;> cases e; exact List.subset_cons_self ..
        · cases e; exact List.Subset.refl _
      · refine ⟨t, ?_, fun r => ih _ _ _ (h _)⟩
        rcases x with _ | ⟨p, task, period, u, _ | key, old, new⟩ | _ | _ | _
        case inr.open.some =>
          rw [Careful.checked] at c; split_ifs at c
          · cases c; exact e
          · obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 c; exact e
        all_goals cases c; exact e
    | _ => exact ⟨t, e, fun r => ih r _ _ (h r)⟩
theorem plain_le (r) (hT : Suits G K) {A : Adversary G Claim} {v : Gains} {M S} (h : ∀ i, Clean (A i) []) (hv : v.Bounds Call.isOra A) (m : Paced A M S) {a} (t : ∀ i, Takes (A i) a) (s₁ : a ≤ G.maxKeys) (s₂ : a ≤ G.maxReshares) :
    Careful.chance K r forgedPlain A ≤ reach K forged ((lift K G _).run ((Careful.guard G _).run A)) + v.collide 1 (hashed G M) (1 / 2 ^ 512) :=
  have p := Careful.guard_paced m
  (Careful.chance_le (win' := forgedTrusted) (fun a c f t => by simp only [forgedPlain, forgedTrusted, f, t, and_true]) A).trans
    ((all_le r hT (reads_log fun f w => Stored w f.1 ∧ ¬ Excused w f.1 f.2.1 ∧ Fed w ∧ Trusted w) (fun i => by rw [Careful.guard_eq]; exact clean_kept _ _ _ (h i)) _ (fun i => by rw [Careful.guard_eq]; exact takes_kept _ _ _ (t i))
      fun _ u z => ⟨u, z.trans s₁, z.trans s₂⟩).trans
      ((Making.unhit_borne G K v M hT.laid.ok hT.laid.dense).1 _ ((lift_gains p.1).1 ((Careful.guard_gains m.1).1 hv)) (lift_sends p.1)).2)
theorem plain : Plain := fun G T K r n M S A u c f h a m s₁ s₂ =>
  (plain_le r u h ((Hop.meets _ _ _ _ Call.isOra).1 A n a) m (fun i => takes_of _ _ (m.2 i)) s₁ s₂).trans (add_le_add (Making.unforgeable G T K n M S _ u.kem u.even c f
    (lift_calls (((Careful.guarded G K r).2.2 _ A n M S).1 a)) (lift_paced (Careful.guard_paced m))) le_rfl)
theorem plain_quantum : PlainQuantum := fun G T K r n d h M S A u c f cl a m s₁ s₂ => by
  have g := (Hop.meets _ _ _ _ Call.isOra).2 A n d h a
  have p := Careful.guard_paced m
  refine near_add (plain_le r u cl g m (fun i => takes_of _ _ (m.2 i)) s₁ s₂) (Making.unforgeable_by G T K n d h M S _ u.kem u.even c f ((lift_gains p.1).1 ((Careful.guard_gains m.1).1 g))
    ((lift_gains p.1).2 ((Careful.guard_gains m.1).2 ((Hop.back.2.1 _ _ _ _ Call.isOra).2 A n d h a))) (lift_paced p)) ?_ (Making.root_nonneg ..) (by simp only [Gains.quantum]; positivity)
  exact add_nonneg (add_nonneg (add_nonneg (by positivity) (loss_nonneg fun _ => add_nonneg (nma_nonneg _) (search_nonneg' _ _ _ _ _ _))) (collide_nonneg' _ _ _ _ _ _))
    (add_nonneg (add_nonneg (Making.added_nonneg ..) (kem_nonneg ..)) (byte_nonneg n d h M))
theorem unforgeable : Unforgeable := fun G T K r n M S A u c f h a m =>
  ((transfer G K r _ M u).1 A h ((Hop.meets _ _ _ _ Call.isOra).1 A n a) m.1).trans
    (add_le_add (Making.unforgeable G T K n M S _ u.kem u.even c f (lift_calls a) (lift_paced m)) le_rfl)
theorem secret : Secret := fun G T K r n M S pre A u c f h a m =>
  ((transfer G K r _ M u).2 A h ((Hop.meets _ _ _ _ Call.isOra).1 A n a) m.1).trans
    (add_le_add (Making.secret G T K n M S pre _ u.kem u.even c f (lift_calls a) (lift_paced m)) le_rfl)
theorem quantum : UnforgeableQuantum := fun G T K r n d h M S A u c f cl a m => by
  have g := (Hop.meets _ _ _ _ Call.isOra).2 A n d h a
  refine near_add ((transfer G K r _ M u).1 _ cl g m.1) (Making.unforgeable_by G T K n d h M S _ u.kem u.even c f ((lift_gains m.1).1 g)
    ((lift_gains m.1).2 ((Hop.back.2.1 _ _ _ _ Call.isOra).2 A n d h a)) (lift_paced m)) ?_ (Making.root_nonneg ..) (by simp only [Gains.quantum]; positivity)
  exact add_nonneg (add_nonneg (add_nonneg (by positivity) (loss_nonneg fun _ => add_nonneg (nma_nonneg _) (search_nonneg' _ _ _ _ _ _))) (collide_nonneg' _ _ _ _ _ _))
    (add_nonneg (add_nonneg (Making.added_nonneg ..) (kem_nonneg ..)) (byte_nonneg n d h M))
end Refine.MoulinHelpedSealed.ChosenMoves.Unhit
