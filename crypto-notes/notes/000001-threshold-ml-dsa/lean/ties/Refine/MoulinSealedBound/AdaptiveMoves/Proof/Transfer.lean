import Refine.MoulinSealedBound.AdaptiveMoves.Proof.Plan
import Refine.MoulinSealedBound.AdaptiveMoves.Proof.Mean
/-! # The code's world and the game on bytes with falls, at fixed tables -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden downTable upHandle upRing upRecord upPurse upState Fills SameStep)
open MoulinMajority (Fun Vals fixedPoint collision)
open MoulinMajority.Adaptive (Setup Party KeyInfo lossFalls forgerFallsLate)
open MoulinMajority.Adaptive.Sessions (types)
open MoulinMajority.Adaptive.Sealed (oldTypes upRequest)
open Refine.Moulin (Tables Rest upper part)
open Moulin.Proof.Box (Ora)
open Aeneas.Std moulin_majority
open scoped ENNReal
open MoulinMajority.Adaptive.Sessions (pairOf)
variable {G : Setup} {α β : Type} {T : Site} {K : MoulinMajority.Kem}

/-- A call of the attacker as moves of the game on bytes. -/
def passed (T : Site) (K : MoulinMajority.Kem) : (x : Call G) → Prog (Threshold.Move (onBytes T K G)) Threshold.Move.Reply x.Reply
  | .ora z => .ask (.oracle (.inl z)) .ret
  | .fn f => .ask (.oracle (.inr (.inl f))) .ret
  | .spare x => .ask (.oracle (.inr (.inr x))) .ret
  | .key j => .ask (.ideal none j) fun y => .ret (y.getD [])
  | .step i run x => if Short x then .ask (.step i run (upBidden x)) fun y => .ret (y.map (·.1)) else pure none
  | .fall i => .ask (.corrupt i) fun y => .ret (y.map fun m => (m, recorded m.2))
theorem lifted_eq (A : Adversary G α) (y) : lifted T K A y = (A ()).via (passed T K) := by
  have (p : Prog (Call G) Call.Reply α) : (p.serve (lift T K G α).host () >>= fun r => (lift T K G α).last r.1 r.2) = p.via (passed T K) := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih =>
      cases x with
      | step i run x =>
        by_cases c : Short x
        · simp only [Prog.serve, Prog.via, lift, passed, if_pos c]; exact congrArg (Prog.ask _) (funext fun y => ih _)
        · simp only [Prog.serve, Prog.via, lift, passed, if_neg c]; exact ih _
      | key j | fall i => exact congrArg (Prog.ask _) (funext fun y => ih _)
      | _ => exact congrArg (Prog.ask _) (funext ih)
  exact this _
theorem read_bad (c : Config (onBytes T K G)) (i) : (asRead c).log.Corrupt i ↔ c.log.Corrupt i := by
  refine ⟨fun u => ?_, fun u => List.mem_map.2 ⟨_, u, rfl⟩⟩
  obtain ⟨e, m, q⟩ := List.mem_map.1 u
  cases e <;> cases q; exact m
theorem read_started (c : Config (onBytes T K G)) (i run t) : (asRead c).log.Started i run t ↔ c.log.Started i run t := by
  refine ⟨fun ⟨o, n, u⟩ => ?_, fun ⟨o, n, u⟩ => ⟨o, n, List.mem_map.2 ⟨_, u, rfl⟩⟩⟩
  obtain ⟨e, m, q⟩ := List.mem_map.1 u
  rcases e with ⟨_, _, _ | _, _, _⟩ | _ <;> cases q; exact ⟨_, _, m⟩
theorem twice_iff (c : Config (onBytes T K G)) : Twice (asRead c) ↔ ∃ i, ¬ Once (c.state i).1.2 := by
  simp only [Twice, Once, asRead, not_forall, exists_prop]
theorem once_back {b b' : Purse G} (g : b.made <+: b'.made) (h : Once b') : Once b := fun x u y v => h x (g.subset u) y (g.subset v)
theorem avg_one (p : PMF β) : avg p (fun _ => 1) = 1 := by simp [avg]

variable (T) (X : Tables) (e : (x : Spot G ⊕ More G) → Two Spot.Ans More.Ans x)
theorem fixed_reading (p : Octets G β) : fixed e (p.via (reading X)) = fixed (spared X e) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => rcases z with z | z | z <;> exact ih _
/-- The answer to a call, and the state after it. -/
def next : (x : Call G) → Config (onBytes T X.K G) → x.Reply × Config (onBytes T X.K G)
  | .ora z, c => (X.ora z, c)
  | .fn f, c => (X.fn f, c)
  | .spare x, c => (e x, c)
  | .key j, c => (c.shared j, c)
  | .step i run x, c => if Short x ∧ ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t) then
      let z := stepAt T X.K (spared X e) i (upBidden x) (c.state i)
      (some z.1, ⟨c.log.add (.step i run (upBidden x) z.1 []), @update _ _ (fun a b => propDecidable (a = b)) c.state i z.2, c.shared⟩)
    else (none, c)
  | .fall i, c => if c.log.Corrupt i then (none, c) else (some (c.state i, recorded (c.state i).2), { c with log := c.log.add (.corrupt i) })
variable {T X e}
theorem fixed_next (still : StillPart) (x : Call G) (c : Config (onBytes T X.K G)) :
    fixed (spared X e) ((passed T X.K x).serve (modelOnBytes T X.K G).answer c) = .pure (next T X e x c) := by
  cases x with
  | ora z => rfl
  | fn f => rfl
  | spare x => rfl
  | key j => simp only [passed, Prog.serve, Model.answer]; rw [if_pos nofun]; rfl
  | fall i =>
    simp only [passed, Prog.serve, Model.answer, next]
    by_cases u : c.log.Corrupt i
    · rw [if_neg fun v => v.2 u, if_pos u]; rfl
    · rw [if_pos ⟨trivial, u⟩, if_neg u]; rfl
  | step i run x =>
    have left : (upBidden x).isLeft = x.isLeft := Sum.isLeft_map ..
    by_cases short : Short x
    swap; · simp only [passed, next, short, false_and, if_false]; rfl
    by_cases u : ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
    swap
    · simp only [passed, next, if_pos short, Prog.serve, Model.answer]
      rw [if_neg fun v => u ⟨v.1, left ▸ v.2.2⟩, if_neg fun v => u v.2]; rfl
    simp only [passed, next, if_pos short, Prog.serve, Model.answer]
    rw [if_pos ⟨u.1, trivial, left ▸ u.2⟩, if_pos ⟨short, u⟩]
    have one {β : Type} (f : Unit → Octets G β) : fixed (spared X e) (sample (.pure ()) >>= f) = fixed (spared X e) (f ()) := PMF.pure_bind ..
    refine (Hop.fixed_bind ..).trans ?_
    erw [one, Hop.fixed_bind, (still G T X.K (spared X e) i (upBidden x) (c.state i)).1 run, PMF.pure_bind]
    exact PMF.pure_bind ..
theorem fixed_ask (still : StillPart) (x : Call G) (k : x.Reply → Prog (Call G) Call.Reply α) (c : Config (onBytes T X.K G)) :
    fixed (spared X e) (((Prog.ask x k).via (passed T X.K)).serve (modelOnBytes T X.K G).answer c) =
      fixed (spared X e) (((k (next T X e x c).1).via (passed T X.K)).serve (modelOnBytes T X.K G).answer (next T X e x c).2) :=
  (congrArg _ (Law.serve_bind ..)).trans ((Hop.fixed_bind ..).trans ((congrArg (PMF.bind · _) (fixed_next still x c)).trans (PMF.pure_bind ..)))
theorem next_twice (still : StillPart) (x : Call G) {c : Config (onBytes T X.K G)} (h : Twice (asRead c)) : Twice (asRead (next T X e x c).2) := by
  cases x with
  | step i run x =>
    rw [next]; split
    swap; · exact h
    obtain ⟨j, u⟩ := (twice_iff _).1 h
    refine (twice_iff _).2 ⟨j, ?_⟩
    by_cases q : j = i
    · subst q; simp only [update_self]; exact fun v => u (once_back (still G T X.K _ j _ _).2.2.2.2 v)
    · simp only [@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ q]; exact u
  | fall i => rw [next]; split <;> exact h
  | _ => exact h
theorem doomed (still : StillPart) (p : Prog (Call G) Call.Reply α) {ψ} (hψ : ∀ a c, Twice (asRead c) → 1 ≤ ψ (a, c)) : ∀ c, Twice (asRead c) →
    1 ≤ avg (fixed (spared X e) ((p.via (passed T X.K)).serve (modelOnBytes T X.K G).answer c)) ψ := by
  induction p with
  | ret a => exact fun c t => (hψ a c t).trans_eq (avg_pure ..).symm
  | draw q k ih =>
    refine fun c t => le_of_le_of_eq ?_ (avg_bind ..).symm
    exact le_of_eq_of_le (avg_one q).symm (Hop.avg_le_avg fun b _ => ih b c t)
  | ask x k ih => intro c t; rw [fixed_ask still]; exact ih _ _ (next_twice still x t)
theorem memory_cons (still : StillPart) {i s l m} (h : fixed e (memory T X i s l) = .pure m) (x) :
    fixed e (memory T X i s (x :: l)) = .pure (stepAt T X.K (spared X e) i (upBidden x) m).2 := by
  rw [memory, Hop.fixed_bind, h, PMF.pure_bind, Hop.fixed_map, fixed_reading, (still G T X.K (spared X e) i (upBidden x) m).1 0]; exact PMF.pure_map ..

variable (T X e) (seeds hedge : Party G → Dig) (spare : Party G × Party G → Dig)
/-- What stays fixed for machine i. -/
abbrev frame (i : Party G) : Frame G := ⟨T, X, e, seeds, i, fun j => spare (pairOf i j), hedge i⟩
variable (St : Party G → Bench G → Store G × Desk G → Prop)
structure Rel (w : World X.K G) (c : Config (onBytes T X.K G)) : Prop where
  (log : w.log = (asRead c).log) (sound : w.broke = false) (pk : w.pk = c.shared) (store : ∀ i, w.store i = (frame T X e seeds hedge spare i).first)
  (desks : ∀ i, St i (w.bench i) (c.state i)) (redone : ∀ i, fixed e (memory T X i (w.store i) (w.taken i)) = .pure (c.state i))
/-- The relation gives what the memory holds of the code, and each step keeps it. -/
def Kept : Prop := ∀ i, let F := frame T X e seeds hedge spare i
  (∀ d m, St i d m → Holds T X e i d m) ∧ ∀ d m x, St i d m → Short x → Once (F.next x m).2.1.2 → ∃ d', coded T X i F.first d x = some ((F.next x m).1, d') ∧ St i d' (F.next x m).2
variable {T X e seeds hedge spare St}
theorem moved (still : StillPart) (t : Kept T X e seeds hedge spare St) (x : Call G) {w : World X.K G} {c} (h : Rel T X e seeds hedge spare St w c)
    (n : ¬ Twice (asRead (next T X e x c).2)) :
    ∃ w', fixed e (World.move T X x w) = .pure ((next T X e x c).1, w') ∧ Rel T X e seeds hedge spare St w' (next T X e x c).2 := by
  have bad (i) : w.log.Corrupt i ↔ c.log.Corrupt i := h.log ▸ read_bad c i
  cases x with
  | ora z => exact ⟨w, rfl, h⟩
  | fn f => exact ⟨w, rfl, h⟩
  | spare x => exact ⟨w, rfl, h⟩
  | key j => exact ⟨w, by rw [next, ← h.pk]; rfl, h⟩
  | fall i =>
    by_cases u : c.log.Corrupt i
    · refine ⟨w, ?_, by rw [next, if_pos u]; exact h⟩
      rw [World.move, if_pos ((bad i).2 u), next, if_pos u]; rfl
    rw [next, if_neg u]
    refine ⟨{ w with log := w.log.add (.corrupt i) }, ?_, congrArg (Log.add · _) h.log, h.sound, h.pk, h.store, h.desks, h.redone⟩
    rw [World.move, if_neg (mt (bad i).1 u), Hop.fixed_map, h.redone, ((t i).1 _ _ (h.desks i)).2.1]; exact PMF.pure_map ..
  | step i run x =>
    have iff : (Short x ∧ ¬ w.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t)) ↔
        (Short x ∧ ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)) := by simp only [h.log, read_bad, read_started]
    by_cases u : Short x ∧ ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
    swap; · simp only [World.move, next, if_neg u, if_neg fun v => u (iff.1 v)]; exact ⟨w, rfl, h⟩
    have one : Once (stepAt T X.K (spared X e) i (upBidden x) (c.state i)).2.1.2 := by_contra fun v => n ((twice_iff _).2 ⟨i, by
      simp only [next, if_pos u, update_self]; exact v⟩)
    obtain ⟨d', ey, m⟩ := (t i).2 _ _ x (h.desks i) u.1 one
    rw [← h.store] at ey
    simp only [World.move, next, if_pos u, if_pos (iff.2 u), ey]
    refine ⟨_, rfl, congrArg (Log.add · _) h.log, h.sound, h.pk, h.store, fun j => ?_, fun j => ?_⟩
    · by_cases q : j = i
      · subst q; simp only [update_self]; exact m
      · simp only [update_of_ne q, @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ q]; exact h.desks j
    · by_cases q : j = i
      · subst q; simp only [update_self]; exact memory_cons still (h.redone j) x
      · simp only [update_of_ne q, @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ q]; exact h.redone j
theorem simulates (still : StillPart) (t : Kept T X e seeds hedge spare St) (p : Prog (Call G) Call.Reply α) {φ ψ} (top : ∀ y, φ y ≤ 1)
    (hψ : ∀ a c, Twice (asRead c) → 1 ≤ ψ (a, c)) (hφ : ∀ a w c, Rel T X e seeds hedge spare St w c → φ (a, w) ≤ ψ (a, c)) :
    ∀ (w : World X.K G) c, Rel T X e seeds hedge spare St w c →
    avg (fixed e (p.serve (World.move T X) w)) φ ≤ avg (fixed (spared X e) ((p.via (passed T X.K)).serve (modelOnBytes T X.K G).answer c)) ψ := by
  induction p with
  | ret a => exact fun w c h => (avg_pure ..).trans_le ((hφ a w c h).trans_eq (avg_pure ..).symm)
  | draw q k ih => exact fun w c h => (avg_bind ..).trans_le ((Hop.avg_le_avg fun b _ => ih b w c h).trans_eq (avg_bind ..).symm)
  | ask x k ih =>
    intro w c h
    rw [fixed_ask still]
    by_cases n : Twice (asRead (next T X e x c).2)
    · exact le_trans ((Hop.avg_le_avg fun b _ => top b).trans_eq (avg_one _)) (doomed still _ hψ _ n)
    obtain ⟨w', e₀, h'⟩ := moved still t x h n
    have e₁ : fixed e ((Prog.ask x k).serve (World.move T X) w) = fixed e ((k (next T X e x c).1).serve (World.move T X) w') :=
      (Hop.fixed_bind ..).trans ((congrArg (PMF.bind · _) e₀).trans (PMF.pure_bind ..))
    rw [e₁]; exact ih _ _ _ h'

/-! ## The set-up -/
theorem setup_form {y} (m : y ∈ (fixed (spared X e) (onBytes T X.K G).setup).support) : ∃ seeds hedge spare,
    y = (([], ()), fun i => ((frame T X e seeds hedge spare i).first, {}), publicKeys (gear X.K G) seeds) := by
  obtain ⟨spare, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨hedge, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨seeds, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  exact ⟨seeds, hedge, spare, (PMF.mem_support_pure_iff ..).1 m⟩
/-- After a set-up the relation holds, and each step keeps it. -/
theorem started (h : StepPart) (hT : Suits T G X.K) {y} (m : y ∈ (fixed (spared X e) (onBytes T X.K G).setup).support) :
    ∃ seeds hedge spare St, Kept T X e seeds hedge spare St ∧
      Rel T X e seeds hedge spare St { log := ⟨y.1, []⟩, pk := y.2.2, store := fun i => (y.2.1 i).1 } ⟨⟨y.1, []⟩, y.2.1, y.2.2⟩ := by
  obtain ⟨seeds, hedge, spare, rfl⟩ := setup_form m
  choose St h₀ h₁ h₂ using fun i => h G (frame T X e seeds hedge spare i) hT
  exact ⟨seeds, hedge, spare, St, fun i => ⟨h₁ i, h₂ i⟩, rfl, rfl, rfl, fun _ => rfl, h₀, fun _ => rfl⟩
/-- The goal reads the log, and the public parts and the points of stored shares. -/
def Reads (win : Goal (layered (gear K G)) α) : Prop := ∀ a (c c' : Config (layered (gear K G))), c.log = c'.log →
  (∀ i, (c.state i).2.records.map (fun y => (y.1, y.2.1)) = (c'.state i).2.records.map fun y => (y.1, y.2.1)) → win a c = win a c'
theorem reads_log (P : Claim → Log (layered (gear K G)) → Prop) : Reads (fun (f : Claim) g =>
    (layered (gear K G)).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2 >>= fun v => pure (v ∧ P f g.log)) := fun f c c' e₁ _ => by simp only [e₁]
theorem reads_found (Q : Log (layered (gear K G)) → Prop) : Reads (fun (a : Guess G) g => found a g >>= fun v => pure (v ∧ Q g.log)) := fun a c c' e₁ e₂ => by
  have k (i key P) : Keeps c i key P = Keeps c' i key P := by
    have (c : Config (layered (gear K G))) : (∃ y ∈ (c.state i).2.records, y.1 = key ∧ P y.2.1) ↔
        ∃ y ∈ (c.state i).2.records.map (fun y => (y.1, y.2.1)), y.1 = key ∧ P y.2 := by simp only [List.mem_map, exists_exists_and_eq_and]
    simp only [Keeps, this, e₁, e₂]
  cases a <;> simp only [found, k, e₁]
/-- The verdict of the game on bytes. -/
abbrev verdict (T : Site) (win : Goal (layered (gear K G)) α) : Goal (onBytes T K G) α :=
  fun a g => (· ∨ Twice (asRead g)) <$> (win a (asRead g)).via (T.oracle (fun _ => []) fun _ => [])
theorem play_le (h : StepPart) (still : StillPart) (hT : Suits T G X.K) {win : Goal (layered (gear X.K G)) α} (hw : Reads win) (A : Adversary G α) (e) :
    fixed e (play T X win A) True ≤ fixed (spared X e) ((modelOnBytes T X.K G).game ∅ (verdict T win) (lifted T X.K A)) True := by
  have bind' {β γ : Type} (p : PMF β) (f : β → PMF γ) (φ) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind ..
  rw [← avg_true, ← avg_true, play, Model.game, Model.play, Hop.fixed_bind, Hop.fixed_bind, Hop.fixed_bind, fixed_reading, PMF.bind_bind, bind', bind']
  refine Hop.avg_le_avg fun y m => ?_
  obtain ⟨seeds, hedge, spare, St, t, r⟩ := started h hT m
  obtain ⟨pub, st, sh⟩ := y
  dsimp only
  rw [lifted_eq, Finset.toList_empty, Hop.fixed_bind, bind', bind']
  refine simulates still t _ (fun y => ?_) (fun a c u => ?_) (fun a w c u => ?_) _ _ r
  · exact (Hop.avg_le_avg fun b _ => by split_ifs <;> simp).trans_eq (avg_one _)
  · dsimp only
    rw [Hop.fixed_map, Hop.avg_map]
    exact (avg_one _).symm.trans_le (Hop.avg_le_avg fun b _ => by simp [u])
  · dsimp only
    rw [Hop.fixed_bind, Hop.fixed_map, fixed_reading, hw a w.read (asRead c) u.log fun i => ?_, bind', Hop.avg_map]
    · refine Hop.avg_le_avg fun b _ => ?_
      simp only [u.sound, Bool.false_eq_true, false_or]
      by_cases v : b <;> simp [v]
    · simp only [World.read, asRead, Desk.records, ((t i).1 _ _ (u.desks i)).2.1, recorded, List.map_map]; rfl
theorem chance_le (h : StepPart) (still : StillPart) (r) (hT : Suits T G K) {win : Goal (layered (gear K G)) α} (hw : Reads win) (A) :
    chance T K r win A ≤ reach T K win (lifted T K A) := upper_le K r _ _ fun d e => play_le (X := tablesOf K r d) h still hT hw A e
theorem transfer_of (h : StepPart) (still : StillPart) : Transfer := fun _ _ _ r hT =>
  ⟨chance_le h still r hT (reads_log fun f w => Stored w f.1 ∧ ¬ Excused w f.1 f.2.1 ∧ Budget w ∧ Capped w), chance_le h still r hT (reads_found fun w => Budget w ∧ Capped w)⟩
end Refine.MoulinSealedBound.AdaptiveMoves
