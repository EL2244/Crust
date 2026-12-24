import Refine.MoulinSealedBound.ChosenMoves.Proof.TransferStep
import Refine.MoulinSealedBound.ChosenMoves.Proof.TransferMean
/-! # What is won on the code is won on bytes -/
noncomputable section
namespace Refine.MoulinSealedBound.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.ChosenMoves MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open MoulinMajority.Sessions (Still)
open scoped ENNReal
variable {G : Setup} {α : Type}
variable {K : MoulinMajority.Kem}

/-- A call of the attacker as moves of the game on bytes. -/
def passed (K : MoulinMajority.Kem) : (x : Call G) → Prog (Threshold.Move (onBytes K G)) Threshold.Move.Reply x.Reply
  | .ora z => .ask (.oracle (.inl z)) .ret
  | .fn f => .ask (.oracle (.inr (.inl f))) .ret
  | .key j => .ask (.ideal none j) fun y => .ret (y.getD [])
  | .step i run x => if Short x then .ask (.step i run x) fun y => .ret (y.map (·.1)) else pure none
theorem lift_eq (A : Adversary G α) (y) : (lift K G α).run A y = (A fun i => (y.2 i).map fun s => (s.1.2.seed, s.1.1.1.2)).via (passed K) := by
  have (p : Prog (Call G) Call.Reply α) (U) : Prod.fst <$> (p.serve (lift K G α).host () >>= fun r => (lift K G α).last r.1 r.2).serve (keeps (lift K G α).ν) U =
      p.via (passed K) := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih =>
      cases x with
      | ora z => exact congrArg (Prog.ask _) (funext ih)
      | fn f => exact congrArg (Prog.ask _) (funext ih)
      | key j => exact congrArg (Prog.ask _) (funext fun y => ih _)
      | step i run x =>
        by_cases c : Short x
        · simp only [Prog.serve, Prog.via, lift, passed, if_pos c]; exact congrArg (Prog.ask _) (funext fun y => ih _)
        · simp only [Prog.serve, Prog.via, lift, passed, if_neg c]; exact ih _
  exact this _ _
/-- The state as the goals read it. -/
abbrev seen (c : Config (onBytes K G)) : Config (layered (wire K G)) := RealKem.plain (asRead c)
theorem corrupt_read (c : Config (onBytes K G)) (i) : (seen c).log.Corrupt i ↔ c.log.Corrupt i := by
  simp only [Log.Corrupt, asRead, RealKem.plain, List.mem_map]
  exact ⟨fun ⟨_, ⟨e, m, v⟩, u⟩ => by subst v; cases e <;> cases u; exact m, fun m => ⟨_, ⟨_, m, rfl⟩, rfl⟩⟩
theorem started_read (c : Config (onBytes K G)) (i run t) : (seen c).log.Started i run t ↔ c.log.Started i run t := by
  simp only [Log.Started, asRead, RealKem.plain, List.mem_map]
  refine ⟨fun ⟨o, n, _, ⟨e, m, v⟩, u⟩ => ?_, fun ⟨o, n, m⟩ => ⟨o, n, _, ⟨_, m, rfl⟩, rfl⟩⟩
  subst v
  rcases e with ⟨_, _, x | x, _, _⟩ | _ <;> cases u
  exact ⟨_, _, m⟩

variable (X : Tables) (e : (z : Spare G) → Spare.Ans G z) (seeds hedge : Party G → Dig) (spare : Party G × Party G → Dig)
abbrev at' (i : Party G) : Machine G := ⟨X, fun x => e (.inl x), fun x => e (.inr x), seeds, i, fun j => spare (Sessions.pairOf i j), hedge i⟩
theorem octet_eq (i) : (at' X e seeds hedge spare i).octet = tab X e := funext fun z => by rcases z with z | z | z | z <;> rfl
/-- The wallet of machine i. -/
abbrev walletOf {K : MoulinMajority.Kem} (c : Config (onBytes K G)) (i : Party G) : Wallet G := ⟨(c.state i).1.2, (c.state i).2.1⟩
/-- What holds in each state of the game on bytes. -/
structure Base (c : Config (onBytes X.K G)) : Prop where
  (shared : c.shared = fun j => (X.K.gen (seeds j)).1) (keys : ∀ i, (c.state i).1.1.1 = (fun j => spare (Sessions.pairOf i j), hedge i))
  (purse : ∀ i, (at' X e seeds hedge spare i).Keeps (walletOf c i)) (bad : ∀ i ∈ G.corrupt, c.log.Corrupt i)
/-- The step of machine i. -/
def stepAt (i : Party G) (x : Command (types G Unit) ⊕ Bid) (c : Config (onBytes X.K G)) : (Said G × Desk G) × Wallet G :=
  let M := at' X e seeds hedge spare i; M.runs (walletOf c i) ((c.state i).1.1.2.step i (wire X.K G) (M.ordered (c.state i).2.2 x))
/-- The answer to a call, and the state after it. -/
def next : (x : Call G) → Config (onBytes X.K G) → x.Reply × Config (onBytes X.K G)
  | .ora z, c => (X.ora z, c)
  | .fn f, c => (X.fn f, c)
  | .key j, c => (c.shared j, c)
  | .step i run x, c => if Short x ∧ ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t) then
      let z := stepAt X e seeds hedge spare i x c
      (some z.1.1, ⟨c.log.add (.step i run x z.1.1 []), @update _ _ (fun a b => propDecidable (a = b)) c.state i ((((c.state i).1.1.1, z.1.2), z.2.toPurse), z.2.tops, (c.state i).2.2.after z.1.1), c.shared⟩)
    else (none, c)
variable {X e seeds hedge spare}
theorem fixed_step {c : Config (onBytes X.K G)} (h : Base X e seeds hedge spare c) (i run x) (bad) :
    fixed (tab X e) (((onBytes X.K G).step i run x () (c.state i)).serve ((onBytes X.K G).link bad i) c.shared) =
      .pure ((let z := stepAt X e seeds hedge spare i x c; ((z.1.1, []), (((c.state i).1.1.1, z.1.2), z.2.toPurse), z.2.tops, (c.state i).2.2.after z.1.1)), c.shared) := by
  let M := at' X e seeds hedge spare i
  have plain {β : Type} (p : Making.Octets G β) (u) : (onOracles p).serve ((onBytes X.K G).link bad i) u = (·, u) <$> p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
  have hk := h.keys i; have hp : (c.state i).1.2.pk = M.pk := (h.purse i).2
  unfold stepAt walletOf
  generalize c.state i = s at hk hp ⊢
  obtain ⟨⟨⟨s₁, s₂⟩, b⟩, l, kp⟩ := s
  dsimp only at hk hp
  subst hk
  have st (o) : Still ((((s₂.step i (wire X.K G) o).via (Wish.real i M.spare M.hedge)).serve (Purse.use X.K i) b).serve (Making.serve b.pk) l) :=
    Keys.still_serve (Keys.still_serve ((quiet_desk ..).via (quiet_real _ _ _)) (quiet_use _ _) _) (quiet_noting _) _
  have so : Still (x.elim (pure ∘ .inl) fun y => (Sum.inr <$> Making.order b.pk X.K i kp y :
      Making.Octets G (Command (types G Unit) ⊕ Order G))) := by
    cases x
    exacts [.ret _, (quiet_order ..).map _]
  refine (congrArg _ (plain _ _)).trans ((Hop.fixed_eval _ (Still.map _ (so.bind fun o => (st o).map _)).1).trans
    (congrArg PMF.pure ?_))
  obtain ⟨sd, pk, md⟩ := b
  dsimp only at hp
  subst hp
  simp only [Hop.eval_map, Hop.eval_bind, ← octet_eq X e seeds hedge spare i]
  rcases x with y | y
  · rfl
  · simp only [Sum.elim_inr, Hop.eval_map]; rfl
theorem fixed_next {c : Config (onBytes X.K G)} (h : Base X e seeds hedge spare c) (x : Call G) :
    fixed (tab X e) ((passed X.K x).serve (Model.static fun c => c.T - 1 : Model (onBytes X.K G)).answer c) = .pure (next X e seeds hedge spare x c) := by
  cases x with
  | ora z => rfl
  | fn f => rfl
  | key j => simp only [passed, Prog.serve, Model.answer]; rw [if_pos nofun]; rfl
  | step i run x =>
    by_cases short : Short x
    swap; · simp only [passed, next, short, false_and, if_false]; rfl
    by_cases u : ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
    swap
    · simp only [passed, next, if_pos short, Prog.serve, Model.answer]
      rw [if_neg fun v => u ⟨v.1, v.2.2⟩, if_neg fun v => u v.2]; rfl
    simp only [passed, next, if_pos short, Prog.serve, Model.answer]
    rw [if_pos ⟨u.1, trivial, u.2⟩, if_pos ⟨short, u⟩]
    have one {β : Type} (f : Unit → Making.Octets G β) : fixed (tab X e) (sample (.pure ()) >>= f) = fixed (tab X e) (f ()) := PMF.pure_bind ..
    refine (Hop.fixed_bind ..).trans ?_
    erw [one, Hop.fixed_bind, fixed_step h i run x, PMF.pure_bind]
    exact PMF.pure_bind ..
abbrev Doubled (c : Config (onBytes X.K G)) : Prop := RealKem.Twice X.K (wire X.K G) (asRead c) ∨ Split c
theorem doubled_iff (c : Config (onBytes X.K G)) : Doubled c ↔ ∃ i ∉ G.corrupt, ¬ Machine.Once (walletOf c i) := by
  simp only [Doubled, RealKem.Twice, Split, Machine.Once, asRead, not_and_or, not_forall, ← exists_or, ← and_or_left, exists_prop]
theorem once_back {b b' : Wallet G} (g : Grows b b') (h : Machine.Once b') : Machine.Once b :=
  ⟨fun x u y v => h.1 x (g.2.1.subset u) y (g.2.1.subset v), fun x u y v => h.2 x (g.2.2.subset u) y (g.2.2.subset v)⟩
theorem next_base (wp : WishPart) {c : Config (onBytes X.K G)} (h : Base X e seeds hedge spare c) (x : Call G) :
    Base X e seeds hedge spare (next X e seeds hedge spare x c).2 ∧ (Doubled c → Doubled (next X e seeds hedge spare x c).2) := by
  cases x with
  | step i run x =>
    rw [next]; split
    swap; · exact ⟨h, id⟩
    obtain ⟨a₁, a₂⟩ := (wp G (at' X e seeds hedge spare i) (walletOf c i)).2.1 _ ((c.state i).1.1.2.step i (wire X.K G) ((at' X e seeds hedge spare i).ordered (c.state i).2.2 x))
    simp only [doubled_iff]
    refine ⟨⟨h.shared, fun j => ?_, fun j => ?_, fun j m => List.mem_cons_of_mem _ (h.bad j m)⟩, fun ⟨j, n, u⟩ => ⟨j, n, ?_⟩⟩
    all_goals
      by_cases q : j = i
      swap
      · simp only [walletOf, @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ q]
        first | exact h.keys j | exact h.purse j | exact u
      subst q; simp only [walletOf, update_self]
      first | exact h.keys j | exact ⟨a₂.1.trans (h.purse j).1, a₁.trans (h.purse j).2⟩ | exact fun v => u (once_back a₂ v)
  | _ => exact ⟨h, id⟩
theorem avg_one {β : Type} (p : PMF β) : avg p (fun _ => 1) = 1 := by simp [avg]
theorem doomed (wp : WishPart) (p : Prog (Call G) Call.Reply α) {ψ} (hψ : ∀ a c, Doubled c → 1 ≤ ψ (a, c)) : ∀ c, Base X e seeds hedge spare c → Doubled c →
    1 ≤ avg (fixed (tab X e) ((p.via (passed X.K)).serve (Model.static fun c => c.T - 1 : Model (onBytes X.K G)).answer c)) ψ := by
  induction p with
  | ret a => exact fun c _ t => (hψ a c t).trans_eq (avg_pure ..).symm
  | draw q k ih =>
    refine fun c h t => le_of_le_of_eq ?_ (avg_bind ..).symm
    exact le_of_eq_of_le (avg_one q).symm (Hop.avg_le_avg fun b _ => ih b c h t)
  | ask x k ih =>
    intro c h t
    have e₂ : fixed (tab X e) (((Prog.ask x k).via (passed X.K)).serve (Model.static fun c => c.T - 1 : Model (onBytes X.K G)).answer c) = _ :=
      (congrArg _ (Law.serve_bind ..)).trans ((Hop.fixed_bind ..).trans ((congrArg (PMF.bind · _) (fixed_next h x)).trans (PMF.pure_bind ..)))
    rw [e₂]
    exact ih _ _ (next_base wp h x).1 ((next_base wp h x).2 t)

variable (X e seeds hedge spare) (At : Party G → Wallet G → sealed.party.KeyGen → Bool → Held G → Prop)
  (Mv : Party G → Wallet G → sealed.party.Reshare → Bool → Held G → Prop)
structure Rel (w : World X.K G) (c : Config (onBytes X.K G)) : Prop where
  (base : Base X e seeds hedge spare c) (log : w.log = (seen c).log) (sound : w.broke = false) (seed : w.seed = seeds) (hedged : w.hedge = hedge)
  (desks : ∀ i, (at' X e seeds hedge spare i).Mirrors (walletOf c i) (At i) (Mv i) (w.bench i) (c.state i).1.1.2) (kept : ∀ i, (c.state i).2.2 = Machine.shelf (w.bench i))
variable {X e seeds hedge spare At Mv} (wp : WishPart) (l₁ : ∀ i, Lasts (At i)) (l₂ : ∀ i, Lasts (Mv i))
  (hO : ∀ i ∉ G.corrupt, ∀ k ∈ [0, 1, 3], (at' X e seeds hedge spare i).Opens (At i) (Mv i) k) (hF : ∀ i ∉ G.corrupt, ∀ k ∈ [0, 1, 3], (at' X e seeds hedge spare i).Feeds (At i) (Mv i) k)
include wp l₁ l₂ hO hF
theorem moved (x : Call G) {w : World X.K G} {c} (h : Rel X e seeds hedge spare At Mv w c) (n : ¬ Doubled (next X e seeds hedge spare x c).2) :
    (World.move X x w).1 = (next X e seeds hedge spare x c).1 ∧ Rel X e seeds hedge spare At Mv (World.move X x w).2 (next X e seeds hedge spare x c).2 := by
  cases x with
  | ora z => exact ⟨rfl, h⟩
  | fn f => exact ⟨rfl, h⟩
  | key j => exact ⟨by rw [next, h.base.shared, ← h.seed]; rfl, h⟩
  | step i run x =>
    have iff : (Short x ∧ ¬ w.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t)) ↔
        (Short x ∧ ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)) := by simp only [h.log, corrupt_read, started_read]
    have nb := (next_base wp h.base (.step i run x)).1
    by_cases u : Short x ∧ ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
    swap; · simp only [World.move, next, if_neg u, if_neg fun v => u (iff.1 v)]; exact ⟨trivial, h⟩
    have one : Machine.Once (stepAt X e seeds hedge spare i x c).2 := by_contra fun v => n ((doubled_iff _).2 ⟨i, fun m => u.2.1 (h.base.bad i m), by
      simp only [next, if_pos u, walletOf, update_self]; exact v⟩)
    have hi : i ∉ G.corrupt := fun m => u.2.1 (h.base.bad i m)
    have sa : stepAt X e seeds hedge spare i x c = (at' X e seeds hedge spare i).runs (walletOf c i) ((c.state i).1.1.2.step i (wire X.K G)
        ((at' X e seeds hedge spare i).ordered (Machine.shelf (w.bench i)) x)) := by rw [stepAt, h.kept i]
    obtain ⟨y, ey, e₁, m, kp⟩ := Machine.step_mirrors wp (l₁ i) (l₂ i) (hO i hi) (hF i hi) (h.base.purse i) (h.desks i) x u.1 (sa ▸ one)
    erw [← sa] at e₁ m
    have ey : step X (fun j => (X.K.gen (w.seed j)).1) i (w.seed i) (w.hedge i) (w.bench i) x = some y := by rw [h.seed, h.hedged]; exact ey
    simp only [next, if_pos u] at nb
    simp only [World.move, next, if_pos u, if_pos (iff.2 u), ey]
    refine ⟨congrArg some e₁, nb, ?_, h.sound, h.seed, h.hedged, fun j => ?_, fun j => ?_⟩
    · show w.log.add _ = _
      rw [h.log, e₁]; simp only [seen, asRead, RealKem.plain, Log.add, List.map_cons]; try rfl
    · by_cases v : j = i
      · subst v; simp only [walletOf, update_self]; exact m
      · simp only [walletOf, update_of_ne v, @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ v]; exact h.desks j
    · by_cases v : j = i
      · subst v; simp only [update_self]; rw [kp, h.kept, e₁]
      · simp only [update_of_ne v, @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ v]; exact h.kept j
theorem simulates (p : Prog (Call G) Call.Reply α) {φ ψ} (top : ∀ y, φ y ≤ 1) (hψ : ∀ a c, Doubled c → 1 ≤ ψ (a, c))
    (hφ : ∀ a w c, Rel X e seeds hedge spare At Mv w c → φ (a, w) ≤ ψ (a, c)) :
    ∀ (w : World X.K G) c, Rel X e seeds hedge spare At Mv w c → avg (lawWith (fun x w => .pure (World.move X x w)) p w) φ ≤
      avg (fixed (tab X e) ((p.via (passed X.K)).serve (Model.static fun c => c.T - 1 : Model (onBytes X.K G)).answer c)) ψ := by
  induction p with
  | ret a => exact fun w c h => (avg_pure ..).trans_le ((hφ a w c h).trans_eq (avg_pure ..).symm)
  | draw q k ih => exact fun w c h => (avg_bind ..).trans_le ((Hop.avg_le_avg fun b _ => ih b w c h).trans_eq (avg_bind ..).symm)
  | ask x k ih =>
    intro w c h
    have e₂ : fixed (tab X e) (((Prog.ask x k).via (passed X.K)).serve (Model.static fun c => c.T - 1 : Model (onBytes X.K G)).answer c) = _ :=
      (congrArg _ (Law.serve_bind ..)).trans ((Hop.fixed_bind ..).trans ((congrArg (PMF.bind · _) (fixed_next h.base x)).trans (PMF.pure_bind ..)))
    by_cases t : Doubled (next X e seeds hedge spare x c).2
    · rw [e₂]; exact le_trans ((Hop.avg_le_avg fun b _ => top b).trans_eq (avg_one _)) (doomed wp _ hψ _ (next_base wp h.base x).1 t)
    obtain ⟨e₁, h'⟩ := moved wp l₁ l₂ hO hF x h t
    rw [e₂, lawWith, PMF.pure_bind, ← e₁]
    exact ih _ _ _ h'
omit wp l₁ l₂ hO hF
/-- Calls of H and ExpandA as calls of the process. -/
abbrev low {β : Type} (p : Moulin.Proof.Box.X β) : Prog (Oracle G) (Oracle.Ans G) β := p.via fun z => .ask (.inl (.inl z)) .ret
theorem fixed_low {β : Type} (p : Moulin.Proof.Box.X β) : fixed (tab X e) ((low p).via (Making.oracle (G := G) (fun _ => []) fun _ => [])) = fixed (table (G := G) X) (low p) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
/-- The goal reads the log, the public parts and the points of stored shares, H and ExpandA alone. -/
def Reads (win : Goal (layered (wire K G)) α) : Prop := ∀ a (c c' : Config (layered (wire K G))), c.log = c'.log →
  (∀ i, (c.state i).2.records.map (fun y => (y.1, y.2.1)) = (c'.state i).2.records.map fun y => (y.1, y.2.1)) → ∃ p, win a c = low p ∧ win a c' = low p
theorem reads_log (P : Claim → Log (layered (wire K G)) → Prop) : Reads (G := G) (fun (f : Claim) g =>
    (layered (wire K G)).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2 >>= fun v => pure (v ∧ P f g.log)) := fun f c c' e₁ _ =>
  ⟨(do KeyOnly.accepts MoulinMajority.hash 55 ⟨f.1.rho, ← call (Ora.a f.1.rho), high f.1.t⟩ f.2.1 f.2.2 : Moulin.Proof.Box.X Prop) >>= fun v => pure (v ∧ P f c.log),
    (Hop.via_bind _ _ fun v => pure (v ∧ P f c.log)).symm, by rw [e₁]; exact (Hop.via_bind _ _ fun v => pure (v ∧ P f c'.log)).symm⟩
theorem reads_found (Q : Log (layered (wire K G)) → Prop) : Reads (G := G) (fun (a : Guess G) g => found a g >>= fun v => pure (v ∧ Q g.log)) := fun a c c' e₁ e₂ => by
  have k (i key P) : Sealed.OnBytes.ChosenMoves.Keeps c' i key P = Sealed.OnBytes.ChosenMoves.Keeps c i key P := by
    have (c : Config (layered (wire K G))) : (∃ y ∈ (c.state i).2.records, y.1 = key ∧ P y.2.1) ↔
        ∃ y ∈ (c.state i).2.records.map (fun y => (y.1, y.2.1)), y.1 = key ∧ P y.2 := by simp only [List.mem_map, exists_exists_and_eq_and]
    simp only [Sealed.OnBytes.ChosenMoves.Keeps, this, e₁, e₂]
  cases a with
  | key x s => exact ⟨.ask (.a x.rho) fun A => .ret ((Stored c.log x ∧ Moulin.Proof.Box.Finds A x.t s) ∧ Q c.log), rfl, e₁ ▸ rfl⟩
  | modP i x y => exact ⟨.ret _, rfl, by simp only [found, k, e₁]; rfl⟩
  | modQ i x y => exact ⟨.ret _, rfl, by simp only [found, k, e₁]; rfl⟩
theorem reads_exposed : Reads (RealKem.exposed (wire K G)) := reads_found fun w => Budget w ∧ Capped w
theorem records_eq {M : Machine G} {b At Mv d d'} (h : M.Mirrors b At Mv d d') :
    ((d.shares.map fun x => ((bytes x.2.public.name.val, x.1, Keys.pointsOf x.2, ⟨fun _ => none, ∅⟩) : Bytes × Record G)).map (·.2)).map (fun y => (y.1, y.2.1)) =
      d'.records.map fun y => (y.1, y.2.1) := by
  rw [Desk.records, List.map_map, List.map_map, List.map_map]
  have := h.shares
  generalize d.shares = l at this; generalize d'.named = l' at this
  induction this with
  | nil => rfl
  | cons u _ ih => exact congrArg₂ _ (Prod.ext u.key.symm u.points) ih
theorem parts_at (us : UsingPart) (mk : MakingPart) (mv : MovingPart) (hT : Suits G X.K) (e seeds hedge spare) :
    ∃ (At : Party G → Wallet G → sealed.party.KeyGen → Bool → Held G → Prop) (Mv : Party G → Wallet G → sealed.party.Reshare → Bool → Held G → Prop), (∀ i, Lasts (At i)) ∧ (∀ i, Lasts (Mv i)) ∧
      ∀ i ∉ G.corrupt, ∀ k ∈ [0, 1, 3], (at' X e seeds hedge spare i).Opens (At i) (Mv i) k ∧ (at' X e seeds hedge spare i).Feeds (At i) (Mv i) k := by
  have one (i) : ∃ At Mv, Lasts At ∧ Lasts Mv ∧ (i ∉ G.corrupt → ∀ k ∈ [0, 1, 3], (at' X e seeds hedge spare i).Opens At Mv k ∧ (at' X e seeds hedge spare i).Feeds At Mv k) := by
    by_cases n : i ∈ G.corrupt
    · exact ⟨fun _ _ _ _ => True, fun _ _ _ _ => True, fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial, fun u => (u n).elim⟩
    have ok : (at' X e seeds hedge spare i).Ok := ⟨hT, n⟩
    obtain ⟨At, l₁, h₁⟩ := mk G _ ok
    obtain ⟨Mv, l₂, h₃⟩ := mv G _ ok
    refine ⟨At, Mv, l₁, l₂, fun _ k m => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    exacts [us G _ ok _ _ l₁ l₂, h₁ _ l₂, h₃ _ l₁]
  choose At Mv a b c using one
  exact ⟨At, Mv, a, b, c⟩
theorem play_le (wp : WishPart) (us : UsingPart) (mk : MakingPart) (mv : MovingPart) (hT : Suits G X.K) {win : Goal (layered (wire X.K G)) α} (hw : Reads win)
    (A : Adversary G α) (e) : play X win A True ≤ fixed (tab X e) ((Model.static fun c => c.T - 1 : Model (onBytes X.K G)).game G.corrupt
      (fun a g => (· ∨ RealKem.Twice X.K (wire X.K G) (asRead g) ∨ Split g) <$> (win a (RealKem.plain (asRead g))).via (Making.oracle (fun _ => []) fun _ => [])) ((lift X.K G α).run A)) True := by
  have bind' {β γ : Type} (p : PMF β) (f : β → PMF γ) (φ) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind ..
  have setup : fixed (tab X e) (onBytes X.K G).setup = (unif (Party G × Party G → Dig)).bind fun spare => (unif (Party G → Dig)).bind fun hedge =>
      (unif (Party G → Dig)).bind fun seeds => .pure (([], ()), fun i => ((((fun j => spare (Sessions.pairOf i j), hedge i), {}),
        { seed := seeds i, pk := RealKem.publicKeys X.K seeds }), [], []), RealKem.publicKeys X.K seeds) := rfl
  have const {β : Type} (p : PMF β) (c : ℝ≥0∞) : c = avg p fun _ => c := by simp [avg, ENNReal.tsum_mul_right]
  rw [← avg_true, ← avg_true, play, Model.game, Model.play, Hop.fixed_bind, Hop.fixed_bind, setup, PMF.bind_bind, PMF.bind_bind, bind', bind']
  refine (const (unif (Party G × Party G → Dig)) _).trans_le (Hop.avg_le_avg fun spare _ => ?_)
  rw [PMF.bind_bind, bind']
  refine Hop.avg_le_avg fun hedge _ => ?_
  rw [PMF.bind_bind, bind', bind']
  refine Hop.avg_le_avg fun seeds _ => ?_
  rw [PMF.pure_bind, bind', bind']
  obtain ⟨At, Mv, l₁, l₂, all⟩ := parts_at us mk mv hT e seeds hedge spare
  dsimp only
  rw [lift_eq]
  refine le_of_eq_of_le (congrArg (fun u => avg (lawWith _ (A u) _) _) (funext fun i => ?_))
    (simulates (At := At) (Mv := Mv) wp l₁ l₂ (fun i n k m => (all i n k m).1) (fun i n k m => (all i n k m).2) _ (fun y => ?_) (fun a c t => ?_)
      (fun a w c h => ?_) _ _ ⟨⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun i m => ?_⟩, ?_, rfl, rfl, rfl, fun i => ⟨rfl, .nil, fun _ => .none⟩, fun _ => rfl⟩)
  · dsimp only; split_ifs <;> rfl
  · exact (Hop.avg_le_avg fun b _ => by split_ifs <;> simp).trans_eq (avg_one _)
  · dsimp only
    rw [Hop.fixed_map, Hop.avg_map]
    exact (avg_one _).symm.trans_le (Hop.avg_le_avg fun b _ => by simp [show RealKem.Twice X.K (wire X.K G) (asRead c) ∨ Split c from t])
  · obtain ⟨p, e₁, e₂⟩ := hw a w.read (seen c) h.log fun i => records_eq (h.desks i)
    dsimp only
    rw [e₁, e₂, Hop.fixed_map, fixed_low, Hop.avg_map, Hop.avg_map]
    refine Hop.avg_le_avg fun b _ => ?_
    simp only [h.sound, Function.comp, Bool.false_eq_true, false_or]
    by_cases u : b <;> simp [u]
  · simpa [Log.Corrupt] using m
  · simp [seen, asRead, RealKem.plain, List.map_map, Function.comp_def]
theorem transfer_of (wp : WishPart) (us : UsingPart) (mk : MakingPart) (mv : MovingPart) : Transfer := fun _ K r hT =>
  ⟨fun A => upper_le K r _ _ fun _ e => play_le wp us mk mv hT (reads_log fun f w => Stored w f.1 ∧ ¬ Excused w f.1 f.2.1 ∧ Budget w ∧ Capped w) A e,
    fun A => upper_le K r _ _ fun _ e => play_le wp us mk mv hT (reads_log fun f w => Stored w f.1 ∧ ¬ ExcusedHere w f.1 f.2.1 ∧ Budget w ∧ Capped w) A e,
    fun A => upper_le K r _ _ fun _ e => play_le wp us mk mv hT reads_exposed A e⟩
end Refine.MoulinSealedBound.ChosenMoves
