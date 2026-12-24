import Refine.MoulinHelpedSealed.Proof.TransferStep
import Refine.MoulinHelpedSealed.Proof.TransferMean
import Refine.MoulinHelpedSealed.Proof.Stores
/-! # The code's world and the game on bytes, at fixed tables -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open MoulinHelped.Sessions (Still mine)
open MoulinHelped.Linking.Mch (At at_bind at_pure at_map at_draw at_any)
open scoped ENNReal
variable {N : Setting G V}

/-- A call of the attacker as moves of the game on bytes. -/
def passed (N : Setting G V) : (x : Call G V) → Prog (Threshold.Move (onBytes N)) Threshold.Move.Reply x.Reply
  | .ora z => .ask (.oracle (.inl z)) .ret
  | .fn f => .ask (.oracle (.inr (.inl f))) .ret
  | .step i run x => if Short x then .ask (.step i run x) fun y => .ret (y.map (·.1)) else pure none
theorem lifted_eq (A : Adversary G V α) (y) : lifted N A y = (A (y.1, fun i => (y.2 i).map (·.1))).via (passed N) := by
  have (p : Prog (Call G V) Call.Reply α) (T) : Prod.fst <$> (p.serve (lift N α).host () >>= fun r => (lift N α).last r.1 r.2).serve (keeps (lift N α).ν) T =
      p.via (passed N) := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih =>
      cases x with
      | ora z => exact congrArg (Prog.ask _) (funext ih)
      | fn f => exact congrArg (Prog.ask _) (funext ih)
      | step i run x =>
        by_cases c : Short x
        · simp only [Prog.serve, Prog.via, lift, passed, if_pos c]; exact congrArg (Prog.ask _) (funext fun y => ih _)
        · simp only [Prog.serve, Prog.via, lift, passed, if_neg c]; exact ih _
  exact this _ _
theorem corrupt_read (c : Config (onBytes N)) (i) : (asRead c).log.Corrupt i ↔ c.log.Corrupt i := by
  simp only [Log.Corrupt, asRead, List.mem_map]
  exact ⟨fun ⟨e, m, u⟩ => by cases e <;> cases u; exact m, fun m => ⟨_, m, rfl⟩⟩
theorem started_read (c : Config (onBytes N)) (i run t) : (asRead c).log.Started i run t ↔ c.log.Started i run t := by
  simp only [Log.Started, asRead, List.mem_map]
  refine ⟨fun ⟨o, n, e, m, u⟩ => ?_, fun ⟨o, n, m⟩ => ⟨o, n, _, m, rfl⟩⟩
  rcases e with ⟨_, _, x | x, _, _⟩ | _ <;> cases u
  exact ⟨_, _, m⟩

variable (X : Tables) (e : (x : Point G) → x.Ans) (store : Party G → Store G)
abbrev at' (N : Setting G V) (i : Party G) : Fixed G V := ⟨N, X, e, i, store i⟩
variable (B : Party G → moulin_helped.sealed.Prepare → Proc G → Prop) (R : Party G → moulin_helped.deposit.Ready → (ℕ → Option (Option Going)) → Proc G → Prop)
structure Rel (w : World N) (c : Config (onBytes N)) : Prop where
  (log : w.log = (asRead c).log) (sound : w.broke = false) (code : w.store = store) (model : ∀ i, (c.state i).1 = store i)
  (desks : ∀ i, Fixed.Mirrors (B i) (R i) (w.bench i) (c.state i).2)
variable {X e store B R}
theorem fixed_step (i run x) (s : Store G × Desk G V) (bad) (h : s.1 = store i) : let F := at' X e store N i
    fixed (tab X e) (((onBytes N).step i run x () s).serve ((onBytes N).link bad i) ()) =
      .pure (((let z := F.runs (s.2.step i N.form s.1.1 (F.ordered x)); ((z.1, []), s.1, z.2))), ()) := by
  intro F
  have plain {β : Type} (p : Octets G β) : (onOracles p).serve ((onBytes N).link bad i) () = (·, ()) <$> p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
  obtain ⟨s₁, s₂⟩ := s
  subst h
  have st (o) : Still (((s₂.step i N.form (store i).1 o).via (Want.real i (store i).2.1 (store i).2.2)).via N.oracle) :=
    ((Calm.still_desk ..).via (still_real _ _ _)).via (still_oracle N)
  have so : Still (x.elim (pure ∘ .inl) fun b => (Sum.inr <$> N.order ((store i).1.map (·.2.1)) b : Octets G (Command (types G V) ⊕ Order G V))) := by
    cases x
    exacts [.ret _, (still_order ..).map _]
  refine (congrArg _ (plain _)).trans ((Hop.fixed_eval _ (Still.map _ (so.bind fun o => (st o).map _)).1).trans (congrArg PMF.pure ?_))
  have ev (p : Steps G (Said G × Desk G V)) : Hop.eval (tab X e) ((p.via (Want.real i (store i).2.1 (store i).2.2)).via N.oracle) = F.runs p := by
    rw [Hop.eval_via, Hop.eval_via]
    refine congrArg (Hop.eval · p) (funext fun x => congrArg (Hop.eval · _) (funext fun z => ?_))
    rcases z with z | z <;> rfl
  simp only [Hop.eval_map, Hop.eval_bind, ev]
  rcases x with c | b
  · rfl
  · simp only [Sum.elim_inr, Hop.eval_map]; rfl
theorem moved (hO : ∀ i, (at' X e store N i).Opens (B i) (R i)) (hB : ∀ i, (at' X e store N i).Batches (B i) (R i))
    (hS : ∀ i, (at' X e store N i).Signs (B i) (R i)) (x : Call G V) {w : World N} {c} (h : Rel store B R w c) :
    ∃ c', fixed (tab X e) ((passed N x).serve (Model.static fun c => c.T - 1 : Model (onBytes N)).answer c) = .pure ((World.move X x w).1, c') ∧
      Rel store B R (World.move X x w).2 c' := by
  cases x with
  | ora z => exact ⟨c, rfl, h⟩
  | fn f => exact ⟨c, rfl, h⟩
  | step i run x =>
    by_cases short : Short x
    swap; · exact ⟨c, by simp only [passed, World.move, short, false_and, if_false]; rfl, by simpa only [World.move, short, false_and, if_false] using h⟩
    by_cases u : ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
    swap
    · have u' : ¬ (Short x ∧ ¬ w.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t)) := fun v => u (by
        simpa only [h.log, corrupt_read, started_read] using v.2)
      refine ⟨c, ?_, by simpa only [World.move, if_neg u'] using h⟩
      simp only [passed, World.move, if_pos short, if_neg u', Prog.serve, Model.answer]
      rw [if_neg fun v => u ⟨v.1, v.2.2⟩]; rfl
    have u' : Short x ∧ ¬ w.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t) := ⟨short, by simpa only [h.log, corrupt_read, started_read] using u⟩
    obtain ⟨y, ey, e₁, m⟩ := (at' X e store N i).step_mirrors (hO i) (hB i) (hS i) (h.desks i) x short
    have ey : step N X i (w.store i) (w.bench i) x = some y := h.code ▸ ey
    have fs := fixed_step (N := N) (X := X) (e := e) i run x (c.state i) c.log.Corrupt (h.model i)
    rw [h.model i] at fs
    simp only [passed, World.move, if_pos short, if_pos u', ey, Prog.serve, Model.answer]
    rw [if_pos ⟨u.1, trivial, u.2⟩]
    refine ⟨⟨c.log.add (.step i run x y.1 []), @update _ _ (fun a b => propDecidable (a = b)) c.state i (store i, ((at' X e store N i).runs ((c.state i).2.step i N.form (store i).1 ((at' X e store N i).ordered x))).2), ()⟩, ?_,
      congrArg (Log.add · _) h.log, h.sound, h.code, fun j => ?_, fun j => ?_⟩
    · have one {β : Type} (f : Unit → Octets G β) : fixed (tab X e) (sample (.pure ()) >>= f) = fixed (tab X e) (f ()) := PMF.pure_bind ..
      refine (Hop.fixed_bind ..).trans ?_
      erw [one, Hop.fixed_bind, fs, PMF.pure_bind]
      rw [e₁]; exact PMF.pure_bind ..
    · by_cases v : j = i
      · subst v; simp only [update_self]
      · exact (congrArg Prod.fst (@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ v _ _)).trans (h.model j)
    · by_cases v : j = i
      · subst v; simp only [update_self]; exact m
      · simp only [update_of_ne v, @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ v]; exact h.desks j
theorem simulates (hO : ∀ i, (at' X e store N i).Opens (B i) (R i)) (hB : ∀ i, (at' X e store N i).Batches (B i) (R i))
    (hS : ∀ i, (at' X e store N i).Signs (B i) (R i)) (p : Prog (Call G V) Call.Reply α) {φ ψ} (hφ : ∀ a w c, Rel store B R w c → φ (a, w) ≤ ψ (a, c)) :
    ∀ (w : World N) c, Rel store B R w c → avg (lawWith (fun x w => .pure (World.move X x w)) p w) φ ≤
      avg (fixed (tab X e) ((p.via (passed N)).serve (Model.static fun c => c.T - 1 : Model (onBytes N)).answer c)) ψ := by
  induction p with
  | ret a => exact fun w c h => (avg_pure ..).trans_le ((hφ a w c h).trans_eq (avg_pure ..).symm)
  | draw q k ih => exact fun w c h => (avg_bind ..).trans_le ((Hop.avg_le_avg fun b _ => ih b w c h).trans_eq (avg_bind ..).symm)
  | ask x k ih =>
    intro w c h
    obtain ⟨c', e₁, h'⟩ := moved hO hB hS x h
    have e₂ : fixed (tab X e) (((Prog.ask x k).via (passed N)).serve (Model.static fun c => c.T - 1 : Model (onBytes N)).answer c) = _ :=
      (congrArg _ (Law.serve_bind ..)).trans ((Hop.fixed_bind ..).trans ((congrArg (PMF.bind · _) e₁).trans (PMF.pure_bind ..)))
    rw [e₂, lawWith, PMF.pure_bind]
    exact ih _ _ _ h'

theorem fixed_low (N : Setting G V) (g : (z : Octet G) → Octet.Ans G z) {β : Type} (p : Moulin.Proof.Box.X β) :
    fixed g ((p.via fun z => (.ask (.inl z) .ret : Prog (Oracle G) (Oracle.Ans G) _)).via N.oracle) = fixed (fun z => g (.inl z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
/-- The set-up on the oracles that it calls. -/
def setupOn (N : Setting G V) : Moulin.Proof.Box.X ((types G V).Pub × (Party G → Store G × Desk G V) × Unit) := do
  let ((v, keep), z) ← N.form.driver.serve Sessions.core .init
  let K ← sample (unif (Party G × Party G → Dig)); let hedge ← sample (unif (Party G → Dig))
  let l := z.2.stored.filter (keep ·.2.1)
  pure ((l.map (·.2.1), v), fun i => ((mine l i, fun j => K (Sessions.pairOf i j), hedge i), {}), ())
theorem fixed_setup (g : (z : Octet G) → Octet.Ans G z) : fixed g (onBytes N).setup = fixed (fun z => g (.inl z)) (setupOn N) := by
  rw [← fixed_low N g, setupOn, Hop.via_bind]; rfl
theorem setup_good (o) : At o (fun y => ∀ i, (y.2.1 i).2 = {} ∧ (∀ z ∈ (y.2.1 i).1.1, z.2.1.committee = N.home) ∧
    ∀ z ∈ (y.2.1 i).1.1, z.1 = i → z.2.2 = cut (5912, 2608) z.2.2 ∧ i ∈ G.members N.home) (setupOn N) := by
  have kept (p : Sessions.Driver G V) (z) : At o (fun r => ∀ k, r.1.2 k = true → k.committee = N.home)
      ((Prog.bind p fun r => .ret (r.1, fun k => r.2 k && decide (k.committee = N.home))).serve Sessions.core z) := by
    induction p generalizing z with
    | ret a => exact at_pure fun k u => of_decide_eq_true (Bool.and_eq_true_iff.1 u).2
    | draw q k ih => exact at_draw fun b => ih b z
    | ask x k ih => exact at_bind (P := fun _ => True) (at_any fun _ => trivial) fun r _ => ih r.1 r.2
  have fine := Stores.driven o N.form.driver .init nofun ⟨nofun, nofun, nofun⟩
  refine at_bind (P := fun r => (∀ k, r.1.2 k = true → k.committee = N.home) ∧ ∀ y ∈ r.2.2.stored, Stores.Fine y)
    (fun r m => ⟨kept N.driver _ r m, fine r m⟩) fun r u => at_draw fun K => at_draw fun hedge => at_pure fun i => ⟨rfl, fun z m => ?_, fun z m v => ?_⟩
  all_goals obtain ⟨y, my, rfl⟩ := List.mem_map.1 m; have hy := List.mem_filter.1 my
  · split_ifs <;> exact u.1 _ hy.2
  · by_cases c : y.1 = i
    · rw [if_pos c]
      exact ⟨(u.2 y hy.1).1, mem_filter.2 ⟨mem_univ _, c ▸ (u.2 y hy.1).2.trans (u.1 _ hy.2)⟩⟩
    · rw [if_neg c] at v; exact absurd v c
/-- The goal reads the log, the stores, H and ExpandA alone. -/
def Reads (win : Goal (layered N.form) α) : Prop := ∀ (g g' : (z : Octet G) → Octet.Ans G z) a (c c' : Config (layered N.form)),
  (∀ z, g (.inl z) = g' (.inl z)) → c.log = c'.log → (∀ i, (c.state i).1 = (c'.state i).1) →
  fixed g ((win a c).via N.oracle) = fixed g' ((win a c').via N.oracle)
theorem reads_forged (level) : Reads ((model N.form).unapproved level) := fun g g' a c c' e₁ e₂ _ => by
  simp only [Model.unapproved, Model.forged, Model.valid, Hop.via_bind, Hop.fixed_bind, e₂, fixed_low, funext e₁]
  rfl
theorem reads_found : Reads (N := N) found := fun g g' a c c' e₁ e₂ e₃ => by
  have e₃ (no P) : Holds c no P = Holds c' no P := by simp only [Holds, e₂, e₃]
  cases a with
  | key no s =>
    simp only [found, e₂]
    cases c'.log.pub.1[no]?
    · rfl
    · show PMF.pure _ = PMF.pure _
      rw [e₁]
  | modP no x => simp only [found, e₃]; rfl
  | modQ no x => simp only [found, e₃]; rfl
theorem play_le (online : OnlinePart) (batch : BatchPart) (hN : Suits N) (hK : Refine.Helped.Sized X.K) {win : Goal (layered N.form) α} (hw : Reads win)
    (P : Log (layered N.form) → Prop) (A : Adversary G V α) (e) : playWith N X P win A True ≤ fixed (tab X e) ((Model.static fun c => c.T - 1 : Model (onBytes N)).game G.corrupt
      (fun a g => do pure ((← (win a (asRead g)).via N.oracle) ∧ P (asRead g).log)) (lifted N A)) True := by
  have bind' {β γ : Type} (p : PMF β) (f : β → PMF γ) (φ) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind ..
  rw [← avg_true, ← avg_true, playWith, Model.game, Model.play, Hop.fixed_bind, Hop.fixed_bind, fixed_setup, fixed_setup, PMF.bind_bind, bind', bind']
  refine Hop.avg_le_avg fun y m => ?_
  rw [bind', bind']
  have good := setup_good (N := N) _ y m
  let store (i : Party G) := (y.2.1 i).1
  have F (i) : (at' X e store N i).Good := ⟨hN, hK, (good i).2.1, (good i).2.2⟩
  choose R hR hS using fun i => online G V _ (F i)
  choose B hO hB using fun i => batch G V _ (F i) (R i) (hR i)
  obtain ⟨pub, st, ⟨⟩⟩ := y
  dsimp only
  rw [lifted_eq]
  refine le_of_eq_of_le (congrArg (fun u => avg (lawWith _ (A (pub, u)) _) _) (funext fun i => ?_))
    (simulates (store := store) hO hB (fun i => hS i (B i)) _ (fun a w c h => ?_) _ _ ⟨?_, rfl, rfl, fun _ => rfl, fun i => ?_⟩)
  · dsimp only; split_ifs <;> rfl
  swap; · simp [asRead, List.map_map, Function.comp_def]
  · dsimp only
    rw [hw (table X) (tab X e) a _ (asRead c) (fun _ => rfl) h.log fun i => (congrFun h.code i).trans (h.model i).symm, Hop.avg_map,
      Hop.fixed_bind, bind']
    refine Hop.avg_le_avg fun b _ => ?_
    simp only [h.sound, h.log, Function.comp, Bool.false_eq_true, false_or]
    rw [Hop.fixed_pure, avg_pure]
    exact le_of_eq (by congr)
  · show Fixed.Mirrors _ _ {} (st i).2
    rw [show (st i).2 = {} from (good i).1]
    exact ⟨rfl, fun _ => .none⟩
theorem transfer_of (online : OnlinePart) (batch : BatchPart) : Transfer := fun _ _ _ K r hN hK =>
  ⟨fun level A => upper_le K r _ _ fun _ e => play_le online batch hN hK (reads_forged level) Budget A e,
    fun A => upper_le K r _ _ fun _ e => play_le online batch hN hK reads_found Budget A e⟩
theorem borne_of (online : OnlinePart) (batch : BatchPart) (b : BytesBorne) : MoulinHelpedSealed.Borne := fun G V N K r c hN hK few =>
  ⟨fun level A => (upper_le K r _ _ fun _ e => play_le online batch hN hK (reads_forged level) (Forked N.form · c) A e).trans ((b G V N c hN.laid.ok few).1 level _),
    fun A => (upper_le K r _ _ fun _ e => play_le online batch hN hK reads_found (Forked N.form · c) A e).trans ((b G V N c hN.laid.ok few).2 _)⟩
end Refine.MoulinHelpedSealed
