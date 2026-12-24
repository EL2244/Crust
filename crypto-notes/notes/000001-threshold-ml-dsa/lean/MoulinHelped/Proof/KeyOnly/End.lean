import Moulin.Proof.Signer.Whole.TopClash
import MoulinMajority.Proof.KeyOnly.Tidy
import MoulinMajority.Proof.Reduction.EndAll
import MoulinHelped.Model.KeyOnly
open Common Common.Hop Shared.Gauss Moulin.Proof.Box Moulin.Proof.Chain MoulinMajority.Reduction
noncomputable section
namespace MoulinHelped.KeyOnly
open Classical Finset Function Shared.Games Common Moulin.Proof
open Moulin.Proof.Chain (Cover Solving ending read upper noDraw_read noDraw_digest eval_read)
open Moulin.Proof.Box (Caps Finds forges)
open Common (Game Gains Sends)
open Shared.Gauss (Key)
open Common.Hop (Seen logger tools)
open Shared.Gauss.Four Shared.Gauss.Tidy
open Shared.Gauss.Core (muOf highOf eval_recompute eval_verify noDraw_verify support_fixed leaves_mono map_decide)
open Common (length_take48 length_take64)
open Shared.Gauss.Share (leaves_logger)
open scoped ENNReal
attribute [local irreducible] least Moulin.Proof.moved first
abbrev St := Chain.State
abbrev Cl := Chain.Claim
variable (C : Caps)

def start : P (Mat × St) := do let A ← sample (unif Mat); let t ← sample (keyLaw.map (Common.image A)); pure (A, Chain.State.start A t)
def by' (l : Cl → St → P Bool) : Game Mat MoulinMajority.Reduction.Ask.Reply Cl := .on (fun _ : Bytes => unif Out) start (MoulinMajority.Reduction.reply (MoulinMajority.Reduction.simulate C)) l
def forgery (o : Cl) : Bytes × Sig := o.1.getD ([], ⟨[], 0, fun _ => false⟩)
def checks (rho : Key) (o : Cl) (s : St) : P Bool :=
  (fun b : Prop => decide b) <$> accepts call 55 (s.pk rho) (forgery o).1 (forgery o).2
def named (o : Cl) (s : St) : P Bool := s.named.elim (pure false) fun n => checks n.2 o s
def found (o : Cl) (s : St) : P Bool := pure (decide (∃ g ∈ o.2, Finds s.A s.T g))
def fixedTr (_ : Cl) (s : St) : P Bool :=
  s.named.elim (pure false) fun n => (fun y => decide (take 64 y ∈ s.tries.mus)) <$> call (s.pk n.2).encode
def rest (all : Bool) (o : Cl) (s : St) : P Bool := (· || (all && decide (∃ g ∈ o.2, Finds s.A s.T g))) <$> fixedTr o s
def Light (all : Bool) (o : Cl) : Prop := (∀ f ∈ o.1, weight f.2.h ≤ 55) ∧ (all = false → ∀ g ∈ o.2, ¬ InRange g)
def Cells (mus : List Bytes) (set : Cover) : Prop := ∀ x, set x ≠ none → ∃ mu ∈ mus, mu.length = 64 ∧ ∃ w, x = mu ++ w1Encode w
theorem length_w1 (w) : (w1Encode w).length = 768 := by rw [w1Encode_form, bitPack, List.length_ofFn]
theorem length_pk (pk : PK) : pk.encode.length = 1952 := by
  rw [PK.encode_form, bitPack, List.length_append, List.length_ofFn, List.length_ofFn]
variable {mus : List Bytes} {set : Cover}
theorem Cells.free (h : Cells mus set) {y : Bytes} (l : y.length ≠ 832) : set y = none := by
  by_contra c
  obtain ⟨m, -, lm, w, e⟩ := h y c
  rw [e, List.length_append, lm, length_w1] at l; exact l rfl
theorem Cells.fresh (h : Cells mus set) {x y : Bytes} (l : x.length = 64) (n : x ∉ mus) : set (x ++ y) = none := by
  by_contra c
  obtain ⟨m, a, lm, w, e⟩ := h _ c
  exact n ((List.append_inj e (l.trans lm.symm)).1 ▸ a)
theorem reply_cells (x) (s : St) (h : Cells s.tries.mus s.set) : Leaves (fun v => Cells v.2.tries.mus v.2.set) (MoulinMajority.Reduction.reply (MoulinMajority.Reduction.simulate C) x s) :=
  leaves_mono (MoulinMajority.Reduction.reply_solving C x s ⟨rfl, rfl, h⟩) fun _ h => h.set
theorem ends_start (g : Bytes → Out) : Four.Ends g start fun y => ∃ A t, y.2 = .start A t :=
  ends_then fun A => ends_then fun t => ends_pure ⟨A, t, rfl⟩
theorem noDraw_checks (rho o s) : NoDraw (checks rho o s) :=
  noDraw_map _ (noDraw_bind (noDraw_verify (fun _ => noDraw_call _) _ _ _) fun _ => trivial)
theorem noDraw_named (o s) : NoDraw (named o s) := by unfold named; cases s.named; exacts [trivial, noDraw_checks _ _ _]
theorem noDraw_fixedTr (o s) : NoDraw (fixedTr o s) := by unfold fixedTr; cases s.named; exacts [trivial, noDraw_map _ (noDraw_call _)]
theorem noDraw_rest (all o s) : NoDraw (rest all o s) := noDraw_map _ (noDraw_fixedTr _ _)
theorem noDraw_ending (o s) : NoDraw (ending o s) := by
  unfold ending; cases s.named with
  | none => trivial
  | some n =>
    refine noDraw_bind ?_ fun _ => trivial
    cases o.1 with
    | none => trivial
    | some f => exact noDraw_bind (noDraw_verify (noDraw_read _) _ _ _) fun _ => noDraw_bind (noDraw_digest ..) fun _ => trivial

theorem verify_free (g : Bytes → Out) (h : Cells mus set) (pk : PK) (m : Bytes) (σ : Sig) (tr : take 64 (g pk.encode) ∉ mus)
    (ok : Hop.eval g (verify (Chain.read set) pk m σ)) (new : Hop.eval g (digest (Chain.read set) pk m) ∉ mus) : Hop.eval g (verify (call : Bytes → P Out) pk m σ) := by
  have e1 : Hop.eval g (Chain.read set pk.encode) = g pk.encode := eval_read g (h.free (by rw [length_pk]; decide))
  have e2 : Hop.eval g (Chain.read set (take 64 (g pk.encode) ++ m)) = g (take 64 (g pk.encode) ++ m) := eval_read g (h.fresh (length_take64 _) tr)
  have em : muOf (fun x => Hop.eval g (Chain.read set x)) pk m = muOf g pk m := by simp only [muOf, e1, e2]
  have ed : Hop.eval g (digest (Chain.read set) pk m) = muOf g pk m := by rw [← em]; simp only [digest, eval_bind, eval_pure]; rfl
  rw [eval_verify] at ok ⊢
  have e3 : Hop.eval g (Chain.read set σ.ct) = g σ.ct := eval_read g (h.free (by rw [ok.2, length_take48]; decide))
  have eh : highOf (fun x => Hop.eval g (Chain.read set x)) pk σ = highOf g pk σ := by unfold highOf; rw [show (fun x => Hop.eval g (Chain.read set x)) σ.ct = g σ.ct from e3]
  rw [ed] at new
  rw [em, eh, eval_read g (h.fresh (Core.length_muOf ..) new)] at ok
  exact ok
theorem split_end (all : Bool) {B : MoulinMajority.Reduction.Inner} (hB : ∀ A, Tidy' (fun _ => True) (Light all) (B A)) :
    (by' C ending).chance B ≤ (by' C named).chance B + (by' C (rest all)).chance B := by
  refine last_le'' _ (fun _ s => Cells s.tries.mus s.set) (fun g y hy => ?_) (fun g x s _ h => support_fixed g (reply_cells C x s h))
    (fun g o s lo h => true_le (noDraw_ending ..) (noDraw_named _ _) (noDraw_rest _ _ _) fun e => ?_) hB
  · obtain ⟨A, t, e⟩ := ends_start g y hy; rw [e]; exact fun x hx => (hx rfl).elim
  unfold ending at e; unfold named rest fixedTr
  cases hn : s.named with
  | none => rw [hn] at e; exact (Bool.false_ne_true e).elim
  | some n =>
    rw [hn] at e
    simp only [Option.elim, eval_bind, eval_pure, eval_map, eval_call, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at e ⊢
    by_cases tr : take 64 (g (s.pk n.2).encode) ∈ s.tries.mus
    · exact .inr (.inl (@decide_eq_true _ (_) tr))
    rcases e with e | e
    · cases ho : o.1 with
      | none => rw [ho] at e; exact (Bool.false_ne_true e).elim
      | some f =>
        rw [ho] at e
        simp only [forges, eval_bind, eval_pure, decide_eq_true_eq] at e
        left
        simp only [checks, accepts, forgery, ho, Option.getD_some, eval_map, eval_bind, eval_pure, decide_eq_true_eq]
        exact ⟨verify_free g h _ _ _ tr e.1 e.2, lo.1 f ho⟩
    · cases all
      · obtain ⟨x, hx, f⟩ := e; exact (lo.2 rfl x hx f.1).elim
      · exact .inr (.inr ⟨rfl, e⟩)
theorem split_rest (all : Bool) (B : MoulinMajority.Reduction.Inner) :
    (by' C (rest all)).chance B ≤ (by' C fixedTr).chance B + if all then (by' C found).chance B else 0 := by
  cases all
  · rw [if_neg Bool.false_ne_true, add_zero]
    exact last_le₂ _ (fun _ _ => True) (fun _ => ends_any _) (fun _ _ _ _ => ends_any _) (noDraw_rest _ · ·)
      (noDraw_fixedTr · ·) (fun g o s _ e => by simpa [rest] using e) B
  · exact Four.last_le _ (fun _ _ => True) (fun _ => ends_any _) (fun _ _ _ _ => ends_any _) (fun g o s _ =>
      true_le (noDraw_rest _ _ _) (noDraw_fixedTr _ _) (p'' := found o s) trivial fun e => by simpa [rest, found] using e) B

def Rare (y : Bytes) : Set Out := {o | take 64 o = y.take 64}
theorem rare_of {x m : Bytes} {o : Out} (l : x.length = 64) (e : x = take 64 o) : o ∈ Rare (x ++ m) :=
  e.symm.trans (List.take_left' l).symm
abbrev Log := Seen fun _ : Bytes => Out
def Met (L : Log) : Prop := ∃ a ∈ L, a.2 ∈ Rare a.1
theorem Met.mono {L L' : Log} (h : Met L) (l : L ⊆ L') : Met L' := let ⟨a, m, r⟩ := h; ⟨a, l m, r⟩
abbrev logs : (y : Bytes) → Log → P (Out × Log) := logger fun _ => true
theorem simulate_met (g : Bytes → Out) (r pk T u x) (L : Log) (h : Cells x.1.mus x.2) (hm : take 64 (g pk.encode) ∈ x.1.mus → Met L) :
    Four.Ends g ((MoulinMajority.Reduction.simulate C r pk T u x).serve logs L) fun v => L ⊆ v.2 ∧ ∀ y ∈ v.1, take 64 (g pk.encode) ∈ y.2.1.mus → Met v.2 := by
  obtain ⟨t, set⟩ := x
  dsimp only at h hm
  have same {p : P (Option (u.Value × Attempts × Cover))} (l : Leaves (fun v => ∀ y ∈ v, y.2.1.mus = t.mus) p) :
      Four.Ends g (p.serve logs L) fun v => L ⊆ v.2 ∧ ∀ y ∈ v.1, take 64 (g pk.encode) ∈ y.2.1.mus → Met v.2 := fun v hv =>
    let ⟨a, b⟩ := support_fixed g (leaves_logger _ l L) v hv; ⟨b, fun y hy e => (hm (a y hy ▸ e)).mono b⟩
  cases u with
  | block no a => simp only [MoulinMajority.Reduction.simulate]; exact same (Core.leaves_ite (fun _ _ => by rintro _ ⟨⟩; rfl) fun _ => nofun)
  | test no i x => simp only [MoulinMajority.Reduction.simulate]; split; exacts [same fun _ => by rintro _ ⟨⟩; rfl, same nofun]
  | release no i =>
    simp only [MoulinMajority.Reduction.simulate]; split
    exacts [same (Core.leaves_ite (fun _ _ => by rintro _ ⟨⟩; rfl) fun _ => nofun), same nofun]
  | commit no i m Wq =>
    simp only [MoulinMajority.Reduction.simulate]; split
    swap
    · exact same nofun
    split_ifs
    swap
    · exact same nofun
    rw [Up.serve_bind]
    have dig : Four.Ends g ((digest (Chain.read set) pk m).serve logs L) fun v => L ⊆ v.2 ∧ (take 64 (g pk.encode) ∈ v.1 :: t.mus → Met v.2) := by
      have e1 : Chain.read set pk.encode = call pk.encode := by rw [Chain.read, h.free (by rw [length_pk]; decide)]; rfl
      unfold digest
      rw [e1]
      show Four.Ends g ((Chain.read set (take 64 (g pk.encode) ++ m) >>= fun o => pure (take 64 o)).serve logs (⟨pk.encode, g pk.encode⟩ :: L)) _
      by_cases tr : take 64 (g pk.encode) ∈ t.mus
      · exact fun v hv => let b := List.Subset.trans (List.subset_cons_self ..) (support_fixed g (leaves_logger _ (leaves_true _) _) v hv).2
          ⟨b, fun _ => (hm tr).mono b⟩
      · rw [Chain.read, h.fresh (length_take64 _) tr]
        refine ends_pure (g := g) (Z := Bytes) ⟨fun _ e => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e), fun e => ?_⟩
        rcases List.mem_cons.1 e with e | e
        · dsimp only at e
          have r := rare_of (m := m) (length_take64 _) e
          exact ⟨⟨take 64 (g pk.encode) ++ m, g (take 64 (g pk.encode) ++ m)⟩, List.mem_cons_self, r⟩
        · exact (tr e).elim
    refine ends_bind dig fun v ⟨a, b⟩ w hw => ?_
    have := support_fixed g (leaves_logger (P := fun z : Option (MoulinMajority.IdealSigner.Use.Value (.commit no i m Wq) × Attempts × Cover) =>
      ∀ y ∈ z, y.2.1.mus = v.1 :: t.mus) _ (Core.leaves_any _ fun _ => Core.leaves_any _ fun _ =>
        Core.leaves_any _ fun _ => Core.leaves_any _ fun _ => by rintro _ ⟨⟩; rfl) v.2) w hw
    exact ⟨List.Subset.trans a this.2, fun y hy e => (b (this.1 y hy ▸ e)).mono this.2⟩
structure Watched (g : Bytes → Out) (s : St) (L : Log) : Prop where
  cells : Cells s.tries.mus s.set
  none : s.named = none → s.tries.mus = []
  met : ∀ n ∈ s.named, take 64 (g (s.pk n.2).encode) ∈ s.tries.mus → Met L
theorem reply_met (g : Bytes → Out) (x) (s : St) (L : Log) (h : Watched g s L) :
    Four.Ends g ((MoulinMajority.Reduction.reply (MoulinMajority.Reduction.simulate C) x s).serve logs L) fun v => Watched g v.1.2 v.2 := by
  have cells : Four.Ends g ((MoulinMajority.Reduction.reply (MoulinMajority.Reduction.simulate C) x s).serve logs L) fun v => Cells v.1.2.tries.mus v.1.2.set :=
    fun v hv => (support_fixed g (leaves_logger _ (reply_cells C x s h.cells) L) v hv).1
  suffices k : Four.Ends g ((MoulinMajority.Reduction.reply (MoulinMajority.Reduction.simulate C) x s).serve logs L) fun v => (v.1.2.named = none → v.1.2.tries.mus = []) ∧
      ∀ n ∈ v.1.2.named, take 64 (g (v.1.2.pk n.2).encode) ∈ v.1.2.tries.mus → Met v.2 from
    fun v hv => ⟨cells v hv, (k v hv).1, (k v hv).2⟩
  cases x with
  | hashCall y =>
    intro v hv
    obtain ⟨a, b⟩ := support_fixed g (leaves_logger (P := fun z : Out × St => z.2 = s) _ (leaves_map _ fun _ => rfl) L) v hv
    rw [a]; exact ⟨h.none, fun n hn e => (h.met n hn e).mono b⟩
  | publish cls rho =>
    simp only [MoulinMajority.Reduction.reply]; split_ifs with e
    · exact ends_pure (g := g) (Z := Bytes) ⟨nofun, fun n _ m => by rw [show Attempts.mus _ = [] from h.none e] at m; cases m⟩
    · exact ends_pure (g := g) (Z := Bytes) ⟨h.none, h.met⟩
  | use u =>
    simp only [MoulinMajority.Reduction.reply]; split
    · rename_i cls rho e
      rw [map_eq_pure_bind, Up.serve_bind]
      refine ends_bind (simulate_met C g _ (s.pk rho) _ u (s.tries, s.set) L h.cells (h.met (cls, rho) e)) fun v ⟨a, b⟩ => ?_
      obtain ⟨_ | y, L'⟩ := v
      · exact ends_pure (g := g) (Z := Bytes) ⟨h.none, fun n hn m => (h.met n hn m).mono a⟩
      · refine ends_pure (g := g) (Z := Bytes) ⟨fun c => absurd (e.symm.trans c) nofun, fun n hn m => ?_⟩
        obtain rfl : (cls, rho) = n := Option.some.inj (e.symm.trans hn)
        exact b y rfl m
    · exact ends_pure (g := g) (Z := Bytes) ⟨h.none, h.met⟩
theorem fixed_le (profiles : MoulinMajority.Reduction.Profiles) (B : MoulinMajority.Reduction.Inner) (v : Gains) (N : ℕ) (hv : v.Bounds MoulinMajority.Reduction.Ask.isOra B) (hN : Sends MoulinMajority.Reduction.Ask.isOra B N) :
    (by' C fixedTr).chance B ≤ max 0 (v.search 1 (18 * (N + 2)) (1 / 2 ^ 512)) := by
  have k := tools.collides _ _ _ _ (by' C fixedTr) MoulinMajority.Reduction.Ask.isOra (fun _ => true) B
  have prof : (by' C fixedTr).Profile MoulinMajority.Reduction.Ask.isOra (fun _ => false) fun _ => 1 :=
    (tools.solves _ _ _ _ _ _ _ _ _ (toMLWE C) _ _ _ _ _ (profiles C).2.2.2.2.1).1
  have own := (tools.owns _ _ _ _ _ _ _ _ (by' C fixedTr) MoulinMajority.Reduction.Ask.isOra (onSide fun _ => true) B N hN).1 (fun _ => True) 18
    ⟨fun _ => spends_of (Share.calls_lower _ fun _ _ _ _ => trivial) (leaves_true _),
      fun x s _ _ => spends_of (Share.calls_lower _ (MoulinMajority.Reduction.calls_reply C x s)) (leaves_true _),
      fun o s _ => Share.calls_lower _ (by
        unfold fixedTr; cases s.named; exacts [trivial, Core.calls_map _ (Law.calls_mono (calls_one _) (by omega))])⟩
  refine k.1.ge.trans (le_trans ?_ ((k.2 v 1 _ prof hv).2 Rare _ (by positivity) (fun y _ => Up.take_mass _) own))
  simp only [Game.logged, by', Game.on, raise_lower]
  refine last_le₂ _ (fun g (s : St × Log) => Watched g s.1 s.2) (fun g => ?_) (fun g x s i => ?_)
    (fun o s => noDraw_map _ (noDraw_serve (r := logs) (noDraw_fixedTr _ _) (fun _ _ _ => trivial) _))
    (fun o s => noDraw_map _ (noDraw_serve (r := logs) (noDraw_fixedTr _ _) (fun _ _ _ => trivial) _)) (fun g o s i e => ?_) B
  · refine ends_map (P := fun r => ∃ A t, r.1.2 = .start A t) (fun r hr => (support_fixed g (leaves_logger
      (P := fun y : Mat × St => ∃ A t, y.2 = .start A t) _ (fun A t => ⟨A, t, rfl⟩) []) r hr).1) fun r ⟨A, t, e⟩ => ?_
    dsimp only; rw [e]; exact ⟨fun x hx => (hx rfl).elim, fun _ => rfl, nofun⟩
  · split_ifs with hx
    · cases x with
      | hashCall y => exact ends_map (P := fun r => r.2 = s.1) (support_fixed g (leaves_map _ fun _ => rfl)) fun r e => by dsimp only; rw [e]; exact i
      | _ => cases hx
    · exact ends_map (reply_met C g x s.1 s.2 i) fun _ i => i
  · erw [eval_map] at e ⊢
    have e' := @of_decide_eq_true _ (_) e
    refine @decide_eq_true _ (_) ?_
    rw [eval_logger] at e' ⊢
    unfold fixedTr at e'
    cases hn : s.1.named with
    | none => rw [hn] at e'; cases e'
    | some n =>
      rw [hn] at e'
      exact (i.met n hn (@of_decide_eq_true _ (_) e')).mono (List.subset_append_right ..)
end MoulinHelped.KeyOnly
