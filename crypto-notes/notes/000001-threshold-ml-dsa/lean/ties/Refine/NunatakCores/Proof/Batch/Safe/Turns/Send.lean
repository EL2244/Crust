import Refine.NunatakCores.Proof.Batch.Safe.Turns.Take
import Refine.NunatakCores.Proof.Batch.Safe.Turns.Form
/-! # Messages keep the invariants -/
noncomputable section
namespace Refine.NunatakCores.Prep.Sound
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan Wire Public Family)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Layout Slot Fresh Piece Origin)
open Common (Bytes)
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof.Safe
variable {x x' y z : Party} {aes : Cipher} {k : keys.Keys}

/-- What the engine's own steps before and in a message keep. -/
def Kept (x y : Party) : Prop := y.plan = x.plan ∧ y.me = x.me ∧ y.done = x.done ∧ y.waiting = x.waiting ∧ y.mem.publics = x.mem.publics ∧
  ∀ p < x.plan.steps.val.length, IsLoose (Batch.step x.plan p) → (Batch.step x.plan p).round.val ≤ x.done → (x.mem.handed p).There → (y.mem.handed p).There
theorem Kept.refl (x : Party) : Kept x x := ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ t => t⟩
theorem Kept.trans (a : Kept x y) (b : Kept y z) : Kept x z :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.1.trans a.2.2.2.2.1,
    fun p h l r t => b.2.2.2.2.2 p (a.1 ▸ h) (a.1 ▸ l) (a.1 ▸ a.2.2.1 ▸ r) (a.2.2.2.2.2 p h l r t)⟩
theorem Calm.kept {m o} (h : Calm x.mem m) : Kept x { x with mem := m, link := o } := ⟨rfl, rfl, rfl, rfl, h.1, fun p _ _ _ => h.2 p⟩
theorem linkStep_kept : Sat x.linkStep fun a => Kept x a.2 := by
  unfold Party.linkStep
  split
  · exact .pure (.refl x)
  refine .ite (fun _ => .bind fun _ _ => .pure ?_) fun _ => .ite (fun _ => .bind fun _ _ => .bind fun a e => .pure ?_) fun _ =>
    .ite (fun _ => .bind fun _ _ => .pure (Calm.kept ?_)) fun _ => .pure (.refl x)
  · unfold linkSums
    split_ifs
    · exact Calm.kept (o := x.link) (calm_asDealer _ fun m d => by
        unfold enterK
        exact calm_foldl _ (fun m u => by
          exact ⟨rfl, fun _ t => there_update (v := noteOf _ _ m d u) (by unfold noteOf ofResidues; split <;> simp [Vec.There]) t⟩) _ _)
    · exact .refl x
  · have e := draws_ok.1 e
    simp only [linkProve] at e
    split at e <;> cases e
    exact Calm.kept (calm_asDealer _ fun _ _ => ⟨rfl, fun _ t => t⟩)
  · rename_i y _ _ _ _ _ _
    simp only [linkRows]
    cases y.coin <;> exact ⟨rfl, fun _ t => t⟩
theorem weighRows_kept : Sat x.weighRows (Kept x) := by
  unfold Party.weighRows
  split
  · exact .pure (.refl x)
  · exact .bind fun _ _ => .bind fun _ _ => .pure (.refl x)
theorem handIn_loose (R : RunOk x.plan) {p : ℕ} (l : IsLoose (Batch.step x.plan p)) (c : seed_engine.program.Folds × Check.Claimed)
    (hc : c.1 ∈ x.plan.folds.val) (h : ℕ → Vec) : x.handIn h c p = h p := by
  obtain ⟨t, kt⟩ := l
  obtain ⟨-, -, -, e, lv, -, la⟩ := folds_facts R hc
  have one : (if x.done - x.plan.weighed.val < c.1.levels.val.length ∧ x.plan.parties.wide.val.testBit x.me then
      Function.update h (nats c.1.levels.val)[x.done - x.plan.weighed.val]! (Check.values x.plan c.1 x.mem (x.done - x.plan.weighed.val) c.2) else h) p = h p := by
    split
    · rename_i u
      exact Function.update_of_ne (by rintro rfl; cases kt.symm.trans (lv _ (e ▸ u.1)).1.2.1) ..
    · rfl
  unfold Party.handIn
  cases g : c.1.last with
  | none => exact one
  | some a =>
    dsimp only [Option.elim]
    split
    · exact (Function.update_of_ne (by rintro rfl; cases kt.symm.trans (la a g).2.1.2.1) ..).trans one
    · exact one
theorem handed_kept (R : RunOk x.plan) {s} :
    Kept x { x with stage := s, mem.handed := (x.plan.folds.val.zip x.claims).foldl x.handIn x.mem.handed } := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun p _ l _ t => ?_⟩
  have : ∀ (L : List (seed_engine.program.Folds × Check.Claimed)) (h : ℕ → Vec), (∀ c ∈ L, c.1 ∈ x.plan.folds.val) → L.foldl x.handIn h p = h p := by
    intro L
    induction L with
    | nil => exact fun _ _ => rfl
    | cons c L ih => exact fun h hc => (ih _ fun c m => hc c (List.mem_cons_of_mem _ m)).trans (handIn_loose R l c (hc c List.mem_cons_self) h)
  show ((x.plan.folds.val.zip x.claims).foldl x.handIn x.mem.handed p).There
  rwa [this _ _ fun c m => (List.of_mem_zip m).1]
theorem prepare_kept (R : RunOk x.plan) (s : x.stage = .Ready) : Sat x.prepare fun a => Kept x.form a.2 := by
  unfold Party.prepare
  rw [if_neg (not_not.2 s)]
  refine .ite (fun _ => .pure (.refl _)) fun _ => ?_
  have rest (a : Move Unit) (h : Kept x.form a.2) {c d e : Prop} [Decidable c] [Decidable d] [Decidable e]
      {g : Party → Halts (Move Unit)} (hg : ∀ y, RunOk y.plan → Sat (g y) fun b => Kept y b.2) : Sat
        (if c then pure a else if d then pure (.error .Order, a.2) else if e then a.2.weighRows >>= g else pure a.2 >>= g) fun b => Kept x.form b.2 :=
    .ite (fun _ => .pure h) fun _ => .ite (fun _ => .pure h) fun _ => .ite
      (fun _ => .bind fun y e b e' => have u := h.trans (weighRows_kept y e); u.trans (hg y (u.1 ▸ R) b e'))
      fun _ => .bind fun y e b e' => by cases e; exact h.trans (hg _ (h.1 ▸ R) b e')
  exact .ite (fun _ => .bind fun a e => rest a (linkStep_kept (x := x.form) a e) fun y R' => .bind fun _ _ => .pure (handed_kept R'))
    fun _ => .bind fun a e => rest a (by cases e; exact .refl _) fun y R' => .bind fun _ _ => .pure (handed_kept R')
theorem round_kept (hp : Plain x.plan) (d : x.done < rounds x.plan) : Sat (x.round k) fun a => Kept x a.2 := by
  unfold Party.round
  refine .bind fun _ _ => .ite (fun _ => .pure (.refl x)) fun _ => .bind fun _ _ => .ite (fun _ => .pure ?_) fun _ => .dry
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun p _ _ r t => ?_⟩
  show (if p ∈ x.mine then Vec.none else x.mem.handed p).There
  rwa [if_neg fun c => by have := ((hp.mem_places (r := x.done + 1) (by omega) d).1 (List.mem_filter.1 c).1).2; omega]
theorem sealed_kept (hp : Plain x.plan) (d : x.done < rounds x.plan) : Sat (x.sealedRound k) fun a => Kept x a.2 := fun a e => by
  unfold Party.sealedRound at e
  cases h : x.round k with
  | error c => rw [h] at e; cases e
  | ok b =>
    rw [h] at e; cases e
    have := round_kept hp d b h
    dsimp only
    split
    · unfold Party.seal; dsimp only; split <;> exact this
    · exact this
theorem verdict_kept : Sat (x.verdict aes k) fun a => Kept x a.2 ∧ More x.mem a.2.mem := by
  unfold Party.verdict
  refine .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .pure ?_
  dsimp only
  split
  · exact ⟨.refl x, let m := drawn_more (P := x.plan) (m := x.mem) aes k .Blind x.rid; ⟨m.1, m.2, m.3⟩⟩
  · exact ⟨.refl x, fun _ t => t, fun _ t => t, fun _ t => t⟩

theorem send_extra (h : Ok x) {out} (e : x.send aes k = .ok (.ok out, x')) :
    Extra x' ∧ x'.plan = x.plan ∧ x'.me = x.me ∧ x'.done = x.done ∧ (x'.stage = .Sent ∨ x'.stage = .Verdict) ∧
      ∀ u, (x.mem.publics u).There → (x'.mem.publics u).There := by
  obtain ⟨b, e1, rfl⟩ := ends_ok (f := id) e
  have n := form_next h
  have E := n.1.extra
  have le := h.good.1.2.2.2
  have big := rounds_lt h.W h.plain
  have fin {y : Party} (K : Kept x.form y) (s : y.stage = .Sent ∨ y.stage = .Verdict ∧ x.done = rounds x.plan ∧ ∀ w, Free x.plan w →
      (node x.plan w).output = true → (node x.plan w).ready.val ≤ x.done → (y.mem.points w).There) :
      Extra y ∧ y.plan = x.plan ∧ y.me = x.me ∧ y.done = x.done ∧ (y.stage = .Sent ∨ y.stage = .Verdict) ∧
        ∀ u, (x.mem.publics u).There → (y.mem.publics u).There := by
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := K
    refine ⟨⟨k4 ▸ E.sorted, ?_, ?_, fun t => ?_⟩, k1, k2, k3, s.imp_right (·.1), fun u t => k5 ▸ n.2.2.publics u t⟩
    · rw [k1, k3, k5]; exact E.voids
    · rw [k1, k2, k3]; exact fun p a t b c d => k6 p a ⟨t, b⟩ d (E.loose p a t b c d)
    · rw [k1, k3]
      rcases s with s | s
      · rcases t with t | t <;> cases s.symm.trans t
      · exact ⟨s.2.1, fun w _ => s.2.2 w⟩
  unfold Party.message at e1
  split at e1
  · cases e1
  rw [if_neg (by rw [h.ready]; simp)] at e1
  obtain ⟨⟨a, y⟩, e2, e3⟩ := bind_ok.1 e1
  have K := prepare_kept h.good.1.1 h.ready _ e2
  obtain ⟨al, S⟩ := (prepare_fine h.W h.good).2 _ e2
  dsimp only at K al S e3
  cases a with
  | error c => cases e3
  | ok u =>
    dsimp only at e3
    by_cases d : x.done = rounds x.plan
    · simp only [if_pos d] at e3
      obtain ⟨b, e4, e5⟩ := bind_ok.1 e3
      obtain ⟨K', mo⟩ := verdict_kept _ e4
      obtain ⟨-, rfl⟩ := Prod.mk.inj (pure_ok.1 e5)
      refine fin (y := _) (K.trans K') (.inr ⟨rfl, d, fun w f o r => ?_⟩)
      have M := (S rfl).1
      rw [al.1, al.2.1, al.2.2] at M
      have := read_own f.1
      rw [if_neg (by simp [o])] at this
      show ((dropped x.plan x.done b.2.mem).points w).There
      rw [dropped_at (by omega)]
      exact mo.points w (M.points h.prepares w f (.inl (by omega)) (by omega))
    · simp only [if_neg d] at e3
      obtain ⟨b, e4, e5⟩ := bind_ok.1 e3
      have K' := sealed_kept (al.1 ▸ h.plain) (by rw [al.1, al.2.2]; omega) _ e4
      obtain ⟨-, rfl⟩ := Prod.mk.inj (pure_ok.1 e5)
      exact fin (y := _) (K.trans K') (.inl rfl)

end Refine.NunatakCores.Prep.Sound
