import Pins.Paths
import Signer.Stmt
import Orc.Under
/-! The rules of the game, stated a second time. -/
namespace MlDsa.Pins
open Skel Skel.Dist Signer Classical
open Problems (bytesOf Y)

theorem budget {Q A α : Type} [Nonempty A] (c : Q → Nat) (T : Prog Q A α) (n : Nat) :
    T.Budget c n ↔ ∀ l, Asks T l → (l.map c).sum ≤ n := by
  induction T generalizing n with
  | ret x => exact ⟨fun _ l h => by cases h; exact Nat.zero_le _, fun _ => trivial⟩
  | ask q k ih =>
    refine ⟨fun h l p => ?_, fun h => ⟨?_, fun a => (ih a _).2 fun l p => ?_⟩⟩
    · cases p with
      | stop => exact Nat.zero_le _
      | ask p => have := (ih _ _).1 (h.2 _) _ p; have := h.1; rw [List.map_cons, List.sum_cons]; omega
    · have := h [q] (.ask (a := choice inferInstance) .stop); simpa using this
    · have := h _ (.ask p); rw [List.map_cons, List.sum_cons] at this; omega
  | coin d k ih =>
    refine ⟨fun h l p => ?_, fun h b s => (ih b _).2 fun l p => h l (.coin s p)⟩
    cases p with
    | stop => exact Nat.zero_le _
    | coin s p => exact (ih _ _).1 (h _ s) _ p

theorem costs {ι : Type} (B : ι → Processor.Binary Entry) (code) (x : ι × Processor.Shell Entry) (c : Cmd) :
    let ok := x.2.Ok (B x.1) code
    match c with
    | .xof _ => (c.isXof, c.isMake, c.isSign) = (1, 0, 0) ∧ unfit B code x c = 0
    | .expose _ => (c.isXof, c.isMake, c.isSign) = (0, 0, 0) ∧ unfit B code x c = 0
    | .make => (c.isXof, c.isMake, c.isSign) = (0, 1, 0) ∧ (unfit B code x c = 0 ↔ ok)
    | .again _ => (c.isXof, c.isMake, c.isSign) = (0, 0, 1) ∧ (unfit B code x c = 0 ↔ ok)
    | .sign _ _ _ m _ => (c.isXof, c.isMake, c.isSign) = (0, 0, 1) ∧ (unfit B code x c = 0 ↔ ok ∧ m.length ≤ 2 ^ 31) := by
  cases c <;> simp [Cmd.isXof, Cmd.isMake, Cmd.isSign, unfit, Processor.unfit]

attribute [local irreducible] Fips.verify MlDsa.hash in
theorem verdict (O strong g) (M σ : Octets) (w : World) (tr μ v) : let pk := (w.keys.getD g ([], [])).1
    Gives O (hash .shake256 pk 64) tr → Gives O (hash .shake256 (tr ++ M.nat) 64) μ → Gives O (Fips.verify pk M.nat σ.nat) v →
    Gives O (won strong (g, M, σ) w) (decide (w.fault ∨ v ≠ some false ∧ g ∉ w.exposed ∧
      ∀ σ', (g, false, M.nat, σ') ∈ w.log ∨ (g, true, μ, σ') ∈ w.log → strong ∧ σ' ≠ σ.nat)) := by
  intro pk a b c
  unfold won
  refine a.bind (b.bind ?_)
  have k : (w.log.any fun (g', ext, m, σ') => g' = g ∧ m = (if ext then μ else M.nat) ∧ (strong → σ' = σ.nat)) = true ↔
      ¬ ∀ σ', (g, false, M.nat, σ') ∈ w.log ∨ (g, true, μ, σ') ∈ w.log → strong ∧ σ' ≠ σ.nat := by
    rw [List.any_eq_true]
    refine ⟨fun ⟨⟨g', e, m, s⟩, i, h⟩ n => ?_, fun n => byContradiction fun z => n fun s i => ?_⟩
    · dsimp only at h
      replace h := of_decide_eq_true h
      obtain ⟨rfl, rfl, h⟩ := h
      have := n s (by cases e; exact .inl i; exact .inr i)
      exact this.2 (h this.1)
    · refine byContradiction fun y => z (i.elim (fun i => ⟨_, i, ?_⟩) fun i => ⟨_, i, ?_⟩) <;>
        exact decide_eq_true ⟨rfl, rfl, fun t => byContradiction fun u => y ⟨t, u⟩⟩
  dsimp only
  split
  · next f => exact decide_eq_true (.inl f)
  · next f =>
    split
    · next h => exact decide_eq_false fun z => z.elim f fun z => h.elim z.2.1 fun h => k.1 h z.2.2
    · next h =>
      refine c.bind ?_
      show _ = _
      rw [Bool.eq_iff_iff, decide_eq_true_iff, bne_iff_ne]
      exact ⟨fun z => (z.resolve_left f).1, fun z => .inr ⟨z, fun e => h (.inl e), byContradiction fun n => h (.inr (k.2 n))⟩⟩

theorem any_fault (l : Events) : l.any (·.isFault) = decide (.fault ∈ l) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  exact ⟨fun ⟨e, m, h⟩ => (by cases e <;> first | exact m | cases h), fun m => ⟨_, m, rfl⟩⟩
theorem first_reply (u v : Events) (p s) (h : ∀ p s, .reply p s ∉ u) : reply (u ++ .reply p s :: v) = (p, s) := by
  unfold reply
  rw [List.findSome?_append, List.findSome?_eq_none_iff.2 fun e m => by cases e <;> first | rfl | exact absurd m (h _ _)]
  rfl
theorem bytes_inj {n : Nat} {a b : Fin n → Fin 256} (h : bytesOf a = bytesOf b) : a = b := funext fun i =>
  Fin.ext (List.map_inj_left.1 h i (List.mem_finRange i))
theorem point {α : Type} [FinSum.FinT α] (a : α) : (Problems.unifT α).E (fun x => ind (decide (x = a))) = 1 / (FinSum.card α : Rat) := by
  rw [Problems.unifT, E_unif, lsum_congr (g := fun x => if a = x then 1 else 0) fun x _ => by
    by_cases e : a = x
    · simp [e]
    · rw [if_neg e, decide_eq_false (Ne.symm e)]; rfl]
  rw [lsum_ite_eq FinSum.nodup_univ (FinSum.mem_univ a), Rat.mul_one, Rat.div_def, Rat.one_mul]; rfl

theorem commands (O) (run : Exec) (w : World) : let after (l : Events) := w.fault || decide (.fault ∈ l)
    (∀ p, Gives O (step run w (.xof p)) (.y (O p), w)) ∧
    (∀ F : Seed → Events, (∀ ξ, Gives O (run .keygen [[], [], [], bytesOf ξ]) (F ξ)) → ∀ ξ,
      ((step run w .make).run (fixed O) ()).Pr (·.1 = (.seen ((F ξ).map outside),
        ⟨w.seeds ++ [bytesOf ξ], w.keys ++ [reply (F ξ)], w.log, w.exposed, after (F ξ)⟩)) = 1 / 2 ^ 256) ∧
    (∀ g quick ext m rnd pk sk l, w.keys[g]? = some (pk, sk) → pk ≠ [] → Gives O (run (.sign quick ext) [[], m.nat, sk, bytesOf rnd]) l →
      Gives O (step run w (.sign g quick ext m rnd)) (.seen (l.map outside), ⟨w.seeds, w.keys, (g, ext, m.nat, (reply l).1) :: w.log, w.exposed, after l⟩)) ∧
    (∀ g ξ l, w.seeds[g]? = some ξ → Gives O (run .keygen [[], [], [], ξ]) l →
      Gives O (step run w (.again g)) (.seen (l.map outside), ⟨w.seeds, w.keys, w.log, w.exposed, after l⟩)) ∧
    ∀ g ξ pk sk, w.seeds[g]? = some ξ → w.keys[g]? = some (pk, sk) →
      Gives O (step run w (.expose g)) (.seen [.reveal (ξ ++ sk)], ⟨w.seeds, w.keys, w.log, g :: w.exposed, w.fault⟩) := by
  intro after
  refine ⟨fun _ => rfl, fun F h ξ => ?_, fun g q e m r pk sk l a b c => ?_, fun g ξ l a c => ?_, fun g ξ pk sk a b => ?_⟩
  · have n : FinSum.card Seed = 256 ^ 32 := by rw [FinSum.card_fun, FinSum.card_fin, FinSum.card_fin]
    rw [step, Prog.run, Dist.Pr, E_bind, E_congr _ (g := fun x => ind (decide (x = ξ))) fun x => ?_, point, n]
    · decide +kernel
    · rw [((h x).map _).E_run]
      refine congrArg ind (decide_eq_decide.2 ⟨fun e => ?_, fun e => by rw [e, any_fault]⟩)
      exact bytes_inj (List.cons.inj (List.append_cancel_left (congrArg (·.2.seeds) e))).1
  · cases pk with
    | nil => exact absurd rfl b
    | cons => unfold step; simp only [a]; have := c.map fun l => (Ans.seen (l.map outside),
        ({ w with log := (g, e, m.nat, (reply l).1) :: w.log, fault := w.fault || l.any (·.isFault) } : World)); rwa [any_fault] at this
  · unfold step; simp only [a]
    have := c.map fun l => (Ans.seen (l.map outside), ({ w with fault := w.fault || l.any (·.isFault) } : World)); rwa [any_fault] at this
  · unfold step
    dsimp only
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, a, b]; rfl

theorem oracle (run : Exec) (p p' : XQ) (y y' : Y) :
    Processor.wins (step run) {} (fun r _ => .ret (r = (Ans.y y, Ans.y y'))) (.ask (.xof p) fun a => .ask (.xof p') fun b => .ret (a, b)) =
      if p = p' then if y = y' then (1 / 2 ^ 512 : Rat) else 0 else (1 / 2 ^ 1024 : Rat) := by
  have n : (FinSum.card Y : Rat) = 2 ^ 512 := by
    rw [FinSum.card_fun, FinSum.card_fin, FinSum.card_fin]; decide +kernel
  have u : ∀ a : Y, (unif (FinSum.univ Y)).E (fun x => ind (decide (x = a))) = 1 / 2 ^ 512 := fun a => n ▸ point a
  simp only [Processor.wins, Prog.via, step, Prog.bind, Prog.run, Dist.Pr, E_bind, E_pure, Prod.mk.injEq, Ans.y.injEq]
  rw [E_lazy_none rfl]
  split
  · next e =>
    subst e
    rw [E_congr _ (g := fun x => ind (decide (x = y ∧ x = y'))) fun x => by rw [E_lazy_some (y := x) (by simp [look])]]
    split
    · next e => subst e; simp only [and_self]; exact u y
    · next e => exact (E_congr _ fun x => congrArg ind (decide_eq_false fun h => e (h.1.symm.trans h.2))).trans (E_zero _)
  · next e =>
    rw [E_congr _ (g := fun x => ind (decide (x = y)) * (1 / 2 ^ 512)) fun x => ?_, E_mul_right, u]
    · decide +kernel
    · rw [E_lazy_none (by simp [look, e]), ← u y', ← E_mul_left]
      refine E_congr _ fun z => ?_
      by_cases a : x = y <;> by_cases b : z = y' <;> simp [a, b]
end MlDsa.Pins
