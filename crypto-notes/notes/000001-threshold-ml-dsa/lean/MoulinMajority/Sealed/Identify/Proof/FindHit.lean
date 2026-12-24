import MoulinMajority.Sealed.Identify.Proof.FindHitRipe
import MoulinMajority.Sealed.Identify.Proof.FindHitEnds
import MoulinMajority.Sealed.Identify.Proof.FindHitTrace
import MoulinMajority.Sealed.Proof.Joined
/-! # A dealt source or coin that stops a run is rare under the layer -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Hit
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (pairOf mine Room)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {V α : Type} {D : Form G V}

theorem start_base (o : Table G) : ∀ y ∈ (fixed o (start' D)).support, ∃ w : Sure.World D, w.o = o ∧ Sure.Base w (y.2, []) := by
  intro y m
  simp only [start', fixed_map, fixed_bind, PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at m
  obtain ⟨_, ⟨⟨⟨v, keep⟩, z⟩, -, K, -, hedge, -, m⟩, rfl⟩ := m
  cases (PMF.mem_support_pure_iff ..).1 m
  exact ⟨⟨o, K, z.2.stored.filter (keep ·.2.1), hedge, _⟩, rfl, rfl, fun i => by simp [Log.Corrupt], fun _ => rfl, rfl⟩
theorem traced_run (p : Split.Opened D α) : ∀ z : Traced D, (p.via fun | .inl x => call x | .inr _ => sample (unif Dig)).serve (model D).answer z.1 =
    (fun r => (r.1, r.2.1)) <$> p.serve tracing z := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q f ih => exact fun z => congrArg (Prog.draw q) (funext fun b => ih b z)
  | ask x f ih =>
    intro z
    rcases x with x | x
    · show (model D).answer x z.1 >>= _ = _ <$> ((_ <$> (model D).answer x z.1) >>= _)
      rw [bind_map_left, _root_.map_bind]
      exact congrArg _ (funext fun r => ih r.1 (r.2, z.2))
    · exact congrArg (Prog.draw _) (funext fun v => ih v (z.1, (x, z.1) :: z.2))
def Φ (s : Shot G) (g : Config (layered D)) : Prop := Ripe s g.log fun i => (g.state i).2
theorem hit_le (traces : Traces) (hG : G.Ok) {dec} (B : Cheaters D) {n k} : chanceOf dec B n (hit k) ≤
    (model D).adv (.random (Oracle.law G)) G.corrupt (fun s g => pure (∃ u ∈ s, Φ u g)) ((cutAt D _ k).run (B.opened dec n)) := by
  have := countable_oracle (G := G)
  rw [chanceOf, adv_eq', adv_eq', chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have lift (p p' : Reading G Bool) (h : ∀ o, fixed o p true ≤ fixed o p' true) :
      lazy (Oracle.law G) p (fun _ => none) true ≤ lazy (Oracle.law G) p' (fun _ => none) true := by
    simpa [lazy_pure] using lazy_le (Oracle.law G) p p' (pure false) 1 0 fun o => by rw [one_mul, add_zero]; exact (h o).trans le_self_add
  refine lift _ _ fun o => ?_
  rw [Hop.play, Hop.play, fixed_bind, fixed_bind, bind_true, bind_true]
  refine avg_le_avg fun y m => ?_
  obtain ⟨w, rfl, base⟩ := start_base o y m
  have l : fixed w.o ((B.logged dec n y.1).serve (model D).answer y.2 >>= fun r => (fun b => decide b) <$> hit k r.1 r.2) true ≤
      val (left w.o) (fun _ => seen Φ k) (B.opened dec n y.1) (y.2, []) := by
    rw [show (B.logged dec n y.1).serve (model D).answer y.2 = _ from traced_run (B.opened dec n y.1) (y.2, []), bind_map_left, fixed_bind, bind_true]
    have e := fixed_run w.o tracing (fun _ z => pure (decide (∃ x ∈ z.2.reverse[k]?, Φ x.1 x.2))) (B.opened dec n y.1) (y.2, [])
    rw [fixed_bind, bind_true] at e
    refine le_of_le_of_eq (avg_le_avg fun r mr => ?_) (e.trans (congrArg (val _ · _ _) (funext₂ fun _ z => ?_)))
    · refine (Row.verdict_le w.o (.bind (Row.dry_entry ..) fun _ => .pure _) (ripe_of_hit traces hG B w base mr)).trans_eq ?_
      simp only [Row.ind, fixed_pure, PMF.pure_apply, Φ]; congr 1; simp
    · simp only [seen, fixed_pure, PMF.pure_apply]; congr 1; simp
  refine l.trans ((before _ (y.2, []) (Nat.zero_le _)).trans_eq ?_)
  have e := fixed_run w.o (Law.nest (cutHost k) (model D).answer) (fun _ z => pure (decide (∃ u ∈ z.1.2, Φ u z.2))) (B.opened dec n y.1) ((0, none), y.2)
  refine ((congrArg (val _ · _ _) (funext₂ fun _ z => ?_)).trans e.symm).trans (congrArg (fun p => fixed w.o p true) ?_)
  · simp only [kept, fixed_pure, PMF.pure_apply]; congr 1; simp
  · rw [cut_run, Common.serve_map, bind_map_left, Sessions.serve_nest, bind_map_left]
    exact congrArg _ (funext fun r => congrArg Prog.ret (decide_eq_decide.2 Iff.rfl))
theorem named_le (blinds : Blinds) (hG : G.Ok) (A : Adversary G (Option (SessionId G × (Party G → Bool → Party G → Vals)))) :
    (gameOn doomed).chance A ≤ sourceChance := by
  let none' : SessionId G × (Party G → Bool → Party G → Vals) := ((.keygen 0, fun _ => none, 0), 0)
  refine le_trans (le_of_eq ?_) (blinds G (fun u => (·.getD none') <$> A u) hG)
  rw [gameOn, wideGame, chance_on, chance_on]
  refine congrArg (fun p => (lazy Ora.law p (fun _ => none) true).toReal) ?_
  simp only [Hop.play, Common.serve_map, bind_map_left]
  refine congrArg _ (funext fun y => congrArg _ (funext fun r => congrArg (fun b => pure b) (decide_eq_decide.2 ?_)))
  rcases r with ⟨_ | u, z⟩
  · exact ⟨by simp, fun h => by obtain ⟨⟨-, _, _, _, e⟩, -⟩ := h; cases e⟩
  · simp
theorem hits_of (traces : Traces) : Hits := fun blinds G V D dec B n k n₀ M₀ S₀ M v hG room _ _ grows hv hM => by
  have mono : Mono v := ⟨grows.1, grows.2.1, fun a b μ l u => (grows.2.2 a b μ l u).1⟩
  have pure_le {a b : Prop} {_ : Decidable a} {_ : Decidable b} (h : a → b) : (PMF.pure (decide a)) true ≤ (PMF.pure (decide b)) true := by
    by_cases u : a
    · simp [u, h u]
    · simp [u]
  have sends := cut_sends (k := k) hM
  refine near_up (near_on (fin := ripe) (pick := named D) (ver := doomed) (eight Core.toBooks) hG room mono (grows.2.2 _ _ _ le_rfl (by positivity)).2 (cut_gains hv) sends
    ⟨(hit_le traces hG B).trans (opens_by (fin := ripe) _ (fun g a c s e st => ?_) _), guarded_by _ _,
      Core.books_wide (fin := ripe) (pick := named D) (ver := doomed) (fun o f s b => ?_) (fun o f w m J A _ => ?_)
        Core.all_steps (fun _ _ h => h.mono (Nat.le_succ _)) hG room sends, Naming.names_on G _, game_on _ _ _⟩) le_rfl
    (add_le_add (named_le blinds hG _) le_rfl)
  · refine pure_le fun ⟨u, mu, h⟩ => ⟨u, mu, ?_⟩
    rw [← e, show s.desk = fun i => (c.state i).2 from funext fun i => (st i).2.symm]; exact h
  · exact PMF.pure_apply_of_ne _ _ fun e => by obtain ⟨u, -, h⟩ := of_decide_eq_true e.symm; exact b h.1
  · refine pure_le fun ⟨u, mu, h⟩ => ?_
    obtain ⟨t, root, e, d⟩ := carried G V D w m u hG J A h
    exact ⟨_, by rw [show f = some u from mu]; simp only [named, Option.bind_some, e, Option.map_some]; rfl, d⟩
theorem hits : Hits := hits_of traces
end MoulinMajority.Sealed.Identify.Hit
