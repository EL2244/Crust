import Refine.GlazeNamed.Proof.Carried.Top.Run
/-! # The win, the deal, and the game on one table -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Common.Threshold.Witness (fixed_bind fixed_bind' fixed_map)
variable {Y : Setup} {α β : Type}

theorem win_le {K : Funs Y} {g : Y.Tables} {pub dealt s t c} (h : Sim K g pub dealt s t c) (hC : Y.C.card < Y.ρ.T) (o : Bytes × Bytes) :
    (PMF.pure (Wins g pub.1 o s) : PMF Prop) True ≤
      fixed g (Y.model.unapproved 0 ⟨holding pub.1, o.1, Fips204.decodeSig o.2⟩ c) True := by
  by_cases w : Wins g pub.1 o s
  swap
  · rw [PMF.pure_apply, if_neg fun e => w (by rw [← e]; trivial)]; exact zero_le
  obtain ⟨v, new⟩ := w.resolve_left (by rw [h.sound]; nofun)
  have never {h' new} :
      ¬ Y.model.Agreed c.log (Common.Threshold.strictAt 0) h' new := by
    rintro ⟨aux, x, -, i, -, run, st⟩
    obtain ⟨-, _, _, -, e⟩ := h.started i run _ st
    cases e
  have prot : Y.model.Protects c.log (Common.Threshold.strictAt 0) (holding pub.1) := by
    refine ⟨.inl (by rw [h.public]), fun h' r => ?_⟩
    obtain rfl : h' = holding pub.1 := by
      cases r with
      | first => rfl
      | next _ a => exact (never a).elim
    have : ({x ∈ (holding (Γ := Y.G) pub.1).com.parties | ¬ Y.model.Honest c.log (holding pub.1) x} : Finset _) = Y.C := by
      ext x
      simp only [Finset.mem_filter, Common.Threshold.Model.Honest, Common.Threshold.Log.Party, h.corrupt]
      exact ⟨fun ⟨_, n⟩ => by_contra fun m => n ⟨⟨x, rfl, trivial⟩, fun ⟨i, e, a, _⟩ => m (e ▸ a)⟩,
        fun m => ⟨Finset.mem_univ _, fun n => n.2 ⟨x, rfl, m, fun z => z.1⟩⟩⟩
    exact ⟨this ▸ hC, this ▸ Nat.le_sub_one_of_lt hC⟩
  have fresh : Y.model.New c.log c.log.Approved false 0 ⟨holding pub.1, o.1, Fips204.decodeSig o.2⟩ := by
    rintro h' - ⟨r, ⟨-, e⟩, x, -, i, -, run, st⟩
    obtain ⟨-, S, M, hM, e'⟩ := h.started i run _ st
    cases e'
    exact new M hM e.symm
  have : fixed g (Y.model.unapproved 0 ⟨holding pub.1, o.1, Fips204.decodeSig o.2⟩ c) = .pure True := by
    show fixed g ((Y.S.verify (pub.1, 0) pub.1.pk o.1 (Fips204.decodeSig o.2) >>= fun a => pure (a ∧ _)) >>= fun a => pure (a ∧ _)) = _
    rw [fixed_bind, fixed_bind, v, PMF.pure_bind]
    exact (PMF.pure_bind _ _).trans (congrArg PMF.pure (eq_true ⟨⟨trivial, prot⟩, fresh⟩))
  rw [this]
  exact le_of_eq (by rw [PMF.pure_apply, PMF.pure_apply, if_pos rfl, if_pos (eq_true (.inr ⟨v, new⟩)).symm])

theorem held_twice (d : Deal Y.ρ) (i : Party Y.ρ) : (d.heldBy i).heldBy i = d.heldBy i := by
  unfold Deal.heldBy
  congr 1 <;> funext x <;> dsimp only <;> split <;> rfl
/-- The set-up deals a key that passes. -/
theorem setup_law (g : Y.Tables) : fixed g Y.S.setup = (Common.unif (Common.Rho × Common.Mat)).bind fun a =>
    (Common.given (deal Y.ρ) Y.Δ.pass).bind fun d => (Common.unif _).bind fun K =>
      let k : Public := (a, Common.image a.2 d.secret)
      .pure ((k, d.estimate ∅), fun i => ((((dealt (Γ := Y.G) k d K i, fun _ => none), 0, fun _ => none), {}), {}), {}) := rfl
theorem passes {R} (h : Y.Δ.Sound R) {d} (hd : d ∈ (Common.given (deal Y.ρ) Y.Δ.pass).support) : Y.Δ.pass d := by
  unfold Common.given at hd
  split at hd
  · exact ((PMF.mem_support_filter_iff _).1 hd).1
  · rename_i n
    have := h.rate
    rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun x a b => n ⟨x, b, a⟩)] at this
    simp at this

theorem wins_le (h : Handles fun _ => True) (K : Calls Y) (A : Player Y) {R} (hr : Y.ρ ∈ rows) (ho : Y.Δ.OnRows) (hs : Y.Δ.Sound R)
    (hC : Y.C.card < Y.ρ.T) (g : Y.Tables) (hg : Y.Drawn g) :
    wins K g A ≤ fixed g (Y.model.game Y.C (Y.model.unapproved 0) (toModel K A)) True := by
  have e : fixed g (Y.model.game Y.C (Y.model.unapproved 0) (toModel K A)) = (fixed g Y.S.setup).bind fun d =>
      (below g ((A (d.1, fun i => if i ∈ Y.C then some (d.2.1 i) else none)).serve (front K.φ d.1.1) {})
        ⟨⟨d.1, Y.C.toList.map .corrupt⟩, d.2.1, d.2.2⟩).bind fun z =>
          fixed g (Y.model.unapproved 0 ⟨holding d.1.1, z.1.1.1, Fips204.decodeSig z.1.1.2⟩ z.2) := by
    unfold Common.Threshold.Model.game Common.Threshold.Model.play
    rw [fixed_bind, fixed_bind, PMF.bind_bind]
    refine congrArg _ (funext fun d => ?_)
    show PMF.bind (below g (Prog.bind _ _) _) _ = _
    rw [below_bind', PMF.bind_bind]
    dsimp only
    congr 1
    · congr!
    funext z
    show PMF.bind (PMF.pure (_, z.2)) _ = _
    rw [PMF.pure_bind]
  rw [e, wins]
  refine bind_le fun x hx => ?_
  rw [setup_law] at hx
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
  obtain ⟨a, -, d, hd, P, -, rfl⟩ := hx
  refine run_le K g _ _ (coupled_all K g _ _ h hg ⟨hr, ho, fun i S ⟨_, hi, r, er, hS, hl, _⟩ => ?_⟩) (fun o s => .pure (Wins g _ o s))
    (fun o c => fixed g (Y.model.unapproved 0 ⟨holding _, o.1, Fips204.decodeSig o.2⟩ c)) (fun o s t c hh => win_le hh hC o) _ _ _ _ ?_
  · have : Y.Δ.rest (d.heldBy i) S.1 i = Y.Δ.rest d S.1 i := by unfold Dealer.rest; rw [held_twice]
    have row : S.row = r := by rw [Seat.row, Option.mem_def.1 er]; rfl
    show Short (Y.Δ.shape S.row (Y.Δ.rest (d.heldBy i) S.1 i)) ∧ ((Y.Δ.row S.row).checked (Y.Δ.rest (d.heldBy i) S.1 i)
      (Y.Δ.shape S.row (Y.Δ.rest (d.heldBy i) S.1 i))).Passes 49 44.76 0.0159925
    rw [this, row]
    exact hs.check d (passes hs hd) S.1 r hS hl i hi
  · refine ⟨rfl, rfl, fun i => by simp [Log.Corrupt], rfl, ?_, ?_, ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, nofun, ?_, nofun, fun _ _ _ => ⟨rfl, rfl⟩⟩
    · simp [joinsOf, List.filterMap_map]
    · simp [answersOf, List.filterMap_map]
    · rintro i run x ⟨o, n, m⟩; simp at m
    · rintro i - id (n | n | ⟨_, n⟩ | ⟨_, n⟩ | n | ⟨_, n⟩)
      exacts [(n rfl).elim, n.elim, n.elim, (nomatch n), n.elim, (n rfl).elim]

end Refine.Glaze.Play
