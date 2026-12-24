import Rime.Estimates.Repair.Proof.ExpandA.Route
import Rime.Estimates.Repair.Proof.JoinSpecCd
import Rime.Estimates.Repair.Proof.LongDigest.Shape
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Wide
open Rime.Estimates.Wide
variable [Caps]
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Bound
open Rime.Estimates.Repair.Still.Keygen hiding Profiled readsOf toDealt
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G}
theorem still_digested (r : ℕ) (rho : Key) (s : (Still.Keygen.Cd.toDealt T C' ld r).σ) :
    (Still.Keygen.Cd.toDealt T C' ld r).host (.ora (.a rho)) s =
    if rho = s.2.2.1.rho₀ then .ret (s.2.2.1.A₀, s) else .ask (.inr (.inr (.inr (.inl (.a rho))))) fun A => .ret (A, s) := by
  have e : (Still.Keygen.Cd.toDealt T C' ld r).host (.ora (.a rho)) s =
      (·, s) <$> right (right (side (ask ld 13 (s.2.2.1.data.box T) (.a rho))) >>= .ret) := by
    show _ <$> (right ((Still.Keygen.Cd.bottom T C' ld).host (.pub (.a rho)) s.2) >>= fun x => pure ((x.1, s.1), x.2)) = _
    erw [Still.Keygen.Cd.bottom_pub, right_map]
    exact (Law.bind_assoc ..).trans ((Law.bind_assoc ..).trans rfl)
  by_cases h : rho = s.2.2.1.rho₀
  · have a : ask ld 13 (s.2.2.1.data.box T) (.a rho) = pure s.2.2.1.A₀ := if_pos ⟨by decide, h⟩
    exact (e.trans (congrArg (fun p => (·, s) <$> right (right (side p) >>= .ret)) a)).trans (if_pos h).symm
  · have a : ask ld 13 (s.2.2.1.data.box T) (.a rho) = base (.a rho) := if_neg fun e => h e.2
    exact (e.trans (congrArg (fun p => (·, s) <$> right (right (side p) >>= .ret)) a)).trans (if_neg h).symm
theorem host_digested (r : ℕ) (rho : Key) (s : Moves.Over G × (Still.Keygen.Cd.toDealt T C' ld r).σ) :
    (Keygen.Cd.toDealt T C' ld r).host (.ora (.a rho)) s =
    if rho = s.2.2.2.1.rho₀ then .ret (s.2.2.2.1.A₀, s) else .ask (.inr (.inr (.inr (.inr (.inl (.a rho)))))) fun A => .ret (A, s) := by
  have e0 : ∀ t : Moves.Over G, (Moves.toStill T).host (.ora (.a rho)) t = (·, t) <$> Moves.below (.ora (.a rho)) := fun t => by
    unfold Moves.toStill Moves.moves; dsimp only; split <;> rfl
  show (fun r => (r.1.1, r.1.2, r.2)) <$> ((Moves.toStill T).host (.ora (.a rho)) s.1).serve
    ((Still.Keygen.Cd.toDealt T C' ld r).inner _) s.2 = _
  rw [e0]
  show (fun r => (r.1.1, r.1.2, r.2)) <$> (right ((Still.Keygen.Cd.toDealt T C' ld r).host (.ora (.a rho)) s.2) >>=
    fun r => .ret ((r.1, s.1), r.2)) = _
  rw [still_digested r rho s.2]
  split <;> rfl
theorem off_digest (d : Still.Keygen.Cd.Opened G) (z : Ora T) (h : Plain (.ora z)) :
    Off (fun y => ∃ rho, y = .inl (.a rho)) (Still.Keygen.Cd.reads d z) := by
  cases z
  case a rho => exact (h rho rfl).elim
  case h x =>
    cases x
    case coin => rw [Still.Keygen.Cd.reads]; split; exacts [⟨nofun, fun _ => trivial⟩, ⟨nofun, fun _ => ⟨nofun, fun _ => trivial⟩⟩]
    case rho =>
      rcases d with _ | ⟨p, r⟩ <;> rw [Still.Keygen.Cd.reads]
      · exact ⟨nofun, fun _ => trivial⟩
      · split_ifs
        exacts [⟨nofun, fun _ => trivial⟩, trivial, ⟨nofun, fun _ => trivial⟩]
    all_goals exact ⟨nofun, fun _ => trivial⟩
  all_goals exact ⟨nofun, fun _ => trivial⟩
section
variable {Γ : Type} [AddCommGroup Γ]
theorem sorted_low (code : (β : Type) → β → Γ) (h : Still.Keygen.Cd.Xors Γ code) (ld : Party G) :
    Sorted Still.Call.isOra Dealt.Call.isOra (fun x => code x.Reply) (fun y => code y.Reply)
      (codes (fun e => e.elim) (codes (Still.Keygen.Cd.spotCode code) (Still.Keygen.Cd.lowCode code)))
      (Still.Keygen.Cd.readsOf (T := T) ld) 2 := fun t x hx => by
  cases x <;> try cases hx
  rename_i z
  cases z
  case s x => exact .inl ⟨.s x, id, rfl, rfl, fun _ => rfl⟩
  case f y => exact .inl ⟨.f y, id, rfl, rfl, fun _ => rfl⟩
  all_goals
    refine .inr ?_
    rw [Still.Keygen.Cd.readsOf_ora, ← right_map]
    refine Last.ends_right (a := fun _ => false) ?_
  · exact Still.Keygen.Cd.ends_reads h ld t _
  · rw [Still.Keygen.Cd.reads, Still.Keygen.Cd.ora, via_call]
    · refine Still.Keygen.Cd.ends_low _ ?_
      rw [ask]; split_ifs
      exacts [trivial, Still.Keygen.Cd.ends_one _ rfl _]
    all_goals nofun
end
theorem coded_digested : Bound.CodedIf Still.Keygen.Cd.Xors (fun x => x.isOra && decide (Plain x)) Dealt.Call.isOra
    (Keygen.Cd.readsOf (T := T) ld) 2 := by
  intro Γ _ code h
  refine ⟨codes (fun z => code (Moves.Spot.Ans z)) (codes (fun e => e.elim) (codes (Still.Keygen.Cd.spotCode code)
    (Still.Keygen.Cd.lowCode code))), fun u z one => ?_, fun t x e => ?_⟩
  · have u (x : Point G) := u (.ora (.h x)) (Bool.and_eq_true_iff.2 ⟨rfl, decide_eq_true nofun⟩)
    rcases z with z | e | ((z | z) | z) | z | z
    · exact one
    · exact e.elim
    · exact one
    · exact fun a b e => LeftInverse.injective (Still.Keygen.Cd.drop_glue z.2) (u (.coin 0 ld 0) e)
    · exact one
    · exact one
    · cases z
      case pad V i d => exact fun a b e => congrArg Prod.snd (u (.image V i 0) (a₁ := (d, a)) (a₂ := (d, b)) e)
      all_goals exact one
  · exact ((lasts.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ one_le_two
      (Keygen.refused_sorted code (fun z => code (Moves.Spot.Ans z)) 2)).2 _ _ _ _ _ _ _ _ _).2 (sorted_low code h ld) ((), t) x
      (Bool.and_eq_true_iff.1 e).1
theorem digested_holds (top : Bound.digested.Holds) (shape : Keygen.Cd.Profiled) : digested.Holds := by
  refine ⟨top, fun G T C' ld r => ⟨fun rho => .inr (.inr (.inr (.inl (.a rho)))), fun _ => id, fun _ => id, ⟨fun _ => rfl, ?_,
    fun _ _ => rfl, fun _ => PMF.map_id _⟩, fun i s => Keep.start s.2.2.2.1 = (i.1, i.2.1), fun i => ?_, fun i x s => ?_,
    fun i rho s h => ?_⟩, fun G T C' ld w r f => ⟨_, (shape G T C' ld w r f).1, fun d z h => ?_, coded_digested⟩⟩
  · rintro (x | e | y | (x | rho | x | x) | x) _ ⟨⟩
    rfl
  · have k := fun x (s : Last T) => Keep.finish_keeps (C' := C') (ld := ld) (ρ := (i.1, i.2.1)) x s
    have kb := comp_host (L' := Still.Keygen.bottom T C' ld) (Still.Keygen.Cd.digest T) k
    show Leaves _ (((Moves.toStill T).comp ((Still.Keygen.upper C' ld T r).comp (Still.Keygen.Cd.bottom T C' ld))).first i)
    exact comp_first (L' := Still.Keygen.Cd.toDealt T C' ld r)
      (P := fun t : (Still.Keygen.Cd.toDealt T C' ld r).σ => Keep.start t.2.2.1 = (i.1, i.2.1)) (Moves.toStill T)
      (comp_host (L' := Still.Keygen.Cd.bottom T C' ld) (Still.Keygen.upper C' ld T r) kb)
      (comp_first (L' := Still.Keygen.Cd.bottom T C' ld) (Still.Keygen.upper C' ld T r) kb
        (comp_first (L' := Still.Keygen.bottom T C' ld) (Still.Keygen.Cd.digest T) k (leaves_map _ fun _ => rfl)))
  · have k := fun x (s : Last T) => Keep.finish_keeps (C' := C') (ld := ld) (ρ := (i.1, i.2.1)) x s
    have kb := comp_host (L' := Still.Keygen.bottom T C' ld) (Still.Keygen.Cd.digest T) k
    intro u
    show Leaves _ (((Moves.toStill T).comp ((Still.Keygen.upper C' ld T r).comp (Still.Keygen.Cd.bottom T C' ld))).host x s)
    exact comp_host (L' := Still.Keygen.Cd.toDealt T C' ld r)
      (P := fun t : (Still.Keygen.Cd.toDealt T C' ld r).σ => Keep.start t.2.2.1 = (i.1, i.2.1)) (Moves.toStill T)
      (comp_host (L' := Still.Keygen.Cd.bottom T C' ld) (Still.Keygen.upper C' ld T r) kb) x s u
  · rw [← (Prod.mk.inj h).1, ← (Prod.mk.inj h).2]; exact host_digested r rho s
  · show Off _ ((Moves.refused (.ora z)).via (readsBoth (fun d => Still.Keygen.Cd.readsOf (T := T) ld d) d))
    refine off_via (bad := fun x => x ≠ .inl (.ora z)) ⟨fun e => e rfl, fun _ => trivial⟩ fun x u => ?_
    obtain rfl : x = .inl (.ora z) := not_not.1 u
    show Off _ (right (Still.Keygen.Cd.readsOf ld d (.ora z)))
    refine off_right (bad := fun y => ∃ z, y = .inr z ∧ ∃ l, z = .inr l ∧ Slot l) ?_ ?_
    · rintro (e | y | (x | rho | x | x) | x) ⟨⟩
      exact ⟨_, rfl, _, rfl, rho, rfl⟩
    · refine (show Off _ (right ((Still.Keygen.Cd.reads d.1 z).via (Still.Keygen.Cd.thru ld d.2))) from ?_)
      refine off_right (bad := fun y => ∃ l, y = .inr l ∧ Slot l) (fun _ ⟨_, e, l, e', v⟩ => by cases e; exact ⟨l, e', v⟩) ?_
      refine off_via (off_digest d.1 z h) ?_
      rintro (z | z) u
      · exact off_right (fun _ ⟨_, e, v⟩ => by cases e; exact v) (off_answer d.2 z fun rho e => u ⟨rho, by cases e; rfl⟩)
      · exact ⟨fun ⟨_, e, _, e', _⟩ => (by cases e; cases e'), fun _ => trivial⟩
end Rime.Estimates.Repair.Wide
