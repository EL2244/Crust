import Refine.MoulinHelpedSealed.Roles
import Refine.MoulinHelpedSealed.Proof.Batch
import Refine.MoulinHelpedSealed.Proof.Online
import Refine.MoulinHelpedSealed.Proof.Says
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Refine.Helped.Sign Aeneas.Std.WP
variable {G : Setup} {V α : Type}
theorem keepsRel {N : Setting G V} {X e store B R} (hO : ∀ i, (at' X e store N i).Opens (B i) (R i)) (hB : ∀ i, (at' X e store N i).Batches (B i) (R i))
    (hS : ∀ i, (at' X e store N i).Signs (B i) (R i)) (p : Prog (Call G V) Call.Reply α) : ∀ (w : World N) c, Rel store B R w c →
    ∀ r ∈ (lawWith (fun x w => .pure (World.move X x w)) p w).support, ∃ c', Rel store B R r.2 c' := by
  induction p with
  | ret a => exact fun w c h r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨c, h⟩
  | draw q k ih =>
    intro w c h r m
    obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih b w c h r m
  | ask x k ih =>
    intro w c h r m
    obtain ⟨c', -, h'⟩ := moved hO hB hS x h
    rw [lawWith, PMF.pure_bind] at m
    exact ih _ _ _ h' r m
theorem signsAt {F : Fixed G V} (g : F.Good) (BatchAt) : F.Signs BatchAt (Online.ReadyAt F (Online.Quick F)) := fun d q s b phases a y hy hq e ⟨s1, s2, s3, hr⟩ => by
  have hB := Online.briefly g
  rw [e] at hr
  have st : Online.Sits s a := ⟨s1, s2, s3⟩
  obtain ⟨H, c, p, h, hs⟩ | ⟨lv, gone⟩ := hr
  swap
  · exact Online.erased_runs g lv gone hq st e y hy
  have pass {y} (u : F.runs (a.reads F.i F.D F.store.1 y) = .pass) (v : feeds F.N F.X F.i F.store d q s y = some ((.nothing, none), d)) :
      F.Agrees BatchAt (Online.ReadyAt F (Online.Quick F)) d q a y (feeds F.N F.X F.i F.store d q s y) (F.takes d.armed a y) := by
    rw [Online.takes_pass _ u, v]; exact Online.agrees_refused st hq e (.inl ⟨H, c, p, h, hs⟩) fun _ => by rw [u]; simp [Proc.falls]
  have r := Online.is_ready h
  cases y with
  | reply y => exact pass (by simp only [Proc.reads, r, if_true]; rfl) (by simp only [feeds, e])
  | handed y => exact pass (by simp only [Proc.reads, r, if_true]; rfl) (by simp only [feeds, e])
  | stop => exact pass (by simp only [Proc.reads, r, if_true]; rfl) (by simp only [feeds, e])
  | sign k y =>
    by_cases kind : part y 3 = [1]
    exacts [hB.opens _ _ _ _ _ _ _ _ _ _ _ _ h hs hy hq st e kind, Online.sign_runs g h hs hy hq st e kind]
  | online k y =>
    rcases u : phases k with _ | _ | sg | sg
    exacts [Online.idle_runs h hs hq st e (by rw [u]; rfl), Online.idle_runs h hs hq st e (by rw [u]; rfl), Online.long_runs g h hs hy st e u,
      hB.turns _ _ _ _ _ _ _ _ _ _ _ _ _ h hs hy hq st e u]
theorem oneRole : OneRole := fun G V α N X A hN hK y my r mr i p s b phases u m hp hs l1 l2 => by
  rw [fixed_setup] at my
  have good := setup_good (N := N) _ y my
  let e : (x : Point G) → x.Ans := fun x => x.law.support_nonempty.some
  let store (i : Party G) := (y.2.1 i).1
  have F (i) : (at' X e store N i).Good := ⟨hN, hK, (good i).2.1, (good i).2.2⟩
  let R (i) := Online.ReadyAt (at' X e store N i) (Online.Quick (at' X e store N i))
  choose B hO hB using fun i => batch_holds G V _ (F i) (R i) fun b a H c p h e => .inl ⟨H, c, p, Online.held_of h, fun k => ⟨e k, h.quick k⟩⟩
  obtain ⟨c', rel⟩ := keepsRel (store := store) hO hB (fun i => signsAt (F i) (B i)) _ _ ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, y.2.1, ()⟩ ⟨by simp [asRead, List.map_map, Function.comp_def], rfl, rfl, fun _ => rfl, fun i => by
    show Fixed.Mirrors _ _ {} (y.2.1 i).2
    rw [(good i).1]; exact ⟨rfl, fun _ => .none⟩⟩ r mr
  have at0 := (rel.desks i).2 p
  rw [hp] at at0
  generalize (c'.state i).2.procs p = q at at0
  cases at0 with
  | some v =>
    rename_i a
    obtain ⟨s1, -, -, hr⟩ := v
    rw [hs] at hr
    obtain ⟨H, c, pp, h, -⟩ | ⟨-, gone⟩ := hr
    · obtain ⟨cc, ecc, hcc⟩ := Refine.Helped.Short.wraps.among h.code
      have role : decide (i ∈ a.t.signers) = cc := Bool.eq_iff_iff.2 (by rw [hcc, h.party.2, h.task.2, Online.after_signers]; simp)
      obtain ⟨v, ev, hv⟩ := spec_imp_exists (by_role (X := X) (Q := fun r => r = (.Err .Task, b)) u m (decide (i ∉ s.t.signers)) cc ecc
        (let ⟨_, r, _⟩ := h.code; r.batch.toLoaded.party)
        (fun z => absurd (z.trans role.symm) (by rw [s1]; simp)) fun _ => rfl)
      exact hv ▸ ev
    · obtain ⟨v, ev, hv⟩ := spec_imp_exists ((erased_spec (X := X) gone).1 u m (decide (i ∉ s.t.signers)) l1 l2)
      exact hv ▸ ev
end Refine.MoulinHelpedSealed
