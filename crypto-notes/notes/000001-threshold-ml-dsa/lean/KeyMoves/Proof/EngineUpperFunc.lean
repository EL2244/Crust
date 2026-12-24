import KeyMoves.Proof.EngineUpperValues
import MoulinTables.Proof.Engine.SimEngine
import MoulinTables.Proof.Engine.Unread

/-! # The functionality answers alike on stored keys that differ in upper digits -/
noncomputable section
namespace KeyMoves.OnEngine.Upper
open Common Finset Function Classical SeedEngine SeedEngine.Setting
open MoulinTables MoulinTables.Run MoulinTables.Run.Frame MoulinTables.Run.Kernel
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}
attribute [local instance] exactDraws

section Records
variable {B : (F.setting C C').Record} {a : (F.setting C C').Lass} {o L} (q : B.req.prog = Order.program o L) (n : Near a B.las)
include q n
theorem record_run (t x) : Record.run { B with las := a } t x = B.run t x := by
  unfold Record.run
  rw [q]; exact run_las (h := B.hand t) n o L _ _ _
theorem record_truth (t x e y) : B.req.prog.truth (Record.hand { B with las := a } t) x e y = B.req.prog.truth (B.hand t) x e y := by
  rw [q]; exact truth_las (h := B.hand t) n e o L x y
theorem record_allows (t x e) : Record.Allows { B with las := a } t x e ↔ B.Allows t x e := by
  have nl : ¬ B.req.prog.Linked := by rw [q]; exact not_nonempty_empty
  unfold Record.Allows
  simp only [record_run q n, nl, IsEmpty.forall_iff]
theorem record_wire (t x k y u) (e : B.req.prog.out k y = some u) :
    B.req.prog.wire u.wire none (Record.hand { B with las := a } t) (Record.run { B with las := a } t x) = B.req.prog.wire u.wire none (B.hand t) (B.run t x) := by
  rw [record_run q n]
  exact wire_las _ (B.hand t) a _ (bare_out o k y u (by rw [q] at e; exact e)) _
theorem record_outputs (t x rid) : Record.outputs { B with las := a } t x rid = B.outputs t x rid := by
  funext k y
  unfold Record.outputs
  rcases e : B.req.prog.out k y with _ | u
  · rfl
  · simp only [Option.map_some, record_wire q n t x k y u e]
theorem record_result (t x rid i d got z) : Record.result { B with las := a } t x rid i d got z = B.result t x rid i d got z := by
  unfold Record.result
  simp only [record_run q n]
  congr 1
  funext k y
  rcases e : B.req.prog.out k y with _ | u
  · rfl
  · have := record_wire q n t x k y u e
    rw [record_run q n] at this
    simp only [Option.map_some, this]
end Records

/-- The functionality with another store and other values of lasting wires in its records. -/
def relaid (st : (F.setting C C').Store) (sd : p.Party → (F.setting C C').Store) (a : F.Dg → (F.setting C C').Lass) (f : (F.setting C C').Func) :
    (F.setting C C').Func := { f with store := st, stood := sd, records := fun rid => (f.records rid).map fun B => { B with las := a rid } }
structure Good (st : (F.setting C C').Store) (sd : p.Party → (F.setting C C').Store) (a : F.Dg → (F.setting C C').Lass) (f : (F.setting C C').Func) : Prop where
  stored : ∀ k l, (st k l).isSome = (f.store k l).isSome
  points : ∀ j ∈ C, st.at (some j) = f.store.at (some j)
  values : Near (st.at none) (f.store.at none)
  stood : ∀ j k l, (sd j k l).isSome = (f.stood j k l).isSome
  records : ∀ rid B, f.records rid = some B → Near (a rid) B.las ∧ ∃ o L, B.req.prog = Order.program o L
/-- The first state holds upper digits, and is else the second. -/
def Up (f f' : (F.setting C C').Func) : Prop := ∃ st sd a, f = relaid st sd a f' ∧ Good st sd a f'
variable {st : (F.setting C C').Store} {sd : p.Party → (F.setting C C').Store} {a : F.Dg → (F.setting C C').Lass} {f : (F.setting C C').Func}
variable (st sd a f) in
theorem relaid_note (rid) (B : (F.setting C C').Record) : relaid st sd a (f.note rid B) = (relaid st sd a f).note rid { B with las := a rid } := by
  simp only [Func.note, relaid]
  congr 1
  funext r
  by_cases e : r = rid
  · subst e; simp only [update_self, Option.map_some]
  · simp only [update_of_ne e]
/-- The store stays, and records keep their requests and lasting wires. -/
def Stays (f f' : (F.setting C C').Func) : Prop := f'.store = f.store ∧ f'.stood = f.stood ∧
  ∀ rid B', f'.records rid = some B' → ∃ B, f.records rid = some B ∧ B'.las = B.las ∧ B'.req = B.req
theorem Stays.refl (f : (F.setting C C').Func) : Stays f f := ⟨rfl, rfl, fun _ B e => ⟨B, e, rfl, rfl⟩⟩
theorem Stays.note {rid B} (e : f.records rid = some B) (B' : (F.setting C C').Record) (a : B'.las = B.las) (b : B'.req = B.req) :
    Stays f (f.note rid B') :=
  ⟨rfl, rfl, fun r D d => by
    by_cases c : r = rid
    · subst c
      simp only [Func.note, update_self, Option.some.injEq] at d
      exact ⟨B, e, d ▸ a, d ▸ b⟩
    · exact ⟨D, by simpa only [Func.note, update_of_ne c] using d, rfl, rfl⟩⟩
theorem Good.stays {f' : (F.setting C C').Func} (g : Good st sd a f) (s : Stays f f') : Good st sd a f' :=
  ⟨s.1 ▸ g.stored, s.1 ▸ g.points, s.1 ▸ g.values, s.2.1 ▸ g.stood, fun rid B' e => by
    obtain ⟨B, d, u, v⟩ := s.2.2 rid B' e
    rw [u, v]; exact g.records rid B d⟩
theorem adv_stays (z : (F.setting C C').Adv) : Leaves (fun r => Stays f r.2) (adversary matching z f) := by
  cases z with
  | hash z => exact leaves_map (leaves_all _ fun _ => Stays.refl f)
  | fix | points | «show» => exact Stays.refl f
  | go i m => show Stays f (Prod.snd (_, _)); dsimp only; repeat' split
              all_goals exact Stays.refl f
  | name rid e => show Stays f (Prod.snd (_, _)); dsimp only; repeat' split
                  all_goals first | exact Stays.refl f | (refine Stays.note ‹_› _ ?_ ?_ <;> rfl)
  | spoil rid => show Stays f (Prod.snd _); repeat' split
                 all_goals first | exact Stays.refl f | (refine Stays.note ‹_› _ ?_ ?_ <;> rfl)
  | enter i m e o =>
    simp only [adversary]; repeat' split
    all_goals first | exact Stays.refl f | (refine leaves_map (leaves_all _ fun _ => ?_); refine Stays.note ‹_› _ ?_ ?_ <;> rfl)
  | judge i m o => show Stays f (Prod.snd (_, _)); dsimp only; repeat' split
                   all_goals first | exact Stays.refl f | (refine Stays.note ‹_› _ ?_ ?_ <;> rfl)
theorem adv_relaid (g : Good st sd a f) (z : (F.setting C C').Adv) :
    adversary matching z (relaid st sd a f) = (fun r => (r.1, relaid st sd a r.2)) <$> adversary matching z f := by
  have r (rid) : (relaid st sd a f).records rid = (f.records rid).map fun B => { B with las := a rid } := rfl
  have sr (P rid) : (relaid st sd a f).streams P rid = f.streams P rid := rfl
  have sn : (relaid st sd a f).stand = f.stand := rfl
  have en : (relaid st sd a f).entry = f.entry := rfl
  cases z with
  | hash z => simp only [adversary, Functor.map_map]
  | fix k => rfl
  | points =>
    simp only [adversary, map_pure]; congr 2
    funext j
    split_ifs with hj
    exacts [g.points j hj, rfl]
  | go i m =>
    simp only [adversary, map_pure, r, sn]; congr 2
    cases f.stand i m <;> try rfl
    rename_i rid
    dsimp only
    cases f.records rid
    · rfl
    · simp only [Option.map_some]; split_ifs with u v v
      exacts [rfl, (v u).elim, (u v).elim, rfl]
  | name rid x =>
    simp only [adversary, map_pure, r]; congr 2
    cases f.records rid
    · rfl
    · simp only [Option.map_some]; split_ifs with u v v
      exacts [Eq.symm (relaid_note st sd a f _ _), (v u).elim, (u v).elim, rfl]
  | «show» rid places =>
    simp only [adversary, map_pure, r]; congr 2
    funext y
    rcases e : f.records rid with _ | B
    · rfl
    · obtain ⟨n, o, L, q⟩ := g.records rid B e
      simp only [Option.map_some, sr]; split_ifs with u v v
      · rw [record_run q n]; exact record_truth q n ..
      exacts [(v u).elim, (u v).elim, rfl]
  | spoil rid =>
    simp only [adversary, map_pure, r]; congr 1
    rcases e : f.records rid with _ | B
    · rfl
    · obtain ⟨-, o, L, q⟩ := g.records rid B e
      have : B.req.prog.Sealed := q ▸ Over.Quiet.sealed o L
      simp only [Option.map_some, this, not_true, false_and, if_false]
  | enter i m x u =>
    simp only [adversary, r, sn, en]
    split
    · rename_i rid k y _ _
      rcases e : f.records rid with _ | B
      · rfl
      · obtain ⟨-, o, L, q⟩ := g.records rid B e
        simp only [Option.map_some]
        split
        · split_ifs
          · rw [Functor.map_map]
            refine congrArg (· <$> _) (funext fun v => ?_)
            rw [Over.Quiet.enter_eq q, Over.Quiet.enter_eq (B := { B with las := a rid }) q]
            exact congrArg (fun s : (F.setting C C').Func => ((0 : (F.setting C C').Replies), { s with stand := put f.stand i m (.going rid (k + 1)), entry := put f.entry i m none }))
              (relaid_note st sd a f rid { B with given := put B.given i k (some (B.extend i k x)) }).symm
          · rfl
        · rfl
    · rfl
  | judge i m u =>
    simp only [adversary, map_pure, r, sn]; congr 2
    split
    · rename_i rid k d e got y _
      rcases c : f.records rid with _ | B
      · rfl
      · obtain ⟨n, o, L, q⟩ := g.records rid B c
        simp only [Option.map_some, sr]
        split
        · simp only [record_allows q n, record_result q n, record_outputs q n]
          split_ifs with b b' b'
          · rw [show Func.note _ rid _ = _ from (relaid_note st sd a f rid { B with first := some (d, (B.first.map (·.2)).getD y) }).symm]
            rfl
          exacts [(b' b).elim, (b b').elim, rfl]
        · rfl
    all_goals rfl

end KeyMoves.OnEngine.Upper
