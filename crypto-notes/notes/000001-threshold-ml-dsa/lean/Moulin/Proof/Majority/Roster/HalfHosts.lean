import Moulin.Proof.Majority.Roster.HalfStep
import Moulin.Proof.Majority.String.AfterBase
open Moulin.Engine MoulinUnaided MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace Moulin.Proof.Half
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.CheckLayer (padded simulated Only simSide net)
open MoulinUnaided.Whole.CheckKeys (Busy idle_calm)
open Moulin.Proof.Box (Ora X)
variable {G : Box.Setup} {γ σ Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {O : Table} {r : ℕ} {j : Box.Party G} {y : Item G}

theorem aside_of {x : Call G} (h : Outer x) (n : ∀ r j y, x ≠ .net r j y) : Aside x := by
  cases x <;> first | trivial | exact (n _ _ _ rfl).elim
theorem gate_begun {ok : (x : Q) → R x → Prop} {h : (x : Call G) → σ → Prog Q R (x.Reply × σ)} {get : σ → Box.State G} {s : σ}
    (h1 : ∀ N, Lands ok (fun o => Begun (G.on N.ρ) True N.rid (madeOn N) o.1 (get s) (get o.2)) (h (.keygen N) s))
    (h2 : ∀ P key nb x rid, Lands ok (fun o => Begun P False rid (batchOn P (G.cls key.home).row nb x) o.1 (get s) (get o.2))
      (h (.batch P key nb x) s))
    (h3 : ∀ P key N, Lands ok (fun o => Begun P True N.rid (handOn P N) o.1 (get s) (get o.2)) (h (.reshare P key N) s)) (rid a u out) :
    Lands ok (fun o => Begun a.t.old a.t.to.isSome rid (first a u out) o.1 (get s) (get o.2))
      ((Join.translate (.gate rid a u out)).serve h s) := by
  have e : first a u out = fun j => first a u out j := rfl
  rw [e]
  simp only [Join.translate, first, Task.old, Task.to]
  cases a.t.kind <;> dsimp only <;> (try split_ifs) <;> (try exact rests_refl _) <;> rw [Whole.CheckLayer.serve_call]
  · simp only [Option.isSome_some]; exact h1 (named a u _ rid _)
  · next e => subst e; simp only [Option.isSome_none, Bool.false_eq_true]; exact h2 _ _ _ _ rid
  · simp only [Option.isSome_some]; exact h3 _ _ (named a u _ rid _)

theorem pad_reply {x : Call G} {o} (z : Whole.PadLayer.State G) :
    Yields (fun y : (Option Msg × Option Long) × Whole.PadLayer.State G => y.1.1.isSome = o.1.isSome ∧ y.2.w.1 = o.2.1) (z.stepped x o) := by
  unfold State.stepped
  cases e : trip x o.1 o.2.1 with
  | none => exact ⟨rfl, rfl⟩
  | some _ =>
    refine fun _ => ⟨?_, rfl⟩
    cases c : o.1 with
    | none => simp [trip, c] at e
    | some _ => rfl
theorem tracks_padded : Tracks O (Whole.CheckLayer.padded (G := G)) (tabled O) := by
  refine ⟨fun x z => ?_, fun _ _ _ _ => rfl⟩
  rcases x with ⟨x, h⟩ | ⟨ρ, v⟩ | ⟨rid, a, u, out⟩
  · cases x with
    | net r j y =>
      exact Lands.bind (P := fun o => Netted O r j y o.1 z.w.1 o.2.1) (.map (up_net z.w.1)) fun o e =>
        lands_of ((pad_reply z).mono fun b q => went_net (by rw [show Whole.CheckLayer.padded.get b.2 = o.2.1 from q.2]; exact e) q.1)
    | unpad c => exact rests_refl _
    | turn c y =>
      exact lands_of (Yields.bind (P := fun o => Rests (fun _ => False) z.w.1 o.2.1) (.map (up_aside (.turn c y) trivial z.w.1))
        fun o e => pad_state z (P := Rests (fun _ => False) z.w.1) e)
    | toss | keygen | batch | reshare => exact h.elim
    | _ => exact lands_of (.map (.map (up_aside _ (by trivial) z.w.1)))
  · exact lands_of (.map (.ite (fun _ => fun _ => rests_refl _) fun _ => rests_refl _))
  · have q := gate_begun (get := id) (s := synced z.w) up_make (fun P key nb x => up_batch (O := O) P key nb x id) up_hand rid a u out
    exact Lands.bind (P := fun o => Begun a.t.old a.t.to.isSome rid (first a u out) o.1 z.w.1 o.2.1)
      (.map (q.mono fun | (none, _), e => e | (some _, _), e => e))
      fun | (none, _), e => e | (some _, _), e => fun _ _ => e

def signed (O : Table) : (x : Box.Call) → x.Reply → Prop | .ora z, b => b = O z | _, _ => True
theorem sim_aside (x : Call G) (m : Sim G) (hx : Aside x) : Yields (fun o => Rests (fun _ => False) m.s o.2.s) (Sim.answer x m) := by
  have play (x : Call G) (hx : Aside x) {m' : Sim G} (h : Rests (fun _ => False) m.s m'.s) :
      Yields (fun o => Rests (fun _ => False) m.s o.2.s) (m'.play x) := .play ((up_aside x hx m'.s).mono fun _ e => h.trans e)
  cases x with
  | keygen | batch | reshare | net => exact hx.elim
  | turn c y =>
    unfold Sim.answer Sim.judged
    dsimp only
    split
    exacts [.map (.all fun _ => rests_of rfl rfl), play _ hx (rests_refl _)]
  | unpad c =>
    unfold Sim.answer Sim.judged
    dsimp only
    split
    · refine .ite (fun _ => Yields.bind (P := fun m' => Rests (fun _ => False) m.s m'.s) ?_ fun m' e => play _ hx e) fun _ => rests_refl _
      unfold Sim.aim
      dsimp only
      split
      exacts [.map (.all fun _ => rests_of rfl rfl), .map (.all fun _ => rests_of rfl rfl), .map (.all fun _ => rests_of rfl rfl),
        rests_refl _]
    · exact play _ hx (rests_refl _)
  | _ => exact play _ hx (rests_refl _)
theorem sim_net (m : Sim G) : Lands (signed O) (fun o => Netted O r j y o.1 m.s o.2.s) (Sim.answer (.net r j y) m) := by
  refine Lands.bind (P := fun m' => Rests (fun _ => False) m.s m'.s) (lands_of ?_) fun m' e =>
    .map (((up_net m'.s).mono fun o q => ?_).via fun _ _ h => h)
  · unfold Sim.before
    cases hu : m.s.runs[r]? with
    | none => exact rests_refl _
    | some u =>
      refine .ite (fun l => ?_) fun _ => rests_refl _
      split
      · exact rests_refl _
      · exact rests_refl _
      · refine .ite (fun _ => rests_refl _) fun _ => .map (.all fun _ => ⟨rfl, fun r' j' _ c _ => ?_⟩)
        have b (a) : Shape m.s (m.s.put r j a) r j a := ⟨rfl, rfl, rfl, rfl, rfl⟩
        exact congrArg PartyRun.stage ((b _).other fun e => by cases e; exact c u hu l)
      · exact rests_refl _
  · unfold Netted at q ⊢
    split_ifs at q ⊢
    exacts [e.took q, e.trans q]
theorem sim_make (m : Sim G) (N : Named G) :
    Yields (fun o => Begun (G.on N.ρ) True N.rid (madeOn N) o.1 m.s o.2.s) (Sim.answer (.keygen N) m) := by
  show Yields _ (m.make N)
  unfold Sim.make; split
  · next h o e =>
    obtain ⟨l, e⟩ := of_make e
    refine .any fun _ => .any fun _ => .any fun _ => .any fun _ => .any fun _ =>
      began_start (f := fun _ => ⟨0, fun _ => none, 0⟩) rfl rfl (fun _ => rfl) fun j n => ?_
    simp only [madeOn, e, if_neg (show j ≠ h from fun c => n (c ▸ l))]
    split_ifs
    exacts [fun _ => rfl, fun b => (idle_calm b).elim]
  · exact rests_refl m.s
theorem sim_batch (m : Sim G) (P key nb x rid) :
    Yields (fun o => Begun P False rid (batchOn P (G.cls key.home).row nb x) o.1 m.s o.2.s) (Sim.answer (.batch P key nb x) m) := by
  show Yields _ (m.batch P key nb x)
  unfold Sim.batch; split
  · next h o e =>
    obtain ⟨l, e⟩ := of_batch e
    refine .any fun _ => .any fun _ => .any fun _ => .any fun _ => .any fun _ =>
      began_start (f := fun _ => ⟨0, fun _ => none, 0⟩) rfl rfl False.elim fun j n => ?_
    simp only [batchOn, e, if_neg (show j ≠ h from fun c => n (c ▸ l))]
    split_ifs
    exacts [fun _ => rfl, fun b => (idle_calm b).elim]
  · exact rests_refl m.s
theorem sim_hand (m : Sim G) (P key) (N : Named G) :
    Yields (fun o => Begun P True N.rid (handOn P N) o.1 m.s o.2.s) (Sim.answer (.reshare P key N) m) := by
  show Yields _ (m.reshare P key N)
  unfold Sim.reshare; split
  · next h o e =>
    obtain ⟨l, e⟩ := of_hand e
    refine .any fun _ => .any fun _ => .any fun _ =>
      began_start (f := fun _ => ⟨0, fun _ => none, 0⟩) rfl rfl (fun _ => rfl) fun j n => ?_
    simp only [handOn, e, if_neg (show j ≠ h from fun c => n (c ▸ l))]
    split_ifs
    exacts [fun _ => rfl, fun b => (b.elim (· rfl) id).elim, fun b => (idle_calm b).elim]
  · exact rests_refl m.s
def Beside : Join.Ask G ⊕ Empty → Prop | .inl (.up x) => Aside x.1 | .inl (.gate ..) => False | _ => True
theorem only_unpads (L : Box.Seen G) (l : List ℕ) : Only Beside (unpads L l) := by
  induction l with
  | nil => trivial
  | cons c l ih => exact ⟨trivial, fun _ => ih.bind fun _ => trivial⟩
theorem only_cover (x : Call G) (m k) : Only Beside (Whole.PadLayer.cover x m k) ∧ Yields (·.1.1.isSome = m.isSome) (Whole.PadLayer.cover x m k) := by
  have mask (y j r L l) : Only Beside (Whole.PadLayer.mask y j r L l k) := by
    unfold Whole.PadLayer.mask
    refine Only.bind (f := fun _ => .ret _) ?_ fun _ => trivial
    split_ifs
    exacts [(only_unpads _ _).bind fun _ => trivial, fun _ => trivial]
  refine ⟨Only.bind ⟨trivial, fun _ => trivial⟩ fun v => ?_, .any fun v => ?_⟩ <;> split
  · split_ifs
    exacts [mask .., mask .., trivial]
  · trivial
  · next e =>
    have : m.isSome := by cases m <;> simp_all
    split_ifs
    exacts [.map (.all fun _ => this.symm), .map (.all fun _ => this.symm), rfl]
  · rfl
theorem side_rests {p : Whole.PadLayer.Below G γ} (hp : Only Beside p) (m : Sim G) :
    Yields (fun o => Rests (fun _ => False) m.s o.2.s) (p.serve simSide m) :=
  Only.serve (Rel := fun m m' : Sim G => Rests (fun _ => False) m.s m'.s) (fun _ => rests_refl _) (fun _ _ _ => Rests.trans) (h := simSide)
    (fun | .inl y, m, e => Only.serve (Rel := fun m m' : Sim G => Rests (fun _ => False) m.s m'.s) (fun _ => rests_refl _)
            (fun _ _ _ => Rests.trans) sim_aside (by
              rcases y with ⟨y, h⟩ | _ | _
              exacts [⟨e, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩, e.elim]) m) hp m
theorem yields_served {P : γ → Prop} {p : Prog Q R γ} (hp : Yields P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Yields (fun o => P o.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw q k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact .any fun o => ih o.1 (hp _) o.2
theorem tracks_simulated : Tracks O (simulated (G := G)) (signed O) := by
  refine ⟨fun x z => ?_, fun w r j e => if_neg fun ⟨u, hu, l, _⟩ => e u hu l⟩
  rcases x with ⟨x, h⟩ | ⟨ρ, v⟩ | ⟨rid, a, u, out⟩
  · by_cases n : ∃ r j y, x = .net r j y
    · obtain ⟨r, j, y, rfl⟩ := n
      refine .map (Lands.bind (p := (Join.translate (net r j y)).serve Sim.answer z.2)
        (P := fun o => Netted O r j y o.1 z.2.s o.2.s) (by rw [Join.translate, Whole.CheckLayer.serve_call]; exact sim_net z.2) fun o e => ?_)
      have c := only_cover (.net r j y) o.1 z.1
      refine lands_of ((Whole.CheckKeys.yields_both (side_rests c.1 o.2) (yields_served c.2 simSide o.2)).mono fun b q => went_net ?_ q.2)
      unfold Netted at e ⊢
      split_ifs at e ⊢
      exacts [e.rests q.1, e.trans q.1]
    · have c : Only Beside (Whole.PadLayer.host (.up ⟨x, h⟩) z.1) := by
        have := aside_of h fun r j y e => n ⟨r, j, y, e⟩
        cases x with
        | unpad c => trivial
        | turn c y => exact ⟨trivial, fun _ => (only_cover _ _ _).1⟩
        | toss | keygen | batch | reshare => exact h.elim
        | net => exact this.elim
        | _ => exact ⟨trivial, fun _ => trivial⟩
      refine .map (lands_of ((side_rests c z.2).mono fun o q => ?_))
      cases x <;> first | exact q | exact (n ⟨_, _, _, rfl⟩).elim
  · exact .map (lands_of ((side_rests (p := Whole.PadLayer.host (.coin ρ v) z.1) ⟨trivial, fun _ => trivial⟩ z.2).mono fun o q => q))
  · exact .map (Lands.bind (gate_begun (get := Sim.s) (fun N => lands_of (sim_make z.2 N))
      (fun P key nb x rid => lands_of (sim_batch z.2 P key nb x rid)) (fun P key N => lands_of (sim_hand z.2 P key N)) rid a u out)
      fun | (none, _), e => e | (some _, _), e => fun _ _ => e)
end Moulin.Proof.Half
