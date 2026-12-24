import MoulinMajority.Proof.Reduction.All
import MoulinHelped.Proof.Top
open Common.Hop Shared.Games.Lifted Moulin.Proof.Box MoulinMajority.IdealSigner MoulinMajority.Reduction
noncomputable section
namespace MoulinHelped
open Classical Shared.Games Moulin.Proof Common
open Common.Hop (Tools Lasts tools lasts)
variable {G : Setup} {α : Type}

def rowsAnswer (_ : Unit) : (x : Move G) → Prog (MoulinMajority.IdealSigner.Call ⊕ Empty) (Two MoulinMajority.IdealSigner.Call.Reply Nothing) x.Reply
  | .online (.ora z) => call (Sum.inl (MoulinMajority.IdealSigner.Call.ora z))
  | .online .look => pure ([], [], [])
  | .online (.peek ..) => pure .other
  | .look => pure ([], 0)
  | .online (.next ..) | .online (.sign ..) | .online (.fastSign ..) | .online (.fastNext ..) | .start .. | .reply .. | .abort _ => pure .quiet

theorem reads_rows : (simulator G).Reads Move.isOra MoulinMajority.IdealSigner.Call.isOra (fun _ => ()) rowsAnswer id := by
  refine ⟨fun s x h => ?_, fun t x k h => ?_⟩
  · rcases x with _ | _ | _ | _ | (z | _ | _ | _ | _ | _) <;> first | rfl | cases h
  · rcases x with _ | _ | _ | _ | (z | _ | _ | _ | _ | _) <;> first | exact weigh_below rfl le_rfl | cases h

theorem leads_sim (profiles : Profiles) (G : Setup) (j adds) :
    ShapedAbove (simulator G) Move.isOra MoulinMajority.IdealSigner.Call.isOra (fun _ => ()) (fun _ => True) id 1024 32 j adds := by
  obtain ⟨-, Inv, a, b⟩ := profiles G
  refine ⟨_, Inv, reads_rows, a, b, fun _ _ => trivial, fun _ => ⟨fun _ _ code => ⟨fun z => z.elim, fun _ z => z.elim,
    fun t x hx => ?_⟩, fun y hy => ?_⟩⟩
  · cases x with
    | online a =>
      cases a with
      | ora z => exact .inl ⟨.ora z, id, rfl, rfl, fun _ => rfl⟩
      | _ => cases hx
    | _ => cases hx
  · cases y with
    | ora z => exact ⟨.online (.ora z), rfl, rfl⟩
    | _ => cases hy

theorem leaves_serve_fst {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop}
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ) (hp : Leaves P p) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw q k ih => exact fun b => ih b s (hp b)
  | ask x k ih => exact leaves_any' _ fun r => ih r.1 r.2 (hp r.1)

theorem leaves_via' {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} {P : β → Prop} (e : (x : Q) → Prog Q' R' (R x))
    (p : Prog Q R β) (hp : Leaves P p) : Leaves P (p.via e) := by
  induction p with
  | ret a => exact hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact leaves_any' _ fun r => ih r (hp r)

theorem last_silent (o : Win) (s : State G) (ho : ¬ o matches Win.forged ..) :
    Leaves (fun r : Box.Output => r.forgery = none) (Sim.last o s) := by
  cases o with
  | forged => exact (ho rfl).elim
  | key no k => exact rfl
  | shareModP no x => exact rfl
  | shareModQ no x =>
    simp only [Sim.last]
    cases s.stored[no]? with
    | none => exact rfl
    | some y => exact leaves_any' _ fun _ => rfl

theorem sim_silent (A : Adversary G Win) (hA : ∀ i, Leaves (fun o => ¬ o matches Win.forged ..) (A i)) (i : Unit) :
    Leaves (fun r : Box.Output => r.forgery = none) ((simulator G).run A i) := by
  unfold Layer.run aside
  refine leaves_bind' (leaves_serve_fst _ _ _ ?_) fun r hr => hr
  refine leaves_any' _ fun y => leaves_bind' (leaves_serve_fst _ (A y.1) y.2 (hA y.1)) fun r hr => ?_
  exact leaves_via' _ _ (last_silent r.1 r.2.2 hr)

theorem rows_of (profiles : Profiles) : SolverCalls := fun G κ => by
  refine ⟨?_, ?_, fun A hA => reduction.2.2.1 G.caps κ _ (sim_silent A hA)⟩
  · refine (Chain.widen (c' := fun _ => 2) ((Shaped.comp'' tools lasts (j := 2) (by omega) (leads_sim profiles G 2 True)
      (.comp'' tools lasts (by omega) (leads_one True _ κ) (.comp'' tools lasts (by omega)
        (leads_core le_rfl True _) (made_key le_rfl True lasts _)))).mono
        (le_of_eq rfl) fun _ d => d.2.2.2) fun _ => by simp).solver''' tools lasts (fun A => ?_) rfl (fun _ => le_rfl)
        fun _ y => y.elim
    simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _]
  · refine (Chain.widen (c' := (max · 2)) ((Shaped.comp'' tools lasts (j := 2) (by omega) (leads_sim profiles G 2 True)
      (.comp'' tools lasts (by omega) (leads_one True _ κ) (.comp'' tools lasts (by omega)
        (leads_core le_rfl True _) (made_sis le_rfl True lasts _)))).mono
        (le_of_eq rfl) fun _ d => d.2.2.2) fun _ => by simp only [id]; omega).solver''' tools lasts (fun A => ?_) rfl
        (fun _ => le_rfl) fun _ _ => rfl
    simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _]
end MoulinHelped
