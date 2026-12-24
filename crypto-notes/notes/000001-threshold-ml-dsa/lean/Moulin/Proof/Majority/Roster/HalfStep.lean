import Moulin.Proof.Majority.Roster.HalfBase
import MoulinUnaided.Proof.Box.FrameRedraw
import MoulinUnaided.Proof.Box.NatRuns
open MoulinUnaided.Box MoulinUnaided.Whole.CheckLayer
noncomputable section
namespace Moulin.Proof.Half
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.CheckLayer (more Waits Shape)
open MoulinUnaided.Whole.CheckKeys (Busy idle_calm)
open Common.Hop (eval)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α T : Type} {O : Table} {s s' s'' : State G} {r : ℕ} {j : Party G} {y : Item G} {but : ℕ × Party G → Prop}

def tabled (O : Table) (z : Ora) (b : z.Ans) : Prop := b = O z
theorem rests_of (h1 : s'.runs = s.runs) (h2 : s'.place = s.place) : Rests but s s' := ⟨h1, fun _ _ _ _ _ => by rw [h2]⟩
theorem rests_refl (s : State G) : Rests (fun _ => False) s s := rests_of rfl rfl
theorem Rests.other (h : Rests but s s') (e : Other s r j) : Other s' r j := fun v hv => e v (h.1 ▸ hv)
theorem Rests.trans (h : Rests but s s') (h' : Rests but s' s'') : Rests but s s'' :=
  ⟨h'.1.trans h.1, fun r j b e n => by
    have := h'.2 r j b (h.other e) n
    rw [this] at n ⊢; exact h.2 r j b e n⟩
theorem Rests.wider (h : Rests (fun _ => False) s s') : Rests but s s' := ⟨h.1, fun r j _ => h.2 r j id⟩
theorem Rests.took (h : Rests (fun _ => False) s s') (h' : Took O r j y s' s'') : Took O r j y s s'' :=
  ⟨h.wider.trans h'.1, fun v hv l n => by
    obtain ⟨b, e⟩ := h'.2 v (h.1 ▸ hv) l n
    have := h.2 r j id (fun v' hv' => by cases hv.symm.trans hv'; exact l) b
    rw [this] at b e; exact ⟨b, e⟩⟩
theorem Took.rests (h : Took O r j y s s') (h' : Rests (fun _ => False) s' s'') : Took O r j y s s'' :=
  ⟨h.1.trans h'.wider, fun v hv l n => by
    have := h'.2 r j id (h.1.other fun v' hv' => by cases hv.symm.trans hv'; exact l) n
    rw [this] at n ⊢; exact h.2 v hv l n⟩
def Netted (O : Table) (r : ℕ) (j : Party G) (y : Item G) (m : Option Msg) (s s' : State G) : Prop :=
  if m.isSome then Took O r j y s s' else Rests (fun _ => False) s s'
theorem went_net {m : Option Msg × Option MoulinUnaided.Whole.PadLayer.Long} {m'} (h : Netted O r j y m' s s') (e : m.1.isSome = m'.isSome) :
    Went O (MoulinUnaided.Whole.CheckLayer.net r j y) m s s' := by
  rw [Netted, ← e] at h
  rcases m with ⟨_ | _, _⟩
  exacts [(if_neg nofun).mp h, (if_pos rfl).mp h]

theorem took_of {u a st} (hu : s.runs[r]? = some u) (e : (s.place r j).stage = st) (h : Shape s s' r j a)
    (q : Busy a.stage → Busy st ∧ plain a.stage = Hop.eval O (next u.sid y (plain st))) : Took O r j y s s' :=
  ⟨⟨h.runs, fun _ _ c _ _ => by rw [h.other c]⟩, fun v hv _ n => by
    cases hu.symm.trans hv
    rw [h.self] at n ⊢; exact e ▸ q n⟩
theorem took_idle {u a} (hu : s.runs[r]? = some u) (h : Shape s s' r j a) (n : ¬ Busy a.stage := by exact fun b => b.elim (· rfl) id) :
    Took O r j y s s' := took_of hu rfl h fun b => (n b).elim
theorem step_took {u} (hu : s.runs[r]? = some u) :
    Lands (tabled O) (fun o => ∀ z ∈ o, Took O r j y s z.2) (s.step r j u y) := by
  unfold State.step
  dsimp only
  split
  · next e => exact on_some (took_of hu e ⟨rfl, rfl, rfl, rfl, rfl⟩ fun _ => ⟨.inl nofun, rfl⟩)
  · next e => exact on_some (took_of hu e ⟨rfl, rfl, rfl, rfl, rfl⟩ fun _ => ⟨.inl nofun, rfl⟩)
  · next e => exact on_some (took_of hu e ⟨rfl, rfl, rfl, rfl, rfl⟩ fun _ => ⟨.inl nofun, rfl⟩)
  · next k e =>
    exact on_some (took_of hu e ⟨rfl, rfl, rfl, rfl, rfl⟩ fun _ => ⟨.inl (by simp [more]), by cases k <;> rfl⟩)
  · next e =>
    refine lands_of (.pure ?_)
    split_ifs
    exacts [on_some (took_of hu e ⟨rfl, rfl, rfl, rfl, rfl⟩ fun _ => ⟨.inr trivial, rfl⟩), nofun]
  · next l yq y c k e =>
    split_ifs
    swap
    · exact nofun
    cases k with
    | rho => rintro _ rfl _ rfl; exact on_some (took_of hu e ⟨rfl, rfl, rfl, rfl, rfl⟩ fun _ => ⟨.inl nofun, rfl⟩)
    | weights => rintro _ rfl; exact on_some (took_of hu e ⟨rfl, rfl, rfl, rfl, rfl⟩ fun _ => ⟨.inl nofun, rfl⟩)
    | serve => exact on_some (took_idle hu ⟨rfl, rfl, rfl, rfl, rfl⟩)
    | tee | tie =>
      refine lands_of (.pure ?_)
      split_ifs
      exacts [on_some (took_idle hu ⟨rfl, rfl, rfl, rfl, rfl⟩), nofun]
  · refine lands_of (.pure ?_)
    split_ifs
    exacts [on_some (took_idle hu ⟨rfl, rfl, rfl, rfl, rfl⟩), nofun]
  · exact lands_of (.ite (fun _ => .any fun _ => .pure (on_some (took_idle hu ⟨rfl, rfl, rfl, rfl, rfl⟩))) fun _ => nofun)
  · next e => exact on_some (took_of hu e ⟨rfl, rfl, rfl, rfl, rfl⟩ fun _ => ⟨.inl nofun, rfl⟩)
  · exact nofun
theorem up_net (s : State G) : Lands (tabled O) (fun o => Netted O r j y o.1 s o.2) (MoulinUnaided.Box.answer (.net r j y) s) := by
  refine Lands.map ?_
  cases e : s.runs[r]? with
  | none => exact rests_refl s
  | some u => exact (step_took e).mono fun | none, _ => rests_refl s | some z, p => p z rfl
def Aside : Call G → Prop | .keygen _ | .batch .. | .reshare .. | .net .. => False | _ => True
theorem up_aside (x : Call G) (hx : Aside x) (s : State G) : Yields (fun o => Rests (fun _ => False) s o.2) (MoulinUnaided.Box.answer x s) := by
  have wave {c f} (h : ∀ u b, Yields (fun o => ∀ z ∈ o, Rests (fun _ => False) s z.2) (f u b)) :
      Yields (fun o => Rests (fun _ => False) s o.2) (s.inRequest c f) := by
    unfold State.inRequest
    cases s.requests[c]?
    exacts [rests_refl s, yields_inRun (rests_refl s) fun u _ => h u _]
  have left {s' r j a} (h : Shape s s' r j a) (n : ¬ Busy a.stage) : Rests (fun _ => False) s s' :=
    ⟨h.runs, fun r' j' _ _ b => if e : (r', j') = (r, j) then by cases e; rw [h.self] at b; exact (n b).elim else by rw [h.other e]⟩
  cases x with
  | ora z => exact .map (.all fun _ => rests_refl s)
  | look => exact rests_refl s
  | toss ρ v => exact .ite (fun _ => .map (.all fun _ => rests_of rfl rfl)) fun _ => rests_refl s
  | relay r j L =>
    refine yields_inRun (rests_refl s) fun u _ => ?_
    unfold State.follow
    split
    · exact .ite (fun _ => .any fun _ => .pure (on_some (left ⟨rfl, rfl, rfl, rfl, rfl⟩ fun b => b.elim (· rfl) id))) fun _ => nofun
    · refine .pure ?_
      split_ifs
      exacts [on_some (left ⟨rfl, rfl, rfl, rfl, rfl⟩ fun b => b.elim (· rfl) id), nofun]
    · exact nofun
  | turn c y =>
    refine wave fun u b => ?_
    unfold State.turn
    dsimp only
    split
    · refine .any fun _ => .pure ?_
      split_ifs <;> rintro _ ⟨⟩ <;> exact rests_of rfl rfl
    all_goals refine .pure ?_; rintro _ ⟨⟩
    all_goals exact rests_of rfl rfl
  | unpad c =>
    refine wave fun u b => .pure ?_
    unfold State.unpad
    split <;> (try split_ifs) <;> rintro _ ⟨⟩ <;> exact rests_of rfl rfl
  | _ => exact hx.elim

def Begun (P : Finset (Party G)) (tied : Prop) (rid : Dig) (st : Party G → Stage G) : Option T → State G → State G → Prop
  | some _ => Began P tied rid st | none => Rests fun _ => False
theorem began_start {u f st st' P} {tied : Prop} {rid} (h1 : s'.runs = s.runs) (h2 : s'.place = s.place) (e : tied → u.sid = rid)
    (hs : ∀ j, lead P ≠ some j → Busy (st j) → plain (st j) = st' j) : Began P tied rid st' s (s'.start u f st).2 := by
  refine ⟨u, by simp only [State.start, h1], e, fun r c => by simp only [State.start, h1, h2, update_of_ne c], fun j l => ?_⟩
  simp only [State.start, h1, update_self]
  split_ifs
  exacts [fun b => (idle_calm b).elim, hs j l]
theorem redraw_blind {x : Script G} {h test} {c : Program (Sh G) α} {b : α → α} (hb : Program.Image (blind h) b c c) {o}
    (ho : x.out c = some o) : ∀ o' ∈ ((x.redraw h test).map fun x' => (x'.out c).getD o).support, b o' = b o := by
  intro o' m
  rw [PMF.mem_support_map_iff] at m
  obtain ⟨x', m, rfl⟩ := m
  rw [Script.redraw, PMF.mem_support_map_iff] at m
  obtain ⟨τ, -, rfl⟩ := m
  obtain ⟨o', e, e'⟩ := Near.out (x := x) (x' := ⟨update x.tape (some h) τ, x.view⟩) ⟨rfl, fun o ho => update_of_ne ho _ _⟩ hb ho
  rw [e]; exact e'
def madeOn (N : Named G) (j : Party G) : Stage G := (N.x.out (keygen G N.ρ N.g)).elim .idle fun o =>
  .made (o.move.map (share (G.on N.ρ) j)) (o.tee.map (share (G.on N.ρ) j))
def batchOn (P : Finset (Party G)) (row : Row) (nb : ℕ) (x : Script G) (j : Party G) : Stage G := (x.out (MoulinUnaided.Box.batch row nb)).elim .idle fun o =>
  .entered (o.entry.map (share P j)).key ⟨0, 0, fun _ => none⟩
def handOn (P : Finset (Party G)) (N : Named G) (j : Party G) : Stage G := (N.x.out (reshare G N.ρ N.g)).elim .idle fun o =>
  .resharing (o.entry.map (share P j)).key (o.move.map (share P j))
theorem of_make {N h o} (e : s.canKeygen N = some (h, o)) : lead (G.on N.ρ) = some h ∧ N.x.out (keygen G N.ρ N.g) = some o := by
  simp only [State.canKeygen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at e
  obtain ⟨_, a, _, b, -, ⟨⟩⟩ := e; exact ⟨a, b⟩
theorem of_batch {P key nb x h o} (e : s.canBatch P key nb x = some (h, o)) :
    lead P = some h ∧ x.out (MoulinUnaided.Box.batch (G.cls key.home).row nb) = some o := by
  simp only [State.canBatch, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at e
  obtain ⟨_, a, _, b, -, ⟨⟩⟩ := e; exact ⟨a, b⟩
theorem of_hand {P key N h o} (e : s.canReshare P key N = some (h, o)) : lead P = some h ∧ N.x.out (reshare G N.ρ N.g) = some o := by
  simp only [State.canReshare, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at e
  obtain ⟨_, a, _, b, -, ⟨⟩⟩ := e; exact ⟨a, b⟩
theorem share_blinded {P : Finset (Party G)} {h j : Party G} (e : lead P = some h) (l : lead P ≠ some j) (Q : Finset (Party G)) :
    share Q j ∘ blind h = share Q j := funext (share_blind Q fun c => l (c ▸ e))
theorem up_make (N : Named G) : Lands (tabled O) (fun o => Begun (G.on N.ρ) True N.rid (madeOn N) o.1 s o.2) (MoulinUnaided.Box.answer (.keygen N) s) := by
  rw [MoulinUnaided.Box.answer]; split
  · next h o e =>
    obtain ⟨l, e⟩ := of_make e
    refine fun o' m _ _ => began_start rfl rfl (fun _ => rfl) fun j n => ?_
    have b := redraw_blind (image_making (blind_one h) N.ρ N.g) e o' m
    split_ifs
    · let F (φ : Sh G → Fp) (o : KeygenOut G (Sh G)) : Stage G := .made (o.move.map φ) (o.tee.map φ)
      have : F (share (G.on N.ρ) j ∘ blind h) o' = F (share (G.on N.ρ) j ∘ blind h) o := congrArg (F (share (G.on N.ρ) j)) b
      rw [share_blinded l n] at this
      rw [madeOn, e]
      exact fun _ => this
    · exact fun b => (idle_calm b).elim
  · exact rests_refl s
theorem up_batch (P key nb x) {tied : Prop} (n : ¬ tied) (rid) : Lands (tabled O)
    (fun o => Begun P tied rid (batchOn P (G.cls key.home).row nb x) o.1 s o.2) (MoulinUnaided.Box.answer (.batch P key nb x) s) := by
  rw [MoulinUnaided.Box.answer]; split
  · next h o e =>
    obtain ⟨l, e⟩ := of_batch e
    refine fun o' m _ _ _ _ _ _ => began_start rfl rfl (fun t => (n t).elim) fun j n => ?_
    have b := redraw_blind (image_batching (blind_one h) _ nb) e o' m
    split_ifs
    · let F (φ : Sh G → Fp) (o : Batch (Sh G)) : Stage G := .entered (o.entry.map φ).key ⟨0, 0, fun _ => none⟩
      have : F (share P j ∘ blind h) o' = F (share P j ∘ blind h) o := congrArg (F (share P j)) b
      rw [share_blinded l n] at this
      rw [batchOn, e]
      exact fun _ => this
    · exact fun b => (idle_calm b).elim
  · exact rests_refl s
theorem up_hand (P key) (N : Named G) : Lands (tabled O) (fun o => Begun P True N.rid (handOn P N) o.1 s o.2)
    (MoulinUnaided.Box.answer (.reshare P key N) s) := by
  rw [MoulinUnaided.Box.answer]; split
  · next h o e =>
    obtain ⟨l, e⟩ := of_hand e
    refine fun o' m _ _ _ _ => began_start rfl rfl (fun _ => rfl) fun j n => ?_
    have b := redraw_blind (image_handing (blind h) N.ρ N.g) e o' m
    split_ifs
    · let F (φ : Sh G → Fp) (o : ReshareOut G (Sh G)) : Stage G := .resharing (o.entry.map φ).key (o.move.map φ)
      have : F (share P j ∘ blind h) o' = F (share P j ∘ blind h) o := congrArg (F (share P j)) b
      rw [share_blinded l n] at this
      rw [handOn, e]
      exact fun _ => this
    all_goals exact fun b => (b.elim (· rfl) id).elim
  · exact rests_refl s
end Moulin.Proof.Half
