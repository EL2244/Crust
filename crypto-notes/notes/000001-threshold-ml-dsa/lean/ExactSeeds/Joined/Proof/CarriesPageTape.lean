import ExactSeeds.Joined.Proof.SignsPage
import ExactSeeds.Joined.Proof.CarriesDefs
/-! # Batches leave the table of the oracle of runs as it is -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry.Paging
open Classical Finset Function Common Setup
open Shares (Engine)
open SeedEngine.Setting (User Hash Adv Both Call user adversary put front)
open Prep (preparing mends draws opens mix about)
open Prep.Design (program)
open LowerBounds.Exact (law)
open Guess (leaves_pure leaves_any leaves_map leaves_mono leaves_all leaves_seq leaves_via middle)
open Page (Lasts Same Under Mild Soft Bounds ask_same ask_name ask_go went mem_under adversary_req note_gives handed mean_opens)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {cap : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams}
/-- The calls of the second batch other than starts. -/
def Other {J : Setup Γ G} : J.Calls → Prop
  | .inl (.inl _) | .inr (.closeAttempt ..) | .inr (.draw _) | .inr (.join ..) | .inr (.round ..) | .inr (.verdict ..) => True
  | _ => False
/-- The asks that start no run and answer no round of a run. -/
def Quiet : ((World.plain H E).Q ⊕ G.Hash) ⊕ G.Ask (rule J h) → Prop
  | .inr (.fix ..) | .inr (.offer _) | .inr (.go _) | .inr (.verdict ..) | .inr (.plain _) => True
  | _ => False
theorem only_memory {ρ : Rule} {Q : Type} {R : Q → Type} {ok : Q → Prop} (x) (st) :
    Only ok (Engine.memory (G := G) (R := R) ρ C cap (fun y => pure (H y)) a s x st) := by
  have e := Shares.Proof.Hop.via_memory (G := G) (R := fun _ : Empty => Unit) (R' := R) (·.elim) C cap (fun y => pure (H y)) a s x st
  exact (congrArg (Only ok) e).mp ((Only.all (ok := fun _ => True) (fun _ => trivial) _).via fun c _ => c.elim)
theorem quiet_tape {c} (q : Quiet (J := J) (h := h) (H := H) (E := E) c) (u : Under J h) :
    ∀ r ∈ (below J h H E C cap a s hid c u).support, r.2.2.1 = u.2.1 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := mem_under hr
  refine Only.inv (ok := fun _ => False) (Inv := fun t : Tape G × Unit => t.1 = u.2.1) ?_ (fun _ _ f => f.elim) rfl y hy
  obtain ⟨⟨m, st⟩, T⟩ := u
  have key (x) : Only (fun _ => False) ((Engine.parties (rule J h) C cap (fun x => ((World.plain H E).hash x).via fun y =>
      call (R := Common.Two (World.plain H E).R (Engine.Hash.Ans (G := G))) (Sum.inl y)) a s hid).rules x st) :=
    only_memory (H := H) x st
  rcases c with c | c
  · exact q.elim
  cases c with
  | fix => simp only [Engine.front]; split <;> trivial
  | offer => simp only [Engine.front]; split; exacts [trivial, fun _ => trivial]
  | go =>
    simp only [Engine.front]
    split
    · refine Only.bind (by exact key _) fun _ => ?_
      split <;> trivial
    · trivial
  | verdict i b pass pts =>
    simp only [Engine.front]
    refine Only.bind (by exact key _) fun _ => ?_
    split <;> trivial
  | plain x => cases x <;> first | trivial | (simp only [Engine.front]; exact Only.map _ (by exact key _))
  | _ => exact q.elim
variable (k : Clerk J h a.2)
theorem quiet_engine (c) : Only (Quiet (H := H) (E := E)) (k.engine (.plain H E) c) := by
  have offer (y) : Only (Quiet (H := H) (E := E)) ((k.back (.plain H E)).offer y) :=
    (Only.call (by exact trivial)).bind fun _ => by split; exacts [.pure _, .sample _]
  have run {α : Type} (ends) (p : Prog (J a.2).E.Hash (Hash.Ans (J a.2).E) α) (d) :
      Only (Quiet (H := H) (E := E)) (p.serve (answers (k.back (.plain H E)) ends) d) :=
    (Only.all (ok := fun _ => True) (fun _ => trivial) p).serve (fun z d _ => by
      unfold answers
      split
      · exact .pure _
      refine .map _ ?_
      unfold fresh
      split
      · split
        exacts [(offer _).bind fun _ => (Only.sample _).bind fun _ => .pure _, (Only.sample _).map _]
      · exact (Only.sample _).map _) d
  refine .map _ (.map _ ((Only.all (ok := fun _ => True) (fun _ => trivial) _).serve (fun c d _ => ?_) _))
  obtain ⟨⟨s₀, v⟩, T, offers, gone⟩ := d
  rcases c with c | c
  · exact (run _ _ _).map _
  cases c with
  | draw rid z named gives =>
    simp only [base]
    split
    · refine .ite (Only.bind ?_ fun _ => ((Only.call (by exact trivial)).map _).bind fun _ => .pure _) (.pure _)
      generalize Option.filter _ _ = c
      cases c
      exacts [offer _, .pure _]
    · exact .pure _
  | spoil rid =>
    simp only [base]
    split
    · exact .ite (Only.bind ((Only.call (by exact trivial)).bind fun _ => by split <;> exact .pure _) fun _ => (run _ _ _).map _)
        ((run _ _ _).map _)
    · exact (run _ _ _).map _
  | _ => exact (run _ _ _).map _
theorem quiet_ends (i n B out) : Only (Quiet (H := H) (E := E)) (k.ends (.plain H E) i n B out) := by
  have fold (xs : List (Protocol.Ask Γ.N (rule J h))) (y) :
      Only (Quiet (H := H) (E := E)) (xs.foldlM (fun _ x => ask J h (.plain H E) (.plain x)) y) := by
    induction xs generalizing y with
    | nil => trivial
    | cons x xs ih => rw [List.foldlM_cons]; exact (Only.call (by exact trivial)).bind ih
  exact (Only.call (by exact trivial)).bind fun _ => (fold _ _).bind fun _ => .pure _
theorem quiet_clerk {c : (J a.2).Calls} (ok : Other c ∨ ∃ i x, c = .inr (.start i x)) :
    Only (Quiet (H := H) (E := E)) (clerk (.plain H E) c k) := by
  have wait {t : Prop} [Decidable t] {α : Type} {y : Option α} {f : α → G.Caller (rule J h) (.plain H E) ((J a.2).Answer × Clerk J h a.2)}
      (hf : ∀ B, Only (Quiet (H := H) (E := E)) (f B)) : Only (Quiet (H := H) (E := E)) (y.elim (pure (.refused, k)) f) ∧
      Only (Quiet (H := H) (E := E)) (if t then y.elim (pure (.refused, k)) f else pure (.refused, k)) := by
    cases y
    exacts [⟨trivial, .ite trivial trivial⟩, ⟨hf _, .ite (hf _) trivial⟩]
  obtain ok | ⟨i, x, rfl⟩ := ok
  swap
  · refine (wait (t := True) fun r => (quiet_engine k _).bind fun ⟨y, k'⟩ => ?_).1
    rcases y with _ | ⟨rid, macs⟩
    · trivial
    have last (l) : Only (Quiet (H := H) (E := E)) (ask J h (.plain H E) (.plain (.join i (k.names.idxOf x))) >>= fun y =>
        match y with
        | .plain .done => pure (Answer.named rid macs, { k' with
              names := l, books := update k.books i (k.books i ++ [⟨x, k.salts i, rid, r, none⟩])
              waits := update k.waits i (update (k.waits i) (k.books i).length true) })
        | _ => pure (.refused, { k with names := l })) := (Only.call (by exact trivial)).bind fun _ => by split <;> trivial
    dsimp only
    split_ifs
    exacts [last _, ((Only.call (by exact trivial)).map _).bind last]
  rcases c with (z | z) | c
  · exact quiet_engine k _
  · exact ok.elim
  cases c <;> simp only [Other] at ok <;> simp only [clerk]
  case closeAttempt => exact (wait (t := True) fun _ => (Only.call (by exact trivial)).map _).1
  case draw => exact (quiet_engine k _).bind fun ⟨y, _⟩ => by cases y <;> trivial
  case verdict => exact (wait fun B => (quiet_engine k _).bind fun ⟨_, k⟩ => (quiet_engine k _).bind fun ⟨_, k⟩ => quiet_ends k ..).2
  all_goals
    refine (wait fun B => (quiet_engine k _).bind fun ⟨y, k⟩ => ?_).2
    cases y
    exacts [quiet_ends k .., trivial, trivial]
theorem only_roundsAt {J : Setup Γ G} (x : J.Session) (b : ℕ) : ∀ (left r : ℕ) (g : J.E.Dg) (o : G.H → J.Answer),
    Only Other (x.roundsAt b left r g o)
  | 0, _, _, _ => (Only.toAll fun _ _ => trivial).map _
  | left + 1, _, _, _ => (Only.call trivial).bind fun _ => (Only.toAll fun _ _ => trivial).bind fun _ => only_roundsAt x b left ..
theorem again_tape (x : (J a.2).Session) (z rid g) (v : Right J h a) :
    ∀ r ∈ (lawWith (right J h H E C cap a s hid) (x.again z rid g) v).support, r.2.2.2.1 = v.2.2.1 := by
  have all {P : Finset G.H} {y : G.H → (J a.2).Ask} (h : ∀ j, Other (.inr (y j))) :
      Only (fun c => Other c ∨ ∃ i x, c = .inr (.start i x)) (toAll P y) := .toAll fun j _ => .inl (h j)
  refine Only.inv (ok := fun c => Other c ∨ ∃ i x, c = .inr (.start i x)) (Inv := fun u : Right J h a => u.2.2.1 = v.2.2.1)
    ((all fun _ => by exact trivial).bind fun _ => .map _ ((all fun _ => by exact trivial).bind fun _ => (Only.call (.inl trivial)).bind fun _ =>
      (Only.toAll fun _ _ => .inr ⟨_, _, rfl⟩).bind fun _ => (all fun _ => by exact trivial).bind fun _ =>
        ((only_roundsAt ..).mono fun _ => .inl).map _)) (fun c u ok e r hr => ?_) rfl
  obtain ⟨y, hy, rfl⟩ := mem_under hr
  exact (quiet_clerk u.1 ok).inv (Inv := fun t : Under J h => t.2.1 = v.2.2.1)
    (fun c t q e r hr => (quiet_tape q t r hr).trans e) e y hy
end ExactSeeds.Joined.Proof.Carry.Paging
