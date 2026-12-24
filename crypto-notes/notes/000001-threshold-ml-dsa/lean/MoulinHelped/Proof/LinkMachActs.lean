import MoulinHelped.Proof.LinkKeepRun
import MoulinHelped.Proof.LinkMachBase
noncomputable section
namespace MoulinHelped.Linking.Mch
open Classical Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val play lower raise)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Linking.Keep
variable {G : Setup} {α β : Type} (k : Kit G) (g : Fix')

def clean (s : HiddenStore G) : HiddenStore G := { s with disclosed := [], fixed := [] }
abbrev onCells (c : Cell) : c.Ans := g (.inr c)
theorem at_draws (s : HiddenStore G) (x h) : At (onCells g) (fun r => clean r.2 = clean s) (s.draws x h) := by
  unfold HiddenStore.draws; split
  · exact at_pure rfl
  · split_ifs
    · exact at_map (at_any fun _ => rfl)
    · exact at_map (at_any fun _ => rfl)
theorem acts (ok : k.Ok) (s : HiddenStore G) (x : SecretCall G) : At (onCells g) (fun r => Acts k g (clean s) x r.1 (clean r.2)) (plain k s x) := by
  rcases x with f | y | ⟨y, n⟩ | _ | _ | _ | (h | key) | ⟨h, ct, n, x, y⟩ | ⟨h, ct, y⟩ | ⟨n, y⟩ | ⟨n, y⟩ | ⟨n, y, τ⟩ | ⟨n, key, y⟩ |
    ⟨n, y, h⟩ | ⟨n, x⟩ | ⟨n, y, r⟩ | _ | ⟨n, l⟩ | ⟨n, x | ⟨y, h⟩⟩
  · refine at_map fun y m => ⟨rfl, ?_⟩
    rintro p rfl
    have e : s.ask (.g (label "audit") p) = call (Cell.pub (.g (label "audit") p)) := by
      rw [HiddenStore.ask, List.find?_eq_none.2 (by simp)]
    rw [e] at m
    exact heq_of_eq ((PMF.mem_support_pure_iff _ _).1 m)
  · exact at_map fun y m => ⟨rfl, congrArg (List.ofFn (n := 64)) ((PMF.mem_support_pure_iff _ _).1 m)⟩
  · exact at_pure rfl
  · exact at_pure rfl
  · exact at_map (at_map (at_any fun _ => ⟨rfl, List.length_ofFn⟩))
  · exact at_pure ⟨rfl, rfl⟩
  · show At _ _ (if _ then _ else _)
    split_ifs
    · exact at_map (at_any fun m => .inr ⟨_, ok.2.2.2 _ m, rfl, rfl⟩)
    · exact at_pure (.inl ⟨rfl, rfl⟩)
  · exact at_map (at_any fun m => .inr ⟨_, ok.2.2.2 _ m, rfl, _, rfl⟩)
  · simp only [plain, HiddenStore.answer, Acts]
    refine at_map ?_
    have e : (clean s).kems = s.kems := rfl
    rw [e]
    rcases s.kems.getD n (.inr []) with a | a
    · refine at_pure ⟨rfl, ?_⟩
      show clean (if _ then _ else _) = if ∃ c, s.dec k h ct = .inl c ∧ ((c, encode y), Sum.inl a, encode x) ∈ s.edges then _ else _
      split_ifs <;> rfl
    · exact at_bind (at_true _) fun _ _ => at_bind (at_true _) fun _ _ => at_pure ⟨rfl, _, rfl⟩
  · exact at_map (at_any fun _ => rfl)
  · simp only [plain, HiddenStore.answer, Acts]
    refine at_map ?_
    have e : (clean s).pairs = s.pairs := rfl
    rw [e]
    rcases s.pairs.getD n (.inr []) with a | a
    · exact at_pure ⟨rfl, rfl⟩
    · exact at_map (at_any fun _ => ⟨rfl, _, rfl⟩)
  · exact at_map (at_any fun _ => rfl)
  · show At _ _ (if _ then _ else _)
    split_ifs with c
    · exact at_pure ⟨rfl, fun u => by cases u⟩
    · exact at_map (at_any fun _ => ⟨rfl, fun _ c' e => by_contra fun n => c ⟨c', e, n⟩⟩)
  · exact at_map (at_any fun _ => rfl)
  · show At _ _ (Sum.elim _ _ _)
    rcases s.pairs.getD n (.inr []) with a | a
    · exact at_draws g s _ _
    · exact at_map (at_any fun _ => rfl)
  · show At _ _ (Option.elim _ _ _)
    rcases x.input with _ | y
    · exact at_pure rfl
    · show At _ _ (Sum.elim _ _ _)
      rcases s.names.getD n (.inr []) with a | a
      · exact at_draws g s _ _
      · exact at_map (at_any fun _ => rfl)
  · show At _ _ (if _ then _ else _)
    split_ifs <;> exact at_map (at_any fun _ => rfl)
  · exact at_map (at_any fun _ => rfl)
  · simp only [plain, HiddenStore.answer]
    rcases s.names.getD n (.inr []) with a | a
    · exact at_map (at_any fun _ => rfl)
    · exact at_pure rfl
  · show At _ _ (Option.elim _ _ _)
    rcases x.input with _ | y
    exacts [at_pure rfl, at_map (at_any fun _ => rfl)]
  · exact at_map (at_any fun _ => rfl)
def cl (σ : Low' G) : Low' G := (σ.1, clean σ.2.1, σ.2.2)
theorem note_clean (l : Log) (s : HiddenStore G) (x : SecretCall G) (y) : l.note k (clean s) x y = l.note k s x y := by cases x <;> rfl
theorem at_ora {p : X β} {P : β → Prop} (h : At (fun o => g (.inl o)) P p) : At g P (onOra p) := by
  unfold At onOra; rwa [fixed_via _ (fun o => g (.inl o)) g fun _ => rfl]
theorem at_cell {p : Sh β} {P : β → Prop} (h : At (onCells g) P p) : At g P (onCell p) := by
  unfold At onCell; rwa [fixed_via _ (onCells g) g fun _ => rfl]
theorem low_bare (x : StepCall G) (σ : Low' G) : At g (fun r => r.2.2 = σ.2 ∧ Moves g x σ.1 r.1 r.2.1) (low k (.inl x) σ) :=
  at_map (at_ora g fun _ m => ⟨rfl, m⟩)
theorem low_sec (ok : k.Ok) (x : SecretCall G) (σ : Low' G) : At g (fun r => r.2.1 = σ.1 ∧ Acts k g (clean σ.2.1) x r.1 (clean r.2.2.1) ∧
    r.2.2.2 = σ.2.2.note k σ.2.1 x r.1) (low k (.inr x) σ) :=
  at_map (at_cell g (at_map ((acts k g ok _ x).mono fun _ h => ⟨rfl, h, rfl⟩)))
def Inner : StepCall G ⊕ SecretCall G → Prop | .inl _ => False | .inr x => x.kept
theorem low_inner (ok : k.Ok) {p : Low G β} (u : Only Inner p) (σ : Low' G) : At g (fun r => cl r.2 = cl σ) (p.serve (low k) σ) := by
  refine at_only cl (fun x σ h => ?_) u σ
  rcases x with x | x
  · exact h.elim
  · refine (low_sec k g ok x σ).mono fun r e => ?_
    have : clean r.2.2.1 = clean σ.2.1 ∧ r.2.2.2 = σ.2.2 := by cases x <;> first | exact ⟨e.2.1, e.2.2⟩ | cases h
    unfold cl; rw [e.1, this.1, this.2]
theorem only_safely {x : SecretCall G} (h : x.kept) : Only Inner (safely x) := ⟨h, fun _ => trivial⟩
theorem only_arc (l : Link G) (o i j) : Only Inner (l.streamsFor o i j) := by
  have one (u : Use) (h : Bool) : Only Inner (if u = .online then safely (.onlinePad (l.keys o) [l.sid, l.task.part i, l.task.part j] h)
      else if o ∈ l.task.partners l.party then safely (.draws (l.runs o) (l.streamId i j u h)) else pure 0 : Low G Drawn) :=
    only_ite (only_safely rfl) (only_ite (only_safely rfl) trivial)
  exact only_bind (only_mapM fun u => only_seq (only_map _ (one u _)) (one u _)) fun _ => trivial
theorem only_pads (b) (l : Link G) : Only Inner (l.pads b) :=
  only_map _ (only_mapM fun _ => only_seq (only_map _ (only_safely rfl)) (only_safely rfl))
theorem only_signed (l : Link G) (y j) : Only Inner (l.signed y j) := only_seq (only_map _ (only_safely rfl)) (only_safely rfl)
theorem only_repad (b) (l : Link G) : Only Inner (l.repad b) :=
  only_map _ (only_mapM fun _ => only_bind (only_signed ..) fun _ => only_map _ (only_ite (only_signed ..) (only_pure _)))
theorem only_seeds (b) (l : Link G) (c d) : Only Inner (l.discloseSeeds b c d) := only_map _ (only_mapM fun _ => only_safely rfl)
theorem only_keys (b) (l : Link G) (keys) : Only Inner (l.discloseKeys b keys) := only_map _ (only_mapM fun _ => only_safely rfl)
end MoulinHelped.Linking.Mch
