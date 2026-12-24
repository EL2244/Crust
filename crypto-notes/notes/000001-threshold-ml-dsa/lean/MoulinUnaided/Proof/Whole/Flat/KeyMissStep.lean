import Moulin.Proof.Engine.EndCountCost
import MoulinUnaided.Proof.Shared.RarePart
import MoulinUnaided.Proof.Whole.Flat.KeyRareCaughtGame
open Common MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth.Watch
open Classical
open Finset hiding val
open scoped ENNReal
open MoulinUnaided.Whole.LatticeCommit (Reply piece)
open MoulinUnaided.Whole.SeedLayer (place Taking)
open MoulinUnaided.Whole.KeyStore (Store place_inj)
open MoulinUnaided.Whole.KeyStore.Chain (Sure sure_pure sure_bind sure_map sure_call sure_sample look_cons)
open MoulinUnaided.Whole.CrsLayer.Chain (seenOf seen_some head_seen)
open MoulinUnaided.Whole.CrsLayer.Fourth.Close (Full Tied sure_look sure_still)
open MoulinUnaided.Whole.Lines.Key (pattern)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α : Type} {D : Finset (Fin 256)} {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {K : Taking F α} {ρ : Moulin.Engine.Rules G}
  {k : Supply D G} {π : Moulin.Engine.Trapdoor (naming D G).N} {gate : ℕ → ℕ} {nb : ℕ} {u : Book G (Slot G)} {z : Base K × Coins G}

section
variable {Q β γ τ : Type} {R : Q → Type}
def Fine (ok : Q → Prop) (P : β → Prop) : Prog Q R β → Prop
  | .ret b => P b | .draw _ f => ∀ b, Fine ok P (f b) | .ask x f => ok x ∧ ∀ r, Fine ok P (f r)
variable {ok : Q → Prop} {P : γ → Prop}
theorem Fine.bind {p : Prog Q R β} {f : β → Prog Q R γ} (h : Fine ok (fun _ => True) p) (hf : ∀ b, Fine ok P (f b)) :
    Fine ok P (p >>= f) := by
  induction p with
  | ret b => exact hf b
  | draw q g ih => exact fun b => ih b (h b)
  | ask x g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Fine.map {p : Prog Q R β} {f : β → γ} (h : Fine ok (fun _ => True) p) (hf : ∀ b, P (f b)) : Fine ok P (f <$> p) :=
  h.bind hf
theorem Fine.call {x : Q} (h : ok x) : Fine ok (fun _ => True) (Common.call x : Prog Q R (R x)) := ⟨h, fun _ => trivial⟩
theorem Fine.all (p : Prog Q R β) : Fine (fun _ => True) (fun _ => True) p := by
  induction p with
  | ret b => trivial
  | draw q g ih => exact ih
  | ask x g ih => exact ⟨trivial, ih⟩
theorem Fine.sure {h : (x : Q) → τ → PMF (R x × τ)} {I : τ → Prop} (hI : ∀ x t, ok x → I t → ∀ r ∈ (h x t).support, I r.2)
    {p : Prog Q R γ} (e : Fine ok P p) {t} (i : I t) : Sure h p t fun b t => P b ∧ I t := by
  induction p generalizing t with
  | ret b => exact sure_pure ⟨e, i⟩
  | draw q g ih => exact sure_bind (p := sample q) (sure_sample fun b => ih b (e b) i)
  | ask x g ih => exact sure_bind (p := Common.call x) (sure_call fun r hr => ih r.1 (e.2 _) (hI x t e.1 i r hr))
end

def Stays (w w' : Moulin.Engine.World G) : Prop := ∀ (c : ℕ) (a : Moulin.Engine.Run G), w.runs[c]? = some a → a.wait = none → w'.runs[c]? = some a
theorem sure_grows {β : Type} (p : Telling F (Slot G) (Store D G) β) (h : Reached F ρ k π z.1.1.1) :
    Sure (plainH name K ρ k π) p z fun _ z' => Reached F ρ k π z'.1.1.1 ∧ Stays z.1.1.1 z'.1.1.1 :=
  ((Fine.all p).sure (I := fun z' => Reached F ρ k π z'.1.1.1 ∧ Stays z.1.1.1 z'.1.1.1)
    (fun _ _ _ i _ hr => ⟨(host_goes hr).reached i.1, fun c a ha q =>
      let ⟨_, hb, l⟩ := (host_goes hr).grows.runs c a (i.2 c a ha q); l.done q ▸ hb⟩) ⟨h, fun _ _ e _ => e⟩).mono fun _ _ e => e.2
def Shut (x : Land.Call F D) : Prop := ∀ c v, x ≠ .move (.pass c v)
theorem host_passed {x r} (hx : Shut x) (hr : r ∈ (plainH name K ρ k π x z).support) : r.2.1.1.1.passed = z.1.1.1.passed := by
  rcases x with y | ⟨j, t, s⟩ | _ | _ | _ | _ | _ | _
  · have m := (host_move hr).1
    cases y with
    | pass c v => exact absurd rfl (hx c v)
    | _ => exact Caught.passed_same (run_moves m) nofun
  · exact Caught.passed_same (run_moves (host_start hr).1) nofun
  all_goals refine congrArg Moulin.Engine.World.passed (host_still ?_ ?_ hr) <;> nofun
theorem fine_opens (c : ℕ) (u : Book G (Slot G)) : Fine (Shut (F := F) (D := D)) (fun _ => True) (CrsLayer.opens c u) := by
  refine Fine.bind (.call nofun) fun l => ?_
  split
  swap
  · exact True.intro
  dsimp only
  split
  · exact True.intro
  split
  swap
  · exact True.intro
  have last (v : List ℕ × Book G (Slot G)) (p : Prop) [Decidable p] (d' o) : Fine (Shut (F := F) (D := D)) (fun _ => True)
      ((fun _ => v) <$> if p then Common.call (Tell.last d' o) else pure () : Telling F (Slot G) (Store D G) _) := by
    refine Fine.map ?_ fun _ => trivial
    split
    exacts [.call nofun, True.intro]
  split
  · split
    · exact Fine.bind (.call nofun) fun _ => last ..
    · exact Fine.bind True.intro fun _ => last ..
  · exact Fine.bind True.intro fun _ => last ..
theorem fine_reply (μ c r held off) : Fine (Shut (F := F) (D := D)) (fun _ => True)
    (CrsLayer.layer (X := Store D G) D name gate nb μ (.move (.reply c r held off)) u) := by
  simp only [CrsLayer.layer]
  repeat' first | trivial | exact fine_opens _ _ | refine Fine.bind ?_ fun _ => ?_ | refine Fine.map ?_ fun _ => trivial | exact Fine.call nofun | split
theorem fine_other (μ) {y : Moulin.Engine.Act (upper F)} (h1 : ∀ c v, y ≠ .move (.pass c v)) (h2 : ∀ c r held off, y ≠ .move (.reply c r held off)) :
    Fine (Shut (F := F) (D := D)) (·.2.notes.sent = u.notes.sent) (CrsLayer.layer (X := Store D G) D name gate nb μ y u) := by
  rcases y with ((y | s) | ⟨j, t⟩ | c | ⟨e, d⟩ | ⟨c, v⟩ | ⟨c, r, held, off⟩ | _) | p
  case move.pass => exact absurd rfl (h1 _ _)
  case move.reply => exact absurd rfl (h2 _ _ _ _)
  case move.coin => rfl
  case move.start =>
    simp only [CrsLayer.layer]
    repeat' first | rfl | refine Fine.bind (.call nofun) fun _ => ?_ | exact fun _ => rfl | split
  all_goals exact Fine.map (.call nofun) fun _ => rfl
theorem sure_passed {β : Type} {P : β → Prop} {p : Telling F (Slot G) (Store D G) β} (e : Fine Shut P p) :
    Sure (plainH name K ρ k π) p z fun b z' => P b ∧ z'.1.1.1.passed = z.1.1.1.passed :=
  e.sure (I := fun z' => z'.1.1.1.passed = z.1.1.1.passed) (fun _ _ a i _ hr => (host_passed a hr).trans i) rfl

theorem step_pass {c v r} {b : Ground K} (h : r ∈ (step K ρ k π (.pass c v) b).support) : r.1 = none ∧ r.2.1 = b.1 ∨
    r.1.isSome ∧ r.2.1.passed = c :: b.1.passed ∧ ∃ a, b.1.runs[c]? = some a ∧ a.kept.isSome := by
  rw [step] at h
  split at h
  swap
  · cases (PMF.mem_support_pure_iff _ _).1 h; exact .inl ⟨rfl, rfl⟩
  next q =>
  obtain ⟨y, m, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  obtain ⟨⟨j, d, e⟩, hs, -⟩ := q
  obtain ⟨a, ha, -⟩ := seen_some hs
  simp only [Engine.Shared.answer_gate, Moulin.Engine.answer, ha] at m
  split_ifs at m with q
  · rw [Moulin.Engine.lawU_map] at m
    obtain ⟨⟨_ | o, s⟩, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m
    exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl, a, ha, q.2.1⟩]
  · rw [Moulin.Engine.lawU_pure, PMF.mem_support_pure_iff] at m
    subst m; exact .inl ⟨rfl, rfl⟩
theorem sure_gate (μ c v) : Sure (plainH name K ρ k π) (CrsLayer.layer (X := Store D G) D name gate nb μ (.move (.pass c v)) u) z
    fun r z' => r.2.notes.sent = u.notes.sent ∧ (r.1.1 = none ∧ z'.1.1.1 = z.1.1.1 ∨ r.1.1.isSome ∧
      z'.1.1.1.passed = c :: z.1.1.1.passed ∧ ∃ a, z.1.1.1.runs[c]? = some a ∧ a.kept.isSome) := by
  refine sure_bind (sure_look ?_)
  split
  swap
  · exact sure_pure ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  split
  swap
  · exact sure_pure ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  refine sure_bind (sure_call (x := Tell.move (.pass c _)) fun r hr => sure_pure ⟨?_, step_pass (host_move hr).1⟩)
  dsimp only
  split <;> rfl

def Shows (u : Book G (Slot G)) (c : ℕ) (o : List ℕ) (v : Book G (Slot G)) (w : Moulin.Engine.World G) : Prop :=
  o = [] ∧ v.notes.sent = u.notes.sent ∨ o ≠ [] ∧ ∃ j d e, (seenOf w)[c]? = some (j, d, some e) ∧ j ∈ e.pieces (d.under e).1 ∧
    u.notes.opened.lookup (j, e, d.under e) = none ∧ v.notes.sent = ((j, e, d.under e), o) :: u.notes.sent
theorem opening_ne (y : Moulin.Engine.Piece × Bits) : opening y ≠ [] := fun e => by
  have := congrArg List.length e
  rw [opening, List.length_append, Digits.list_length] at this
  simp at this
theorem sure_opens (c : ℕ) : Sure (plainH name K ρ k π) (CrsLayer.opens c u) z fun r z' => Shows u c r.1 r.2 z'.1.1.1 := by
  refine sure_bind (sure_look ?_)
  split
  swap
  · exact sure_pure (.inl ⟨rfl, rfl⟩)
  next j d e hs =>
  dsimp only
  split
  · exact sure_pure (.inl ⟨rfl, rfl⟩)
  next hj =>
  obtain ⟨hj, hu⟩ := not_or.1 hj
  rw [not_not] at hj
  rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hu
  split
  swap
  · exact sure_pure (.inl ⟨rfl, rfl⟩)
  have last (v : Book G (Slot G)) (y) (p : Prop) [Decidable p] (d' o) {z' : Base K × Coins G}
      (e2 : v.notes.sent = ((j, e, d.under e), opening y) :: u.notes.sent) (i : z'.1.1.1 = z.1.1.1) : Sure (plainH name K ρ k π)
      ((fun _ => (opening y, v)) <$> if p then Common.call (Tell.last d' o) else pure ()) z' fun r z => Shows u c r.1 r.2 z.1.1.1 := by
    have s {w} (q : w = z.1.1.1) : Shows u c (opening y) v w := .inr ⟨opening_ne y, j, d, e, q ▸ hs, hj, hu, e2⟩
    refine sure_map ?_
    split
    exacts [(sure_still (P := (· = z.1.1.1)) (.last ..) i).mono fun _ _ => s, sure_pure (s i)]
  split
  · split
    · exact sure_bind ((sure_still (P := (· = z.1.1.1)) (.lead _) rfl).mono fun _ _ i => last _ _ _ _ _ rfl i)
    · exact sure_bind (sure_pure (last _ _ _ _ _ rfl rfl))
  · exact sure_bind (sure_pure (last _ _ _ _ _ rfl rfl))
theorem sure_reply (μ c r held off) : Sure (plainH name K ρ k π)
    (CrsLayer.layer (X := Store D G) D name gate nb μ (.move (.reply c r held off)) u) z fun o z' => Shows u c o.1.2 o.2 z'.1.1.1 := by
  have any {β : Type} (p : Telling F (Slot G) (Store D G) β) (z) : Sure (plainH name K ρ k π) p z fun _ _ => True := fun _ _ => trivial
  have go {v : Book G (Slot G)} (e : v.notes = u.notes) (z) : Sure (plainH name K ρ k π)
      (Common.call (Tell.move (.reply c r held off)) >>= fun y : Moulin.Engine.Seen G => (fun z => ((y, z.1), z.2)) <$> CrsLayer.opens c v) z
      fun o z' => Shows u c o.1.2 o.2 z'.1.1.1 :=
    sure_bind ((any _ z).mono fun _ _ _ => sure_map ((sure_opens c).mono fun _ _ s => by rwa [Shows, e] at s))
  have drop : Sure (plainH name K ρ k π) ((fun _ => (((none : Moulin.Engine.Seen G), ([] : List ℕ)), u)) <$> Common.call (Tell.move (.audit c))) z
      fun o z' => Shows u c o.1.2 o.2 z'.1.1.1 := sure_map ((any _ z).mono fun _ _ _ => .inl ⟨rfl, rfl⟩)
  refine sure_bind (sure_look ?_)
  split
  swap
  · exact go rfl _
  next j d e hs =>
  split
  · exact drop
  split
  swap
  · exact go rfl _
  split
  swap
  · exact drop
  next e _ x hx =>
  by_cases hp : u.notes.Passes (if e = .four then x.four else x.two) j e d r
  swap
  · rw [if_neg hp]; exact drop
  rw [if_pos hp]
  split
  swap
  · exact go rfl _
  refine sure_bind ((any _ z).mono fun _ z₁ _ => sure_bind ((any _ z₁).mono fun _ z₂ _ => go ?_ z₂))
  split <;> rfl
end MoulinUnaided.Whole.CrsLayer.Fourth.Watch
