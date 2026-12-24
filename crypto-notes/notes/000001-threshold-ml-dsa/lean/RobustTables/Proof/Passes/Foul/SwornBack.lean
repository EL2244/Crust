import RobustTables.Proof.Passes.Foul.SwornCode

/-! # Each order keeps the leaves and roots of the ideal network within the record of its cheaters -/
noncomputable section
namespace RobustTables.Passes
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting)
open RobustTables.Sworn
open RobustTables.Blame
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Backing
open Owning Watching
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C}
/-- The calls of the cheaters that are no call on a leaf or a root. -/
def Shy (x : Bytes ⊕ X.Peep) : Prop := ∀ z, Leafy z → x ≠ .inr (.early z)
def shyOver : ((Bytes ⊕ X.Peep) ⊕ Y.Γ.Call p.N) ⊕ (Y.accounting C).Act → Prop | .inl (.inl z) => Shy z | _ => True
theorem still_peep (M : Set Item) : Still Shy Prod.fst (upon (moving C' Q key g) (Firm.peep M)) := fun x w r w' q h => by
  have still (e : w'.1 = w.1) : Back w'.1 w.1 := e ▸ Back.refl _
  rcases x with z | x
  · obtain ⟨_, -, e⟩ := path_map.1 h; exact still (Prod.mk.inj e).2
  by_cases e : ∃ z, x = .early z
  · obtain ⟨z, rfl⟩ := e
    obtain ⟨-, e⟩ := peep_early h
    intro y b l k
    rwa [e, update_of_ne fun c => q y l (by rw [c])] at k
  · exact still (path_safe (peep_still M (fun z c => e ⟨z, c⟩) w.1) h)
section Code
variable {α : Type} (e : Extras Y C) (F : X.Front) (told : p.Party → Prop)
abbrev Shyly (c : Y.Over C (Bytes ⊕ X.Peep) (Two (fun _ => Out) Firm.Peep.Reply) α) : Prop := Safely shyOver (fun _ => True) c
theorem shy_port {c : Peeps X α} (h : Safely Shy (fun _ => True) c) : Shyly (Y := Y) (C := C) (port c) :=
  safely_via (ok := fun | .inl z => Shy z | .inr _ => True) (by rintro (z | z) e <;> exact ⟨e, fun _ => trivial⟩)
    (safely_via (P := fun _ => True) (k := fun z => call (R := Two (Two (fun _ => Out) Firm.Peep.Reply) (Scheme.Call.Reply Y.Γ p.N)) (.inl z))
      (fun _ e => And.intro e fun _ => trivial) h)
theorem shy_service (x : Y.Γ.Call p.N) : Shyly (service (C := C) x) := ⟨trivial, fun _ => trivial⟩
theorem shy_peer {x : X.Peep} (h : ∀ z, Leafy z → x ≠ .early z := by nofun) : Safely Shy (fun _ => True) (peer x) := Safely.call fun z l e => h z l (Sum.inr.inj e)
theorem shy_extra (z : Y.Extra C) : Safely Shy (fun _ => True) ((ports e F told).extra z) := by
  rcases z with z | z
  · cases z with
    | pad l x k => exact either (mapped shy_peer)
    | _ => trivial
  · trivial
theorem shy_world (src side) : Safely Shy (fun _ => True) ((ports e F told).world src side) :=
  Safely.foldlM (P := fun _ => True) (fun _ _ _ _ => mapped shy_peer) trivial
theorem shy_statement (j c) : Safely Shy (fun _ => True) (statement (Y := Y) (ports e F told).early (ports e F told).late F j c) := by
  rcases c with (_ | _) | _ | _
  · exact mapped (shy_peer fun z l e => by cases e; exact l)
  · trivial
  all_goals exact mapped shy_peer
theorem shy_peeping {x : X.Move} (h : ∀ z, Leafy z → x ≠ .ask z) : Safely Shy (fun _ => True) (peeping x) := by
  unfold peeping
  split
  · exact mapped (shy_peer fun z l e => h z l (by cases e; rfl))
  all_goals first | trivial | exact mapped shy_peer
theorem shy_deed (O : Y.Oath C) (x : Y.Deed C) : Shyly (deed C' (ports e F told) F O True x) := by
  cases x with
  | move | fix => trivial
  | ask z => exact mapped (shy_port (shy_extra e F told (.inl z)))
  | pairs => exact mapped (shy_port (shy_extra e F told (.inr ())))
  | keys => exact mapped (shy_service _)
  | secret j => exact either (mapped (shy_service _))
  | prove j c =>
    obtain ⟨fix, done⟩ := O
    simp only [deed, proving]
    cases fix with
    | none => trivial
    | some k =>
    cases done j c with
    | some r => trivial
    | none =>
    refine Safely.ite (fun _ => trivial) fun _ => (shy_port (Safely.pure trivial)).bind fun _ _ => either ((shy_port (shy_world ..)).bind fun _ _ =>
      (shy_port (shy_statement ..)).bind fun _ _ => (shy_port (shy_extra e F told (.inl (.name j c)))).bind fun _ _ =>
      (Safely.call (x := Sum.inr _) trivial).bind fun t _ => Safely.bind (P := fun _ => True) ?_ fun _ _ => trivial)
    cases t with
    | none => trivial
    | some t => exact (shy_port (shy_extra e F told (.inl (.summary _)))).bind fun _ _ => mapped (shy_service _)
  | answer l z σ =>
    refine mapped ?_
    unfold answering
    cases O.fixed with
    | none => trivial
    | some k =>
      exact either ((shy_port (shy_extra e F told (.inl (.summary z)))).bind fun _ _ => (shy_service _).bind fun _ _ =>
        either ((shy_port (shy_world ..)).bind fun _ _ => ⟨trivial, fun _ => trivial⟩))
  | sign j l d mine ψ =>
    exact mapped (Safely.ite (fun _ => trivial) fun _ => (shy_port (Safely.pure trivial)).bind fun _ _ => (shy_port (Safely.pure trivial)).bind fun _ _ =>
      either ((shy_port (shy_extra e F told (.inl (.sketch s(j, l) d)))).bind fun _ _ => shy_service _))
  | point i j l d ψ ψ' σ σ' =>
    refine mapped ?_
    unfold pointing
    cases O.fixed with
    | none => trivial
    | some k =>
      exact either ((shy_port (shy_extra e F told (.inl (.sketch s(j, l) d)))).bind fun _ _ => (shy_service _).bind fun _ _ => (shy_service _).bind fun _ _ =>
        either (mapped (shy_port (shy_world ..))))
theorem shy_inside {x : Bytes ⊕ Y.Deed C} (h : Hushed x) (O) : Shyly (inside C' e F told x O) := by
  rcases x with z | x
  · exact mapped (shy_port (Safely.call nofun))
  cases x with
  | move x => exact mapped (shy_port (shy_peeping fun z l c => h z l (by rw [c])))
  | _ => rw [inside]; exacts [shy_deed e F told O _, nofun]
theorem hears (M : Set Item) : Hears (fun w => w.2.2.2.1) (acting C' Q key g e F told M) where
  still := by
    refine (((still_peep M).upon (ok' := fun | .inl z => Shy z | .inr _ => True) ?_).upon (ok' := shyOver) ?_).upon fun x s h => shy_inside e F told h s
    · rintro (z | z) s q
      · exact ⟨q, fun _ => trivial⟩
      · cases z <;> first | trivial | exact fun _ => trivial
    · rintro ((z | z) | z) s q
      · exact ⟨q, fun _ => trivial⟩
      · exact ⟨trivial, fun _ => trivial⟩
      · cases z with
        | prove => exact (safely_talk (fun _ _ _ => Safely.pure trivial) (fun _ => .sample _) ..).bind fun _ _ => trivial
        | answer => exact fun _ => trivial
  early z s r s' h := by
    obtain ⟨r₁, s₁, ⟨r₂, s₂, ⟨r₃, s₃, h₃, e₃, e₃'⟩, e₂, e₂'⟩, e₁, e₁'⟩ := h
    obtain ⟨-, k⟩ := peep_early h₃
    obtain ⟨rfl, -⟩ := Prod.mk.inj e₁
    obtain ⟨rfl, -⟩ := Prod.mk.inj e₂
    obtain ⟨rfl, -⟩ := Prod.mk.inj e₃
    exact ⟨_, rfl, by rw [e₁', e₂', e₃', k]⟩
end Code

variable {Z : Y.Cheats C} {b : Keys Y} {N N' : X.Net (cheats C' Z (extras g) b).σ} {v v' : Ideal X}
variable (C' g Z b) in
/-- Both records agree on leaves and roots. -/
def Both' (N : X.Net (cheats C' Z (extras g) b).σ) : Prop :=
  Own C' g Z b N ∧ Back N.asked N.own.1.asked ∧ ∀ n, Back (N.roots n).2 (N.own.1.roots n).2
theorem told_back {w : X.Word} {r} (h : Path (moving C' Q key g) (Firm.tell (cheats C' Z (extras g) b) w N) v (r, N') v') (k : Back N.asked N.own.1.asked) :
    Back N'.asked N'.own.1.asked := by
  obtain ⟨x, h₁, e⟩ := path_map.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨y, h₂, e₂⟩ := path_map.1 (path_serve.1 h₁)
  obtain ⟨z, h₃, rfl⟩ := path_map.1 h₂
  have h₄ : Path (acting C' Q key g (extras g) N.own.1.front (toldBy w) N.fixed) (clerk Z w N.own.1) _ _ _ := path_serve.1 (path_serve.1 (path_serve.1 h₃))
  have := clerk_back (hears _ _ _ _) w _ _ _ _ h₄ k
  obtain ⟨⟨x₁, x₂⟩, x₃⟩ := x
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₂
  exact this
theorem both_told {w : X.Word} {r} (h : Path (moving C' Q key g) (Firm.tell (cheats C' Z (extras g) b) w N) v r v') (k : Both' C' g Z b N)
    (plain : After' N.own.1 r.2.own.1 w r.1 → r.2.own.1.fixed = N.own.1.fixed ∧ r.2.own.1.roots = N.own.1.roots) : Both' C' g Z b r.2 := by
  obtain ⟨-, a₂, -, -, a₅⟩ := told_after (r := r.1) (N' := r.2) h k.1
  exact ⟨own_told h k.1 plain, told_back (r := r.1) (N' := r.2) h k.2.1, by rw [a₂, (plain a₅).2]; exact k.2.2⟩
theorem both_aloud {x r} (h : Path (moving C' Q key g) (Firm.aloud (cheats C' Z (extras g) b) x N) v r v') (k : Both' C' g Z b N) : Both' C' g Z b r.2 := by
  obtain ⟨_, _, -, h₁⟩ := path_bind.1 h
  obtain ⟨y, _, h₂, rfl, -⟩ := path_bind.1 h₁
  exact both_told h₂ k id
theorem both_naming {y r} (h : Path (moving C' Q key g) (Firm.naming (cheats C' Z (extras g) b) y N) v r v') (k : Both' C' g Z b N) : Both' C' g Z b r.2 := by
  refine ⟨own_naming h k.1, ?_⟩
  obtain ⟨⟨m, N₁⟩, _, h₁, h₂⟩ := path_bind.1 h
  obtain ⟨_, _, -, rfl, -⟩ := path_bind.1 h₂
  obtain ⟨-, a₂, -, -, -, b₂⟩ := told_after h₁ k.1
  refine ⟨told_back (N' := N₁) h₁ k.2.1, fun n => ?_⟩
  show Back (N₁.roots n).2 (N₁.own.1.roots n).2
  rw [a₂, b₂]; exact k.2.2 n
theorem both_making {y r} (h : Path (moving C' Q key g) (Firm.making (cheats C' Z (extras g) b) y N) v r v') (k : Both' C' g Z b N) : Both' C' g Z b r := by
  cases y with
  | coin n => obtain ⟨x, h', rfl⟩ := path_map.1 h; exact both_aloud h' k
  | _ =>
    obtain ⟨x, _, h₁, h₂⟩ := path_bind.1 h
    obtain ⟨x', h', rfl⟩ := path_map.1 h₂
    exact both_aloud h' (both_told h₁ k id)
theorem both_fold {β γ : Type} {f : γ × X.Net (cheats C' Z (extras g) b).σ → β → X.Player (γ × X.Net (cheats C' Z (extras g) b).σ)}
    (k : ∀ s y v r v', Path (moving C' Q key g) (f s y) v r v' → Both' C' g Z b s.2 → Both' C' g Z b r.2) {l : List β} {s r}
    (h : Path (moving C' Q key g) (l.foldlM f s) v r v') (i : Both' C' g Z b s.2) : Both' C' g Z b r.2 := by
  induction l generalizing s v with
  | nil => obtain ⟨rfl, -⟩ := h; exact i
  | cons y l ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨s', _, h₁, h₂⟩ := path_bind.1 h
    exact ih h₂ (k _ _ _ _ _ h₁ i)
theorem both_order {x r} (h : Path (moving C' Q key g) (Firm.network C (cheats C' Z (extras g) b) x N) v r v') (k : Both' C' g Z b N) : Both' C' g Z b r.2 := by
  have still {β γ : Type} {c : X.Player β} {f : β → γ} {r : γ × _} (h : Path (moving C' Q key g) ((fun y => (f y, N)) <$> c) v r v') : Both' C' g Z b r.2 := by
    obtain ⟨_, -, rfl⟩ := path_map.1 h; exact k
  rcases x with z | x
  · exact still h
  cases x with
  | key =>
    obtain ⟨x, _, h₁, h₂⟩ := path_bind.1 h
    obtain ⟨y, _, h₃, rfl, -⟩ := path_bind.1 h₂
    exact both_naming h₃ (both_aloud h₁ k)
  | plus | early | late | hash | pads => exact still h
  | make n =>
    refine both_fold (fun s y v r v' h i => ?_) h k
    obtain ⟨N₁, _, h₃, h₄⟩ := path_bind.1 h
    obtain ⟨t, _, h₅, rfl, -⟩ := path_bind.1 h₄
    exact both_naming h₅ (both_making h₃ i)
  | settle n K =>
    obtain ⟨x, _, h₁, h₂⟩ := path_bind.1 h
    have k := both_told h₁ k id
    rcases path_ite.1 h₂ with ⟨-, h₃⟩ | ⟨-, rfl, -⟩
    · obtain ⟨_, _, -, rfl, -⟩ := path_bind.1 h₃; exact k
    · exact k
  | round S x =>
    refine ⟨own_order h k.1, ?_⟩
    obtain ⟨seen, _, -, h₁⟩ := path_bind.1 h
    obtain ⟨⟨c, N₁⟩, _, h₂, rfl, -⟩ := path_bind.1 h₁
    cases x with
    | lock n =>
      obtain ⟨-, a₂, -, -, -, b₂, -⟩ := told_after h₂ k.1
      have a := told_back h₂ k.2.1
      refine ⟨a, fun n' => ?_⟩
      show Back (update N₁.roots n _ n').2 (N₁.own.1.roots n').2
      rw [b₂, a₂]
      by_cases e : n' = n
      · subst e; rw [update_self, update_self]; exact a
      · rw [update_of_ne e, update_of_ne e]; exact k.2.2 n'
    | _ => exact (both_told h₂ k id).2
  | notice S x => obtain ⟨_, _, -, h₁⟩ := path_bind.1 h; exact both_told h₁ k id
  | account S c =>
    obtain ⟨_, _, -, h₁⟩ := path_bind.1 h
    obtain ⟨x, _, h₂, h₃⟩ := path_bind.1 h₁
    obtain ⟨_, -, rfl⟩ := path_map.1 h₃
    exact both_told h₂ k id
  | pair j l d ψ ψ' =>
    obtain ⟨_, _, -, h₁⟩ := path_bind.1 h
    obtain ⟨x, _, h₂, rfl, -⟩ := path_bind.1 h₁
    exact both_told h₂ k id
/-- At each end of the ideal run both records agree. -/
theorem both_end {α : Type} (c : X.Office α) (v : Ideal X) :
    ∀ r ∈ (lawWith (idealOrder C' Q key Z g b) c ({ own := (cheats C' Z (extras g) b).start }, v)).support, Both' C' g Z b r.2.1 :=
  lawWith_inv (Inv := fun τ : Right' C' g Z b => Both' C' g Z b τ.1) (fun _ _ k _ hr => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact both_order (mem_path.1 hy) k) c ⟨⟨rfl, nofun, Sub.refl _, fun _ => ⟨rfl, Sub.refl _⟩⟩, Back.refl _, fun _ => Back.refl _⟩
end Backing

end RobustTables.Passes
