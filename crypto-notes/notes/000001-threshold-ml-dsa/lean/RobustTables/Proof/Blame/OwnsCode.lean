import RobustTables.Proof.Blame.Tools

/-! # The record of calls that the cheaters keep lies in the record of the ideal network -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Owning
theorem Sub.refl (T : X.Asked) : Sub T T := fun _ _ => id
theorem Sub.trans {T T' T'' : X.Asked} (a : Sub T T') (b : Sub T' T'') : Sub T T'' := fun z y h => b z y (a z y h)

variable {σ : Type} (a : X.Fixed) (π : σ → X.Asked) (St : (x : Bytes ⊕ Y.Deed C) → σ → Two (fun _ => Out) Ledger.Deed.Reply x → σ → Prop)
/-- Each call keeps the record `π`, and a call of an oracle ahead of the message is noted in it. -/
structure Notes : Prop where
  grow : ∀ x s r s', St x s r s' → Fixed.Holds a (π s) → Fixed.Holds a (π s') ∧ Sub (π s) (π s')
  early : ∀ z s (r : Option z.Val) s', St (.inr (.move (.ask z))) s r s' → ∀ y, r = some y → π s' z = some y
variable {Z : Y.Cheats C}
/-- The code keeps the fixed items and the roots, and the calls in its record lie in `π`. -/
def Follows {β : Type} (c : Y.Player C β) (N : Y.Net Z.σ) (out : β → Y.Net Z.σ) : Prop := ∀ s r s', Path St c s r s' → Fixed.Holds a (π s) → Sub N.asked (π s) →
  Sub (out r).asked (π s') ∧ (out r).fixed = N.fixed ∧ (out r).roots = N.roots
variable {a π St} (h : Notes a π St) {β γ : Type} {N : Y.Net Z.σ}
include h
theorem grows {c : Y.Player C β} {s r s'} (k : Path St c s r s') (i : Fixed.Holds a (π s)) : Fixed.Holds a (π s') ∧ Sub (π s) (π s') :=
  Path.keeps (I := fun s => Fixed.Holds a (π s)) (L := fun s t => Sub (π s) (π t)) (fun _ => Sub.refl _) (fun _ _ _ => Sub.trans) h.grow k i
/-- Code that does not touch the record of the network. -/
theorem Follows.skip (c : Y.Player C β) {f : β → Y.Player C γ} {out} (k : ∀ b, Follows a π St (f b) N out) : Follows a π St (c >>= f) N out := fun s r s' w i j => by
  obtain ⟨b, t, w₁, w₂⟩ := path_bind.1 w
  obtain ⟨i', j'⟩ := grows h w₁ i
  exact k b t r s' w₂ i' (Sub.trans j j')
theorem Follows.bind {c : Y.Player C β} {f : β → Y.Player C γ} {out out'} (k : Follows a π St c N out) (k' : ∀ b, Follows a π St (f b) (out b) out') :
    Follows a π St (c >>= f) N out' := fun s r s' w i j => by
  obtain ⟨b, t, w₁, w₂⟩ := path_bind.1 w
  obtain ⟨x₁, x₂, x₃⟩ := k s b t w₁ i j
  obtain ⟨y₁, y₂, y₃⟩ := k' b t r s' w₂ (grows h w₁ i).1 x₁
  exact ⟨y₁, y₂.trans x₂, y₃.trans x₃⟩
omit h in
theorem Follows.pure {b : β} {out : β → Y.Net Z.σ} (e₁ : (out b).asked = N.asked) (e₂ : (out b).fixed = N.fixed) (e₃ : (out b).roots = N.roots) :
    Follows a π St (pure b) N out := by
  rintro s r s' ⟨rfl, rfl⟩ - j
  exact ⟨e₁ ▸ j, e₂, e₃⟩
omit h in
theorem Follows.map {c : Y.Player C β} {f : β → γ} {out : γ → Y.Net Z.σ} (k : Follows a π St c N fun b => out (f b)) : Follows a π St (f <$> c) N out :=
  fun s r s' w i j => by obtain ⟨b, w', rfl⟩ := path_map.1 w; exact k s b s' w' i j
omit h in
theorem Follows.ite {q : Prop} [Decidable q] {c c' : Y.Player C β} {out} (k : Follows a π St c N out) (k' : Follows a π St c' N out) :
    Follows a π St (if q then c else c') N out := by split; exacts [k, k']

omit h in
/-- A result of code that is passed on is a result of this code. -/
theorem path_passed {P : β → Prop} {c : X.Player β} (k : Safely (fun _ => True) P c) {s b s'} (w : Path St (passed c) s (some b) s') : P b := by
  induction c generalizing s with
  | ret x => exact Option.some.inj w.1 ▸ k
  | draw l c ih => obtain ⟨x, -, w⟩ := w; exact ih x (k x) w
  | ask x c ih =>
    rcases x with z | x
    · obtain ⟨r, t, -, w⟩ := w; exact ih r (k.2 r) w
    · obtain ⟨r, t, -, w⟩ := w
      cases r with
      | none => exact absurd w.1 nofun
      | some r => exact ih r (k.2 r) w
omit h in
theorem peep_still (M : Set Item) {x : X.Peep} (hx : ∀ z, x ≠ .early z) (T : X.Asked) : Safely (fun _ => True) (fun r => r.2 = T) (Firm.peep M (.inr x) T) := by
  have any {δ : Type} (c : X.Player δ) : Safely (fun _ => True) (fun _ => True) c := by
    induction c with
    | ret => trivial
    | draw l c ih => exact ih
    | ask x c ih => exact ⟨trivial, ih⟩
  cases x with
  | early z => exact (hx z rfl).elim
  | late z => cases z <;> exact (any _).map fun _ _ => rfl
  | _ => exact (any _).map fun _ _ => rfl
theorem peep_sub {F : X.Front × Set Item} {x T s r s'} (w : Path St (Ledger.peep F x T) s r s') (i : Fixed.Holds a (π s)) (j : Sub T (π s)) : Sub r.2 (π s') := by
  have j' := Sub.trans j (grows h w i).2
  have still {δ : Type} {c : Y.Player C δ} {r : δ × X.Asked} (w : Path St ((·, T) <$> c) s r s') : Sub r.2 (π s') := by
    obtain ⟨b, -, rfl⟩ := path_map.1 w; exact j'
  rcases x with z | x
  · exact still w
  cases x with
  | peep x =>
    obtain ⟨b, w', rfl⟩ := path_map.1 w
    cases b with
    | none => exact j'
    | some b =>
      by_cases e : ∃ z, x = .early z
      · obtain ⟨z, rfl⟩ := e
        obtain ⟨y, t, k, w⟩ := w'
        cases y with
        | none => exact absurd w.1 nofun
        | some y =>
          obtain ⟨e, rfl⟩ := w
          obtain rfl := Option.some.inj e
          intro z' y' (e' : update T z (some y) z' = some y')
          by_cases c : z' = z
          · subst c; rw [update_self] at e'; exact e' ▸ h.early _ _ _ _ k y rfl
          · rw [update_of_ne c] at e'; exact j' z' y' e'
      · have := path_passed (peep_still F.2 (fun z c => e ⟨z, c⟩) T) w'
        show Sub b.2 _
        exact this ▸ j'
  | ask z => cases z <;> exact still w
  | _ => exact still w
theorem follows_tell (w : Y.Word C) (N : Y.Net Z.σ) : Follows a π St (Ledger.tell Z w N) N Prod.snd := fun s r s' k i j => by
  obtain ⟨b, k', rfl⟩ := path_map.1 k
  have k'' := path_serve.1 k'
  exact ⟨(Path.keeps (I := fun w : X.Asked × σ => Fixed.Holds a (π w.2) ∧ Sub w.1 (π w.2)) (L := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ k i => ⟨⟨(grows h k i.1).1, peep_sub h k i.1 i.2⟩, trivial⟩) k'' ⟨i, j⟩).1.2, rfl, rfl⟩
theorem follows_gather {S : Finset p.Party} {f : p.Party → Y.Player C (Option β)} {w} (k : ∀ b, Follows a π St (w b) N Prod.snd) :
    Follows a π St (gather Z S f w) N Prod.snd :=
  .skip h _ fun b => .bind h (k b) fun _ => .pure rfl rfl rfl
theorem follows_verdict (j c m) (N : Y.Net Z.σ) : Follows a π St (verdict Z j c m N) N Prod.snd := by
  refine .ite (.pure rfl rfl rfl) (.skip h _ fun S => .skip h _ fun st => .skip h _ fun t => ?_)
  cases t with
  | none => exact .pure rfl rfl rfl
  | some t =>
    exact .skip h _ fun _ => .skip h _ fun _ => .ite (.bind h (follows_gather h fun _ => follows_tell h _ _) fun _ => .pure rfl rfl rfl) (.pure rfl rfl rfl)
theorem follows_fold {l : List β} {f : γ × Y.Net Z.σ → β → Y.Player C (γ × Y.Net Z.σ)} (k : ∀ s b, Follows a π St (f s b) s.2 Prod.snd) (s : γ × Y.Net Z.σ) :
    Follows a π St (l.foldlM f s) s.2 Prod.snd := by
  induction l generalizing s with
  | nil => exact .pure rfl rfl rfl
  | cons b l ih => rw [List.foldlM_cons]; exact .bind h (k s b) ih
theorem follows_account (S c) (N : Y.Net Z.σ) : Follows a π St (Ledger.network Z (.inr (.account S c)) N) N Prod.snd := by
  refine .bind h (follows_gather h fun _ => follows_tell h _ _) fun m => follows_fold h (fun s j => ?_) (fun _ => none, m.2)
  cases m.1 j with
  | none => exact .pure rfl rfl rfl
  | some y => exact .map (follows_verdict h j (c j) y s.2)
theorem follows_sign (S d ψ other) (N : Y.Net Z.σ) : Follows a π St (Ledger.network Z (.inr (.round S (.sign d ψ other))) N) N Prod.snd :=
  .bind h (follows_gather h fun _ => follows_tell h _ _) fun _ => .skip h _ fun _ => .skip h _ fun _ => .pure rfl rfl rfl
theorem follows_pair (j l d ψ ψ') (N : Y.Net Z.σ) : Follows a π St (Ledger.network Z (.inr (.pair j l d ψ ψ')) N) N Prod.snd :=
  .bind h (follows_gather h fun _ => follows_tell h _ _) fun _ => .pure rfl rfl rfl
/-- What a word does to the fixed items and the roots that the cheaters keep. -/
def After' (N N' : Y.Net Z.σ) : (w : X.Word) → w.Reply → Prop
  | .name y, _ => N'.fixed = N.fixed ∪ {x | y = some x} ∧ N'.roots = N.roots
  | .round _ (.lock n) seen, r => N'.fixed = N.fixed ∧ N'.roots = update N.roots n (r, N'.asked) ∧ ∀ j ∉ C, r j = seen j
  | _, _ => N'.fixed = N.fixed ∧ N'.roots = N.roots
theorem clerk_after (w : X.Word) (N : Y.Net Z.σ) {s r s'} (k : Path St (clerk Z w N) s r s') (i : Fixed.Holds a (π s)) (j : Sub N.asked (π s)) :
    Sub r.2.asked (π s') ∧ After' N r.2 w r.1 := by
  cases w with
  | name y =>
    obtain ⟨b, k', rfl⟩ := path_map.1 k
    obtain ⟨x₁, x₂, x₃⟩ := follows_tell h _ N s b s' k' i j
    exact ⟨x₁, congrArg (· ∪ _) x₂, x₃⟩
  | hear x y =>
    cases x with
    | key =>
      have : Follows a π St (clerk Z (.hear .key y) N) N Prod.snd :=
        .bind h (follows_tell h _ N) fun _ => .skip h _ fun _ => .bind h (follows_tell h _ _) fun _ => .skip h _ fun _ => .pure rfl rfl rfl
      exact this s r s' k i j
    | _ => exact follows_tell h (.word (.hear _ y)) N s r s' k i j
  | round S x seen =>
    cases x with
    | sign d ψ other => exact follows_sign h S d ψ other N s r s' k i j
    | lock n =>
      obtain ⟨b, k', rfl⟩ := path_map.1 k
      obtain ⟨x₁, x₂, x₃⟩ := follows_tell h _ N s b s' k' i j
      exact ⟨x₁, x₂, by rw [← x₃]; rfl, fun l hl => if_neg fun m => hl (mem_inter.1 m).2⟩
    | _ =>
      obtain ⟨b, k', rfl⟩ := path_map.1 k
      exact follows_tell h _ N s b s' k' i j
  | account S c seen => obtain ⟨b, k', rfl⟩ := path_map.1 k; exact follows_account h S c N s b s' k' i j
  | pair x l d ψ ψ' => obtain ⟨b, k', rfl⟩ := path_map.1 k; exact follows_pair h x l d ψ ψ' N s b s' k' i j
  | cover n => exact follows_tell h (.word (.cover n)) N s r s' k i j
  | pool n => exact follows_tell h (.word (.pool n)) N s r s' k i j
  | settle n K => exact follows_tell h (.word (.settle n K)) N s r s' k i j
  | notice S x => exact follows_tell h (.word (.notice S x)) N s r s' k i j
end Owning

end RobustTables.Blame
