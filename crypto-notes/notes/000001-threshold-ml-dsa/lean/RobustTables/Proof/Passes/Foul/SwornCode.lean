import RobustTables.Proof.Passes.Foul.Plan
import RobustTables.Proof.Blame.Owns
import RobustTables.Proof.Blame.WatchRecord

/-! # Calls on leaves and roots in the record of the ideal network lie in the record that the cheaters keep -/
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
theorem Back.refl (T : X.Asked) : Back T T := fun _ _ _ => id
theorem Back.trans {T T' T'' : X.Asked} (a : Back T T') (b : Back T' T'') : Back T T'' := fun z y l h => b z y l (a z y l h)
theorem Back.update {T T' : X.Asked} (a : Back T T') (z : X.Early) (y : z.Val) : Back (update T z (some y)) (update T' z (some y)) := fun z' y' l h => by
  by_cases c : z' = z
  · subst c; rwa [update_self] at h ⊢
  · rw [update_of_ne c] at h ⊢; exact a z' y' l h

section General
variable {Q₁ Q₂ σ τ α : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
/-- Each step on a call that meets `ok` adds no leaf and no root to the record `π`. -/
def Still (ok : Q₂ → Prop) (π : τ → X.Asked) (step : (y : Q₂) → τ → R₂ y → τ → Prop) : Prop := ∀ x s r s', ok x → step x s r s' → Back (π s') (π s)
variable {ok : Q₂ → Prop} {π : τ → X.Asked} {step : (y : Q₂) → τ → R₂ y → τ → Prop}
theorem Still.path (h : Still ok π step) {P : α → Prop} {c : Prog Q₂ R₂ α} (k : Safely ok P c) {s a s'} (w : Path step c s a s') : Back (π s') (π s) := by
  induction c generalizing s with
  | ret x => exact w.2 ▸ Back.refl _
  | draw l c ih => obtain ⟨x, -, w⟩ := w; exact ih x (k x) w
  | ask x c ih => obtain ⟨r, t, e, w⟩ := w; exact Back.trans (ih r (k.2 r) w) (h x s r t k.1 e)
theorem Still.upon (h : Still ok π step) {ok' : Q₁ → Prop} {k : (x : Q₁) → σ → Prog Q₂ R₂ (R₁ x × σ)} (hk : ∀ x s, ok' x → Safely ok (fun _ => True) (k x s)) :
    Still ok' (fun w : σ × τ => π w.2) (upon step k) := fun x s _ _ e w => h.path (hk x s.1 e) w
theorem either {q : Prop} {_ : Decidable q} {c : Prog Q₂ R₂ α} {a : α} (h : Safely ok (fun _ => True) c) : Safely ok (fun _ => True) (if q then c else pure a) := by
  split; exacts [h, trivial]
theorem mapped {β : Type} {c : Prog Q₂ R₂ α} {f : α → β} (h : Safely ok (fun _ => True) c) : Safely ok (fun _ => True) (f <$> c) := h.map fun _ _ => trivial
theorem safely_talk {G : Checks} {Dg : Type} {S : G.Statement} {hash : ℕ → Dg → G.Part → Prog Q₂ R₂ (Dg × G.Coins)} {next : G.Talk → Prog Q₂ R₂ G.Part}
    (a : ∀ r g e, Safely ok (fun _ => True) (hash r g e)) (b : ∀ t, Safely ok (fun _ => True) (next t)) (n g t) :
    Safely ok (fun _ => True) (Checks.talk S hash next n g t) := by
  induction n generalizing g t with
  | zero => trivial
  | succ n ih => exact (b t).bind fun _ _ => (a ..).bind fun _ _ => .ite (fun _ => trivial) fun _ => ih ..
end General

/-! ## Code of the network -/
/-- The moves that are no call on a leaf or a root. -/
def Mute (x : Bytes ⊕ X.Move) : Prop := ∀ z, Leafy z → x ≠ .inr (.ask z)
def Hushed (x : Bytes ⊕ Y.Deed C) : Prop := ∀ z, Leafy z → x ≠ .inr (.move (.ask z))
theorem hushed_passed {β : Type} {P : β → Prop} {c : X.Player β} (k : Safely Mute P c) : Safely (Hushed (Y := Y) (C := C)) (fun _ => True) (passed c) := by
  induction c with
  | ret x => trivial
  | draw l c ih => exact fun b => ih b (k b)
  | ask x c ih =>
    rcases x with z | x
    · exact ⟨nofun, fun r => ih r (k.2 r)⟩
    · refine ⟨fun z l e => k.1 z l (by cases e; rfl), fun r => ?_⟩
      cases r with
      | none => trivial
      | some r => exact ih r (k.2 r)
theorem hushed_does {x : Y.Deed C} (h : ∀ y, x ≠ .move y := by nofun) : Safely Hushed (fun _ => True) (Ledger.does x) :=
  Safely.call fun _ _ e => h _ (Sum.inr.inj e)
theorem mute_play {x : X.Move} (h : ∀ z, Leafy z → x ≠ .ask z := by nofun) : Safely Mute (fun _ => True) (Firm.play x) :=
  Safely.call fun z l e => h z l (Sum.inr.inj e)
theorem mute_peep (M : Set Item) {x : X.Peep} (hx : ∀ z, x ≠ .early z) (T : X.Asked) : Safely Mute (fun _ => True) (Firm.peep M (.inr x) T) := by
  cases x with
  | early z => exact (hx z rfl).elim
  | keys a => exact mapped (either mute_play)
  | late z =>
    cases z with
    | tag | weights => exact mapped (either mute_play)
    | _ => exact mapped mute_play
  | _ => exact mapped mute_play
theorem mute_statement (F : X.Front) (j c) :
    Safely Mute (fun _ => True) (statement (Y := Y) (fun z => Firm.play (.ask z)) (fun z => Firm.play (.late (.ask z))) F j c) := by
  rcases c with (_ | _) | _ | _
  · exact mapped (mute_play fun z l e => by cases e; exact l)
  · trivial
  all_goals exact mapped mute_play

variable {σ : Type} (π : σ → X.Asked) (St : (x : Bytes ⊕ Y.Deed C) → σ → Two (fun _ => Out) Ledger.Deed.Reply x → σ → Prop)
/-- Only calls of oracles ahead of the message add leaves and roots to the record `π`, and they add their own answers. -/
structure Hears : Prop where
  still : Still Hushed π St
  early : ∀ z s (r : Option z.Val) s', St (.inr (.move (.ask z))) s r s' → ∃ y, r = some y ∧ π s' = update (π s) z (some y)
variable {Z : Y.Cheats C}
/-- The leaves and roots in `π` stay within the record of the network. -/
def Trails {β : Type} (c : Y.Player C β) (N : Y.Net Z.σ) (out : β → Y.Net Z.σ) : Prop :=
  ∀ s r s', Path St c s r s' → Back (π s) N.asked → Back (π s') (out r).asked
variable {π St} (h : Hears π St) {β γ : Type} {N : Y.Net Z.σ}
theorem Trails.bind {c : Y.Player C β} {f : β → Y.Player C γ} {out out'} (k : Trails π St c N out) (k' : ∀ b, Trails π St (f b) (out b) out') :
    Trails π St (c >>= f) N out' := fun s r s' w i => by
  obtain ⟨b, t, w₁, w₂⟩ := path_bind.1 w
  exact k' b t r s' w₂ (k s b t w₁ i)
theorem Trails.pure {b : β} {out : β → Y.Net Z.σ} (e : (out b).asked = N.asked) : Trails π St (pure b) N out := by
  rintro s r s' ⟨rfl, rfl⟩ j
  exact e ▸ j
theorem Trails.map {c : Y.Player C β} {f : β → γ} {out : γ → Y.Net Z.σ} (k : Trails π St c N fun b => out (f b)) : Trails π St (f <$> c) N out :=
  fun s r s' w i => by obtain ⟨b, w', rfl⟩ := path_map.1 w; exact k s b s' w' i
theorem Trails.ite {q : Prop} [Decidable q] {c c' : Y.Player C β} {out} (k : Trails π St c N out) (k' : Trails π St c' N out) :
    Trails π St (if q then c else c') N out := by split; exacts [k, k']
theorem trails_fold {l : List β} {f : γ × Y.Net Z.σ → β → Y.Player C (γ × Y.Net Z.σ)} (k : ∀ s b, Trails π St (f s b) s.2 Prod.snd) (s : γ × Y.Net Z.σ) :
    Trails π St (l.foldlM f s) s.2 Prod.snd := by
  induction l generalizing s with
  | nil => exact .pure rfl
  | cons b l ih => rw [List.foldlM_cons]; exact .bind (k s b) ih
include h
theorem Trails.skip {c : Y.Player C β} (q : Safely Hushed (fun _ => True) c) {f : β → Y.Player C γ} {out} (k : ∀ b, Trails π St (f b) N out) :
    Trails π St (c >>= f) N out := .bind (out := fun _ => N) (fun _ _ _ w i => Back.trans (h.still.path q w) i) k
theorem peep_back {F : X.Front × Set Item} {x T s r s'} (w : Path St (Ledger.peep F x T) s r s') (j : Back (π s) T) : Back (π s') r.2 := by
  have still {δ : Type} {c : Y.Player C δ} {r : δ × X.Asked} (q : Safely Hushed (fun _ => True) c) (w : Path St ((·, T) <$> c) s r s') : Back (π s') r.2 := by
    obtain ⟨b, w', rfl⟩ := path_map.1 w; exact Back.trans (h.still.path q w') j
  rcases x with z | x
  · exact still (Safely.call nofun) w
  cases x with
  | peep x =>
    obtain ⟨b, w', rfl⟩ := path_map.1 w
    by_cases e : ∃ z, x = .early z
    · obtain ⟨z, rfl⟩ := e
      obtain ⟨y, t, k, w⟩ := w'
      obtain ⟨v, rfl, e⟩ := h.early _ _ _ _ k
      obtain ⟨rfl, rfl⟩ := w
      rw [e]
      exact Back.update j z v
    · have q := Back.trans (h.still.path (hushed_passed (mute_peep F.2 (fun z c => e ⟨z, c⟩) T)) w') j
      cases b with
      | none => exact q
      | some b =>
        have := path_passed (peep_still F.2 (fun z c => e ⟨z, c⟩) T) w'
        show Back _ b.2
        exact this ▸ q
  | ask z =>
    cases z with
    | name => exact still (either hushed_does) w
    | _ => exact still hushed_does w
  | _ => exact still hushed_does w
theorem trails_tell (w : Y.Word C) (N : Y.Net Z.σ) : Trails π St (Ledger.tell Z w N) N Prod.snd := fun s r s' k j => by
  obtain ⟨b, k', rfl⟩ := path_map.1 k
  have k'' := path_serve.1 k'
  exact (Path.keeps (I := fun w : X.Asked × σ => Back (π w.2) w.1) (L := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ k i => ⟨peep_back h k i, trivial⟩) k'' j).1
theorem trails_gather {S : Finset p.Party} {f : p.Party → Y.Player C (Option β)} {w} (q : ∀ j, Safely Hushed (fun _ => True) (f j))
    (k : ∀ b, Trails π St (w b) N Prod.snd) : Trails π St (gather Z S f w) N Prod.snd :=
  .skip h (.each fun j => either (q j)) fun b => .bind (k b) fun _ => .pure rfl
theorem trails_verdict (j c m) (N : Y.Net Z.σ) : Trails π St (verdict Z j c m N) N Prod.snd := by
  refine .ite (.pure rfl) (.skip h (mapped (hushed_passed (mute_statement ..))) fun S => .skip h hushed_does fun st =>
    .skip h (safely_talk (fun _ _ _ => hushed_does) (fun _ => Safely.pure trivial) ..) fun t => ?_)
  cases t with
  | none => exact .pure rfl
  | some t =>
    exact .skip h hushed_does fun _ => .skip h hushed_does fun _ =>
      .ite (.bind (trails_gather h (fun _ => hushed_does) fun _ => trails_tell h _ _) fun _ => .pure rfl) (.pure rfl)
theorem trails_account (S c) (N : Y.Net Z.σ) : Trails π St (Ledger.network Z (.inr (.account S c)) N) N Prod.snd := by
  refine .bind (trails_gather h (fun _ => mapped hushed_does) fun _ => trails_tell h _ _) fun m => trails_fold (fun s j => ?_) (fun _ => none, m.2)
  cases m.1 j with
  | none => exact .pure rfl
  | some y => exact .map (trails_verdict h j (c j) y s.2)
theorem clerk_back (w : X.Word) (N : Y.Net Z.σ) : Trails π St (clerk Z w N) N Prod.snd := by
  cases w with
  | name y => exact .map (trails_tell h _ N)
  | hear x y =>
    cases x with
    | key =>
      exact .bind (trails_tell h _ N) fun _ => .skip h (.forM fun _ _ => mapped hushed_does) fun _ =>
        .bind (trails_tell h _ _) fun _ => .skip h hushed_does fun _ => .pure rfl
    | _ => exact trails_tell h (.word (.hear _ y)) N
  | round S x seen =>
    cases x with
    | sign d ψ other =>
      exact .bind (trails_gather h (fun _ => hushed_does) fun _ => trails_tell h _ _) fun _ => .skip h hushed_does fun _ =>
        .skip h (.each fun j => hushed_does (x := .ask (.sketch s(j, other j) d))) fun _ => .pure rfl
    | _ => exact .map (trails_tell h _ N)
  | account S c seen => exact .map (trails_account h S c N)
  | pair x l d ψ ψ' => exact .map (.bind (trails_gather h (fun _ => hushed_does) fun _ => trails_tell h _ _) fun _ => .pure rfl)
  | cover n => exact trails_tell h (.word (.cover n)) N
  | pool n => exact trails_tell h (.word (.pool n)) N
  | settle n K => exact trails_tell h (.word (.settle n K)) N
  | notice S x => exact trails_tell h (.word (.notice S x)) N
end Backing

end RobustTables.Passes
