import RobustTables.Proof.PassesJoined.Orders
import RobustTables.Proof.Passes.Foul.SwornCode

/-! # The record of calls that the cheaters keep follows the record of the ideal network -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
namespace Owned
open Blame.Owning (Sub.refl Sub.trans peep_still)
open Backing (Back.refl Back.trans Back.update either mapped safely_talk Mute mute_peep mute_statement)
set_option linter.unusedSectionVars false
/-- The calls that are no call on a leaf or a root. -/
def Hushed (x : Bytes ⊕ J.Deed C) : Prop := ∀ z, Leafy z → x ≠ .inr (.move (.inl (.ask z)))
abbrev Hush {β : Type} (c : J.Player C β) : Prop := Safely Hushed (fun _ => True) c
theorem hushed_passed {β : Type} {P : β → Prop} {c : X.Player β} (k : Safely Mute P c) : Hush (J := J) (C := C) (passed c) := by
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
theorem hushed_does {x : J.Deed C} (h : ∀ y, x ≠ .move y := by nofun) : Hush (Knit.does x) := Safely.call fun _ _ e => h _ (Sum.inr.inj e)
theorem hushed_hash (z : Bytes) : Hush (J := J) (C := C) (Knit.hashing z) := Safely.call fun _ _ e => Sum.inl_ne_inr e
theorem hushed_turn (x : J.R.Turn C) : Hush (Knit.turn x) := Safely.call nofun
theorem hushed_chain (z : J.R.Extra C) : Hush (Knit.chain z) := mapped (hushed_turn _)
theorem hushed_claimed (F : X.Front) (j) (c : J.Matter) : Hush (C := C) (Knit.claimed F j c) := by
  rcases c with c | c
  exacts [mapped (hushed_passed (mute_statement (Y := J.Y) F j c)), trivial]

variable {σ : Type} (a : X.Fixed) (π : σ → X.Asked) (St : (x : Bytes ⊕ J.Deed C) → σ → Two (fun _ => Out) Knit.Deed.Reply x → σ → Prop)
/-- Each call keeps the record `π`, and only calls of oracles ahead of the message add leaves and roots, with their own answers. -/
structure Notes : Prop where
  grow : ∀ x s r s', St x s r s' → Fixed.Holds a (π s) → Fixed.Holds a (π s') ∧ Sub (π s) (π s')
  still : Backing.Still Hushed π St
  early : ∀ z s (r : Option z.Val) s', St (.inr (.move (.inl (.ask z)))) s r s' → ∃ y, r = some y ∧ π s' = update (π s) z (some y)
/-- The first record lies in the second, and they agree on leaves and roots. -/
def Like (T T' : X.Asked) : Prop := Sub T T' ∧ Back T' T
variable {Z : J.Cheats C}
/-- The code keeps the fixed items and the roots, and its record stays like `π`. -/
def Follows {β : Type} (c : J.Player C β) (N : J.Net Z.σ) (out : β → J.Net Z.σ) : Prop := ∀ s r s', Path St c s r s' → Fixed.Holds a (π s) → Like N.asked (π s) →
  Like (out r).asked (π s') ∧ (out r).fixed = N.fixed ∧ (out r).roots = N.roots
variable {a π St} (h : Notes a π St) {β γ : Type} {N : J.Net Z.σ}
theorem Follows.pure {b : β} {out : β → J.Net Z.σ} (e₁ : (out b).asked = N.asked) (e₂ : (out b).fixed = N.fixed) (e₃ : (out b).roots = N.roots) :
    Follows a π St (pure b) N out := by
  rintro s r s' ⟨rfl, rfl⟩ - j
  exact ⟨e₁ ▸ j, e₂, e₃⟩
theorem Follows.map {c : J.Player C β} {f : β → γ} {out : γ → J.Net Z.σ} (k : Follows a π St c N fun b => out (f b)) : Follows a π St (f <$> c) N out :=
  fun s r s' w i j => by obtain ⟨b, w', rfl⟩ := path_map.1 w; exact k s b s' w' i j
theorem Follows.ite {q : Prop} [Decidable q] {c c' : J.Player C β} {out} (k : Follows a π St c N out) (k' : Follows a π St c' N out) :
    Follows a π St (if q then c else c') N out := by split; exacts [k, k']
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
include h
theorem grows {c : J.Player C β} {s r s'} (k : Path St c s r s') (i : Fixed.Holds a (π s)) : Fixed.Holds a (π s') ∧ Sub (π s) (π s') :=
  Path.keeps (I := fun s => Fixed.Holds a (π s)) (L := fun s t => Sub (π s) (π t)) (fun _ => Sub.refl _) (fun _ _ _ => Sub.trans) h.grow k i
theorem hushed {c : J.Player C β} (q : Hush c) {s r s' T} (k : Path St c s r s') (i : Fixed.Holds a (π s)) (j : Like T (π s)) : Like T (π s') :=
  ⟨Sub.trans j.1 (grows h k i).2, Back.trans (h.still.path q k) j.2⟩
theorem Follows.bind {c : J.Player C β} {f : β → J.Player C γ} {out out'} (k : Follows a π St c N out) (k' : ∀ b, Follows a π St (f b) (out b) out') :
    Follows a π St (c >>= f) N out' := fun s r s' w i j => by
  obtain ⟨b, t, w₁, w₂⟩ := path_bind.1 w
  obtain ⟨x₁, x₂, x₃⟩ := k s b t w₁ i j
  obtain ⟨y₁, y₂, y₃⟩ := k' b t r s' w₂ (grows h w₁ i).1 x₁
  exact ⟨y₁, y₂.trans x₂, y₃.trans x₃⟩
/-- Code that does not touch the record of the network. -/
theorem Follows.skip {c : J.Player C β} (q : Hush c) {f : β → J.Player C γ} {out} (k : ∀ b, Follows a π St (f b) N out) : Follows a π St (c >>= f) N out :=
  .bind h (out := fun _ => N) (fun _ _ _ w i j => ⟨hushed h q w i j, rfl, rfl⟩) k
theorem peep_like {M : J.Net Z.σ} {x T s r s'} (w : Path St (Knit.peep M x T) s r s') (i : Fixed.Holds a (π s)) (j : Like T (π s)) : Like r.2 (π s') := by
  have still {δ ε : Type} {c : J.Player C δ} {f : δ → ε} {r : ε × X.Asked} (q : Hush c) (w : Path St ((fun y => (f y, T)) <$> c) s r s') : Like r.2 (π s') := by
    obtain ⟨b, w', rfl⟩ := path_map.1 w; exact hushed h q w' i j
  rcases x with z | x
  · exact still (hushed_hash z) w
  cases x with
  | peep x =>
    obtain ⟨b, w', rfl⟩ := path_map.1 w
    by_cases e : ∃ z, x = .early z
    · obtain ⟨z, rfl⟩ := e
      obtain ⟨y, t, k, w⟩ := w'
      obtain ⟨v, rfl, e⟩ := h.early _ _ _ _ k
      obtain ⟨rfl, rfl⟩ := w
      rw [e]
      refine ⟨fun z' y' (e' : update T z (some v) z' = some y') => ?_, Back.update j.2 z v⟩
      by_cases c : z' = z
      · subst c; rwa [update_self] at e' ⊢
      · rw [update_of_ne c] at e' ⊢; exact j.1 z' y' e'
    · have q := hushed h (hushed_passed (mute_peep M.fixed (fun z c => e ⟨z, c⟩) T)) w' i j
      cases b with
      | none => exact q
      | some b =>
        have := path_passed (peep_still M.fixed (fun z c => e ⟨z, c⟩) T) w'
        show Like b.2 _
        exact this ▸ q
  | ask z =>
    cases z with
    | name => exact still (either hushed_does) w
    | _ => exact still hushed_does w
  | chain z => exact still (hushed_turn _) w
  | _ => exact still hushed_does w
theorem follows_tell (x : J.Word C) (N : J.Net Z.σ) : Follows a π St (Knit.tell Z x N) N Prod.snd := fun s r s' k i j => by
  obtain ⟨b, k', rfl⟩ := path_map.1 k
  have k'' := path_serve.1 k'
  exact ⟨(Path.keeps (I := fun w : X.Asked × σ => Fixed.Holds a (π w.2) ∧ Like w.1 (π w.2)) (L := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ k i => ⟨⟨(grows h k i.1).1, peep_like h k i.1 i.2⟩, trivial⟩) k'' ⟨i, j⟩).1.2, rfl, rfl⟩
theorem follows_gather {S : Finset p.Party} {f : p.Party → J.Player C (Option β)} {w} (q : ∀ j, Hush (f j)) (k : ∀ b, Follows a π St (w b) N Prod.snd) :
    Follows a π St (Knit.gather Z S f w) N Prod.snd :=
  .skip h (.each fun j => either (q j)) fun b => .bind h (k b) fun _ => .pure rfl rfl rfl
theorem follows_verdict (j c m) (N : J.Net Z.σ) : Follows a π St (Knit.verdict Z j c m N) N Prod.snd := by
  refine .ite (.pure rfl rfl rfl) (.skip h (hushed_claimed ..) fun S => .skip h hushed_does fun st =>
    .skip h (safely_talk (fun _ _ _ => hushed_does) (fun _ => Safely.pure trivial) ..) fun t => ?_)
  cases t with
  | none => exact .pure rfl rfl rfl
  | some t =>
    exact .skip h hushed_does fun _ => .skip h hushed_does fun _ =>
      .ite (.bind h (follows_gather h (fun _ => hushed_does) fun _ => follows_tell h _ _) fun _ => .pure rfl rfl rfl) (.pure rfl rfl rfl)
theorem follows_fold {l : List β} {f : γ × J.Net Z.σ → β → J.Player C (γ × J.Net Z.σ)} (k : ∀ s b, Follows a π St (f s b) s.2 Prod.snd) (s : γ × J.Net Z.σ) :
    Follows a π St (l.foldlM f s) s.2 Prod.snd := by
  induction l generalizing s with
  | nil => exact .pure rfl rfl rfl
  | cons b l ih => rw [List.foldlM_cons]; exact .bind h (k s b) ih
theorem follows_accounts (S c) (N : J.Net Z.σ) : Follows a π St (Knit.accounts Z S c N) N Prod.snd := by
  refine .bind h (follows_gather h (fun _ => mapped hushed_does) fun _ => follows_tell h _ _) fun m => follows_fold h (fun s j => ?_) (fun _ => none, m.2)
  cases m.1 j with
  | none => exact .pure rfl rfl rfl
  | some y => exact .map (follows_verdict h j (c j) y s.2)

/-! ## The run -/
theorem follows_onward [Inhabited β] {n : Name} {f : p.Party → J.Player C (Option β)} {w} {k : (p.Party → β) → J.Net Z.σ → J.Player C ((Event p ⊕ γ) × J.Net Z.σ)}
    (q : ∀ j, Hush (f j)) (e : ∀ b, Follows a π St (w b) N Prod.snd) (e' : ∀ b M, Follows a π St (k b M) M Prod.snd) :
    Follows a π St (Knit.onward Z n f w k) N Prod.snd :=
  .bind h (follows_gather h q e) fun _ => .ite (.pure rfl rfl rfl) (e' _ _)
theorem follows_reveals (n u said y) (N : J.Net Z.σ) : Follows a π St (Knit.reveals Z n u said y N) N Prod.snd :=
  .skip h (hushed_chain _) fun _ => follows_onward h (fun _ => mapped (hushed_turn _)) (fun _ => follows_tell h _ _) fun E _ =>
    .skip h (.each fun l => hushed_chain (.inr (.commit u.last l (E l).1 (E l).2))) fun _ => .pure rfl rfl rfl
theorem follows_talks (n K k u said y) (N : J.Net Z.σ) : Follows a π St (Knit.talks Z n K k u said y N) N Prod.snd := by
  induction k generalizing u said y N with
  | zero =>
    unfold Knit.talks
    exact .skip h (hushed_chain _) fun _ => follows_onward h (fun _ => mapped (hushed_turn _)) (fun _ => follows_tell h _ _) fun _ _ => follows_reveals h _ _ _ _ _
  | succ k ih =>
    unfold Knit.talks
    exact .skip h (hushed_chain _) fun _ => follows_onward h (fun _ => mapped (hushed_turn _)) (fun _ => follows_tell h _ _) fun _ _ => ih _ _ _ _
theorem follows_run (n K) (N : J.Net Z.σ) : Follows a π St (Knit.run Z n K N) N Prod.snd := by
  have open' (x) (M : J.Net Z.σ) : Follows a π St (Knit.opening Z n K x M) M Prod.snd :=
    follows_onward h (fun _ => mapped (hushed_turn _)) (fun _ => follows_tell h _ _) fun _ _ => .skip h (hushed_chain _) fun _ => follows_talks h _ _ _ _ _ _ _
  have close (y) (M : J.Net Z.σ) : Follows a π St (Knit.closing Z n y M) M Prod.snd :=
    .skip h (.forM fun _ _ => mapped (hushed_turn _)) fun _ => .ite (.pure rfl rfl rfl) (.bind h (follows_accounts h _ _ _) fun _ => .pure rfl rfl rfl)
  refine .bind h (follows_tell h _ N) fun o => .skip h (hushed_turn _) fun _ => .bind h (out := Prod.snd) (open' o.1.2 { o.2 with begun := insert n o.2.begun }) fun r => ?_
  obtain ⟨e | y, M⟩ := r
  exacts [.pure rfl rfl rfl, close y M]

omit h in
/-- What a word does to the fixed items and the roots that the cheaters keep. -/
def After' (N N' : J.Net Z.σ) : (w : X.Word) → w.Reply → Prop
  | .name y, _ => N'.fixed = N.fixed ∪ {x | y = some x} ∧ N'.roots = N.roots
  | .round _ (.lock n) seen, r => N'.fixed = N.fixed ∧ N'.roots = update N.roots n (r, N'.asked) ∧ ∀ j ∉ C, r j = seen j
  | _, _ => N'.fixed = N.fixed ∧ N'.roots = N.roots
theorem clerk_after (x : X.Word) (N : J.Net Z.σ) {s r s'} (k : Path St (clerk Z x N) s r s') (i : Fixed.Holds a (π s)) (j : Like N.asked (π s)) :
    Like r.2.asked (π s') ∧ After' N r.2 x r.1 := by
  cases x with
  | name y =>
    obtain ⟨b, k', rfl⟩ := path_map.1 k
    obtain ⟨x₁, x₂, x₃⟩ := follows_tell h _ N s b s' k' i j
    exact ⟨x₁, congrArg (· ∪ _) x₂, x₃⟩
  | hear x y =>
    cases x with
    | key =>
      have : Follows a π St (clerk Z (.hear .key y) N) N Prod.snd :=
        .bind h (follows_tell h _ N) fun _ => .skip h (.forM fun _ _ => mapped hushed_does) fun _ => .bind h (follows_tell h _ _) fun _ =>
          .skip h hushed_does fun _ => .skip h (hushed_turn _) fun _ => .pure rfl rfl rfl
      exact this s r s' k i j
    | nonce n c => exact follows_tell h (.word (.hear (.nonce n c) y)) N s r s' k i j
    | _ => exact follows_tell h (.word (.hear _ y)) N s r s' k i j
  | round S x seen =>
    cases x with
    | sign d ψ other =>
      have : Follows a π St (Knit.network Z (.inr (.round S (.sign d ψ other))) N) N Prod.snd :=
        .bind h (follows_gather h (fun _ => hushed_does) fun _ => follows_tell h _ _) fun _ => .skip h hushed_does fun _ =>
          .skip h (.each fun j => hushed_does (x := .ask (.sketch s(j, other j) d))) fun _ => .pure rfl rfl rfl
      exact this s r s' k i j
    | lock n =>
      obtain ⟨b, k', rfl⟩ := path_map.1 k
      obtain ⟨x₁, x₂, x₃⟩ := follows_tell h _ N s b s' k' i j
      exact ⟨x₁, x₂, by rw [← x₃]; rfl, fun l hl => if_neg fun m => hl (mem_inter.1 m).2⟩
    | _ =>
      obtain ⟨b, k', rfl⟩ := path_map.1 k
      exact follows_tell h _ N s b s' k' i j
  | account S c seen => obtain ⟨b, k', rfl⟩ := path_map.1 k; exact follows_accounts h S _ N s b s' k' i j
  | pair x l d ψ ψ' =>
    obtain ⟨b, k', rfl⟩ := path_map.1 k
    have : Follows a π St (Knit.network Z (.inr (.pair x l d ψ ψ')) N) N Prod.snd :=
      .bind h (follows_gather h (fun _ => hushed_does) fun _ => follows_tell h _ _) fun _ => .pure rfl rfl rfl
    exact this s b s' k' i j
  | cover n => exact follows_tell h (.word (.cover n)) N s r s' k i j
  | pool n => exact follows_tell h (.word (.pool n)) N s r s' k i j
  | settle n K =>
    cases K with
    | none => exact follows_tell h (.word (.settle n none)) N s r s' k i j
    | some K => exact follows_run h n K N s r s' k i j
  | notice S x => exact follows_tell h (.word (.notice S x)) N s r s' k i j
end Owned

end RobustTables.Passes.Onward
