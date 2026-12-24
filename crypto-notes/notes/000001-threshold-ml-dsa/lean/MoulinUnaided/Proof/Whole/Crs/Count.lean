import Moulin.Proof.Majority.Roster.LoneCoinCount
import MoulinUnaided.Proof.Whole.Channels.ComCoinCount
import MoulinUnaided.Whole.Crs
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer
open Classical Finset
open _root_.Common (Two)
open Common.Law (Calls)
open _root_.Common (onBelow)
open Moulin.Engine.Toss (calls_mono calls_bind calls_map spends_true)
open MoulinUnaided.Whole.LatticeCommit (Reply calls_call calls_serve)
open MoulinUnaided.Whole.SeedLayer (lower)
open MoulinUnaided.Whole.KeyStore (Store Suits calls_serve_two)
variable {G : Setup} {F : Face G} {α ι X : Type} {D : Finset (Fin 256)} {name : Digest G → Piece} {gate : ℕ → ℕ} {nb : ℕ}
  {o : F.Q → Bool} {a b g l z f : Bool}

abbrev Below (F : Face G) (D : Finset (Fin 256)) := Relaxed.coordinator (lower F (Slot G) (Store D G))
abbrev low (ι X : Type) (o : F.Q → Bool) : Move (lower F ι X) → Bool := Move.isOra (F := lower F ι X) (o ·.1)
variable (name) in
def plainT (k : Supply D G) : (x : Tell F (Slot G) (Store D G)) → (Point G → Option (Val G)) × Written →
    Prog (Move (Below F D) ⊕ Point G ⊕ Option Piece) (Two Move.Reply (Cell2 G)) (x.Reply × (Point G → Option (Val G)) × Written)
  | .move (.pass c v), T => do
    let y : List (Party G × Digest G × Option Echo) ← call (Sum.inl Move.look)
    if ∃ z ∈ y[c]?, Suits z.2.1.1 v.2 then (·, T) <$> (coordinatorMove (.pass c v)).via fun z => call (Sum.inl z)
    else pure (none, T)
  | .move y, T => (·, T) <$> (coordinatorMove y).via fun z => call (Sum.inl z)
  | .start j t _, T => (·, T) <$> call (R := Two Move.Reply (Cell2 G)) (Sum.inl (Move.start j t))
  | .ask p, T => (·, T) <$> (T.1 p).elim (call (R := Two Move.Reply (Cell2 G)) (Sum.inr (Sum.inl p))) pure
  | .fix e _ v, T => if e = .four then (fun _ => ((), T)) <$>
      call (R := Two Move.Reply (Cell2 G)) (Sum.inl (Move.base (F := Below F D) (Sum.inr (some v.2)))) else pure ((), T)
  | .last .., T => pure ((), T)
  | .block s, T => (·, T) <$> (T.2.1 s).elim (call (R := Two Move.Reply (Cell2 G)) (Sum.inr (Sum.inr s))) pure
  | .ring s, T => pure (((k.1.ring s.slot).1, s.slot), T)
  | .lead m, T => do
    let v : Option (Val G) ← call (R := Two Move.Reply (Cell2 G)) (Sum.inl (Move.coin m.e m.d))
    let z ← sample (unif (Val G))
    let W ← if m.Keys then sample (k.write m T.2) else pure T.2
    pure (m.y, v.elim T.1 fun v => Function.update T.1 (name m.d.near, m.e, k.total m) (some (m.e.mix v z)), W)
theorem layer_calls {c : Tell F ι X → Bool} {μ} {n : ℕ} (ha : ∀ p, c (.ask p) = a) (hl : c (.move .look) = l)
    (hb : ∀ y : Move (lower F ι X), low ι X o y = false → y ≠ .look → (∀ i v, y ≠ .pass i v) → c (.move y) = b)
    (hg : ∀ i v, c (.move (.pass i v)) = g) (hs : ∀ j t s, c (.start j t s) = b) (hf : ∀ e d v, c (.fix e d v) = f)
    (hr : ∀ s, c (.ring s) = false) (ht : ∀ d l, c (.last d l) ≤ z) (hz : ∀ m, c (.lead m) = z) {x : Act (upper F)} (hx : ¬ marks o x) (u : Book G ι)
    (h1 : (∃ i v, x = .move (.pass i v)) → l.toNat + g.toNat ≤ n)
    (h2 : (∀ i v, x ≠ .move (.pass i v)) → a.toNat + 2 * l.toNat + b.toNat + z.toNat + f.toNat ≤ n) :
    Calls c (layer D name gate nb μ x u) n := by
  have look : Calls c look l.toNat := calls_call _ hl
  have other (y : Move (lower F ι X)) (hy : low ι X o y = false) {γ : Type} (φ : y.Reply → γ) {n} (l : b.toNat ≤ n)
      (h : y ≠ .look := by nofun) (h' : ∀ i v, y ≠ .pass i v := by nofun) :
      Calls c (φ <$> (call (Tell.move y) : Telling F ι X y.Reply)) n := Toss.calls_mono (Toss.calls_map _ (calls_call _ (hb y hy h h'))) l
  have opens (n : ℕ) (u : Book G ι) : Calls c (opens n u) (l.toNat + z.toNat) := by
    refine Toss.calls_bind look fun s => ?_
    split
    · dsimp only
      split
      · trivial
      split
      swap
      · trivial
      have fin {p : Prop} {i : Decidable p} (d l) :
          Calls c (if p then call (Tell.last d l) else pure () : Telling F ι X Unit) z.toNat := by
        split
        exacts [Toss.calls_mono (calls_call _ rfl) (Bool.toNat_le_toNat (ht d l)), trivial]
      split
      · split
        · next now => exact Toss.calls_bind (m := 0) (calls_call _ (hz _)) fun _ => Toss.calls_map _ (by rw [if_neg fun e => now.1 e.1]; trivial)
        · exact Toss.calls_map _ (fin ..)
      · exact Toss.calls_map _ (fin ..)
    · trivial
  rcases x with ((y | s) | ⟨j, t⟩ | n | ⟨e, d⟩ | ⟨n, v⟩ | ⟨n, r, held, off⟩ | _) | p
  · have := h2 nofun
    exact other (.base (y, none)) (Bool.eq_false_iff.2 hx) _ (by omega)
  · exact absurd rfl hx
  · have := h2 nofun
    simp only [layer]
    split
    · trivial
    split
    swap
    · trivial
    refine Toss.calls_mono (Toss.calls_bind look fun s => Toss.calls_bind (m := 0) (calls_call (Tell.start j _ _) (hs ..)) fun y => ?_) (by omega)
    cases y
    · trivial
    exact Toss.calls_bind (n := 0) (m := 0) (calls_call _ (hr _)) fun _ => Toss.calls_bind (n := 0) (m := 0) (calls_call _ (hr _))
      fun _ _ _ => trivial
  · have := h2 nofun
    exact other (.audit n) rfl _ (by omega)
  · trivial
  · refine Toss.calls_mono (Toss.calls_bind (m := g.toNat) look fun s => ?_) (h1 ⟨_, _, rfl⟩)
    split
    · split
      · exact Toss.calls_bind (m := 0) (calls_call (Tell.move (.pass ..)) (hg ..)) fun _ => trivial
      · trivial
    · trivial
  · have := h2 nofun
    have go (u : Book G ι) : Calls c (call (Tell.move (.reply n r held off)) >>= fun y : Seen G =>
        (fun z => (((y, z.1), z.2) : (Seen G × List ℕ) × Book G ι)) <$> CrsLayer.opens n u) (b.toNat + (l.toNat + z.toNat)) :=
      Toss.calls_bind (calls_call (Tell.move (.reply n r held off)) (hb _ rfl nofun nofun)) fun _ => Toss.calls_map _ (opens n u)
    refine Toss.calls_mono (Toss.calls_bind (m := a.toNat + l.toNat + b.toNat + z.toNat + f.toNat) look fun s => ?_) (by omega)
    repeat' split
    all_goals first
      | exact other (.audit n) rfl _ (by omega)
      | exact Toss.calls_mono (go _) (by omega)
      | exact Toss.calls_mono (Toss.calls_bind (calls_call _ (ha _)) fun _ => Toss.calls_bind (calls_call _ (hf ..)) fun _ => go _) (by omega)
  · have := h2 nofun
    exact Toss.calls_mono (Toss.calls_map _ look) (by omega)
  · exact absurd rfl hx
def asks (o : F.Q → Bool) : Tell F ι X → Bool | .move y => low ι X o y | .ask _ | .block _ => true | _ => false
def sends (o : F.Q → Bool) : Tell F ι X → Bool | .move y => !low ι X o y | .start .. | .fix .. | .lead _ => true | _ => false
def gates : Tell F ι X → Bool | .move (.pass ..) => true | _ => false
def readsAt (T : (Point G → Option (Val G)) × Written) : (x : Act (upper F)) →
    Prog (Move (Below F D) ⊕ Point G ⊕ Option Piece) (Two Move.Reply (Cell2 G)) (Reply x)
  | .oracle p => (T.1 p).elim (call (R := Two Move.Reply (Cell2 G)) (Sum.inr (Sum.inl p))) pure
  | .move (.base (.inl y)) => (·, []) <$>
      call (R := Two Move.Reply (Cell2 G)) (Sum.inl (Move.base (F := Below F D) (.inl (y, none))))
  | .move (.base (.inr s)) => (fun b : Block => (some b, [])) <$>
      (T.2.1 s).elim (call (R := Two Move.Reply (Cell2 G)) (Sum.inr (Sum.inr s))) pure
  | .move (.start ..) | .move (.audit _) | .move (.coin ..) | .move (.pass ..) | .move (.reply ..) => pure (none, [])
  | .move .look => pure ([], [])
theorem plain_host (x t) : (plain (F := F) (α := α) D name gate nb).host x t = (fun r => (r.1.1, t.1, r.1.2, r.2)) <$>
    (layer (X := Store D G) D name gate nb pledges x t.2.1).serve (plainT name t.1) t.2.2 :=
  congrArg (fun h => _ <$> Prog.serve h _ _) (funext fun y => funext fun _ => by
    rcases y with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl)
theorem passing : Passing := fun G F α D name gate nb o => by
  have lead {c : Move (Below F D) ⊕ Point G ⊕ Option Piece → Bool} (k : Supply D G) (m S) {n} (h : (c (.inl (.coin m.e m.d))).toNat ≤ n) :
      Calls c (plainT (F := F) name k (.lead m) S) n := by
    refine ⟨h, fun _ _ _ => ?_⟩
    dsimp only [Prog.bind]
    split
    exacts [fun _ _ => trivial, trivial]
  refine ⟨⟨readsAt, fun t x hx => ?_, fun T x k hx => ?_⟩, ⟨fun _ => trivial, fun x t hx _ => spends_true ?_, fun _ _ _ => trivial⟩,
    ⟨fun _ => trivial, fun x t hx _ => spends_true ?_, fun _ _ _ => trivial⟩⟩
  · rcases x with ((y | s) | _ | _ | _ | _ | _ | _) | p
    · rfl
    · show (_ <$> Prog.bind (plainT name t.1 (.block s) t.2.2) _) = _
      simp only [plainT, readsAt]
      cases t.2.2.2.1 s <;> rfl
    iterate 6 cases hx
    show (_ <$> Prog.bind (plainT name t.1 (.ask p) t.2.2) _) = _
    simp only [plainT, readsAt]
    cases t.2.2.1 p <;> rfl
  · rcases x with ((y | s) | _ | _ | _ | _ | _ | _) | p
    · exact ⟨hx, le_max_left _ _, fun _ => trivial⟩
    · simp only [readsAt]
      cases T.2.1 s
      exacts [⟨le_max_right _ _, fun _ => trivial⟩, trivial]
    iterate 6 cases hx
    simp only [readsAt]
    cases T.1 p
    exacts [⟨le_max_right _ _, fun _ => trivial⟩, trivial]
  · rw [plain_host]
    refine Toss.calls_map _ (calls_serve (c := asks o) (fun y S => ?_) (layer_calls (a := true) (l := false) (b := false) (g := false)
      (z := false) (f := false) (fun _ => rfl) rfl (fun _ h _ _ => by simpa [asks] using h) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => le_rfl) (fun _ => rfl) hx _ (fun _ => Nat.zero_le _) fun _ => le_rfl) _)
    cases y with
    | move y =>
      cases y
      case pass => exact ⟨le_rfl, fun _ => by dsimp only [Prog.bind]; split; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]⟩
      all_goals exact ⟨le_rfl, fun _ => trivial⟩
    | start j t s => exact ⟨le_rfl, fun _ => trivial⟩
    | ask p => simp only [plainT]; cases S.1 p; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    | fix e d v => simp only [plainT]; split; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    | block s => simp only [plainT]; cases S.2.1 s; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    | last d l => trivial
    | ring s => trivial
    | lead m => exact lead _ _ _ le_rfl
  · rw [plain_host]
    have both (n m : ℕ) (h : n + m ≤ 5) (h1 : (∃ i v, x = .move (.pass i v)) → 2 ≤ n ∧ 1 ≤ m)
        (h2 : (∀ i v, x ≠ .move (.pass i v)) → 5 ≤ n) : Calls (onBelow (!Move.isOra (F := Below F D)
          (Sum.elim (fun y => o y.1) fun _ => false) ·)) ((layer (X := Store D G) D name gate nb pledges x t.2.1).serve
          (plainT name t.1) t.2.2) 5 := by
      refine Toss.calls_mono (calls_serve_two (c := sends o) (d := gates) (n := n) (m := m) (fun y S => ?_)
        (layer_calls (a := false) (l := true) (b := true) (g := true) (z := true) (f := true) (fun _ => rfl) rfl
          (fun _ h _ _ => by simpa [sends] using h) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
          (fun _ _ => Bool.le_true _) (fun _ => rfl) hx _ (fun e => (h1 e).1) h2)
        (layer_calls (a := false) (l := false) (b := false) (g := true) (z := false) (f := false) (fun _ => rfl) rfl
          (fun y _ _ e => by cases y <;> first | rfl | exact absurd rfl (e _ _)) (fun _ _ => rfl) (fun _ _ _ => rfl)
          (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => le_rfl) (fun _ => rfl) hx _ (fun e => (h1 e).2) fun _ => Nat.zero_le _) _) h
      cases y with
      | move y =>
        cases y
        case pass => exact ⟨one_le_two, fun _ => by dsimp only [Prog.bind]; split; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]⟩
        all_goals exact ⟨Nat.le_add_right _ _, fun _ => trivial⟩
      | start j t s => exact ⟨le_rfl, fun _ => trivial⟩
      | ask p => simp only [plainT]; cases S.1 p; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
      | fix e d v => simp only [plainT]; split; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
      | block s => simp only [plainT]; cases S.2.1 s; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
      | last d l => trivial
      | ring s => trivial
      | lead m => exact lead _ _ _ le_rfl
    refine Toss.calls_map _ ?_
    by_cases e : ∃ i v, x = .move (.pass i v)
    · exact both 2 1 (by omega) (fun _ => ⟨le_rfl, le_rfl⟩) fun h => (e.elim fun i e => e.elim fun v e => h i v e).elim
    · exact both 5 0 le_rfl (fun h => absurd h e) fun _ => le_rfl
end MoulinUnaided.Whole.CrsLayer
