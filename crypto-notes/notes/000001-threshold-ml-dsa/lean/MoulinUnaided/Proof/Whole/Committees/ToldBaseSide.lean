import MoulinUnaided.Proof.Shared.NetBase
import MoulinUnaided.Proof.Whole.Committees.LinesNetBase
open _root_.Common Common.Hop Moulin.Engine MoulinUnaided.Whole.DigestLayer.Seeded
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Handed.Side
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open MoulinUnaided.Whole.DigestLayer.Lines (Many Reach on Holds Cross wide widen apart Shares chain_on deed_on)
open _root_.Common (Game Layer Nothing onBelow)
variable {G : Setup} {It Pad Share Long P σ₀ Q α β κ : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {A : P → Codes G It Pad Share Long}
  {Y : Seeded.Says G It} {nb : ℕ} {route : ℕ → Fin (n + 1)} {Λ : Many n R α} {S : ∀ x, Reach B (Λ.σ x)} {Good : ∀ x, Λ.σ x → Prop}
  {view : ∀ x, Λ.σ x → View G It} {Has : ∀ x, Λ.σ x → Party G → Digest G → Prop} {p q : P}

section
variable {σ : Type} {B : Stack G It Pad Share Long σ R} {C : Codes G It Pad Share Long}
variable (B) in
structure Moved (b : Book G It) (x : Turn G It B.Other) (d : Done (chained G It Pad Share Long)) (b' : Book G It) : Prop where
  le : b.Le b'
  rooted : b.Rooted → b'.Rooted
  runs : ∀ y ∈ b'.runs, y ∈ b.runs ∨ d = .started ∧ ∃ j name, x = .start j y.task name ∧ y.named = named B y.task name
theorem moved_of_noting {b : Book G It} {v v' o N x m} (h : Noting C B b v v' o N x m) : Moved B b x m.1 m.2 := by
  refine ⟨h.le, h.rooted, ?_⟩
  cases h with
  | started j t name =>
    exact fun y hy => (List.mem_append.1 hy).imp_right fun h => ⟨rfl, j, name, by rw [List.mem_singleton.1 h]; exact ⟨rfl, rfl⟩⟩
  | next c r ns held y d e d' e' ρ n x =>
    rcases next_cases (A := C) (B := B) (c := c) (j := y.seat) n _ x with e | ⟨_, _, _, e⟩ <;> rw [e] <;> exact fun _ => .inl
  | opened | turned => rcases pad_cases (A := C) (B := B) (b := b) _ with e | ⟨_, _, _, _, _, e⟩ <;> rw [e] <;> exact fun _ => .inl
  | took _ _ _ _ _ _ _ _ _ e => subst e; exact fun _ => .inl
  | _ => exact fun _ => .inl
theorem moved_echo {b b₁ : Book G It} {x j e a m r L} (le : b.Le b₁) (e1 : b₁.sent = b.sent) (e2 : b₁.runs = b.runs)
    (own : b.Owns a.rid) : Moved B b x (b₁.echo C B j e a m r L).1 (b₁.echo C B j e a m r L).2 :=
  have le' := le.trans (echo_le (A := C) (B := B) (j := j) (r := r) e a m L)
  ⟨le', fun hb z hz => ((List.mem_cons.1 hz).elim (fun e => e ▸ own) fun h => hb z (e1 ▸ h)).mono le', fun _ hy => .inl (e2 ▸ hy)⟩
theorem holds_rid (b : Seeded.Book G It) (y L) : (holds Y b y L).rid = y.2.2.2.rid := by unfold holds; split <;> rfl
theorem moved_note (b : Seeded.Book G It) (v v' o N x) :
    Moved B b.1 x.bare (note C B Y b v v' o N x).1 (note C B Y b v v' o N x).2.1 := by
  have idle : Moved B b.1 x.bare .nothing b.1 := ⟨.refl _, id, fun _ => .inl⟩
  have own {r j y} (b' : Seeded.Book G It) (L) (h : b.1.through v r j = some y) : b.1.Owns (holds Y b' y L).rid :=
    ⟨_, (of_through h).2.1.trans (congrArg _ (holds_rid ..).symm)⟩
  cases x with
  | net r j x =>
    simp only [note]
    rcases o with _ | o; · exact idle
    rcases h : b.1.through v r j with _ | y; · exact idle
    simp only [Option.bind_some]
    split_ifs with h1 h2
    · exact moved_of_noting (Noting.opened (A := C) (v' := v') (o := some o) (N := N) r j x y h2 h h1)
    · exact idle
    · rcases later y.2.1.task j (v'.items r j).length with _ | e
      exacts [idle, moved_echo (.refl _) rfl rfl (own _ _ h)]
  | relay r j l g last x =>
    simp only [note]
    rcases h : b.1.through v r j with _ | y; · exact idle
    simp only [Option.elim_some]
    split_ifs
    · exact moved_echo { Book.Le.refl b.1 with held := List.subset_cons_self _ _ } rfl rfl (own _ _ h)
    · exact ⟨{ Book.Le.refl b.1 with held := List.subset_cons_self _ _ }, id, fun _ => .inl⟩
  | _ => exact moved_of_noting (noting (A := C) (v := v) (v' := v') o N _)
theorem eq_start {O : Type} {x : Seeded.Turn G It O} {j t name} (h : x.bare = .start j t name) : x = .start j t name := by
  cases x <;> cases h; rfl
end
theorem moved_of_passing {I : Type} {Γ : Game I R α} {B : Stack G It Pad Share Long Γ.σ R} {C : Codes G It Pad Share Long} {view x off}
    {z : (Seeded.Book G It × Γ.σ) × Tab Γ.V} {r} (hr : r ∈ (Seeded.passing (B := B) C Y nb view x off z).support) :
    Moved B z.1.1.1 x.bare r.1.2 r.2.1.1.1 := by
  rcases Seeded.of_passing hr with ⟨-, rfl⟩ | ⟨y, hd, o, -, N, rfl⟩
  exacts [⟨.refl _, id, fun _ => .inl⟩, moved_note ..]

section
variable {σ : Type} (C : Codes G It Pad Share Long) (U : Reach B σ)
theorem aim_on (b : Seeded.Book G It) (v y) : aim C (on B U) Y b v y = aim C B Y b v y := by
  cases y <;> simp only [aim, chain_on, Lines.aim_on]
theorem note_on (b : Seeded.Book G It) (v v' o N y) : note C (on B U) Y b v v' o N y = note C B Y b v v' o N y := by
  cases y <;> simp only [note, Lines.note_on, Book.echo, Book.pad, chain_on] <;> rfl
theorem pass_on (y off b) : Seeded.layer C B Y nb (.pass y off) b = Seeded.layer C (on B U) Y nb (.pass y off) b := by
  simp only [Seeded.layer, deed_on, note_on]
  refine congrArg _ (funext fun v => ?_)
  cases b.1.deed C B nb v off y.bare <;> rfl
end

section
variable (B A Y nb route Λ S)
inductive Call (n : ℕ) (B : Stack G It Pad Share Long σ₀ R)
  | pass (x : Fin (n + 1)) (y : Seeded.Turn G It B.Other) (off : Dealt) | book (x : Fin (n + 1)) | free (y : Q)
abbrev Call.Reply : Call n B → Type
  | .pass .. => (Option B.Out × Seeded.Book G It) × Done (chained G It Pad Share Long) | .book _ => Seeded.Book G It × View G It | .free y => Option (R y)
def Call.isOra : Call n B → Bool | .free y => B.free y | _ => false
def Admits (p : P) (b : Fin (n + 1) → Book G It) (x : Fin (n + 1)) (y : Seeded.Turn G It B.Other) : Prop :=
  Lines.Admits B A route p b x y.bare
abbrev St (G : Setup) (It : Type) (Λ : Many n R α) := (x : Fin (n + 1)) → Seeded.Book G It × Λ.σ x
def host {Q' : Type} {R' : Q' → Type} (serve : ∀ x (y : Q), Λ.σ x → Prog Q' R' (R y × Λ.σ x)) (p : P) :
    (y : Call n B) → St G It Λ → Prog Q' R' (y.Reply × St G It Λ) :=
  let line (x : Fin (n + 1)) (y : Seeded.Call B) (s : St G It Λ) : Prog Q' R' (y.Reply × St G It Λ) :=
    (fun r => (r.1.1, Function.update s x (r.1.2, r.2))) <$> (ofCoins (Seeded.layer (A p) B Y nb y (s x).1)).serve (serve x) (s x).2
  fun | .pass x y off, s => if Admits B A route p (s · |>.1.1) x y then
          (fun r => ((r.1.1, widen x r.1.2), r.2)) <$> line x (.pass y off) s else pure (((none, (s x).1), .nothing), s)
      | .book x, s => line x .book s
      | .free y, s => line 0 (.free y) s
def start : St G It Λ := fun x => ((.empty, fun _ => []), Λ.init x)
abbrev game : Layer (P × Unit) (Call.Reply (n := n) B) (Fin (n + 1) × α) P Nothing Bool where
  σ := P × St G It Λ
  Z := Λ.Z
  V := Λ.V
  ν := Λ.ν
  first p := pure ((p, ()), p, start Λ)
  host y s := (fun r => (r.1, s.1, r.2)) <$> host B A Y nb route Λ Λ.host s.1 y s.2
  last _ _ := pure true
abbrev net : Net G (chained G It Pad Share Long) (P × Unit) (Call.Reply (n := n) B) where
  Q := Fin (n + 1) × Seeded.Turn G It B.Other
  μ := P
  R _ := Option B.Out × Seeded.Book G It
  free := Call.isOra B
  notes i := i.1
  ring no := wide (.ofNat (n + 1) no) (B.ring (no / (n + 1)))
  aim y p := (fun z : Seeded.Book G It × View G It => (aim (A p) B Y z.1 z.2 y.2).map fun a =>
    ⟨wide y.1 a.run, a.seat, apart y.1 a.task, a.step⟩) <$> Coin.call (Call.book y.1)
  go y off p := (·, p) <$> Coin.call (Call.pass y.1 y.2 off)
def sight : Sight (net (n := n) B A Y) (P × St G It Λ) :=
  let one (p : P) (x : Fin (n + 1)) := Seeded.sight (I := Unit) (A p) Y (on B (S x))
  { logged := fun z i e d y => ∃ x, (one z.2.1 x).logged ((), z.2.2 x) i e d y
    sealed := fun z d i j => ∑ x, (one z.1 x).sealed (z.2 x) d i j
    refit := fun y t k π r => let o := (one r.2.1 y.1).refit y.2 t k π (r.1, r.2.2 y.1); (o.1, r.2.1, Function.update r.2.2 y.1 o.2) }
end

variable (B A Y nb route Λ) in
abbrev starting (p : P) : Game (P × Unit) (Call.Reply (n := n) B) (Fin (n + 1) × α) :=
  { game B A Y nb route Λ with first := fun _ => (game B A Y nb route Λ).first p }
variable {s : St G It Λ} {T : Tab Λ.V}
theorem law_line (x : Fin (n + 1)) {γ : Type} (f : β × Seeded.Book G It → γ) (y : Coin.Prog Q R (β × Seeded.Book G It)) :
    ((lazyT Λ.ν (raise ((fun r => (r.1, q, r.2)) <$> (fun r => (f r.1, Function.update s x (r.1.2, r.2))) <$>
      (ofCoins y).serve (Λ.host x) (s x).2)) T).map fun r => (r.1.1, r.1.2, r.2)) =
    (run (Λ.at x) y ((s x).2, T)).map fun r => (f r.1, (q, Function.update s x (r.1.2, r.2.1)), r.2.2) := by
  rw [run_eq]
  simp only [raise_map, lazyT_map, PMF.map_comp]; rfl
variable (hB : ∀ x, (on B (S x)).Lawful (Λ.at x) (Good x) (view x) (Has x))
include hB
theorem law_pass_lines (x y off) : (starting B A Y nb route Λ p).law (.pass x y off) ((q, s), T) =
    if Admits B A route q (s · |>.1.1) x y then (Seeded.passing (Λ := Λ.at x) (B := on B (S x)) (A q) Y nb (view x) y off (s x, T)).map fun r =>
      ((r.1.1, widen x r.1.2), (q, Function.update s x r.2.1), r.2.2)
    else .pure (((none, (s x).1), .nothing), (q, s), T) := by
  rw [Game.law]
  dsimp only [host]
  split_ifs
  · rw [← Seeded.law_pass (hB x) (fun _ _ => pure true), Seeded.law_atop, PMF.map_comp, ← pass_on, run_eq]
    simp only [raise_map, lazyT_map, PMF.map_comp]; rfl
  · simp only [map_pure]; exact PMF.pure_map ..
theorem law_book_lines (x) : (starting B A Y nb route Λ p).law (.book x) ((q, s), T) = .pure (((s x).1, view x (s x).2), (q, s), T) := by
  refine (law_line x Prod.fst _).trans ?_
  rw [Seeded.layer, run_map, (hB x).look, PMF.pure_map, PMF.pure_map]
  simp only [Prod.mk.eta, Function.update_eq_self]
theorem law_free_lines (y) : ∀ r ∈ ((starting B A Y nb route Λ p).law (.free y) ((q, s), T)).support, r.2.1 = (q, s) := by
  intro r hr
  have e : (starting B A Y nb route Λ p).law (.free y) ((q, s), T) = _ := law_line 0 Prod.fst (Seeded.layer (A q) B Y nb (.free y) (s 0).1)
  rw [e] at hr
  obtain ⟨r', h, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have := Seeded.law_free (A := A q) (S := Y) (nb := nb) (hB 0) (fun _ _ => pure true) y (s 0, T) _
    (by rw [Seeded.law_atop]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨r', h, rfl⟩)
  dsimp only at this ⊢
  rw [this, Function.update_eq_self]
theorem goes_lines (u : P) (x y off) : (net (n := n) B A Y).goes (Pairwise.below (starting B A Y nb route Λ p)) 0 (x, y) off (u, (q, s), T) =
    if Admits B A route q (s · |>.1.1) x y then (Seeded.passing (Λ := Λ.at x) (B := on B (S x)) (A q) Y nb (view x) y off (s x, T)).map fun r =>
      ((r.1.1, widen x r.1.2), u, (q, Function.update s x r.2.1), r.2.2)
    else .pure (((none, (s x).1), .nothing), u, (q, s), T) := by
  show PMF.map _ (run (starting B A Y nb route Λ p) ((·, u) <$> Coin.call (Call.pass x y off)) ((q, s), T)) = _
  rw [run_map, run_call, law_pass_lines hB, PMF.map_comp]
  split_ifs
  exacts [PMF.map_comp .., PMF.pure_map ..]
theorem grows_lines (y) : ∀ r ∈ ((starting B A Y nb route Λ p).law y ((q, s), T)).support,
    r.2.1.1 = q ∧ ∀ x, (s x).1.1.Le (r.2.1.2 x).1.1 := by
  intro r hr
  cases y with
  | pass x y off =>
    rw [law_pass_lines hB] at hr
    split_ifs at hr
    · obtain ⟨r', h, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      replace h := moved_of_passing h
      refine ⟨rfl, fun x' => ?_⟩
      by_cases e : x' = x
      · subst e; simpa using h.le
      · simpa [e] using Book.Le.refl _
    · cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨rfl, fun _ => .refl _⟩
  | book x => rw [law_book_lines hB] at hr; cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨rfl, fun _ => .refl _⟩
  | free y => rw [law_free_lines hB y r hr]; exact ⟨rfl, fun _ => .refl _⟩
end MoulinUnaided.Whole.DigestLayer.Handed.Side
