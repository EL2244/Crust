import RobustTables.Proof.Luck.Frames

/-! # The first order -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal
namespace Frame
section General
variable {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {post : α → Prop}
theorem Walks.via {c : Prog Q R α} (w : Walks (fun _ => True) post c) (h : (x : Q) → Prog Q' R' (R x)) : Walks (fun _ => True) post (c.via h) := by
  induction c with
  | ret a => exact w
  | draw l k ih => exact fun b => ih b (w b)
  | ask x k ih => exact (Walks.any (h x)).seq fun r => ih r (w.2 r)
theorem Walks.serve {c : Prog Q R α} (w : Walks (fun _ => True) post c) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Walks (fun _ => True) (fun r => post r.1) (c.serve h s) := by
  induction c generalizing s with
  | ret a => exact w
  | draw l k ih => exact fun b => ih b (w b) s
  | ask x k ih => exact (Walks.any (h x s)).seq fun r => ih r.1 (w.2 _) r.2
end General
variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ) (key : Key)
theorem book_key (B : Book p) : Walks (fun _ => True) (fun r => ∀ k, r.1 = some k → r.2.key = some k) (Book.step C C' Q .key B) := by
  unfold Book.step
  split
  · rename_i k e; exact .pure fun k' e' => e.trans e'
  · exact .ite (fun _ => .pure fun _ e => nomatch e) fun _ => (Walks.any _).map fun _ _ e => e
theorem move_key (named) (s : X.State) : Walks (fun _ => True) (fun r => ∀ k, r.1.1 = some k → r.2.2.1.desk.book.key = some k)
    (host C C' Q key (.inr (.late (.call .key named))) s) := by
  obtain ⟨F, W, V⟩ := s
  have st : Walks (fun _ => True) (fun r => ∀ k, r.1.1 = some k → r.2.1.desk.book.key = some k) (step C C' Q key (.call .key named) (W, V)) :=
    .ite (fun _ => Walks.bind (((book_key C C' Q W.desk.book).serve _ V).via _) fun y hy => .pure hy) fun _ => .pure fun _ e => nomatch e
  exact Walks.bind (st.via _) fun y hy => .pure hy
end Frame
open Frame

theorem start_of (hk : Sound.Keeps) : Start := by
  intro p X C C' Q ε key Z g H ν fine r hr k e
  have s0 : Sane C key (({}, {}, {}) : X.State) := (hk p X C C' Q ε key g fine).1
  obtain ⟨a, same, -⟩ := close_order hk fine _ _ s0 r hr
  have keyed : r.2.2.1.2.1.desk.book.key = some k := by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨y₁, h₁, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨y₀, h₀, h₁⟩ := mem_lawWith_seq.1 h₁
    have b₀ := goes_walks (n := fun _ => True) (c := fun _ _ => True) (e := fun _ => True) (N := ({ own := Z.start } : X.Net Z.σ))
      (Q := Q) (g := g) (H := H) (ν := ν) hk fine (walks_late (.call .key fun _ => {})) (({}, {}, {}), fun _ => none) s0 y₀ h₀
    obtain ⟨w₁, g₁, h₁⟩ := mem_lawWith_seq.1 h₁
    obtain rfl := mem_lawWith_pure.1 h₁
    obtain ⟨w₂, g₂, hy⟩ := mem_lawWith_seq.1 hy
    obtain rfl := mem_lawWith_pure.1 hy
    have b₁ := goes_tell (n := fun _ => True) (c := fun _ _ => True) (e := fun _ => True) hk fine _ _ _ b₀.sane w₁ g₁
    have b₂ := goes_naming (n := fun _ => True) (c := fun _ _ => True) (e := fun _ => True) hk fine none trivial _ _ b₁.sane w₂ g₂
    refine b₂.later.key k (b₁.later.key k ?_)
    rw [signers, play, lawWith_call] at h₀
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h₀
    exact (move_key C C' Q key _ _).ends _ w hw k e
  have roots (b) : r.2.1.roots b = (fun _ => none, fun _ => none) := same b fun _ e => nomatch e
  refine ⟨a.sane.key k keyed, ⟨a.sane, by rw [keyed]; simp, a.holds fun _ _ _ h => (nomatch h), fun b => ?_⟩,
    fun y _ => a.front.1 (some y) fun m => (nomatch m), fun b _ => ?_, fun b _ => roots b,
    fun z m _ t => (a.known z m (fun e => nomatch e) t).resolve_left fun h => h rfl, fun y h => (nomatch h), le_rfl, Nat.zero_le _⟩
  · rw [roots b]; exact fun _ _ _ h => nomatch h
  · exact (a.front.2 b).resolve_right (by rintro ⟨K, ⟨S, e⟩, -⟩; cases e)

end RobustTables.Luck
