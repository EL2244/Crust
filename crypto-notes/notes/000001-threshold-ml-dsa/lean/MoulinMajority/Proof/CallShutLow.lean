import MoulinMajority.Proof.CallShutShow
open MoulinMajority.Linking
noncomputable section
namespace MoulinMajority.ByteBlame.Road.Cells
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch MoulinMajority.Byte
open Moulin.Engine (nth)
variable {G : Setup} {α β ι : Type} {g : Fix'} {s₀ : HiddenStore G} {k : Kit G} {Rel : HiddenStore G → HiddenStore G → Prop}

variable (g k Rel s₀) in
def Along (p : Low G β) (Q : β → HiddenStore G → Prop) : Prop := ∀ σ : Low' G, Rel s₀ σ.2.1 →
  At g (fun r => r.2.1 = σ.1 ∧ Rel σ.2.1 r.2.2.1 ∧ Q r.1 r.2.2.1) (p.serve (Linking.low k) σ)
variable (Rel) in
structure Order : Prop where (trans : ∀ a b c, Rel a b → Rel b c → Rel a c) (refl : ∀ a b, Rel a b → Rel b b)
theorem up_order : Order (Up (G := G) g) := ⟨fun _ _ _ => Up.trans, fun _ _ h => .refl h.clean⟩
theorem wider_order : Order (Wider (G := G)) :=
  ⟨fun _ _ _ => Wider.trans, fun _ _ h => ⟨rfl, rfl, rfl, rfl, List.prefix_rfl, h.long, h.one⟩⟩
theorem low_at {x : SecretCall G} {σ : Low' G} {P : x.Reply → HiddenStore G → Prop} (h : At (onCells g) (fun r => P r.1 r.2) (Linking.plain k σ.2.1 x)) :
    At g (fun r => r.2.1 = σ.1 ∧ P r.1 r.2.2.1) ((safely x).serve (Linking.low k) σ) := by
  rw [safely, serve_one]
  exact at_map (at_cell g (at_map (h.mono fun _ u => ⟨rfl, u⟩)))
theorem Along.mono {p : Low G β} {Q Q' : β → HiddenStore G → Prop} (h : Along g s₀ k Rel p Q) (u : ∀ b s, Q b s → Q' b s) :
    Along g s₀ k Rel p Q' := fun σ r => (h σ r).mono fun _ e => ⟨e.1, e.2.1, u _ _ e.2.2⟩
theorem along_sec {x : SecretCall G} {Q : x.Reply → HiddenStore G → Prop}
    (h : ∀ s, Rel s₀ s → At (onCells g) (fun r => Rel s r.2 ∧ Q r.1 r.2) (Linking.plain k s x)) : Along g s₀ k Rel (safely x) Q :=
  fun σ r => low_at (P := fun y s => Rel σ.2.1 s ∧ Q y s) (h _ r)
variable (O : Order Rel)
include O
theorem along_pure {b : β} {Q : β → HiddenStore G → Prop} (h : ∀ s, Q b s) : Along g s₀ k Rel (pure b) Q :=
  fun _ r => at_pure ⟨rfl, O.refl _ _ r, h _⟩
theorem along_bind {p : Low G α} {f : α → Low G β} {P : α → HiddenStore G → Prop} {Q : α → β → HiddenStore G → Prop} (h : Along g s₀ k Rel p P)
    (h' : ∀ a, Along g s₀ k Rel (f a) (Q a)) (keep : ∀ a s s', Rel s s' → P a s → P a s') :
    Along g s₀ k Rel (p >>= f) fun b s => ∃ a, P a s ∧ Q a b s := fun σ r => by
  rw [serve_bind']
  exact at_bind (h σ r) fun x e => (h' x.1 x.2 (O.trans _ _ _ r e.2.1)).mono fun y e' =>
    ⟨e'.1.trans e.1, O.trans _ _ _ e.2.1 e'.2.1, x.1, keep _ _ _ e'.2.1 e.2.2, e'.2.2⟩
omit O in
theorem along_map {p : Low G α} {f : α → β} {Q : β → HiddenStore G → Prop} (h : Along g s₀ k Rel p fun a => Q (f a)) :
    Along g s₀ k Rel (f <$> p) Q := fun σ r => by rw [Mch.serve_map]; exact at_map (h σ r)
theorem along_seq {γ : Type} {p : Low G α} {q : Low G β} {f : α → β → γ} {P : α → HiddenStore G → Prop} {Q : β → HiddenStore G → Prop}
    (h : Along g s₀ k Rel p P) (h' : Along g s₀ k Rel q Q) (keep : ∀ a s s', Rel s s' → P a s → P a s') :
    Along g s₀ k Rel (f <$> p <*> q) fun c s => ∃ a b, c = f a b ∧ P a s ∧ Q b s :=
  (along_bind O (p := f <$> p) (P := fun c s => ∃ a, c = f a ∧ P a s) (Q := fun c x s => ∃ b, x = c b ∧ Q b s)
    (along_map (h.mono fun a _ u => ⟨a, rfl, u⟩)) (fun _ => along_map (h'.mono fun b _ u => ⟨b, rfl, u⟩))
    fun _ _ _ r ⟨a, e, u⟩ => ⟨a, e, keep _ _ _ r u⟩).mono fun _ _ ⟨_, ⟨a, e, u⟩, b, e', v⟩ => ⟨a, b, e ▸ e', u, v⟩
theorem along_mapM {f : ι → Low G α} {Q : ι → α → HiddenStore G → Prop} (l : List ι) (h : ∀ i ∈ l, Along g s₀ k Rel (f i) (Q i))
    (keep : ∀ i a s s', Rel s s' → Q i a s → Q i a s') :
    Along g s₀ k Rel (l.mapM f) fun out s => List.Forall₂ (fun i a => Q i a s) l out := by
  induction l with
  | nil => exact along_pure O fun _ => .nil
  | cons i l ih =>
    rw [List.mapM_cons]
    refine (along_bind O (h i List.mem_cons_self) (Q := fun a out s => ∃ o, out = a :: o ∧ List.Forall₂ (fun i a => Q i a s) l o)
      (fun a => along_map (f := (a :: ·)) ((ih fun j m => h j (List.mem_cons_of_mem _ m)).mono fun o _ u => ⟨o, rfl, u⟩)) (keep i)).mono
      fun _ _ ⟨a, u, o, e, v⟩ => e ▸ .cons u v
omit O
theorem at_index {R : ι → α → Prop} {l : List ι} {out : List α} (h : List.Forall₂ R l out) {n : ℕ} (hn : n < l.length) (d : α) :
    R l[n] (out.getD n d) := by
  have e := h.length_eq
  rw [List.getD_eq_getElem _ _ (e ▸ hn)]; exact h.get hn (e ▸ hn)
variable (L : Lawful g)
include L
theorem along_any {x : SecretCall G} (hx : ∀ n l, x ≠ .disclose n l) : Along g s₀ k (Up g) (safely x) fun _ _ => True := along_sec fun s r => by
  have e : Linking.plain k s x = s.answer k x := by cases x <;> first | rfl | exact (hx _ _ rfl).elim
  exact e ▸ (at_up L r.clean x hx).mono fun _ u => ⟨u, trivial⟩
omit L in
theorem arced_later {s s' : HiddenStore G} {l : Link G} {n i j a} (h : Arced g s l n i j a) (r : Later g s s') : Arced g s' l n i j a :=
  fun u hu b => (h u hu b).imp fun v e => ⟨by
    have := e.1; revert this; rcases (l.streamId i j u b).input with _ | y
    exacts [id, r.stands _ _ _ _], e.2⟩
theorem along_arc (l : Link G) (o i j : Party G) : Along g s₀ k (Up g) (l.streamsFor o i j) fun a s =>
    o ∈ l.task.partners l.party → l.runs o < s₀.names.length → Arced g s l (l.runs o) i j a := by
  let Q (u : Use) (h : Bool) (y : Drawn) (s : HiddenStore G) : Prop := u ≠ .online → o ∈ l.task.partners l.party → l.runs o < s₀.names.length →
    ∃ v : Stream, (l.streamId i j u h).input.elim (v = 0) (fun y => Stands g s (l.runs o) y.1 y.2 v) ∧ ∀ n : Fin (2 ^ 21), y n = v.draw (modulus h) n
  have keep (u h y s s') (r : Up g s s') (e : Q u h y s) : Q u h y s' := fun a b c => (e a b c).imp fun v e => ⟨by
    have := e.1; revert this; rcases (l.streamId i j u h).input with _ | y
    exacts [id, r.later.stands _ _ _ _], e.2⟩
  have one (u : Use) (h : Bool) : Along g s₀ k (Up g) (if u = .online then safely (.onlinePad (l.keys o) [l.sid, l.task.part i, l.task.part j] h)
      else if o ∈ l.task.partners l.party then safely (.draws (l.runs o) (l.streamId i j u h)) else pure 0 : Low G Drawn) (Q u h) := by
    split_ifs with a b
    · exact (along_any L fun _ _ e => by cases e).mono fun _ _ _ n => (n a).elim
    · exact along_sec fun s r => (at_spot (k := k) L r.clean _ _).mono fun _ e => ⟨e.1, fun _ _ c => e.2 (c.trans_le r.later.names.length_le)⟩
    · exact along_pure up_order fun _ _ n => (b n).elim
  refine along_map (f := fun v u => List.getD v (uses.idxOf u) 0) ((along_mapM up_order uses
    (fun u _ => along_seq up_order (one u false) (one u true) (keep u false)) fun u a s s' r ⟨x, y, e, e1, e2⟩ =>
      ⟨x, y, e, keep _ _ _ _ _ r e1, keep _ _ _ _ _ r e2⟩).mono fun out s all a b u hu h => ?_)
  have lt : uses.idxOf u < uses.length := List.idxOf_lt_length_of_mem (Finset.mem_toList.2 (mem_univ u))
  obtain ⟨x, y, e, e1, e2⟩ := at_index all lt 0
  rw [List.getElem_idxOf] at e1 e2
  cases h
  · exact (e1 hu a b).imp fun v e' => ⟨e'.1, fun n => by rw [if_neg nofun]; dsimp only; rw [e]; exact congrArg (Nat.cast : ℕ → Moulin.Fp) (e'.2 n)⟩
  · exact (e2 hu a b).imp fun v e' => ⟨e'.1, fun n => by rw [if_pos rfl]; dsimp only; rw [e]; exact congrArg (Nat.cast : ℕ → Fq) (e'.2 n)⟩
omit L
theorem along_shows (l : List ι) (n : ι → ℕ) (fx : ι → List Disclosure) :
    Along g s₀ k Wider (List.flatten <$> l.mapM fun i => safely (.disclose (n i) (fx i))) fun r s =>
      (∀ i ∈ l, n i < s₀.names.length) → ∃ x, List.Forall₂ (fun i => Shows s (n i)) l x ∧ r = x.flatten :=
  along_map ((along_mapM wider_order (f := fun i => safely (.disclose (n i) (fx i))) (Q := fun i y s => n i < s₀.names.length → Shows s (n i) y) l
    (fun i _ => along_sec fun s r => (at_show (k := k) r (n i)).mono fun _ e => ⟨e.1, fun c => e.2 (r.names ▸ c)⟩)
    fun _ _ _ _ r e c => r.shows (e c)).mono fun out s all b => ⟨out, ((List.forall₂_and_left l out).2 ⟨b, all⟩).imp fun _ _ e => e.2 e.1, rfl⟩)
end MoulinMajority.ByteBlame.Road.Cells
