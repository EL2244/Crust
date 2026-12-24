import RobustTables.Proof.Luck.FramesNet

/-! # What each order leaves -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal
namespace Frame
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {Z : X.Cheats} {ε : ℝ} {g : X.Fixed} {H : Bytes → Out} {ν : Shares → PMF Pair}
variable {n : Option Item → Prop} {c : Name → Finset Name → Prop} {e : X.Early → Prop} {α : Type}

theorem walks_judged (j : p.Party) (y : X.Fore ⊕ X.Aft) : Walks (Allowed C n c e) (fun _ => True) (judged j y) := by
  cases y
  exacts [walks_play (x := .judge ..) trivial, walks_late _]
theorem walks_honest (j : p.Party) (r : X.Round) (ok : ∀ b K, r = .opens b K → c b K) : Walks (Allowed C n c e) (fun _ => True) (r.honest j) := by
  cases r with
  | opens b K =>
    refine (walks_play (x := .pass j b K) (ok b K rfl)).seq fun _ => Walks.seq (Walks.mapM fun a _ => ?_) fun _ =>
      Walks.seq (Walks.mapM fun a _ => ?_) fun _ => .pure trivial
    · exact (walks_play (x := .hold ..) trivial).seq fun _ => (walks_play (x := .commit ..) trivial).map fun _ => trivial
    · exact (walks_play (x := .audit ..) trivial).map fun _ => trivial
  | sums K s => exact (Walks.mapM fun a _ => (walks_play (x := .sums ..) trivial).map fun _ => trivial).map fun _ => trivial
  | lock b => exact walks_play (x := .lock ..) trivial
  | single a => exact walks_play (x := .single ..) trivial
  | lanes => exact walks_late _
  | places => exact walks_late _
  | sign => exact (walks_judged j _).seq fun _ => (walks_late _).seq fun _ => .pure trivial
  | _ => exact (walks_late _).map fun _ => trivial
theorem walks_notice (j : p.Party) (x : X.Notice) : Walks (Allowed C n c e) (fun _ => True) (x.honest j) := by
  cases x with
  | ready b =>
    refine (walks_play (x := .ready ..) trivial).seq fun _ => Walks.forM fun y _ => ?_
    cases y <;> first | exact walks_play (x := .hold ..) trivial | exact .pure trivial
  | _ => exact (walks_late _).map fun _ => trivial

variable (hk : Sound.Keeps) (fine : X.Fine C C' ε)
include hk fine
theorem goes_aloud (x : Call p) (N : X.Net Z.σ) : Goes C key n c e C' Q (ahead H ν g) (aloud Z x N) N (·.2) :=
  (goes_walks hk fine (walks_late _)).bind fun _ => (goes_tell hk fine _ N).bind fun _ => .pure rfl rfl
theorem goes_naming (y : Option Item) (ok : n y) (N : X.Net Z.σ) : Goes C key n c e C' Q (ahead H ν g) (naming Z y N) N (·.2) :=
  (goes_tell hk fine _ N).bind fun _ => (goes_walks hk fine (walks_play (x := .name ..) ok)).bind fun _ => .pure rfl rfl
theorem goes_making (y : Item) (N : X.Net Z.σ) : Goes C key n c e C' Q (ahead H ν g) (making Z y N) N id := by
  cases y with
  | coin a => exact .map (goes_aloud hk fine _ N)
  | _ => exact (goes_tell hk fine _ N).bind fun _ => .map (goes_aloud hk fine _ _)
theorem goes_make (l : List Item) (ok : ∀ y ∈ l, n (some y)) (s : (Name → X.R.Slot) × X.Net Z.σ) :
    Goes C key n c e C' Q (ahead H ν g) (l.foldlM (fun (s : (Name → X.R.Slot) × X.Net Z.σ) y => do
      let (t, N) ← naming Z (some y) (← making Z y s.2); pure (fun a => if y = .attempt a then t else s.1 a, N)) s) s.2 (·.2) := by
  induction l generalizing s with
  | nil => exact .pure rfl rfl
  | cons y l ih =>
    rw [List.foldlM_cons]
    exact Goes.bind (f := (·.2)) ((goes_making hk fine y s.2).bind fun N => (goes_naming hk fine _ (ok y (by simp)) N).bind fun _ => .pure rfl rfl)
      fun s => ih (fun y hy => ok y (by simp [hy])) s
omit hk fine in
theorem Goes.reroot {h : Host X} {A : X.Player α} {N : X.Net Z.σ} {f : α → X.Net Z.σ} (a : Goes C key n c e C' Q h A N f) :
    Goes C key n c e C' Q h A N fun x => { f x with roots := N.roots } := fun u s r hr =>
  let b := a u s r hr; ⟨b.sane, b.later, b.grown, b.front, b.heard, b.holds, b.known, rfl⟩
theorem goes_round (S : Finset p.Party) (r : X.Round) (ok : ∀ b K, r = .opens b K → c b K) (N : X.Net Z.σ) :
    Goes C key n c e C' Q (ahead H ν g) (network C Z (.inr (.round S r)) N) N fun x => { x.2 with roots := N.roots } := by
  refine (goes_walks hk fine (Walks.each fun j => .ite (fun _ => walks_honest j r ok) fun _ => .pure trivial)).bind fun h =>
    (goes_tell hk fine _ N).reroot.bind fun y => .pure ?_ rfl
  cases r <;> rfl
omit hk fine in
theorem roots_round (S : Finset p.Party) (r : X.Round) (N : X.Net Z.σ) : Walks (fun _ => True)
    (fun x => (∀ b, r ≠ .lock b → x.2.roots b = N.roots b) ∧ ∀ b, r = .lock b → (x.2.roots b).2 = x.2.asked) (network C Z (.inr (.round S r)) N) := by
  refine (Walks.any _).seq fun h => Walks.bind (post := fun y => y.2.roots = N.roots) ((Walks.any _).map fun _ => rfl) fun y hy => .pure ?_
  cases r with
  | lock b =>
    refine ⟨fun b' ne => ?_, fun b' eq => ?_⟩
    · rw [← hy]; exact update_of_ne (by rintro rfl; exact ne rfl) _ _
    · cases eq; show (update y.2.roots b (_, y.2.asked) b).2 = y.2.asked; rw [update_self]
  | _ => exact ⟨fun _ _ => by rw [← hy], fun _ eq => nomatch eq⟩

/-- The points that an order names, the sets that it chooses, and the cells that it forms. -/
def naming' : Bytes ⊕ X.Order → Option Item → Prop | .inr .key, y => y = none | .inr (.make b), y => ∃ z ∈ X.items b, y = some z | _, _ => False
def choosing : Bytes ⊕ X.Order → Name → Finset Name → Prop := fun x b K => ∃ S, x = .inr (.round S (.opens b K))
def forming : Bytes ⊕ X.Order → X.Early → Prop := fun x z => x = .inr (.early z)
theorem goes_order (x : Bytes ⊕ X.Order) (N : X.Net Z.σ) (hx : ∀ S r, x ≠ .inr (.round S r)) :
    Goes C key (naming' x) (choosing x) (forming x) C' Q (ahead H ν g) (network C Z x N) N Prod.snd := by
  have still {γ : Type} {A : X.Player γ} {N : X.Net Z.σ} (w : Walks (Allowed C (naming' x) (choosing x) (forming x)) (fun _ => True) A) :
      Goes C key (naming' x) (choosing x) (forming x) C' Q (ahead H ν g) A N fun _ => N := goes_walks hk fine w
  rcases x with z | x
  · exact .map (still (.call (R := Two (fun _ => Out) (Firm.Move.Reply (X := X))) (x := .inl z) trivial))
  cases x with
  | round S r => exact (hx S r rfl).elim
  | key => exact (goes_aloud hk fine _ N).bind fun y => (goes_naming (n := naming' (.inr .key)) hk fine none rfl y.2).bind fun _ => .pure rfl rfl
  | make b => exact goes_make hk fine (X.items b) (fun y hy => show ∃ z ∈ X.items b, some y = some z from ⟨y, hy, rfl⟩) (fun _ => default, N)
  | early z => exact .map (still (walks_play (x := .ask z) fun _ => rfl))
  | settle b K =>
    refine (goes_tell hk fine _ N).bind fun y => ?_
    dsimp only; split
    · exact (still (walks_play (x := .spoil b) trivial)).bind fun _ => .pure rfl rfl
    · exact .pure rfl rfl
  | notice S y => exact (still (Walks.forM fun j _ => walks_notice j y)).bind fun _ => goes_tell hk fine _ N
  | account S y =>
    refine (still (Walks.each fun j => .ite (fun _ => (walks_judged j _).map fun _ => trivial) fun _ => .pure trivial)).bind fun _ =>
      (goes_tell hk fine _ N).bind fun r => .map (still (Walks.each fun j => .ite (fun _ => ?_) fun _ => .pure trivial))
    cases r.1 j
    exacts [.pure trivial, .ite (fun _ => (walks_judged j _).map fun _ => trivial) fun _ => .pure trivial]
  | pair => exact (still (walks_late _)).bind fun _ => (goes_tell hk fine _ N).bind fun _ => .pure rfl rfl
  | _ => exact .map (still (walks_late _))
theorem close_order (x : Bytes ⊕ X.Order) (σ : St Z) (s : Sane C key σ.2.1) : ∀ r ∈ (onOrder C C' Q key Z (ahead H ν g) x σ).support,
    Close C key (naming' x) (choosing x) (forming x) σ ({ r.2.1 with roots := σ.1.roots }, r.2.2) ∧
      (∀ b, (∀ S, x ≠ .inr (.round S (.lock b))) → r.2.1.roots b = σ.1.roots b) ∧ ∀ S b, x = .inr (.round S (.lock b)) → (r.2.1.roots b).2 = r.2.1.asked := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  by_cases q : ∃ S r, x = .inr (.round S r)
  · obtain ⟨S, r, rfl⟩ := q
    have := (roots_round S r σ.1).ends _ y hy
    exact ⟨goes_round hk fine S r (fun b K q => ⟨S, by rw [q]⟩) σ.1 σ.2 s y hy,
      fun b ne => this.1 b fun q => ne S (by rw [q]), fun S' b q => this.2 b (by cases q; rfl)⟩
  · have a := goes_order hk fine x σ.1 (fun S r e => q ⟨S, r, e⟩) σ.2 s y hy
    exact ⟨⟨a.sane, a.later, a.grown, a.front, a.heard, a.holds, a.known, rfl⟩, fun b _ => congrFun a.roots b, fun S b e => (q ⟨_, _, e⟩).elim⟩
end Frame
open Frame

theorem frames_of (hk : Sound.Keeps) : Frames := by
  intro p X C C' Q ε key Z g H ν fine x σ fit r hr
  obtain ⟨a, same, lock⟩ := close_order hk fine x σ fit.sane r hr
  have asked : Holds C r.2.1.asked r.2.2.2 := a.holds fit.asked
  refine ⟨⟨a.sane, ?_, asked, fun b => ?_⟩, ⟨a.later, a.grown, a.heard, fun y t => a.front.1 _ fun m => t ?_, fun b t => ?_, fun b t => same b ?_,
    fun z m t => a.known z m ?_⟩, fun S b K e => ?_, lock⟩
  · obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 fit.keyed
    have := a.later.key k e
    intro n; rw [n] at this; cases this
  · by_cases q : ∃ S, x = .inr (.round S (.lock b))
    · obtain ⟨S, q⟩ := q; rw [lock S b q]; exact asked
    · rw [same b fun S e => q ⟨S, e⟩]; exact holds_grown (fit.stood b) a.grown
  · rcases x with z | x
    · exact m.elim
    cases x with
    | key => cases m
    | make b => obtain ⟨z, hz, e⟩ := m; cases e; exact ((fine.ok.items b).2 _).1 hz
    | _ => exact m.elim
  · exact (a.front.2 b).resolve_right (by rintro ⟨K, ⟨S, rfl⟩, -⟩; exact t rfl)
  · rintro S rfl; exact t rfl
  · rintro rfl
    cases z <;> first | exact m.elim | exact t ⟨rfl, rfl⟩
  · refine (a.front.2 b).imp_right ?_
    rintro ⟨K', ⟨S', e'⟩, h⟩
    rw [e] at e'; cases e'; exact h

end RobustTables.Luck
