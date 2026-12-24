import RobustTables.Proof.Rate.LedgerMoves

/-! # What one order of the coordinator adds to the book -/
noncomputable section
namespace RobustTables.Rate.Ledgers
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.Luck.Frame (Walks)
variable {p : Profile} {X : Firm p} {C : Finset p.Party} {Q : ℕ} {Z : X.Cheats} {α : Type} {c : Name → Prop} {t : Listing p → Prop}

/-- The move commits attempts in `c` alone, and opens lists in `t` alone. -/
def Within (c : Name → Prop) (t : Listing p → Prop) (x : Bytes ⊕ X.Move) : Prop := (∀ a, Commits x a → c a) ∧ ∀ l, Lists x l → t l
theorem grows_of {post : α → Prop} {A : X.Player α} (w : Walks (Within c t) post A) {s a s'} (h : Path (Effect Q) A s a s') : Grows Q c t (bk s) (bk s') :=
  (walks_path (L := fun s s' => Grows Q c t (bk s) (bk s')) (fun _ => .refl _) (fun _ _ _ => Grows.trans) (fun _ _ _ _ o e => e.1.mono o.1 o.2) w h).2
theorem walks_play {x : X.Move} (h : Within c t (.inr x)) : Walks (Within c t) (fun _ => True) (play x) :=
  .call (R := Two (fun _ => Out) (Firm.Move.Reply (X := X))) (x := .inr x) h
theorem walks_hash (z : Bytes) : Walks (Within c t) (fun _ => True) (call (R := Two (fun _ => Out) (Firm.Move.Reply (X := X))) (.inl z)) :=
  .call (R := Two (fun _ => Out) (Firm.Move.Reply (X := X))) (x := .inl z) ⟨fun _ ⟨_, e⟩ => (nomatch e), fun _ ⟨_, _, e⟩ => nomatch e⟩
/-- The move is neither Commit nor List. -/
def Plain : X.Move → Prop | .commit .. | .late (.call (.list ..) _) => False | _ => True
theorem walks_plain (x : X.Move) (h : Plain x) : Walks (Within c t) (fun _ => True) (play x) :=
  walks_play ⟨by rintro _ ⟨_, e⟩; cases e; exact h.elim, by rintro _ ⟨_, _, e⟩; cases e; exact h.elim⟩
theorem walks_judged (j : p.Party) (y : X.Fore ⊕ X.Aft) : Walks (Within c t) (fun _ => True) (judged j y) := by
  cases y <;> exact walks_plain _ (by trivial)
theorem walks_tell (w : X.Word) (N : X.Net Z.σ) : Walks (Within c t) (fun _ => True) (tell Z w N) := by
  refine Walks.map (walks_serve (post := fun _ => True) (fun x T => ?_) (Walks.any _) _) fun _ => trivial
  rcases x with z | x
  · exact (walks_hash z).map fun _ => trivial
  cases x with
  | keys a => exact Walks.map (.ite (fun _ => walks_plain _ (by trivial)) fun _ => .pure trivial) fun _ => trivial
  | late z =>
    cases z with
    | tag | weights => exact Walks.map (.ite (fun _ => walks_plain _ (by trivial)) fun _ => .pure trivial) fun _ => trivial
    | _ => exact (walks_plain _ (by trivial)).map fun _ => trivial
  | _ => exact (walks_plain _ (by trivial)).map fun _ => trivial
theorem walks_aloud (x : Call p) (h : ∀ j l, x ≠ .list j l) (N : X.Net Z.σ) : Walks (Within c t) (fun _ => True) (aloud Z x N) :=
  (walks_plain _ (by cases x <;> first | trivial | exact h _ _ rfl)).seq fun _ => (walks_tell _ N).seq fun _ => .pure trivial
theorem walks_naming (y : Option Item) (N : X.Net Z.σ) : Walks (Within c t) (fun _ => True) (naming Z y N) :=
  (walks_tell _ N).seq fun _ => (walks_plain _ (by trivial)).seq fun _ => .pure trivial
theorem walks_making (y : Item) (N : X.Net Z.σ) : Walks (Within c t) (fun _ => True) (making Z y N) := by
  cases y with
  | coin a => exact (walks_aloud _ (by nofun) N).map fun _ => trivial
  | _ => exact (walks_tell _ N).seq fun _ => (walks_aloud _ (by nofun) _).map fun _ => trivial
theorem walks_honest (j : p.Party) (r : X.Round) (hc : ∀ b K, r = .opens b K → ∀ a ∈ X.attempts b, a ∉ K → c a) (ht : ∀ l, r = .list l → t l) :
    Walks (Within c t) (fun _ => True) (r.honest j) := by
  cases r with
  | opens b K =>
    refine (walks_plain _ (by trivial)).seq fun _ => Walks.seq (Walks.mapM fun a ha => ?_) fun _ =>
      Walks.seq (Walks.mapM fun a _ => (walks_plain _ (by trivial)).map fun _ => trivial) fun _ => .pure trivial
    refine (walks_plain _ (by trivial)).seq fun _ => (walks_play ⟨?_, fun _ ⟨_, _, e⟩ => nomatch e⟩).map fun _ => trivial
    rintro _ ⟨_, e⟩; cases e
    exact hc b K rfl a (List.mem_filter.1 ha).1 (by simpa using (List.mem_filter.1 ha).2)
  | list l => exact (walks_play ⟨fun _ ⟨_, e⟩ => (nomatch e), by rintro _ ⟨_, _, e⟩; cases e; exact ht l rfl⟩).map fun _ => trivial
  | sums K s => exact (Walks.mapM fun a _ => (walks_plain _ (by trivial)).map fun _ => trivial).map fun _ => trivial
  | lock | single | lanes | places => exact walks_plain _ (by trivial)
  | sign => exact (walks_judged j _).seq fun _ => (walks_plain _ (by trivial)).seq fun _ => .pure trivial
  | step | dispute => exact (walks_plain _ (by trivial)).map fun _ => trivial
theorem walks_notice (j : p.Party) (x : X.Notice) : Walks (Within c t) (fun _ => True) (x.honest j) := by
  cases x with
  | ready b =>
    refine (walks_plain _ (by trivial)).seq fun _ => Walks.forM fun y _ => ?_
    cases y <;> first | exact walks_plain (.hold ..) trivial | exact .pure trivial
  | _ => exact (walks_plain _ (by trivial)).map fun _ => trivial

/-- The attempts that an order may commit, and the lists that it may open. -/
def Opens (x : Bytes ⊕ X.Order) (a : Name) : Prop := ∃ S b K, x = .inr (.round S (.opens b K)) ∧ a ∈ X.attempts b ∧ a ∉ K
def Starts (x : Bytes ⊕ X.Order) (l : Listing p) : Prop := ∃ S, x = .inr (.round S (.list l))
theorem walks_network (x : Bytes ⊕ X.Order) (N : X.Net Z.σ) : Walks (Within (Opens x) (Starts x)) (fun _ => True) (network C Z x N) := by
  rcases x with z | x
  · exact (walks_hash z).map fun _ => trivial
  cases x with
  | key => exact (walks_aloud _ (by nofun) N).seq fun _ => (walks_naming _ _).seq fun _ => .pure trivial
  | make b => exact walks_foldlM (fun _ _ => (walks_making _ _).seq fun _ => (walks_naming _ _).seq fun _ => .pure trivial) _ _
  | settle b K => exact (walks_tell _ N).seq fun _ => .ite (fun _ => (walks_plain _ (by trivial)).seq fun _ => .pure trivial) fun _ => .pure trivial
  | round S r =>
    refine (Walks.each fun j => .ite (fun _ => walks_honest j r ?_ ?_) fun _ => .pure trivial).seq fun _ => (walks_tell _ N).seq fun _ => .pure trivial
    · rintro b K rfl a h h'; exact ⟨S, b, K, rfl, h, h'⟩
    · rintro l rfl; exact ⟨S, rfl⟩
  | notice S y => exact (Walks.forM fun j _ => walks_notice j y).seq fun _ => walks_tell (.notice S y) N
  | account S y =>
    refine (Walks.each fun j => .ite (fun _ => (walks_judged j _).map fun _ => trivial) fun _ => .pure trivial).seq fun _ =>
      (walks_tell _ N).seq fun r => Walks.map (Walks.each fun j => .ite (fun _ => ?_) fun _ => .pure trivial) fun _ => trivial
    exact walks_elim (.pure trivial) fun _ _ => .ite (fun _ => (walks_judged j _).map fun _ => trivial) fun _ => .pure trivial
  | pair => exact (walks_plain _ (by trivial)).seq fun _ => (walks_tell _ N).seq fun _ => .pure trivial
  | _ => exact (walks_plain _ (by trivial)).map fun _ => trivial

/-- What the answer of an honest party shows. -/
def Answers (j : p.Party) : (r : X.Round) → Option r.Answer → Book p → Prop
  | .opens b K, a, B => a ≠ none → ∀ y ∈ X.attempts b, y ∉ K → y ∈ B.committed
  | .list l, a, B => a ≠ none → l.Valid ∧ l.base ∈ B.called j
  | _, _, _ => True
theorem Answers.stays {j : p.Party} {r : X.Round} {a B B'} (h : Answers j r a B) (g : Grows Q c t B B') : Answers j r a B' := by
  cases r with
  | opens b K => exact fun e y h₁ h₂ => g.committed (h e y h₁ h₂)
  | list l => exact fun e => (h e).imp_right fun e => g.called j e
  | _ => trivial
theorem answers {j : p.Party} {r : X.Round} {s a s'} (h : Path (Effect Q) (r.honest j) s a s') : Answers j r a (bk s') := by
  cases r with
  | opens b K =>
    obtain ⟨_, s₁, -, h⟩ := path_bind.1 h
    obtain ⟨u, s₂, h₂, h⟩ := path_bind.1 h
    obtain ⟨o, s₃, h₃, rfl, rfl⟩ := path_bind.1 h
    have g₃ : Grows Q (fun _ => True) (fun _ => True) (bk s₂) (bk s') :=
      grows_of (Walks.mapM fun a _ => (walks_plain _ (by trivial)).map fun _ => trivial) h₃
    have := (mapM_stays (L := fun s s' => Grows Q (fun _ => True) (fun _ => True) (bk s) (bk s')) (fun _ => .refl _) (fun _ _ _ => Grows.trans)
      (P := fun y (r : Name × Option (Salt × Sent)) s => r.2 ≠ none → y ∈ (bk s).committed) (fun _ _ _ _ e g z => g.committed (e z)) (fun y _ s r s' e => ?_) h₂).2
    · intro ne y hy hK
      obtain ⟨r, hr, e⟩ := this y (List.mem_filter.2 ⟨hy, by simpa using hK⟩)
      refine g₃.committed (e fun z => ne ?_)
      rw [joined, if_neg fun all => all r hr z]; rfl
    · refine ⟨grows_of ((Walks.any _).mono (fun _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩) fun _ e => e) e, ?_⟩
      obtain ⟨_, s₁, -, e⟩ := path_bind.1 e
      obtain ⟨w, e', rfl⟩ := path_map.1 e
      exact fun z => (path_call.1 e').2 fun u => z (by rw [u]; rfl)
  | list l =>
    obtain ⟨r, e, rfl⟩ := path_map.1 h
    exact fun z => (path_call.1 e).2 fun w => z (by rw [w]; rfl)
  | _ => trivial
variable (C) in
def Order.Gives : (x : Bytes ⊕ X.Order) → Two (fun _ => Out) Order.Reply x → Book p → Prop
  | .inr (.round S r), a, B => ∀ j ∈ S \ C, Answers j r (a j) B
  | _, _, _ => True
variable (C Q) in
/-- What one order does to the book. -/
def Done (x : Bytes ⊕ X.Order) (B : Book p) (r : Two (fun _ => Out) Order.Reply x) (B' : Book p) : Prop :=
  Grows Q (Opens x) (Starts x) B B' ∧ Order.Gives C x r B'
theorem done_of {x : Bytes ⊕ X.Order} {N : X.Net Z.σ} {s r s'} (h : Path (Effect Q) (network C Z x N) s r s') : Done C Q x (bk s) r.1 (bk s') := by
  refine ⟨grows_of (walks_network x N) h, ?_⟩
  rcases x with z | x
  · trivial
  cases x with
  | round S r =>
    obtain ⟨b, s₁, h₁, h⟩ := path_bind.1 h
    obtain ⟨y, s₂, h₂, rfl, rfl⟩ := path_bind.1 h
    have := (each_stays (L := fun s s' => Grows Q (fun _ => True) (fun _ => True) (bk s) (bk s')) (fun _ => .refl _) (fun _ _ _ => Grows.trans)
      (P := fun j a s => j ∈ S \ C → Answers j r a (bk s)) (fun _ _ _ _ e g z => (e z).stays g) (fun j s a s' e => ?_) h₁).2
    · intro j hj
      have e := (this j hj).stays (grows_of (c := fun _ => True) (t := fun _ => True) (walks_tell _ N) h₂)
      dsimp only; rwa [if_neg (mem_sdiff.1 hj).2]
    · refine ⟨grows_of ((Walks.any _).mono (fun _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩) fun _ e => e) e, fun hj => ?_⟩
      rw [if_pos hj] at e; exact answers e
  | _ => trivial

end RobustTables.Rate.Ledgers
