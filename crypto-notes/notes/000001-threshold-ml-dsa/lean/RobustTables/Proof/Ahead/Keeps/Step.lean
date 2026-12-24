import RobustTables.Proof.Ahead.Plan
import RobustTables.Proof.Ahead.Bare.Keeps

/-! # What the book, the desk and the vault keep under each move after the message -/
noncomputable section
namespace RobustTables.Ahead.Keeps
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.Bare (Safe)
variable {p : Profile} {α β : Type}

/-! ## Rules for `Ends` -/
section Rules
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop}
theorem ends_via {q : Prog Q R α} (h : Ends P q) (e : (x : Q) → Prog Q' R' (R x)) : Ends P (q.via e) := by
  induction q with
  | ret a => exact h
  | draw l k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact (Ends.all (e x)).bind fun r _ => ih r (h r)
theorem ends_serve {q : Prog Q R α} (h : Ends P q) (e : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Ends (fun r => P r.1) (q.serve e s) := by
  induction q generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b m => ih b (h b m) s
  | ask x k ih => exact (Ends.all (e x s)).bind fun r _ => ih r.1 (h r.1) r.2
theorem ends_lift {Z : Type} {Y : Z → Type} {q : Prog Q R α} (h : Ends P q) : Ends P (lift (V := Y) q) := ends_via h _
theorem ends_then {q : Prog Q R β} {f : β → Prog Q R α} (h : ∀ b, Ends P (f b)) : Ends P (q >>= f) := (Ends.all q).bind fun b _ => h b
theorem ends_map {q : Prog Q R β} {f : β → α} (h : ∀ b, P (f b)) : Ends P (f <$> q) := ends_then (q := q) h
theorem ends_ite {c : Prop} {_ : Decidable c} {a b : Prog Q R α} (h : c → Ends P a) (h' : ¬ c → Ends P b) : Ends P (if c then a else b) := by
  split_ifs with e; exacts [h e, h' e]
theorem ends_elim {o : Option β} {a : Prog Q R α} {b : β → Prog Q R α} (h : o = none → Ends P a) (h' : ∀ y, o = some y → Ends P (b y)) :
    Ends P (o.elim a b) := by cases o; exacts [h rfl, h' _ rfl]
theorem ends_mapM {f : β → Prog Q R α} {T : β → α → Prop} {l : List β} (h : ∀ b ∈ l, Ends (T b) (f b)) :
    Ends (fun r => List.Forall₂ T l r) (l.mapM f) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons b l ih =>
    rw [List.mapM_cons]
    exact (h b (by simp)).bind fun _ x => (ih fun c hc => h c (by simp [hc])).bind fun _ y => List.Forall₂.cons x y
end Rules
theorem ends_rear {X : Firm p} {τ : Type} (h : (x : Bytes) → τ → PMF (Out × τ)) {P : α → Prop} {c : X.Rear α} (e : Ends P c) (t : τ) :
    Ends (fun r => P r.1) (rear h c t) := ends_serve e _ t

/-! ## The book -/
/-- The call makes no item of `M` again. -/
def New (M : Set Item) : Bytes ⊕ Ask p → Prop
  | .inr (.nonce a _) => .attempt a ∉ M | .inr (.kit κ _) => .kit κ ∉ M | .inr (.coin n) => .coin n ∉ M | _ => True
/-- Items stay made and marked, and an attempt gets its first mark when it is taken. -/
structure Moved (x : Call p) (B B' : Book p) : Prop where
  made : B.made ⊆ B'.made
  marks : ∀ j y, B.mark j y ≠ none → B'.mark j y ≠ none
  fresh : ∀ j a, B'.mark j (.attempt a) ≠ none → B.mark j (.attempt a) ≠ none ∨ x = .hold j (.attempt a)
/-- The vault keeps the items of `M`. -/
def Stay (M : Set Item) (V V' : Vault p) : Prop := (∀ a, .attempt a ∈ M → V'.nonces a = V.nonces a) ∧ (∀ κ, .kit κ ∈ M → V'.kits κ = V.kits κ) ∧
  ∀ n, .coin n ∈ M → V'.coins n = V.coins n
theorem Stay.refl (M : Set Item) (V : Vault p) : Stay M V V := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem Stay.trans {M : Set Item} {V V' V'' : Vault p} (a : Stay M V V') (b : Stay M V' V'') : Stay M V V'' :=
  ⟨fun y e => (b.1 y e).trans (a.1 y e), fun y e => (b.2.1 y e).trans (a.2.1 y e), fun y e => (b.2.2 y e).trans (a.2.2 y e)⟩
theorem set_mark (B : Book p) (j f l y) : (B.setMarks j f).mark l y = if l = j then f y else B.mark l y := by
  by_cases e : l = j <;> simp [Book.setMarks, e]
variable {x : Call p} {B B' : Book p}
theorem moved_same (a : B'.made = B.made) (b : B'.mark = B.mark) : Moved x B B' := ⟨a.ge, fun _ _ e => b ▸ e, fun _ _ e => .inl (b ▸ e)⟩
theorem moved_marks (j f) (a : B'.made = B.made) (b : B'.mark = (B.setMarks j f).mark) (c : ∀ y, B.mark j y ≠ none → f y ≠ none)
    (d : ∀ a, f (.attempt a) ≠ none → B.mark j (.attempt a) ≠ none ∨ x = .hold j (.attempt a)) : Moved x B B' := by
  refine ⟨a.ge, fun l y e => ?_, fun l y e => ?_⟩
  · rw [b, set_mark]; split_ifs with u
    exacts [c y (u ▸ e), e]
  · rw [b, set_mark] at e; split_ifs at e with u
    exacts [u ▸ d y e, .inl e]
theorem moved_leave (j n keep) : Moved x B (B.leave j n keep) := moved_marks j _ rfl rfl (fun y e => by
    by_cases u : B.In j n y
    exacts [by rw [if_pos u]; nofun, by rwa [if_neg u]]) fun a e => by
  by_cases u : B.In j n (.attempt a)
  · rcases u with u | u <;> exact .inl (by rw [u]; nofun)
  · exact .inl (by rwa [if_neg u] at e)
theorem new_pick (M : Set Item) (k : Public) (l : Listing p) (toss i) : Safe (New M) (fun _ => True) (pick k l toss i) := by
  have one (z) : Safe (New (p := p) M) (fun _ => True) (MoulinTables.hash z) := ⟨trivial, fun _ => trivial⟩
  unfold pick
  split
  · trivial
  · refine Safe.bind (mid := fun _ => True) ⟨trivial, fun _ => trivial⟩ fun y _ => Safe.bind (mid := fun _ => True) ?_ fun mu _ =>
      Safe.bind (Safe.each fun j => Safe.bind (mid := fun _ => True) ?_ fun _ _ => trivial) fun _ _ => trivial
    · exact (one _).bind fun _ _ => (one _).bind fun _ _ => trivial
    · exact (one _).bind fun _ _ => (one _).bind fun _ _ => trivial
variable (C F : Finset p.Party) (Q : ℕ)
theorem new_act (B : Book p) (k : Public) (x : Call p) : Safe (New B.made) (fun r => r.2.key = B.key ∧ Moved x B r.2) (B.act C F Q k x) := by
  have same {B' : Book p} (a : B'.key = B.key := by rfl) (b : B'.made = B.made := by rfl) (c : B'.mark = B.mark := by rfl) : B'.key = B.key ∧ Moved x B B' :=
    ⟨a, moved_same b c⟩
  have grow (y) : Moved x B { B with made := insert y B.made } := ⟨Set.subset_insert .., fun _ _ e => e, fun _ _ e => .inl e⟩
  have left (j n keep) : (B.leave j n keep).key = B.key ∧ Moved x B (B.leave j n keep) := ⟨rfl, moved_leave j n keep⟩
  cases x with
  | key => exact same
  | nonce | kit | coin => exact Safe.ite (fun _ => same) fun e => Safe.vault e fun _ => ⟨rfl, grow _⟩
  | commit a s => exact Safe.ite (fun _ => Safe.vault trivial fun _ => same) fun _ => same
  | plus => exact Safe.vault trivial fun _ => same
  | hold j y =>
    refine Safe.pure ?_
    dsimp only; split_ifs with e
    · refine ⟨rfl, moved_marks j _ rfl rfl (fun z u => ?_) fun a u => ?_⟩
      · rw [update_apply]; split_ifs; exacts [nofun, u]
      · rw [update_apply] at u; split_ifs at u with w
        exacts [.inr (w ▸ rfl), .inl u]
    · exact same
  | take j a w =>
    refine Safe.pure ?_
    dsimp only; split_ifs with e
    · refine ⟨rfl, moved_marks j (update (B.mark j) (.attempt a) (some .free)) rfl rfl (fun z u => ?_) fun b u => .inl ?_⟩
      · rw [update_apply]; split_ifs; exacts [nofun, u]
      · rw [update_apply] at u; split_ifs at u with w
        exacts [by rw [w, e.1]; nofun, u]
    · exact same
  | list j l =>
    refine Safe.ite (fun e => ?_) fun _ => same
    have w {B' : Book p} (a : B'.made = B.made) (b : B'.mark = (B.setMarks j fun y =>
        if y = .coin l.coin then some .spent else if y ∈ l.items then some (.listed l.coin) else B.mark j y).mark) : Moved (.list j l) B B' :=
      moved_marks j _ a b (fun y u => by split_ifs; exacts [nofun, nofun, u]) fun a u => .inl (by
        rw [if_neg nofun] at u
        split_ifs at u with w
        exacts [by rw [e.2.2.2.2.2.2.2.1 _ w]; nofun, u])
    exact Safe.ite (fun _ => Safe.vault trivial fun κ => ⟨rfl, w rfl rfl⟩) fun _ => ⟨rfl, w rfl rfl⟩
  | step j c toss reply more =>
    refine Safe.elim (fun _ => same) fun o e => ?_
    refine Safe.ite (fun _ => (Safe.mapM fun _ _ => new_pick ..).bind fun picks _ => Safe.ite (fun _ => left ..) fun _ => ?_) fun _ => same
    have w {B' : Book p} (a : B'.made = B.made) (b : B'.mark = (B.setMarks j fun y =>
        if ∃ x ∈ (o.view.list.positions.drop o.chals.length).take more, y = .kit x.kit then some (.masked c) else B.mark j y).mark) :
        Moved (.step j c toss reply more) B B' :=
      moved_marks j _ a b (fun y u => by split_ifs; exacts [nofun, u]) fun a u => .inl (by
        rwa [if_neg fun ⟨_, _, v⟩ => nomatch v] at u)
    refine Safe.elim (fun _ => ⟨rfl, w rfl rfl⟩) fun r e' => Safe.ite (fun _ => ?_) fun _ => ⟨rfl, w rfl rfl⟩
    exact Safe.bind (Safe.mapM fun x _ => ⟨trivial, fun _ => trivial⟩) fun D _ => ⟨rfl, w rfl rfl⟩
  | ask c =>
    simp only [Book.act]
    rcases e : B.records c with _ | r
    · exact same
    simp only [Option.elim_some]
    split
    · split_ifs
      · exact Safe.vault trivial fun _ => same
      · exact same
    · exact same
  | reclaim j c i =>
    refine Safe.pure ?_
    dsimp only; split
    · split_ifs; exacts [left .., same]
    · exact same
  | close => exact left ..
  | spend j y =>
    refine Safe.pure ?_
    dsimp only; split
    · exact left ..
    · exact left ..
    · rename_i e
      refine ⟨rfl, moved_marks j _ rfl rfl (fun z u => ?_) fun b u => .inl ?_⟩
      · rw [update_apply]; split_ifs; exacts [nofun, u]
      · rw [update_apply] at u; split_ifs at u with w
        exacts [by rw [w, e]; nofun, u]
    · exact same
  | restart j => exact ⟨rfl, moved_marks j (fun y => (B.mark j y).map fun _ => .spent) rfl rfl (fun y u => by simpa using u) fun a u => .inl (by simpa using u)⟩

/-! ## The vault -/
variable {R : Rings p} (key : Key)
theorem new_serve {M : Set Item} {post : α → Prop} {c : MoulinTables.Code p α} (h : Safe (New M) post c) (V : Vault p) :
    Ends (fun r => post r.1 ∧ Stay M V r.2) (c.serve (σ := Vault p) (R' := Two (fun _ => Out) (Table.Val (R := R))) (fun
      | .inl z, V => (·, V) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
      | .inr z, V => if Stays z then sample (Vault.answer key z V) else pure (blank z, V)) V) := by
  induction c generalizing V with
  | ret a => exact ⟨h, .refl ..⟩
  | draw l k ih => exact fun b _ => ih b (h b) V
  | ask z k ih =>
    refine Ends.bind (P := fun r => Stay M V r.2) ?_ fun r e => (ih r.1 (h.2 r.1) r.2).mono fun _ u => ⟨u.1, e.trans u.2⟩
    have n := h.1
    rcases z with z | z
    · exact fun _ => .refl ..
    refine ends_ite (fun s r e => ?_) fun _ => .refl ..
    cases z with
    | key => rw [(PMF.mem_support_pure_iff ..).1 e]; exact .refl ..
    | nonce a known =>
      simp only [Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at e
      obtain ⟨_, -, _, -, _, -, rfl⟩ := e
      exact ⟨fun a w => update_of_ne (by rintro rfl; exact n w) .., fun _ _ => rfl, fun _ _ => rfl⟩
    | kit κ known =>
      simp only [Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at e
      obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := e
      exact ⟨fun _ _ => rfl, fun a w => update_of_ne (by rintro rfl; exact n w) .., fun _ _ => rfl⟩
    | coin c =>
      simp only [Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at e
      obtain ⟨_, -, rfl⟩ := e
      exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun a w => update_of_ne (by rintro rfl; exact n w) ..⟩
    | plus κ l i =>
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
      exact .refl ..
    | _ => cases s
/-- What a step of the book keeps. -/
structure Booked (x : Call p) (B : Book p) (V : Vault p) (B' : Book p) (V' : Vault p) : Prop extends Moved x B B' where
  keyed : B.key ≠ none → B'.key = B.key
  pub : B'.key = B.key ∨ B'.key = some key.pub
  bare : B.key = none → B'.made = B.made
  stay : Stay B.made V V'
theorem ends_booked (x : Call p) (D : Desk R) (V : Vault p) : Ends (fun r => Booked key x D.book V r.1.2 r.2) (booked C Q key F x (D, V)) := by
  unfold booked Book.step
  cases e : D.book.key with
  | some k => exact (new_serve key (new_act C F Q D.book k x) V).mono fun r u => ⟨u.1.2, fun _ => u.1.1, .inl u.1.1, fun w => by simp [e] at w, u.2⟩
  | none =>
    have same : Booked key x D.book V D.book V := ⟨moved_same rfl rfl, fun _ => rfl, .inl rfl, fun _ => rfl, .refl ..⟩
    cases x with
    | key =>
      dsimp only
      split_ifs
      · exact same
      · intro r u
        rw [(PMF.mem_support_pure_iff ..).1 u]
        refine ⟨moved_same rfl rfl, fun w => (w e).elim, ?_, fun _ => rfl, .refl ..⟩
        dsimp only; split_ifs; exacts [.inr rfl, .inl e.symm]
    | _ => exact same

/-! ## The desk -/
/-- What a move after the message keeps. Only a call that takes an item names points or gives an attempt its first mark. -/
structure Went (take : Option (p.Party × Item)) (D : Desk R) (V : Vault p) (D' : Desk R) (V' : Vault p) : Prop where
  keyed : D.book.key ≠ none → D'.book.key = D.book.key
  pub : D'.book.key = D.book.key ∨ D'.book.key = some key.pub
  bare : D.book.key = none → D'.book.made = D.book.made
  made : D.book.made ⊆ D'.book.made
  marks : ∀ j y, D.book.mark j y ≠ none → D'.book.mark j y ≠ none
  fresh : ∀ j a, D'.book.mark j (.attempt a) ≠ none → D.book.mark j (.attempt a) ≠ none ∨ take = some (j, .attempt a)
  stay : Stay D.book.made V V'
  named : ∀ y m, D.named y = some m → D'.named y = some m
  still : take = none → D'.named = D.named
  committed : D'.committed = D.committed
variable {key}
theorem Went.refl {take} (D : Desk R) (V : Vault p) : Went key take D V D V :=
  ⟨fun _ => rfl, .inl rfl, fun _ => rfl, subset_rfl, fun _ _ e => e, fun _ _ e => .inl e, .refl .., fun _ _ e => e, fun _ => rfl, rfl⟩
theorem Booked.went {D : Desk R} {V V' : Vault p} (h : Booked key x D.book V B V') (n : ∀ j y, x ≠ .hold j y) : Went key none D V { D with book := B } V :=
  ⟨h.keyed, h.pub, h.bare, h.made, h.marks, fun j a e => (h.fresh j a e).imp_right fun u => (n _ _ u).elim, .refl .., fun _ _ e => e, fun _ => rfl, rfl⟩
variable {X : Firm p} (C' : Finset p.Party) (key)
/-- The item that a move takes. -/
def taken : X.Step → Option (p.Party × Item) | .call (.hold j y) _ => some (j, y) | _ => none
theorem ends_show (j n i k) (D : Desk X.R) (V : Vault p) : Ends (fun r => Went key none D V r.2.1 V) (Wire.move C C' Q key (.show j n i k) (D, V)) :=
  ends_elim (fun _ => .refl ..) fun _ _ => ends_then fun _ => ends_ite
    (fun _ => Ends.map ((ends_booked C univ Q key _ D V).mono fun _ u => u.went nofun)) fun _ => .refl ..
theorem ends_showing {j n i k} {W : X.Held} {V : Vault p} {f : Open p → X.Held → X.Rear (β × X.Held)} (hf : ∀ o W, Ends (fun r => r.2.desk = W.desk) (f o W)) :
    Ends (fun r => Went key none W.desk V r.2.1.desk r.2.2) (onShowing C C' Q key j n i k W V f) :=
  ends_elim (fun _ => .refl ..) fun o _ => ends_ite (fun _ => ends_then fun _ => ends_ite (fun _ =>
    (ends_lift (ends_show C Q key C' j n i k W.desk V)).bind fun r u => Ends.map ((hf o _).mono fun _ e => e ▸ u)) fun _ => .refl ..) fun _ => .refl ..
theorem went_note {D : Desk X.R} {V V' : Vault p} {r : x.Reply} (h : Booked key x D.book V B V') (named) :
    Went key (taken (X := X) (.call x named)) D V (D.note named B x r).1 V' := by
  have rest (n : ∀ j y, x ≠ .hold j y) (take) : Went key take D V { D with book := B } V' :=
    ⟨h.keyed, h.pub, h.bare, h.made, h.marks, fun j a e => (h.fresh j a e).imp_right fun u => (n _ _ u).elim, h.stay, fun _ _ e => e, fun _ => rfl, rfl⟩
  cases x with
  | hold j y =>
    refine ⟨h.keyed, h.pub, h.bare, h.made, h.marks, fun l a e => (h.fresh l a e).imp_right fun u => by cases u; rfl, h.stay, fun z m e => ?_, nofun, rfl⟩
    simp [Desk.note, e]
  | list | step => cases r <;> exact rest nofun _
  | _ => exact rest nofun _
attribute [local irreducible] secrets pairPads padsAt Firm.send Aft.holds in
/-- Each move after the message. -/
theorem ends_step (x : X.Step) (W : X.Held) (V : Vault p) : Ends (fun r => Went key (taken x) W.desk V r.2.1.desk r.2.2) (step C C' Q key x (W, V)) := by
  have same : Went key none W.desk V W.desk V := .refl ..
  cases x with
  | hash | ask | masks | probe | judge => rw [step]; refine ends_map fun _ => ?_; exact same
  | pads l e => rw [step]; refine ends_ite (fun _ => ends_map fun _ => ?_) fun _ => ?_ <;> exact same
  | call x named =>
    rw [step]
    refine ends_ite (fun _ => (ends_lift (ends_booked C C' Q key x W.desk V)).bind fun r u => ?_) fun _ => Went.refl ..
    have := went_note key (r := r.1.1) u named
    dsimp only
    split
    · refine ends_then fun _ => ?_; exact this
    · exact this
  | «show» j n i k => rw [step]; refine Ends.map ?_; exact ends_lift (ends_show C Q key C' j n i k W.desk V)
  | dispute j n hh dl ch =>
    rw [step]
    refine ends_elim (fun _ => same) fun o _ => ends_ite (fun _ => ends_then fun _ => ends_ite (fun _ => ?_) fun _ => same) fun _ => same
    have m := moved_leave (x := .close j n) (B := W.desk.book) j n fun _ => False
    refine ends_then fun _ => ends_then fun _ => ends_then fun _ => ?_
    exact Booked.went (V' := V) ⟨m, fun _ => rfl, .inl rfl, fun _ => rfl, .refl ..⟩ nofun
  | sign j n l =>
    rw [step]
    cases W.answered j n with
    | none => exact same
    | some a => simp only [Option.elim]; split_ifs <;> exact same
  | pair j l d ψ ψ' => rw [step]; refine ends_ite (fun _ => ends_map fun _ => ?_) fun _ => ?_ <;> exact same
  | lanes j n i k s => rw [step]; exact ends_showing C Q key C' fun _ _ => ends_then fun _ => rfl
  | places j n i k => rw [step]; exact ends_showing C Q key C' fun _ _ => rfl
  | dismiss j n => rw [step]; exact same

end RobustTables.Ahead.Keeps
