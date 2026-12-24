import RobustTables.Witness.Names.Plan
import RobustTables.Witness.Signs.Most

/-! # The code of the cheaters under fixed functions -/
noncomputable section
namespace RobustTables.Witness.Names
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Silent Signs
section General
variable {Q α β σ : Type} {R : Q → Type} {ok : (x : Q) → R x → Prop} {step : (x : Q) → σ → R x → σ → Prop} {I : σ → Prop} {z : Q}
/-- A property of all ends under a rule holds at the end of a path whose steps meet the rule. -/
theorem holds_path {P : α → Prop} (hs : ∀ x s r t, I s → step x s r t → ok x r ∧ I t) {c : Prog Q R α} (hc : Holds ok P c) {s a t} (h : Path step c s a t) (i : I s) :
    P a := by
  induction c generalizing s with
  | ret b => exact h.1 ▸ hc
  | draw l k ih => obtain ⟨b, hb, h⟩ := h; exact ih b (hc b hb) h i
  | ask x k ih => obtain ⟨r, u, h1, h⟩ := h; exact ih r (hc r (hs _ _ _ _ i h1).1) h (hs _ _ _ _ i h1).2
variable (ok z) in
/-- On each path under the rule the program makes the call `z`. -/
def Asks : Prog Q R α → Prop
  | .ret _ => False
  | .draw l k => ∀ b ∈ l.support, Asks (k b)
  | .ask x k => x = z ∨ ∀ r, ok x r → Asks (k r)
/-- The first part makes the call. -/
theorem Asks.left {c : Prog Q R α} (h : Asks ok z c) (f : α → Prog Q R β) : Asks ok z (c >>= f) := by
  induction c with
  | ret a => exact h.elim
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact h.imp_right fun h r hr => ih r (h r hr)
/-- The second part makes the call. -/
theorem Asks.right {P : α → Prop} {c : Prog Q R α} {f : α → Prog Q R β} (hc : Holds ok P c) (h : ∀ a, P a → Asks ok z (f a)) : Asks ok z (c >>= f) := by
  induction c with
  | ret a => exact h a hc
  | draw l k ih => exact fun b hb => ih b (hc b hb)
  | ask x k ih => exact .inr fun r hr => ih r (hc r hr)
/-- The same, with no condition on the first part. -/
theorem Asks.after (c : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Asks ok z (f a)) : Asks ok z (c >>= f) :=
  .right (Holds.any (P := fun _ => True) c fun _ => trivial) fun a _ => h a
/-- A map on the result. -/
theorem Asks.map {c : Prog Q R α} (h : Asks ok z c) (f : α → β) : Asks ok z (f <$> c) := by rw [map_eq_pure_bind]; exact h.left _
/-- One step of a loop over a list makes the call. -/
theorem Asks.mapM {f : β → Prog Q R α} {l : List β} {b : β} (hb : b ∈ l) (h : Asks ok z (f b)) : Asks ok z (l.mapM f) := by
  induction l with
  | nil => cases hb
  | cons x l ih =>
    rw [List.mapM_cons]
    rcases List.mem_cons.1 hb with rfl | hb
    exacts [h.left _, .after _ fun _ => (ih hb).left _]
/-- One step of a loop over numbers makes the call. -/
theorem Asks.each {n : ℕ} {f : Fin n → Prog Q R α} (i : Fin n) (h : Asks ok z (f i)) : Asks ok z (each n f) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [each_succ]
    cases i using Fin.cases with
    | zero => exact h.left _
    | succ i => exact .after _ fun _ => (ih i h).left _
/-- A mark that the call sets and each step keeps stands at the end of the path. -/
theorem asks_path {J : σ → Prop} (hs : ∀ x s r t, I s → step x s r t → ok x r ∧ I t) (set : ∀ s r t, step z s r t → J t) (keep : ∀ x s r t, step x s r t → J s → J t)
    {c : Prog Q R α} (hc : Asks ok z c) {s a t} (h : Path step c s a t) (i : I s) : J t := by
  induction c generalizing s with
  | ret b => exact hc.elim
  | draw l k ih => obtain ⟨b, hb, h⟩ := h; exact ih b (hc b hb) h i
  | ask x k ih =>
    obtain ⟨r, u, h1, h⟩ := h
    rcases hc with rfl | hc
    · exact (Path.keeps (L := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun x s r t h j => ⟨keep x s r t h j, trivial⟩) h (set _ _ _ h1)).1
    · exact ih r (hc r (hs _ _ _ _ i h1).1) h (hs _ _ _ _ i h1).2
/-- A loop with a property for each value. -/
theorem holds_each' {n : ℕ} {f : Fin n → Prog Q R α} {P : Fin n → α → Prop} (h : ∀ i, Holds ok (P i) (f i)) : Holds ok (fun v => ∀ i, P i (v i)) (each n f) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih => exact (h 0).bind fun a ha => (ih fun i => h i.succ).bind fun u hu => Holds.pure (Fin.cases ha hu)
/-- A loop over a list whose steps each have one value. -/
theorem holds_mapM {f : β → Prog Q R α} {v : β → α} {l : List β} (h : ∀ b ∈ l, Holds ok (· = v b) (f b)) : Holds ok (· = l.map v) (l.mapM f) := by
  induction l with
  | nil => exact rfl
  | cons b l ih =>
    rw [List.mapM_cons]
    exact (h b List.mem_cons_self).bind fun _ e => (ih fun x hx => h x (List.mem_cons_of_mem _ hx)).bind fun _ e' => Holds.pure (by rw [e, e']; rfl)
end General

variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {α : Type}
/-- A table of shifts. -/
abbrev Shifts (p : Profile) := Toss × Listing p × ℕ → Option Plus
variable (C g) in
/-- The answers to the calls of the cheaters, where `fixed` holds the items that are named and `T` holds shifts that were drawn. -/
def Sees (fixed : Set Item) (T : Shifts p) : (x : Bytes ⊕ X.Peep) → Two (fun _ => Out) Peep.Reply x → Prop
  | .inl z, r => r = g.hash z
  | .inr (.early z), r => r = g.early z
  | .inr (.keys a), r => .attempt a ∈ fixed → r = fun o => if o.Known C then g.keys a o else 0
  | .inr (.hash z), r => r = g.stream z
  | .inr (.late (.tag v i j k)), r => (∀ y ∈ .coin v.list.coin :: v.list.items, y ∈ fixed) → r = g.tag v i j k
  | .inr (.late (.weights d)), r => (∀ y ∈ .coin d.view.list.coin :: d.view.list.items, y ∈ fixed) → r = g.late (.weights d)
  | .inr (.late (.known l)), r => r = g.late (.known l)
  | .inr (.masks d), r => r = fun e => if Meets C e then g.masks d e else 0
  | .inr (.plus κ l i), r => ∀ y, T (κ, l, i) = some y → r = y
  | _, _ => True
/-- The vault holds the shifts of the table. -/
def Drawn (T : Shifts p) (s : X.State) : Prop := ∀ z y, T z = some y → s.2.1.desk.book.key ≠ none ∧ s.2.2.shifts z = some y
/-- The empty table. -/
theorem drawn_none {s : X.State} : Drawn (fun _ => none) s := fun _ _ h => absurd h (Option.some_ne_none _).symm
/-- One call. -/
theorem peek_sees {fixed T} (x : X.Peep) : Holds (Sees C g fixed T) (Sees C g fixed T (.inr x)) (peek x) := Holds.call (ok := Sees C g fixed T) (.inr x)
/-- One call of the hash. -/
theorem hashes_sees {fixed T} (z : Bytes) : Holds (Sees C g fixed T) (· = g.hash z) (hashes z) := Holds.call (ok := Sees C g fixed T) (.inl z)
/-- One call of the cheaters. -/
theorem peep_sees {fixed T x} {A A' : X.Asked} {s s' : X.State} {r} (d : Drawn T s) (h : Plays C C' Q key g (peep fixed x A) s (r, A') s') : Sees C g fixed T x r := by
  rcases x with z | x
  · obtain ⟨a, h, e⟩ := path_map.1 h
    exact (Prod.mk.inj e).1.trans (plays_hash.1 h).1
  cases x with
  | early z => obtain ⟨a, h, e⟩ := path_map.1 h; exact (Prod.mk.inj e).1.trans (plays_ask.1 h).1
  | keys a =>
    intro m
    obtain ⟨b, h, e⟩ := path_map.1 h
    rw [if_pos m] at h
    obtain ⟨k, hk, e'⟩ := mem_fixed_map.1 (plays_play.1 h)
    rw [(Prod.mk.inj e).1, (Prod.mk.inj e').1, mem_keysOf.1 hk]
  | hash z => obtain ⟨a, h, e⟩ := path_map.1 h; exact (Prod.mk.inj e).1.trans (plays_stream h).1
  | late z =>
    cases z with
    | tag v i j k => intro m; obtain ⟨a, h, e⟩ := path_map.1 h; rw [if_pos m] at h; exact (Prod.mk.inj e).1.trans (plays_asked h).1
    | weights d => intro m; obtain ⟨a, h, e⟩ := path_map.1 h; rw [if_pos m] at h; exact (Prod.mk.inj e).1.trans (plays_asked h).1
    | lanes => trivial
    | known l => obtain ⟨a, h, e⟩ := path_map.1 h; exact (Prod.mk.inj e).1.trans (plays_asked h).1
  | masks d =>
    obtain ⟨a, h, e⟩ := path_map.1 h
    obtain ⟨y, hy, e'⟩ := mem_fixed_map.1 ((plays_late' (by simp) (by simp)).1 h).2
    exact (Prod.mk.inj e).1.trans ((Prod.mk.inj e').1.trans (by rw [mem_masksOf.1 hy]))
  | plus κ l i =>
    intro y hy
    obtain ⟨a, h, e⟩ := path_map.1 h
    obtain ⟨-, -, ⟨U, e₁, ext⟩, e₂⟩ := plays_plus h
    have := e₂ (d _ _ hy).1
    rw [e₁] at this
    exact (Prod.mk.inj e).1.trans (Option.some.inj (this.symm.trans (ext _ _ (d _ _ hy).2)))
  | _ => trivial
/-- Drawn shifts stay. -/
theorem Drawn.quiet {T} {u u' : Both' Z} (d : Drawn T u.2) (q : Quiet g Z u u') : Drawn T u'.2 := fun z y h => by
  obtain ⟨U, e, ext⟩ := q.vault
  exact ⟨by rw [q.held]; exact (d z y h).1, by rw [e]; exact ext _ _ (d z y h).2⟩
variable {w : X.Word} {N : X.Net Z.σ} {s s' : X.State} {T : Shifts p}
/-- What the cheaters reply and remember. -/
theorem tell_holds {r} (h : Plays C C' Q key g (tell Z w N) s r s') (d : Drawn T s) (P : w.Reply × Z.σ → Prop) (hP : Holds (Sees C g N.fixed T) P (Z.act w N.own)) :
    P (r.1, r.2.own) := by
  obtain ⟨a, h', rfl⟩ := path_map.1 h
  exact holds_path (I := fun w : X.Asked × X.State => Drawn T w.2) (fun _ _ _ _ i h => ⟨peep_sees i h, Drawn.quiet (u := (_, _)) i (peep_quiet (N := N) h)⟩) hP
    (path_serve.1 h') d
/-- A call that the cheaters make stands in the record. -/
theorem tell_asks {r} {z : X.Early} (h : Plays C C' Q key g (tell Z w N) s r s') (hz : Asks (Sees C g N.fixed fun _ => none) (.inr (.early z)) (Z.act w N.own)) :
    r.2.asked z ≠ none := by
  obtain ⟨a, h', rfl⟩ := path_map.1 h
  refine asks_path (I := fun _ => True) (J := fun w : X.Asked × X.State => w.1 z ≠ none) (fun _ _ _ _ _ h => ⟨peep_sees drawn_none h, trivial⟩) (fun _ _ t h => ?_)
    (fun _ _ _ _ h => (peep_quiet (N := N) h).asked z) hz (path_serve.1 h') trivial
  obtain ⟨y, -, e⟩ := path_map.1 h
  have e' := congrFun (Prod.mk.inj e).2 z
  rw [update_self] at e'
  exact e'.trans_ne nofun
/-- A round: the honest parties answer, and then the cheaters. -/
theorem runs_says {u u' : Both' Z} {S : Finset p.Party} {r : X.Round} {a} (h : Runs C C' Q key g Z (order (.round S r)) u a u') :
    ∃ b s c, Plays C C' Q key g (each p.N fun j => if j ∈ S \ C then r.honest j else pure none) u.2 b s ∧ Plays C C' Q key g (tell Z (.round S r b) u.1) s c u'.2 ∧
      (∀ j ∈ C, a j = c.1 j) ∧ u'.1.own = c.2.own ∧ u'.1.asked = c.2.asked := by
  obtain ⟨b, s, h1, h⟩ := path_bind.1 (runs_order.1 h).1
  obtain ⟨⟨c, M⟩, s', h2, e, e'⟩ := path_bind.1 h
  refine ⟨b, s, (c, M), h1, e' ▸ h2, fun j hj => ?_, ?_⟩
  · rw [show a = _ from (Prod.mk.inj e).1]; exact if_pos hj
  · rw [(Prod.mk.inj e).2]; cases r <;> exact ⟨rfl, rfl⟩
/-- The answers of all cheaters. -/
theorem holds_each_cheater {β : Type} {ok} {f : p.Party → Code X β} {P : p.Party → β → Prop} (h : ∀ j ∈ C, Holds ok (P j) (f j)) :
    Holds ok (fun a => ∀ j ∈ C, ∃ y, a j = some y ∧ P j y) (each' C f) :=
  holds_each' (P := fun j a => j ∈ C → ∃ y, a = some y ∧ P j y) fun j => by
    split
    · next m => exact Holds.map ((h j m).mono fun y hy _ => ⟨y, rfl, hy⟩)
    · next m => exact fun m' => (m m').elim

end RobustTables.Witness.Names
