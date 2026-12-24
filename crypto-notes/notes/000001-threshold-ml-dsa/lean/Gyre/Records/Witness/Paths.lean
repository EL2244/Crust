import Gyre.Records.Proof.Seats
import Gyre.Records.Statement.Simulator
import Gyre.Keyed.Witness.Wins
/-! # Runs that can occur: the service on fixed seeds, beside a fixed table -/
noncomputable section
namespace Gyre.Records.Witness
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Suite)
open Gyre.Keyed (Key Nil closed dist dist_map dist_pure dist_sample closed_self)
variable {p : Setup} {π : Primitives} {α β : Type}

/-- The real or the ideal service as a host. -/
def hostOf (C : Finset (Party p)) (ideal : Prop) (z : Seeds p.N π) (x : Service p.N π) (b : Book p.N π) : PMF (x.Reply × Book p.N π) :=
  dist (service C ideal ideal z x b)
/-- What fixes a run: the kind of service, seeds with distinct link keys and sound links, a table for the oracle, a valid signature
for each text, a spare key, and enough seats. -/
structure Scene (p : Setup) (π : Primitives) where
  (ideal : Prop) (z : Seeds p.N π) (g : (x : In p π) → x.Out) (enc : Text p π → Bytes) (sg : Party p → Bytes → π.sig.Sig)
  (spare : π.kem.EK × π.kem.DK)
  apart : Function.Injective fun b => (z.kem b).1
  sound : ∀ t b, π.opens (z.kem b).2 (z.link t b).1 = (z.link t b).2
  signs : ∀ i m, some (sg i m) ∈ (dist (π.sig.sign (z.id i).2 m)).support
  checks : ∀ i m, π.checks (z.id i).1 m (sg i m)
  drawn : spare ∈ (dist π.kem.keygen).support
  seats : p.T ≤ π.seats
variable (w : Scene p π)
abbrev Scene.host := Keyed.Witness.beside (hostOf p.C w.ideal w.z) w.g
/-- The book grows, no key is enrolled, and each kept encapsulation uses the coin 0. -/
structure Le (b b' : Book p.N π) : Prop where
  signed : b.signed ⊆ b'.signed
  shown : b.shown ⊆ b'.shown
  enrolled : b'.enrolled = b.enrolled
  tidy : ∀ x ∈ b'.wraps, x.2 = π.wrap x.1.2 0
theorem Le.trans {a b c : Book p.N π} (h : Le a b) (h' : Le b c) : Le a c :=
  ⟨List.Subset.trans h.signed h'.signed, List.Subset.trans h.shown h'.shown, h'.enrolled.trans h.enrolled, h'.tidy⟩
theorem Le.self {a b : Book p.N π} (h : Le a b) : Le b b := ⟨fun _ h => h, fun _ h => h, rfl, h.tidy⟩
/-- From each later book, the code can end with a result and a book that meet `P`. -/
def Ends (b₀ : Book p.N π) (P : α → Book p.N π → Prop) (c : Code p π α) : Prop :=
  ∀ b, Le b₀ b → ∃ r ∈ (lawWith w.host c b).support, Le b r.2 ∧ P r.1 r.2
abbrev Gives (b : Book p.N π) (c : Code p π α) (a : α) : Prop := Ends w b (fun x _ => x = a) c
variable {w} {b b' : Book p.N π} {P Q : α → Book p.N π → Prop} {c : Code p π α}
theorem Ends.imp (h : Ends w b P c) (i : ∀ a b', Le b b' → P a b' → Q a b') : Ends w b Q c := fun b₁ l =>
  let ⟨r, hr, l', e⟩ := h b₁ l; ⟨r, hr, l', i _ _ (l.trans l') e⟩
theorem Ends.mono (h : Ends w b P c) (l : Le b b') : Ends w b' P c := fun _ l' => h _ (l.trans l')
theorem Ends.pure {a : α} (h : ∀ b', Le b b' → P a b') : Ends w b P (pure a) := fun b₁ l =>
  ⟨(a, b₁), mem_lawWith_pure.2 rfl, l.self, h _ l⟩
theorem Gives.pure {a a' : α} (h : a = a') : Gives w b (pure a) a' := Ends.pure fun _ _ => h
theorem Ends.bind {P : β → Book p.N π → Prop} {f : α → Code p π β} (h : Ends w b Q c)
    (h' : ∀ a b', Le b b' → Q a b' → Ends w b' P (f a)) : Ends w b P (c >>= f) := fun b₁ l => by
  obtain ⟨r, hr, l₁, e⟩ := h b₁ l
  obtain ⟨r', hr', l₂, e'⟩ := h' _ _ (l.trans l₁) e _ l₁.self
  exact ⟨r', mem_lawWith_seq.2 ⟨r, hr, hr'⟩, l₁.trans l₂, e'⟩
theorem Gives.bind {P : β → Book p.N π → Prop} {f : α → Code p π β} {a} (h : Gives w b c a) (h' : Ends w b P (f a)) :
    Ends w b P (c >>= f) := Ends.bind h fun _ _ l e => e ▸ h'.mono l
theorem Ends.map {P : β → Book p.N π → Prop} {f : α → β} (h : Ends w b (fun a => P (f a)) c) : Ends w b P (f <$> c) := fun b₁ l =>
  let ⟨r, hr, l', e⟩ := h b₁ l; ⟨_, mem_lawWith_map.2 ⟨r, hr, rfl⟩, l', e⟩
theorem Gives.map {f : α → β} {a a'} (h : Gives w b c a) (e : f a = a') : Gives w b (f <$> c) a' :=
  Ends.map (h.imp fun _ _ _ e' => e' ▸ e)
theorem Gives.each {n : ℕ} {f : Fin n → Code p π α} {v : Fin n → α} (h : ∀ i, Gives w b (f i) (v i)) : Gives w b (each n f) v := by
  induction n with
  | zero => exact Gives.pure (funext fun i => i.elim0)
  | succ n ih => exact (h 0).bind ((ih fun i => h i.succ).bind (Gives.pure (Fin.cons_self_tail v)))
theorem Gives.sample {l : PMF α} {a} (h : a ∈ l.support) : Gives w b (sample l) a := fun b₁ l =>
  ⟨(a, b₁), mem_lawWith_sample.2 ⟨h, rfl⟩, l.self, rfl⟩
theorem Gives.closed {c : Prog Empty Nil α} {a} (h : a ∈ (dist c).support) : Gives w b (closed c) a := by
  induction c with
  | ret x => exact Gives.pure ((PMF.mem_support_pure_iff ..).1 h).symm
  | draw l k ih =>
    obtain ⟨x, hx, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    intro b₁ l
    obtain ⟨r, hr, e⟩ := ih x h b₁ l
    exact ⟨r, (PMF.mem_support_bind_iff ..).2 ⟨x, hx, hr⟩, e⟩
  | ask x => exact x.elim
theorem gives_ask (x : In p π) : Gives w b (ask x) (w.g x) := fun b₁ l =>
  ⟨(w.g x, b₁), by rw [ask, lawWith_call]; exact (PMF.mem_support_pure_iff ..).2 rfl, l.self, rfl⟩
theorem ends_use (x : Service p.N π) {P : x.Reply → Book p.N π → Prop}
    (h : ∀ b₁, Le b b₁ → ∃ r ∈ (hostOf p.C w.ideal w.z x b₁).support, Le b₁ r.2 ∧ P r.1 r.2) : Ends w b P (use x) := fun b₁ l => by
  rw [use, lawWith_call]; exact h b₁ l

/-! ## The answers of the service -/
variable (w) in
/-- The signature `sg` on the text passes: an honest party has signed it, or a corrupt party has enrolled its key. -/
def Signed (b : Book p.N π) (i : Party p) (m : Text p π) : Prop :=
  if i ∈ p.C then b.enrolled i = some (w.z.id i).1 else (i, w.enc m) ∈ b.signed
theorem Signed.mono {i m} (h : Signed w b i m) (l : Le b b') : Signed w b' i m := by
  unfold Signed at *; split <;> rename_i c
  · rw [l.enrolled]; rwa [if_pos c] at h
  · rw [if_neg c] at h; exact l.signed h
/-- The signature of party `i` on a text. -/
def Scene.on (w : Scene p π) (i : Party p) (m : Text p π) : π.sig.Sig := w.sg i (w.enc m)
theorem gives_signed {i m} (h : Signed w b i m) : Gives w b (signedBy w.enc i m (some (w.on i m))) True :=
  ends_use (.verify i (w.enc m) (w.on i m)) fun b₁ l => by
  refine ⟨(_, b₁), (PMF.mem_support_pure_iff ..).2 rfl, l.self, eq_true ?_⟩
  have := h.mono l
  unfold Signed at this
  split <;> rename_i c
  · rw [if_pos c] at this; exact ⟨_, this, w.checks ..⟩
  · rw [if_neg c] at this; exact ⟨w.checks .., fun _ => this⟩
theorem ends_sign {i} (hi : i ∉ p.C) (m : Text p π) :
    Ends w b (fun r b' => r = some (w.on i m) ∧ Signed w b' i m) (use (.sign i (w.enc m))) := ends_use (.sign ..) fun b₁ l => by
  refine ⟨(some (w.on i m), { b₁ with signed := (i, w.enc m) :: b₁.signed }), ?_,
    ⟨List.subset_cons_self .., fun _ h => h, rfl, l.tidy⟩, rfl, by simp [Signed, hi]⟩
  simp only [hostOf, service, serveWith, if_neg hi, closed_self, dist_map]
  exact (PMF.mem_support_map_iff ..).2 ⟨_, w.signs i _, rfl⟩
theorem ends_key (a : Slot π) : Ends w b (fun r b' => r = (w.z.kem a).1 ∧ a ∈ b'.shown) (use (.key a)) := ends_use (.key a) fun b₁ l =>
  ⟨(_, { b₁ with shown := a :: b₁.shown }), (PMF.mem_support_pure_iff ..).2 rfl,
    ⟨fun _ h => h, List.subset_cons_self .., rfl, l.tidy⟩, rfl, List.mem_cons_self⟩
/-- The encapsulation of a link, and the key that a slot reads from a ciphertext. -/
def Scene.link (w : Scene p π) (t : Tag π.seats) (a : Slot π) : π.kem.CT × Key :=
  ((w.z.link t a).1, (uniformKey w.ideal w.z a (w.z.link t a).1).getD (w.z.link t a).2)
def Scene.opens (w : Scene p π) (a : Slot π) (c : π.kem.CT) : Key := (uniformKey w.ideal w.z a c).getD (π.opens (w.z.kem a).2 c)
theorem opens_link (t a) : w.opens a (w.link t a).1 = (w.link t a).2 := by simp only [Scene.opens, Scene.link, w.sound]
theorem gives_link (t a) : Gives w b (use (.link t a)) (some (w.link t a)) :=
  ends_use (.link ..) fun b₁ l => ⟨(_, b₁), (PMF.mem_support_pure_iff ..).2 rfl, l.self, rfl⟩
/-- The link from the seat of `i`. Without a seat it is some pair that the slot opens. -/
def Scene.linkAt (w : Scene p π) (c : Reshare.Committee p) (i : Party p) (k : Bool) (a : Slot π) : π.kem.CT × Key :=
  (seatOf π c i).elim ((π.wrap (w.z.kem a).1 0).1, w.opens a (π.wrap (w.z.kem a).1 0).1) fun s => w.link (tag s k) a
theorem opens_linkAt (c i k a) : w.opens a (w.linkAt c i k a).1 = (w.linkAt c i k a).2 := by
  unfold Scene.linkAt; cases seatOf π c i; exacts [rfl, opens_link ..]
theorem gives_linkAt {c : Reshare.Committee p} {i} (ok : c.Ok) (hi : i ∈ c.members) (k a) : Gives w b (linkAt c i k a) (some (w.linkAt c i k a)) := by
  obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 (seatOf_isSome (π := π) hi (ok.1.trans w.seats))
  unfold linkAt Scene.linkAt; rw [e]; exact gives_link _ _
theorem gives_decaps (a c) : Gives w b (use (.decaps a c)) (w.opens a c) := ends_use (.decaps ..) fun b₁ l => by
  refine ⟨(_, b₁), ?_, l.self, rfl⟩
  simp only [hostOf, service, serveWith, Scene.opens]
  cases uniformKey w.ideal w.z a c <;> exact (PMF.mem_support_pure_iff ..).2 rfl
theorem gives_wrap (a) {ek} (h : ∀ c, (w.z.kem c).1 = ek → c ∈ b.shown) : Gives w b (use (.wrap a ek)) (some (π.wrap ek 0)) :=
  ends_use (.wrap ..) fun b₁ l => by
    simp only [hostOf, service, serveWith]
    rw [if_neg fun ⟨c, h1, h2⟩ => h1 (l.shown (h c h2))]
    split <;> rename_i e
    · refine ⟨(_, b₁), (PMF.mem_support_pure_iff ..).2 rfl, l.self, ?_⟩
      have e₁ := List.find?_some e
      simp only [decide_eq_true_eq] at e₁
      simp only [l.tidy _ (List.mem_of_find?_eq_some e), e₁]
    · refine ⟨(_, { b₁ with wraps := ((a, ek), π.wrap ek 0) :: b₁.wraps }), ?_, ⟨fun _ h => h, fun _ h => h, rfl, fun x hx => ?_⟩, rfl⟩
      · rw [closed_self, dist_map, π.encaps_eq, dist_map, dist_sample]
        exact (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _, rfl⟩, rfl⟩
      · exact (List.mem_cons.1 hx).elim (fun e => e ▸ rfl) (l.tidy x)

/-! ## Lists of moves -/
abbrev Lead (p : Setup) (π : Primitives) := Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π)
/-- The program that makes the moves of a list and returns the replies. -/
def plays : List (Move p π) → Lead p π (List (Sent p π))
  | [] => pure []
  | mv :: l => .ask (.inr mv) fun o => (o :: ·) <$> plays l
def empty : State p π := ⟨[], [], [], []⟩
variable {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
theorem serve_snoc (l : List (Move p π)) (mv s) : (plays (l ++ [mv])).serve (answer enc Γ H E) s =
    (plays l).serve (answer enc Γ H E) s >>= fun r => (fun y => (r.1 ++ [y.1], y.2)) <$> drive enc Γ H E mv r.2 := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    show (drive enc Γ H E a s >>= fun y => ((y.1 :: ·) <$> plays (l ++ [mv])).serve _ y.2) =
      (drive enc Γ H E a s >>= fun y => ((y.1 :: ·) <$> plays l).serve _ y.2) >>= _
    simp only [serve_map, ih, LawfulMonad.bind_assoc, _root_.map_bind, _root_.bind_map_left, Functor.map_map, List.cons_append]
variable (w Γ H E) in
/-- A point of a run that can occur: the moves with their replies, the state and the book. -/
structure Cfg where
  (log : List (Move p π × Sent p π)) (s : State p π) (b : Book p.N π)
  occurs : ((log.map (·.2), s), b) ∈ (lawWith w.host ((plays (log.map (·.1))).serve (answer w.enc Γ H E) empty) .empty).support
  tidy : Le b b
def Cfg.start : Cfg w Γ H E := ⟨[], empty, .empty, mem_lawWith_pure.2 rfl, fun _ h => h, fun _ h => h, rfl, nofun⟩
theorem Cfg.next (c : Cfg w Γ H E) (mv : Move p π) {r} (hr : r ∈ (lawWith w.host (drive w.enc Γ H E mv c.s) c.b).support) (t : Le r.2 r.2) :
    ∃ c' : Cfg w Γ H E, c'.log = c.log ++ [(mv, r.1.1)] ∧ c'.s = r.1.2 ∧ c'.b = r.2 :=
  ⟨⟨c.log ++ [(mv, r.1.1)], r.1.2, r.2, by
    rw [List.map_append, List.map_append, List.map_singleton, serve_snoc]
    exact mem_lawWith_seq.2 ⟨_, c.occurs, mem_lawWith_map.2 ⟨r, hr, rfl⟩⟩, t⟩, rfl, rfl, rfl⟩
/-- At most `n` more moves, none of them an enrolment. New first releases belong to jobs of `T`. -/
structure After (n : ℕ) (T : Set (Job p π)) (c c' : Cfg w Γ H E) : Prop where
  log : ∃ l, c'.log = c.log ++ l ∧ l.length ≤ n ∧ ∀ x ∈ l, ∀ i vk, x.1 ≠ .enrol i vk
  book : Le c.b c'.b
  disk : c.s.disk <+: c'.s.disk
  seeds : c.s.seeds <+: c'.s.seeds
  old : c.s.first ⊆ c'.s.first
  new : ∀ x ∈ c'.s.first, x ∈ c.s.first ∨ x.1.1 ∈ T
variable {n m : ℕ} {T T' : Set (Job p π)} {c₀ c₁ c₂ : Cfg w Γ H E}
theorem After.refl (c : Cfg w Γ H E) : After 0 T c c :=
  ⟨⟨[], by simp, le_rfl, nofun⟩, c.tidy, List.prefix_refl _, List.prefix_refl _, fun _ h => h, fun _ h => .inl h⟩
theorem After.trans (h : After n T c₀ c₁) (h' : After m T c₁ c₂) : After (n + m) T c₀ c₂ := by
  obtain ⟨l, e, a, d⟩ := h.log
  obtain ⟨l', e', a', d'⟩ := h'.log
  exact ⟨⟨l ++ l', by rw [e', e, List.append_assoc], by simp; omega, fun x hx => (List.mem_append.1 hx).elim (d x) (d' x)⟩,
    h.book.trans h'.book, h.disk.trans h'.disk, h.seeds.trans h'.seeds, List.Subset.trans h.old h'.old,
    fun x hx => (h'.new x hx).elim (h.new x) .inr⟩
theorem After.mono (h : After n T c₀ c₁) (hn : n ≤ m) (hT : T ⊆ T' := by rfl) : After m T' c₀ c₁ :=
  ⟨h.log.imp fun _ x => ⟨x.1, x.2.1.trans hn, x.2.2⟩, h.book, h.disk, h.seeds, h.old, fun x hx => (h.new x hx).imp_right (hT ·)⟩
theorem After.logged (h : After n T c₀ c₁) {x} (hx : x ∈ c₀.log) : x ∈ c₁.log := by
  obtain ⟨l, e, -⟩ := h.log; rw [e]; exact List.mem_append_left _ hx
theorem After.stored (h : After n T c₀ c₁) {j name v} (e : c₀.s.stored j name = some v) : c₁.s.stored j name = some v := by
  obtain ⟨l, hl⟩ := h.disk
  simp only [State.stored, Option.map_eq_some_iff] at e ⊢
  obtain ⟨a, ha, e⟩ := e
  exact ⟨a, by rw [← hl, List.find?_append, ha]; rfl, e⟩
/-- How one move may change the disk, the seeds and the first releases. -/
structure Grows (T : Set (Job p π)) (s s' : State p π) : Prop where
  disk : s.disk <+: s'.disk
  seeds : s.seeds <+: s'.seeds
  old : s.first ⊆ s'.first
  new : ∀ x ∈ s'.first, x ∈ s.first ∨ x.1.1 ∈ T
theorem Cfg.move (c : Cfg w Γ H E) (mv : Move p π) (hm : ∀ i vk, mv ≠ .enrol i vk) {P : Sent p π → State p π → Book p.N π → Prop}
    (h : Ends w c.b (fun r b => Grows T c.s r.2 ∧ P r.1 r.2 b) (drive w.enc Γ H E mv c.s)) :
    ∃ c' o, After 1 T c c' ∧ (mv, o) ∈ c'.log ∧ P o c'.s c'.b := by
  obtain ⟨r, hr, l, G, e⟩ := h _ c.tidy
  obtain ⟨c', e1, e2, e3⟩ := c.next mv hr l.self
  exact ⟨c', r.1.1, ⟨⟨_, e1, le_rfl, by simpa using hm⟩, e3 ▸ l, e2 ▸ G.disk, e2 ▸ G.seeds, e2 ▸ G.old, e2 ▸ G.new⟩,
    by simp [e1], by rw [e2, e3]; exact e⟩
/-- A corrupt party enrols its key. -/
theorem Cfg.enrol (c : Cfg w Γ H E) {i} (hi : i ∈ p.C) (h : c.b.enrolled i = none) : ∃ c' : Cfg w Γ H E, c'.s = c.s ∧
    c'.log.length = c.log.length + 1 ∧ c'.b = { c.b with enrolled := Function.update c.b.enrolled i (some (w.z.id i).1) } := by
  obtain ⟨c', e1, e2, e3⟩ := c.next (.enrol i (w.z.id i).1) (r := (({}, c.s), { c.b with
      enrolled := Function.update c.b.enrolled i (some (w.z.id i).1) })) (mem_lawWith_map.2 ⟨((), _), by
    rw [use, lawWith_call]; exact (PMF.mem_support_pure_iff ..).2 (by rw [if_pos ⟨hi, h⟩]), rfl⟩) ⟨fun _ h => h, fun _ h => h, rfl, c.tidy.tidy⟩
  exact ⟨c', e2, by simp [e1], e3⟩
attribute [irreducible] Ends
end Gyre.Records.Witness
