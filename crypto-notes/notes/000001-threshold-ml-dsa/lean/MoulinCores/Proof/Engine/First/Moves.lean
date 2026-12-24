import MoulinCores.Proof.Engine.First.Right

/-! # The calls before the message, on both games at once -/
noncomputable section
namespace MoulinCores.Run.Client
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Frame Over Core
open Wire.First (Named)

section Tools
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}
/-- All calls meet `o`. -/
def Only (o : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Only o (k b) | .ask z k => o z ∧ ∀ r, Only o (k r)
theorem Only.bind {o : Q → Prop} {x : Prog Q R α} {f : α → Prog Q R β} (h : Only o x) (h' : ∀ a, Only o (f a)) : Only o (x >>= f) := by
  induction x with
  | ret a => exact h' a
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Only.map {o : Q → Prop} {x : Prog Q R α} (f : α → β) (h : Only o x) : Only o (f <$> x) := h.bind fun _ => trivial
theorem Only.call {o : Q → Prop} {z : Q} (h : o z) : Only o (call z : Prog Q R _) := ⟨h, fun _ => trivial⟩
theorem Only.sample {o : Q → Prop} (l : PMF α) : Only o (sample l : Prog Q R α) := fun _ => trivial
theorem Only.via {o : Q' → Prop} {g : (z : Q) → Prog Q' R' (R z)} (h : ∀ z, Only o (g z)) (x : Prog Q R α) : Only o (x.via g) := by
  induction x with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask z k ih => exact (h z).bind ih
theorem Only.each {o : Q → Prop} {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Only o (f i)) : Only o (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem Only.forM {ι : Type} {o : Q → Prop} {f : ι → Prog Q R Unit} (h : ∀ i, Only o (f i)) (l : List ι) : Only o (l.forM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact (h a).bind fun _ => ih
theorem bind_leaves {P : α → Prop} {x : Prog Q R α} {f g : α → Prog Q R β} (h : Leaves P x) (e : ∀ a, P a → f a = g a) : x >>= f = x >>= g := by
  induction x with
  | ret a => exact e a h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask z k ih => exact congrArg (Prog.ask z) (funext fun r => ih r (h r))
theorem leaves_seq {P : α → Prop} {P' : β → Prop} {x : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P x) (h' : ∀ a, P a → Leaves P' (f a)) :
    Leaves P' (x >>= f) := by
  induction x with
  | ret a => exact h' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun r => ih r (h r)
theorem leaves_imp {P P' : α → Prop} {x : Prog Q R α} (h : Leaves P x) (i : ∀ a, P a → P' a) : Leaves P' x := by
  have := leaves_seq (P' := P') (f := pure) h i; rwa [bind_pure] at this
theorem leaves_any (x : Prog Q R α) : Leaves (fun _ => True) x := by
  induction x with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask z k ih => exact ih
theorem leaves_and {P P' : α → Prop} {x : Prog Q R α} (h : Leaves P x) (h' : Leaves P' x) : Leaves (fun a => P a ∧ P' a) x := by
  induction x with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask z k ih => exact fun r => ih r (h r) (h' r)
/-- A run under an invariant. -/
theorem serve_keeps {h : (z : Q) → σ → Prog Q' R' (R z × σ)} {o : Q → Prop} {Inv : σ → Prop} {P : α → Prop}
    (step : ∀ z s, o z → Inv s → Leaves (fun r => Inv r.2) (h z s)) {x : Prog Q R α} (hx : Only o x) (hP : Leaves P x) :
    ∀ s, Inv s → Leaves (fun r => P r.1 ∧ Inv r.2) (x.serve h s) := by
  induction x with
  | ret a => exact fun s i => ⟨hP, i⟩
  | draw l k ih => exact fun s i b => ih b (hx b) (hP b) s i
  | ask z k ih => exact fun s i => leaves_seq (step z s hx.1 i) fun r hr => ih r.1 (hx.2 _) (hP _) r.2 hr
/-- All results that can occur meet `P`. -/
def Lands (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a | .draw l k => ∀ b ∈ l.support, Lands P (k b) | .ask _ k => ∀ r, Lands P (k r)
theorem Lands.of {P : α → Prop} {x : Prog Q R α} (h : Leaves P x) : Lands P x := by
  induction x with
  | ret a => exact h
  | draw l k ih => exact fun b _ => ih b (h b)
  | ask z k ih => exact fun r => ih r (h r)
theorem Lands.seq {P : α → Prop} {P' : β → Prop} {x : Prog Q R α} {f : α → Prog Q R β} (h : Lands P x) (h' : ∀ a, P a → Lands P' (f a)) :
    Lands P' (x >>= f) := by
  induction x with
  | ret a => exact h' a h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask z k ih => exact fun r => ih r (h r)
theorem Lands.law {P : α → Prop} {x : Prog Q R α} (hx : Lands P x) (h : (z : Q) → σ → PMF (R z × σ)) (s : σ) : ∀ r ∈ (lawWith h x s).support, P r.1 := by
  induction x generalizing s with
  | ret a => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hx b hb) s r hr
  | ask z k ih => intro r hr; obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih y.1 (hx _) y.2 r hr
theorem serve_lands {h : (z : Q) → σ → Prog Q' R' (R z × σ)} {o : Q → Prop} {Inv : σ → Prop}
    (step : ∀ z s, o z → Inv s → Lands (fun r => Inv r.2) (h z s)) {x : Prog Q R α} (hx : Only o x) :
    ∀ s, Inv s → Lands (fun r => Inv r.2) (x.serve h s) := by
  induction x with
  | ret a => exact fun s i => i
  | draw l k ih => exact fun s i b _ => ih b (hx b) s i
  | ask z k ih => exact fun s i => (step z s hx.1 i).seq fun r hr => ih r.1 (hx.2 _) r.2 hr
/-- A host that is a projection of another, on an invariant. -/
theorem serve_proj {h : (z : Q) → σ → Prog Q' R' (R z × σ)} {h' : (z : Q) → τ → Prog Q' R' (R z × τ)} (π : σ → τ) {o : Q → Prop} {Inv : σ → Prop}
    (step : ∀ z s, o z → Inv s → Leaves (fun r => Inv r.2) (h z s)) (e : ∀ z s, o z → Inv s → h' z (π s) = (fun r => (r.1, π r.2)) <$> h z s)
    {x : Prog Q R α} (hx : Only o x) : ∀ s, Inv s → x.serve h' (π s) = (fun r => (r.1, π r.2)) <$> x.serve h s := by
  induction x with
  | ret a => exact fun _ _ => rfl
  | draw l k ih => exact fun s i => congrArg (Prog.draw l) (funext fun b => ih b (hx b) s i)
  | ask z k ih =>
    intro s i
    change h' z (π s) >>= _ = _ <$> (h z s >>= _)
    rw [e z s hx.1 i, bind_map_left, _root_.map_bind]
    exact bind_leaves (step z s hx.1 i) fun r hr => ih r.1 (hx.2 _) r.2 hr
end Tools

variable [D : Draws] {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts)
  (X : F.Rules C C') (key : Key) {α : Type}
/-- The calls of the translator before the message. -/
def Early : MoulinCores.Call p → Prop
  | .key | .propose _ | .act _ (.join _) | .act _ (.pass ..) | .act _ (.fail _) | .act _ (.nonce ..) | .act _ (.kit ..) | .act _ (.block ..)
  | .act _ (.start _) | .act _ (.round ..) => True
  | .act _ (.enter _ _ _ δ) => δ = 0
  | _ => False
variable (C) in
/-- Such a call on a book and a vault. It calls no oracle. -/
def base {Q : Type} {R : Q → Type} (x : MoulinCores.Call p) (B : Book p) (V : Vault p) : Prog Q R ((x.Reply × Book p) × Vault p) :=
  (Book.step C N x B).serve (fun | .inl _, V => pure (Classical.arbitrary _, V) | .inr z, V => sample (Vault.sampled (D.law p) key z V)) V
theorem serve_early {Q : Type} {R : Q → Type} {x : MoulinCores.Call p} (hx : Early x)
    (h : (z : Bytes ⊕ Ask p) → Vault p → Prog Q R (Two (fun _ => Out) Ask.Reply z × Vault p))
    (hv : ∀ z V, Wire.Ask.Ahead z → (NoEntry x → ∀ a j E δ, z ≠ .enter a j E δ) → h (.inr z) V = sample (Vault.sampled (D.law p) key z V)) (B V) :
    (Book.step C N x B).serve h V = base C N key x B V := by
  refine (serve_proj id (o := fun z => ∃ a, z = .inr a ∧ Wire.Ask.Ahead a ∧ (NoEntry x → ∀ b j E δ, a ≠ .enter b j E δ)) (Inv := fun _ => True)
    (fun _ _ _ _ => leaves_any _) (by rintro _ s ⟨a, rfl, h₁, h₂⟩ -; exact (hv a s h₁ h₂).trans (id_map _).symm) ?_ V trivial).trans (id_map _)
  rcases x with _ | _ | ⟨n, x⟩ | _ | _
  · simp only [Book.step]; split_ifs
    exacts [trivial, .map _ (.call ⟨_, rfl, rfl, fun _ => nofun⟩)]
  · trivial
  · simp only [Book.step]
    split
    · cases x <;> first | exact hx.elim | (simp only [Book.act]; split_ifs <;> first | trivial | exact .map _ (.map _ (.call ⟨_, rfl, rfl, fun h => by first | exact h.elim | nofun⟩)))
    · trivial
  all_goals exact hx.elim
theorem base_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (z : Q) → Prog Q' R' (R z)) (x B V) :
    (base C N key x B V).via g = base C N key x B V := by
  rw [base, via_serve]; congr 1; funext z V; rcases z with z | z <;> rfl
/-- Made items stay made, and made nonces and kits keep their values. -/
def Made (B : Book p) (V : Vault p) (B' : Book p) (V' : Vault p) : Prop :=
  B.made ⊆ B'.made ∧ (∀ a, .nonce a ∈ B.made → V'.nonces a = V.nonces a) ∧ ∀ a, .kit a ∈ B.made → V'.kits a = V.kits a
omit D in
theorem Made.trans {B B' B'' : Book p} {V V' V''} (h : Made B V B' V') (h' : Made B' V' B'' V'') : Made B V B'' V'' :=
  ⟨h.1.trans h'.1, fun a e => (h'.2.1 a (h.1 e)).trans (h.2.1 a e), fun a e => (h'.2.2 a (h.1 e)).trans (h.2.2 a e)⟩
theorem base_made {Q : Type} {R : Q → Type} {x : MoulinCores.Call p} (hx : Early x) (B V) :
    Lands (fun r => Made B V r.1.2 r.2) (base C N key x B V : Prog Q R _) := by
  have same : Made B V B V := ⟨subset_rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try exact hx.elim
  · simp only [base, Book.step]; split_ifs
    · exact same
    · intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact same
  · exact same
  simp only [base, Book.step]
  split
  swap; · exact same
  cases x <;> first | exact hx.elim | simp only [Book.act]
  all_goals split_ifs with c
  all_goals first | exact same | intro b hb
  all_goals simp only [Vault.sampled, Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hb
  · obtain ⟨_, -, _, -, rfl⟩ := hb
    exact ⟨Set.subset_insert _ _, fun a e => update_of_ne (by rintro rfl; exact c.2.2 e) _ _, fun _ _ => rfl⟩
  · obtain ⟨_, -, _, -, rfl⟩ := hb
    exact ⟨Set.subset_insert _ _, fun _ _ => rfl, fun a e => update_of_ne (by rintro rfl; exact c.2.2 e) _ _⟩
  · obtain ⟨_, -, _, -, rfl⟩ := hb
    exact ⟨Set.subset_insert _ _, fun _ _ => rfl, fun _ _ => rfl⟩
  · obtain ⟨_, -, rfl⟩ := hb; exact same
  · obtain ⟨_, -, hb⟩ := hb
    split_ifs at hb <;> simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hb <;> obtain ⟨_, -, rfl⟩ := hb <;> exact same
  · cases hb; exact same
/-- The record of the noises after a call. -/
def heard (y : Name → p.Party → Vec 5 Fq) (V V' : Vault p) : MoulinCores.Call p → Name → p.Party → Vec 5 Fq
  | .act n (.enter i j ..) => noted y (n, i) j V V' | _ => y
theorem move_second {R : Wire.Rings p} {x} (hx : Early x) (C₁ a b) (w : Wire.State (R := R)) : D.move C C₁ N key (.call x a b) w =
    (fun o => ((o.1.1, none), (w.1.note a b o.1.2 x o.1.1).1, o.2, heard w.2.2 w.2.1 o.2 x)) <$> base C N key x w.1.book w.2.1 := by
  obtain ⟨W, V, y⟩ := w
  by_cases he : NoEntry x
  · rw [D.other _ _ _ _ _ _ _ _ he, Wire.move, if_pos (by rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> first | trivial | (cases x <;> first | trivial | exact hx.elim)),
      serve_early N key hx, ← bind_pure_comp]
    · refine congrArg _ (funext fun ⟨⟨r, Bk⟩, V'⟩ => ?_)
      rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> first | rfl | exact hx.elim | (cases x <;> first | exact hx.elim | exact he.elim | (cases r <;> rfl))
    · intro z V h₁ h₂
      refine (if_pos h₁).trans ?_
      cases z <;> first | rfl | exact (h₂ he _ _ _ _ rfl).elim
  · rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try exact (he trivial).elim
    cases x <;> try exact (he trivial).elim
    cases hx
    rw [D.enter, Wire.moveWith, serve_early N key (by rfl) _ fun _ _ _ _ => rfl]
    exact congrArg (· <$> _) (funext fun ⟨⟨r, Bk⟩, V'⟩ => by cases r <;> rfl)
theorem move_first [E : FirstDraws] {R : Wire.Rings p} {x} (hx : Early x) (C₁ a b c) (g : Wire.First.State R) (ad : g.desk.Admits N x) :
    E.move panel C C₁ N key (.call x a b c) g = (fun o => ((o.1.1, none, False),
      { g with desk := (g.desk.note a b o.1.2 x o.1.1).1, vault := o.2, noise := heard g.noise g.vault o.2 x })) <$> base C N key x g.desk.book g.vault := by
  by_cases he : NoEntry x
  · rw [E.other _ _ _ _ _ _ _ (by rintro _ _ _ _ ⟨⟩; exact he), Wire.First.move, if_pos ad, serve_early N key hx, ← bind_pure_comp]
    · refine congrArg _ (funext fun ⟨⟨r, Bk⟩, V'⟩ => ?_)
      rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> first | rfl | exact hx.elim | (cases x <;> first | exact hx.elim | exact he.elim | (cases r <;> rfl))
    · intro z V h₁ h₂
      refine (if_pos h₁).trans ?_
      cases z <;> first | rfl | exact (h₂ he _ _ _ _ rfl).elim
  · rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try exact (he trivial).elim
    cases x <;> try exact (he trivial).elim
    cases hx
    rw [E.enter, Wire.First.moveWith, serve_early N key (by rfl) _ fun _ _ _ _ => rfl]
    exact congrArg (· <$> _) (funext fun ⟨⟨r, Bk⟩, V'⟩ => by cases r <;> rfl)

/-! ## Both games at once -/
variable (F C C') in
abbrev RQ := (Bytes ⊕ Wire.Move F.rings) ⊕ (F.setting C C').Hash
variable (F C C') in
abbrev RV : RQ F C C' → Type := Two (Two (fun _ => Out) Wire.Move.Reply) (Hash.Ans _)
variable (F) in
abbrev Pairs := Wire.State (R := F.rings) × Wire.First.State F.rings
variable (named : ℕ → Named F.rings) (pool : ℕ)
/-- Both states after a call with the result `o`. -/
def bothAfter (x : MoulinCores.Call p) (a : ℕ → F.rings.Holds) (b : F.rings.Marks) (u : Pairs F) (o : (x.Reply × Book p) × Vault p) : Pairs F :=
  (((u.1.1.note a b o.1.2 x o.1.1).1, o.2, heard u.1.2.2 u.1.2.1 o.2 x),
    { u.2 with desk := (u.2.desk.note named pool o.1.2 x o.1.1).1, vault := o.2, noise := heard u.2.noise u.2.vault o.2 x })
def joint : (z : RQ F C C') → Pairs F → O F C C' (RV F C C' z × Pairs F)
  | .inl (.inl z), u => (·, u) <$> hashed z
  | .inl (.inr (.hash _)), u => pure (none, u)
  | .inl (.inr (.call x a b)), u => (fun o => ((o.1.1, none), bothAfter named pool x a b u o)) <$> base C N key x u.1.1.book u.1.2.1
  | .inr z, u => (·, u) <$> port (call z)
/-- The two games hold one book, vault, noise, public top and list of tests. -/
structure Sync (u : Pairs F) : Prop where
  (book : u.2.desk.book = u.1.1.book) (vault : u.2.vault = u.1.2.1) (noise : u.2.noise = u.1.2.2)
  (lead : u.2.desk.lead = u.1.1.lead) (tested : u.2.desk.tested = u.1.1.tested)
/-- The calls of the engine's hash, and calls before the message that meet `o`. -/
def Asks (o : MoulinCores.Call p → Prop) : RQ F C C' → Prop | .inl (.inr (.call x ..)) => Early x ∧ o x | .inr _ => True | _ => False
variable {named pool} in
theorem Sync.after {u : Pairs F} (h : Sync u) {x} (hx : Early x) (a b o) : Sync (bothAfter named pool x a b u o) := by
  obtain ⟨⟨r, Bk⟩, V'⟩ := o
  have n : heard u.2.noise u.2.vault V' x = heard u.1.2.2 u.1.2.1 V' x := by rw [h.noise, h.vault]
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> first | exact hx.elim | exact ⟨rfl, rfl, n, h.lead, h.tested⟩ | skip
  cases x <;> first | exact hx.elim | (cases r <;> first | exact ⟨rfl, rfl, ‹_›, h.lead, h.tested⟩ | skip)
  exact ⟨rfl, rfl, ‹_›, congrArg (update · _ _) h.lead, h.tested⟩
/-- What no call before the message changes in the game of the first kind. -/
structure Keeps (g g' : Wire.First.State F.rings) : Prop where
  (checked : g'.desk.checked = g.desk.checked) (answered : g'.desk.answered = g.desk.answered) (deposited : g'.desk.deposited = g.desk.deposited)
  (kept : g'.kept = g.kept) (made : Made g.desk.book g.vault g'.desk.book g'.vault)
omit D in
theorem note_first {R : Wire.Rings p} (W : Wire.First.Desk R) (a b B x r) : (W.note a b B x r).1.book = B ∧ (W.note a b B x r).1.checked = W.checked ∧
    (W.note a b B x r).1.answered = W.answered ∧ (W.note a b B x r).1.deposited = W.deposited := by
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try exact ⟨rfl, rfl, rfl, rfl⟩
  cases x <;> cases r <;> exact ⟨rfl, rfl, rfl, rfl⟩
/-- The adapter of the translator. -/
def adapter : (z : RQ F C C') → First.Relay F C C' (RV F C C' z)
  | .inl (.inl z) => First.relay (.inl z)
  | .inl (.inr (.call c ..)) => (fun r => (r.1, none)) <$> First.relay (.inr (.call c named pool 0))
  | .inl (.inr (.hash _)) => pure none
  | .inr z => call (R := Two (Two _ Wire.First.Move.Reply) (Hash.Ans _)) (.inr z)
theorem common_eq (s : First.Copy F C C') (x) : s.common N X x named pool =
    (fun r => (r.1, { s with base := r.2 })) <$> (Copy.move N X x s.base).via (adapter named pool) := by
  rw [First.Copy.common]; congr 2
theorem leaves_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {x : Prog Q R α} (h : Leaves P x)
    (g : (z : Q) → Prog Q' R' (R z)) : Leaves P (x.via g) := by
  induction x with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact leaves_seq (leaves_any _) fun r _ => ih r (h r)
/-- A table with a new first part. -/
def glue (S : Tab (ZV F C C')) (T : Tab (YV F C C')) : Tab (YV F C C') | .inl z => S z | .inr z => T (.inr z)
theorem up_law (x : O F C C' α) (T : Tab (YV F C C')) :
    lawWith (ro law) (up x) T = (lawWith (ro ν) x fun z => T (.inl z)).map fun r => (r.1, glue r.2 T) := by
  have e : T = glue (fun z => T (.inl z)) T := funext fun z => by rcases z with z | z <;> rfl
  rw [up, lawWith_via]
  refine (congrArg _ e).trans (lawWith_abs (glue · T) (fun z S => ?_) x _).symm
  rw [lawWith_call]
  rcases h : S z with _ | v
  · rw [ro_none _ h, ro_none law (z := .inl z) h, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (funext fun y => ?_))
    rcases y with y | y
    · by_cases c : y = z
      · subst c; simp [glue]
      · simp [glue, c]
    · simp [glue]
  · rw [ro_some _ h, ro_some law (z := .inl z) h, PMF.pure_map]
/-- The first parts agree, and the second parts are as they were. -/
def Tied (T T' S S' : Tab (YV F C C')) : Prop :=
  (∀ z, S' (.inl z) = S (.inl z)) ∧ (∀ z, S (.inr z) = T (.inr z)) ∧ ∀ z, S' (.inr z) = T' (.inr z)
variable [E : FirstDraws]
/-- **One run for both games.** -/
theorem couple {o : MoulinCores.Call p → Prop} {Inv : Pairs F → Prop} {P : α → Prop} {x : F.Relay C C' α} (hx : Only (Asks o) x) (hP : Leaves P x)
    (ad : ∀ y u, Early y → o y → Sync u → Inv u → u.2.desk.Admits N y)
    (step : ∀ y a b u, Early y → o y → Sync u → Inv u →
      Leaves (fun r => Inv (bothAfter named pool y a b u r)) (base C N key y u.1.1.book u.1.2.1 : O F C C' _))
    {u : Pairs F} (hs : Sync u) (hu : Inv u) {T T' : Tab (YV F C C')} (hT : ∀ z, T' (.inl z) = T (.inl z)) :
    Coupled (fun a b => ∃ v : Pairs F, P a.1.1 ∧ Sync v ∧ Inv v ∧ Keeps u.2 v.2 ∧ a.1.2 = v.1 ∧ b.1 = (a.1.1, v.2) ∧ Tied T T' a.2 b.2) 1 0
      (lawWith (ro law) (up (serveWire N key x u.1)) T) (lawWith (ro law) (serveE panel N key (x.via (adapter named pool)) u.2) T') := by
  have keep (z : RQ F C C') (u : Pairs F) (hz : Asks o z) (i : Sync u ∧ Inv u) :
      Leaves (fun r => Sync r.2 ∧ Inv r.2) (joint N key named pool z u) := by
    rcases z with (z | _ | ⟨y, a, b⟩) | z <;> try exact hz.elim
    · exact leaves_seq (step y a b u hz.1 hz.2 i.1 i.2) fun r hr => ⟨i.1.after hz.1 a b r, hr⟩
    · exact leaves_seq (leaves_any _) fun _ _ => i
  have e₁ : serveWire N key x u.1 = (fun r => (r.1, r.2.1)) <$> x.serve (joint N key named pool) u := by
    refine serve_proj Prod.fst keep (fun z u hz i => ?_) hx u ⟨hs, hu⟩
    rcases z with (z | _ | ⟨y, a, b⟩) | z <;> try exact hz.elim
    · simp only [move_second N key hz.1, via_map, base_via, joint, Functor.map_map]; rfl
    · simp only [joint, Functor.map_map]
  have e₂ : serveE panel N key (x.via (adapter named pool)) u.2 = up ((fun r => (r.1, r.2.2)) <$> x.serve (joint N key named pool) u) := by
    rw [serveE, serve_via, up, via_map, via_serve]
    refine serve_proj Prod.snd (fun z u hz i => leaves_via (keep z u hz i) _) (fun z u hz i => ?_) hx u ⟨hs, hu⟩
    rcases z with (z | _ | ⟨y, a, b⟩) | z <;> try exact hz.elim
    · simp only [adapter, First.relay, serve_map, serve_call, move_first panel N key hz.1 _ _ _ _ _ (ad y u hz.1 hz.2 i.1 i.2), onFirst, via_map,
        base_via, joint, Functor.map_map, i.1.book, i.1.vault]
      simp only [bothAfter, i.1.vault]
    · simp only [adapter, serve_call, joint, port, via_map, via_call, Functor.map_map]
  rw [e₁, e₂, up_law, up_law, lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp, funext hT]
  refine coupled_maps _ fun r hr => ?_
  have := lawWith_leaves (serve_keeps keep hx hP u ⟨hs, hu⟩) _ r hr
  have k := (serve_lands (h := joint N key named pool) (Inv := fun v => Sync v ∧ Keeps u.2 v.2) (fun z v hz i => ?_) hx u
    ⟨hs, rfl, rfl, rfl, rfl, subset_rfl, fun _ _ => rfl, fun _ _ => rfl⟩).law _ _ r hr
  swap
  · rcases z with (z | _ | ⟨y, a, b⟩) | z <;> try exact hz.elim
    · refine (base_made N key hz.1 _ _).seq fun r hr => ⟨i.1.after hz.1 a b r, ?_⟩
      have n := note_first v.2.desk named pool r.1.2 y r.1.1
      rw [← i.1.book, ← i.1.vault] at hr
      exact ⟨n.2.1.trans i.2.checked, n.2.2.1.trans i.2.answered, n.2.2.2.trans i.2.deposited, i.2.kept, i.2.made.trans (n.1.symm ▸ hr)⟩
    · exact .of (leaves_seq (leaves_any _) fun _ _ => i)
  exact ⟨r.1.2, this.1, this.2.1, this.2.2, k.2, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end MoulinCores.Run.Client
