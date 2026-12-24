import MoulinTables.Witness.Shares
import MoulinTables.Statement.Honest
import MoulinCores.Witness.Play

/-! # The game can be played and won

A forger with no bound on its work finds a short key for `t` and signs the empty message with the nonce zero. It may first run any other adversary
that lists this message nowhere, such as the honest coordinator on other messages. It wins exactly as often as the key passes its test. So the
theorem is no statement about a game that cannot be won. -/
noncomputable section
namespace MoulinTables.Witness
open Common Common.KeyOnly Function Classical
open MoulinCores (commitment Valid)
open MoulinCores.Witness (zero_valid found steal leaves_bind leaves_map mem_law pr_one only_bind only_pure only_map only_call only_forM only_mapM)
open scoped ENNReal
variable {p : Profile} {α β : Type}

/-- The forger. It runs `A`, asks for the key and signs. -/
def thief (A : Adversary p α) : Adversary p (Bytes × Sig) := do
  let _ ← A
  match ← ask .key with
  | some k => steal hashed k
  | none => pure ([], ⟨[], 0, 0⟩)
/-- The call lists no empty message. -/
def Spares (x : Bytes ⊕ Call p) : Prop := ∀ j l, x = .inr (.list j l) → l.msg ≠ []

theorem leaves_any {Q : Type} {R : Q → Type} {P : α → Prop} (c : Prog Q R α) (h : ∀ a, P a) : Leaves P c := by
  induction c with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_seq {Q : Type} {R : Q → Type} {P : β → Prop} (c : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) :
    Leaves P (c >>= f) := (leaves_bind c f).2 (leaves_any c h)
theorem leaves_fmap {Q : Type} {R : Q → Type} {P : β → Prop} (c : Prog Q R α) {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> c) :=
  (leaves_map f c).2 (leaves_any c h)
theorem leaves_elim {Q : Type} {R : Q → Type} {P : β → Prop} (o : Option α) {c : Prog Q R β} {f : α → Prog Q R β} (h : Leaves P c)
    (h' : ∀ a, Leaves P (f a)) : Leaves P (o.elim c f) := by cases o; exacts [h, h' _]

/-- The later book has the same key, and signs no more empty message. -/
structure Kept (B B' : Book p) : Prop where (key : B'.key = B.key) (signed : [] ∉ B.signed → [] ∉ B'.signed)
variable (C C' : Finset p.Party) (Q : ℕ)
theorem act_keeps (B : Book p) (k : Public) (x : Call p) (hx : Spares (.inr x)) : Leaves (fun o => Kept B o.2) (B.act C C' Q k x) := by
  cases x <;> simp only [Book.act] <;> repeat' first
    | exact Kept.mk rfl id
    | exact Kept.mk rfl fun h e => (List.mem_cons.1 e).elim (fun e => hx _ _ rfl e.symm) h
    | refine leaves_elim _ ?_ fun _ => ?_
    | refine leaves_fmap _ fun _ => ?_
    | refine leaves_seq _ fun _ => ?_
    | split
    | change Kept _ _

variable {key : Key} (H : Bytes → Out)
/-- The hash as a fixed function, and the vault under the key. -/
def world (key : Key) : (x : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inl x, V => pure (H x, V)
  | .inr x, V => Vault.answer key x V
theorem fixed_world (key : Key) (c : Code p α) (V : Vault p) : fixed H (c.serve (keeper key) V) = lawWith (world H key) c V := by
  induction c generalizing V with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b V)
  | ask x k ih => cases x with
    | inl x => exact (ih (H x) V).trans (PMF.pure_bind (H x, V) fun r => lawWith (world H key) (k r.1) r.2).symm
    | inr x => exact congrArg (Vault.answer key x V).bind (funext fun r => ih r.1 r.2)
/-- The key that the vault shows. -/
def shownKey (key : Key) : Option Public := if KeyTest key.2 then some key.pub else none
/-- The empty message is not signed, and the book holds no key but the one that was shown. -/
def Unsigned (key : Key) (B : Book p) : Prop := [] ∉ B.signed ∧ (B.key = shownKey key ∨ B.key = none ∧ (B.keyed → shownKey key = none))
theorem key_step {B : Book p} (h : Unsigned key B) (V) :
    ∀ r ∈ (lawWith (world H key) (Book.step C C' Q .key B) V).support, r.1.1 = shownKey key ∧ r.1.2.key = shownKey key ∧ Unsigned key r.1.2 := by
  intro r hr
  unfold Book.step at hr
  split at hr
  · next k e =>
    have e' : B.key = shownKey key := h.2.resolve_right fun x => by simp [e] at x
    rw [mem_lawWith_pure.1 hr]; exact ⟨e.symm.trans e', e', h⟩
  · next e =>
    dsimp only at hr
    split_ifs at hr with k
    · have e' : shownKey key = none := h.2.elim (fun x => x.symm.trans e) fun x => x.2 k
      rw [mem_lawWith_pure.1 hr]; exact ⟨e'.symm, e.trans e'.symm, h⟩
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      rw [vault, lawWith_call] at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
      exact ⟨rfl, rfl, h.1, .inl rfl⟩
theorem step_unsigned (x : Call p) (hx : Spares (.inr x)) {B : Book p} (h : Unsigned key B) (V) :
    ∀ r ∈ (lawWith (world H key) (Book.step C C' Q x B) V).support, Unsigned key r.1.2 := by
  intro r hr
  by_cases e : x = .key
  · subst e; exact (key_step C C' Q H h V r hr).2.2
  unfold Book.step at hr
  split at hr
  · next k e' =>
    obtain ⟨a, b⟩ := lawWith_leaves (act_keeps C C' Q B k x hx) V r hr
    exact ⟨b h.1, .inl (a.trans (h.2.resolve_right fun x => by simp [e'] at x))⟩
  · split at hr
    · exact absurd rfl e
    · rw [mem_lawWith_pure.1 hr]; exact h

/-- The host of `around`. -/
abbrev preparers : (x : Bytes ⊕ Call p) → Book p → Code p (Two (fun _ => Out) Call.Reply x × Book p)
  | .inl x, B => (·, B) <$> hash x
  | .inr x, B => Book.step C C' Q x B
theorem around_eq (A : Adversary p α) : around C C' Q A = A.serve (preparers C C' Q) {} := by
  unfold around; congr
theorem run_unsigned (A : Adversary p α) (hA : Only Spares A) {B : Book p} (h : Unsigned key B) (V) :
    ∀ r ∈ (lawWith (world H key) (A.serve (preparers C C' Q) B) V).support, Unsigned key r.1.2 := by
  induction A generalizing B V with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact h
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hA b hb) h V r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    refine ih _ (hA.2 _) ?_ _ r hr
    rcases x with x | x
    · obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hy; exact h
    · exact step_unsigned C C' Q H x hA.1 h V y hy

theorem hash_world (x : Bytes) (V) : lawWith (world (p := p) H key) (hash x) V = pure (H x, V) := by rw [hash, lawWith_call]; rfl
theorem steal_world (k : Public) (B : Book p) (V) : lawWith (world H key) ((steal hashed k).serve (preparers C C' Q) B) V =
    pure ((([], ⟨commitment H k.pk [] 0, modq (scale (sampleInBall (H (commitment H k.pk [] 0))) (found k).1), fun _ => false⟩), B), V) := by
  simp only [steal, hashed, challengeOf, digest, bind_assoc, pure_bind, serve_seq, serve_call, serve_pure, bind_map_left, lawWith_seq, hash_world,
    lawWith_pure]
  simp only [pure, PMF.pure_bind]
  rfl

/-- The game under one key. -/
def under' (key : Key) (A : Adversary p (Bytes × Sig)) : P Prop := do
  let (((msg, s), B), _) ← (around C C' Q A).serve (keeper key) {}
  pure ((← accepts call 55 key.pub.pk msg s) ∧ B.key ≠ none ∧ msg ∉ B.signed)
theorem thief_ends (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4) (A : Adversary p α) (hA : Only Spares A) :
    ∀ a ∈ (fixed H (under' C C' Q key (thief A))).support, a ↔ KeyTest key.2 := by
  intro a ha
  rw [under', Threshold.Witness.mem_support_fixed_bind] at ha
  obtain ⟨r, hr, ha⟩ := ha
  rw [fixed_world, around_eq, thief, serve_seq] at hr
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  have o := run_unsigned C C' Q H A hA ⟨List.not_mem_nil, .inr ⟨rfl, False.elim⟩⟩ _ y hy
  rw [serve_seq, ask, serve_call] at hr
  obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨e1, e2, o'⟩ := key_step C C' Q H o _ z hz
  rw [e1] at hr
  obtain ⟨⟨⟨msg, s⟩, B⟩, V⟩ := r
  replace ha : ∃ b ∈ (fixed H (accepts call 55 key.pub.pk msg s)).support, a = (b ∧ B.key ≠ none ∧ msg ∉ B.signed) := by
    obtain ⟨b, hb, ha⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 ha
    exact ⟨b, hb, (PMF.mem_support_pure_iff _ _).1 ha⟩
  obtain ⟨b, hb, rfl⟩ := ha
  by_cases hk : KeyTest key.2
  · rw [shownKey, if_pos hk] at hr e2
    erw [steal_world] at hr
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, -⟩ := (PMF.mem_support_pure_iff _ _).1 hr
    have f := epsilon_spec (p := fun s : Pair => size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image key.pub.1.2 s = key.pub.2) ⟨key.2, h1, h2, rfl⟩
    have v := zero_valid H (key.1, found key.pub) f.1 f.2.1 []
    have pk : Key.pub (key.1, found key.pub) = key.pub := Prod.ext rfl f.2.2
    simp only [pk, Valid, accepts, verify_fixed, pure_bind] at v
    refine iff_of_true ⟨?_, by simp [e2], o'.1⟩ hk
    rw [(PMF.mem_support_pure_iff _ _).1 hb]
    exact of_eq_true (Prog.ret.inj v)
  · rw [shownKey, if_neg hk] at hr e2
    obtain ⟨⟨-, rfl⟩, -⟩ := Prod.mk.inj (mem_lawWith_pure.1 hr) |>.imp_left Prod.mk.inj
    exact iff_of_false (fun h => h.2.1 e2) hk

theorem pr_zero {c : P Prop} (h : ∀ H : Bytes → Out, ∀ a ∈ (fixed H c).support, ¬ a) : Pr c = 0 := by
  have : law c (fun _ => none) True = 0 := by_contra fun n => let ⟨H, e⟩ := mem_law.1 n; h H _ e trivial
  rw [Pr, this]; rfl

/-- **The game can be won.** Under each profile, corrupt set and cap, the forger with no bound on its work wins exactly as often as a stock key passes
the key test, which is at least 0.66. It may first run any adversary that lists the empty message nowhere. -/
theorem winnable (A : Adversary p α) (hA : Only Spares A) :
    Pr (game C C' Q (thief A)) = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal ∧ 0.66 ≤ Pr (game C C' Q (thief A)) := by
  have e : Pr (game C C' Q (thief A)) = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal := by
    rw [show game C C' Q (thief A) = sample (ideal Stock.key) >>= fun key => under' C C' Q key (thief A) from rfl, MoulinCores.Hash.pr_sample,
      ← mean_ind, mean_congr (g' := fun key => ind (KeyTest key.2)) _ fun key hkey => ?_]
    · simp only [ideal, mean_bind', mean_pure', mean_const]
    · have s : key.2 ∈ Stock.key.support := by
        simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey
        obtain ⟨_, -, s, hs, rfl⟩ := hkey; exact hs
      have t (H) := thief_ends C C' Q H (Stock.key_short s).1 (Stock.key_short s).2 A hA
      by_cases hk : KeyTest key.2
      · rw [pr_one fun H a ha => (t H a ha).2 hk, ind_pos hk, ENNReal.ofReal_one]
      · rw [pr_zero fun H a ha x => hk ((t H a ha).1 x), ind_neg hk, ENNReal.ofReal_zero]
  refine ⟨e, e ▸ ?_⟩
  refine (ENNReal.ofReal_le_iff_le_toReal ?_).1 keysPass
  rw [← mean_ind]; exact mean_ind_ne_top _ _

theorem only_each {Z : Type} {R : Z → Type} {P : Z → Prop} {n : ℕ} {f : Fin n → Prog Z R α} (h : ∀ i, Only P (f i)) : Only P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => rw [each_succ]; exact only_bind (h 0) fun _ => only_bind (ih fun i => h i.succ) fun _ => trivial
theorem spares_hash (x : Bytes) : Only Spares (hashed (p := p) x) := only_call fun _ _ e => nomatch e
theorem spares_ask {x : Call p} (h : Spares (.inr x)) : Only Spares (ask x) := only_call h
theorem asks_spares (n : Name) (k i : ℕ) : Only Spares (asks (p := p) n k i) := by
  induction k generalizing i with
  | zero => trivial
  | succ k ih => exact only_bind (only_call fun _ _ e => nomatch e) fun _ => by split; exacts [trivial, ih _]
theorem rounds_spares (S : List p.Party) (n : Name) (toss : Toss) (plan : List ℕ) (D : List Fp) (i : ℕ) : Only Spares (rounds S n toss plan D i) := by
  induction plan generalizing D i with
  | nil => trivial
  | cons more plan ih =>
    refine only_bind (only_mapM (fun _ => ?_) _) fun _ => only_bind (asks_spares ..) fun _ => by split; exacts [trivial, ih ..]
    exact spares_ask fun _ _ e => nomatch e
theorem serve_spares (k : Public) (sums : List Sums) {l : Listing p} (h : l.msg ≠ []) (plan : List ℕ) : Only Spares (serveList C k sums l plan) := by
  simp only [serveList, challengeOf, digest, accepts, verify, recompute]
  repeat' first
    | exact only_pure _
    | exact spares_hash _
    | exact rounds_spares ..
    | exact only_call fun _ _ e => by cases e <;> exact h
    | refine only_each fun _ => ?_
    | refine only_bind ?_ fun _ => ?_
    | refine only_map _ ?_
    | refine only_forM (fun _ => ?_) _
    | refine only_mapM (fun _ => ?_) _
    | split
/-- The honest coordinator lists no message but its own. -/
theorem coordinate_spares (v : Choices p) {msg msg' : Bytes} (h : msg ≠ []) (h' : msg' ≠ []) : Only Spares (coordinate C v msg msg') := by
  simp only [coordinate, stock]
  repeat' first
    | exact only_pure _
    | exact serve_spares _ _ _ h _
    | exact serve_spares _ _ _ h' _
    | exact only_call fun _ _ e => nomatch e
    | refine only_bind ?_ fun _ => ?_
    | refine only_map _ ?_
    | refine only_forM (fun _ => ?_) _
    | refine only_mapM (fun _ => ?_) _
    | split

/-- **The game can be won after an honest run.** The forger first runs the code of the honest coordinator on two other messages. -/
theorem winnable_after (v : Choices p) {msg msg' : Bytes} (h : msg ≠ []) (h' : msg' ≠ []) :
    0.66 ≤ Pr (game C C' Q (thief (coordinate C v msg msg'))) := (winnable C C' Q _ (coordinate_spares C v h h')).2

end MoulinTables.Witness
