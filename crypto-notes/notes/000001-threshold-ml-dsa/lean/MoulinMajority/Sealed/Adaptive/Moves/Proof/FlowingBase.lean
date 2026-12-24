import MoulinMajority.Sealed.Adaptive.Moves.Proof.Eval
import MoulinMajority.Sealed.Adaptive.Moves.Proof.FlowingLabels
import MoulinMajority.Sealed.Adaptive.Proof.TablesBox
/-! # The reads that the step changes, the rules that they keep, and a rule for simulations -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Flow
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions (pairOf)
open MoulinMajority.Adaptive.Sealed.Many (runOut runOut_ask low lowLaw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}

abbrev At (G : Setup) := (Cell G ⊕ Extra G) ⊕ Ora
abbrev Pr (G : Setup) := Party G × Party G
abbrev Seeded (G : Setup) := Party G × Source × Dig
/-- A run key under a name with its labels, or the first seed of a draw on a hash. -/
abbrev Name (G : Setup) := (Option (Handle G) × Dig × Pr G × Labels G) ⊕ Seeded G
abbrev Rest (G : Setup) := Labels G ⊕ Unit
abbrev Rest.Ans (G : Setup) : Rest G → Type := Two (fun _ => PairStreams) fun _ => Dig
def restLaw (G : Setup) : (x : Rest G) → PMF (Rest.Ans G x) := laws (fun _ => unif _) fun _ => unif _
/-- The run key of the pair p among the new parties R. -/
abbrev runName (h : Option (Handle G)) (rid : Dig) (p : Pr G) (R : Finset (Party G)) : Name G := .inl (h, rid, p, rising h R p)
/-- The pair, the labels of its run key, and the labels of the stream from a to b. -/
def Marks (h : Option (Handle G)) (R : Finset (Party G)) (a b : Party G) (p : Pr G) (n l : Labels G) : Prop := pairOf a b = p ∧ rising h R p = n ∧ nums h R a b = l
def fits : Name G → Rest G → Prop | .inl k, .inl x => ∃ R a b, Marks k.1 R a b k.2.2.1 k.2.2.2 x | .inr _, .inr _ => True | _, _ => False
/-- A read of a plain cell; a call of the oracle under a run key or a seed; a run key, under the first name or not; seeds; a stream of a key run, under the
true name or not, with the pad that takes the place of its late pad; another late pad; the key and the streams of wide integers; a call of the oracle under such a key; and the release of a name. -/
inductive Read (G : Setup)
  | cell (z : At G) | ask (y : Dig) (x : Rest G) | run (h : Option (Handle G)) (rid : Dig) (p : Pr G) (n : Labels G) (first : Bool) | seeds (k : Seeded G)
  | flow (h : Option (Handle G)) (rid : Dig) (a b : Party G) (R : Finset (Party G)) (sure : Bool) | pad (h : Option (Handle G)) (rid : Dig) (a b : Party G) (n : Labels G)
  | source (k : Seeded G) | wide (k : Seeded G) | wider (y : Dig) | «show» (k : Name G)
abbrev Read.Ans : Read G → Type
  | cell z => Below G z | ask _ x => Rest.Ans G x | run .. | source _ | «show» _ => Dig | seeds _ => Fin 64 → Dig | flow .. => PairStreams × Pad | pad .. => Pad
  | wide _ | wider _ => Fin 4 → Stream
abbrev Reads (G : Setup) := Prog (Read G) Read.Ans
def get (a : Read G) : Reads G a.Ans := .ask a .ret
abbrev seedsAt (k : Seeded G) : At G := .inl (.inl (.seeds k.1 k.2.1 k.2.2))
abbrev sourceAt (k : Seeded G) : At G := .inl (.inr (.source k.1 k.2.1 k.2.2))
abbrev wideAt (k : Seeded G) : At G := .inl (.inr (.wide k.1 k.2.1 k.2.2))
abbrev widerAt (y : Dig) : At G := .inl (.inr (.base (.wide y)))
abbrev padAt (h : Option (Handle G)) (rid : Dig) (a b : Party G) (n : Labels G) : At G := .inl (.inr (.pad h rid a b n))
def baseAt (y : Dig) : Rest G → At G | .inl n => .inl (.inl (.base (.streams y n))) | .inr _ => .inl (.inr (.base (.source y)))
def baseAs (y : Dig) : (x : Rest G) → Below G (baseAt y x) → Rest.Ans G x | .inl _, v => v | .inr _, v => v
def readBase (y : Dig) (x : Rest G) : Low G (Rest.Ans G x) := .ask (baseAt y x) fun v => .ret (baseAs y x v)
def nameOf : Name G → Low G Dig | .inl k => peek (.run k.1 k.2.1 k.2.2.1 k.2.2.2) | .inr k => .ask (seedsAt k) fun v => .ret (v 0)
/-- The late pad p takes its place in the streams f. -/
def crossed (f : PairStreams) (p : Pad) : PairStreams × Pad := (update f .online p, f .online)
/-- The reads before the step. -/
def before : (a : Read G) → Low G a.Ans
  | .cell z => call z | .ask y x => readBase y x | .run h rid p n _ => peek (.run h rid p n) | .seeds k => call (seedsAt k)
  | .flow h rid a b R _ => .ask (.inl (.inr (.run h rid (pairOf a b) (rising h R (pairOf a b))))) fun y => readBase y (.inl (nums h R a b)) >>= fun f =>
      .ask (padAt h rid a b (marks h R a b)) fun p => .ret (crossed f p)
  | .pad h rid a b n => call (padAt h rid a b n) | .source k => .ask (seedsAt k) fun v => readBase (v 0) (.inr ())
  | .wide k => .ask (seedsAt k) fun v => readBase (v 0) (.inr ()) >>= fun y => call (widerAt y) | .wider y => call (widerAt y) | .show k => nameOf k
/-- The table of a name in a key run. A changed name reads its own table, or the sum of the true table and a difference. -/
def table (sum : Bool) (h : Option (Handle G)) (rid : Dig) (a b : Party G) (sure : Bool) : Low G PairStreams :=
  if sure then peek (.flow rid a b) else if sum then do pure ((← peek (.flow rid a b)) + (← peek (.off h rid a b))) else peek (.off h rid a b)
/-- The reads after it. With raw the late pad still lies beside the table, and without hid the wide integers are read in the oracle. -/
def after (raw sum hid : Bool) : (a : Read G) → Low G a.Ans
  | .cell z => call z | .ask y x => readBase y x | .run h rid p n first => if first then look (.key rid p) else peek (.run h rid p n)
  | .seeds k => call (seedsAt k)
  | .flow h rid a b R sure => table sum h rid a b sure >>= fun f => .ask (padAt h rid a b (marks h R a b)) fun p => .ret (if raw then crossed f p else (f, p))
  | .pad h rid a b n => call (padAt h rid a b n) | .source k => call (sourceAt k)
  | .wide k => if hid then call (wideAt k) else .ask (sourceAt k) fun y => call (widerAt y) | .wider y => call (widerAt y) | .show k => nameOf k
abbrev Shown (G : Setup) := List (Name G × Dig)
abbrev Keyring (G : Setup) := List (Seeded G × Dig)
abbrev BoxCalls (G : Setup) := Prog (Many.Ask Dig (Name G) (Rest G) ⊕ At G) (Many.Up Dig (Name G) (Rest.Ans G) (Below G))
/-- The reads as calls of the box. The first seed of a draw that was shown is its name. -/
def boxing : (a : Read G) → Shown G → BoxCalls G (a.Ans × Shown G)
  | .cell z, s => .ask (.inr z) fun y => .ret (y, s)
  | .ask y x, s => .ask (.inl (.ask y x)) fun v => .ret (v, s)
  | .run h rid p n _, s => .ask (.inl (.peek (.inl (h, rid, p, n)))) fun y => .ret (y, s)
  | .seeds k, s => .ask (.inr (seedsAt k)) fun w => .ret ((s.find? (·.1 = .inr k)).elim w fun p => update w 0 p.2, s)
  | .flow h rid a b R _, s => .ask (.inl (.eval (runName h rid (pairOf a b) R) (.inl (nums h R a b)))) fun f =>
      .ask (.inr (padAt h rid a b (marks h R a b))) fun p => .ret (crossed f p, s)
  | .pad h rid a b n, s => .ask (.inr (padAt h rid a b n)) fun y => .ret (y, s)
  | .source k, s => .ask (.inl (.eval (.inr k) (.inr ()))) fun v => .ret (v, s)
  | .wide k, s => .ask (.inl (.eval (.inr k) (.inr ()))) fun y => .ask (.inr (widerAt y)) fun v => .ret (v, s)
  | .wider y, s => .ask (.inr (widerAt y)) fun v => .ret (v, s)
  | .show k, s => .ask (.inl (.show k)) fun n => .ret (n, s ++ [(k, n)])
abbrev BoxAt (G : Setup) := Many.Spot Dig (Name G) (Rest G) ⊕ At G
abbrev Boxed (G : Setup) : BoxAt G → Type := Many.Low Dig (Name G) (Rest.Ans G) (Below G)
abbrev boxedLaw (G : Setup) : (z : BoxAt G) → PMF (Boxed G z) := lowLaw (restLaw G) (belowLaw G)
abbrev joint (late : Bool) := Law.nest (boxing (G := G)) (low (Y := Rest.Ans G) (V := Below G) fits (fun _ _ => True) late)

/-! ## The rules -/
/-- The names under which streams were read; those under which none will be; the first names of run keys and the true names; the new parties under each identifier; and the names and the
keys of wide integers that were shown. -/
structure Book (G : Setup) where
  (used : List (Name G)) (closed : Name G → Prop) (first sure : Dig × Pr G → Option (Option (Handle G))) (role : Dig → Option (Finset (Party G))) (shown : Shown G) (keys : Keyring G)
/-- The cells that the box passes by. -/
def Side : At G → Prop
  | .inl (.inl (.key ..)) | .inl (.inl (.seeds ..)) | .inl (.inl (.base (.streams ..))) | .inl (.inr (.run ..)) | .inl (.inr (.flow ..)) | .inl (.inr (.off ..))
  | .inl (.inr (.source ..)) | .inl (.inr (.base (.source _))) => False
  | _ => True
/-- The cells of late pads and of wide integers. -/
def Far : At G → Prop | .inl (.inr (.pad ..)) | .inl (.inr (.wide ..)) | .inl (.inr (.base (.wide _))) => True | _ => False
def Plain (z : At G) : Prop := Side z ∧ ¬ Far z
variable (m : ℕ) (b : Book G)
def Book.Free (k : Name G) : Prop := k ∉ b.used ∧ b.closed k
def Book.Out (k : Name G) : Prop := k ∈ b.shown.map (·.1)
/-- No stream will take this late pad. -/
def Book.Dead (h : Option (Handle G)) (rid : Dig) (x y : Party G) (n : Labels G) : Prop := ∀ R, marks h R x y = n → b.Free (runName h rid (pairOf x y) R)
def Book.Allows : Read G → Prop
  | .cell z => Plain z
  | .ask y x => ∀ p ∈ b.shown, ¬ (p.2 = y ∧ fits p.1 x)
  | .run h rid p n first => (b.Out (.inl (h, rid, p, n)) ∨ b.Free (.inl (h, rid, p, n))) ∧ (first ↔ b.first (rid, p) = some h ∧ rising h ∅ p = n)
  | .seeds k => b.Out (.inr k) ∨ b.Free (.inr k)
  | .flow h rid x y R sure => (runName h rid (pairOf x y) R ∈ b.used ∧ b.used.length ≤ m) ∧ (sure ↔ b.sure (rid, pairOf x y) = some h) ∧ b.role rid = some R
  | .pad h rid x y n => b.Dead h rid x y n
  | .source k | .wide k => .inr k ∈ b.used ∧ b.used.length ≤ m
  | .wider y => ∀ p ∈ b.keys, p.2 ≠ y
  | .show k => (k ∈ b.used ∧ b.used.length ≤ m) ∧ ∀ h rid p n, k = .inl (h, rid, p, n) → b.first (rid, p) ≠ some h
def Book.next : (a : Read G) → a.Ans → Book G
  | .show k, n => { b with shown := b.shown ++ [(k, n)] } | .source k, n => { b with keys := b.keys ++ [(k, n)] } | _, _ => b
structure Turns (b' : Book G) : Prop where
  (shown : b'.shown = b.shown) (keys : b'.keys = b.keys) (used : b.used ⊆ b'.used) (free : ∀ k, b.Free k → b'.Free k)
  (first : ∀ c h, b.first c = some h → b'.first c = some h) (sure : ∀ c h, b.sure c = some h → b'.sure c = some h) (role : ∀ c R, b.role c = some R → b'.role c = some R)
  first' : ∀ c h, b'.first c = some h → b.first c = some h ∨ ∀ n, .inl (h, c.1, c.2, n) ∉ b.used ∧ ¬ b.Free (.inl (h, c.1, c.2, n))
  sure' : ∀ c h, b'.sure c = some h → b.sure c = some h ∨ ∀ n, .inl (h, c.1, c.2, n) ∉ b.used
/-- Each read is allowed by the book of its time, and the end meets P. -/
inductive Lawful (P : α → Book G → Prop) : Book G → Reads G α → Prop
  | ret {b a} : P a b → Lawful P b (.ret a)
  | draw {b γ} {q : PMF γ} {k} : (∀ c ∈ q.support, Lawful P b (k c)) → Lawful P b (.draw q k)
  | ask {b a k} : b.Allows m a → (∀ y, Lawful P (b.next a y) (k y)) → Lawful P b (.ask a k)
  | move {b b' p} : Turns b b' → Lawful P b' p → Lawful P b p
variable {m b}
theorem Lawful.bind {P P'} {p : Reads G α} {f : α → Reads G β} (h : Lawful m P b p) (u : ∀ a b, P a b → Lawful m P' b (f a)) : Lawful m P' b (p >>= f) := by
  induction h with
  | ret h => exact u _ _ h
  | draw _ ih => exact .draw ih
  | ask a _ ih => exact .ask a ih
  | move a _ ih => exact .move a ih
theorem Lawful.map {P P'} {p : Reads G α} (f : α → β) (h : Lawful m P b p) (u : ∀ a b, P a b → P' (f a) b) : Lawful m P' b (f <$> p) :=
  h.bind fun a b v => .ret (u a b v)
theorem Lawful.mono {P P'} {p : Reads G α} (h : Lawful m P b p) (u : ∀ a b, P a b → P' a b) : Lawful m P' b p := bind_pure p ▸ h.bind (f := pure) fun a b v => .ret (u a b v)
theorem Lawful.eval {P} {p : Reads G α} (h : Lawful m P b p) (g) : ∃ b', P (eval g p) b' := by
  induction h with
  | ret h => exact ⟨_, h⟩
  | draw _ ih => exact ih _ (Set.Nonempty.some_mem _)
  | ask _ _ ih => exact ih _
  | move _ _ ih => exact ih

/-! ## Tables that agree -/
section
variable {Z : Type} {V : Z → Type} {E : Z → Prop} {T : Tab V} {z : Z}
def mask (E : Z → Prop) (T : Tab V) : Tab V := fun z => if E z then none else T z
theorem mask_off (h : ¬ E z) (v) : mask E (put T z v) = put (mask E T) z v := funext fun y => by
  by_cases c : y = z
  · subst c; rw [put_self, mask, if_neg h, put_self]
  · rw [put_ne _ _ c, mask, mask, put_ne _ _ c]
theorem mask_on (h : E z) (v) : mask E (put T z v) = mask E T := funext fun y => by
  by_cases c : y = z
  · subst c; rw [mask, mask, if_pos h, if_pos h]
  · rw [mask, mask, put_ne _ _ c]
end
abbrev headAt (k : Seeded G) : BoxAt G := .inl (.name (.inr k))
def Seedy (z : BoxAt G) : Prop := ∃ k, z = headAt k ∨ z = .inr (seedsAt k)
def Seedy' (z : At G) : Prop := ∃ k, z = seedsAt k
/-- The seeds of a draw are its name and a table for the rest. -/
def Sown (b : Book G) (T : Tab (Boxed G)) (T' : Tab (Below G)) (k : Seeded G) : Prop :=
  if .inr k ∈ b.used then T (headAt k) = none ∧ T (.inr (seedsAt k)) = none ∧ T' (seedsAt k) = none ∨
    ∃ (n : Dig) (w : Fin 64 → Dig), T (headAt k) = some n ∧ T (.inr (seedsAt k)) = some w ∧ T' (seedsAt k) = some (update w 0 n)
  else T (headAt k) = none ∧ T (.inr (seedsAt k)) = T' (seedsAt k) ∧ (¬ b.Free (.inr k) → T' (seedsAt k) = none)
structure Kin (r : BoxAt G → At G → Prop) (b : Book G) (T : Tab (Boxed G)) (T' : Tab (Below G)) : Prop where
  (twin : Many.Twin r (mask Seedy T) (mask Seedy' T')) (sown : ∀ k, Sown b T T' k)
  (out : ∀ p ∈ b.shown, p.1 ∈ b.used) (known : ∀ k n, (.inr k, n) ∈ b.shown → T (headAt k) = some n)
variable {r r' : BoxAt G → At G → Prop} {b' : Book G} {T : Tab (Boxed G)} {T' : Tab (Below G)} {K : Prog (BoxAt G) (Boxed G) Bool}
theorem Kin.move (h : Kin r b T T') (u : Turns b b') (p : Many.Pairs (Boxed G) (Below G) r') (le : ∀ z z', r z z' → r' z z') : Kin r' b' T T' := by
  refine ⟨h.twin.grow p le, fun k => ?_, fun p c => u.used (h.out p (u.shown ▸ c)), fun k n c => h.known k n (u.shown ▸ c)⟩
  have := h.sown k
  unfold Sown at *
  by_cases c : .inr k ∈ b.used
  · rw [if_pos c] at this; rwa [if_pos (u.used c)]
  rw [if_neg c] at this
  split_ifs with c'
  · have e := this.2.2 fun f => (u.free _ f).1 c'
    exact .inl ⟨this.1, this.2.1.trans e, e⟩
  · exact ⟨this.1, this.2.1, fun f => this.2.2 fun f' => f (u.free _ f')⟩
theorem Kin.read (h : Kin r b T T') (p : Many.Pairs (Boxed G) (Below G) r) {z z'} (e : r z z') (n : ¬ Seedy z) (n' : ¬ Seedy' z') (c : Boxed G z → Below G z')
    (hc : ∀ v, HEq v (c v)) (law : (boxedLaw G z).map c = belowLaw G z') {k k'}
    (next : ∀ v T T', Kin r b T T' → lazy (boxedLaw G) (k v) T true = lazy (belowLaw G) (k' (c v)) T' true) :
    lazy (boxedLaw G) (.ask z k) T true = lazy (belowLaw G) (.ask z' k') T' true := by
  have same := h.twin.same _ _ e
  rw [mask, mask, if_neg n, if_neg n'] at same
  refine MoulinMajority.Sealed.Many.both_eq c law (Many.map_heq (p.type e) hc same) fun v => next v _ _ ⟨?_, fun k => ?_, h.out, fun k y m => ?_⟩
  · rw [mask_off n, mask_off n']; exact h.twin.put p e (hc v)
  · have := h.sown k
    unfold Sown at *
    rwa [put_ne _ _ fun w : headAt k = z => n ⟨k, .inl w.symm⟩, put_ne _ _ fun w : .inr (seedsAt k) = z => n ⟨k, .inr w.symm⟩,
      put_ne _ _ fun w : seedsAt k = z' => n' ⟨k, w.symm⟩]
  · rw [put_ne _ _ fun w : headAt k = z => n ⟨k, .inl w.symm⟩]; exact h.known k y m
theorem seeds_inj {k k' : Seeded G} (e : seedsAt k = seedsAt k') : k = k' := by
  obtain ⟨_, _, _⟩ := k; obtain ⟨_, _, _⟩ := k'; cases e; rfl
/-- The name of a draw in use is its first seed. -/
theorem Kin.head (h : Kin r b T T') {k : Seeded G} (u : .inr k ∈ b.used) {K : Dig → _} {K' : Dig → _}
    (next : ∀ n T T', Kin r b T T' → T (headAt k) = some n → lazy (boxedLaw G) (K n) T true = lazy (belowLaw G) (K' n) T' true) :
    lazy (boxedLaw G) (.ask (headAt k) K) T true = lazy (belowLaw G) (.ask (seedsAt k) fun v => K' (v 0)) T' true := by
  have s := h.sown k
  rw [Sown, if_pos u] at s
  rcases s with ⟨e₁, e₂, e₃⟩ | ⟨n, w, e₁, e₂, e₃⟩
  swap; · rw [lazy_ask_some _ e₁, lazy_ask_some _ e₃, update_self]; exact next n T T' h e₁
  rw [lazy_new _ e₁, lazy_new _ e₃]
  refine Eq.trans ?_ (MoulinMajority.Sessions.avg_unif_set (X := Fin 64 → Dig) (Y := Dig) (· 0) (fun x y => update x 0 y) (fun _ _ => update_self ..)
    (fun _ _ => by simp) _).symm
  rw [Key.avg_comm]
  refine congrArg (avg (unif Dig)) (funext fun n => ?_)
  rw [← fill_true (K n) (z := .inr (seedsAt k)) ((put_ne _ _ (by nofun)).trans e₂)]
  refine congrArg (avg (unif (Fin 64 → Dig))) (funext fun w => ?_)
  have e : put (put T (headAt k) n) (.inr (seedsAt k)) w (headAt k) = some n := (put_ne _ _ (by nofun)).trans (put_self ..)
  simp only [update_self]
  refine next n _ _ ⟨?_, fun k' => ?_, h.out, fun k' y m => ?_⟩ e
  · rw [mask_on ⟨k, .inr rfl⟩, mask_on ⟨k, .inl rfl⟩, mask_on ⟨k, rfl⟩]; exact h.twin
  · by_cases c : k' = k
    · subst c; rw [Sown, if_pos u]; exact .inr ⟨n, w, e, put_self .., put_self ..⟩
    · have := h.sown k'
      unfold Sown at *
      rwa [put_ne _ _ (by nofun), put_ne _ _ fun w : headAt k' = headAt k => c (by cases w; rfl),
        put_ne _ _ fun w : (.inr (seedsAt k') : BoxAt G) = .inr (seedsAt k) => c (seeds_inj (Sum.inr.inj w)), put_ne _ _ (by nofun), put_ne _ _ fun w => c (seeds_inj w)]
  · have := h.known k' y m
    rwa [put_ne _ _ (by nofun), put_ne _ _ fun w : headAt k' = headAt k => by cases w; rw [e₁] at this; cases this]
theorem Kin.seeds (h : Kin r b T T') {k : Seeded G} (u : b.Out (.inr k) ∨ b.Free (.inr k)) {K : (Fin 64 → Dig) → _} {K'}
    (next : ∀ v T T', Kin r b T T' → lazy (boxedLaw G) (K v) T true = lazy (belowLaw G) (K' v) T' true) :
    lazy (boxedLaw G) (.ask (.inr (seedsAt k)) fun w => K ((b.shown.find? (·.1 = .inr k)).elim w fun p => update w 0 p.2)) T true =
      lazy (belowLaw G) (.ask (seedsAt k) K') T' true := by
  have s := h.sown k
  cases e : b.shown.find? (·.1 = .inr k) with
  | some p =>
    obtain ⟨_, n⟩ := p
    have m := List.mem_of_find?_eq_some e
    have v := List.find?_some e
    cases of_decide_eq_true v
    have := h.known k n m
    rw [Sown, if_pos (h.out _ m)] at s
    rcases s with ⟨e₁, -⟩ | ⟨n', w, e₁, e₂, e₃⟩ <;> rw [e₁] at this <;> cases this
    rw [lazy_ask_some _ e₂, lazy_ask_some _ e₃]; exact next _ T T' h
  | none =>
    have f := u.resolve_left fun o => by obtain ⟨p, m, e'⟩ := List.mem_map.1 o; exact List.find?_eq_none.1 e p m (decide_eq_true e')
    rw [Sown, if_neg f.1] at s
    refine MoulinMajority.Sealed.Many.both_eq (ν := boxedLaw G) (ν' := belowLaw G) (z := .inr (seedsAt k)) (z' := seedsAt k) (fun v => v) (PMF.map_id _) (Option.map_id'.trans s.2.1) fun v => next v _ _ ⟨?_, fun k' => ?_, h.out, fun k' y m => ?_⟩
    · rw [mask_on ⟨k, .inr rfl⟩, mask_on ⟨k, rfl⟩]; exact h.twin
    · by_cases c : k' = k
      · subst c; rw [Sown, if_neg f.1, put_ne _ _ (by nofun), put_self, put_self]; exact ⟨s.1, rfl, fun n => (n f).elim⟩
      · have := h.sown k'
        unfold Sown at *
        rwa [put_ne _ _ (by nofun), put_ne _ _ fun w : (.inr (seedsAt k') : BoxAt G) = .inr (seedsAt k) => c (seeds_inj (Sum.inr.inj w)),
          put_ne _ _ fun w => c (seeds_inj w)]
    · rw [put_ne _ _ (by nofun)]; exact h.known k' y m
theorem Kin.show (h : Kin r b T T') {k n} (u : k ∈ b.used) (e : ∀ k', k = .inr k' → T (headAt k') = some n) : Kin r (b.next (.show k) n) T T' :=
  ⟨h.twin, h.sown, fun p m => (List.mem_append.1 m).elim (h.out p) fun m => by cases List.mem_singleton.1 m; exact u,
    fun k' y m => (List.mem_append.1 m).elim (h.known k' y) fun m => by cases List.mem_singleton.1 m; exact e _ rfl⟩

theorem Kin.source (h : Kin r b T T') {k n} : Kin r (b.next (.source k) n) T T' := ⟨h.twin, h.sown, h.out, h.known⟩

/-! ## Simulations -/
/-- The read a gives one answer on both sides. -/
def Takes (late : Bool) (g : (a : Read G) → Low G a.Ans) (r : Book G → BoxAt G → At G → Prop) (b : Book G) (a : Read G) : Prop :=
  ∀ T T' K (K' : a.Ans → Low G Bool), Kin (r b) b T T' →
    (∀ y T T', Kin (r b) (b.next a y) T T' → lazy (boxedLaw G) (K (y, (b.next a y).shown, (b.next a y).shown)) T true = lazy (belowLaw G) (K' y) T' true) →
    lazy (boxedLaw G) (joint late a (b.shown, b.shown) >>= K) T true = lazy (belowLaw G) (g a >>= K') T' true
theorem simulated {late : Bool} {g : (a : Read G) → Low G a.Ans} {r : Book G → BoxAt G → At G → Prop} (pairs : ∀ b, Many.Pairs (Boxed G) (Below G) (r b))
    (grow : ∀ b b', Turns b b' → ∀ z z', r b z z' → r b' z z') (still : ∀ b a y, r (b.next a y) = r b) (takes : ∀ b a, b.Allows m a → Takes late g r b a)
    {p : Reads G Bool} (h : Lawful m (fun _ _ => True) b p) : ∀ T T', Kin (r b) b T T' →
    lazy (boxedLaw G) (runOut p (joint late) (b.shown, b.shown)) T true = lazy (belowLaw G) (p.via g) T' true := by
  induction h with
  | ret => intros; rfl
  | draw _ ih =>
    exact fun T T' i => (lazy_drawn ..).trans ((le_antisymm (avg_le_avg fun c u => (ih c u T T' i).le) (avg_le_avg fun c u => (ih c u T T' i).ge)).trans (lazy_drawn ..).symm)
  | ask a _ ih =>
    intro T T' i
    rw [runOut_ask]
    exact takes _ _ a T T' _ _ i fun y T T' i => ih y T T' ((still _ _ y).symm ▸ i)
  | move u _ ih => exact fun T T' i => u.shown ▸ ih T T' (i.move u (pairs _) (grow _ _ u))
theorem kin_start (p : Many.Pairs (Boxed G) (Below G) r) (e : b.shown = []) : Kin r b (fun _ => none) fun _ => none := by
  have (Z) (V : Z → Type) (E : Z → Prop) : mask (V := V) E (fun _ => none) = fun _ => none := funext fun _ => ite_self _
  refine ⟨?_, fun k => ?_, e ▸ nofun, e ▸ nofun⟩
  · rw [this, this]; exact ⟨fun _ _ u => Many.heq_none (p.type u), fun _ _ => rfl, fun _ _ => rfl⟩
  · unfold Sown; split_ifs
    exacts [.inl ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, fun _ => rfl⟩]
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Flow
