import Flurry.Proof.VeilCalm
import Common.MLDSA
import Common.Oracle
import Common.Basic
import Common.Prog
/-! # States that wait in the box, and the parts that both halves of the step share -/
noncomputable section
open Common
namespace Flurry.Veiled
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Z Z' σ τ α β : Type} {V : Z → Type} {V' : Z' → Type} (A : Mat) {m m' : Mem G}

abbrev Wait (G : Setting) := ℕ → Label G → Dig × Cover → (Pair → Cover) → Prop
/-- W holds of each offer and of each token that is not bound, with its context, what it sent and its encoding. -/
def Pend (m : Mem G) (W : Wait G) : Prop :=
  (∀ o a, m.offers o = some a → W o (.piece a.grp a.i) a.sent fun x => ofPlain (image A x)) ∧
  ∀ n a k, m.tokens n = some a → a.bound = none → m.keys a.key = some k → W n (k.token k.i) (a.cm, a.sw) (tokenPad A k)
/-- The states m' hold no new offer or free token, none with a number outside P, and keys keep their contexts. -/
structure Less (P : ℕ → Prop) (m m' : Mem G) : Prop where
  next : m.next ≤ m'.next
  offers : ∀ o a, m'.offers o = some a → P o ∧ m.offers o = some a
  tokens : ∀ n a, m'.tokens n = some a → a.bound = none → P n ∧ m.tokens n = some a
  keys : ∀ n a k', m.tokens n = some a → m'.keys a.key = some k' →
    ∃ k, m.keys a.key = some k ∧ k'.token k'.i = k.token k.i ∧ k'.D = k.D
variable {A}
theorem Pend.less {P} {W W' : Wait G} (h : Pend A m W) (l : Less P m m') (i : ∀ j st v e, P j → W j st v e → W' j st v e) :
    Pend A m' W' := by
  refine ⟨fun o a ha => i _ _ _ _ (l.offers o a ha).1 (h.1 o a (l.offers o a ha).2), fun n a k' ha hb hk => ?_⟩
  obtain ⟨p, ha⟩ := l.tokens n a ha hb
  obtain ⟨k, hk, e, e'⟩ := l.keys n a k' ha hk
  rw [e, show tokenPad A k' = tokenPad A k from congrArg (fun D : Finset (Party G) => fun x => full (enc (G.row #D).b (image A x))) e']
  exact i _ _ _ _ p (h.2 n a k ha hb hk)
abbrev Quiet (m m' : Mem G) := Less (fun _ => True) m m'
theorem keys_same {a : Token G} {k' : Key G} (h : m.keys a.key = some k') :
    ∃ k, m.keys a.key = some k ∧ k'.token k'.i = k.token k.i ∧ k'.D = k.D := ⟨k', h, rfl, rfl⟩
theorem keys_update {κ k k1} (hk : m.keys κ = some k) (e : k1.token k1.i = k.token k.i ∧ k1.D = k.D) (κ' k')
    (h : update m.keys κ (some k1) κ' = some k') : ∃ k, m.keys κ' = some k ∧ k'.token k'.i = k.token k.i ∧ k'.D = k.D := by
  by_cases c : κ' = κ
  · subst c; rw [update_self] at h; cases h; exact ⟨k, hk, e⟩
  · rw [update_of_ne c] at h; exact ⟨k', h, rfl, rfl⟩
theorem keys_new (inv : m.Inv) {κ} (hk : m.keys κ = none) (k1 n a k') (ha : m.tokens n = some a)
    (h : update m.keys κ k1 a.key = some k') : ∃ k, m.keys a.key = some k ∧ k'.token k'.i = k.token k.i ∧ k'.D = k.D := by
  obtain ⟨-, k, e, -⟩ := inv.tokens n a ha
  rw [update_of_ne (by rintro rfl; rw [hk] at e; cases e)] at h; exact ⟨k', h, rfl, rfl⟩
theorem quiet_of (n : m.next ≤ m'.next) (o : m'.offers = m.offers) (t : m'.tokens = m.tokens)
    (k : ∀ n a k', m.tokens n = some a → m'.keys a.key = some k' →
      ∃ k, m.keys a.key = some k ∧ k'.token k'.i = k.token k.i ∧ k'.D = k.D) : Quiet m m' :=
  ⟨n, fun _ _ h => ⟨trivial, o ▸ h⟩, fun _ _ h _ => ⟨trivial, t ▸ h⟩, k⟩
theorem quiet_key {κ k k1} (hk : m.keys κ = some k) (n : m'.next = m.next) (o : m'.offers = m.offers)
    (t : m'.tokens = m.tokens) (u : m'.keys = update m.keys κ (some k1)) (e : k1.token k1.i = k.token k.i ∧ k1.D = k.D) :
    Quiet m m' := quiet_of n.ge o t fun _ _ _ _ h => keys_update hk e _ _ (u ▸ h)
theorem quiet_refl : Quiet m m := quiet_of le_rfl rfl rfl fun _ _ _ _ => keys_same
theorem quiet_taken {n} (e : m'.next = m.next) (o : m'.offers = m.offers) (t : m'.tokens = update m.tokens n none)
    (k : m'.keys = m.keys) : Quiet m m' :=
  ⟨e.ge, fun _ _ h => ⟨trivial, o ▸ h⟩, fun j a h _ => ⟨trivial, by
    rw [t] at h
    by_cases c : j = n
    · subst c; rw [update_self] at h; cases h
    · rwa [update_of_ne c] at h⟩, fun _ _ _ _ h => keys_same (k ▸ h)⟩
theorem quiet_answer {n κ k ct e} (hk : m.keys κ = some k) : Quiet m (m.afterAnswer n κ k ct e) :=
  have q := quiet_taken (m := m) (m' := m.taken n) rfl rfl rfl rfl
  ⟨le_rfl, q.offers, q.tokens, fun _ _ _ _ h => keys_update hk (by exact ⟨rfl, rfl⟩) _ _ h⟩
theorem less_open (inv : m.Inv) {o a} (ha : m.offers o = some a) (k) : Less (· ≠ o) m (m.afterOpen o k) := by
  obtain ⟨-, -, h1, h2⟩ := inv.offers o a ha
  refine ⟨le_rfl, fun j b h => ?_, fun j b h _ => ⟨?_, h⟩, keys_new inv h1 _⟩
  · have c : j ≠ o := by rintro rfl; simp [Mem.afterOpen] at h
    exact ⟨c, (update_of_ne c ..).symm.trans h⟩
  · rintro rfl; exact nomatch h2.symm.trans h
theorem less_reveal (inv : m.Inv) {κ n k a} (hk : m.keys κ = some k) (ha : m.tokens n = some a) (pk msg ct) :
    Less (· ≠ n) m (m.afterReveal κ n k pk a msg ct) := by
  refine ⟨le_rfl, fun j b h => ⟨?_, h⟩, fun j b h hb => ?_, fun _ _ _ _ h => keys_update hk (by exact ⟨rfl, rfl⟩) _ _ h⟩
  · rintro rfl; exact nomatch (inv.offers j b h).2.2.2.symm.trans ha
  · have c : j ≠ n := by
      rintro rfl
      simp only [Mem.afterReveal, update_self, Option.some.injEq] at h
      subst h; cases hb
    exact ⟨c, (update_of_ne c ..).symm.trans h⟩
theorem Pend.old (inv : m.Inv) {W W' : Wait G} (h : Pend A m W) (i : ∀ j st v e, j < m.next → W j st v e → W' j st v e) :
    Pend A m W' := h.less (P := (· < m.next)) ⟨le_rfl, fun o a h => ⟨(inv.offers o a h).1, h⟩,
      fun n a h _ => ⟨(inv.tokens n a h).1, h⟩, fun _ _ _ _ => keys_same⟩ i
/-- The states e v hold one more state, with the number next. -/
def Adds (A : Mat) (m : Mem G) (e : Dig × Cover → Mem G) (st : Label G) (f : Pair → Cover) : Prop :=
  ∀ v, (e v).next = m.next + 1 ∧ ∀ W, Pend A m W → W m.next st v f → Pend A (e v) W
theorem adds_offer (grp i) : Adds A m (m.afterOffer grp i) (.piece grp i) fun x => ofPlain (image A x) :=
  fun v => ⟨rfl, fun W h w => ⟨fun o a ha => by
    by_cases c : o = m.next
    · subst c; simp only [Mem.afterOffer, update_self, Option.some.injEq] at ha; subst ha; exact w
    · exact h.1 o a ((update_of_ne c ..).symm.trans ha), h.2⟩⟩
theorem adds_commit {κ k} (hk : m.keys κ = some k) : Adds A m (m.afterCommit κ) (k.token k.i) (tokenPad A k) :=
  fun v => ⟨rfl, fun W h w => ⟨h.1, fun n a k' ha hb hk' => by
    by_cases c : n = m.next
    · subst c; simp only [Mem.afterCommit, update_self, Option.some.injEq] at ha; subst ha
      obtain rfl := Option.some.inj (hk.symm.trans hk'); exact w
    · exact h.2 n a k' ((update_of_ne c ..).symm.trans ha) hb hk'⟩⟩

variable {g : (z : Z) → V z} {g' : (z : Z') → V' z} {c : Code G σ V} {c' : Code G τ V'} {rho : Rho} {I : Mem G → Prop}
  {S : Mem G → σ → τ → Prop} {B : Mem G → σ → Prop}
theorem quiet_hook (q : ∀ m', Quiet m m' → ∀ s t, S m s t → S m' s t) {p : Act σ V α} {p' : Act τ V' α} {Pre m0 e}
    (h : ALe g g' (S m) p p' fun _ => S m) (pre : ∀ s t, Pre s t → S m s t) (q0 : Quiet m m0) (q1 : ∀ a, Quiet m (e a)) :
    Hook g g' I S B Pre p p' m0 e :=
  h.conseq pre (fun r s t h => .inl (by cases r; exacts [q _ q0 s t h, q _ (q1 _) s t h])) fun _ _ h => h.elim
/-- The guarded codes keep the relation if their calm parts keep it at the same public states and the other four parts do. -/
theorem hooks_guard (inv : m.Inv) (q : ∀ m', Quiet m m' → ∀ s t, S m s t → S m' s t)
    (h : ∀ x s t, S m s t → Common.fixed g (c.g x s) = Common.fixed g' (c'.g x t))
    (f : ∀ y s t, S m s t → Common.fixed g (c.h y s) = Common.fixed g' (c'.h y t))
    (note : ∀ y d s t, S m s t → S m (c.note y d s) (c'.note y d t))
    (keep : ∀ κ k r w s, ALe g g' (S m) (c.keep m κ k r w s) (c'.keep m κ k r w s) fun _ => S m)
    (enter : ∀ κ k r w s v, ALe g g' (S m) (c.enter m κ k r w s v) (c'.enter m κ k r w s v) fun _ => S m)
    (answer : ∀ n k a ct w e b, ALe g g' (S m) (c.answer m n k a ct w e b) (c'.answer m n k a ct w e b) fun _ => S m)
    (give : ∀ k j x, ALe g g' (S m) (c.give m k j x) (c'.give m k j x) fun _ => S m)
    (take : ∀ k j x tag, ALe g g' (S m) (c.take m k j x tag) (c'.take m k j x tag) fun _ => S m)
    (offer : ∀ grp i, Hook g g' I S B (S m) (c.offer m grp i) (c'.offer m grp i) m fun out => m.afterOffer grp i out.1)
    (commit : ∀ κ k, m.keys κ = some k → Hook g g' I S B (S m) (c.commit m k) (c'.commit m k) m (m.afterCommit κ))
    (opens : ∀ o a k, m.offers o = some a → a.grp = k.grp → a.i = k.i → a.sent = (k.ds k.i, k.body) →
      Hook g g' I S B (S m) (c.open m o k) (c'.open m o k) m fun _ => m.afterOpen o k)
    (reveal : ∀ κ n k a ct pk msg, m.keys κ = some k → m.tokens n = some a → a.key = κ → a.bound = none →
      Hook g g' I S B (S m) (c.reveal m n k a ct) (c'.reveal m n k a ct) m fun _ => m.afterReveal κ n k pk a msg ct) :
    Hooks g g' (guard c) (guard c') rho A (fun _ _ _ => True) (fun _ _ _ => True) I S B m where
  h := h
  f := f
  note := note
  name _ _ s t := by refine q _ ?_ s t; exact quiet_of le_rfl rfl rfl fun _ _ _ _ => keys_same
  vouch _ _ _ s t _ _ _ _ := by refine q _ ?_ s t; exact quiet_of le_rfl rfl rfl fun _ _ _ _ => keys_same
  taken _ _ _ _ s t _ _ _ := by refine q _ ?_ s t; exact quiet_taken rfl rfl rfl rfl
  offer grp i _ := offer grp i
  «open» o e a sum kid ha ok := ALe.test_bind _ (fun _ =>
    (opens o a (newKey e a sum kid) ha ok.1 rfl (Prod.ext ok.2.2.2.1 rfl)).conseq
    (fun _ _ h => h.1) (fun _ _ _ h => .inl h) fun _ _ h => h) fun _ _ _ h => h.1
  agree _ _ _ _ _ := quiet_hook q (give _ _ _) (fun _ _ h => h) quiet_refl
    fun _ => quiet_of le_rfl rfl rfl fun _ _ _ _ => keys_same
  check _ _ _ _ hk _ _ := quiet_hook q (.each fun _ => .ite _ (fun _ => (take _ _ _ _).bind (fun _ => .pure _ fun _ _ h => h)
    fun _ _ h => h) fun _ => .pure _ fun _ _ h => h) (fun _ _ h => h) quiet_refl
    fun _ => by split_ifs; exacts [quiet_key hk rfl rfl rfl rfl (by exact ⟨rfl, rfl⟩), quiet_refl]
  keep _ _ _ _ _ _ hk _ := quiet_hook q (keep _ _ _ _ _) (fun _ _ h => h.1) quiet_refl
    fun _ => quiet_key hk rfl rfl rfl rfl (by exact ⟨rfl, rfl⟩)
  commit := commit
  reveal κ n k d a _ _ _ _ _ msg hk _ ha ok := ALe.test_bind _ (fun _ =>
    (reveal κ n k a _ d.1 msg hk ha ok.2.2.2.2.1 ok.2.2.2.2.2.1).conseq
      (fun _ _ h => h.1) (fun _ _ _ h => .inl h) fun _ _ h => h) fun _ _ _ h => h.1
  answer _ _ _ _ _ _ _ _ _ _ _ _ hk := quiet_hook q (answer _ _ _ _ _ _ _) (fun _ _ h => h.1) (quiet_taken rfl rfl rfl rfl)
    fun _ => quiet_answer hk
  enter _ _ _ _ _ _ _ _ _ _ := quiet_hook q (.test_bind _ (fun _ => (enter _ _ _ _ _ _).bind (fun _ => .test_bind _
      (fun _ => .pure _ fun _ _ h => h) fun _ _ _ h => h) fun _ _ h => h) fun _ _ _ h => h) (fun _ _ h => h.1) quiet_refl
    fun _ => quiet_of (Nat.le_succ _) rfl rfl (keys_new inv
      (Option.eq_none_iff_forall_ne_some.2 fun k e => (inv.keys _ k e).1.false) _)
  give _ _ _ _ _ hk _ _ := quiet_hook q (give _ _ _) (fun _ _ h => h) quiet_refl
    fun _ => quiet_key hk rfl rfl rfl rfl (by exact ⟨rfl, rfl⟩)
  take _ _ _ _ _ _ hk _ := quiet_hook q (.each fun _ => .ite _ (fun _ => (take _ _ _ _).bind (fun _ => .pure _ fun _ _ h => h)
    fun _ _ h => h) fun _ => .pure _ fun _ _ h => h) (fun _ _ h => h) quiet_refl
    fun _ => quiet_key hk rfl rfl rfl rfl (by exact ⟨rfl, rfl⟩)
end Flurry.Veiled
