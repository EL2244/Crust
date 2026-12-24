import ServiceJoin.JoinSteps
import ServiceJoin.ChainLiveness
/-! Join, completeness as relations, with the circuits' sizes. DerB i k: i steps, k of them read a key (hs, dv). Not covered: the provers. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.Jn
open Safe PrunedWindows CachedHistory
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (cv : Bool) (d dp : Nat) (D : List (Safe.Call W)) (K K' L L' n : Nat)
local notation "hc" => CachedHistory.hc
abbrev tr (f : Nat → W) : W := pad o (full o f 3 0) dp
/-- as the circuit: x <= t in every load -/
def LoadB (t : W) (b : Rg W) : Prop := b.x ≤ b.t ∧ Load o dp D t b
def LanesB (t : W) (n : Nat) (s : Nat → Option (Rg W) × Rg W) : Nat → Prop
  | 0 => (s 0).1 = none ∧ ∃ b, LoadB o dp D t b ∧ Walk o P cv D b n (s 0).2
  | i+1 => ∃ b w, ((s (i+1)).1 = (s i).1 ∧ b = (s i).2 ∨ (s (i+1)).1 = some (s i).2 ∧ LoadB o dp D t b) ∧ Walk o P cv D b n w ∧ Fold o D (s (i+1)).1 w (s (i+1)).2
/-- hv: 4 runs, K rows, L lifts; hs: K' rows, L' lifts; dv: n values a lane, over its child or (st) over the empty tree at anchor 0 with any child -/
inductive DerB : Nat → Nat → W → Prop
  | hs {r} : CachedHistory.DerB o P cv d dp D K' L' 1 r → DerB 1 1 r
  | hv {e rt hr sp a0 f ls} {m : Nat → Nat} : ChainCircuits.ancC o e rt hr sp ∈ D → ls.length ≤ L → liftC o ls ⊆ D → unlift o P (ancOf (val o) P e rt hr sp) ls = some a0 → m 0 + m 1 + m 2 + m 3 ≤ K →
      (∀ j < 4, HvL o D (SrvR o d D · · (m j) hr) e (f j)) → (∀ j, 4 ≤ j → f j = zero o) → Page o dp D f → cr a0 (ancOf (val o) P e rt hr sp) (tr o dp f) ∈ D → DerB 1 0 (hc o (cr a0 (ancOf (val o) P e rt hr sp) (tr o dp f)))
  | up {i k j l n0 n1 tn o0 o1 t t' u v} : DerB i k (hc o (cr n0 n1 tn)) → DerB j l (hc o (cr o0 o1 t)) → cr n0 n1 tn ∈ D → cr o0 o1 t ∈ D → o1 = n1 ∨ o1 = n0 ∨ o1 = zero o →
      (∀ i < 8, Sl o dp D tn (u i) (v i)) → Pg o dp D u v t t' → cr o0 n1 t' ∈ D → DerB (i + j + 1) (k + l) (hc o (cr o0 n1 t'))
  | dv {i k r a0 a t t' u v s} : DerB i k r → r = hc o (cr a0 a t) ∧ cr a0 a t ∈ D ∨ a0 = zero o ∧ a = zero o ∧ t = emp o (3 + dp) → (∀ i < 8, LanesB o P cv dp D t n s i) →
      (∀ i < 8, v i = u i ∨ (s i).2.f.cs o ⊆ D ∧ v i = (s i).2.f.h o) → Pg o dp D u v t t' → cr a0 a t' ∈ D → DerB (i + 1) (k + 1) (hc o (cr a0 a t'))
variable {o P cv d dp D K K' L L' n}
theorem LanesB.lanes {t s} : ∀ {i}, LanesB o P cv dp D t n s i → Lanes o P cv dp D t n s i
  | 0, ⟨a, b, c, e⟩ => ⟨a, b, c.2, e⟩ | _+1, ⟨b, w, a, e⟩ => ⟨b, w, a.imp_right (.imp_right (·.2)), e⟩
theorem fresh {t} {b : Rg W} (x : b.x ≤ b.t) (e : b.lo = b.t) : LoadB o dp D t b := ⟨x, .inr ⟨x, .inr e⟩⟩
theorem DerB.der {i k r} (h : DerB o P cv d dp D K K' L L' n i k r) : Der o P cv d dp D r := by
  induction h with
  | hs h =>
    have z : ∀ {i r}, CachedHistory.DerB o P cv d dp D K' L' i r → 0 < i := fun h => by cases h <;> omega
    generalize e1 : 1 = i at h; revert e1
    induction h with
    | hs _ _ a b c _ e f g p q => intro; exact .hs0 ⟨_, a, b⟩ c ⟨_, e, f⟩ (fun j l => let ⟨r, m, x⟩ := g j l; ⟨r, List.mem_of_getElem? m, x⟩) p q
    | up a => have := z a; omega
  | hv c _ a b _ s z p m => exact .hvS c ⟨_, a, b⟩ (fun j _ => if y : j < 4 then (s j y).imp_right fun ⟨l, lo, i, x, r, e⟩ => ⟨l, lo, i, x, r.srv, e⟩ else .inl (z j (by omega))) p m
  | up _ _ a b e s g m x y => exact .upS (start := false) x y a b e s g m
  | dv _ e l w g m x => exact .dvS (e.imp_left fun e => ⟨e.1 ▸ x, e.2⟩) (fun i z => (l i z).lanes) w g m
theorem at8 {f j} (p : Page o dp D f) (l : j < 8) : At o dp D (tr o dp f) (f j) :=
  let ⟨r, a, u⟩ := up_full 3 0 j p.1 (by omega) (by omega); ⟨r ++ spine o dp, by simp [a, spine], Up.app _ u (up_pad dp p.2)⟩
theorem pg8 {u v} (p : Page o dp D u) (q : Page o dp D v) : Pg o dp D u v (tr o dp u) (tr o dp v) := ⟨p.1, q.1, spine o dp, by simp [spine], up_pad dp p.2, up_pad dp q.2⟩
theorem tr_nil : ∀ dp, tr o dp (fun _ => zero o) = emp o (3 + dp) | 0 => rfl | l+1 => by have := tr_nil l; simp only [tr, pad] at this ⊢; rw [this]; rfl
/-- the cache's slots are slots -/
theorem _root_.LedgerRules.ChainCircuits.CachedHistory.Slot.sl {t u v} (s : Slot o dp D t u v) : Sl o dp D t u v := by
  obtain ⟨ld, im, ⟨_, _, _, _⟩, lo, te, a, b, c, e, f, g, rfl⟩ := s
  cases ld <;> cases im <;> simp only [Bool.or_self, Bool.or_true, Bool.true_or, ite_true, Bool.false_eq_true, ite_false, forall_const] at *
  · exact .drop
  · exact .take (g ▸ e.2)
  · exact c ▸ .keep
  · obtain ⟨f, rfl⟩ := f; exact .ap f a e.1 b c e.2
local notation "EB" i:max k:max r:max => Evt (fun D => DerB o P cv d dp D K K' L L' n i k r)
local notation "CA" a:max b:max f:max => hc o (cr a b (tr o dp f))
theorem up_live {i k j l n0 n1 o0 o1 f u v} (x : EB i k (CA n0 n1 f)) (y : EB j l (CA o0 o1 u)) (e : o1 = n1 ∨ o1 = n0 ∨ o1 = zero o)
    (s : ∀ j < 8, Evt fun D => Page o dp D f → Sl o dp D (tr o dp f) (u j) (v j)) : EB (i + j + 1) (k + l) (CA o0 n1 v) :=
  (x.and (y.and ((Evt.mem _).and ((Evt.mem _).and ((Evt.all 8 s).and ((Evt.page f).and ((Evt.page u).and ((Evt.page v).and (Evt.mem _))))))))).mp
    fun _ ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ => .up c1 c2 c3 c4 e (fun j z => c5 j z c6) (pg8 c7 c8) c9
theorem JoinCompleteness.triv {p : List (Safe.Call W) → Prop} (h : ∀ D, p D) : Evt p := ⟨[], fun D _ => h D⟩
/-- Bind: one step, whatever the lengths; 8 lists -/
theorem bind_live {i k j l n0 n1 o0 o1 f u v} (x : EB i k (CA n0 n1 f)) (y : EB j l (CA o0 o1 u)) (e : o1 = n1 ∨ o1 = n0 ∨ o1 = zero o)
    (s : ∀ j < 8, v j = zero o ∨ v j = u j ∨ ∃ m < 8, u j = hc o (pr (f m) (v j))) : EB (i + j + 1) (k + l) (CA o0 n1 v) := up_live x y e fun j z => by
  obtain e | e | ⟨m, a, e⟩ := s j z
  · exact JoinCompleteness.triv fun _ _ => e ▸ .drop
  · exact JoinCompleteness.triv fun _ _ => e ▸ .keep
  · exact (Evt.mem _).mp fun _ c p => .bn c e.symm (at8 p a)
/-- Merge of two services' segments (overlap allowed), with lift: one step, no key -/
theorem merge_live {i k j l n0 n1 o0 o1 f u v} (x : EB i k (CA n0 n1 f)) (y : EB j l (CA o0 o1 u)) (e : o1 = n1 ∨ o1 = n0 ∨ o1 = zero o)
    (s : ∀ j < 8, v j = u j ∨ ∃ m < 8, v j = f m ∨ ∃ l t l' t' a b, l' ≤ t ∧ u j = hc o ((sg l t a).c o) ∧ f m = hc o ((sg l' t' b).c o) ∧ v j = hc o ((sg l t' (hc o (pr (u j) (f m)))).c o)) :
    EB (i + j + 1) (k + l) (CA o0 n1 v) := up_live x y e fun j z => by
  obtain e | ⟨m, a, e | ⟨_, _, _, _, _, _, le, p, q, e⟩⟩ := s j z
  · exact JoinCompleteness.triv fun _ _ => e ▸ .keep
  · exact JoinCompleteness.triv fun _ p => e ▸ .take (at8 p a)
  · rw [e, p, q]; exact ((Evt.sub _).and (Evt.mem _)).mp fun _ c g => .mg le c.1 rfl c.2 rfl (q ▸ at8 g a)
variable (o P cv) in
def adv (b : Rg W) : Nat → Rg W | 0 => b | c+1 => (adv b c).nx o P cv
theorem adv_add (b a) : ∀ c, adv o P cv (adv o P cv b a) c = adv o P cv b (a + c) | 0 => rfl | c+1 => congrArg _ (adv_add b a c)
theorem adv_le {b : Rg W} (x : b.x ≤ b.t) : ∀ c, b.t.toNat + c < 2^64 → (adv o P cv b c).x ≤ (adv o P cv b c).t ∧ (adv o P cv b c).t.toNat = b.t.toNat + c
  | 0, _ => ⟨x, rfl⟩
  | c+1, l => by have := adv_le x c (by omega); simp only [adv, Rg.nx, UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_one] at this ⊢; omega
theorem walk_live (b) : ∀ n c, c ≤ n → Evt (Walk o P cv · b n (adv o P cv b c))
  | 0, _, l => by cases l; exact JoinCompleteness.triv fun _ => .nil
  | n+1, 0, _ => (walk_live b n 0 (Nat.zero_le _)).mp fun _ => .off
  | n+1, c+1, l => ((walk_live b n c (by omega)).and (Evt.mem _)).mp fun _ a => .on a.1 a.2
/-- the digests of the honest list are dv's -/
theorem adv_dig {lo x ka s} {p : Nat → W} (h : ∀ w, s ≤ w → p (w+1) = hc o (dj (p w) (finOf (val o) P cv ka (.ofNat w)))) : ∀ c, adv o P cv ⟨lo, x, .ofNat s, ka, p s⟩ c = ⟨lo, x, .ofNat (s + c), ka, p (s + c)⟩
  | 0 => rfl | c+1 => by rw [adv, adv_dig h c, ← Nat.add_assoc, h _ (by omega), UInt64.ofNat_add (s + c)]; rfl
variable {i k : Nat} {r a0 a : W} {u : Nat → W} (x : Evt (DerB o P cv d dp · K K' L L' n i k r)) (bs : r = CachedHistory.hc o (cr a0 a (tr o dp u)) ∨ a0 = zero o ∧ a = zero o ∧ u = fun _ => zero o)
section
include x bs
theorem dv_go {s} {wr : Nat → Bool} (l : ∀ j < 8, Evt fun D => Page o dp D u → LanesB o P cv dp D (tr o dp u) n s j) : EB (i + 1) (k + 1) (CA a0 a (fun j => if wr j then (s j).2.f.h o else u j)) :=
  (x.and ((Evt.mem (cr a0 a (tr o dp u))).and ((Evt.all 8 l).and ((Evt.all 8 fun j _ => Evt.sub ((s j).2.f.cs o)).and ((Evt.page u).and ((Evt.page _).and (Evt.mem _))))))).mp fun _ ⟨c1, c2, c3, c4, c5, c6, c7⟩ =>
    .dv c1 (bs.imp (⟨·, c2⟩) fun ⟨e, f, g⟩ => ⟨e, f, by rw [g, tr_nil]⟩) (fun j z => c3 j z c5) (fun j z => by split; exact .inr ⟨c4 j z, rfl⟩; exact .inl rfl) (pg8 c5 c6) c7
theorem dv_one {b : Nat → Rg W} {c : Nat → Nat} {wr : Nat → Bool} (l : ∀ j < 8, wr j → c j ≤ n ∧ Evt fun D => Page o dp D u → LoadB o dp D (tr o dp u) (b j)) :
    EB (i + 1) (k + 1) (CA a0 a (fun j => if wr j then (adv o P cv (b j) (c j)).f.h o else u j)) := by
  let e := fun j => if wr j then adv o P cv (b j) (c j) else ⟨0, 0, 0, a, a⟩
  have g : ∀ j < 8, Evt fun D => Page o dp D u → ∃ b, LoadB o dp D (tr o dp u) b ∧ Walk o P cv D b n (e j) := fun j z => by
    simp only [e]; split
    · exact ((l j z ‹_›).2.and (walk_live _ _ _ (l j z ‹_›).1)).mp fun _ y p => ⟨_, y.1 p, y.2⟩
    · exact (walk_live _ n 0 (Nat.zero_le _)).mp fun _ y _ => ⟨_, fresh (UInt64.le_refl _) rfl, y⟩
  have := dv_go x bs (wr := wr) (s := fun j => (if j = 0 then none else some (e (j - 1)), e j)) fun
    | 0, z => (g 0 z).mp fun _ y p => ⟨rfl, y p⟩ | j+1, z => (g _ z).mp fun _ y p => let ⟨b, y⟩ := y p; ⟨b, _, .inr ⟨rfl, y.1⟩, y.2, .inl rfl⟩
  refine (funext fun j => ?_ : (fun j => if wr j then (e j).f.h o else u j) = fun j => if wr j then _ else u j) ▸ this
  simp only [e]; split <;> rfl
/-- Derive: no file, no anchor, no chain premise; 8 lists from any loaded start (fresh, lu, lp; x below the start allowed), any length -/
theorem dv_live {b : Nat → Rg W} {wr : Nat → Bool} (l : ∀ j < 8, wr j → Evt fun D => Page o dp D u → LoadB o dp D (tr o dp u) (b j)) : ∀ t (c : Nat → Nat), (∀ j < 8, wr j → c j ≤ (t + 1) * n ∧ (b j).t.toNat + c j < 2^64) →
    EB (i + (t + 1)) (k + (t + 1)) (CA a0 a (fun j => if wr j then (adv o P cv (b j) (c j)).f.h o else u j))
  | 0, c, h => dv_one x bs fun j z w => ⟨by simpa using (h j z w).1, l j z w⟩
  | t+1, c, h => by
    have y := dv_live l t (fun j => c j - n) fun j z w => by have := h j z w; rw [Nat.add_mul (t + 1)] at this; omega
    have := dv_one y (.inl rfl) (wr := wr) (b := fun j => adv o P cv (b j) (c j - n)) (c := fun j => c j - (c j - n)) fun j z w =>
      ⟨by omega, ((Evt.sub _).and ((l j z w).and (Evt.page u))).mp fun _ m p => ⟨(adv_le (m.2.1 m.2.2).1 _ (by have := h j z w; omega)).1, .inl ⟨m.1, by have := at8 p z; rwa [if_pos w] at this⟩⟩⟩
    refine (funext fun j => ?_ : _ = fun j => if wr j then (adv o P cv (b j) (c j)).f.h o else u j) ▸ this
    split; rw [adv_add, show c j - n + (c j - (c j - n)) = c j by omega]; rfl
/-- one list through all lanes: 8 n values a step -/
theorem dv_long {b : Rg W} {c j} (z : j < 8) (h : c ≤ (j + 1) * n) (l : Evt fun D => Page o dp D u → LoadB o dp D (tr o dp u) b) : EB (i + 1) (k + 1) (CA a0 a (fun m => if m == j then (adv o P cv b c).f.h o else u m)) := by
  have := dv_go x bs (wr := (· == j)) (s := fun m => (none, adv o P cv b (min c ((m + 1) * n)))) fun
    | 0, _ => (l.and (walk_live b n _ (by omega))).mp fun _ y p => ⟨rfl, _, y.1 p, y.2⟩
    | m+1, _ => (walk_live _ n (min c ((m + 1 + 1) * n) - min c ((m + 1) * n)) (by rw [Nat.add_mul (m + 1)]; omega)).mp fun _ y _ => ⟨_, _, .inl ⟨rfl, rfl⟩, y, .inl (by rw [adv_add]; exact congrArg (adv o P cv b) (by rw [Nat.add_mul (m + 1)]; omega))⟩
  refine (funext fun m => ?_ : _ = fun m => if m == j then (adv o P cv b c).f.h o else u m) ▸ this
  split
  · next e => rw [eq_of_beq e, Nat.min_eq_left h]
  · rfl
/-- Fold: the wallet follows 4 merges in one step; the folded fact's premise is merge_live's leaf (fo_leaf) -/
theorem fold_live {b : Nat → Rg W} (l : ∀ j < 8, Evt fun D => Page o dp D u → LoadB o dp D (tr o dp u) (b j)) {wr : Nat → Bool} (h : ∀ j, wr j → j % 2 = 1 ∧ (b (j - 1)).ka = (b j).ka ∧ (b (j - 1)).x ≤ (b (j - 1)).t) :
    EB (i + 1) (k + 1) (CA a0 a (fun j => if wr j then ((b (j - 1)).fo o (b j)).f.h o else u j)) := by
  let e := fun j => if wr j then (b (j - 1)).fo o (b j) else b j
  have ne : ∀ j, j % 2 = 0 → e j = b j := fun j z => if_neg fun w => by have := (h j w).1; omega
  have := dv_go x bs (wr := wr) (s := fun j => (if j = 0 then none else some (e (j - 1)), e j)) fun
    | 0, z => ((l 0 z).and (walk_live (b 0) n 0 (Nat.zero_le _))).mp fun _ y p => ⟨rfl, _, y.1 p, by simp only [ne 0 rfl]; exact y.2⟩
    | j+1, z => ((l _ z).and ((walk_live (b (j+1)) n 0 (Nat.zero_le _)).and (Evt.sub _))).mp fun _ y p => ⟨_, _, .inr ⟨rfl, y.1 p⟩, y.2.1,
      if w : wr (j+1) then .inr ⟨b j, congrArg some (ne j (by have := (h _ w).1; omega)), (h _ w).2.1, (h _ w).2.2, y.2.2, if_pos w⟩ else .inl (if_neg w)⟩
  refine (funext fun j => ?_ : (fun j => if wr j then (e j).f.h o else u j) = fun j => if wr j then _ else u j) ▸ this
  simp only [e]; split <;> rfl
omit x bs
variable (o P cv) in
/-- any term of D steps and merges whose words from index s on are ka's -/
inductive Lst (s : Nat) (ka : W) : Nat → Nat → W → Prop
  | bot {l a} : Lst s ka l l a
  | dn {l w a g} : Lst s ka l w a → (s ≤ w → g = finOf (val o) P cv ka (.ofNat w)) → Lst s ka l (w+1) (hc o (dj a g))
  | mg {l m l' t a b} : Lst s ka l m a → Lst s ka l' t b → l' ≤ m → l ≤ t → m < 2^64 → Lst s ka l t (hc o (pp o (sg (.ofNat l) (.ofNat m) a) (sg (.ofNat l') (.ofNat t) b)))
theorem Lst.le {s ka l t a} (h : Lst o P cv s ka l t a) : l ≤ t := by induction h <;> omega
include x in
/-- Every such list has a promise at anchor 0 that covers [max s l, t) -/
theorem any_live (n0 : 0 < n) {s ka l t y} (h : Lst o P cv s ka l t y) : t < 2^64 → s < 2^64 → ∃ lo ≤ max s l, ∃ i k u, ∃ j < 8, u j = (Rg.mk (.ofNat lo) (.ofNat l) (.ofNat t) ka y).f.h o ∧ EB i k (CA (zero o) (zero o) u) := by
  have le : ∀ {a b}, a ≤ b → b < 2^64 → UInt64.ofNat a ≤ .ofNat b := fun _ _ => by simp only [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat']; omega
  have fr := fun {l t} y (a : l ≤ t) b => dv_one x (.inr ⟨rfl, rfl, rfl⟩) (b := fun _ => ⟨.ofNat t, .ofNat l, .ofNat t, ka, y⟩) (c := fun _ => 0) (wr := fun _ => true) fun _ _ _ => ⟨Nat.zero_le _, JoinCompleteness.triv fun _ _ => fresh (le a b) rfl⟩
  have lp : ∀ {u : Nat → W} {j} {b : Rg W}, j < 8 → u j = b.f.h o → b.x ≤ b.t → Evt fun D => Page o dp D u → LoadB o dp D (tr o dp u) b := fun z e c => (Evt.sub _).mp fun _ m p => ⟨c, .inl ⟨m, e ▸ at8 p z⟩⟩
  intro t64 s64
  induction h with
  | bot => exact ⟨_, by omega, _, _, _, 0, by omega, rfl, fr _ (Nat.le_refl _) t64⟩
  | @dn l w a g h e ih =>
    by_cases c : s ≤ w
    · obtain ⟨lo, b, _, _, _, j, z, q, v⟩ := ih (by omega)
      exact ⟨lo, b, _, _, _, 0, by omega, by rw [e c, UInt64.ofNat_add]; rfl, dv_one v (.inl rfl) (c := fun _ => 1) (wr := fun _ => true) fun _ _ _ => ⟨n0, lp z q (le h.le (by omega))⟩⟩
    · exact ⟨_, by omega, _, _, _, 0, by omega, rfl, fr _ (by have := h.le; omega) t64⟩
  | @mg l m l' t a b h h' c _ m64 i1 i2 =>
    obtain ⟨lo, b1, _, _, u, j, z, q, v⟩ := i1 m64; obtain ⟨lo', b2, _, _, f, j', z', q', v'⟩ := i2 t64
    have w := merge_live v' v (.inl rfl) (v := fun i => if i = j then u i else f j') fun i _ => by split; exact .inl rfl; exact .inr ⟨j', z', .inl rfl⟩
    have := fold_live w (.inl rfl) (wr := (· == 1)) (b := fun i => if i = 0 then ⟨.ofNat lo, .ofNat l, .ofNat m, ka, a⟩ else ⟨.ofNat lo', .ofNat l', .ofNat t, ka, b⟩)
      (fun i _ => by split; exact lp z ((if_pos rfl).trans q) (le h.le m64); exact lp (j := (j + 1) % 8) (by omega) ((if_neg (by omega)).trans q') (le h'.le t64)) fun i e => by cases eq_of_beq e; exact ⟨rfl, rfl, le h.le m64⟩
    refine ⟨if m < lo' then lo' else lo, by split <;> omega, _, _, _, 1, by omega, ?_, this⟩
    have : UInt64.ofNat m < .ofNat lo' ↔ m < lo' := by simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']; omega
    simp only [Rg.fo, this, apply_ite UInt64.ofNat, BEq.rfl, ite_true, Nat.sub_self, Nat.succ_ne_self, ite_false]
end
theorem fo_leaf (a b : Rg W) : (a.fo o b).f.h o = hc o (pr (hc o ((sg a.x b.t (hc o (pr (hc o ((sg a.x a.t a.L).c o)) (hc o ((sg b.x b.t b.L).c o))))).c o)) (hc o ((un (if a.t < b.lo then b.lo else a.lo) b.t b.ka).c o))) := rfl
theorem run_live {files lo} {g p : Nat → W} (ho : Gap.Ord o.lt) (fit : ∀ y, (files y).length / 3 < 4^(d+1)) (s : ∀ w, lo ≤ w → p (w+1) = hc o (dj (p w) (g w))) {x} (l : lo < x) (h : ∀ w, lo ≤ w → w < x → Gp o files (g w) w) :
    Evt (SrvR o d · (.ofNat lo) (p lo) (x - lo) (chQuad o false files x) (p x)) := by
  have row : ∀ w, Gp o files (g w) w → ∃ r : Row W U Bool, r.OkLink o d (g w) (chQuad o false files (w+1)) ∧ r.Pass o d ∧ r.w (val o) 0 = chQuad o false files w ∧ r.n (val o) 0 = .ofNat w := fun w ⟨b1, b2, b3⟩ =>
    have q := seqQuad_find o ho b3 _ _ (fun m => b1 ((sortW_perm o _).mem_iff.1 m)) b2
    have ⟨_, r2, r3, r4⟩ := mkRowQuad_ok o d 8 (c := chQuad o false files w) (ka := g w) (w := .ofNat w) (lo := .ofNat w) (go := true) (ex := none) (List.takeWhile_sublist _).length_le (by rw [length_sortW]; exact fit w) q.1 q.2
    ⟨_, by rw [chQuad]; exact r3, r4, r2, rfl⟩
  induction l with
  | refl => obtain ⟨r, a, b, -, e⟩ := row lo (h _ (by omega) (by omega)); rw [show lo.succ - lo = 1 by omega]; exact ((Evt.sub _).and (Evt.mem _)).mp fun _ z => .one a b z.1 z.2 e.symm (s _ (Nat.le_refl _))
  | @step m l ih =>
    have l : lo < m := l
    obtain ⟨r, a, b, c, -⟩ := row m (h _ (by omega) (by omega)); rw [show m.succ - lo = m - lo + 1 by omega]
    exact ((Evt.sub _).and ((Evt.mem _).and (ih fun w a b => h w a (by omega)))).mp fun _ z => .more a b z.1 z.2.1 (s _ (by omega)) (c ▸ z.2.2)
variable (o) in
/-- the digest of a handed list: in = 0 at l -/
def dg0 (l : Nat) (g : Nat → W) : Nat → W | 0 => zero o | w+1 => if l ≤ w then hc o (dj (dg0 l g w) (g w)) else zero o
variable (o) (l : Nat → Nat) (p : Nat → Nat → W) in
/-- leaf j of hv at index x over an object at index y (y = 0: none) -/
def hl (y x j : Nat) : W := let s := fun t => sg (.ofNat (l j)) (.ofNat t) (p j t); if j < 4 ∧ l j < x then (if l j < y then hc o (pp o (s y) (s x)) else hc o ((s x).c o)) else zero o
variable (hP : P.Ok) (ho : Gap.Ord o.lt) {K0 vs s X} {A : Arch W X} (rn : Run o P (hQuad P false cv d 8 K0) vs s) (an : Ancs o P (hQuad P false cv d 8 K0) vs A.ancs)
  (fit : ∀ y, (setOf P false vs y).length / 3 < 4^(d+1)) (hw : P.dH - P.lgE ≤ 24) {l : Nat → Nat} {g p : Nat → Nat → W} (st : ∀ j w, l j ≤ w → p j (w+1) = CachedHistory.hc o (dj (p j w) (g j w))) {sz : Nat} (k4 : 4 * sz ≤ K)
include hP ho rn an fit hw
section
include st k4
theorem hv_live {m y z a0 ls} (a : A.ancs[m]? = some y) (ll : ls.length ≤ L) (u : unlift o P (y.word o P) ls = some a0) (zx : z = 0 ∨ z < P.x m)
    (h : ∀ j < 4, P.x m - max (l j) z ≤ sz ∧ ∀ w, l j ≤ w → w < P.x m → Gp o (setOf P false vs) (g j w) w) : EB 1 0 (CA a0 (y.word o P) (hl o l p z (P.x m))) := by
  obtain ⟨rfl, -, e⟩ := hr_at hP rn an hw a
  have q : ∀ j < 4, Evt fun D => HvL o D (SrvR o d D · · (P.x y.n - max (l j) z) y.hr) (.ofNat (P.x y.n)) (hl o l p z (P.x y.n) j) := fun j c => by
    unfold hl; simp only; split
    · have r := run_live ho fit (lo := max (l j) z) (fun w b => st j w (by omega)) (x := P.x y.n) (by omega) fun w b => (h j c).2 w (by omega)
      refine (r.and (Evt.sub _)).mp fun _ r => .inr ⟨.ofNat (l j), _, _, _, e ▸ r.1, r.2, ?_⟩
      split
      · rw [show max (l j) z = z by omega]; exact .inl rfl
      · rw [show max (l j) z = l j by omega]; exact .inr ⟨rfl, rfl⟩
    · exact JoinCompleteness.triv fun _ => .inl rfl
  exact ((Evt.mem _).and ((Evt.sub _).and ((Evt.all 4 q).and ((Evt.page _).and (Evt.mem _))))).mp fun _ ⟨c1, c2, c3, c4, c5⟩ =>
    .hv c1 ll c2 u (by have := (h 0 (by omega)).1; have := (h 1 (by omega)).1; have := (h 2 (by omega)).1; have := (h 3 (by omega)).1; omega) c3 (fun j b => if_neg (by omega)) c4 c5
/-- Extend: from the object at index z to the anchor y, two steps, no key -/
theorem ext_live {m y z a0 b ls i k} (a : A.ancs[m]? = some y) (ll : ls.length ≤ L) (u : unlift o P (y.word o P) ls = some b) (zx : z < P.x m)
    (h : ∀ j < 4, P.x m - max (l j) z ≤ sz ∧ ∀ w, l j ≤ w → w < P.x m → Gp o (setOf P false vs) (g j w) w) (e : EB i k (CA a0 b (hl o l p 0 z))) : EB (1 + i + 1) (0 + k) (CA a0 (y.word o P) (hl o l p 0 (P.x m))) :=
  up_live (hv_live hP ho rn an fit hw st k4 a ll u (.inr zx) h) e (.inr (.inl rfl)) fun j c => by
    by_cases c1 : j < 4 ∧ l j < P.x m
    · by_cases c2 : l j < z
      · exact (Evt.mem _).mp fun _ q t => .ex q (by have := at8 t c; simpa only [hl, pp, c1, c2, and_self, ite_true, Nat.not_lt_zero, ite_false] using this)
      · exact JoinCompleteness.triv fun _ t => .take (by have := at8 t c; simpa only [hl, pp, c1, c2, and_self, ite_true, Nat.not_lt_zero, ite_false] using this)
    · exact JoinCompleteness.triv fun _ _ => (show hl o l p 0 (P.x m) j = zero o from if_neg c1) ▸ .drop
/-- The service: 4 lists of any words that miss the files, any age; no step reads a key -/
theorem serv_live (s0 : 0 < sz) (kl : sz ≤ L) : ∀ t m y, A.ancs[m]? = some y → (∀ j < 4, P.x m - l j ≤ (t+1) * sz ∧ ∀ w, l j ≤ w → w < P.x m → Gp o (setOf P false vs) (g j w) w) →
    ∃ a0, ∃ i ≤ 2 * t + 1, EB i 0 (CA a0 (y.word o P) (hl o l p 0 (P.x m))) := by
  intro t; induction t with
  | zero => exact fun m y a h => ⟨_, 1, by omega, hv_live hP ho rn an fit hw st k4 (ls := []) a (Nat.zero_le _) rfl (.inl rfl) fun j c => (h j c).imp_left fun _ => by omega⟩
  | succ t ih =>
    intro m y a h
    by_cases c : P.x m ≤ sz
    · exact ⟨_, 1, by omega, hv_live hP ho rn an fit hw st k4 (ls := []) a (Nat.zero_le _) rfl (.inl rfl) fun j c => (h j c).imp_left fun _ => by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, sz = r + 1 := ⟨sz - 1, by omega⟩
    obtain ⟨ls, z, q, b, u⟩ := lifts_live hP an r m y a (by omega)
    have f := first hP an (P.x m - (r+1))
    obtain ⟨a0, i, li, e⟩ := ih _ z b fun j c => by
      rw [f]; have := h j c
      exact ⟨by rw [Nat.add_mul (t+1)] at this; omega, fun w a b => this.2 w a (by omega)⟩
    rw [f] at e
    exact ⟨a0, _, by omega, ext_live hP ho rn an fit hw st k4 a (by omega) u (by omega) (fun j c => (h j c).imp_left fun _ => by omega) e⟩
end
omit hP ho rn an fit hw
variable (o P cv d dp D K K' L L' n) in
/-- Val over a sized derivation at V's anchor -/
def ValB (a : W) (e : U) (ports : Rows W) : Prop := ∃ i k a0 t, DerB o P cv d dp D K K' L L' n i k (hc o (cr a0 a t)) ∧ cr a0 a t ∈ D ∧ ∀ r ∈ ports, r.b (val o) 0 = true → ∃ lo, lo ≤ r.n (val o) 0 ∧ Under o dp D ⟨lo, e, r.w (val o) 0, false⟩ t
theorem ValB.toVal {a e ports} : ValB o P cv d dp D K K' L L' n a e ports → Val o P cv d dp D a e ports := fun ⟨_, _, _, _, a, b, c⟩ => ⟨_, _, _, a.der, b, ⟨[], nofun, rfl⟩, c⟩
theorem val_of {i k a0 a e f} {ports : Rows W} (x : EB i k (CA a0 a f)) (h : ∀ r ∈ ports, r.b (val o) 0 = true → ∃ j < 8, ∃ lo, lo ≤ r.n (val o) 0 ∧ f j = hc o ((un lo e (r.w (val o) 0)).c o)) : Evt (ValB o P cv d dp · K K' L L' n a e ports) := by
  have : ∀ q : Rows W, q ⊆ ports → Evt fun D => Page o dp D f → ∀ r ∈ q, r.b (val o) 0 = true → ∃ lo, lo ≤ r.n (val o) 0 ∧ Under o dp D ⟨lo, e, r.w (val o) 0, false⟩ (tr o dp f) := fun q => by
    induction q with
    | nil => exact fun _ => JoinCompleteness.triv fun _ _ => nofun
    | cons r q ih =>
      intro s; have s := List.cons_subset.1 s
      by_cases b : r.b (val o) 0 = true
      · obtain ⟨j, z, lo, c, y⟩ := h r s.1 b
        exact ((ih s.2).and (Evt.mem _)).mp fun _ w p => List.forall_mem_cons.2 ⟨fun _ => ⟨lo, c, under8 p z w.2 y⟩, w.1 p⟩
      · exact (ih s.2).mp fun _ w p => List.forall_mem_cons.2 ⟨fun t => (b t).elim, w p⟩
  exact (x.and ((Evt.mem _).and ((Evt.page f).and (this _ (List.Subset.refl _))))).mp fun _ ⟨a, b, c, e⟩ => ⟨_, _, _, _, a, b, e c⟩
include hP ho rn an fit hw
include k4 x in
/-- The flow: 4 notes unspent on [l j, x), lists handed with in = 0; the wallet asks from b j >= l j on. Service: i' steps, no key; wallet: t' + 1 steps of dv at anchor 0 over any object r, then one step. -/
theorem join_live (s0 : 0 < sz) (kl : sz ≤ L) {ka : Nat → W} {b : Nat → Nat} {t t' m y} (a : A.ancs[m]? = some y)
    (h : ∀ j < 4, l j ≤ b j ∧ P.x m - l j ≤ (t+1) * sz ∧ P.x m - b j ≤ (t'+1) * n ∧ Span o P cv (setOf P false vs) (ka j) (l j) (P.x m)) : let g := fun j w => finOf (val o) P cv (ka j) (.ofNat w)
    ∃ a0 u, ∃ i' ≤ 2 * t + 1, EB i' 0 (CA a0 (y.word o P) (hl o l (fun j => dg0 o (l j) (g j)) 0 (P.x m))) ∧ EB (i + (t'+1)) (k + (t'+1)) (CA (zero o) (zero o) u) ∧
      EB (i' + (i + (t'+1)) + 1) (0 + (k + (t'+1))) (CA (zero o) (y.word o P) (fun j => if j < 4 ∧ b j < P.x m then hc o ((un (.ofNat (b j)) (.ofNat (P.x m)) (ka j)).c o) else zero o)) := by
  intro g
  have st : ∀ j w, l j ≤ w → dg0 o (l j) (g j) (w+1) = hc o (dj (dg0 o (l j) (g j) w) (g j w)) := fun j w c => if_pos c
  have x24 := (hr_at hP rn an hw a).2.1
  obtain ⟨a0, i', li, e⟩ := serv_live hP ho rn an fit hw (dp := dp) (K' := K') (n := n) st k4 s0 kl t m y a fun j c => ⟨(h j c).2.1, (h j c).2.2.2⟩
  have v := dv_live x (.inr ⟨rfl, rfl, rfl⟩) (b := fun j => ⟨.ofNat (b j), .ofNat (l j), .ofNat (b j), ka j, dg0 o (l j) (g j) (b j)⟩) (wr := fun j => j < 4 ∧ b j < P.x m)
    (fun j _ w => JoinCompleteness.triv fun _ _ => fresh (by have w := of_decide_eq_true w; have := (h j w.1).1; simp only [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat']; omega) rfl) t' (fun j => P.x m - b j) fun j _ w => ⟨(h j (of_decide_eq_true w).1).2.2.1, by have := of_decide_eq_true w; simp only [UInt64.toNat_ofNat']; omega⟩
  refine ⟨a0, _, i', li, e, v, bind_live e v (.inr (.inr rfl)) fun j z => ?_⟩
  by_cases w : j < 4 ∧ b j < P.x m
  · have := (h j w.1).1
    refine .inr (.inr ⟨j, z, ?_⟩)
    rw [if_pos (decide_eq_true w), if_pos w, adv_dig fun v c => st j v (by omega), show b j + (P.x m - b j) = P.x m by omega, hl]; simp only; rw [if_pos ⟨w.1, by omega⟩]; rfl
  · exact .inl (if_neg w)
/-- the wallet's own last files: hs and ap -/
theorem tail_live (hm : P.C ≤ 8) {ps : Ps W} (lp : ps.length = P.C) {m y z a0 b ls i k} (a : A.ancs[m]? = some y) (ll : ls.length ≤ L') (u : unlift o P (y.word o P) ls = some b) (zx : z ≤ P.x m)
    (c : ((cutP z ps).map (owe (P.x m))).sum ≤ K') (h : ∀ p ∈ cutP z ps, p.1 = true → Span o P cv (setOf P false vs) (kaOf (val o) cv p.2.1) p.2.2.toNat (P.x m)) (e : EB i k (CA a0 b (lf o cv ps z))) :
    EB (1 + i + 1) (1 + k) (CA a0 (y.word o P) (lf o cv ps (P.x m))) :=
  up_live ((hs_live hP ho rn an fit hm hw a (by simp [cutP, lp]) ll u c h).mp fun _ => .hs) e (.inr (.inl rfl)) fun j q => (slot_live zx (hr_at hP rn an hw a).2.1 q).mp fun _ s t => (s t).sl
include k4 x in
/-- and val passes on the honest ports at a later anchor y: service to y0, dv, one bind, own rows from y0 on -/
theorem pay_live (s0 : 0 < sz) (kl : sz ≤ L) (n0 : 0 < n) (hm : P.C ≤ 4) {ps : Ps W} (lp : ps.length = P.C) {m0 y0 m y ls} (a0 : A.ancs[m0]? = some y0) (a : A.ancs[m]? = some y) (ll : ls.length ≤ L')
    (u : unlift o P (y.word o P) ls = some (y0.word o P)) (zx : P.x m0 ≤ P.x m) (c : P.C * (P.x m - P.x m0) ≤ K') (h : ∀ p ∈ ps, p.1 = true → Span o P cv (setOf P false vs) (kaOf (val o) cv p.2.1) p.2.2.toNat (P.x m)) :
    Evt (ValB o P cv d dp · K K' L L' n (y.word o P) (.ofNat (P.x m)) ((List.range 8).map (portQuad o false cv (P.x m) ps))) := by
  have x24 := (hr_at hP rn an hw a).2.1
  let b : Nat → Nat := fun j => (ps[j]?).elim (P.x m) fun p => if p.1 then p.2.2.toNat else P.x m
  let ka : Nat → W := fun j => (ps[j]?).elim r fun p => kaOf (val o) cv p.2.1
  obtain ⟨_, _, _, -, -, -, e⟩ := join_live x hP ho rn an fit hw k4 s0 kl (l := b) (b := b) (ka := ka) (t := P.x m0) (t' := P.x m0) a0 fun j _ =>
    ⟨Nat.le_refl _, Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ s0), Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ n0), fun w p q => by
      simp only [b, ka] at p ⊢; cases e : ps[j]? <;> simp only [e, Option.elim] at p ⊢; omega
      split at p; exact h _ (List.mem_of_getElem? e) ‹_› w p (by omega); omega⟩
  have tx : (UInt64.ofNat (P.x m0)).toNat = P.x m0 := by rw [UInt64.toNat_ofNat']; omega
  have g0 : ∀ p ∈ cutP (P.x m0) ps, p.1 = true → P.x m - p.2.2.toNat ≤ P.x m - P.x m0 ∧ Span o P cv (setOf P false vs) (kaOf (val o) cv p.2.1) p.2.2.toNat (P.x m) := fun p i q => by
    obtain ⟨p', m', rfl⟩ := List.mem_map.1 i
    have := h p' m' q
    simp only; split
    · rw [tx]; exact ⟨by omega, fun w a b => this w (by omega) b⟩
    · exact ⟨by omega, this⟩
  rw [show (fun j => if j < 4 ∧ b j < P.x m0 then _ else _) = lf o cv ps (P.x m0) from funext fun j => by
    cases e : ps[j]? with
    | none => simp [b, ka, lf, portQuad, e, Row.b, show ¬ P.x m < P.x m0 by omega]
    | some p =>
      have := (List.getElem?_eq_some_iff.1 e).1; obtain ⟨_ | _, mk, t⟩ := p
      · simp [b, ka, lf, portQuad, e, Row.b, owesQuad, show ¬ P.x m < P.x m0 by omega]
      · by_cases c : t.toNat < P.x m0 <;> simp [b, ka, lf, portQuad, e, Row.b, Row.n, Row.w, owesQuad, c, port, nxt, show j < 4 by omega]] at e
  refine val_of (tail_live hP ho rn an fit hw (by omega) lp a ll u zx (Nat.le_trans (owe_le _ fun p i q => (g0 p i q).1) (by simpa [cutP, lp] using c)) (fun p i q => (g0 p i q).2) e) fun r i t => ?_
  obtain ⟨j, z, rfl⟩ := List.mem_map.1 i
  exact ⟨j, List.mem_range.1 z, _, UInt64.le_refl _, by simp only [lf, t, ite_true]; rfl⟩
end LedgerRules.ChainCircuits.Jn
#print axioms LedgerRules.ChainCircuits.Jn.pay_live
#print axioms LedgerRules.ChainCircuits.Jn.any_live
#print axioms LedgerRules.ChainCircuits.Jn.DerB.der
#print axioms LedgerRules.ChainCircuits.Jn.serv_live
#print axioms LedgerRules.ChainCircuits.Jn.dv_live
#print axioms LedgerRules.ChainCircuits.Jn.dv_long
#print axioms LedgerRules.ChainCircuits.Jn.bind_live
#print axioms LedgerRules.ChainCircuits.Jn.merge_live
#print axioms LedgerRules.ChainCircuits.Jn.fold_live
#print axioms LedgerRules.ChainCircuits.Jn.join_live
#print axioms LedgerRules.ChainCircuits.Jn.val_of
#print axioms LedgerRules.ChainCircuits.Jn.ValB.toVal
#print axioms LedgerRules.ChainCircuits.Jn.tail_live
