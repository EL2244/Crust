import Model.AR.BxA
set_option linter.unusedSimpArgs false
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {x y : SB K}
attribute [local irreducible] unifT

def isVk : KN K → Bool | .vk .. => true | _ => false
theorem grow_push (x : SB K) (n : KN K) : Grow x (x.1.push n, x.2) :=
  grow_of rfl rfl (fun _ _ h => h) (fun _ _ h => h) ⟨[n], rfl⟩ (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun _ _ _ _ h _ => h)
    (seen_same rfl rfl)
theorem ev_push0 (x : SB K) (n : KN K) (hn : n ∉ x.1.names → ¬ Due' (x.1.push n) n)
    (ht : ∀ k i j th w, n = .der k (.vtag i j th w) → look x.1.priv (k, .vtag i j th w) = none) : Ev0 x (x.1.push n, x.2) := ⟨grow_push x n, fun s =>
  { s with
    sent := SentOk.push (a := x.1) (l := [n]) s.sent rfl rfl (fun _ _ h => h) fun k i j th w m => ht k i j th w (List.mem_singleton.1 m).symm
    made := fun e he => let ⟨a, h1, h2⟩ := s.made e he; ⟨a, by simp [ISt.push]; omega, h2⟩
    opened := fun m v h => (s.opened m v h).imp_right fun ⟨a, b, c, d, e, f, g, i⟩ => ⟨a, b, c, d, e, f, (grow_push x n).mem g, i⟩
    due := due_nil.2 fun m d => by
      by_cases c : m ∈ x.1.names
      · exact due_nil.1 s.due m ⟨c, d.2⟩
      · have : m = n := by have := d.1; simp [ISt.push] at this; exact this.resolve_left c
        subst this; exact hn c d }⟩
def isLow : KN K → Bool | .vk .. => false | .der .. => false | _ => true
theorem isLow.vk {n : KN K} (h : isLow n = true) : isVk n = false := by cases n <;> first | rfl | cases h
theorem still_push (x : SB K) {n : KN K} (hp : isPair n = false) (hv : isVk n = false) : Still x (x.1.push n, x.2) :=
  ⟨rfl, fun _ _ h => h, rfl, rfl, rfl, fun _ h => .inl h, fun h p => by
    have := pair_len p
    simp only [ISt.push, List.length_append, List.length_singleton] at this
    refine Nat.lt_of_le_of_ne (by omega) fun e => ?_
    simp [ISt.name, ISt.push, e, hp] at p, fun _ _ _ _ _ h => (List.mem_append.1 h).resolve_right fun q => by
      rw [← List.mem_singleton.1 q] at hv; cases hv⟩
theorem ev_push (x : SB K) (n : KN K) (hp : isPair n = false) (hv : isVk n = false)
    (ht : ∀ k i j th w, n = .der k (.vtag i j th w) → look x.1.priv (k, .vtag i j th w) = none) : Ev x (x.1.push n, x.2) :=
  (ev_push0 x n (fun _ ⟨_, _, _, _, _, _, e, _⟩ => by rw [e] at hv; cases hv) ht).lift (still_push x hp hv) rfl
theorem ev_low (x : SB K) {n : KN K} (hn : isLow n = true) : Ev0 x (x.1.push n, x.2) :=
  ev_push0 x n (fun _ ⟨_, _, _, _, _, _, e, _⟩ => by rw [e] at hn; cases hn) fun _ _ _ _ _ e => by rw [e] at hn; cases hn
theorem ev_push' (x : SB K) {n : KN K} (hn : isLow n = true) (hp : isPair n = false := by rfl) : Ev x (x.1.push n, x.2) :=
  (ev_low x hn).lift (still_push x hp (isLow.vk hn)) rfl
theorem ev_see (x : SB K) (a : Y) : Ev x ({ x.1 with seen := a :: x.1.seen }, x.2) :=
  Ro.ev (b := { x.1 with seen := a :: x.1.seen }) ⟨rfl, fun _ _ h => h, fun _ h => List.mem_cons_of_mem _ h,
    fun s => ⟨s.1, fun c z h1 h2 => List.mem_cons_of_mem _ (s.2 c z h1 h2)⟩, fun _ _ h => .inl h⟩
theorem ev_tau (x : SB K) {t : Table Bytes Y} (h : ∀ a v, look x.1.τ a = some v → look t a = some v) : Ev x ({ x.1 with τ := t }, x.2) :=
  Ev0.up ⟨grow_of rfl rfl h (fun _ _ h => h) ⟨[], by simp⟩ (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun _ _ _ _ h _ => h)
    (seen_same rfl rfl), fun s => { s with }⟩
theorem ev_early (x : SB K) {t : Table (GK K) Big} (h : ∀ a v, look x.1.early a = some v → look t a = some v) :
    Ev x ({ x.1 with early := t }, x.2) :=
  Ev0.up ⟨grow_of rfl rfl (fun _ _ h => h) (fun _ _ h => h) ⟨[], by simp⟩ (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun _ _ _ _ h _ => h)
    fun n c z _ hv q => by
      rw [seen_sec _ hv] at q ⊢; revert q; dsimp only
      cases look x.1.priv (n, c) with
      | some u => exact id
      | none => exact h _ _, fun s => { s with }⟩
theorem grow_priv {k : GK K} (z : Big) (h : look x.1.priv k = none) (l : List Y) (hn : ∀ e u, k.2 = .nonce e u → z.y ∉ x.1.seen)
    (t : Table (GK K) Big) (ht : ∀ a u, a.2.isEcho = true → look x.1.early a = some u → (a = k → u = z) ∧ (a ≠ k → look t a = some u)) :
    Grow x ({ x.1 with priv := (k, z) :: x.1.priv, seen := l ++ x.1.seen, early := t }, x.2) :=
  grow_of rfl rfl (fun _ _ h => h) (fun _ _ h => h) ⟨[], by simp⟩ (fun _ _ h' => bx_keep h h') (fun _ h => h)
    (fun _ h => List.mem_append_right _ h) (fun n e per v q a => (bx_new q).elim id fun ⟨e1, e2⟩ =>
      absurd (e2 ▸ a) (hn e per (by rw [← e1]))) fun n c u hc hv q => by
      rw [seen_sec _ hv] at q ⊢; dsimp only
      by_cases e : (n, c) = k
      · rw [e] at q ⊢; rw [h] at q; rw [bx_self, (ht k u (e ▸ hc) q).1 rfl]; rfl
      · rw [bx_ne (Ne.symm e)]; revert q
        cases look x.1.priv (n, c) with
        | some u => exact id
        | none => exact fun q => (ht (n, c) u hc q).2 e
theorem no_early {k : GK K} (h : k.2.isEcho = false) (z : Big) (a : GK K) (u : Big) (e : a.2.isEcho = true) (q : look x.1.early a = some u) :
    (a = k → u = z) ∧ (a ≠ k → look x.1.early a = some u) := ⟨fun r => (by rw [r, h] at e; cases e), fun _ => q⟩
theorem sound_priv {k : GK K} (z : Big) (h : look x.1.priv k = none) (l : List Y) (s : Sound0 x)
    (hn : ∀ e u, k.2 = .nonce e u → z.y ∉ x.1.seen ∧ z.y ∈ l) {b : ISt K}
    (hb : b = { x.1 with priv := (k, z) :: x.1.priv, seen := l ++ x.1.seen }) (hd : b.due = [])
    (hk : ∀ i j th w, k.2 ≠ .vtag i j th w) : Sound0 (b, x.2) := by
  have g := grow_priv (x := ({ x.1 with early := [] }, x.2)) z h l (fun e u q => (hn e u q).1) [] fun _ _ _ q => nomatch q
  subst hb
  refine { s with
    seen := fun c u a h => g.seen _ (s.seen c u a h), nonce := fun n e u v h1 => ?_, due := hd
    opened := fun n v h => (s.opened n v h).imp_right fun ⟨a, b, c, d, e, f, j, i⟩ => ⟨a, b, c, d, e, f, j, fun u hu => g.known (i u hu)⟩
    tagop := fun k i j th w q => bx_isSome g.priv (s.tagop k i j th w q)
    sent := fun n i j th w u m q => s.sent n i j th w u m ((bx_ne fun e => hk i j th w (by rw [e])).symm.trans q) }
  rcases bx_new h1 with g1 | ⟨e1, f1⟩
  · refine ⟨g.seen _ (s.nonce n e u v g1).1, fun n' e' u' v' h2 q => ?_⟩
    rcases bx_new h2 with g2 | ⟨e2, f2⟩
    · exact (s.nonce n e u v g1).2 _ _ _ _ g2 q
    · exact absurd (by rw [← f2, ← q]; exact (s.nonce n e u v g1).1) (hn e' u' (by rw [← e2])).1
  · refine ⟨List.mem_append_left _ (f1 ▸ (hn e u (by rw [← e1])).2), fun n' e' u' v' h2 q => ?_⟩
    rcases bx_new h2 with g2 | ⟨e2, f2⟩
    · exact absurd (by rw [← f1, q]; exact (s.nonce _ _ _ _ g2).1) (hn e u (by rw [← e1])).1
    · have := e1.trans e2.symm; cases this; exact ⟨rfl, rfl, rfl⟩
theorem due_priv {k : GK K} (z : Big) (l : List Y) (s : Sound0 x) (hk : ∀ i j th w, k.2 ≠ .vtag i j th w) :
    ISt.due { x.1 with priv := (k, z) :: x.1.priv, seen := l ++ x.1.seen } = [] := due_nil.2 fun n ⟨h1, th, i, w, ids, u, e, h2, h3⟩ =>
  due_nil.1 s.due n ⟨h1, th, i, w, ids, u, e, h2, fun a ha => (h3 a ha).imp_right fun h => by
    rwa [bx_ne fun e => hk _ _ _ _ (by rw [e])] at h⟩
theorem ev_priv {k : GK K} (z : Big) (h : look x.1.priv k = none) (h1 : ∀ i j th w, k.2 ≠ .vtag i j th w) (h2 : ∀ e u, k.2 ≠ .nonce e u)
    (t : Table (GK K) Big) (ht : ∀ a u, a.2.isEcho = true → look x.1.early a = some u → (a = k → u = z) ∧ (a ≠ k → look t a = some u)) :
    Ev x ({ x.1 with priv := (k, z) :: x.1.priv, early := t }, x.2) :=
  Ev0.up ⟨grow_priv z h [] (fun e u q => absurd q (h2 e u)) t ht, fun s =>
    { sound_priv z h [] s (fun e u q => absurd q (h2 e u)) rfl (due_priv z [] s h1) h1 with }⟩

def NewP (x y : SB K) (A : GK K → Prop) : Prop := ∀ k v, look y.1.priv k = some v → look x.1.priv k = some v ∨ A k
theorem NewP.mono {A B : GK K → Prop} (h : NewP x y A) (H : ∀ k, A k → B k) : NewP x y B :=
  fun k v q => (h k v q).imp_right (H k)
theorem NewP.trans {w : SB K} {A : GK K → Prop} (h : NewP x y A) (h' : NewP y w A) : NewP x w A :=
  fun k v q => (h' k v q).elim (h k v) .inr
theorem NewP.of_eq (h : y.1.priv = x.1.priv) (A : GK K → Prop) : NewP x y A := fun _ _ q => .inl (h ▸ q)
def Owned (b : ISt K) (k : GK K) : Prop := (look b.opened k.1).isSome ∧ k.1.opens = k.2.kind ∧ k.1.opens ≠ none
structure Cl (x : SB K) (b : ISt K) : Prop where
  eq : b = { x.1 with ro := b.ro, seen := b.seen, priv := b.priv }
  ev : Ev x (b, x.2)
theorem Ro.cl {b : ISt K} (g : Ro x b) : Cl x b := ⟨by rw [g.1], g.ev⟩
theorem all_under {st} {α : Type} {p : α → KS K → Prop} (s : ISt K) (k : KS K) (n : KN K) (c : KCall K)
    (h1 : ∀ i j th w, c ≠ .vtag i j th w) (h2 : ∀ e u, c ≠ .nonce e u) (h3 : look s.priv (n, c) = none → c.isEcho = false)
    {f : ISt K → Big → KP K α}
    (h : ∀ s' z, Cl (s, k) s' → look s'.priv (n, c) = some z → NewP (s, k) (s', k) (· = (n, c)) → AllK st p (f s' z) k) :
    AllK st p (s.under n c f) k := fun r hr => by
  rcases bx_lazy hr with ⟨e1, e⟩ | ⟨e1, e⟩ <;> dsimp only <;> rw [e]
  · exact h s _ ⟨rfl, .refl _⟩ e1 (.of_eq rfl _)
  · exact h _ _ ⟨rfl, ev_priv (x := (s, k)) _ e1 h1 h2 _ (no_early (h3 e1) _)⟩ bx_self fun _ _ q => (bx_new q).imp_right (·.1)
theorem owner_kind {s : ISt K} {v : Bytes} {c : KCall K} {n : KN K} (h : s.owner v c = some n) :
    isVal n = false ∧ noOwn c = false ∧ (∀ i j th w, c ≠ .vtag i j th w) ∧ ∀ e u, c ≠ .nonce e u := by
  have a : noOwn c = false := by
    cases q : noOwn c with
    | false => rfl
    | true => rw [owner_no q] at h; cases h
  obtain ⟨⟨_, _, rfl⟩, _⟩ := opens_cases (owner_some h).2.1
  exact ⟨rfl, a, fun _ _ _ _ e => (by rw [e] at a; cases a), fun _ _ e => by rw [e] at a; cases a⟩
theorem all_callK {st} {α : Type} {p : α → KS K → Prop} (s : ISt K) (k : KS K) (v : Bytes) (c : KCall K) {f : ISt K → Big → KP K α}
    (h : ∀ s' z, Cl (s, k) s' → ans s' (.val v) c = some z → NewP (s, k) (s', k) (fun u => u = gkey s (.val v) c ∧ (Sound (s, k) → Owned s u)) →
      (noOwn c = true → Ro (s, k) s') → AllK st p (f s' z) k) : AllK st p (s.call (.key v c) f) k := by
  cases e : s.owner v c with
  | none =>
    refine all_call s k (.key v c) e fun s' z r a _ => h s' z r.cl ?_ (.of_eq (by rw [r.1]) _) fun _ => r
    have : s'.owner v c = none := (congrFun r.ownC (.key v c)).trans e
    simp only [ans, gkey, this, Option.getD_none]; exact a
  | some n =>
    obtain ⟨a1, a2, a3, a4⟩ := owner_kind e
    rw [call_own e]
    refine all_under s k n c a3 a4 (fun _ => by cases c <;> first | rfl | cases a2) fun s' z r a N => h s' z r ?_ (N.mono fun u q => ?_) fun q => by rw [q] at a2; cases a2
    · have : s'.owner v c = some n := by rw [r.eq]; exact e
      simp only [ans, gkey, this, Option.getD_some]; rw [valAt_sec _ a1]; exact a
    · obtain ⟨b1, b2, b3⟩ := owner_some e
      subst q; exact ⟨by simp only [gkey, e, Option.getD_some], fun so => ⟨by rw [(so.own _ b1).1]; rfl, b3, b2⟩⟩

end E2E.AR
