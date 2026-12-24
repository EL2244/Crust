import MoulinUnaided.Proof.Whole.Channels.KeyPadGameStep
import MoulinUnaided.Proof.Whole.Committees.KeyPadGameShift
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset
variable {G : Setup} {T : Kinds} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B] {β : Type} {H : Bytes → Out} {g : Ghost B.sight} {K : Kem} {f : Prf G T}
  {sk : Host N → Bytes} {tab : Slot N → Bytes} {sh : Shifts G T} {P : Heard G T → Prop} {w w' : Ground B N}

structure Kept (P : Heard G T → Prop) (v v' : Vault N T) : Prop where
  keys : ∀ h k, v.key h = .inr k → v'.key h = .inr k
  old : ∀ y ∈ v.sent, y ∈ v'.sent
  new : ∀ y ∈ v'.sent, y ∈ v.sent ∨ P y.2
  host : ∀ j a, v.host j = some a → v'.host j = some a
theorem Kept.refl (v : Vault N T) : Kept P v v := ⟨fun _ _ => id, fun _ => id, fun _ => .inl, fun _ _ => id⟩
theorem Kept.trans {v v' v'' : Vault N T} (h : Kept P v v') (h' : Kept P v' v'') : Kept P v v'' :=
  ⟨fun _ _ e => h'.keys _ _ (h.keys _ _ e), fun _ e => h'.old _ (h.old _ e),
    fun y e => (h'.new y e).elim (h.new y) .inr, fun _ _ e => h'.host _ _ (h.host _ _ e)⟩
theorem key_add (v : Vault N T) (b x) : (v.add b x).2.key (v.add b x).1 = x := by simp [Vault.add, Vault.key]
theorem kept_add (v : Vault N T) (b x) : Kept P v (v.add b x).2 := by
  refine ⟨fun h k e => ?_, fun _ => id, fun _ => .inl, fun _ _ => id⟩
  by_cases hh : h < v.keys.length
  · simpa [Vault.add, Vault.key, List.getD, List.getElem?_append_left hh] using e
  · simp [Vault.key, List.getD, List.getElem?_eq_none (not_lt.1 hh)] at e
theorem kept_flag (v : Vault N T) (p : Prop) : Kept P v (v.flag p).2 := ⟨fun _ _ => id, fun _ => id, fun _ => .inl, fun _ _ => id⟩
theorem Did.kept {y : Svc N T} {r v F v' F'} (h : Did f tab y r v F v' F') (hy : ∀ n e, y = .eval n (.echo e) → P e) :
    Kept P v v' := by
  have add {b x} {r : ℕ} (e : (r, v') = v.add b x) : Kept P v v' := by
    have e' : v' = (v.add b x).2 := congrArg Prod.snd e
    rw [e']; exact kept_add v b x
  cases y with
  | pair => obtain ⟨_, _, e⟩ := h.1.1; exact add e
  | bind => rw [h.1]; exact ⟨fun _ _ => id, fun _ => id, fun _ => .inl, fun _ _ e => by simp [e]⟩
  | pairC => obtain ⟨⟨_, e⟩, -⟩ := h; exact add e
  | outside | test => rw [h.1]; exact .refl v
  | eval n x =>
    have h := h.2
    split at h
    · next e k _ =>
      subst h
      exact ⟨fun _ _ => id, fun _ => List.mem_cons_of_mem _, fun y hm =>
        (List.mem_cons.1 hm).elim (fun e' => .inr (e' ▸ hy _ _ rfl)) .inl, fun _ _ => id⟩
    · rw [h]; exact .refl v
  | agree | lose => rw [h.1]; exact kept_flag v _
  | read => rw [h.2.1]; exact .refl v
variable (g P) in
def Rising (w w' : Ground B N) : Prop := Rise g w.1 w'.1 ∧ Kept P w.2.1 w'.2.1
theorem Rising.refl (w : Ground B N) : Rising g P w w := ⟨⟨fun _ _ => id, fun _ _ _ _ => id, fun _ _ _ _ _ => rfl⟩, .refl _⟩
theorem Rising.trans (w w' w'' : Ground B N) (h : Rising g P w w') (h' : Rising g P w' w'') : Rising g P w w'' :=
  ⟨⟨fun _ _ e => h'.1.root _ _ (h.1.root _ _ e), fun _ _ _ _ e => h'.1.logged _ _ _ _ (h.1.logged _ _ _ _ e),
    fun i d x j e => (h'.1.sealed i d x j (h.1.logged _ _ _ _ e)).trans (h.1.sealed i d x j e)⟩, h.2.trans h'.2⟩
variable (P) in
def Same (w w' : Ground B N) : Prop := w'.1 = w.1 ∧ Kept P w.2.1 w'.2.1
theorem Same.refl (w : Ground B N) : Same P w w := ⟨rfl, .refl _⟩
theorem Same.trans (w w' w'' : Ground B N) (h : Same P w w') (h' : Same P w' w'') : Same P w w'' :=
  ⟨h'.1.trans h.1, h.2.trans h'.2⟩
theorem Same.rising (h : Same P w w') : Rising g P w w' := ⟨by rw [h.1]; exact (Rising.refl (g := g) (P := P) w).1, h.2⟩

variable (hL : Lawful' H g)
include hL
theorem Two.bind {γ : Type} {p : Lay B N β} {k : β → Lay B N γ} {Q : β → Ground B N → Prop} {Q' : γ → Ground B N → Prop}
    (hp : Two sh K sk f tab H g p w Q) (hk : ∀ a w', ¬ g.lost w'.1.2 → Q a w' → Two sh K sk f tab H g (k a) w' Q') :
    Two sh K sk f tab H g (p >>= k) w Q' :=
  Both.bind (stays hL false) hp fun a _ w' hl h => h.1 ▸ hk a w' hl h.2
omit hL in
theorem Two.pure {a : β} {Q : β → Ground B N → Prop} (h : Q a w) : Two sh K sk f tab H g (Pure.pure a) w Q := Both.pure ⟨rfl, h⟩
omit hL in
theorem Two.mono {p : Lay B N β} {Q Q' : β → Ground B N → Prop} (hp : Two sh K sk f tab H g p w Q) (h : ∀ a w', Q a w' → Q' a w') :
    Two sh K sk f tab H g p w Q' := Both.mono hp fun a _ w' _ e => ⟨e.1, h a w' e.2⟩
theorem Two.family {ι : Type} [Fintype ι] {q : ι → Lay B N β} {Q : ι → β → Ground B N → Prop}
    (hQ : ∀ i a t t', Q i a t → Same P t t' → Q i a t')
    (hq : ∀ i t, Same P w t → Two sh K sk f tab H g (q i) t fun a u => Same P t u ∧ Q i a u) :
    Two sh K sk f tab H g (Moulin.Engine.family q) w fun a u => Same P w u ∧ ∀ i, Q i (a i) u :=
  Both.family (S := fun t t' => t = shifted sh t') (stays hL false) Same.refl Same.trans hQ
    (fun i _ t _ e ht => e ▸ hq i t ht) rfl
theorem Two.loop {ι : Type} [Fintype ι] {q : ι → Lay B N β}
    (hq : ∀ i t, Same P w t → Two sh K sk f tab H g (q i) t fun _ u => Same P t u) :
    Two sh K sk f tab H g (Moulin.Engine.family q) w fun _ u => Same P w u :=
  (Two.family hL (Q := fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial)
    fun i t ht => (hq i t ht).mono fun _ _ h => ⟨h, trivial⟩).mono fun _ _ h => h.1
theorem Two.allM {ι : Type} {q : ι → Lay B N Bool} {Q : ι → Ground B N → Prop} (hQ : ∀ i t t', Q i t → Same P t t' → Q i t')
    (hq : ∀ i t, Same P w t → Two sh K sk f tab H g (q i) t fun a u => Same P t u ∧ (a → Q i u)) (l : List ι) :
    Two sh K sk f tab H g (l.allM q) w fun a u => Same P w u ∧ (a → ∀ i ∈ l, Q i u) :=
  Both.allM (S := fun t t' => t = shifted sh t') (stays hL false) Same.refl Same.trans hQ
    (fun i _ t _ e ht => e ▸ hq i t ht) l _ _ rfl (.refl _)
theorem Two.pairs {S : Finset (Party G)} {d : β} {q : Party G → Party G → Lay B N β}
    (hq : ∀ a b t, Two sh K sk f tab H g (q a b) t fun _ u => Same P t u) :
    Two sh K sk f tab H g (OnHosts.pairs S d q) w fun _ u => Same P w u :=
  .loop hL fun a t _ => .loop hL fun b t _ => by
    split_ifs
    · exact hq a b t
    · exact .pure (.refl _)
omit hL in
theorem two_svc {y : Svc N T} (hy : (Low.svc (B := B) y).Plain) (hP : ∀ n e, y = .eval n (.echo e) → P e) :
    Two sh K sk f tab H g (svc y) w fun r u => Same P w u ∧ Did f tab y r w.2.1 w.2.2 u.2.1 u.2.2 :=
  two_call (y := .svc y) hy ((on_svc y w).mono fun _ _ h => .inr ⟨⟨h.1, h.2.kept hP⟩, h.2⟩)
omit hL in
theorem two_svc' {y : Svc N T} (hy : (Low.svc (B := B) y).Plain) (hP : ∀ n e, y = .eval n (.echo e) → P e) :
    Two sh K sk f tab H g (svc y) w fun _ u => Same P w u := (two_svc hy hP).mono fun _ _ h => h.1
omit hL in
theorem two_stream {h k r i j} (hk : w.2.1.key h = .inr k) {γ : Type} {c c' : (Dealt) → Lay B N γ}
    {Q : γ → Ground B N → Ground B N → Prop} (hL : Lawful' H g)
    (hc : ∀ s u, Same P w u → Both H (server K f sk tab true) (server K f sk tab false) (fun w => g.lost w.1.2)
      (c (s - sh k r i j)) (c' s) (shifted sh u) u Q) :
    Both H (server K f sk tab true) (server K f sk tab false) (fun w => g.lost w.1.2)
      (svc (.eval h (.encryption r i j)) >>= c) (svc (.eval h (.encryption r i j)) >>= c') (shifted sh w) w Q := by
  unfold Both
  rw [serve_bind, serve_bind, lawM_bind, lawM_bind]
  refine Couple.bind (L := fun r => g.lost r.2.1.2) (Couple.of_map _ (both_stream hk)) (fun o _ o' ho' e _ => ?_)
    fun o' _ hl => (stays hL false).serve _ _ hl
  have := on_svc (H := H) (K := K) (f := f) (sk := sk) (tab := tab) (seals := false) _ w o' ho'
  rw [e]
  exact hc _ _ ⟨this.1, this.2.kept fun _ _ e => nomatch e⟩
omit hL in
theorem serve_sealed {γ : Type} (s : Bool) (d i j) (k : (Dealt) → Lay B N γ) (w : Ground B N) :
    (Coin.call (Low.sealed d i j) >>= k).serve (server K f sk tab s) w =
      (k (if s then B.sight.sealed w.1.2 d i j else 0)).serve (server K f sk tab s) w := by
  rw [serve_bind, serve_call]; rfl
theorem two_seal {h k r i j d} (hk : w.2.1.key h = .inr k) (hs : sh k r i j = B.sight.sealed w.1.2 d i j) :
    Two sh K sk f tab H g (do pure ((← Coin.call (Low.sealed d i j)) + (← svc (.eval h (.encryption r i j))))) w
      fun _ u => Same P w u := by
  unfold Two Both
  rw [serve_sealed, serve_sealed, if_pos rfl, if_neg Bool.false_ne_true]
  have := two_stream (P := P) (sh := sh) (K := K) (f := f) (sk := sk) (tab := tab) (r := r) (i := i) (j := j) hk
    (c := fun s => pure (B.sight.sealed (shifted sh w).1.2 d i j + s)) (c' := fun s => pure (0 + s))
    (Q := fun _ t t' => t = shifted sh t' ∧ Same P w t') (hL := hL) fun s u hu => by
      show Both _ _ _ _ (pure _) (pure _) _ _ _
      rw [show (shifted sh w).1.2 = w.1.2 from rfl, ← hs, add_sub_cancel, zero_add]; exact Both.pure ⟨rfl, hu⟩
  exact this
theorem two_open {h k r i j d} (y : Dealt) (hk : w.2.1.key h = .inr k) (hs : sh k r i j = B.sight.sealed w.1.2 d i j) :
    Two sh K sk f tab H g (do pure (y - (← svc (.eval h (.encryption r i j))) - (← Coin.call (Low.sealed d i j)))) w
      fun _ u => Same P w u :=
  two_stream (P := P) hk (hL := hL) fun s u hu => by
    unfold Both
    rw [serve_sealed, serve_sealed, if_pos rfl, if_neg Bool.false_ne_true]
    have e : y - (s - sh k r i j) - B.sight.sealed (shifted sh u).1.2 d i j = y - s - 0 := by
      rw [show (shifted sh u).1.2 = u.1.2 from rfl, hu.1, hs]; abel
    rw [e]
    exact Couple.pure ⟨rfl, rfl, hu⟩
end MoulinUnaided.Whole.Pairwise.OnHosts
