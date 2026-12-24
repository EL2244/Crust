import MoulinMajority.Adaptive.OnBytes.Witness.Runs.Tie
import MoulinMajority.Proof.ByteCountWire
/-! # A logic that relates code of the two wires -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Witness.Runs
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {σ α α' β β' ι ι' : Type}

theorem path_bind_iff {Q : Type} {R : Q → Type} {act : (x : Q) → σ → R x → σ → Prop} {f : α → Prog Q R β} {b s'} : ∀ {p : Prog Q R α} {s},
    MoulinMajority.Approvals.Path act (p.bind f) s b s' ↔ ∃ a s₁, MoulinMajority.Approvals.Path act p s a s₁ ∧ MoulinMajority.Approvals.Path act (f a) s₁ b s'
  | .ret a, s => ⟨fun u => ⟨a, s, ⟨rfl, rfl⟩, u⟩, fun ⟨_, _, ⟨e, e'⟩, u⟩ => e ▸ e' ▸ u⟩
  | .draw .., _ => ⟨fun ⟨x, u⟩ => let ⟨a, s₁, v, w⟩ := path_bind_iff.1 u; ⟨a, s₁, ⟨x, v⟩, w⟩, fun ⟨a, s₁, ⟨x, v⟩, w⟩ => ⟨x, path_bind_iff.2 ⟨a, s₁, v, w⟩⟩⟩
  | .ask .., _ => ⟨fun ⟨y, z, c, u⟩ => let ⟨a, s₁, v, w⟩ := path_bind_iff.1 u; ⟨a, s₁, ⟨y, z, c, v⟩, w⟩,
      fun ⟨a, s₁, ⟨y, z, c, v⟩, w⟩ => ⟨y, z, c, path_bind_iff.2 ⟨a, s₁, v, w⟩⟩⟩
theorem w_bind_eq {G : Setup} (p : W G α) (f : α → W G β) (s : Wires G) :
    (p >>= f) s = (p s).bind fun r => match r.1 with | some x => f x r.2 | none => .ret (none, r.2) := by
  show (p s).bind _ = _
  congr 1
  funext r
  rcases r with ⟨_ | x, s'⟩ <;> rfl

variable (Q : Keep G) (L : ActS G σ) (act : ActA G σ)
/-- Each path of p that succeeds from a state that meets I is a path of p', with related results and a last state that meets J. -/
def Al (I J : σ → Prop) (R : α → α' → Prop) (p : MoulinMajority.W (S0 G) α) (p' : W G α') : Prop := ∀ w w' s a w₁ s₁, Rel Q w w' → I s →
  MoulinMajority.Approvals.Path L (p w) s (some a, w₁) s₁ → ∃ a' w₁', MoulinMajority.Approvals.Path act (p' w') s (some a', w₁') s₁ ∧ Rel Q w₁ w₁' ∧ R a a' ∧ J s₁
variable {Q L act} {I J K : σ → Prop} {R : α → α' → Prop} {S : β → β' → Prop}
namespace Al
theorem pure {a a'} (u : R a a') : Al Q L act I I R (Pure.pure a) (Pure.pure a') := fun w w' s r w₁ s₁ e i ⟨c, c'⟩ => by
  cases c; cases c'; exact ⟨a', w', ⟨rfl, rfl⟩, e, u, i⟩
theorem failure {p'} : Al Q L act I J R failure p' := fun w w' s r w₁ s₁ e i ⟨c, _⟩ => by cases c
theorem bind {p p'} {f : α → MoulinMajority.W (S0 G) β} {f' : α' → W G β'} (u : Al Q L act I J R p p') (v : ∀ a a', R a a' → Al Q L act J K S (f a) (f' a')) :
    Al Q L act I K S (p >>= f) (p' >>= f') := fun w w' s r w₁ s₁ e i c => by
  rw [MoulinMajority.Byte.wc_bind_eq] at c
  obtain ⟨⟨x, w₀⟩, s₀, c₁, c₂⟩ := path_bind_iff.1 c
  rw [w_bind_eq]
  cases x with
  | none => cases c₂.1
  | some a =>
    obtain ⟨a', w₀', d₁, e₀, ra, j⟩ := u w w' s a w₀ s₀ e i c₁
    obtain ⟨r', w₁', d₂, m⟩ := v a a' ra w₀ w₀' s₀ r w₁ s₁ e₀ j c₂
    exact ⟨r', w₁', path_bind_iff.2 ⟨_, _, d₁, d₂⟩, m⟩
theorem mono {p p'} {I' J' : σ → Prop} {R' : α → α' → Prop} (u : Al Q L act I J R p p') (hI : ∀ s, I' s → I s) (hJ : ∀ s, J s → J' s)
    (hR : ∀ a a', R a a' → R' a a') : Al Q L act I' J' R' p p' := fun w w' s r w₁ s₁ e i c =>
  let ⟨r', w₁', d, e₁, x, y⟩ := u w w' s r w₁ s₁ e (hI s i) c; ⟨r', w₁', d, e₁, hR _ _ x, hJ _ y⟩
theorem rel {p p'} {R' : α → α' → Prop} (u : Al Q L act I J R p p') (hR : ∀ a a', R a a' → R' a a') : Al Q L act I J R' p p' :=
  u.mono (fun _ => id) (fun _ => id) hR
theorem map {p p'} {f : α → β} {f' : α' → β'} (u : Al Q L act I J R p p') (v : ∀ a a', R a a' → S (f a) (f' a')) : Al Q L act I J S (f <$> p) (f' <$> p') :=
  u.bind fun a a' r => pure (v a a' r)
theorem ite {c c' : Prop} [Decidable c] [Decidable c'] {p q p' q'} (e : c ↔ c') (u : c → Al Q L act I J R p p') (v : ¬ c → Al Q L act I J R q q') :
    Al Q L act I J R (if c then p else q) (if c' then p' else q') := by
  by_cases x : c
  · rw [if_pos x, if_pos (e.1 x)]; exact u x
  · rw [if_neg x, if_neg (mt e.2 x)]; exact v x
theorem join {c c' : Prop} [Decidable c] [Decidable c'] {p q p' q'} {f : α → MoulinMajority.W (S0 G) β} {f' : α' → W G β'} (e : c ↔ c')
    (u : c → Al Q L act I J R p p') (v : ¬ c → Al Q L act I J R q q') (k : ∀ a a', R a a' → Al Q L act J K S (f a) (f' a')) :
    Al Q L act I K S (if c then p >>= f else q >>= f) (if c' then p' >>= f' else q' >>= f') := ite e (fun x => (u x).bind k) fun x => (v x).bind k
theorem need {P P' : Prop} (e : P → P') : Al Q L act I I (fun _ _ => P) (MoulinMajority.need' P) (need' P') := by
  unfold MoulinMajority.need' need'
  by_cases x : P
  · rw [if_pos x, if_pos (e x)]; exact pure x
  · rw [if_neg x]; exact failure
theorem skip {P' : Prop} {p} {f' : Unit → W G α'} (e : P') (u : Al Q L act I J R p (f' ())) : Al Q L act I J R p (need' P' >>= f') := by
  unfold need'; rw [if_pos e]; exact u
theorem get : Al Q L act I I (Rel Q) get get := fun w w' s r w₁ s₁ e i ⟨c, c'⟩ => by
  cases c; cases c'; exact ⟨w', w', ⟨rfl, rfl⟩, e, e, i⟩
theorem set {v v'} (u : Rel Q v v') : Al Q L act I I (fun _ _ => True) (set v) (set v') := fun w w' s r w₁ s₁ e i ⟨c, c'⟩ => by
  cases c; cases c'; exact ⟨(), v', ⟨rfl, rfl⟩, u, trivial, i⟩
theorem modify {f f'} (u : ∀ w w', Rel Q w w' → Rel Q (f w) (f' w')) : Al Q L act I I (fun _ _ => True) (modify f) (modify f') :=
  fun w w' s r w₁ s₁ e i ⟨c, c'⟩ => by cases c; cases c'; exact ⟨(), f' w', ⟨rfl, rfl⟩, u w w' e, trivial, i⟩
theorem down {x : MoulinMajority.Vault (S0 G)} {x' : Vault G} {R : x.Reply → x'.Reply → Prop}
    (u : ∀ s y s', I s → L x s y s' → ∃ y', act x' s y' s' ∧ R y y' ∧ J s') : Al Q L act I J R (MoulinMajority.down x) (down x') :=
  fun w w' s r w₁ s₁ e i ⟨y, z, c, d, d'⟩ => by
    cases d; cases d'
    obtain ⟨y', a, b, j⟩ := u s _ _ i c
    exact ⟨y', w', ⟨y', _, a, rfl, rfl⟩, e, b, j⟩
theorem mapM {f : ι → MoulinMajority.W (S0 G) α} {f' : ι' → W G α'} (g : ι → ι') : ∀ l : List ι, (∀ i ∈ l, Al Q L act I I R (f i) (f' (g i))) →
    Al Q L act I I (List.Forall₂ R) (l.mapM f) ((l.map g).mapM f')
  | [], _ => pure .nil
  | i :: l, u => by
    rw [List.map_cons, List.mapM_cons, List.mapM_cons]
    exact (u i List.mem_cons_self).bind fun a a' r => (mapM g l fun j m => u j (List.mem_cons_of_mem _ m)).bind fun _ _ r' => pure (.cons r r')
theorem mapM_eq {f : ι → MoulinMajority.W (S0 G) α} {f' : ι' → W G α} (g : ι → ι') (l : List ι) (u : ∀ i ∈ l, Al Q L act I I Eq (f i) (f' (g i))) :
    Al Q L act I I Eq (l.mapM f) ((l.map g).mapM f') := (mapM g l u).mono (fun _ => id) (fun _ => id) fun _ _ r => List.forall₂_eq_eq_eq ▸ r
theorem mapM_eq' {f : ι → MoulinMajority.W (S0 G) α} {f' : ι' → W G α} (g : ι → ι') {l : List ι} {l' : List ι'} (e : l' = l.map g)
    (u : ∀ i ∈ l, Al Q L act I I Eq (f i) (f' (g i))) : Al Q L act I I Eq (l.mapM f) (l'.mapM f') := e ▸ mapM_eq g l u
theorem mapM_same {f : ι → MoulinMajority.W (S0 G) α} {f' : ι → W G α} (l : List ι) (u : ∀ i ∈ l, Al Q L act I I Eq (f i) (f' i)) :
    Al Q L act I I Eq (l.mapM f) (l.mapM f') := by simpa only [List.map_id] using mapM_eq id l u
theorem filterAux {f : ι → MoulinMajority.W (S0 G) Bool} {f' : ι' → W G Bool} (g : ι → ι') : ∀ (l acc : List ι), (∀ i ∈ l, Al Q L act I I Eq (f i) (f' (g i))) →
    Al Q L act I I (fun a a' => a' = a.map g) (List.filterAuxM f l acc) (List.filterAuxM f' (l.map g) (acc.map g))
  | [], _, _ => pure rfl
  | i :: l, acc, u => by
    simp only [List.map_cons, List.filterAuxM]
    refine (u i List.mem_cons_self).bind fun a a' r => ?_
    subst r
    have := filterAux g l (cond a (i :: acc) acc) fun j m => u j (List.mem_cons_of_mem _ m)
    cases a <;> exact this
theorem filterM {f : ι → MoulinMajority.W (S0 G) Bool} {f' : ι' → W G Bool} (g : ι → ι') (l : List ι) (u : ∀ i ∈ l, Al Q L act I I Eq (f i) (f' (g i))) :
    Al Q L act I I (fun a a' => a' = a.map g) (l.filterM f) ((l.map g).filterM f') := by
  unfold List.filterM
  exact (filterAux g l [] u).bind fun a a' r => pure (by rw [r, List.map_reverse])
end Al

theorem enc_of {x : MoulinMajority.SecretCall (S0 G)} (m : (x matches .enc _) = true) : ∃ j, x = .enc j := by cases x <;> first | exact ⟨_, rfl⟩ | cases m
/-- What a state may have to meet across the calls of the safe. -/
def Steady (mover : σ → Party G) (kind : σ → ℕ) (armed I : σ → Prop) : Prop :=
  ∀ s s', I s → mover s' = mover s → kind s' = kind s → (armed s → armed s') → I s'
variable {mover : σ → Party G} {kind : σ → ℕ} {Fr : ℕ → Bytes → Prop} {armed just : σ → Prop} (T : Secs L act mover kind Fr armed just) (st : Steady mover kind armed I)
include T st
theorem al_sec {x u x' u'} (g : MoulinMajority.SecretCall.Reply x → SecretCall.Reply x') (e : ∀ s, I s → ((∃ j, x = .enc j) → armed s) ∧ ∀ y, SecRel (mover s) x y x' (g y)) :
    Al Q L act I I (fun (y : MoulinMajority.SecretCall.Reply x) (y' : SecretCall.Reply x') => y' = g y) (MoulinMajority.down (.sec x u)) (down (.sec x' u')) :=
  Al.down (x := .sec x u) (x' := .sec x' u') fun s y s' i c =>
    have := T.1 x u s y s' x' (g y) u' c ((e s i).2 y) fun m => (e s i).1 (enc_of m); ⟨g y, this.1, rfl, st s s' i this.2.1 this.2.2.1 fun a => this.2.2.2.1 (.inl a)⟩
theorem al_hash (w : String) {p p' : List Bytes} (e : p = p') : Al Q L act I I Eq (MoulinMajority.Hash w p) (Hash w p') := by
  subst e
  exact (al_sec T st (x := .hash _) (x' := .hash _) (u := rfl) (u' := rfl) id fun _ _ => ⟨nofun, fun y => .hash _ y⟩).rel fun _ _ r => r.symm
theorem al_tag (n) {p p' : List Bytes} (e : p = p') {u u'} : Al Q L act I I (Eq (α := Bytes)) (MoulinMajority.down (.sec (.tag n p) u)) (down (.sec (.tag n p') u')) := by
  subst e
  exact (al_sec T st (x := .tag n p) (x' := .tag n p) id fun _ _ => ⟨nofun, fun y => .tag _ _ y⟩).rel fun _ _ r => r.symm
theorem al_check (n) {p p' : List Bytes} (e : p = p') (τ) {u u'} :
    Al Q L act I I (Eq (α := Bool)) (MoulinMajority.down (.sec (.check n p τ) u)) (down (.sec (.check n p' τ) u')) := by
  subst e
  exact (al_sec T st (x := .check n p τ) (x' := .check n p τ) id fun _ _ => ⟨nofun, fun y => .check _ _ _ y⟩).rel fun _ _ r => r.symm
theorem al_pair (j ct n) (a b : List Bytes) {u u'} : Al Q L act I I (Eq (α := ℕ)) (MoulinMajority.down (.sec (.pair j ct n a b) u)) (down (.sec (.pair j ct n a b) u')) :=
  (al_sec T st (x := .pair j ct n a b) (x' := .pair j ct n a b) id fun _ _ => ⟨nofun, fun y => .pair _ _ _ _ _ y⟩).rel fun _ _ r => r.symm
theorem al_run (n) (a : List Bytes) {u u'} : Al Q L act I I (Eq (α := ℕ)) (MoulinMajority.down (.sec (.run n a) u)) (down (.sec (.run n a) u')) :=
  (al_sec T st (x := .run n a) (x' := .run n a) id fun _ _ => ⟨nofun, fun y => .run _ _ y⟩).rel fun _ _ r => r.symm
theorem al_nonce {u u'} : Al Q L act I I (Eq (α := Bytes)) (MoulinMajority.down (.sec .nonce u)) (down (.sec .nonce u')) :=
  (al_sec T st (x := .nonce) (x' := .nonce) id fun _ _ => ⟨nofun, fun y => .nonce y⟩).rel fun _ _ r => r.symm
theorem al_seed {u u'} : Al Q L act I I (Eq (α := ℕ)) (MoulinMajority.down (.sec .seed u)) (down (.sec .seed u')) :=
  (al_sec T st (x := .seed) (x' := .seed) id fun _ _ => ⟨nofun, fun y => .seed y⟩).rel fun _ _ r => r.symm
theorem al_enc (ar : ∀ s, I s → armed s) (j) {u u'} :
    Al Q L act I I (Eq (α := Option (Bytes × ℕ))) (MoulinMajority.down (.sec (.enc j) u)) (down (.sec (.enc j) u')) :=
  (al_sec T st (x := .enc j) (x' := .enc j) id fun s i => ⟨fun _ => ar s i, fun y => .enc _ y⟩).rel fun _ _ r => r.symm
theorem al_commit (n b) (a : List Bytes) {u u'} : Al Q L act I I (Eq (α := Bytes)) (MoulinMajority.down (.sec (.commitHash n b a) u)) (down (.sec (.commitHash n b a) u')) :=
  (al_sec T st (x := .commitHash n b a) (x' := .commitHash n b a) id fun _ _ => ⟨nofun, fun y => .commitHash _ _ _ y⟩).rel fun _ _ r => r.symm
theorem al_ask (f : Fun) {u u'} : Al Q L act I I (Eq (α := f.Ans)) (MoulinMajority.down (.sec (.ask f) u)) (down (.sec (.ask f) u')) :=
  (al_sec T st (x := .ask f) (x' := .ask f) id fun _ _ => ⟨nofun, fun y => .ask _ y⟩).rel fun _ _ r => r.symm
omit st in
theorem al_source (j : Party G) (n : ℕ) {u u'} : Al Q L act (fun s => mover s = j ∧ kind s = n) (fun s => (mover s = j ∧ kind s = n ∧ armed s) ∧ just s) (fun _ _ => True)
    (MoulinMajority.down (.sec .source u)) (down (.sec (.source j) u')) :=
  Al.down (x := .sec .source u) (x' := .sec (.source j) u') fun s y s' i c =>
    have := T.1 .source u s y s' (.source j) () u' c (i.1 ▸ .source) nofun
    ⟨(), this.1, trivial, ⟨this.2.1.trans i.1, this.2.2.1.trans i.2, this.2.2.2.1 (.inr rfl)⟩, this.2.2.2.2 rfl⟩
theorem al_fresh (n : ℕ) (hn : ∀ s, I s → kind s = n) {u u'} : Al Q L act (fun s => I s ∧ just s) I (fun (y y' : Bytes) => y = y' ∧ Fr n y)
    (MoulinMajority.down (.sec .nonce u)) (down (.sec .nonce u')) :=
  Al.down (x := .sec .nonce u) (x' := .sec .nonce u') fun s y s' i c =>
    have := T.1 .nonce u s y s' .nonce y u' c (.nonce y) nofun
    ⟨y, this.1, ⟨rfl, hn s i.1 ▸ T.2 u s y s' c i.2⟩, st s s' i.1 this.2.1 this.2.2.1 fun a => this.2.2.2.1 (.inl a)⟩
end MoulinMajority.Adaptive.OnBytes.Witness.Runs
