import Glaze.Game.Quantum.Proof.Pool.TiedFrame
import Glaze.Game.Quantum.Proof.Pool.TiedKeep
/-! # Rules for couplings, and the values of single calls on both sides -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}
open Hybrid (Stays coin sec toss oracle mid padCall part pooling)
section Rules
variable {γ δ σ : Type} {Bad : α → Prop} {Post Post' : α → β → Prop} {p : PMF α} {q : PMF β} {Bad' : γ → Prop} {Out : γ → δ → Prop}
namespace Until
theorem mono (c : Until Bad Post p q) (e : ∀ a b, ¬ Bad a → Post a b → Post' a b) : Until Bad Post' p q :=
  Hybrid.coupled_mono c fun a b m => (Classical.em (Bad a)).imp_right fun n => e a b n (m.resolve_left n)
theorem pure {a b} (e : ¬ Bad a → Post a b) : Until Bad Post (.pure a) (.pure b) := Coupled.pure ((Classical.em _).imp_right e)
theorem bad (q : PMF β) (e : ∀ a ∈ p.support, Bad a) : Until Bad Post p q := Hybrid.coupled_of_left _ fun a ha _ => .inl (e a ha)
theorem bind {f : α → PMF γ} {f' : β → PMF δ} (c : Until Bad Post p q) (keep : ∀ a, Bad a → ∀ y ∈ (f a).support, Bad' y)
    (c₂ : ∀ a b, ¬ Bad a → Post a b → Until Bad' Out (f a) (f' b)) : Until Bad' Out (p.bind f) (q.bind f') :=
  Hybrid.Coupled.bind' c fun a b m => (Classical.em (Bad a)).elim (fun n => bad _ (keep a n)) fun n => c₂ a b n (m.resolve_left n)
theorem map {f : α → γ} {f' : β → δ} (c : Until (fun a => Bad' (f a)) (fun a b => Out (f a) (f' b)) p q) : Until Bad' Out (p.map f) (q.map f') :=
  Coupled.map c
theorem map_left {f : α → γ} {Out : γ → β → Prop} (c : Until (fun a => Bad' (f a)) (fun a b => Out (f a) b) p q) : Until Bad' Out (p.map f) q := by
  have := map (f' := id) c; rwa [PMF.map_id] at this
theorem map_right {f' : β → δ} {Out : α → δ → Prop} (c : Until Bad (fun a b => Out a (f' b)) p q) : Until Bad Out p (q.map f') := by
  have := map (f := id) (Bad' := Bad) c; rwa [PMF.map_id] at this
/-- One draw on both sides. -/
theorem draw (μ : PMF α) {f : α → PMF γ} {f' : α → PMF δ} (c : ∀ a ∈ μ.support, Until Bad' Out (f a) (f' a)) : Until Bad' Out (μ.bind f) (μ.bind f') :=
  fun F F' h1 hF => by
    simp only [mean_bind, one_mul, add_zero]; exact mean_mono _ fun a ha => by simpa using c a ha F F' h1 hF
theorem maps (μ : PMF α) {f : α → γ} {f' : α → δ} (c : ∀ a ∈ μ.support, ¬ Bad' (f a) → Out (f a) (f' a)) : Until Bad' Out (μ.map f) (μ.map f') :=
  Hybrid.coupled_maps μ fun a ha => (Classical.em _).imp_right (c a ha)
theorem of_cp (c : Cp Post p q) : Until Bad Post p q := by unfold Cp at c; exact Hybrid.coupled_mono c fun _ _ => .inr
end Until
/-- From each state in `N` the program gives `v` and ends in `N`. -/
def Gives (h : Host Q R σ) (N : σ → Prop) (p : Prog Q R α) (v : α) : Prop := ∀ s, N s → ∃ s', N s' ∧ lawWith h p s = .pure (v, s')
namespace Gives
variable {h : Host Q R σ} {N : σ → Prop} {x : Prog Q R α} {v : α}
theorem pure (v : α) : Gives h N (pure v) v := fun s e => ⟨s, e, rfl⟩
theorem seq {f : α → Prog Q R β} {w} (a : Gives h N x v) (b : Gives h N (f v) w) : Gives h N (x >>= f) w := fun s e => by
  obtain ⟨s₁, e₁, l₁⟩ := a s e
  obtain ⟨s₂, e₂, l₂⟩ := b s₁ e₁
  exact ⟨s₂, e₂, by rw [lawWith_seq, l₁, PMF.pure_bind, l₂]⟩
theorem map (a : Gives h N x v) (f : α → β) : Gives h N (f <$> x) (f v) := a.seq (pure _)
theorem as (a : Gives h N x v) {w} (e : v = w) : Gives h N x w := e ▸ a
theorem each {n} {f : Fin n → Prog Q R α} {v : Fin n → α} (a : ∀ j, Gives h N (f j) (v j)) : Gives h N (each n f) v := by
  induction n with
  | zero => exact (pure _).as (Subsingleton.elim _ _)
  | succ n ih => exact (a 0).seq ((ih fun j => a j.succ).seq ((pure _).as (Fin.cons_self_tail v)))
theorem members {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α} {v : Party Γ.ρ → α} (a : ∀ l ∈ S, Gives h N (f l) (v l)) :
    Gives h N (forMembers S d f) fun l => if l ∈ S then v l else d := each fun l => by
  split_ifs with e
  exacts [a l e, pure _]
theorem of_law {s : σ} (e : lawWith h x s = .pure (v, s)) : Gives h (· = s) x v := fun _ u => ⟨s, rfl, u ▸ e⟩
theorem law {s : σ} (a : Gives h (· = s) x v) : lawWith h x s = .pure (v, s) := let ⟨_, e, l⟩ := a s rfl; e ▸ l
theorem then_eq {s : σ} (a : Gives h (· = s) x v) (f : α → Prog Q R β) : lawWith h (x >>= f) s = lawWith h (f v) s := by
  rw [lawWith_seq, a.law, PMF.pure_bind]
theorem then' (a : Gives h N x v) {s : σ} (e : N s) : ∃ s', N s' ∧ ∀ (β : Type) (f : α → Prog Q R β), lawWith h (x >>= f) s = lawWith h (f v) s' :=
  let ⟨s', e', l⟩ := a s e; ⟨s', e', fun _ f => by rw [lawWith_seq, l, PMF.pure_bind]⟩
end Gives
theorem law_serve {Q' : Type} {R' : Q' → Type} (h : Host Q' R' τ) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ) (t : τ) :
    lawWith h (p.serve k s) t = (lawWith (under h k) p (s, t)).map fun r => ((r.1, r.2.1), r.2.2) := lawWith_serve k p s t
end Rules
variable {g : Fix V Γ} {C : Finset (Party Γ.ρ)} {K : Party Γ.ρ → Party Γ.ρ → B32} {k : Public} {D : Store (Cell₂ Γ) (Label Γ × Dig) Dig τ} {Qa Qs Qr : ℕ}
theorem pairKey_comm (a b) : pairKey K a b = pairKey K b a := by rw [pairKey, min_comm, max_comm, pairKey]

/-! ## The database -/
def solid (f : (x : Q) → R x) : Host Q R Unit := fun x _ => .pure (f x, ())
variable (g D) in
/-- The database beside the oracles of a world, and beside the private oracles alone. -/
def deskG := joint D (solid g.floor)
variable (g D) in
def deskM := joint D (solid (R := Mine₂.Ans) fun z => g.floor (.inr (.inr z)))
theorem law_fixed (x) : lawWith g.host (call x) () = .pure (g x, ()) := lawWith_call ..
theorem law_extra (x) : lawWith g.host (extra x) () = .pure (g.extra x, ()) := law_fixed _
theorem law_floor (x) : lawWith g.host (floor x) () = .pure (g.floor x, ()) := law_fixed _
theorem law_entry (x) : lawWith g.host (entry x) () = .pure (g.tab x, ()) := law_fixed _
theorem law_salted (h : Label Γ) (x : Ext) : lawWith g.host (do entry (h, x, ← extra (.salt h))) () = .pure (g.tab (h, x, g.salt h), ()) := by
  rw [lawWith_seq]; erw [law_extra]; rw [PMF.pure_bind]; exact law_entry _
theorem law_liftL (p : OnFull V Γ α) (d) : lawWith (deskL g D) (lift p) (d, ()) = (lawWith g.host p ()).map fun r => (r.1, d, ()) := law_lifted ..
theorem law_raise (p : Work V Γ α) (u) : lawWith (deskL g D) ((kit₂ C).raise p) u = lawWith (deskG g D) p u := by
  rw [Kit.raise, lawWith_via]; congr 1; funext x u
  rcases x with c | t | x
  · exact lawWith_call ..
  · exact lawWith_call ..
  · exact (law_liftL _ _).trans (congrArg _ (law_fixed _))
theorem law_deepL (p : Deep₂ Γ α) (u) : lawWith (deskG g D) (lifted p) u = lawWith (deskM g D) p u := by
  rw [lifted, lawWith_via]; congr 1; funext x u
  rcases x with c | t | x <;> exact lawWith_call ..
theorem law_ground (x) (d) : lawWith (deskG g D) (ground x) (d, ()) = .pure (g.floor x, d, ()) := (lawWith_call ..).trans (PMF.pure_map ..)
theorem law_mine (z) (d) : lawWith (deskM g D) (mine₂ z) (d, ()) = .pure (g.floor (.inr (.inr z)), d, ()) := (lawWith_call ..).trans (PMF.pure_map ..)
theorem law_other (x) (d s) : lawWith (deskR g C K k D Qa Qs Qr) (call (R := Call.Reply Dig (Beneath V)) (.other x)) (d, s, ()) =
    (lawWith g.host (hall C Qa Qs Qr K k x s) ()).map fun r => (r.1.1, d, r.1.2, ()) := by
  rw [lawWith_call]; exact PMF.map_comp ..
theorem law_inside (p : Deep₂ Γ α) (d s) : lawWith (deskR g C K k D Qa Qs Qr) (inside p) (d, s, ()) =
    (lawWith (deskM g D) p (d, ())).map fun r => (r.1, r.2.1, s, ()) := by
  rw [inside, lawWith_via]
  refine (lawWith_abs (h := deskM g D) (fun u => (u.1, s, ())) (fun x u => ?_) p (d, ())).symm
  rcases x with c | t | x
  · refine .trans ?_ (lawWith_call (deskR g C K k D Qa Qs Qr) (.hash c) (u.1, s, ())).symm
    exact PMF.map_comp ..
  · refine .trans ?_ (lawWith_call (deskR g C K k D Qa Qs Qr) (.extract t) (u.1, s, ())).symm
    exact PMF.map_comp ..
  · rw [law_other, hall, lawWith_map, floor, law_fixed, PMF.pure_map, PMF.pure_map]
    exact (congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)

/-! ## The layers -/
variable (g C D) in
def baseL (σ : Ext) := under (deskL g D) ((kit₂ C).serve C σ)
variable (g C K) in
def baseR := under g.host (lowest (V := V) C K)
theorem law_through (σ x s d) : lawWith (deskL g D) ((kit₂ C).through C Qa Qr σ x s) (d, ()) =
    (lawWith (lowL g C D σ) (upper C Qa Qr x s.1) (s.2.1, s.2.2, d, ())).map fun r => ((r.1.1, r.1.2, r.2.1, r.2.2.1), r.2.2.2) := by
  rw [Kit.through, lawWith_map, law_serve, law_serve, PMF.map_comp, PMF.map_comp]; rfl
theorem law_midL (x s d) : lawWith (topL g C D Qa Qr) (mid x) (s, d, ()) =
    (lawWith (deskL g D) ((kit₂ C).middle C Qa Qr (.inl x) s) (d, ())).map fun r => (r.1.1, r.1.2, r.2) := lawWith_call ..
theorem law_midR (x t) : lawWith (topR g C K Qa Qr) (mid x) (t, ()) =
    (lawWith (lowR g C K) (upper C Qa Qr x t.1) (t.2.1, t.2.2, ())).map fun r => (r.1.1, (r.1.2, r.2.1, r.2.2.1), ()) := by
  rw [mid, lawWith_call, topR, under, storey, lawWith_map, law_serve, law_serve]; simp only [PMF.map_comp]; rfl
theorem law_hashL (y s d) : lawWith (topL g C D Qa Qr) (Hybrid.hash y) (s, d, ()) = .pure (g.hash y, s, d, ()) := by
  rw [Hybrid.hash, lawWith_call, topL, under, Kit.middle, lawWith_map, law_liftL]
  erw [law_fixed]; simp only [PMF.pure_map]; rfl
theorem law_hashR (y t) : lawWith (topR g C K Qa Qr) (Hybrid.hash y) (t, ()) = .pure (g.hash y, t, ()) := by
  rw [Hybrid.hash, lawWith_call, topR, under, storey, lawWith_map, floor, law_fixed]; simp only [PMF.pure_map]; rfl
theorem law_outside (x d s) : lawWith (deskR g C K k D Qa Qs Qr) (outside x) (d, s, ()) =
    (lawWith (topR g C K Qa Qr) (calling C Qa Qs Qr k x s.1) (s.2, ())).map fun r => (r.1.1, d, (r.1.2, r.2.1), ()) := by
  rw [outside, law_other, hall, lawWith_map, law_serve, PMF.map_comp, PMF.map_comp]; rfl
theorem law_given (z d s) : lawWith (deskR g C K k D Qa Qs Qr) (given₂ z) (d, s, ()) =
    (lawWith (lowR g C K) (oracle z) (s.2.2.1, s.2.2.2, ())).map fun r => (r.1, d, (s.1, s.2.1, r.2.1, r.2.2.1), ()) := by
  rw [given₂, law_outside, calling, lawWith_map, Hybrid.oracles, law_midR, upper, lawWith_map]; simp only [PMF.map_comp]; rfl
theorem law_restL (σ) (x : Rest Γ) (co b d) : lawWith (lowL g C D σ) (call (R := Two CoinOp.Ans Rest.Ans) (.inr x)) (co, b, d, ()) =
    (lawWith (deskL g D) ((kit₂ C).serve C σ (.inr x) b) (d, ())).map fun r => (r.1.1, co, r.1.2, r.2) := by
  rw [lawWith_call, lowL, under, coinLayer, lawWith_map, lawWith_call, under]; simp only [PMF.map_comp]; rfl
theorem law_restR (x : Rest Γ) (co T) : lawWith (lowR g C K) (call (R := Two CoinOp.Ans Rest.Ans) (.inr x)) (co, T, ()) =
    (lawWith g.host (lowest C K (.inr x) T) ()).map fun r => (r.1.1, co, r.1.2, ()) := by
  rw [lawWith_call, lowR, under, coinLayer, lawWith_map, lawWith_call, under]; simp only [PMF.map_comp]; rfl
theorem law_coinL (σ) (x co b d) : lawWith (lowL g C D σ) (coin x) (co, b, d, ()) =
    (lawWith (baseL g C D σ) (coinLayer (R := Rest.Ans) C false (.inl x) co) (b, d, ())).map fun r => (r.1.1, r.1.2, r.2) := lawWith_call ..
theorem law_coinR (x co T) : lawWith (lowR g C K) (coin x) (co, T, ()) =
    (lawWith (baseR g C K) (coinLayer (R := Rest.Ans) C false (.inl x) co) (T, ())).map fun r => (r.1.1, r.1.2, r.2) := lawWith_call ..
theorem stays_base (σ) : Stays (baseL g C D σ) (·.1.bad) := fun x s e r hr => by
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact lawWith_leaves ((kit₂ C).serve_keeps C σ x s.1 e) _ w hw
theorem stays_low (σ) : Stays (lowL g C D σ) (·.2.1.bad) := fun x s e => Hybrid.under_keeps (P := fun t : Bureau Γ × τ × Unit => t.1.bad) (stays_base σ) x s e
theorem stays_top : Stays (topL g C D Qa Qr) (·.1.2.2.bad) := fun x s e r hr => by
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact lawWith_leaves ((kit₂ C).middle_keeps C Qa Qr x s.1 e) _ w hw

/-! ## Calls of the left side -/
/-- The states of the left base and of the left coins that differ from a given one in caches and the flag alone. -/
def NearB (b : Bureau Γ) (d : τ) (s : Bureau Γ × τ × Unit) : Prop := Kin b s.1 ∧ s.2 = (d, ())
def NearL (co : CoinSt Γ) (b : Bureau Γ) (d : τ) (s : CoinSt Γ × Bureau Γ × τ × Unit) : Prop := s.1 = co ∧ NearB b d s.2
variable {σ : Ext} {co : CoinSt Γ} {b : Bureau Γ} {d : τ} {T : Tab (Ora₂.Ans (Γ := Γ))}
theorem NearL.refl : NearL co b d (co, b, d, ()) := ⟨rfl, .refl _, rfl⟩
theorem gives_restL {x : Rest Γ} {v} (e : ∀ b', Kin b b' → ∃ b'', Kin b' b'' ∧ lawWith (deskL g D) ((kit₂ C).serve C σ (.inr x) b') (d, ()) = .pure ((v, b''), d, ())) :
    Gives (lowL g C D σ) (NearL co b d) (call (R := Two CoinOp.Ans Rest.Ans) (.inr x)) v := by
  rintro ⟨_, b', _⟩ ⟨rfl, n, rfl⟩
  obtain ⟨b'', n', l⟩ := e b' n
  exact ⟨(_, b'', d, ()), ⟨rfl, n.trans n', rfl⟩, by rw [law_restL, l, PMF.pure_map]⟩
theorem law_read {z : Ora₂ Γ} {s : Lists Γ} (kind : seedOf z = none) (free : s.written z = none)
    (e : s.read z = (s.written z).elim (if ∃ x ∈ seedOf z, x ∈ s.seeds then mine₂ (.inr z) else mine₂ (.inl (.inr z))) pure) :
    lawWith (deskM g D) (s.read z) (d, ()) = .pure (g.mine z, d, ()) := by
  rw [e, free, Option.elim_none, if_neg (by simp [kind]), law_mine]; rfl
theorem law_pad {a l z} {β : Type} (e : ∀ k, (z k : Ora₂ Γ).Ans = β) (own : ¬ (a ∉ C ∧ l ∉ C) →
    lawWith (deskM g D) (b.read (z (b.key a l))) (d, ()) = .pure (g.mine (z (b.key a l)), d, ())) : ∃ b', Kin b b' ∧
    lawWith (deskL g D) ((kit₂ C).pad C b a l z e) (d, ()) =
      .pure ((if a ∉ C ∧ l ∉ C then cast (e _) (g.extra (.hidden (z 0))) else cast (e _) (g.mine (z (b.key a l))), b'), d, ()) := by
  unfold Kit.pad
  split_ifs with c
  · exact ⟨b.padded _ _, ⟨rfl, rfl, rfl, rfl⟩, by rw [lawWith_map, law_liftL]; erw [law_fixed]; rw [PMF.pure_map, PMF.pure_map]; rfl⟩
  · exact ⟨b, .refl _, by rw [law_raise, Bureau.pad, if_neg fun x => c x.2, lawWith_map, law_deepL, own c, PMF.pure_map]⟩
theorem Kin.key {b b' : Bureau Γ} (n : Kin b b') (e : b.K = K) (a l) : b'.key a l = pairKey K a l := by rw [Bureau.key, n.2.1, e, pairKey]
theorem gives_oraL {z : Ora Γ} (e : ∀ key ct n, z ≠ .mask key ct n) : Gives (lowL g C D σ) (NearL co b d) (Hybrid.keyed (.ora z)) (g.floor (.inl (.inr z))) :=
  gives_restL fun b' _ => ⟨b', .refl _, by
    cases z
    case mask => exact (e _ _ _ rfl).elim
    all_goals exact (law_raise _ _).trans ((lawWith_map _ _ _).trans ((congrArg _ (law_ground _ _)).trans (PMF.pure_map ..)))⟩
theorem gives_maskL (e : b.K = K) {a l} (ne : a ≠ l) (ct n) : Gives (lowL g C D σ) (NearL co b d) (Hybrid.keyed (.mask a l ct n))
    (if a ∉ C ∧ l ∉ C then g.extra (.mask (.mask (pairKey K a l) ct n)) else g.floor (.inr (.inr (.inl (.inl (.mask (pairKey K a l) ct n)))))) :=
  gives_restL fun b' m => by
    rw [Kit.serve, ← m.key e]
    by_cases c : a ∉ C ∧ l ∉ C
    · exact ⟨b'.masked a l ct n _, ⟨rfl, rfl, rfl, rfl⟩, by
        rw [if_pos ⟨ne, c⟩, if_pos c, lawWith_map, law_liftL]; erw [law_fixed]; rw [PMF.pure_map, PMF.pure_map]; rfl⟩
    · exact ⟨b', .refl _, by
        rw [if_neg fun x => c x.2, if_neg c, law_raise, Bureau.serve, if_neg ne, if_neg fun x => c x.2, lawWith_map, Bureau.session, law_ground, PMF.pure_map]⟩
theorem gives_checkL (e : b.K = K) (free : ∀ key id v a l, b.written (.checkPad key id v a l) = none) {a l} (ne : a ≠ l) (id v) :
    Gives (lowL g C D σ) (NearL co b d) (Hybrid.keyed (.check id v a l)) (if a ∉ C ∧ l ∉ C then g.extra (.hidden (.checkPad 0 id v (min a l) (max a l)))
      else g.mine (.checkPad (pairKey K a l) id v (min a l) (max a l))) :=
  gives_restL fun b' m => by
    rw [Kit.serve, if_neg ne, ← m.key e]
    exact law_pad _ fun _ => law_read rfl (by rw [m.1]; exact free ..) rfl
theorem gives_knownL (e : b.K = K) (free : ∀ key id a l n, b.written (.pads key id a l n) = none) {a l} (ne : a ≠ l) (c : l ∈ C) (id n) :
    Gives (lowL g C D σ) (NearL co b d) (Hybrid.keyed (.known id a l n)) (g.mine (.pads (pairKey K a l) id (min a l) (max a l) n)) :=
  gives_restL fun b' m => by
    rw [Kit.serve, if_neg ne, ← m.key e]
    have := law_pad (g := g) (C := C) (D := D) (b := b') (d := d) (a := a) (l := l) (z := (.pads · id (min a l) (max a l) n)) (fun _ => rfl)
      fun _ => law_read rfl (by rw [m.1]; exact free ..) rfl
    rwa [if_neg fun x => x.2 c] at this
theorem gives_padL {a l} (ne : a ≠ l) (c : a ∉ C ∧ l ∉ C) (id n) : Gives (baseL g C D σ) (NearB b d) (padCall (R := Rest.Ans) (id, a, l, n))
    (g.extra (.hidden (.pads 0 id (min a l) (max a l) n))) := by
  rintro ⟨b', _⟩ ⟨m, rfl⟩
  obtain ⟨b'', m', l⟩ := law_pad (g := g) (C := C) (D := D) (b := b') (d := d) (a := a) (l := l) (z := (.pads · id (min a l) (max a l) n)) (fun _ => rfl)
    fun x => (x c).elim
  exact ⟨_, ⟨m.trans m', rfl⟩, by rw [padCall, lawWith_call, baseL, under, Kit.serve, if_neg ne, l, PMF.pure_map, if_pos c]; rfl⟩
/-- A written point is read from the list. -/
theorem gives_writtenL {z : Ora₂ Γ} {v} (kind : oracle z = toss (.ask z)) (e : b.written z = some v) :
    Gives (lowL g C D σ) (NearL co b d) (oracle z) v := kind ▸ gives_restL fun b' m => ⟨b', .refl _, by
  have : b'.read z = pure v := by
    rw [← m.1] at e
    cases z <;> first | (simp only [Lists.read, e, Option.elim_some]; done) | cases kind
  exact (law_raise _ _).trans ((lawWith_map _ _ _).trans (by rw [law_deepL, this, lawWith_pure, PMF.pure_map]))⟩
theorem gives_seenL : Gives (lowL g C D σ) (NearL co b d) (sec .seen) fun _ => none := gives_restL fun b' _ => ⟨b', .refl _, rfl⟩
theorem gives_readyL (id seed ok) : Gives (lowL g C D σ) (NearL co b d) (toss (.ready id seed ok)) () := gives_restL fun b' _ => ⟨b', .refl _, rfl⟩
theorem law_showL (h) : lawWith (lowL g C D σ) (sec (.show h)) (co, b, d, ()) = .pure (g.salt h, co, b.shown h (g.salt h), d, ()) := by
  rw [sec, law_restL, Kit.serve, lawWith_map, law_liftL]; erw [law_fixed]; simp only [PMF.pure_map]; rfl
theorem law_makeL {h} (e : b.made h = none) (x) : lawWith (lowL g C D σ) (sec (.make h x)) (co, b, d, ()) =
    .pure (g.tab (h, x - σ, g.salt h), co, b.fixed h x (g.tab (h, x - σ, g.salt h)), d, ()) := by
  rw [sec, law_restL, Kit.serve, lawWith_map, law_liftL, kit₂]
  simp only [if_pos e]; erw [law_salted]; simp only [PMF.pure_map]
/-- A look-up that raises no flag. -/
def Fine (s : Lists Γ) (h : Label Γ) (x : Ext) (salt : B32) (v : Dig) : Prop := ¬ (s.made h = some v ∧ s.opened h ≠ some (salt, x, v) ∨
  s.made h ≠ some v ∧ ∃ y ∈ s.found (h, v), y ≠ some (x, if ∃ o ∈ s.opened h, o.1 = salt then none else some salt))
theorem law_lookL (h x salt) : lawWith (lowL g C D σ) (sec (.ask (h, x, salt))) (co, b, d, ()) =
    (lawWith (deskM g D) (b.commitment h x salt) (d, ())).map fun r => (r.1, co, { b with bad := b.bad ∨ ¬ Fine b.toLists h x salt r.1 }, r.2) := by
  rw [sec, law_restL]
  erw [law_raise]
  simp only [Bureau.serve, Bureau.look, lawWith_map, law_deepL, PMF.map_comp, Fine, not_not, show 4 ≤ 6 by decide, true_and]; rfl
theorem gives_coinL {x v} (e : Gives (baseL g C D σ) (NearB b d) (coinLayer (R := Rest.Ans) C false (.inl x) co) (v, co)) :
    Gives (lowL g C D σ) (NearL co b d) (coin x) v := by
  rintro ⟨_, b', _⟩ ⟨rfl, n, rfl⟩
  obtain ⟨s, m, l⟩ := e _ ⟨n, rfl⟩
  exact ⟨(_, s), ⟨rfl, m⟩, by rw [law_coinL]; erw [l]; rw [PMF.pure_map]⟩
variable (g C) in
/-- The coin of an honest member, short of the pads that it shares with cheaters. -/
def partOf (p : Coins Γ) (id : B32) (i : Party Γ.ρ) (n : ℕ) : Coin := p.shares.elim 0 (· n i) + signed (p.set \ C) i fun l =>
  if l ∈ (p.set \ C).erase i then g.extra (.hidden (.pads 0 id (min i l) (max i l) n)) else 0
theorem gives_partL {i} (hi : i ∉ C) (p id n) : Gives (baseL g C D σ) (NearB b d) (part (R := Rest.Ans) C p id i n) (partOf g C p id i n) :=
  (Gives.members fun _ hl => gives_padL (ne_of_mem_erase hl).symm ⟨hi, (mem_sdiff.1 (mem_of_mem_erase hl)).2⟩ id n).map _
theorem partOf_moved {p : Coins Γ} (e : p.shares ≠ none) (id i n) :
    partOf g C (moved g C K id p) id i n = partOf g C p id i n + surplus g C K id p.set (p.blocks * Γ.ρ.K) i n := by
  obtain ⟨u, e⟩ := Option.ne_none_iff_exists'.1 e
  simp only [partOf, moved, e, Option.map_some, Option.elim_some]; abel

/-! ## Calls of the right side -/
theorem gives_restR {x : Rest Γ} {v} (e : lawWith g.host (lowest C K (.inr x) T) () = .pure ((v, T), ())) :
    Gives (lowR g C K) (· = (co, T, ())) (call (R := Two CoinOp.Ans Rest.Ans) (.inr x)) v := .of_law (by rw [law_restR, e, PMF.pure_map])
theorem law_kept (x) : lawWith g.host ((·, T) <$> call (R := Full V) x) () = .pure ((g x, T), ()) := by rw [lawWith_map, law_fixed, PMF.pure_map]
theorem gives_oraR {z : Ora Γ} (e : ∀ key ct n, z ≠ .mask key ct n) : Gives (lowR g C K) (· = (co, T, ())) (Hybrid.keyed (.ora z)) (g.floor (.inl (.inr z))) :=
  gives_restR (by
    cases z
    case mask => exact (e _ _ _ rfl).elim
    all_goals exact law_kept _)
theorem gives_openMaskR (key ct n) : Gives (lowR g C K) (· = (co, T, ())) (Hybrid.keyed (.ora (.mask key ct n))) (g.extra (.mask (.mask key ct n))) :=
  gives_restR (law_kept _)
theorem gives_maskR {a l} (ne : a ≠ l) (ct n) : Gives (lowR g C K) (· = (co, T, ())) (Hybrid.keyed (.mask a l ct n)) (g.extra (.mask (.mask (pairKey K a l) ct n))) :=
  gives_restR (by rw [lowest, if_neg ne]; exact law_kept _)
theorem gives_pubR (z) : Gives (lowR g C K) (· = (co, T, ())) (Hybrid.keyed (.pub z)) (g.extra (.pub z)) := gives_restR (law_kept _)
theorem gives_checkR {a l} (ne : a ≠ l) (id v) : Gives (lowR g C K) (· = (co, T, ())) (Hybrid.keyed (.check id v a l))
    (if a ∉ C ∧ l ∉ C then g.extra (.hidden (.checkPad 0 id v (min a l) (max a l))) else g.extra (.pub (.checkPad (pairKey K a l) id v (min a l) (max a l)))) :=
  gives_restR (by rw [lowest, if_neg ne]; split_ifs <;> exact law_kept _)
theorem gives_knownR {a l} (ne : a ≠ l) (c : l ∈ C) (id n) : Gives (lowR g C K) (· = (co, T, ())) (Hybrid.keyed (.known id a l n))
    (g.extra (.pub (.pads (pairKey K a l) id (min a l) (max a l) n))) := gives_restR (by rw [lowest, if_pos ⟨ne, .inr c⟩]; exact law_kept _)
theorem gives_padR {a l} (ne : a ≠ l) (c : a ∉ C ∧ l ∉ C) (id n) : Gives (baseR g C K) (· = (T, ())) (padCall (R := Rest.Ans) (id, a, l, n))
    (g.extra (.hidden (.pads 0 id (min a l) (max a l) n))) :=
  .of_law (by rw [padCall, lawWith_call, baseR, under, lowest, if_neg ne, if_pos c]; exact (congrArg _ (law_kept _)).trans (PMF.pure_map ..))
theorem gives_partR {i} (hi : i ∉ C) (p id n) : Gives (baseR g C K) (· = (T, ())) (part (R := Rest.Ans) C p id i n) (partOf g C p id i n) :=
  (Gives.members fun _ hl => gives_padR (ne_of_mem_erase hl).symm ⟨hi, (mem_sdiff.1 (mem_of_mem_erase hl)).2⟩ id n).map _
theorem gives_askR (z) : Gives (lowR g C K) (· = (co, T, ())) (sec (.ask z)) (g.tab z) := gives_restR (law_kept _)
theorem gives_showR (h) : Gives (lowR g C K) (· = (co, T, ())) (sec (.show h)) (g.salt h) := gives_restR (law_kept _)
theorem gives_makeR (h x) : Gives (lowR g C K) (· = (co, T, ())) (sec (.make h x)) (g.tab (h, x, g.salt h)) :=
  gives_restR (by rw [lowest, lawWith_map, law_salted, PMF.pure_map])
theorem gives_seenR : Gives (lowR g C K) (· = (co, T, ())) (sec .seen) fun _ => none := gives_restR rfl
theorem gives_readyR (id seed ok) : Gives (lowR g C K) (· = (co, T, ())) (toss (.ready id seed ok)) () := gives_restR rfl
theorem law_tossR (z) : lawWith (lowR g C K) (toss (.ask z)) (co, T, ()) =
    (Hybrid.peek (T z) z.law).map fun v => (v, co, update T z (some v), ()) := by
  rw [toss, law_restR, lowest, lawWith_sample, Hybrid.ro_peek]; simp only [PMF.map_comp]; rfl
theorem gives_writtenR {z : Ora₂ Γ} {v} (kind : oracle z = toss (.ask z)) (e : T z = some v) : Gives (lowR g C K) (· = (co, T, ())) (oracle z) v :=
  .of_law (by rw [kind, law_tossR, e, Hybrid.peek, Option.elim_some, PMF.pure_map, ← e, update_eq_self])
theorem gives_coinR {x v} (e : Gives (baseR g C K) (· = (T, ())) (coinLayer (R := Rest.Ans) C false (.inl x) co) (v, co)) :
    Gives (lowR g C K) (· = (co, T, ())) (coin x) v := .of_law (by rw [law_coinR, e.law, PMF.pure_map])
/-- Calls of the clerk. -/
theorem gives_given {z v} {s : Hall Γ} (e : Gives (lowR g C K) (· = (s.2.2.1, s.2.2.2, ())) (oracle z) v) :
    Gives (deskR g C K k D Qa Qs Qr) (· = (d, s, ())) (given₂ z) v := .of_law (by rw [law_given, e.law, PMF.pure_map])
theorem gives_mine (z) {s : Hall Γ} : Gives (deskR g C K k D Qa Qs Qr) (· = (d, s, ())) (inside (mine₂ z)) (g.floor (.inr (.inr z))) :=
  .of_law (by rw [law_inside, law_mine, PMF.pure_map])
theorem gives_hash (y) {s : Hall Γ} : Gives (deskR g C K k D Qa Qs Qr) (· = (d, s, ())) (outside (.oracle (.inl y))) (g.hash y) :=
  .of_law (by rw [law_outside, calling, lawWith_map, Hybrid.oracles, law_hashR, PMF.pure_map, PMF.pure_map])
theorem gives_mask (key ct n) {s : Hall Γ} : Gives (deskR g C K k D Qa Qs Qr) (· = (d, s, ())) (outside (.oracle (.inr (.inl (.mask key ct n)))))
    (g.extra (.mask (.mask key ct n))) :=
  .of_law (by rw [law_outside, calling, lawWith_map, Hybrid.oracles, law_midR, upper, lawWith_map, (gives_openMaskR key ct n).law]; simp only [PMF.pure_map])
theorem gives_excess {z : Ora₂ Γ} [Sub z.Ans] (kind : oracle z = Hybrid.keyed (.pub z)) {s : Hall Γ} :
    Gives (deskR g C K k D Qa Qs Qr) (· = (d, s, ())) (excess z) (g.mine z - g.extra (.pub z)) :=
  (gives_mine _).seq ((gives_given (kind ▸ gives_pubR z)).seq (.pure _))
end Glaze.Game.Quantum.Pool
