import Rime.Mldsa87.Proof.Stamped.InvSpec
open Common Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {Q α β : Type} {R : Q → Type}
attribute [local irreducible] accept narrow low bare outer shareOf
theorem Lv.imp {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v => ih v (h v)
theorem Lv.fixed {Z : Type} {V : Z → Type} {t : (z : Z) → V z} {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) :
    ∀ a ∈ (Common.fixed t p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask z k ih => exact ih _ (h _)
theorem Lv.map {P : β → Prop} {p : Prog Q R α} {f : α → β} (h : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) :=
  leaves_bind h fun _ => id
theorem Lv.bind {P : α × Kept ρ W → Prop} {P' : β × Kept ρ W → Prop} {p : KS ρ W R α} {f : α → KS ρ W R β} {K}
    (h : Leaves P (p K)) (h' : ∀ y, P y → Leaves P' (f y.1 y.2)) : Leaves P' ((p >>= f) K) := leaves_bind h h'
theorem Lv.ite {P : α × Kept ρ W → Prop} {c : Prop} [Decidable c] {p q : KS ρ W R α} {K} (h : c → Leaves P (p K))
    (h' : ¬ c → Leaves P (q K)) : Leaves P ((if c then p else q) K) := by split_ifs with e; exacts [h e, h' e]
theorem Lv.dite {P : α × Kept ρ W → Prop} {c : Prop} [Decidable c] {p : c → KS ρ W R α} {q : ¬ c → KS ρ W R α} {K}
    (h : ∀ e, Leaves P (p e K)) (h' : ∀ e, Leaves P (q e K)) : Leaves P ((if e : c then p e else q e) K) := by
  split_ifs with e; exacts [h e, h' e]
theorem Lv.modify {P : β × Kept ρ W → Prop} {f : Kept ρ W → Kept ρ W} {k : PUnit → KS ρ W R β} {K} (h : Leaves P (k ⟨⟩ (f K))) :
    Leaves P ((_root_.modify f >>= k) K) := h
theorem Lv.get {P : β × Kept ρ W → Prop} {k : Kept ρ W → KS ρ W R β} {K} (h : Leaves P (k K K)) : Leaves P ((MonadState.get >>= k) K) := h
theorem Lv.up (p : Prog Q R α) (K : Kept ρ W) : Leaves (fun r => r.2 = K) (Share.up p K) := leaves_map _ fun _ => rfl
def Grows (K K' : Kept ρ W) : Prop := ∃ l, K' = { K with log := l ++ K.log }
def Lasts (K K' : Kept ρ W) : Prop := ∃ l t, K' = { K with log := l ++ K.log, sent := t }
theorem Grows.refl (K : Kept ρ W) : Grows K K := ⟨[], rfl⟩
theorem Grows.trans {K K' K'' : Kept ρ W} (h : Grows K K') (h' : Grows K' K'') : Grows K K'' := by
  obtain ⟨l, rfl⟩ := h; obtain ⟨l', rfl⟩ := h'; exact ⟨l' ++ l, by simp⟩
theorem Grows.lasts {K K' : Kept ρ W} (h : Grows K K') : Lasts K K' := by obtain ⟨l, rfl⟩ := h; exact ⟨l, _, rfl⟩
theorem Lasts.trans {K K' K'' : Kept ρ W} (h : Lasts K K') (h' : Lasts K' K'') : Lasts K K'' := by
  obtain ⟨l, t, rfl⟩ := h; obtain ⟨l', t', rfl⟩ := h'; exact ⟨l' ++ l, t', by simp⟩
theorem Lasts.mem {K K' : Kept ρ W} (h : Lasts K K') {e} (he : e ∈ K.log) : e ∈ K'.log := by
  obtain ⟨l, t, rfl⟩ := h; exact List.mem_append_right _ he
theorem Lasts.fields {K K' : Kept ρ W} (h : Lasts K K') :
    K'.book = K.book ∧ K'.seen = K.seen ∧ K'.met = K.met ∧ K'.opened = K.opened ∧ K'.signed = K.signed := by
  obtain ⟨l, t, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem Lv.each {n : ℕ} {T : Kept ρ W → Kept ρ W → Prop} (refl : ∀ K, T K K) (trans : ∀ K K' K'', T K K' → T K' K'' → T K K'')
    {f : Fin n → KS ρ W R α} (h : ∀ j K, Leaves (fun r => T K r.2) (f j K)) : ∀ K, Leaves (fun r => T K r.2) (Common.each n f K) := by
  induction n with
  | zero => exact refl
  | succ n ih => exact fun K => Lv.bind (h 0 K) fun y hy => Lv.bind (ih (fun j => h j.succ) y.2) fun z hz => trans _ _ _ hy hz
variable {m : Sim ρ W R}
theorem Lv.look (x : Pt ρ W) (K : Kept ρ W) : Leaves (fun r => Grows K r.2 ∧
    (marked x → K.book.written x ∨ (Low.s x, mark x r.1) ∈ r.2.log)) (Share.look m x K) := leaves_map _ fun v => by
  by_cases h : marked x ∧ ¬ K.book.written x
  · simp only [if_pos h]; exact ⟨⟨[_], rfl⟩, fun _ => .inr (List.mem_cons_self ..)⟩
  · simp only [if_neg h]; exact ⟨.refl K, fun a => .inl (by simpa [a] using h)⟩
theorem Lv.look' (x : Pt ρ W) (K : Kept ρ W) : Leaves (fun r => Grows K r.2) (Share.look m x K) := Lv.imp (Lv.look x K) fun _ h => h.1
theorem Lv.onF (p : P α) (K : Kept ρ W) : Leaves (fun r => Grows K r.2) (Share.onF m p K) := by
  induction p generalizing K with
  | ret a => exact .refl K
  | draw p k ih => exact fun b => ih b K
  | ask y k ih =>
    exact leaves_bind (P := fun r => Grows K r.2) (leaves_map _ fun o => ⟨[_], rfl⟩) fun r h => Lv.imp (ih r.1 r.2) fun _ => h.trans
theorem Lv.offer (K : Kept ρ W) : Leaves (fun r => Grows K r.2) (Share.offer m K) :=
  Lv.bind (Lv.up _ K) fun y hy => by
    obtain ⟨a, K'⟩ := y; obtain rfl : K' = K := hy; exact Lv.look' (m := m) (.handle a) K'
theorem Lv.looks {n : ℕ} {Y : Type} {f : Fin n → KS ρ W R Y} (h : ∀ j K, Leaves (fun r => Grows K r.2) (f j K)) (K) :
    Leaves (fun r => Grows K r.2) (Common.each n f K) := Lv.each Grows.refl (fun _ _ _ => Grows.trans) h K
theorem Lv.share (h : Keeps m.mask) (i E k a ct X u j d c) (K : Kept ρ W) :
    Leaves (fun r => Lasts K r.2) (Share.share m i E k a ct X u j d c K) := by
  refine Lv.ite (fun _ => Lv.bind (Lv.look' (m := m) _ K) fun y hy => ?_) fun _ => (Grows.refl K).lasts
  exact leaves_bind (h _ _ _ _ _ _) fun r hr => hy.lasts.trans ⟨[], r.2.sent, hr⟩
theorem Lv.answers (h : Keeps m.mask) (g i E k a total D mu ct d) (K : Kept ρ W) :
    Leaves (fun r => Lasts K r.2) (Share.answers m g i E k a total D mu ct d K) := by
  refine Lv.bind (Lv.looks (fun j => Lv.look' (m := m) (.offset D mu j)) K) fun y hy => ?_
  refine Lv.bind (Lv.onF (m := m) _ y.2) fun p hp => ?_
  refine Lv.bind (Lv.look' (m := m) _ p.2) fun X hX => ?_
  refine Lv.bind (Lv.up _ X.2) fun c hc => ?_
  refine Lv.bind (Lv.each (T := Lasts) (fun K => (Grows.refl K).lasts) (fun _ _ _ => Lasts.trans) (fun j K => ?_) c.2) fun z hz => ?_
  · cases p.1 j; exacts [(Grows.refl K).lasts, Lv.share h ..]
  · exact ((hy.trans (hp.trans hX)).lasts).trans (hc ▸ hz)

def Kept.made (K : Kept ρ W) (i : Fin ρ.n) (n : Fin W.qC) (d : Dig) : Kept ρ W := { K.note (.tok n) d with
  book := { K.book with made := (n, i, d) :: K.book.made }, met := K.met || decide (d ∈ K.seen) }
def Kept.shows (K : Kept ρ W) (gid : Dig) (i : Fin ρ.n) (a : Tok ρ W) (c : Batch ρ) : Kept ρ W :=
  { K with book := K.book.bound gid i a, opened := (i, a, c) :: K.opened }
def Planned (G : Group (Gs ρ W)) (i : Fin ρ.n) (a : Tok ρ W) (c : Batch ρ) (K K' : Kept ρ W) : Prop := K' = K ∨
  K.book.Opens i a ∧ ∃ sl tr D, Slots K.book i a c.cms sl ∧ K' = K.planned G ⟨a.n, a.S, c, sl, tr, D⟩
def Stamped (e : Content ρ) : Prop :=
  ∃ (ctr : B 2) (ctx M : Bytes), e.msg = format (e.D.bytes ++ ctr.bytes ++ ctx) M ∧ ctx.length ≤ 189 ∧ M.length ≤ ρ.most
variable (G : Group (Gs ρ W)) (i : Fin ρ.n) (room : Room) (n : ℕ) (l : Link ρ W) (K : Kept ρ W)
inductive Move : Link ρ W → List (Note (Gs ρ W)) → Kept ρ W → Prop
  | idle : Move l [] K
  | offer u K' : Grows K K' → Move { l with offer := u } [.offer] K'
  | void : room.commit → Move { l with offer := none } [.commit] K
  | commit u' (a : Tok ρ W) K' : room.commit → a.n.val = n → i ∈ a.S.1 → Grows (K.made i a.n a.cm) K' →
      Move ⟨u', some (a, none)⟩ [.offer, .commit] K'
  | drop K' : Grows K K' → Move { l with other := none } [] K'
  | bind a c K₁ sd pad : l.other = some (a, none) → c.cms i = a.cm → Planned G i a c K K₁ →
      Move { l with other := some ({ a with sd := sd, pad := pad }, some c) } [] (K₁.shows G.gid i { a with sd := sd, pad := pad } c)
  | sign a c (e : Content ρ) K₁ K' notes : l.other = some (a, some c) → Grows K K₁ →
      ((K.book.stamps (.session e.D e.mu)).isSome ∨ (Low.s (.session e.D e.mu), e.ct) ∈ K₁.log) → Stamped e →
      Lasts { K₁ with signed := (i, a, c, e) :: K₁.signed } K' →
      (notes = [] ∨ ∃ pts, notes = [.bind a.S e.ct e.msg, .answer e.ct pts]) → Move { l with other := none } notes K'
variable {G i room n l K}
theorem step_move (h : m.Tame) (E k) (x : Req ρ W) :
    Leaves (fun r => Move G i room n l K r.1.2.1 r.1.2.2 r.2) (step m G i E k room n x l K) := by
  cases x with
  | offer =>
    refine Lv.ite (fun _ => Lv.bind (Lv.offer (m := m) K) fun y hy => ?_) fun _ => .idle
    exact .offer _ _ hy
  | commit u salt S =>
    refine Lv.dite (fun c => Lv.bind (Lv.up _ K) fun y hy => ?_) fun _ => .idle
    rcases y with ⟨_ | b, K₀⟩ <;> obtain rfl : K₀ = K := hy
    · exact .void c.2.2.2.2
    · refine Lv.bind (Lv.up _ K₀) fun v hv => ?_
      obtain ⟨v, K₁⟩ := v; obtain rfl : K₁ = K₀ := hv
      refine Lv.modify (Lv.bind (Lv.offer (m := m) (K₁.made i ⟨n, c.1⟩ v.2.1)) fun w hw => ?_)
      exact .commit _ ⟨⟨n, c.1⟩, u, S, b, v.1, v.2.1, v.2.2⟩ _ c.2.2.2.2 rfl c.2.2.1 hw
  | bind u cms total =>
    rcases e : l.other with _ | ⟨a, _ | c⟩ <;> simp only [step, e]
    · exact .idle
    · refine Lv.ite (fun _ => Lv.ite (fun c₂ => ?_) fun _ => .drop _ (.refl K)) fun _ => .idle
      refine Lv.bind (h.plan G i a ⟨cms, total⟩ K) fun y hy => ?_
      refine Lv.get (Lv.bind (Lv.up (m.shown (G.gid, i) a y.2.book) y.2) fun v hv => ?_)
      obtain ⟨v, K₁⟩ := v; obtain rfl : K₁ = y.2 := hv
      exact Move.bind a ⟨cms, total⟩ _ v.1 v.2 e c₂ hy
    · exact .idle
  | sign u sd ctr ctx M =>
    rcases e : l.other with _ | ⟨a, _ | c⟩ <;> simp only [step, e]
    · exact .idle
    · exact .idle
    · refine Lv.ite (fun c₁ => ?_) fun _ => .idle
      refine Lv.bind (P := fun r => Grows K r.2) (Lv.looks (fun j K => ?_) K) fun o ho => ?_
      · exact Lv.ite (fun _ => Lv.look' (m := m) (.commit G.gid j (sd j)) K) fun _ => Grows.refl K
      refine Lv.ite (fun _ => ?_) fun _ => .drop _ ho
      refine Lv.bind (Lv.look' (m := m) _ o.2) fun D hD => ?_
      refine Lv.bind (Lv.onF (m := m) _ D.2) fun mu hm => ?_
      refine Lv.bind (Lv.look (m := m) _ mu.2) fun ct hc => ?_
      have gr := ho.trans (hD.trans hm)
      let e' : Content ρ := ⟨fun j => (o.1 j).2, D.1, format (D.1.bytes ++ ctr.bytes ++ ctx) M, mu.1, ct.1⟩
      have fin {K' notes} := Move.sign (G := G) (i := i) (room := room) (n := n) a c e' ct.2 K' notes e (gr.trans hc.1)
        (gr.lasts.fields.1 ▸ hc.2 rfl) ⟨ctr, ctx, M, rfl, c₁.2⟩
      let K₂ : Kept ρ W := { ct.2 with signed := (i, a, c, e') :: ct.2.signed }
      refine Lv.modify (Lv.ite (K := K₂) (fun _ => ?_) fun _ => fin (Grows.refl _).lasts (.inl rfl))
      refine Lv.bind (Lv.looks (fun j => Lv.look' (m := m) (.digits D.1 mu.1 j)) K₂) fun d hd => ?_
      refine Lv.ite (fun _ => ?_) fun _ => fin hd.lasts (.inl rfl)
      refine Lv.bind (Lv.up _ d.2) fun b hb => ?_
      refine Lv.ite (fun _ => fin (hb ▸ hd.lasts) (.inl rfl)) fun _ => ?_
      refine Lv.bind (Lv.answers h.mask _ _ _ _ _ _ _ _ _ _ b.2) fun r hr => ?_
      exact fin (hd.lasts.trans (hb ▸ hr)) (.inr ⟨_, rfl⟩)
end Rime.Mldsa87.Share
