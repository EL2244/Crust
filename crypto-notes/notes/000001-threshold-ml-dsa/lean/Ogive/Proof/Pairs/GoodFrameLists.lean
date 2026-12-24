import Ogive.Proof.Pairs.GoodFrameBlocks
/-! # The frame keeps lists and chains -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Finset Common Common.Hop Keeper
open Ogive.Front (Shadow AllListed)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {a : Rho × Mat} {s rest : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ ℓ' : Trace slots Γ}
  {σ σ' : State slots Γ} {t t' : Shadow (.pairs slots) Γ}
theorem Listing.place {d r l} (h : Listing a s rest g ℓ d r l) {n : ℕ} {y : Attempt} (e : l[n]? = some y) : r.places[n]? = some y.key := by
  rw [← h.keys, List.getElem?_map, e]; rfl
theorem Listing.index {d r l} (h : Listing a s rest g ℓ d r l) {n n' : ℕ} {x} (e : r.places[n]? = some x) (e' : r.places[n']? = some x) : n = n' :=
  (List.getElem?_inj (List.getElem?_eq_some_iff.1 e).1 h.nodup).1 (e.trans e'.symm)
theorem Listing.head {d r l} (h : Listing a s rest g ℓ d r l) : ∃ x, r.places[0]? = some x := by
  have : 0 < r.places.length := by rw [← h.keys, List.length_map]; exact h.size.1
  exact ⟨_, List.getElem?_eq_getElem this⟩
/-- A party answers a List on a name once: the places of a request under a name in its log are not all free. -/
theorem Lists.not_free (h : Lists a s rest g v ℓ σ t) (hp : Pools a s g v ℓ σ) (c : Clean ℓ' g v) (i : ℓ ⊆ ℓ') {j d r r' l} (e : ⟨j, d, r⟩ ∈ σ.log)
    (k : Listing a s rest g ℓ' d r' l) (free : ∀ x ∈ r'.places, ((σ.keepers j).free x).isSome) : False := by
  obtain ⟨-, -, -, -, ⟨l₀, m, -⟩, first, -⟩ := h.entry _ e
  obtain ⟨rfl, -⟩ := (m.mono i).unique c k
  obtain ⟨x, p⟩ := k.head
  have := free x (List.mem_of_getElem? p)
  rw [(first x p).not_free (hp.sound j)] at this; cases this
theorem Lists.frame (h : Lists a s rest g v ℓ σ t) (hp : Pools a s g v ℓ σ) (c : Clean ℓ' g v) (f : Frame a s rest g v ℓ ℓ' σ σ' t t') :
    Lists a s rest g v ℓ' σ' t' := by
  have old (e) (m : e ∈ σ'.log) : e ∈ σ.log ∨ Entered a s rest g ℓ' σ σ' t' e ∧ ∀ e' ∈ σ'.log, e' ∈ σ.log ∨ e' = e := by
    rcases f.log with z | ⟨e₀, z, n⟩
    · exact .inl (z ▸ m)
    · rw [z] at m ⊢
      rcases List.mem_cons.1 m with rfl | m
      exacts [.inr ⟨n, fun _ k => (List.mem_cons.1 k).symm⟩, .inl m]
  let H (i) (k : Keeper slots Γ) : Prop := ∀ d₁ l, k.lists d₁ = some l → ∃ r, ⟨i, d₁, r⟩ ∈ σ'.log ∧ Listing a s rest g ℓ' d₁ r l.places ∧ l.pid = r.pid ∧
    l.mu = muOf a s rest g r.msg ∧ l.more.w = r.w ∧ l.more.pid = r.pid ∧ l.more.S = r.S ∧ ∀ P, k.pools l.pid = some P → P.more.string.isSome
  have H₀ (i) : H i (σ.keepers i) := fun d l e =>
    let ⟨r, h₁, h₂, h₃⟩ := h.held i d l e; ⟨r, f.logs h₁, h₂.mono f.sub, h₃⟩
  have Hs (i k m) (u : Keeper.Sound k) (I : H i k) (o : m.Ok k) (d : Deed a s rest g v ℓ' σ' t' i k m) : H i (k.act m) := fun d₁ l' e => by
    have str {pid} (x : (k.pools pid).isSome) (y : ∀ P, k.pools pid = some P → P.more.string.isSome) (P') (p : (k.act m).pools pid = some P') :
        P'.more.string.isSome := by
      obtain ⟨Q, q⟩ := Option.isSome_iff_exists.1 x
      obtain ⟨P, e, -, z⟩ := string_act o d (u.seen _ _ q) p
      obtain ⟨w, y⟩ := Option.isSome_iff_exists.1 (y P e)
      rw [z w y]; rfl
    rcases lists_from o e with e₀ | ⟨l, y, rfl, e₀, rfl⟩ | ⟨places, rfl⟩
    · obtain ⟨r, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := I _ _ e₀
      exact ⟨r, h₁, h₂, h₃, h₄, h₅, h₆, h₇, str (u.list _ _ e₀).2.2 h₈⟩
    · obtain ⟨r, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := I _ _ e₀
      exact ⟨r, h₁, h₂, h₃, h₄, d.1.1.trans h₅, d.1.2.1.trans h₆, d.1.2.2.trans h₇, str (u.list _ _ e₀).2.2 h₈⟩
    · obtain ⟨r, h₁, -, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := d.1
      exact ⟨r, h₁, h₂, h₃, h₄, h₅, h₆, h₇, str o.2.2.2.2.2 h₈⟩
  have marks (e) (m : e ∈ σ.log) (b : InB e.i) (n x) (p : e.r.places[n]? = some x) : (((σ'.keepers e.i).free x).isSome → Behind σ' e.d₁ n) ∧
      ∀ d n', (σ'.keepers e.i).Held x d n' → d ≠ e.d₁ → Behind σ' e.d₁ n := by
    obtain ⟨-, -, -, -, ⟨l₀, k₀, -⟩, -, far⟩ := h.entry e m
    refine ((f.acts e.i).keeps' (I := fun k => H e.i k ∧ (¬ k.Ahead x ∧ ¬ k.InBlock x) ∧ ((k.free x).isSome → Behind σ' e.d₁ n) ∧
      ∀ d n', k.Held x d n' → d ≠ e.d₁ → Behind σ' e.d₁ n) (hp.sound _) (fun k m u I o d => ⟨Hs _ k m u I.1 o d, far_act o I.2.1, fun z => ?_, fun d' n' z ne => ?_⟩)
      ⟨H₀ _, far x (List.mem_of_getElem? p), fun z => (h.free e m b n x p z).mono f.live, fun d n' z ne => (h.other e m b n x d n' p z ne).mono f.live⟩).2.2
    · obtain ⟨y, z⟩ := Option.isSome_iff_exists.1 z
      rcases free_from o z with z | ⟨_, _, -, -, -, z⟩ | ⟨d', l, cut, n', rfl, le, held, key⟩
      · exact I.2.2.1 (by rw [z]; rfl)
      · exact (I.2.1.2 z).elim
      · by_cases q : d' = e.d₁
        · subst q
          obtain ⟨l', e₁, e₂⟩ := held
          obtain ⟨r, -, k, -⟩ := I.1 _ _ e₁
          obtain ⟨rfl, -⟩ := k.unique c (k₀.mono f.sub)
          obtain rfl := k.index (key ▸ k.place e₂) p
          exact (d.2 b).le le
        · exact I.2.2.2 d' n' ⟨y, held, key⟩ q
    · rcases held_act u o z with z | ⟨_, _, y, -, -, z⟩
      exacts [I.2.2.2 d' n' z ne, I.2.2.1 (by rw [z]; rfl)]
  refine ⟨fun e m => ?_, fun i d m => (f.new _ m).elim (fun m => (h.listed i d m).imp fun _ => (f.logs ·)) id,
    fun i => (f.acts i).keeps' (I := H i) (hp.sound i) (Hs i) (H₀ i), fun d pid S m => (f.new _ m).elim (fun m => ?_) id,
    fun d lv e => (f.opened d lv e).elim (fun e => ?_) id, fun d e => ?_, fun pid S d κ k m => ?_, fun pid j w mu x b m => (f.new _ m).elim (fun m => ?_) id,
    fun e m b n x p => ?_, fun e m b n x d n' p => ?_, fun e m e' m' b q ne n n' x p p' => ?_⟩
  · rcases old e m with m | ⟨⟨h₁, h₂, h₃, h₄, h₅, ⟨l, o, z⟩, -⟩, -⟩
    · obtain ⟨h₁, h₂, h₃, h₄, ⟨l, h₅, h₆⟩, h₇, h₈⟩ := h.entry e m
      exact ⟨h₁, h₂, f.sub h₃, f.sub h₄, ⟨l, h₅.mono f.sub, fun b x y => (h₆ b x y).mono f.sub f.ready⟩,
        fun x p => (h₇ x p).acts (hp.sound _) ((f.acts _).mono fun _ _ => Deed.usual),
        fun x p => (f.acts _).keeps (I := fun k => ¬ k.Ahead x ∧ ¬ k.InBlock x) (fun _ _ I o _ => far_act o I) (h₈ x p)⟩
    · refine ⟨h₁, h₂, h₃, h₄, h₅, fun x p => z ▸ .inr ⟨_, list_held (hp.sound _) o p⟩, fun x p => ?_⟩
      obtain ⟨n, p⟩ := List.mem_iff_getElem?.1 p
      have := ((hp.sound _).act o).held _ _ _ (list_held (hp.sound _) o p)
      rw [z]; exact ⟨this.1, this.2.1⟩
  · obtain ⟨d₁, r, l, h₁, h₂, h₃⟩ := h.home _ _ _ m
    exact ⟨d₁, r, l, h₁, h₂, h₃.imp (fun x => ⟨x.1, x.2.mono f.sub⟩) fun ⟨y, x⟩ => ⟨y, x.mono f.sub⟩⟩
  · obtain ⟨h₁, r, l, h₂, h₃, h₄, h₅⟩ := h.live d lv e
    exact ⟨f.sub h₁, r, l, h₂.mono f.sub, allListed_mono h₃ f.logs, h₄, fun k x y z => f.sub (h₅ k x y z)⟩
  · have e₀ : σ.live d = none := by
      cases q : σ.live d with
      | none => rfl
      | some lv => rw [f.live _ _ q] at e; cases e
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h.quiet d e₀
    have no : ¬ (σ'.live d).isSome := by rw [e]; nofun
    refine ⟨fun m => (f.new _ m).elim h₁ no, fun pid S κ k m => (f.new _ m).elim (h₂ _ _ _ _) fun z => no z.1, fun κ m => (f.new _ m).elim (h₃ κ) no,
      fun x m q => ?_⟩
    rcases f.log with z | ⟨e₁, -, n⟩
    · rw [z] at m ⊢; exact h₄ x m q
    · subst q; exact n.2.2.2.2.2.2 x m e
  · exact (f.new _ m.1).elim (fun z => h.shut _ _ _ _ _ (m.anti f.sub z)) fun z => z.2 m
  · obtain ⟨d₁, r, l, lv, k, h₁, h₂, h₃, h₄⟩ := h.placed _ _ _ _ _ _ m
    exact ⟨d₁, r, l, lv, k, f.live _ _ h₁, h₂.mono f.sub, allListed_mono h₃ f.logs, h₄⟩
  · rcases old e m with m | ⟨⟨-, -, -, -, -, ⟨l, o, z⟩, -⟩, -⟩
    · exact (marks e m b n x p).1
    · rw [z, (((hp.sound _).act o).held _ _ _ (list_held (hp.sound _) o p)).2.2.1]; nofun
  · rcases old e m with m | ⟨⟨-, -, -, -, -, ⟨l, o, z⟩, -⟩, -⟩
    · exact (marks e m b n x p).2 d n'
    · exact fun y ne => (ne (((hp.sound _).act o).once _ _ _ _ _ (z ▸ y) (list_held (hp.sound _) o p)).1).elim
  · have new {e e' : Entry (.pairs slots) Γ} {n n' : ℕ} (m : e ∈ σ.log) (b : InB e.i) (q : e.i = e'.i) (u : Entered a s rest g ℓ' σ σ' t' e')
        (p : e.r.places[n]? = some x) (p' : e'.r.places[n']? = some x) : Behind σ' e.d₁ n := by
      obtain ⟨-, -, -, -, -, ⟨l, o, -⟩, -⟩ := u
      obtain ⟨y, -, z⟩ := list_free o (List.mem_of_getElem? p')
      exact (h.free e m b n x p (by rw [q, z]; rfl)).mono f.live
    rcases old e m with k | ⟨u, all⟩
    · rcases old e' m' with k' | ⟨u', -⟩
      exacts [(h.pair e k e' k' b q ne n n' x p p').imp (·.mono f.live) (·.mono f.live), .inl (new k b q u' p p')]
    · rcases all e' m' with k' | rfl
      exacts [.inr (new k' (q ▸ b) q.symm u p' p), (ne rfl).elim]
theorem Chains.frame (h : Chains a s rest g v ℓ σ) (hp : Pools a s g v ℓ σ) (hl : Lists a s rest g v ℓ σ t) (c : Clean ℓ' g v)
    (f : Frame a s rest g v ℓ ℓ' σ σ' t t') : Chains a s rest g v ℓ' σ' := by
  have used {i d Q} (m : Used g ℓ σ i d Q) (mono : ∀ (l : Listed (After slots Γ)) (y : After slots Γ) c c', Q l c → c.done ≤ c'.done →
      (∀ e, l.more.node = some e → ∃ e', y.node = some e' ∧ e.size ≤ e'.size) → Q { l with more := y } c') : Used g ℓ' σ' i d Q := by
    obtain ⟨d₁, r, coin, h₁, h₂, h₃, h₄⟩ := m
    obtain ⟨-, -, -, -, ⟨l₀, k₀, -⟩, first, -⟩ := hl.entry _ h₁
    obtain ⟨x, p⟩ := k₀.head
    refine ⟨d₁, r, coin, f.logs h₁, f.sub h₂, h₃, ((f.acts i).keeps' (I := fun k => k.First x ∧ ∀ l, k.lists d₁ = some l → ∃ c, l.more.chain = some c ∧ c.d = d ∧ Q l c)
      (hp.sound i) (fun k m u I o z => ⟨I.1.act u o z.usual, fun l' e => ?_⟩) ⟨first x p, h₄⟩).2⟩
    rcases lists_from o e with e₀ | ⟨l, y, rfl, e₀, rfl⟩ | ⟨places, rfl⟩
    · exact I.2 _ e₀
    · obtain ⟨c₀, c₁, c₂, c₃⟩ := I.2 _ e₀
      obtain ⟨c', e₁, e₂, e₃, e₄⟩ := z.2.2.2 c₀ c₁
      exact ⟨c', e₁, e₂.trans c₂, mono l y c₀ c' c₃ e₃ e₄⟩
    · obtain ⟨r', -, rfl, k, -⟩ := z.1
      obtain ⟨rfl, -⟩ := k.unique c (k₀.mono f.sub)
      obtain ⟨y, -, q⟩ := list_free o (List.mem_of_getElem? p)
      rw [I.1.not_free u] at q; cases q
  have size {n : ℕ} (l : Listed (After slots Γ)) (y : After slots Γ) (q : ∃ e', l.more.node = some e' ∧ n < e'.size)
      (k : ∀ e, l.more.node = some e → ∃ e', y.node = some e' ∧ e.size ≤ e'.size) : ∃ e', y.node = some e' ∧ n < e'.size :=
    let ⟨e, x, z⟩ := q; let ⟨e', x', z'⟩ := k e x; ⟨e', x', z.trans_le z'⟩
  refine ⟨fun i => ?_, fun i => ?_, fun d b m => (f.new _ m).elim (fun m => ?_) id, fun d k b m => (f.new _ m).elim (fun m => ?_) id,
    fun ch d k m => (f.new _ m).elim (fun m => ?_) id, fun d e k m => (f.new _ m).elim (fun m => ?_) id,
    fun pid S d e p x m => (f.new _ m).elim (fun m => used (h.body _ _ _ _ _ _ m) fun l y _ _ q _ k => size l y q k) id,
    fun pid S d e k p x m => (f.new _ m).elim (fun m => used (h.slot _ _ _ _ _ _ _ m) fun l y _ _ q _ k => size l y q k) id,
    fun pid S d i x m => (f.new _ m).elim (fun m => used (h.fill _ _ _ _ _ m) fun _ _ _ _ q z _ => q.trans z) id⟩
  · refine (f.acts i).keeps (I := fun k => ∀ d₁ l, k.lists d₁ = some l → l.more.chain = none ∨ ¬ InB i → l.more.Blank) (fun k m I o z d l' e => ?_) (h.blank i)
    rcases lists_from o e with e₀ | ⟨l, y, rfl, e₀, rfl⟩ | ⟨places, rfl⟩
    exacts [I _ _ e₀, z.2.1, fun _ => z.2.2]
  · refine (f.acts i).keeps (I := fun k => ∀ d₁ l c r, k.lists d₁ = some l → l.more.chain = some c → ⟨i, d₁, r⟩ ∈ σ'.log →
      Coined a s rest g ℓ' c.d d₁ r l.places c.coin ∧ Has ℓ' (.home c.d r.pid r.S) ∧ (¬ InB i → c.coin (hidden Γ + 1) = pieceA g d₁ r) ∧
      (InB i → ∃ lv, σ'.live d₁ = some lv ∧ Chained a s rest g v ℓ' d₁ r l.places lv c.done c l.more.node l.more.sym l.more.gone))
      (fun k m I o z d l' c r e => ?_) fun d l c r e q m => ?_
    · rcases lists_from o e with e₀ | ⟨l, y, rfl, e₀, rfl⟩ | ⟨places, rfl⟩
      exacts [I _ _ _ _ e₀, z.2.2.1 c r, fun q => by rw [z.2.1] at q; cases q]
    · have m₀ : (⟨i, d, r⟩ : Entry (.pairs slots) Γ) ∈ σ.log := by
        rcases f.log with z | ⟨e₀, z, -, -, -, -, -, ⟨l', o, -⟩, -⟩
        · exact z ▸ m
        · rw [z] at m
          rcases List.mem_cons.1 m with rfl | m
          · have := o.1; rw [e] at this; cases this
          · exact m
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h.chain i d l c r e q m₀
      exact ⟨h₁.mono f.sub, f.sub h₂, h₃, fun b => let ⟨lv, x, y⟩ := h₄ b; ⟨lv, f.live _ _ x, y.mono f.sub⟩⟩
  · obtain ⟨d₁, r, l, coin, h₁, h₂⟩ := h.side _ _ m; exact ⟨d₁, r, l, coin, h₁.mono f.sub, h₂⟩
  · obtain ⟨d₁, r, l, coin, y, h₁, h₂⟩ := h.bit _ _ _ m; exact ⟨d₁, r, l, coin, y, h₁.mono f.sub, h₂⟩
  · obtain ⟨d₁, r, l, coin, h₁, h₂, h₃⟩ := h.link _ _ _ m; exact ⟨d₁, r, l, coin, h₁.mono f.sub, h₂, h₃.mono f.sub⟩
  · obtain ⟨d₁, r, l, coin, h₁, h₂⟩ := h.step _ _ _ m; exact ⟨d₁, r, l, coin, h₁.mono f.sub, h₂⟩
/-- **The frame** keeps all four groups. -/
theorem Inv.frame (h : Inv a s rest g v ℓ σ t) (c₀ : Sound ℓ) (c : Clean ℓ' g v) (f : Frame a s rest g v ℓ ℓ' σ σ' t t') : Inv a s rest g v ℓ' σ' t' :=
  ⟨h.pools.frame f, h.blocks.frame h.pools c₀ f, h.lists.frame h.pools c f, h.chains.frame h.pools h.lists c f⟩
/-- The same for Good, at a key that stands. -/
theorem Good.frame {σ₀ σ₀'} (h : Good a s g v σ₀ (σ, t) ℓ) (k : σ.key = some rest) (c₀ : Sound ℓ) (c : Clean ℓ' g v) (f : Frame a s rest g v ℓ ℓ' σ σ' t t')
    (read : σ₀' = σ'.read s v) (table : Tabled g ℓ' t') (key : σ'.key = σ.key) (dealt : σ'.dealt = σ.dealt) : Good a s g v σ₀' (σ', t') ℓ' :=
  ⟨read, table, fun e => (by rw [key, k] at e; cases e), fun e => dealt.trans (h.dealt (key ▸ e)),
    fun r e => by
      obtain rfl : rest = r := Option.some.inj (k.symm.trans (key ▸ e))
      exact (h.inv _ k).frame c₀ c f⟩
end Ogive.Pairs.Sym
