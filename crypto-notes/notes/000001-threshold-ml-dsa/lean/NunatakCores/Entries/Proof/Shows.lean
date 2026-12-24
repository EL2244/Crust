import NunatakCores.Entries.Proof.Rel
/-! # The start, the rounding, a new nonce and the spoils -/
noncomputable section
namespace NunatakCores.Entries
open Classical Finset Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {Q : ℕ} {g : Bytes → Out} {key : Key} {e : Extra Γ}
variable {N : Notes p Γ} {X : Full p Γ} {c : Name → PMF High} {B : Book p Γ} {W : Side p Γ} {s : Seen p} {V : Vault p} {n : ℕ} {r : Request p Γ}

theorem coupled_of {α β γ : Type} {Rel : α → β → Prop} {l : PMF γ} {f : γ → α} {f' : γ → β} {a : PMF α} {b : PMF β} (ha : a = l.map f)
    (hb : b = l.map f') (h : ∀ z ∈ l.support, Rel (f z) (f' z)) : Coupled Rel 1 0 a b :=
  .of_joint (l.map fun z => (f z, f' z)) (by rw [ha, PMF.map_comp]; rfl) (by rw [hb, PMF.map_comp]; rfl) fun z hz => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz; exact h y hy
theorem act_eq {k} (hk : B.key = some k) (hr : B.At n r) (x : Act p Γ) : act Q n x B = B.act Q k.pk n r x := by
  simp only [act, Book.step, hk, show B.requests[n]? = some r from hr]

theorem Rel.unseen (h : Rel Q g key N X c B W s V) {a} (e : N.seen a = none) :
    B.entered a = none ∧ a ∉ W.known ∧ ∀ j, j ∉ N.ins a := by
  refine ⟨by_contra fun x => ?_, fun x => (h.known a x).2.2.1 e, fun j x => (h.ins a j x).1 e⟩
  obtain ⟨r, z, -⟩ := h.inv.sound.entered a x
  exact (h.ins a _ (h.entered a r x z).2.2.1).1 e
theorem Rel.start (h : Rel Q g key N X c B W s V) (hr : B.At n r) {i} (ad : N.Admits Q (plain B) n r (.start i)) (U : Vec 6 ℤ) :
    Rel Q g key (N.note n (.start i) U)
      { X with plans := update X.plans (n, i) (r.plan n i), crews := update X.crews (n, i) (Γ.honest r.crew) }
      (update c (n, i) (unif High)) B W s V := by
  obtain ⟨u1, u2, u3⟩ := h.unseen ad.2.2
  have seen {a} (e : N.seen a ≠ none) : (N.note n (.start i) U).seen a ≠ none := by
    simp only [Notes.note, update_apply]; split_ifs; exacts [nofun, e]
  refine { h with
    agree := { h.agree with plans := fun a e => ?_ }, started := fun a e => ?_, fresh := fun a e x z => ?_, entered := fun a r' x z => ?_
    known := fun a x => ?_, ins := fun a j x => ⟨seen (h.ins a j x).1, (h.ins a j x).2⟩, after := fun a r' u x y z => ?_ }
  · exact (update_of_ne (by rintro rfl; exact e ((h.inv.linked.number _).2 u1)) ..).trans (h.agree.plans a e)
  · by_cases z : a = (n, i)
    · subst z; exact ⟨r, hr, ad.2.1, ad.1, update_self .., update_self ..⟩
    · simp only [update_of_ne z]; exact h.started a (by simpa only [Notes.note, update_of_ne z] using e)
  · by_cases y : a = (n, i)
    · subst y; exact update_self ..
    · rw [update_of_ne y]; exact h.fresh a (by simpa only [Notes.note, update_of_ne y] using e) x z
  · rw [update_of_ne (by rintro rfl; exact x u1)]; exact h.entered a r' x z
  · rw [update_of_ne (by rintro rfl; exact u2 x)]
    exact ⟨(h.known a x).1, (h.known a x).2.1, seen (h.known a x).2.2.1, (h.known a x).2.2.2⟩
  · have ne : a ≠ (n, i) := by rintro rfl; exact u3 _ y
    simp only [update_of_ne ne, Full.draw]; exact h.after a r' u x y z

theorem Rel.round (ok : e.Ok) (h : Rel Q g key N X c B W s V) {k} (hk : B.key = some k) (hr : B.At n r) {i ρ v}
    (ad : N.Admits Q (plain B) n r (.round i ρ v)) :
    let B' : Book p Γ := { B with rounds := update B.rounds (n, i) (some (N.turned (n, i) ρ, v)) }
    act Q n (.round i (N.turned (n, i) ρ) v) B = pure (some (), B') ∧ Rel Q g key N X c B' W s V := by
  have hi : Γ.hidden r.crew ∈ N.ins (n, i) := ad.2.2.1 ▸ ok.parties.hidden _
  have en := (((h.ins _ _ hi).2 r hr).2 rfl).resolve_right fun x => ad.2.2.2.2 (h.known _ x).2.1
  have : B.entered (n, i) = some false ∨ B.entered (n, i) = some v := by
    obtain ⟨b, x⟩ := Option.ne_none_iff_exists'.1 en
    cases b
    exacts [.inl x, .inr (by rw [x, ad.2.2.2.1 (h.void _ x)])]
  exact ⟨by rw [act_eq hk hr]; exact if_pos ⟨ad.1, ad.2.1, this⟩, { h with inv := h.inv.round ad.2.1 this }⟩

theorem Rel.nonce (ok : e.Ok) (h : Rel Q g key N X c B W s V) (hr : B.At n r) {i v named}
    (ad : N.Admits Q (plain B) n r (.nonce i v named)) (u : Bits Γ) {x : Nonce p} (hx : x ∈ (newNonce v).support) :
    let rest := ∑ j ∈ (Γ.signers r.crew).erase (Γ.hidden r.crew), u j; let u' := update u (Γ.hidden r.crew) x.u
    s.Allows Q (.nonce (n, i) v rest) ∧ (⟨x.xi, x.coins, ∑ j ∈ Γ.signers r.crew, u' j⟩ : Nonce p).arc v 0 = x.arc v rest ∧
    Rel Q g key N { X with nonces := update X.nonces (n, i) ⟨x.xi, x.coins, ∑ j ∈ Γ.signers r.crew, u' j⟩, bits := update X.bits (n, i) u' } c
      { B with made := insert (.nonce (n, i)) B.made } { W with bits := update W.bits (n, i) u }
      (s.note (.nonce (n, i) v rest) (x.arc v rest)) { V with nonces := update V.nonces (n, i) x } := by
  intro rest u'
  have al : s.Allows Q (.nonce (n, i) v rest) := by_contra fun e => ad.2.2 ((h.inv.linked.made _).2 e)
  have ne {m} (e : .nonce m ∈ B.made) : m ≠ (n, i) := by rintro rfl; exact ad.2.2 e
  refine ⟨al, funext fun l => ?_, { h with
    inv := h.inv.birth hr ad.1 ad.2.1 ad.2.2 al (r := (x.arc v rest, { V with nonces := update V.nonces (n, i) x }))
      ((PMF.mem_support_map_iff _ _ _).2 ⟨x, hx, rfl⟩) (fun _ => rfl) rfl ⟨rfl, rfl⟩
    agree := { h.agree with xi := fun m => ?_ }, bits := fun m r' y z => ?_
    ins := fun a j y => ⟨(h.ins a j y).1, fun r' z => ⟨fun w hw => .inr (((h.ins a j y).2 r' z).1 w hw), ((h.ins a j y).2 r' z).2⟩⟩
    after := fun a r' w y z z' => ?_, nonces := fun m y => ?_, shown := ⟨h.shown.1.trans (Set.subset_insert _ _), h.shown.2⟩ }⟩
  · have : ∑ j ∈ Γ.signers r.crew, u' j = x.u + rest := by
      rw [← add_sum_erase _ _ (mem_sdiff.1 (ok.parties.hidden r.crew)).1, show u' _ = x.u from update_self ..]
      exact congrArg _ (sum_congr rfl fun j hj => update_of_ne (ne_of_mem_erase hj) ..)
    simp only [Nonce.arc, this, Pi.add_apply, Pi.zero_apply, add_zero]
  · by_cases z : m = (n, i)
    · subst z; simp only [update_self, and_self]
    · simp only [update_of_ne z]; exact h.agree.xi m
  · by_cases w : m = (n, i)
    · subst w; cases hr.unique z; simp only [update_self, and_self, u']
    · simp only [update_of_ne w]; exact h.bits m r' (y.resolve_left fun y => w (Item.nonce.inj y)) z
  · obtain ⟨r'', a1, a2, -, a3, -⟩ := h.started a (h.ins a _ z).1
    cases (show B.At a.1 r' from y).unique a1
    have : (X.plans a).nonce ≠ (n, i) := ne (((h.ins a _ z).2 r' y).1 _ ⟨a2, .inl (by rw [a3])⟩)
    intro u; have := h.after a r' w y z z' u
    simpa only [Full.draw, update_of_ne ‹(X.plans a).nonce ≠ (n, i)›] using this
  · exact (h.nonces m y).trans (update_of_ne (ne (h.shown.1 y)) ..).symm

theorem Rel.spoiled (h : Rel Q g key N X c B W s V) (hr : B.At n r) (sp : n ∈ B.spoiled) : B.On n r ∧ ∀ l, B.status l n ≠ .passed := by
  obtain ⟨r', a, b⟩ := h.inv.sound.spoiled n sp
  cases hr.unique a; exact b
/-- An item of a spoiled batch belongs to no entered attempt of another batch that nobody has passed. -/
theorem Rel.same (ok : e.Ok) (h : Rel Q g key N X c B W s V) (hr : B.At n r) (sp : n ∈ B.spoiled) {a r' y} (x : B.entered a ≠ none)
    (z : B.At a.1 r') (w : r'.Names a.1 a.2 y) (np : ∀ l, B.status l a.1 ≠ .passed) (hy : r.Has n y) : a.1 = n := by
  obtain ⟨r'', b1, -, b2, -⟩ := h.inv.sound.entered a x
  cases z.unique b1
  obtain ⟨c1, c2⟩ := h.spoiled hr sp
  have hd := ok.parties.hidden r.crew
  have := h.inv.sound.crew z (b2 _ (ok.parties.hidden _)) w.has hr (c1 _ hd) hy
  exact h.inv.sound.apart _ _ _ r' r y z hr (B.pending_of (b2 _ (this ▸ hd)) (np _)) (B.pending_of (c1 _ hd) (c2 _)) w.has hy
/-- The result of code that makes values known. -/
def Fetched (Q : ℕ) (g : Bytes → Out) (key : Key) (N : Notes p Γ) (X : Full p Γ) (c : Name → PMF High) (B : Book p Γ) (W : Side p Γ) (s : Seen p) (V : Vault p)
    (code : Adversary p (Book p Γ × Side p Γ)) (P : Book p Γ → Side p Γ → Prop) : Prop :=
  ∃ B' W' s', run Q g key code s V = .pure ((B', W'), s', V) ∧ plain B' = plain B ∧ W'.bits = W.bits ∧ Rel Q g key N X c B' W' s' V ∧ P B' W'
theorem Rel.bare (ok : e.Ok) (h : Rel Q g key N X c B W s V) {k} (hk : B.key = some k) (hr : B.At n r) (sp : n ∈ B.spoiled) {i}
    (en : B.entered (n, i) ≠ none) (un : (n, i) ∉ W.known) :
    Fetched Q g key N X c B W s V (bare Q n r i (B, W)) fun B' W' => (n, i) ∈ W'.known ∧ ∀ y, r.Names n i y → y ∈ B'.shown := by
  obtain ⟨e1, -, e3, e4⟩ := h.entered _ r en hr
  have np := (h.spoiled hr sp).2
  have runs := h.inv.act ok.parties hr (.showAttempt i)
  have eq : B.act Q key.pub.pk n r (.showAttempt i) = (·.elim (none, B) fun o =>
      (some o, { B with shown := B.shown ∪ {y | r.Names n i y} })) <$> vault (.spoil (n, i)) := if_pos ⟨sp, en, e4 np un⟩
  rw [eq] at runs
  have i' := runs.2 _ ((PMF.mem_support_pure_iff _ _).2 rfl)
  obtain ⟨r', a1, a2, -, a4⟩ := h.inv.sound.entered _ en
  cases hr.unique a1
  have plan := h.inv.linked.plan _ r en hr
  have items : (V.draw s (n, i)).items = V.items (r.plan n i) := by simp only [Vault.draw, h.inv.exact.copies, Option.getD_none, plan]
  refine ⟨{ B with shown := B.shown ∪ {y | r.Names n i y} }, { W with
      nonces := update W.nonces (r.plan n i).nonce (V.draw s (n, i)).items.1
      cores := fun b => if b = (r.plan n i).block b.2 then (V.draw s (n, i)).items.2 b.2 else W.cores b
      dithers := update W.dithers (n, i) (V.dithers (n, i)), known := insert (n, i) W.known },
    s.note (.spoil (n, i)) ((V.draw s (n, i)).items, V.dithers (n, i)), ?_, rfl, rfl, { h with
    inv := i', agree := { h.agree with }, fresh := fun a x y z => h.fresh a x y fun w => z (.inr w), entered := fun a r' x z => ?_
    known := ?_, ins := fun a j x => ⟨(h.ins a j x).1, fun r' z => ⟨((h.ins a j x).2 r' z).1, fun w =>
      (((h.ins a j x).2 r' z).2 w).imp_right .inr⟩⟩
    nonces := fun m x => ?_, cores := fun b x => ?_
    shown := ⟨Set.union_subset h.shown.1 a4, h.shown.2.1.trans Set.subset_union_left, h.shown.2.2.trans (Set.subset_insert _ _)⟩ },
    .inl rfl, fun y hy => .inr hy⟩
  · rw [Entries.bare, act_eq hk hr, h.inv.pub k hk, eq, run_map, run_map, run_vault runs.1.1, truly, direct_spoil]
    simp only [PMF.pure_map, Option.elim]
  · obtain ⟨b1, b2, b3, b4⟩ := h.entered a r' x z
    refine ⟨b1, b2, b3, fun u w y hy => ?_⟩
    rintro (v | v)
    · exact b4 u (fun k => w (.inr k)) y hy v
    · obtain ⟨a₁, a₂⟩ := a
      obtain rfl : a₁ = n := h.same ok hr sp x z hy u (Request.Names.has v)
      cases hr.unique z
      exact w (.inl (congrArg (Prod.mk a₁) (h.inv.sound.once hr ((h.spoiled hr sp).1 _ (ok.parties.hidden _)) hy v)))
  · rintro a (rfl | x)
    · exact ⟨by simp only [update_self]; exact e1, sp, (h.ins _ _ e3).1, fun r' y _ z w => by cases hr.unique z; exact .inr w⟩
    · obtain ⟨b1, b2, b3, b4⟩ := h.known a x
      exact ⟨by simp only [update_of_ne (show a ≠ (n, i) by rintro rfl; exact un x)]; exact b1, b2, b3, fun r' y u z w => .inl (b4 r' y u z w)⟩
  · simp only [items, Vault.items, update_apply]
    split_ifs with z
    · rw [z]
    · exact h.nonces m (x.resolve_right fun x => by rcases x.2 with x | ⟨_, x⟩; exacts [z (Item.nonce.inj x), nomatch x])
  · simp only [items, Vault.items]
    split_ifs with z
    · rw [← z]
    · refine h.cores b (x.resolve_right fun x => ?_)
      rcases x.2 with x | ⟨b', x⟩
      · cases x
      · cases x; exact z rfl

theorem Rel.fetch (ok : e.Ok) (h : Rel Q g key N X c B W s V) {k} (hk : B.key = some k) (hr : B.At n r) (sp : n ∈ B.spoiled) {y}
    {alone : Adversary p (Book p Γ × Side p Γ)} (ha : y ∉ B.shown → (∀ i, r.Names n i y → B.entered (n, i) = none) →
      Fetched Q g key N X c B W s V alone fun B' _ => y ∈ B'.shown) :
    Fetched Q g key N X c B W s V (fetch Q n r y alone (B, W)) fun B' _ => y ∈ B'.shown := by
  unfold Entries.fetch
  split_ifs with a b
  · exact ⟨B, W, s, rfl, rfl, rfl, h, a⟩
  · obtain ⟨B', W', s', x1, x2, x3, x4, x5⟩ := h.bare ok hk hr sp b.choose_spec.2
      fun k => a ((h.known _ k).2.2.2 r y b.choose_spec.2 hr b.choose_spec.1)
    exact ⟨B', W', s', x1, x2, x3, x4, x5.2 y b.choose_spec.1⟩
  · exact ha a fun i x => by_contra fun z => b ⟨i, x, z⟩
/-- One item shows alone. -/
theorem Rel.alone (ok : e.Ok) (h : Rel Q g key N X c B W s V) (hr : B.At n r) (sp : n ∈ B.spoiled) {y} (hy : r.Has n y) (made : y ∈ B.made)
    (no : ∀ i, r.Names n i y → B.entered (n, i) = none) {s'} {W' : Side p Γ} (i' : Inv Q g key { B with shown := insert y B.shown } s' V)
    (ag : Agree X s' V) (e1 : W' = { W with nonces := W'.nonces, cores := W'.cores })
    (e2 : ∀ m, W'.nonces m = if .nonce m = y then V.nonces m else W.nonces m)
    (e3 : ∀ b, W'.cores b = if .block b = y then V.cores b else W.cores b) :
    Rel Q g key N X c { B with shown := insert y B.shown } W' s' V := by
  rw [e1]
  refine { h with
    inv := i', agree := ag, entered := fun a r' x z => ?_
    known := fun a x => ⟨(h.known a x).1, (h.known a x).2.1, (h.known a x).2.2.1, fun r' y u z w => .inr ((h.known a x).2.2.2 r' y u z w)⟩
    nonces := fun m x => ?_, cores := fun b x => ?_
    shown := ⟨Set.insert_subset made h.shown.1, h.shown.2.1.trans (Set.subset_insert _ _), h.shown.2.2⟩ }
  · obtain ⟨b1, b2, b3, b4⟩ := h.entered a r' x z
    refine ⟨b1, b2, b3, fun u w y' hy' => ?_⟩
    rintro (rfl | v)
    · obtain ⟨a₁, a₂⟩ := a
      obtain rfl : a₁ = n := h.same ok hr sp x z hy' u hy
      cases hr.unique z; exact x (no _ hy')
    · exact b4 u w y' hy' v
  · dsimp only; rw [e2]; split_ifs with z
    exacts [rfl, h.nonces m (x.resolve_left z)]
  · dsimp only; rw [e3]; split_ifs with z
    exacts [rfl, h.cores b (x.resolve_left z)]
theorem Rel.showNonce (ok : e.Ok) (h : Rel Q g key N X c B W s V) {k} (hk : B.key = some k) (hr : B.At n r) {m}
    (ad : N.Admits Q (plain B) n r (.showNonce m)) : Fetched Q g key N X c B W s V (Entries.fetch Q n r (.nonce m) ((fun o =>
      (o.2, o.1.elim W fun x => { W with nonces := update W.nonces m x })) <$> act Q n (.showNonce m) B) (B, W))
      fun B' _ => .nonce m ∈ B'.shown := h.fetch ok hk hr ad.1 fun un no => by
  have runs := h.inv.act ok.parties hr (.showNonce m)
  have eq : B.act Q key.pub.pk n r (.showNonce m) = (·.elim (none, B) fun o =>
      (some o, { B with shown := insert (.nonce m) B.shown })) <$> vault (.showNonce m) := if_pos ⟨ad.1, ad.2.1, ad.2.2, un, no⟩
  rw [eq] at runs
  refine ⟨{ B with shown := insert (.nonce m) B.shown }, { W with nonces := update W.nonces m (V.nonces m) }, s.note (.showNonce m) (V.nonces m), ?_, rfl, rfl, h.alone ok hr ad.1 ad.2.1 ad.2.2 no
    (runs.2 _ ((PMF.mem_support_pure_iff _ _).2 rfl)) { h.agree with } rfl (fun m' => ?_) (fun _ => (if_neg nofun).symm), .inl rfl⟩
  · rw [act_eq hk hr, h.inv.pub k hk, eq, run_map, run_map, run_vault runs.1.1, truly, direct_showNonce]
    simp only [PMF.pure_map, Option.elim]
  · by_cases z : m' = m <;> simp [z]
theorem Rel.showBlock (ok : e.Ok) (h : Rel Q g key N X c B W s V) {k} (hk : B.key = some k) (hr : B.At n r) {m}
    (ad : N.Admits Q (plain B) n r (.showBlock m)) : Fetched Q g key N X c B W s V (Entries.fetch Q n r (.block m) ((fun o =>
      (o.2, o.1.elim W fun x => { W with cores := update W.cores m x })) <$> act Q n (.showBlock m) B) (B, W))
      fun B' _ => .block m ∈ B'.shown := h.fetch ok hk hr ad.1 fun un no => by
  have runs := h.inv.act ok.parties hr (.showBlock m)
  have eq : B.act Q key.pub.pk n r (.showBlock m) = (·.elim (none, B) fun o =>
      (some o, { B with shown := insert (.block m) B.shown })) <$> vault (.showBlock m) := if_pos ⟨ad.1, ad.2.1, ad.2.2, un, no⟩
  rw [eq] at runs
  refine ⟨{ B with shown := insert (.block m) B.shown }, { W with cores := update W.cores m (V.cores m) }, s.note (.showBlock m) (V.cores m), ?_, rfl, rfl, h.alone ok hr ad.1 ad.2.1 ad.2.2 no
    (runs.2 _ ((PMF.mem_support_pure_iff _ _).2 rfl)) { h.agree with } rfl (fun _ => (if_neg nofun).symm) (fun m' => ?_), .inl rfl⟩
  · rw [act_eq hk hr, h.inv.pub k hk, eq, run_map, run_map, run_vault runs.1.1, truly, direct_showBlock]
    simp only [PMF.pure_map, Option.elim]
  · by_cases z : m' = m <;> simp [z]
end NunatakCores.Entries
