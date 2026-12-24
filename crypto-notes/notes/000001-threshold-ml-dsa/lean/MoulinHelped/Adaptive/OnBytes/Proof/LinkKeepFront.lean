-- Counterpart under static corruption: `MoulinHelped.Proof.LinkKeepFront`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepBack
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepKeyed
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s s₀ : Wires G} {σ σ' : Mach G} {l : Link G} {x : Cut G} {c : ℕ} {common private' : Bytes}

theorem inv_close (i : Inv k g s σ) (m : s.links[c]? = some l) :
    Inv k g { s with links := s.links.set c { l with isOpen := false } } σ := by
  have h : Grows s σ { s with stored := [] ++ s.stored, links := s.links.set c { l with isOpen := false } } σ := grows_set m rfl fun _ => rfl
  have get {c' : ℕ} {l' : Link G} (u : (s.links.set c { l with isOpen := false })[c']? = some l') :
      ∃ b, s.links[c']? = some b ∧ (l' = b ∨ l' = { b with isOpen := false }) := by
    rw [List.getElem?_set] at u; split_ifs at u with v
    exacts [⟨l, v ▸ m, .inr (Option.some.inj u).symm⟩, ⟨_, u, .inl rfl⟩]
  refine ⟨i.1.grow h i.1.calm (made := fun o u => .inl (origins_set (L := { l with isOpen := false }) m rfl ▸ u))
    (places := .inr fun c₁ c₂ l₁ l₂ m₁ m₂ u => ?_) (brief := .inr (i.1.brief_set (i.1.brief l (List.mem_of_getElem? m))))
    (fell := .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun o u => origins_set (L := { l with isOpen := false }) m rfl ▸ u⟩), fun l' u => ?_⟩
  · obtain ⟨b₁, n₁, e₁⟩ := get m₁; obtain ⟨b₂, n₂, e₂⟩ := get m₂
    refine i.1.places _ _ _ _ n₁ n₂ ?_
    rcases e₁ with rfl | rfl <;> rcases e₂ with rfl | rfl <;> exact u
  · obtain ⟨c', u⟩ := List.mem_iff_getElem?.1 u; obtain ⟨b, n, e⟩ := get u
    have R := (i.2 b (List.mem_of_getElem? n)).mono i.1 h (fun _ _ _ => ⟨rfl, rfl⟩) fun _ _ => rfl
    rcases e with rfl | rfl; · exact R
    refine ⟨nofun, ?_⟩; replace R := R.2
    rcases v : b.runBelow with e | e <;> rw [v] at R <;> simp only [Sum.elim_inl, Sum.elim_inr] at R ⊢
    · exact ⟨R.1, R.2.1, nofun⟩
    · obtain ⟨a, ma, b1, b2, b3, b4, b5, b6, b7, b9, -⟩ := R
      exact ⟨a, ma, b1, by rw [← v]; exact b2, b3, b4, b5, b6, fun u => ⟨(b7 u).1, (b7 u).2.1, trivial, (b7 u).2.2.2⟩, b9, nofun⟩
theorem ok_t2 {β : Type} {f : Unit → W G β} {Q} (i : Inv k g s σ) (cs : csOf l.task l.fields common = some x.cs)
    (seat : l.party ∈ l.task.partyList ++ l.task.receiverList) (h : (l.n = 0 → l.attempts = 0 → x.bytes l.party = l.nonce) → Ok k g (f ()) s σ Q) :
    Ok k g (match x.listed l.party with
      | some y => l.entry l.last y.1 >>= fun e => need' (y.2 = e) >>= f
      | _ => f ()) s σ Q := by
  have first (n : l.n = 0) (t : l.attempts = 0) := (if_pos seat).mp (first_listed (j := l.party) ((no_tag_first n t).1 ▸ cs))
  split
  · rename_i y e
    obtain ⟨-, w, mw, -⟩ := cs_parts cs _ (listed_mem e)
    obtain ⟨f', b⟩ := y
    cases f' <;> first | (cases mw; done) | refine ok_need i fun u => h fun n t => ?_
    all_goals obtain ⟨b', e', -⟩ := first n t; cases e.symm.trans e'
    simp only [Cut.bytes, e, Option.elim]; exact u
  · rename_i e; exact h fun n t => (first n t).elim fun _ u => (e _ u.1).elim
theorem ok_spoiled (i : Inv k g s σ) : Ok k g (l.spoiled x) s σ fun bad s' σ' =>
    s' = s ∧ Still k g s σ σ' ∧ σ'.1 = σ.1 ∧ Checked σ l x bad := by
  refine ok_map (ok_mono (ok_filterM (fun s' σ' => s' = s ∧ Still k g s σ σ' ∧ σ'.1 = σ.1) (fun z => Field.Tags z.1.1 →
    ∀ c, pairOf (sh σ) l z.1.2 = some (.inl c) → c ∉ (sh σ).shownPairs.map (·.1) → (c, encode (l.tagged (nameOf' z.1.1) z.1.2 l.party
      (if z.1.1 matches .batched .. then z.2.take (z.2.length - 32) else x.bytes z.1.2))) ∈ (sh σ).tagged) x.ps ?_ ⟨rfl, .refl i, rfl⟩)
    fun out _ _ _ r => ⟨r.1.1, r.1.2.1, r.1.2.2, ?_⟩)
  swap
  · rintro ⟨⟨f, j⟩, y⟩ m t n
    have := r.2 _ m (fun u => n (List.mem_toFinset.2 (List.mem_map.2 ⟨_, u, rfl⟩))) t
    cases f <;> exact this
  rintro ⟨⟨f, j⟩, y⟩ - s σ₁ ⟨rfl, r, e⟩
  have test (p τ) : Ok k g ((!·) <$> down (.sec (.check (l.keys j) p τ))) s σ₁ fun b s' σ' => (s' = s ∧ Still k g s σ σ' ∧ σ'.1 = σ.1) ∧
      (b = false → ∀ c, pairOf (sh σ) l j = some (.inl c) → c ∉ (sh σ).shownPairs.map (·.1) → (c, encode p) ∈ (sh σ).tagged) :=
    ok_map (ok_mono (ok_idle r.inv trivial) fun b _ _ _ u => ⟨⟨u.1, r.trans u.2.1, u.2.2.1.trans e⟩, fun v c w => by
      have := u.2.2.2.2.1.2 (by simpa using v) c; rw [e] at this; exact this (getD_of w)⟩)
  cases f with
  | echo name => exact ok_mono (test _ _) fun _ _ _ _ u => ⟨u.1, fun v _ => u.2 v⟩
  | batched name => exact ok_mono (test _ _) fun _ _ _ _ u => ⟨u.1, fun v _ => u.2 v⟩
  | _ => exact ok_pure fun _ => ⟨⟨rfl, r, e⟩, fun _ => nofun⟩
theorem common_nonces {a} (j : Party G) : (l.common x s₀ a common).nonces j =
    if l.n = 1 then nonceOf x s₀ j else .inr (integer (x.bytes j)) := by
  simp only [Link.common, nonceOf]; split_ifs
  · cases x.peerLink s₀ j <;> rfl
  · rfl
theorem names_first (ok : k.Ok) (F : Firm k g s σ) (os : origins s₀ = origins s) (t : l.task.Ok) (n : l.n = 1) {a}
    (cs : csOf l.task (l.task.rounds.getD 0 []) common = some x.cs) (j : Party G) : let r := l.common x s₀ a common
    if j ∈ l.task.partyList ++ l.task.receiverList then Names s (plus σ l r) j (x.bytes j) (r.nonces j) else r.nonces j = .inr 0 := by
  intro r
  have e := common_nonces (l := l) (x := x) (s₀ := s₀) (common := common) (a := a) j
  have ls := first_listed (j := j) cs
  rw [if_pos n, nonceOf] at e
  rcases u : x.peerLink s₀ j with _ | b <;> rw [u] at e
  · split_ifs at ls ⊢ with m
    · refine .inr ⟨e, List.mem_append_left _ ?_, fun o mo w v => ?_⟩
      · rw [if_pos n, List.take_of_length_le ((List.length_filterMap_le ..).trans (all_length ok.1 t))]
        exact List.mem_filterMap.2 ⟨j, m, by rw [e]; rfl⟩
      · obtain ⟨b, mb, rfl⟩ := List.mem_map.1 (os ▸ mo)
        simpa [show b.party = j from w, show b.nonce = x.bytes j from v] using List.find?_eq_none.1 u b mb
    · rw [e, Cut.bytes, ls]; rfl
  · obtain ⟨m1, m2, m3, -⟩ := mate_origin F os u
    split_ifs at ls ⊢
    · exact .inl ⟨_, m1, m2, m3, e⟩
    · have := (F.made _ m1).1.nonce.1; rw [show (stat (back b)).nonce = x.bytes j from m3, Cut.bytes, ls] at this; cases this
theorem first_open (i : Inv k g s σ) (m : l ∈ s.links) (o : l.isOpen) (n : l.n = 0) :
    l.runBelow = .inl l.first ∧ l.attempts = 0 ∧ l.start = 0 ∧ Inherits s l ∧ ¬ Replied s l.first ∧ stat l ∈ origins s := by
  have R := (i.2 l m).2
  rcases e : l.runBelow with e' | e' <;> rw [e] at R
  · obtain ⟨a, -, W, -, b, -⟩ := R.2.2 o
    exact ⟨congrArg _ R.1, W.2.2.2.1, W.2.2.2.2.1, (b n).1, fun u => by simpa [o] using u l m rfl n, mem_origins m R.2.1.2⟩
  · obtain ⟨a, -, -, -, d, -⟩ := R; have := d.2.1; omega
variable (k g) in
structure Reading (s₀ s : Wires G) (σ : Mach G) (c : ℕ) (l : Link G) (x : Cut G) (common private' : Bytes) : Prop where
  (before : Inv k g s₀ σ) (mem : s₀.links[c]? = some l) (open' : l.isOpen) (grows : Grows s₀ σ s σ) (inv : Inv k g s σ)
  (origins : origins s₀ = origins s) (slot : s.links[c]? = some { l with isOpen := false }) (cut : l.cut common private' = some x)
theorem ok_keys (fa : Facts) (ok : k.Ok) (B : Reading k g s₀ s σ c l x common private') (r : Still k g s σ σ') (e : sh σ' = sh σ) {rid dg} :
    let l₁ : Link G := { l with sid := rid, n := l.n + 1, digest := dg }
    Ok k g (if l₁.n = 1 then l₁.keyed k x s₀ else pure l₁) s σ' fun l₂ s' σ'' => s' = s ∧ Still k g s σ' σ'' ∧
      l₂ = { l₁ with keys := l₂.keys, runs := l₂.runs, apart := l₂.apart } ∧
      (l.n ≠ 0 → sh σ'' = sh σ' ∧ l₂.keys = l.keys ∧ l₂.runs = l.runs ∧ l₂.apart = l.apart) ∧
      (l.n = 0 → Inherits s l₂ ∧ (∀ r : Broadcast G, (∀ j, r.nonces j = nonceOf x s₀ j) → Keys s σ'' l₂ r) ∧
        (∀ j ∈ others l₂, j ∈ fl σ'' → KeysLost s σ'' l₂ j) ∧ ∀ j ∈ l₂.apart, j ∈ fl σ'' ∨ l.task matches .keygen _) := by
  intro l₁
  have ml := List.mem_of_getElem? B.mem
  obtain ⟨cs, ps, pl⟩ := cut_parts B.cut
  split_ifs with n1
  swap; · exact ok_pure fun _ => ⟨rfl, .refl r.inv, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun n => absurd (congrArg (· + 1) n) n1⟩
  have n : l.n = 0 := Nat.succ.inj n1
  obtain ⟨z1, z2, -, z4, z5, mo⟩ := first_open B.before ml B.open' n; have fe := (no_tag_first n z2).1
  refine ok_mono (ok_keyed (l := l₁) fa ok r.inv (B.origins ▸ mo) (z4.mono B.grows) (fun b mb f nb => ?_) (fun j mj a u v => ?_) ?_
    (fun z mz => ?_) B.origins (r.fl ▸ ((B.before.2 l ml).1 B.open').2.2) (B.before.1.fell.wire.trans r.fl.symm)) fun _ _ _ _ u => ⟨u.1, u.2.1, u.2.2.1, fun v => absurd n v, fun _ => u.2.2.2⟩
  · obtain ⟨c', m'⟩ := List.mem_iff_getElem?.1 mb
    have R := (B.inv.2 b mb).2
    rcases u : b.runBelow with e' | e' <;> rw [u] at R
    · obtain rfl := B.inv.1.places c' c _ _ m' B.slot (by rw [u, R.1, f]; exact z1.symm)
      rw [Option.some.inj (m'.symm.trans B.slot)]
    · obtain ⟨a, -, -, -, d, -⟩ := R; have := d.2.1; omega
  · rw [e] at u v
    obtain ⟨e, me, rfl⟩ := List.mem_map.1 v
    obtain ⟨o', mo', j', mj', w, rep, -⟩ := B.before.1.edges.2 e me
    have := (B.before.1.made _ mo).2 o' mo'; split_ifs at this with f
    exacts [z5 (show Replied s₀ (stat l).first from f ▸ rep), this.2.2 j mj j' mj' (B.before.1.kems _ _ _ u w).1]
  · have := congrArg (List.map (·.2)) ps
    simp only [List.map_map, fe, List.map_flatMap, Function.comp_def, List.map_id'] at this
    exact this
  · have mf : z.1.1 ∈ l.task.rounds.getD 0 [] ∧ z.1.2 ∈ z.1.1.sources l.task l.party := by
      obtain ⟨f, mf, u⟩ := List.mem_flatMap.1 (ps ▸ List.mem_map_of_mem mz : z.1 ∈ _)
      obtain ⟨_, v, e⟩ := List.mem_map.1 u; rw [← e]; exact ⟨fe ▸ mf, v⟩
    rw [pl z mz]; revert mf; generalize z.1.1 = f; generalize l.task = t
    rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> simp only [Task.rounds, List.cons_append, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] <;>
      rintro ⟨rfl | rfl | rfl, u⟩ <;> first | rfl | simp [Field.sources, Field.targets] at u
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
