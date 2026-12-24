import GyreHelped.Links.Proof.Hide.GuessInv
/-! # Each call of the service keeps the invariant -/
noncomputable section
namespace GyreHelped.Links.Hide
open Classical Function Common Common.Channels Net
variable [Slots] {N : Net} {κ : Capsule Key} {z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n)} {u u' : Marks N κ} {b : Book N κ} {l : List (N.R × N.P × Key)}

theorem link_some {r : Fin Slots.n} {f} {a p : N.P} (ha : a ∈ N.honest) (hp : p ∈ N.honest) (ne : a ≠ p) :
    N.link r f a p = some ⟨(r, f, a, p), ha, hp, ne⟩ := dif_pos ⟨ha, hp, ne⟩
theorem link_corrupt {r : Fin Slots.n} {f} {a p : N.P} (hp : p ∉ N.honest) : N.link r f a p = none := dif_neg fun h => hp h.2.1
theorem link_eq {r : Fin Slots.n} {f} {a p : N.P} {x} (h : N.link r f a p = some x) : x.1 = (r, f, a, p) := by
  unfold Net.link at h; split at h
  · cases h; rfl
  · cases h
theorem shared_comm (r : N.R) (f) (a b : N.P) : shared r f a b = shared r f b a := by simp [shared, min_comm, max_comm]
theorem note_keys {a : Read N κ} (h : ∀ e m t g, a ≠ .gk e m t g) : (note u (.inl a)).1 = u.1 := by
  cases a <;> first | rfl | exact (h _ _ _ _ rfl).elim
theorem wp_enclose {Q} (x : Option (N.Link Slots.n)) (e : κ.EK) (h : ∀ c : κ.CT × Key, (∀ y ∈ x, c.1 = ct z y) → Q c u) : Wp Q (enclose z x e) u := by
  cases x with
  | none => exact fun c => h c fun _ e => by cases e
  | some x => exact h _ fun _ e => by cases e; rfl

/-- The read that forms the key of `a` with `p`. -/
def keyRead (z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n)) (f : Bool) (r : N.R) (σ : Fin Slots.n) (a p : N.P)
    (x : Option (N.Link Slots.n)) (mine : Key) (c : κ.CT) : Read N κ :=
  if p ∈ N.honest then .gk (r, f, a, p) (x.elim (.val mine) (secSym z)) (openSym z (N.pair σ f a) c) (handle z f r σ a p x c)
  else if (Kem.owner N.host (ct z) (N.pair σ f a) c).isSome then
    .key (r, f, a, p) (x.elim (.val mine) (secSym z)) (openSym z (N.pair σ f a) c)
  else .pub (ordered f r a p mine (κ.decaps (z.keys (N.pair σ f a)).2 c)) false
theorem wp_keyWith {Q f r σ a p x mine c} (h : ∀ k, Q k (note u (.inl (keyRead z f r σ a p x mine c)))) :
    Wp Q (keyWith z f r σ a p x mine c) u := by
  unfold keyWith; unfold keyRead at h
  dsimp only
  split_ifs at h ⊢
  · exact fun _ => h _
  · exact h
  · exact h
theorem keyRead_facts {τ f r σ} {a p : N.P} {x mine c used} (hσ : τ r = some σ) (ha : a ∈ N.honest) (ne : a ≠ p)
    (hx : x = N.link σ f a p) (hd : Hd N) : Good z τ used l (keyRead z f r σ a p x mine c, hd) ∧ (keyRead z f r σ a p x mine c).endOf = some (.inl ((r, f, a, p), false)) ∧
      (keyRead z f r σ a p x mine c).asked = false ∧ (∀ e m t g, keyRead z f r σ a p x mine c = .gk e m t g → e = (r, f, a, p)) ∧
      ∀ u : Marks N κ, (p ∈ N.honest → (note u (.inl (keyRead z f r σ a p x mine c))).1 (r, f, a, p) = some (handle z f r σ a p x c)) ∧
        ∀ e ≠ (r, f, a, p), (note u (.inl (keyRead z f r σ a p x mine c))).1 e = u.1 e := by
  unfold keyRead
  by_cases hp : p ∈ N.honest
  · rw [if_pos hp, hx, link_some ha hp ne]
    refine ⟨⟨σ, hσ, _, c, link_some ha hp ne, rfl, rfl, rfl⟩, rfl, rfl, fun _ _ _ _ e => (by cases e; rfl), fun u => ⟨fun _ => ?_, fun e he => ?_⟩⟩
    · simp [note]
    · simp [note, he]
  rw [if_neg hp, hx, link_corrupt hp]
  split
  · next h =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
    exact ⟨⟨ha, hp, ⟨_, rfl⟩, y, by simp [openSym, hy]⟩, rfl, rfl, fun _ _ _ _ e => (by cases e), fun u => ⟨fun e => (hp e).elim, fun _ _ => rfl⟩⟩
  · refine ⟨.inr ?_, ?_, rfl, fun _ _ _ _ e => (by cases e), fun u => ⟨fun e => (hp e).elim, fun _ _ => rfl⟩⟩
    · rcases le_total a p with h | h <;> simp [Foreign, h, hp]
    · rcases le_total a p with h | h <;> simp [Read.endOf, h, hp, ha]
theorem linkKey_out {r σ} {a p : N.P} {n c} (ha : a ∈ N.honest) (hp : p ∈ N.honest) (ne : a ≠ p)
    (h1 : n.map (·.1) = lct z σ false a p) (h2 : n.map (·.2) = some c) :
    linkKey z r σ a p n = handle z false r σ a p (N.link σ false a p) c := by
  unfold linkKey handle
  rw [if_pos h1, h2, link_some ha hp ne]
  exact if_congr ⟨fun e => ⟨rfl, e.symm⟩, fun e => e.2.symm⟩ rfl rfl
theorem linkKey_in {r σ} {a p : N.P} {n : Option (κ.CT × κ.CT)} {c} (ha : a ∈ N.honest) (hp : p ∈ N.honest) (ne : a ≠ p)
    (h1 : n.map (·.1) = lct z σ false a p) (h2 : n.map (·.2) = some c) :
    linkKey z r σ p a (n.map .swap) = handle z false r σ a p (N.link σ false a p) c := by
  have e1 : (n.map Prod.swap).map (·.1) = some c := by rw [← h2]; cases n <;> rfl
  have e2 : (n.map Prod.swap).map (·.2) = lct z σ false a p := by rw [← h1]; cases n <;> rfl
  unfold linkKey handle
  rw [e1, e2, if_pos rfl, link_some ha hp ne, shared_comm]
  exact if_congr ⟨fun e => ⟨rfl, e.symm⟩, fun e => e.2.symm⟩ rfl rfl
theorem key_linked {r me p x k} (h : b.ends.key r me p x = some k) : ∃ l' k', b.ends r me = .linked l' k' := by
  unfold Ends.key at h; split at h
  · exact ⟨_, _, ‹_›⟩
  · cases h
theorem keySym_eval (h : Inv z (b, l) u) {r me p l' k'} (he : b.ends r me = .linked l' k') (hp : p ∈ N.honest) (x) :
    me ∈ N.honest ∧ ∀ ρ k, (keySym r me p x).eval ρ (u.1.keys k) = pairVal ρ k r (!N.lasting x) me p ∧
      (keySym r me p x).eval ρ (u.1.keys k) = pairVal ρ k r (!N.lasting x) p me := by
  have := h.ends r me
  rw [show (b, l).1.ends r me = _ from he] at this
  refine ⟨this.1, fun ρ k => ?_⟩
  unfold keySym pairVal
  by_cases e : p = me
  · subst e; simp [Sym.eval]
  · simp [e, Ne.symm e, Sym.eval, Hd.keys, this.2 p hp e, shared_comm r _ p me]
/-- What each call keeps. -/
abbrev Post (z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n)) (u : Marks N κ) (x : Ask N κ) (y : x.Reply × SBook N κ) (u' : Marks N κ) : Prop :=
  Inv z y.2 u' ∧ asks u' ≤ asks u + x.guesses.toNat
theorem one {a : Read N κ} {s' : SBook N κ} (h : Inv z (b, l) u) (he : s'.1.ends = b.ends) (hm : ∀ w ∈ s'.1.made, w ∈ b.made ∨ MadeOk z (SBook.τ (b, l)) w)
    (hc : s'.1.nonces = s'.2.length) (hu : ∀ x ∈ b.used, x ∈ s'.1.used)
    (hl : s'.2 = l) (hg : Good z (SBook.τ (b, l)) s'.1.used s'.2 (a, u.1))
    (hk : a.endOf = none) (hs : s'.τ = SBook.τ (b, l) := by rfl) : Inv z s' (note u (.inl a)) ∧ asks (note u (.inl a)) = asks u + a.asked.toNat := by
  have e2 : (note u (.inl a)).2 = (a, u.1) :: u.2 := by cases a <;> rfl
  refine ⟨h.quiet he hm hc hu hl (fun x hx => ?_) (note_keys fun _ _ _ _ e => by subst e; cases hk) hs, ?_⟩
  · rw [e2] at hx; rcases List.mem_cons.1 hx with rfl | hx; exacts [.inr ⟨hg, hk⟩, .inl hx]
  · rw [asks, e2, List.countP_cons]; cases a.asked <;> simp [asks]
theorem inv_raw (h : Inv z (b, l) u) (x) : Wp (Post z u (.raw x)) (sym z true (.raw x) (b, l)) u := fun _ => by
  have := one (a := .pub x true) (s' := (b, l)) h rfl (fun _ m => .inl m) h.count (fun _ m => m) rfl (.inl rfl)
    (by cases x <;> rfl)
  exact ⟨this.1, this.2.le⟩
theorem inv_use (h : Inv z (b, l) u) (r me p out y) :
    Wp (Post z u (.use r me p out y)) (sym z true (.use r me p out y) (b, l)) u := by
  simp only [sym]
  cases e : b.ends.key r me p (.inl y) with
  | none => exact ⟨h, le_self_add⟩
  | some k =>
    obtain ⟨l', k', he⟩ := key_linked e
    simp only [Option.elim]
    split_ifs with hp ho ho
    · have g := keySym_eval h he hp (.inl y)
      exact fun _ => And.imp id le_of_eq (one h rfl (fun _ m => .inl m) h.count (fun _ m => .tail _ m) rfl
        ⟨g.1, hp, .head _, fun ρ k => (g.2 ρ k).1⟩ rfl)
    · have g := keySym_eval h he hp (.inl y)
      exact fun _ => And.imp id le_of_eq (one h rfl (fun _ m => .inl m) h.count (fun _ m => .tail _ m) rfl
        ⟨hp, g.1, .head _, fun ρ k => (g.2 ρ k).2⟩ rfl)
    · exact fun _ => And.imp id le_of_eq (one (s' := (b, l)) h rfl (fun _ m => .inl m) h.count (fun _ m => m) rfl
        (.inr (.inr hp)) rfl)
    · exact fun _ => And.imp id le_of_eq (one (s' := (b, l)) h rfl (fun _ m => .inl m) h.count (fun _ m => m) rfl
        (.inr (.inl hp)) rfl)
theorem inv_tag (h : Inv z (b, l) u) (r me p t) : Wp (Post z u (.tag r me p t)) (sym z true (.tag r me p t) (b, l)) u := by
  simp only [sym]
  cases e : b.ends.key r me p (.inr t) with
  | none => exact ⟨h, le_self_add⟩
  | some k =>
    obtain ⟨l', k', he⟩ := key_linked e
    simp only [Option.elim]
    split_ifs with hp
    · have g := keySym_eval h he hp (.inr t)
      exact fun _ => And.imp id le_of_eq (one h rfl (fun _ m => (List.mem_cons.1 m).elim (fun c => .inr (c ▸ trivial)) .inl) h.count
        (fun _ m => .tail _ m) rfl ⟨g.1, hp, .head _, fun ρ k => (g.2 ρ k).1⟩ rfl)
    · exact fun _ => And.imp id le_of_eq (one (s' := (b, l)) h rfl (fun _ m => .inl m) h.count (fun _ m => m) rfl
        (.inr (.inr hp)) rfl)
theorem inv_nonce (h : Inv z (b, l) u) (r me w) : Wp (Post z u (.nonce r me w)) (sym z true (.nonce r me w) (b, l)) u := by
  simp only [sym]
  split_ifs
  swap; · exact ⟨h, le_self_add⟩
  have c : b.nonces = l.length := h.count
  refine fun seed _ => ⟨⟨h.ends, h.made, by simp [c], fun x m => ?_, fun x m e e1 => ?_, fun x m y m' e e1 e2 => ?_⟩,
    by simp [asks, note, Read.asked]⟩
  · rcases List.mem_cons.1 m with rfl | m
    · exact ⟨r, rfl, by simp [c]⟩
    · refine (h.good x m).mono (fun _ m => m) fun n x m => ?_
      rw [List.reverse_cons, List.getElem?_append_left (List.getElem?_eq_some_iff.1 m).1, m]
  · rcases List.mem_cons.1 m with rfl | m
    · cases e1; simp [Spent, c]
    · have := h.past x m e e1
      cases e
      · exact this
      · exact Nat.lt_succ_of_lt this
  · rcases List.mem_cons.1 m with rfl | m <;> rcases List.mem_cons.1 m' with rfl | m'
    · rfl
    · cases e1; exact absurd (h.past y m' _ e2) (by simp [Spent, c])
    · cases e2; exact absurd (h.past x m _ e1) (by simp [Spent, c])
    · exact h.uniq x m y m' e e1 e2
theorem ext_tested {G : Read N κ → Hd N → Prop} {E} {u₀ : Marks N κ} {made : Prop} {a : Read N κ} {ha} (h : Ext G E u₀ u) (hg : G a u.1)
    (hq : a.asked = false) (hk : ∀ e m t g, a ≠ .gk e m t g) {Q} (hQ : ∀ v u', Ext G E u₀ u' → Q v u') : Wp Q (tested true made a ha) u := by
  unfold tested
  split
  · exact fun _ => hQ _ _ (h.rd hg hq fun _ _ _ _ e => (hk _ _ _ _ e).elim)
  · exact fun _ => hQ _ _ (h.skip hg hq)
theorem inv_test (h : Inv z (b, l) u) (r me S t τ) :
    Wp (Post z u (.test r me S t τ)) (sym z true (.test r me S t τ) (b, l)) u := by
  simp only [sym]
  split_ifs with hl
  swap; · exact ⟨h, le_self_add⟩
  let used := (S ∩ N.honest).toList.map (fun p => (r, p, me, (.inr (t p) : N.Y ⊕ N.Z))) ++ b.used
  refine (Wp.eachOf (I := Ext (fun x hd => Good z (SBook.τ (b, l)) used l (x, hd) ∧ x.endOf = none) (fun _ => False) u) (P := fun _ _ _ => True)
    (fun p v hv => ?_) .refl).bind fun τs v ⟨hv, _⟩ => ?_
  · have hk : v.1 = u.1 := funext fun e => hv.keys e id
    by_cases hS : p ∈ S
    swap; · rw [if_neg hS]; exact ⟨hv, trivial, fun _ _ _ _ => trivial⟩
    rw [if_pos hS]
    cases e : b.ends.key r me p (.inr (t p)) with
    | none => exact ⟨hv, trivial, fun _ _ _ _ => trivial⟩
    | some k =>
      obtain ⟨l', k', he⟩ := key_linked e
      simp only [Option.elim]
      split_ifs with hp
      · have g := keySym_eval h he hp (.inr (t p))
        refine ext_tested hv ?_ rfl (fun _ _ _ _ e => by cases e) fun _ _ e => ⟨e, trivial, fun _ _ _ _ => trivial⟩
        exact ⟨⟨hp, g.1, List.mem_append_left _ (List.mem_map.2 ⟨p, by simp [hS, hp], rfl⟩), fun ρ k => hk ▸ (g.2 ρ k).2⟩, rfl⟩
      · exact fun _ => ⟨hv.rd ⟨.inr (.inl hp), rfl⟩ rfl fun _ _ _ _ e => (by cases e), trivial, fun _ _ _ _ => trivial⟩
  · exact ⟨h.quiet rfl (fun _ m => .inl m) h.count (fun _ m => List.mem_append_right _ m) rfl hv.log
      (funext fun e => hv.keys e id), hv.asks.le.trans le_self_add⟩
theorem past_put (b : Ends N κ) (r a e g p) : Past (b.put r a e) (r, g, a, p) = pastAt g e := by
  unfold Past; dsimp only; rw [put_here]
theorem past_at {b : Ends N κ} {r a e} (h : b r a = e) (g p) : Past b (r, g, a, p) = pastAt g e := by
  unfold Past; dsimp only; rw [h]
theorem map_snd {o : Option (κ.CT × Key)} {x c : κ.CT} (h : o.map (·.1) = some x) : (o.map (·.1, c)).map (·.2) = some c := by
  cases o with
  | none => cases h
  | some _ => rfl
theorem inv_first (hh : N.honest ⊆ N.members) (h : Inv z (b, l) u) (r a keys) :
    Wp (Post z u (.first r a keys)) (sym z true (.first r a keys) (b, l)) u := by
  simp only [sym]
  split
  swap; · exact ⟨h, le_self_add⟩
  rename_i σ he hσ
  have up : ∀ r' σ', SBook.τ (b, l) r' = some σ' → N.slot Slots.n (N.enter b.started r) r' = some σ' := fun _ _ => slot_enter r
  split_ifs with ha
  swap; · exact ⟨h, le_self_add⟩
  refine (Wp.peers (I := (· = u)) (P := fun p c _ => ∀ y ∈ N.link σ false a p, c.1 = ct z y)
    (fun p _ v hv => wp_enclose _ _ fun c hc => ⟨hv, hc, fun _ _ _ h => h⟩) rfl).bind fun sent v ⟨hv, hs⟩ => ?_
  subst hv
  have old : ∀ e, Past b.ends e → Past (b.ends.put r a (.first sent)) e := fun ⟨r', g, a', p⟩ c => by
    by_cases d : r' = r ∧ a' = a
    · obtain ⟨rfl, rfl⟩ := d; rw [past_at he] at c; exact c.elim
    · unfold Past at c ⊢; rwa [put_other _ _ d]
  refine ⟨⟨fun r' a' => ?_, fun w m => (h.made w m).later up, h.count, fun x m => (h.good x m).later up, fun x m e c => by
    have := h.past x m e c; cases e; exacts [old _ this, this], h.uniq⟩, le_self_add⟩
  by_cases d : r' = r ∧ a' = a
  swap; · dsimp only; rw [put_other _ _ d]; exact (h.ends r' a').later up
  obtain ⟨rfl, rfl⟩ := d
  dsimp only; rw [put_here]
  refine ⟨ha, σ, hσ, fun p hp ne => ?_⟩
  · obtain ⟨c, e, hc⟩ := (hs p).1 (Finset.mem_erase.2 ⟨ne, hh hp⟩)
    rw [e, lct, link_some ha hp ne.symm]
    exact congrArg some (hc _ (link_some ha hp ne.symm))
theorem inv_second (hh : N.honest ⊆ N.members) (h : Inv z (b, l) u) (r a fresh cts) :
    Wp (Post z u (.second r a fresh cts)) (sym z true (.second r a fresh cts) (b, l)) u := by
  simp only [sym]
  split
  swap; · exact ⟨h, le_self_add⟩
  rename_i sent σ he hσ
  have ok := h.ends r a
  rw [show (b, l).1.ends r a = _ from he] at ok
  obtain ⟨ha, σ', hσ', hs⟩ := ok
  cases hσ.symm.trans hσ'
  let kr (p : N.P) := keyRead z false r σ a p (N.link σ false a p) (((sent p).map (·.2)).getD 0) (cts p)
  let kc (p : N.P) (t : Bool) : Read N κ ⊕ Option (κ.CT × κ.CT) := if t then .inr ((sent p).map (·.1, cts p)) else (kr p).core
  refine (Wp.peers (I := Ext (fun x hd => Good z (SBook.τ (b, l)) b.used l (x, hd) ∧
      (x.endOf = none ∨ ∃ p t, x.core = kc p t ∧ x.endOf = some (.inl ((r, false, a, p), t))))
      (fun e => e.1 = r ∧ e.2.2.1 = a) u)
    (P := fun p (y : Key × (κ.CT × Key) × Key) v => (p ∈ N.honest → v.1 (r, false, a, p) = some (handle z false r σ a p (N.link σ false a p) (cts p))) ∧
      ∀ x ∈ freshLink z σ a p (fresh p), y.2.1.1 = ct z x) (fun p hp v hv => ?_) .refl).bind fun y v ⟨hv, hy⟩ => ?_
  · have ne : a ≠ p := (Finset.mem_erase.1 hp).1.symm
    obtain ⟨f1, f2, f3, f4, f5⟩ := keyRead_facts (z := z) (l := l) (used := b.used) (mine := ((sent p).map (·.2)).getD 0) (c := cts p)
      (τ := SBook.τ (b, l)) hσ ha ne (rfl : N.link σ false a p = _) v.1
    have hv' := hv.rd (a := kr p) ⟨f1, .inr ⟨p, false, rfl, f2⟩⟩ f3 fun _ _ _ _ e => by rw [f4 _ _ _ _ e]; exact ⟨rfl, rfl⟩
    have keep : ∀ j ≠ p, (note v (.inl (kr p))).1 (r, false, a, j) = v.1 (r, false, a, j) := fun j hj =>
      (f5 v).2 _ fun e => hj (by cases e; rfl)
    refine Wp.bind_iff.2 (wp_keyWith fun k => Wp.bind_iff.2 (wp_enclose _ _ fun c hc => ?_))
    split_ifs with hp'
    · have e1 := hs p hp' ne.symm
      refine fun τ => ⟨hv'.rd ⟨⟨ha, hp', ne, σ, hσ, fun ρ k => ?_, .inl ⟨rfl, by rw [← e1]; cases sent p <;> rfl⟩⟩,
        .inr ⟨p, true, rfl, by simp [Read.endOf]⟩⟩ rfl fun _ _ _ _ e => (by cases e), ⟨(f5 v).1, hc⟩,
        fun j hj y e => ⟨fun m => (keep j hj).trans (e.1 m), e.2⟩⟩
      rw [linkKey_out (c := cts p) ha hp' ne (by rw [← e1]; cases sent p <;> rfl)
        (by rw [lct, link_some ha hp' ne] at e1; exact map_snd e1)]
      simp only [Sym.eval, Hd.keys]
      rw [(f5 v).1 hp']; rfl
    · exact fun τ => ⟨hv'.rd ⟨.inr (.inr hp'), .inl rfl⟩ rfl fun _ _ _ _ e => (by cases e), ⟨(f5 v).1, hc⟩,
        fun j hj y e => ⟨fun m => (keep j hj).trans (e.1 m), e.2⟩⟩
  refine ⟨h.step rfl (fun w m => ?_) rfl rfl rfl hv ⟨ha, σ, hσ, fun p hp ne => ⟨cts p, ?_, ?_, ?_⟩⟩ (fun g p c => ?_) fun p => ?_,
    hv.asks.le.trans le_self_add⟩
  · rcases List.mem_append.1 m with m | m
    swap; · exact .inl m
    obtain ⟨p, hp, e⟩ := List.mem_filterMap.1 m
    obtain ⟨w', e', rfl⟩ := Option.map_eq_some_iff.1 e
    have hp : p ∈ N.honest := by simpa using hp
    have mp : p ∈ N.members.erase a := by by_contra c; rw [(hy p).2 c] at e'; cases e'
    have ne := (Finset.mem_erase.1 mp).1
    obtain ⟨y', e2, -, hc⟩ := (hy p).1 mp
    cases e2.symm.trans e'
    refine .inr ⟨σ, hσ, by rw [← hs p hp ne]; cases sent p <;> rfl, rfl, fun c => ?_⟩
    rw [lct, link_some ha hp ne.symm]
    exact congrArg some (hc _ (by rw [freshLink, if_pos c, link_some ha hp ne.symm]; rfl)).symm
  · rw [← hs p hp ne]; dsimp only; cases sent p <;> rfl
  · have e1 := hs p hp ne
    rw [lct, link_some ha hp ne.symm] at e1; exact map_snd e1
  · obtain ⟨_, -, c, -⟩ := (hy p).1 (Finset.mem_erase.2 ⟨ne, hh hp⟩); exact c hp
  · rw [past_at he] at c; exact c.elim
  · rw [past_at he]; exact ⟨id, by rw [past_put]; rfl⟩
theorem inv_third (hh : N.honest ⊆ N.members) (h : Inv z (b, l) u) (r a cts tags) :
    Wp (Post z u (.third r a cts tags)) (sym z true (.third r a cts tags) (b, l)) u := by
  simp only [sym]
  split
  swap; · exact ⟨h, le_self_add⟩
  rename_i lasting names fresh sent σ he hσ
  have ok := h.ends r a
  rw [show (b, l).1.ends r a = _ from he] at ok
  obtain ⟨ha, σ', hσ', hs⟩ := ok
  cases hσ.symm.trans hσ'
  let kr (p : N.P) := keyRead z true r σ a p (freshLink z σ a p (fresh p)) (sent p) (cts p)
  let kc (p : N.P) (t : Bool) : Read N κ ⊕ Option (κ.CT × κ.CT) := if t then .inr ((names p).map .swap) else (kr p).core
  let G (x : Read N κ) (hd : Hd N) : Prop :=
    Good z (SBook.τ (b, l)) b.used l (x, hd) ∧ (x.endOf = none ∨ ∃ p t, x.core = kc p t ∧ x.endOf = some (.inl ((r, true, a, p), t)))
  refine (Wp.peers (I := Ext G (fun _ => False) u)
    (P := fun p (y : Prop) _ => p ∈ N.honest → y → .link r p a ((names p).map .swap) (fresh p) (z.keys (some σ, a)).1 (cts p) ∈ b.made)
    (fun p hp v hv => ?_) .refl).bind fun y v ⟨hv, hy⟩ => ?_
  · have ne : a ≠ p := (Finset.mem_erase.1 hp).1.symm
    have hk : v.1 = u.1 := funext fun e => hv.keys e id
    split_ifs with hp'
    · obtain ⟨c, e1, e2, e3⟩ := hs p hp' ne.symm
      refine Wp.map_iff.2 (ext_tested hv ?_ rfl (fun _ _ _ _ e => by cases e)
        fun _ _ e => ⟨e, fun _ m => m.1.resolve_right (by simp), fun _ _ _ m => m⟩)
      refine ⟨⟨hp', ha, ne.symm, σ, hσ, fun ρ k => ?_, .inr ⟨rfl, by rw [← e1]; cases names p <;> rfl⟩⟩,
        .inr ⟨p, true, rfl, by simp [Read.endOf, ne]⟩⟩
      rw [linkKey_in ha hp' ne e1 e2, hk]
      simp only [Sym.eval, Hd.keys, e3]; rfl
    · exact fun τ => ⟨hv.rd ⟨.inr (.inl hp'), .inl rfl⟩ rfl fun _ _ _ _ e => (by cases e), fun m => (hp' m).elim, fun _ _ _ m => m⟩
  have hv' : Ext G (fun e => e.1 = r ∧ e.2.1 = true ∧ e.2.2.1 = a) u v :=
    ⟨hv.log, fun e _ => hv.keys e id, hv.asks⟩
  have widen {w : Marks N κ} (hw : Ext G (fun e => e.1 = r ∧ e.2.1 = true ∧ e.2.2.1 = a) u w) :
      Ext G (fun e => e.1 = r ∧ e.2.2.1 = a) u w := ⟨hw.log, fun e c => hw.keys e fun d => c ⟨d.1, d.2.2⟩, hw.asks⟩
  split_ifs with pass
  swap
  · refine ⟨h.step (f := true) (kr := kc) rfl (fun _ m => .inl m) rfl rfl rfl (widen hv') trivial (fun g p _ => by rw [past_put]; trivial)
      fun p => ?_, hv.asks.le.trans le_self_add⟩
    rw [past_at he]; exact ⟨fun c => (by cases c), by rw [past_put]; trivial⟩
  have facts (p) (hp : p ∈ N.honest) (ne : p ≠ a) : freshLink z σ a p (fresh p) = N.link σ true a p ∧
      handle z true r σ a p (N.link σ true a p) (cts p) = shared r true a p ∧ u.1 (r, false, a, p) = some (shared r false a p) := by
    obtain ⟨w, e, hw⟩ := (hy p).1 (Finset.mem_erase.2 ⟨ne, hh hp⟩)
    obtain ⟨σ', hσ', m1, m2, m3⟩ := h.made _ (hw hp (pass p w e))
    cases hσ.symm.trans hσ'
    obtain ⟨c, e1, e2, e3⟩ := hs p hp ne
    refine ⟨by rw [freshLink, if_pos m2], ?_, ?_⟩
    · rw [handle, if_pos ⟨by rw [link_some ha hp ne.symm]; rfl, m3 rfl⟩]
    · have : (N.link σ false p a).map (ct z) = some c := by
        rw [← e2]; refine Eq.trans m1.symm ?_; cases names p <;> rfl
      rw [e3, handle, if_pos ⟨by rw [link_some ha hp ne.symm]; rfl, this⟩]
  refine (Wp.peers (I := Ext G (fun e => e.1 = r ∧ e.2.1 = true ∧ e.2.2.1 = a) u)
    (P := fun p (_ : Key) w => p ∈ N.honest → w.1 (r, true, a, p) = some (shared r true a p)) (fun p hp w hw => ?_) hv').bind
    fun run w ⟨hw, hr⟩ => ?_
  · have ne : a ≠ p := (Finset.mem_erase.1 hp).1.symm
    have hx : freshLink z σ a p (fresh p) = N.link σ true a p := by
      by_cases hp' : p ∈ N.honest
      · exact (facts p hp' ne.symm).1
      · rw [freshLink, link_corrupt hp', ite_self]
    obtain ⟨f1, f2, f3, f4, f5⟩ := keyRead_facts (z := z) (l := l) (used := b.used) (mine := sent p) (c := cts p)
      (τ := SBook.τ (b, l)) hσ ha ne hx w.1
    refine wp_keyWith fun k => ⟨hw.rd (a := kr p) ⟨f1, .inr ⟨p, false, rfl, f2⟩⟩ f3 fun _ _ _ _ e => by rw [f4 _ _ _ _ e]; exact ⟨rfl, rfl, rfl⟩,
      fun m => ?_, fun j hj _ e m => ((f5 w).2 _ fun e => hj (by cases e; rfl)).trans (e m)⟩
    rw [(f5 w).1 m, hx, (facts p m ne.symm).2.1]
  refine ⟨h.step (f := true) (kr := kc) rfl (fun _ m => .inl m) rfl rfl rfl (widen hw) ⟨ha, fun p hp ne f => ?_⟩
    (fun g p _ => by rw [past_put]; trivial) fun p => ?_, hw.asks.le.trans le_self_add⟩
  · cases f
    · rw [hw.keys _ (by simp)]; exact (facts p hp ne).2.2
    · obtain ⟨_, -, c⟩ := (hr p).1 (Finset.mem_erase.2 ⟨ne, hh hp⟩); exact c hp
  · rw [past_at he]; exact ⟨fun c => (by cases c), by rw [past_put]; trivial⟩
theorem step (hh : N.honest ⊆ N.members) {s : SBook N κ} (h : Inv z s u) (x : Ask N κ) : Wp (Post z u x) (sym z true x s) u := by
  obtain ⟨b, l⟩ := s
  cases x
  exacts [inv_first hh h .., inv_second hh h .., inv_third hh h .., inv_raw h _, inv_use h .., inv_tag h .., inv_test h ..,
    inv_nonce h ..]
/-- The states that the run reaches. -/
theorem reached (hh : N.honest ⊆ N.members) (B : N.Client κ) {Q : ℕ} (hQ : ∀ e, (B e).Calls Ask.guesses Q) :
    ∀ r ∈ (run₃ z true B).support, Inv z r.2.1 r.2.2.1 ∧ asks r.2.2.1 ≤ Q := by
  intro r hr
  obtain ⟨m, h1, h2⟩ := lawWith_inv_calls (Inv := fun m (s : State₃ N κ) => Inv z s.1 s.2.1 ∧ asks s.2.1 + m ≤ Q)
    (fun x s m hm i y hy => by
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      obtain ⟨e1, e2⟩ := (step hh i.1 x).holds s.2.2 w hw
      exact ⟨e1, by have := i.2; dsimp only at *; omega⟩) (hQ _).law
    (s := start₃) ⟨⟨fun _ _ => trivial, fun _ m => (by cases m), rfl, fun _ m => (by cases m), fun _ m => (by cases m),
      fun _ m => (by cases m)⟩, by simp [asks, start₃]⟩ r hr
  exact ⟨h1, by omega⟩
end GyreHelped.Links.Hide
