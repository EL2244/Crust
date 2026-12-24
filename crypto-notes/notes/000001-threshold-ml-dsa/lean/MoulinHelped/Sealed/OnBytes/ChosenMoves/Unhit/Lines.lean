import MoulinHelped.Sealed.OnBytes.ChosenMoves.Unhit.Desk
/-! # The desk of a machine -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.NoHit
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.NoHit (aged)
variable {G : Setup} {α β : Type} (K : MoulinHelped.Kem) (pk : Party G → Bytes) (i : Party G) (ks : (Party G → Dig) × Dig)

/-- The processes of a desk come from different draws of the list dr, the numbers ag of past steps lie below the age of their process, each past session mk has its process, and at most n processes run key runs. -/
structure Lined (L : Notes G) (d : Desk G) (ag : Dig → List ℕ) (dr : List Source) (mk : Task G → Dig → Prop) (n : ℕ) : Prop where
  drew : ∀ p, ∀ a ∈ d.procs p, Drew K pk i ks L a ∧ a.proc.source ∈ dr
  apart : ∀ p p', ∀ a ∈ d.procs p, ∀ a' ∈ d.procs p', a.proc.source = a'.proc.source → p = p'
  below : ∀ rid, ∀ n ∈ ag rid, ∃ p, ∃ a ∈ d.procs p, a.proc.depth ≠ 0 ∧ a.proc.rid = rid ∧ n < a.proc.age
  line : ∀ rid, (ag rid).Nodup
  ran : ∀ t rid, mk t rid → ∃ p, ∃ a ∈ d.procs p, a.proc.depth ≠ 0 ∧ a.proc.t = t ∧ a.proc.rid = rid
  keyed : ∃ l : List ℕ, l.length ≤ n ∧ ∀ p, ∀ a ∈ d.procs p, (∀ S key K, a.proc.t ≠ .batch S key K) → p ∈ l
/-- The sessions after a step that says y. -/
def marked (y : Option (Task G × Dig × ℕ)) (mk : Task G → Dig → Prop) (t : Task G) (rid : Dig) : Prop := mk t rid ∨ ∃ k, y = some (t, rid, k)
variable {K pk i ks}
theorem Lined.mono {L L' : Notes G} {d d' : Desk G} {ag dr dr' mk mk' n n'} (h : Lined K pk i ks L d ag dr mk n) (u : L ⊆ L') (v : dr ⊆ dr') (e : d'.procs = d.procs)
    (w : ∀ t rid, mk' t rid → mk t rid := by exact fun _ _ => id) (z : n ≤ n' := by exact le_rfl) : Lined K pk i ks L' d' ag dr' mk' n' :=
  ⟨fun p a m => let ⟨x, y⟩ := h.drew p a (e ▸ m); ⟨x.mono u, v y⟩, e ▸ h.apart, e ▸ h.below, h.line, fun t rid m => e ▸ h.ran t rid (w t rid m), let ⟨l, a, b⟩ := h.keyed; ⟨l, a.trans z, e ▸ b⟩⟩
theorem back {f : ℕ → Option (Seat G)} {p q b c} (m : c ∈ update f p (some b) q) : q = p ∧ c = b ∨ q ≠ p ∧ c ∈ f q := by
  by_cases v : q = p
  · subst v; rw [update_self] at m; cases m; exact .inl ⟨rfl, rfl⟩
  · rw [update_of_ne v] at m; exact .inr ⟨v, m⟩
/-- Process p, which was a, becomes b. -/
theorem Lined.put {L : Notes G} {d d' : Desk G} {ag ag' dr mk mk' n p a b} (h : Lined K pk i ks L d ag dr mk n) (e : d.procs p = some a) (e' : d'.procs = update d.procs p (some b))
    (hb : Drew K pk i ks L b) (src : b.proc.source = a.proc.source) (tsk : b.proc.t = a.proc.t) (kept : a.proc.depth ≠ 0 → b.proc.depth ≠ 0 ∧ b.proc.rid = a.proc.rid ∧ a.proc.age ≤ b.proc.age)
    (new : ∀ rid, ∀ n ∈ ag' rid, n ∈ ag rid ∨ b.proc.depth ≠ 0 ∧ b.proc.rid = rid ∧ n < b.proc.age) (line : ∀ rid, (ag' rid).Nodup)
    (more : ∀ t rid, mk' t rid → mk t rid ∨ b.proc.depth ≠ 0 ∧ b.proc.t = t ∧ b.proc.rid = rid) : Lined K pk i ks L d' ag' dr mk' n := by
  refine ⟨fun q c m => ?_, fun q q' c m c' m' v => ?_, fun rid n m => ?_, line, fun t rid m => ?_, ?_⟩ <;> rw [e'] at *
  · rcases back m with ⟨-, rfl⟩ | ⟨-, m⟩
    exacts [⟨hb, src ▸ (h.drew p a e).2⟩, h.drew q c m]
  · rcases back m with ⟨x, y⟩ | ⟨-, n⟩ <;> rcases back m' with ⟨x', y'⟩ | ⟨-, n'⟩
    exacts [x.trans x'.symm, x ▸ h.apart _ _ a e _ n' (src.symm.trans (y ▸ v)), x' ▸ h.apart _ _ _ n a e ((y' ▸ v).trans src), h.apart _ _ _ n _ n' v]
  · rcases new rid n m with m | m
    · obtain ⟨q, c, mc, x, y, z⟩ := h.below rid n m
      by_cases v : q = p
      · subst v; cases e.symm.trans mc
        exact ⟨q, b, update_self .., (kept x).1, (kept x).2.1.trans y, z.trans_le (kept x).2.2⟩
      · exact ⟨q, c, (update_of_ne v ..).trans mc, x, y, z⟩
    · exact ⟨p, b, update_self .., m⟩
  · rcases more t rid m with m | m
    · obtain ⟨q, c, mc, x, y, z⟩ := h.ran t rid m
      by_cases v : q = p
      · subst v; cases e.symm.trans mc
        exact ⟨q, b, update_self .., (kept x).1, tsk.trans y, (kept x).2.1.trans z⟩
      · exact ⟨q, c, (update_of_ne v ..).trans mc, x, y, z⟩
    · exact ⟨p, b, update_self .., m⟩
  · obtain ⟨l, x, y⟩ := h.keyed
    refine ⟨l, x, fun q c m u => ?_⟩
    rcases back m with ⟨rfl, rfl⟩ | ⟨-, m⟩
    exacts [y _ a e (tsk ▸ u), y q c m u]
theorem Lined.erase {L : Notes G} {d : Desk G} {ag dr mk n} (h : Lined K pk i ks L d ag dr mk n) (p) : Lined K pk i ks L (d.erase p) ag dr mk n := by
  cases e : d.procs p with
  | none => exact h.mono (List.Subset.refl _) (List.Subset.refl _) (by rw [Desk.erase, e, Option.map_none, ← e]; exact update_eq_self ..)
  | some a => exact h.put e (by rw [Desk.erase, e]; rfl) (b := { a with proc.live := false }) (h.drew p a e).1 rfl rfl (fun v => ⟨v, rfl, le_rfl⟩) (fun _ _ => .inl) h.line fun _ _ => .inl
theorem acted_give (hG : G.Ok) (dense : Dense G) (c : i ∉ G.corrupt) {L : Notes G} {d : Desk G} {ag dr mk n} (h : Lined K pk i ks L d ag dr mk n) (p x) :
    Acted K pk i ks (d.give i (wire K G) p x) L fun y L' => L ⊆ L' ∧ (Hop.Apart opening64 L' → Lined K pk i ks L' y.2 (aged y.1.mark ag) dr (marked y.1.mark mk) n) := by
  have none' (t rid) (m : marked none mk t rid) : mk t rid := m.resolve_right nofun
  rw [Desk.give]; split
  swap; · exact .ret ⟨List.Subset.refl _, fun _ => h.mono (List.Subset.refl _) (List.Subset.refl _) rfl none'⟩
  rename_i a e
  refine (acted_take (h.drew p a e).1 _ x).bind fun y L' u => ?_
  have h' := h.mono u.1 (List.Subset.refl _) rfl
  rcases y with _ | ⟨w, b, y⟩
  · exact .ret ⟨u.1, fun _ => h'.mono (List.Subset.refl _) (List.Subset.refl _) rfl none'⟩
  obtain ⟨hb, ⟨src, tsk⟩, kept⟩ := u.2 _ rfl
  refine .ret ⟨u.1, fun A => ?_⟩
  dsimp only at hb src tsk kept ⊢
  split_ifs with z
  · exact h'.put (b := { b with proc.age := 0 }) e rfl hb src tsk (fun v => ((kept v).1 z).elim) (fun _ _ => .inl) h.line fun t rid m => .inl (none' t rid m)
  refine h'.put (b := { b with proc.age := a.proc.age + 1 }) e rfl hb src tsk (fun v => ⟨z, (kept v).2, Nat.le_succ _⟩) (fun rid n m => ?_) (fun rid => ?_)
    fun t rid m => m.imp_right fun ⟨_, q⟩ => by cases q; exact ⟨z, rfl, rfl⟩
  · simp only [aged] at m; split_ifs at m with v
    exacts [(List.mem_cons.1 m).elim (fun k => .inr ⟨z, v, k ▸ Nat.lt_succ_self _⟩) .inl, .inl m]
  · simp only [aged]; split_ifs with v
    swap; · exact h.line rid
    refine List.nodup_cons.2 ⟨fun m => ?_, h.line rid⟩
    obtain ⟨q, c', mc, x, y, k⟩ := h'.below rid _ m
    cases h'.apart _ _ c' mc a e (((h'.drew q c' mc).1.source hG dense c A hb x z (y.trans v.symm)).trans src)
    cases e.symm.trans mc
    exact lt_irrefl _ k
variable (K pk i)
/-- A refusal, or a start on the draw s that has passed the tests on committees. -/
def Opens (L : Notes G) (p : ℕ) (s : Source) (o : Order G) : Prop := o = .copy p p ∨ ∃ t parts about, o = .start p t s parts about ∧ Takes pk K i t about ∧
  ∃ v, Has L (cohortAt about.1) v ∧ parts.getD 3 [] = List.ofFn v
/-- The order that a bid gives. -/
def Obeys (L : Notes G) : Command (types G Unit) ⊕ Bid → Command (types G Unit) ⊕ Order G → Prop
  | .inl c, o => o = .inl c
  | .inr (.copy ..), _ => True
  | .inr (.open p task period seed joins ..), o => ∃ o', o = .inr o' ∧ Opens K pk i L p (drawOf task period seed joins) o'
  | .inr _, o => (∃ p, o = .inr (.copy p p)) ∨ ∃ p y, o = .inr (.feed p y)
variable {K pk i}
theorem logs_start (p parts s key joins ρ ρ' about) (L : Notes G) : Logs (startOn pk K i p parts s key joins ρ ρ' about) L fun o L' => L ⊆ L' ∧ Opens K pk i L' p s o := by
  refine (logs_cohort about.1 L).bind fun u L₁ u₁ => (Logs.grow (Hop.leaves_true _) (List.Subset.refl L₁)).bind fun v L₂ u₂ => ?_
  refine (Logs.grow (P := fun o => o = .copy p p ∨ ∃ t, o = .start p t s parts about ∧ Takes pk K i t about ∧ parts.getD 3 [] = List.ofFn u) ?_ u₂.1).mono fun o L₃ w =>
    ⟨List.Subset.trans u₁.1 w.1, w.2.imp_right fun ⟨t, e, k, z⟩ => ⟨t, parts, about, e, k, u, u₁.2.mono w.1, z⟩⟩
  dsimp only; split
  swap; · exact .inl rfl
  rename_i ok
  have go (t : Task G) (c : Prop) : (fun o => o = .copy p p ∨ ∃ t, o = .start p t s parts about ∧ Takes pk K i t about ∧ parts.getD 3 [] = List.ofFn u)
      (if c ∧ Takes pk K i t about then Order.start p t s parts about else .copy p p) := by
    dsimp only; split
    exacts [.inr ⟨t, rfl, And.right ‹_›, ok.1⟩, .inl rfl]
  split
  exacts [go .., Hop.leaves_bind (Hop.leaves_true _) fun _ _ => go .., Hop.leaves_bind (Hop.leaves_true _) fun _ _ => go .., .inl rfl]
theorem logs_order (l) (x : Command (types G Unit) ⊕ Bid) (L : Notes G) :
    Logs (x.elim (pure ∘ .inl) fun b => .inr <$> order pk K i l b) L fun o L' => L ⊆ L' ∧ Obeys K pk i L' x o := by
  have r := List.Subset.refl L
  rcases x with c | ⟨p, task, period, seed, joins, old, new⟩ | _ | ⟨p, y⟩ | _
  · exact ⟨r, rfl⟩
  · exact (logs_start _ _ _ _ _ _ _ _ L).bind fun o L' u => ⟨u.1, o, rfl, u.2⟩
  · exact ⟨r, trivial⟩
  · cases y with
    | sign => refine ⟨r, ?_⟩; show Obeys K pk i L _ (.inr (if _ then _ else _)); split_ifs; exacts [.inl ⟨_, rfl⟩, .inr ⟨_, _, rfl⟩]
    | _ => exact ⟨r, .inr ⟨_, _, rfl⟩⟩
  · exact fun _ => ⟨List.subset_cons_self .., .inr ⟨_, _, rfl⟩⟩
/-- The draws after a bid. -/
def drawn : Command (types G Unit) ⊕ Bid → List Source → List Source
  | .inr (.open _ task period seed joins ..), dr => drawOf task period seed joins :: dr | _, dr => dr
theorem drawn_sub (x : Command (types G Unit) ⊕ Bid) (dr) : dr ⊆ drawn x dr := by
  unfold drawn; split
  exacts [List.subset_cons_self .., List.Subset.refl _]
theorem acted_step (hG : G.Ok) (dense : Dense G) (c : i ∉ G.corrupt) {L : Notes G} {d : Desk G} {ag dr mk n} (h : Lined K pk i ks L d ag dr mk n) {x o} (ob : Obeys K pk i L x o)
    {k : Bool} (hk : ∀ p t s parts about, o = .inr (.start p t s parts about) → (∀ S key K, t ≠ .batch S key K) → k)
    (nc : ∀ p p', x ≠ .inr (.copy p p')) (nd : (drawn x dr).Nodup) :
    Acted K pk i ks (d.step i (wire K G) o) L fun y L' => L ⊆ L' ∧ (Hop.Apart opening64 L' → Lined K pk i ks L' y.2 (aged y.1.mark ag) (drawn x dr) (marked y.1.mark mk) (n + (k && greeted y.1).toNat)) := by
  have r := List.Subset.refl L
  have idle {L₁ L₂ : Notes G} (u : L ⊆ L₁) {d' : Desk G} (e : d'.procs = d.procs) {z} : L ⊆ L₁ ∧ (Hop.Apart opening64 L₂ → Lined K pk i ks L₁ d' ag (drawn x dr) (marked none mk) (n + z)) :=
    ⟨u, fun _ => h.mono u (drawn_sub ..) e (fun _ _ m => m.resolve_right nofun) (Nat.le_add_right ..)⟩
  have self (p) : Acted K pk i ks (d.step i (wire K G) (.inr (.copy p p))) L fun y L' => L ⊆ L' ∧ (Hop.Apart opening64 L' → Lined K pk i ks L' y.2 (aged y.1.mark ag) (drawn x dr) (marked y.1.mark mk) (n + (k && greeted y.1).toNat)) :=
    .ret (idle r (by dsimp only; split; exacts [update_eq_self .., rfl]))
  have feed (p y) : Acted K pk i ks (d.step i (wire K G) (.inr (.feed p y))) L fun y L' => L ⊆ L' ∧ (Hop.Apart opening64 L' → Lined K pk i ks L' y.2 (aged y.1.mark ag) (drawn x dr) (marked y.1.mark mk) (n + (k && greeted y.1).toNat)) := by
    rw [Desk.step]
    refine (Acted.grow (Hop.leaves_true _) r).bind fun z L₁ u₁ => (acted_give hG dense c (h.mono u₁.1 (drawn_sub x dr) rfl) p z).bind fun w L₂ u₂ =>
      .ret ⟨List.Subset.trans u₁.1 u₂.1, fun A => ?_⟩
    refine Lined.mono (n := n) ?_ (List.Subset.refl _) (List.Subset.refl _) rfl (fun _ _ => id) (Nat.le_add_right ..)
    dsimp only; split
    exacts [(u₂.2 A).erase p, u₂.2 A]
  rcases x with c | ⟨p, task, period, seed, joins, old, new⟩ | _ | ⟨p, y⟩ | _
  · cases ob; cases c <;> refine .ret (idle r ?_) <;> rfl
  · obtain ⟨o, rfl, rfl | ⟨t, parts, about, rfl, tk, co⟩⟩ := ob
    · exact self p
    rw [Desk.step]; split
    swap; · exact .ret (idle r rfl)
    rename_i y hy
    refine Acted.ite (fun ok => ?_) fun _ => .ret (idle r rfl)
    refine (Acted.grow (Hop.leaves_true _) r).bind fun _ L₁ u₁ => Acted.ite (fun _ => .ret (idle u₁.1 rfl)) fun _ =>
      (acted_nonce _ _ L₁).bind fun v L₂ u₂ => (Acted.grow (Hop.leaves_true _) (List.Subset.refl L₂)).bind fun cs L₃ u₃ => ?_
    have w := List.Subset.trans (List.Subset.trans u₁.1 u₂.1) u₃.1
    refine .ret ⟨w, fun _ => ?_⟩
    have sh : ∃ name, shape parts t.committee (target t) = some (bare t, name) := by
      obtain ⟨z, e, hy⟩ := Option.bind_eq_some_iff.1 hy
      have q : z.1 = bare t := by_contra fun q => by rw [if_neg q] at hy; cases hy
      exact ⟨z.2, e.trans (by rw [← q])⟩
    have h' := h.mono w (List.Subset.refl _) rfl
    have fresh (q) (c) (m : c ∈ d.procs q) : c.proc.source ≠ drawOf task period seed joins := fun e => (List.nodup_cons.1 nd).1 (e ▸ (h.drew q c m).2)
    refine ⟨fun q c m => ?_, fun q q' c m c' m' w => ?_, fun rid n m => ?_, h.line, fun t' rid m => ?_, ?_⟩
    · rcases back m with ⟨-, rfl⟩ | ⟨-, m⟩
      exacts [⟨⟨⟨ok.2.2, ok.2.1, sh, tk⟩, let ⟨a, b, e⟩ := co; ⟨a, b.mono w, e⟩, let ⟨a, b, e⟩ := u₂.2; ⟨a, b.mono u₃.1, e.mono u₃.1⟩, fun w => (w rfl).elim⟩, .head _⟩,
        let ⟨x, y⟩ := h'.drew q c m; ⟨x, .tail _ y⟩]
    · rcases back m with ⟨x, y⟩ | ⟨-, n⟩ <;> rcases back m' with ⟨x', y'⟩ | ⟨-, n'⟩
      exacts [x.trans x'.symm, (fresh _ _ n' (by rw [← w, y])).elim, (fresh _ _ n (by rw [w, y'])).elim, h.apart _ _ _ n _ n' w]
    · obtain ⟨q, c, mc, z⟩ := h.below rid n m
      exact ⟨q, c, (update_of_ne (fun e => by rw [e, ok.1] at mc; cases mc) ..).trans mc, z⟩
    · obtain ⟨q, c, mc, z⟩ := h.ran t' rid (m.resolve_right nofun)
      exact ⟨q, c, (update_of_ne (fun e => by rw [e, ok.1] at mc; cases mc) ..).trans mc, z⟩
    · obtain ⟨l, a, b⟩ := h.keyed
      cases k
      · exact ⟨l, a, fun q c m u => (back m).elim (fun v => nomatch hk _ _ _ _ _ rfl (v.2 ▸ u :)) fun v => b q c v.2 u⟩
      · exact ⟨p :: l, Nat.succ_le_succ a, fun q c m u => (back m).elim (fun v => v.1 ▸ .head _) fun v => .tail _ (b q c v.2 u)⟩
  · exact (nc _ _ rfl).elim
  all_goals obtain ⟨p, rfl⟩ | ⟨p, y, rfl⟩ := ob; exacts [self p, feed p y]
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.NoHit
