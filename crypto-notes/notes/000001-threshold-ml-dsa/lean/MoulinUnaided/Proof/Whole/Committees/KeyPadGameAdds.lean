import MoulinUnaided.Proof.Whole.Committees.KeyPadGameStep
open Common Common.Coin
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset
variable {G : Moulin.Engine.Setup} {T : Kinds} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B] {H : Bytes → Out} {g : Ghost B.sight} {K : Kem} {f : Prf G T}
  {sk : Host N → Bytes} {tab : Slot N → Bytes} {sh : Shifts G T} {P : Heard G T → Prop} {w : Ground B N}

theorem rising_net {w' : Ground B N} (h : Rise g w.1 w'.1) (e : w'.2 = w.2) : Rising g P w w' := ⟨h, by rw [e]; exact .refl _⟩
variable (hL : Lawful' H g)
include hL
theorem two_go (x v a) (hg : g.Good w.1) (ha : g.Aims w.1 x a) :
    Two sh K sk f tab H g (Coin.call (Low.go x v)) w fun r u => u.2 = w.2 ∧ g.Went w.1 a r.2 u.1 :=
  two_call (y := .go x v) trivial ((on_go x v w).mono fun _ _ h => (hL.go x v w.1 a hg ha _ h.2).imp id fun s => ⟨h.1, s⟩)
theorem two_refit (x t n π r) : Two sh K sk f tab H g (Coin.call (Low.refit x t n π r)) w fun _ u => Rising g P w u := by
  refine two_call (y := .refit x t n π r) trivial ((on_refit x t n π r w).mono fun r' u h => .inr (rising_net ?_ h.1))
  have e : u.1 = (B.sight.fitted x t n π ((r, .nothing), w.1)).2 := by
    have := congrArg Prod.snd h.2.2
    exact Prod.ext h.2.1 this
  obtain ⟨h1, h2, h3⟩ := hL.fits x t n π ((r, .nothing), w.1)
  rw [e]
  exact ⟨fun d y hy => by rw [h1]; exact hy, fun i n d x hy => by rw [h2]; exact hy, fun i d x j _ => by rw [h3]⟩
theorem two_adds (x a e u r done)
    (hP : ∀ n d y, done = .echo n d y → ∀ i, P ⟨n, a.seat, i, d, y⟩)
    (hS : ∀ d y, done = .echo (.inl .one) d y → ∀ rid, u.rid a.run = some rid → B.sight.logged w.1 a.seat (.inl .one) d y ∧
      ∀ i ∈ (a.task.new \ G.C).erase a.seat, ∃ k, w.2.1.key (u.key (.inl rid) a.seat i) = .inr k ∧
        sh k rid a.seat i = B.sight.sealed w.1.2 d a.seat i) :
    Two sh K sk f tab H g (adds K true tab x a e u r done) w fun _ w' => Rising g P w w' := by
  have no {y : Svc N T} (h : ∀ n e, y ≠ .eval n (.echo e)) : ∀ n e, y = .eval n (.echo e) → P e := fun n e h' => (h n e h').elim
  simp only [adds]
  split
  · exact .pure (.refl w)
  · next n d y rid hr =>
    refine Two.bind hL (Two.loop (P := P) hL fun i t _ => ?_) fun tags w2 _ h2 => ?_
    · split_ifs
      · exact two_svc' trivial fun _ _ e => by cases e; exact hP _ _ _ rfl _
      · exact .pure (.refl _)
    refine Two.bind hL (Two.loop (P := P) hL fun i t ht => ?_) fun _ _ _ h4 => .pure (Rising.trans _ _ _ h2.rising h4.rising)
    split_ifs with hc
    · obtain ⟨rfl, -, hi⟩ := hc
      obtain ⟨hl, hk⟩ := hS d y rfl rid hr
      obtain ⟨k, hk, hs⟩ := hk i hi
      have h5 := Rising.trans _ _ _ h2.rising (ht.rising (g := g))
      exact two_seal hL (h5.2.keys _ _ hk) (hs.trans (h5.1.sealed _ _ _ _ hl).symm)
    · exact .pure (.refl _)
  · split_ifs with hc
    swap
    · exact absurd trivial hc
    · refine Two.bind hL (Two.pairs (P := P) hL fun a b t => ?_) fun π w1 _ h1 =>
        Two.bind hL (two_refit (P := P) hL _ _ _ _ _) fun _ _ _ h2 => .pure (Rising.trans _ _ _ h1.rising h2)
      exact Two.bind hL (two_svc' (P := P) trivial (no fun _ _ e => nomatch e)) fun _ _ _ h =>
        Two.bind hL (two_svc' (P := P) trivial (no fun _ _ e => nomatch e)) fun _ _ _ h' => .pure (Same.trans _ _ _ h h')
  · split_ifs with hc
    · exact Two.bind hL (Two.pairs (P := P) hL fun a b t => two_svc' trivial (no fun _ _ e => nomatch e)) fun π w1 _ h1 =>
        Two.bind hL (two_refit (P := P) hL _ _ _ _ _) fun _ _ _ h2 => .pure (Rising.trans _ _ _ h1.rising h2)
    · exact absurd trivial hc
  · exact .pure (.refl w)
end MoulinUnaided.Whole.Pairwise.OnHosts
