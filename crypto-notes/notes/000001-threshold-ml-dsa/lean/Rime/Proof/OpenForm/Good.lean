import Rime.Proof.OpenForm.Judge
noncomputable section
namespace Rime.OpenForm.Blame
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n}
attribute [local irreducible] sumTest vals keptOf nsOf outsOf answersOf cont uOf
abbrev Full (ℓ : Line) (W : World ℓ.n) := (z : Point ℓ W) → Answer ℓ W z
def low (τ : Full ℓ W) : Table ℓ W := fun z => τ (.inl z)
variable (τ : Full ℓ W) (l : Wire ℓ W)
def Wire.t : Seen ℓ W := seen (low τ) l.a
def Wire.uOf (f : Seed) : Dig := Blame.uOf (l.t τ) l.g l.a.toShare f
variable (tok : Dig → Option (Token ℓ W)) (con : Dig → Option (Asked ℓ))
def Said : Req ℓ W → Value ℓ W → Prop
  | .offer, v => ∃ u, v = .offer u
  | .commit u salt S, v => ∃ k u', tok u = some k ∧ k.salt = salt ∧ k.S = S ∧
      let x := keptOf (l.t τ) l.g l.a.toShare k; v = .commit (x.1, x.2.1, x.2.2, u')
  | .reveal u pick cms sealed ctx M, v => ∃ k sig, tok u = some k ∧ con u = some ⟨pick, cms, sealed, ctx, M⟩ ∧
      v = .reveal ((vals (l.t τ) l.g l.a.toShare k).sd, nsOf (l.t τ) l.g l.a.toShare k pick, sig) ∧
      W.identity.verify (W.identity.gen l.a.ks).1 (ascii "rime/open-65/session") (signed l.g.gid (number (G := setting ℓ W) l.a.i)
        (cont (l.t τ) l.g k.S ⟨pick, cms, sealed, ctx, M⟩).ct) sig
  | .sign u sd _, v => ∃ k c, tok u = some k ∧ con u = some c ∧
      v = .sign (fun m => (outsOf (l.t τ) l.g l.a.toShare k (cont (l.t τ) l.g k.S c) sd m).1) ∧
      sumTest (placeOf ℓ l.a.i k.S.1) (answersOf (l.t τ) l.g l.a.toShare k (cont (l.t τ) l.g k.S c) sd)
def Fits : Req ℓ W → Option (Batch ℓ W) → Prop
  | .offer, _ => True
  | .commit u salt S, b => b = some ⟨u, salt, S, none, none, none⟩
  | .reveal u pick cms sealed ctx M, b => ∃ salt S x, b = some ⟨u, salt, S, some x, some ⟨pick, cms, sealed, ctx, M⟩, none⟩
  | .sign u sd _, b => ∃ salt S x c, b = some ⟨u, salt, S, some x, some c, some (sd l.i)⟩
structure Good : Prop where
  token : ∀ u k, tok u = some k → k.u = u ∧ l.uOf τ k.f = u ∧ l.a.i ∈ k.S.1 ∧ k.f ∈ l.drawn ∧
    ∀ j, ((vals (l.t τ) l.g l.a.toShare k).nonce j).isSome
  offer : ∀ f u, l.state.offer = some (f, u) → l.uOf τ f = u ∧ f ∈ l.drawn ∧ tok u = none
  bound : ∀ u, tok u = none → con u = none
  committed : ∀ k, l.state.other = some (k, none) → tok k.u = some k ∧ con k.u = none
  revealed : ∀ k c, l.state.other = some (k, some c) → tok k.u = some k ∧ ∃ c', con k.u = some c' ∧ c = cont (l.t τ) l.g k.S c'
  back : ∀ e v, (e, v) ∈ l.back → ∃ r ∈ l.out, e = τ (.inr (l.g.gid, r)) ∧ Said τ l tok con r.1 v
  kept : ∀ b x, l.batch = some b → b.kept = some x →
    ∃ k, tok b.u = some k ∧ k.salt = b.salt ∧ k.S = b.S ∧ x = keptOf (l.t τ) l.g l.a.toShare k
  sd : ∀ b x, l.batch = some b → b.sd = some x → b.kept.isSome ∧
    ∃ c k, b.asked = some c ∧ con b.u = some c ∧ tok b.u = some k ∧ x = (vals (l.t τ) l.g l.a.toShare k).sd
  opened : ∀ r, l.opened = some r → r ∈ l.out ∧ Fits l r.1 l.batch
def Odd : Prop := (∃ r ∈ l.out, ∃ r' ∈ l.out, r ≠ r' ∧ τ (.inr (l.g.gid, r)) = τ (.inr (l.g.gid, r'))) ∨
  ¬ (l.drawn.map (l.uOf τ)).Nodup
variable {τ l tok con}
theorem Said.mono {l' : Wire ℓ W} {tok' con'} (hg : l'.g = l.g) (ha : l'.a = l.a) (ht : ∀ u k, tok u = some k → tok' u = some k)
    (hc : ∀ u c, con u = some c → con' u = some c) {r v} (h : Said τ l tok con r v) : Said τ l' tok' con' r v := by
  have e : l'.t τ = l.t τ := by unfold Wire.t; rw [ha]
  cases r <;> simp only [Said, e, hg, ha] at h ⊢
  · exact h
  · obtain ⟨k, u', h1, h2⟩ := h; exact ⟨k, u', ht _ _ h1, h2⟩
  · obtain ⟨k, s, h1, h2, h3⟩ := h; exact ⟨k, s, ht _ _ h1, hc _ _ h2, h3⟩
  · obtain ⟨k, c, h1, h2, h3⟩ := h; exact ⟨k, c, ht _ _ h1, hc _ _ h2, h3⟩
theorem good_ask (h : Good τ l tok con) {o r l'} (e : l.order o = some (r, l')) :
    Good τ { l' with out := l.out ++ [r], opened := r } tok con := by
  have back (l'' : Wire ℓ W) (hg : l''.g = l.g) (ha : l''.a = l.a) e v (hm : (e, v) ∈ l.back) :
      ∃ r' ∈ l.out ++ [r], e = τ (.inr (l''.g.gid, r')) ∧ Said τ l'' tok con r'.1 v :=
    let ⟨r', h1, h2, h3⟩ := h.back e v hm
    ⟨r', List.mem_append_left _ h1, hg ▸ h2, h3.mono hg ha (fun _ _ => id) fun _ _ => id⟩
  cases o with
  | offer x =>
    cases e
    exact ⟨h.token, h.offer, h.bound, h.committed, h.revealed, back _ rfl rfl, h.kept, h.sd,
      fun _ e => by cases e; exact ⟨by simp, trivial⟩⟩
  | commit salt S =>
    obtain ⟨u, -, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    refine ⟨h.token, h.offer, h.bound, h.committed, h.revealed, back _ rfl rfl, fun b x e e' => ?_, fun b x e e' => ?_,
      fun _ e => ?_⟩
    · cases e; cases e'
    · cases e; cases e'
    · cases e; exact ⟨by simp, rfl⟩
  | reveal c =>
    simp only [Wire.order, Option.bind_eq_bind, Option.bind_eq_some_iff, guard] at e
    obtain ⟨b, hb, x, hx, _, hn, e⟩ := e
    have hn' : b.asked = none := by by_contra h'; simp [h'] at hn
    have hs : b.sd = none := by
      cases e' : b.sd with
      | none => rfl
      | some y => obtain ⟨-, c, k, h1, -⟩ := h.sd b y hb e'; rw [hn'] at h1; cases h1
    cases e
    refine ⟨h.token, h.offer, h.bound, h.committed, h.revealed, back _ rfl rfl, fun b' y e e' => ?_, fun b' y e e' => ?_,
      fun _ e => ?_⟩
    · cases e; exact h.kept b y hb e'
    · cases e; rw [hs] at e'; cases e'
    · cases e; exact ⟨by simp, b.salt, b.S, x, by simp only [← hx, ← hs]⟩
  | sign sd sig =>
    simp only [Wire.order, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨b, hb, x, hx, e⟩ := e
    cases e
    obtain ⟨h1, c, k, h2, -⟩ := h.sd b x hb hx
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h1
    refine ⟨h.token, h.offer, h.bound, h.committed, h.revealed, back _ rfl rfl, h.kept, h.sd, fun _ e => ?_⟩
    cases e; exact ⟨by simp, b.salt, b.S, y, c, by simp only [update_self, hb, ← hx, ← hy, ← h2]⟩
theorem good_close (h : Good τ l tok con) : Good τ { l with opened := none, batch := none } tok con :=
  ⟨h.token, h.offer, h.bound, h.committed, h.revealed, fun e v hm => let ⟨r, h1, h2, h3⟩ := h.back e v hm
    ⟨r, h1, h2, h3.mono rfl rfl (fun _ _ => id) fun _ _ => id⟩, nofun, nofun, nofun⟩
theorem good_bring (h : Good τ l tok con) (hi : l.a.i = l.i) (hv : l.g.vs l.i = some (W.identity.gen l.a.ks).1) {r v ok}
    (ho : l.opened = some r) (hs : Said τ l tok con r.1 v) (hj : Can (low τ) (judge none l.g l.i r.1 l.batch v) ok) :
    ok ∧ Good τ { l.keep v with opened := none } tok con := by
  have back (l'' : Wire ℓ W) (hg : l''.g = l.g) (ha : l''.a = l.a) e v (hm : (e, v) ∈ l.back) :
      ∃ r' ∈ l.out, e = τ (.inr (l''.g.gid, r')) ∧ Said τ l'' tok con r'.1 v :=
    let ⟨r', h1, h2, h3⟩ := h.back e v hm
    ⟨r', h1, hg ▸ h2, h3.mono hg ha (fun _ _ => id) fun _ _ => id⟩
  obtain ⟨-, hf⟩ := h.opened r ho
  rw [← hi] at hj hv
  obtain ⟨_ | ⟨u, salt, S⟩ | ⟨u, pick, cms, sealed, ctx, M⟩ | ⟨u, sd, sig⟩, x⟩ := r
  · obtain ⟨u, rfl⟩ := hs
    exact ⟨by rw [(can_pure _ _).1 hj]; trivial,
      h.token, h.offer, h.bound, h.committed, h.revealed, back _ rfl rfl, h.kept, h.sd, nofun⟩
  · obtain ⟨k, u', h1, rfl, rfl, rfl⟩ := hs
    obtain ⟨rfl, h2, -⟩ := h.token u k h1
    have hb : l.batch = _ := hf
    refine ⟨judge_commit h2 hj, h.token, h.offer, h.bound, h.committed, h.revealed, back _ rfl rfl, fun b y e e' => ?_,
      fun b y e e' => ?_, nofun⟩ <;> simp only [Wire.keep, hb, Option.map_some, Option.some.injEq] at e <;> subst e
    · cases e'; exact ⟨k, h1, rfl, rfl, rfl⟩
    · cases e'
  · obtain ⟨k, sig, h1, h2, rfl, h3⟩ := hs
    obtain ⟨salt, S, y, hb⟩ := hf
    obtain ⟨k', h4, h5, h6, rfl⟩ := h.kept _ y hb rfl
    obtain rfl : k' = k := Option.some.inj (h4.symm.trans h1)
    obtain ⟨rfl, -, h7, -, h8⟩ := h.token u k' h1
    dsimp only at h5 h6; subst h5 h6
    rw [hb] at hj
    refine ⟨judge_reveal (c := ⟨pick, cms, sealed, ctx, M⟩) h7 h8 hv h3 hj, h.token, h.offer, h.bound, h.committed, h.revealed,
      back _ rfl rfl, fun b y e e' => ?_, fun b y e e' => ?_, nofun⟩ <;>
      simp only [Wire.keep, hb, Option.map_some, Option.some.injEq] at e <;> subst e
    · cases e'; exact ⟨k', h1, rfl, rfl, rfl⟩
    · cases e'; exact ⟨rfl, _, k', rfl, h2, h1, rfl⟩
  · obtain ⟨k, c, h1, h2, rfl, h3⟩ := hs
    obtain ⟨salt, S, y, c', hb⟩ := hf
    obtain ⟨k', h4, h5, h6, rfl⟩ := h.kept _ y hb rfl
    obtain rfl : k' = k := Option.some.inj (h4.symm.trans h1)
    obtain ⟨-, c'', k'', h9, h10, h11, h12⟩ := h.sd _ _ hb rfl
    obtain rfl : k'' = k' := Option.some.inj (h11.symm.trans h1)
    obtain rfl : c' = c'' := Option.some.inj h9
    obtain rfl : c' = c := Option.some.inj (h10.symm.trans h2)
    obtain ⟨rfl, -, h7, -⟩ := h.token u k'' h1
    dsimp only at h5 h6; subst h5 h6
    rw [hb] at hj
    exact ⟨judge_sign h7 (hi ▸ h12) h3 hj, h.token, h.offer, h.bound, h.committed, h.revealed, back _ rfl rfl, nofun, nofun, nofun⟩
end Rime.OpenForm.Blame
