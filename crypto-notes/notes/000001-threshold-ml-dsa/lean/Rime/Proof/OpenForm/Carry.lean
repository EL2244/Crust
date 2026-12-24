import Rime.Proof.OpenForm.Good
noncomputable section
namespace Rime.OpenForm.Blame
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {τ : Full ℓ W} {l : Wire ℓ W} {tok : Dig → Option (Token ℓ W)} {con : Dig → Option (Asked ℓ)}
attribute [local irreducible] sumTest vals keptOf nsOf outsOf answersOf cont uOf
def Wire.after (l : Wire ℓ W) (s : Open.Link ℓ W) (frame : List (Dig × Value ℓ W)) (new : List Seed) : Wire ℓ W :=
  { l with state := s, back := l.back ++ frame, drawn := new ++ l.drawn }
theorem Good.grow (h : Good τ l tok con) {tok' con' s frame new} (ht : ∀ u k, tok u = some k → tok' u = some k)
    (hc : ∀ u c, con u = some c → con' u = some c)
    (token : ∀ u k, tok' u = some k → tok u = some k ∨ k.u = u ∧ l.uOf τ k.f = u ∧ l.a.i ∈ k.S.1 ∧ k.f ∈ l.drawn ∧
      ∀ j, ((vals (l.t τ) l.g l.a.toShare k).nonce j).isSome)
    (offer : ∀ f u, s.offer = some (f, u) → l.uOf τ f = u ∧ f ∈ new ++ l.drawn ∧ tok' u = none)
    (bound : ∀ u, tok' u = none → con' u = none)
    (committed : ∀ k, s.other = some (k, none) → tok' k.u = some k ∧ con' k.u = none)
    (revealed : ∀ k c, s.other = some (k, some c) → tok' k.u = some k ∧ ∃ c', con' k.u = some c' ∧ c = cont (l.t τ) l.g k.S c')
    (back : ∀ e v, (e, v) ∈ frame → ∃ r ∈ l.out, e = τ (.inr (l.g.gid, r)) ∧ Said τ l tok' con' r.1 v) :
    Good τ (l.after s frame new) tok' con' where
  token u k e := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := (token u k e).elim (h.token u k) id
    exact ⟨h1, h2, h3, List.mem_append_right _ h4, h5⟩
  offer := offer
  bound := bound
  committed := committed
  revealed := revealed
  back e v hm := by
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨r, h1, h2, h3⟩ := h.back e v hm; exact ⟨r, h1, h2, h3.mono rfl rfl ht hc⟩
    · obtain ⟨r, h1, h2, h3⟩ := back e v hm; exact ⟨r, h1, h2, h3.mono rfl rfl (fun _ _ => id) fun _ _ => id⟩
  kept b x e e' := let ⟨k, h1, h2⟩ := h.kept b x e e'; ⟨k, ht _ _ h1, h2⟩
  sd b x e e' := let ⟨h0, c, k, h1, h2, h3, h4⟩ := h.sd b x e e'; ⟨h0, c, k, h1, hc _ _ h2, ht _ _ h3, h4⟩
  opened := h.opened
theorem Good.quiet (h : Good τ l tok con) {s : Open.Link ℓ W} (ho : s.offer = none ∨ s.offer = l.state.offer)
    (hs : s.other = none ∨ s.other = l.state.other) : Good τ (l.after s [] []) tok con := by
  refine h.grow (fun _ _ => id) (fun _ _ => id) (fun _ _ => .inl) (fun f u e => ?_) h.bound (fun k e => ?_) (fun k c e => ?_) nofun
  · rcases ho with ho | ho <;> rw [ho] at e; exacts [(nomatch e), h.offer f u e]
  · rcases hs with hs | hs <;> rw [hs] at e; exacts [(nomatch e), h.committed k e]
  · rcases hs with hs | hs <;> rw [hs] at e; exacts [(nomatch e), h.revealed k c e]
theorem odd_of {s frame f f'} (hf : f ∈ l.drawn) (e : l.uOf τ f = l.uOf τ f') : Odd τ (l.after s frame [f']) :=
  .inr fun h => (List.nodup_cons.1 h).1 (List.mem_map.2 ⟨f, hf, e⟩)
theorem good_carry (hL : Correct W.identity) (h : Good τ l tok con) {r : Request ℓ W} (hr : r ∈ l.out) {room y}
    (hy : Can (l.t τ) (Open.step l.g l.a.toShare room r.1 l.state) y) :
    let l' := l.after y.2.1 (y.1.map fun v => (τ (.inr (l.g.gid, r)), Value.of r.1 v)).toList
      (if y.2.2.any (· matches .offer) then (y.2.1.offer.map (·.1)).toList else [])
    Odd τ l' ∨ ∃ tok' con', Good τ l' tok' con' := by
  obtain ⟨_ | ⟨u, salt, S⟩ | ⟨u, pick, cms, sealed, ctx, M⟩ | ⟨u, sd, sig⟩, x⟩ := r
  · rcases step_offer hy with rfl | ⟨-, f, rfl⟩
    · exact .inr ⟨tok, con, h.quiet (.inr rfl) (.inr rfl)⟩
    · cases e : tok (l.uOf τ f) with
      | some k => obtain ⟨-, h1, -, h2, -⟩ := h.token _ k e; exact .inl (odd_of h2 h1)
      | none =>
        refine .inr ⟨tok, con, h.grow (new := [f]) (fun _ _ => id) (fun _ _ => id) (fun _ _ => .inl) (fun f' u e' => ?_) h.bound
          h.committed h.revealed fun e' v hm => ?_⟩
        · cases e'; exact ⟨rfl, by simp, e⟩
        · cases List.mem_singleton.1 hm; exact ⟨_, hr, rfl, _, rfl⟩
  · rcases step_commit hy with rfl | ⟨f, hf, hi, rfl | ⟨hn, f', rfl⟩⟩
    · exact .inr ⟨tok, con, h.quiet (.inr rfl) (.inr rfl)⟩
    · exact .inr ⟨tok, con, h.quiet (.inl rfl) (.inr rfl)⟩
    · obtain ⟨h1, h2, h3⟩ := h.offer f u hf
      by_cases hu : l.uOf τ f' = u
      · exact .inl (odd_of h2 (h1.trans hu.symm))
      cases e : tok (l.uOf τ f') with
      | some k => obtain ⟨-, h1, -, h2, -⟩ := h.token _ k e; exact .inl (odd_of h2 h1)
      | none =>
        refine .inr ⟨update tok u (some ⟨f, u, salt, S⟩), con, h.grow (new := [f']) (fun u' k e' => ?_) (fun _ _ => id)
          (fun u' k e' => ?_) (fun f'' u' e' => ?_) (fun u' e' => ?_) (fun k e' => ?_) nofun fun e' v hm => ?_⟩
        · rw [update_of_ne (by rintro rfl; rw [h3] at e'; cases e'), e']
        · by_cases hu' : u' = u
          · subst hu'; rw [update_self] at e'; cases e'; exact .inr ⟨rfl, h1, hi, h2, hn⟩
          · rw [update_of_ne hu'] at e'; exact .inl e'
        · cases e'; exact ⟨rfl, by simp, (update_of_ne hu ..).trans e⟩
        · by_cases hu' : u' = u
          · subst hu'; rw [update_self] at e'; cases e'
          · rw [update_of_ne hu'] at e'; exact h.bound _ e'
        · cases e'; exact ⟨update_self .., h.bound _ h3⟩
        · cases List.mem_singleton.1 hm; exact ⟨_, hr, rfl, _, _, update_self .., rfl, rfl, rfl⟩
  · rcases step_reveal hy with rfl | ⟨k, hk, rfl, rfl | ⟨rnd, sig, n, hs, rfl⟩⟩
    · exact .inr ⟨tok, con, h.quiet (.inr rfl) (.inr rfl)⟩
    · exact .inr ⟨tok, con, h.quiet (.inr rfl) (.inl rfl)⟩
    · obtain ⟨h1, h2⟩ := h.committed k hk
      refine .inr ⟨tok, update con k.u (some ⟨pick, cms, sealed, ctx, M⟩), h.grow (new := []) (fun _ _ => id) (fun u' c e' => ?_)
        (fun _ _ => .inl) h.offer (fun u' e' => ?_) nofun (fun k' c e' => ?_) fun e' v hm => ?_⟩
      · rw [update_of_ne (by rintro rfl; rw [h2] at e'; cases e'), e']
      · rw [update_of_ne (by rintro rfl; rw [h1] at e'; cases e')]; exact h.bound _ e'
      · cases e'; exact ⟨h1, _, update_self .., rfl⟩
      · cases List.mem_singleton.1 hm; exact ⟨_, hr, rfl, k, sig, h1, update_self .., rfl, hL _ _ _ _ _ hs⟩
  · rcases step_sign hy with rfl | ⟨k, c, hk, rfl, h1, h2, h3⟩
    · exact .inr ⟨tok, con, h.quiet (.inr rfl) (.inr rfl)⟩
    · obtain ⟨h4, c', h5, rfl⟩ := h.revealed k c hk
      refine .inr ⟨tok, con, ?_⟩
      rw [h1]; erw [if_neg (ne_true_of_eq_false h2)]
      rcases h3 with h3 | ⟨h3, h6⟩
      · rw [h3]; exact h.quiet (.inr rfl) (.inl rfl)
      · rw [h6]
        refine h.grow (fun _ _ => id) (fun _ _ => id) (fun _ _ => .inl) h.offer h.bound nofun nofun fun e' v hm => ?_
        cases List.mem_singleton.1 hm; exact ⟨_, hr, rfl, k, c', h4, h5, rfl, h3⟩
end Rime.OpenForm.Blame
