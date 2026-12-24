import HelpedWhiteout.Proof.PlanSessions
import HelpedWhiteout.Proof.LogInv
import Common.Tools.Ring
/-! # The tally of a place: what is owed, what is shown and what each signer still holds add up to the sum of the nonces -/
noncomputable section
namespace HelpedWhiteout.Sessions.Total
open Common Common.Hop Classical Finset Function
variable {G : Setting} {H : Bytes → Challenge} {F : Party G → Share G} {L L' : Log G} {K K' : Mid G}

theorem modp_add (u v : Vec 5 ℤ) : (modp (u + v) : Share G) = modp u + modp v := by
  funext i; simp [modp]
theorem modp_zero : (modp 0 : Share G) = 0 := by
  funext i; simp [modp]
theorem modp_scale (c : Challenge) (v : Vec 5 ℤ) : (modp (scale c v) : Share G) = scale c (modp v) :=
  funext fun i => cast_scale c v i

/-- `part π i` is the nonce of a signer that has not answered, and the negated term of its share once it has. -/
structure Tally (H : Bytes → Challenge) (F : Party G → Share G) (L : Log G) (K : Mid G) (part : Place → Party G → Share G) : Prop where
  total : ∀ π, K.owed π + K.shown π + ∑ i, part π i = modp (K.sum π).1
  held : ∀ π i, (∀ θ, (π, i, θ) ∉ K.said) → part π i = modp (K.y (π.1, π.2, i)).1
  said : ∀ π i rq ct, (π, i, rq, ct) ∈ K.said → (∃ β ∈ L.shapes, β.rid = π.1 ∧ part π i = -scale (H ct) (lagrange β.S i • F i)) ∧
    ∃ t, L.token (π.1, π.2, i) = some t ∧ t.spent
  fresh : ∀ x, (∀ t, L.token x = some t → t.bound = none) → K.y x = 0
variable {part : Place → Party G → Share G}
theorem Tally.empty : Tally H F .empty .empty 0 := by
  constructor <;> simp [Mid.empty, modp_zero]
/-- The record may grow, and the parts of the state that the tally does not read may change. -/
theorem Tally.grow (h : Tally H F L K part) (shapes : ∀ β ∈ L.shapes, β ∈ L'.shapes)
    (spent : ∀ x t, L.token x = some t → t.spent → ∃ t', L'.token x = some t' ∧ t'.spent)
    (bound : ∀ x t, L.token x = some t → t.bound ≠ none → ∃ t', L'.token x = some t' ∧ t'.bound ≠ none)
    (y : K'.y = K.y) (said : K'.said = K.said)
    (total : ∀ π, K'.owed π + K'.shown π + modp (K.sum π).1 = K.owed π + K.shown π + modp (K'.sum π).1) : Tally H F L' K' part := by
  refine ⟨fun π => ?_, y ▸ said ▸ h.held, fun π i rq ct m => ?_, fun x e => y ▸ h.fresh x fun t d => ?_⟩
  · linear_combination h.total π + total π
  · obtain ⟨⟨β, a, b⟩, t, c, d⟩ := h.said π i rq ct (said ▸ m)
    exact ⟨⟨β, shapes β a, b⟩, spent _ t c d⟩
  · by_contra n
    obtain ⟨t', a, b⟩ := bound x t d n
    exact b (e t' a)
theorem sum_update (part : Place → Party G → Share G) (π π' : Place) (i : Party G) (v : Share G) :
    ∑ j, update part π (update (part π) i v) π' j = ∑ j, part π' j + if π' = π then v - part π i else 0 := by
  split_ifs with e
  · subst e
    rw [update_self, sum_update_of_mem (mem_univ i), ← add_sum_erase _ (part π') (mem_univ i), sdiff_singleton_eq_erase]
    abel
  · rw [update_of_ne e, add_zero]
theorem part_ne (part : Place → Party G → Share G) {π π' : Place} {i j : Party G} (v : Share G) (n : (π'.1, π'.2, j) ≠ (π.1, π.2, i)) :
    update part π (update (part π) i v) π' j = part π' j := by
  by_cases e : π' = π
  · subst e; rw [update_self, update_of_ne fun e => n (by rw [e])]
  · rw [update_of_ne e]
/-- A token binds, and its nonce joins the sum. -/
theorem Tally.bind (h : Tally H F L K part) (inv : L.Inv) {π : Place} {i : Party G} {t : Token G} (e : L.token (π.1, π.2, i) = some t)
    (n : t.bound = none) (rq : Request G) (v : Pair) (shapes : L'.shapes = L.shapes)
    (token : L'.token = update L.token (π.1, π.2, i) (some { t with bound := some rq }))
    (y : K'.y = update K.y (π.1, π.2, i) v) (said : K'.said = K.said) (owed : K'.owed = K.owed) (shown : K'.shown = K.shown)
    (sum : K'.sum = update K.sum π (K.sum π + v)) : Tally H F L' K' (update part π (update (part π) i (modp v.1))) := by
  have quiet (θ) : (π, i, θ) ∉ K.said := fun m => by
    obtain ⟨-, u, a, b⟩ := h.said π i θ.1 θ.2 m
    rw [e] at a; cases a
    obtain ⟨-, -, -, -, c, -⟩ := inv.token _ _ e
    exact c b n
  have zero : part π i = 0 := by
    rw [h.held π i quiet, h.fresh _ fun u a => by rw [e] at a; cases a; exact n]; exact modp_zero
  refine ⟨fun π' => ?_, fun π' j q => ?_, fun π' j rq ct m => ?_, fun x a => ?_⟩
  · rw [sum_update, owed, shown, sum, ← add_assoc, h.total]
    split_ifs with c
    · subst c; rw [update_self, zero, sub_zero, Prod.fst_add, modp_add]
    · rw [update_of_ne c, add_zero]
  · rw [y]
    by_cases c : (π'.1, π'.2, j) = (π.1, π.2, i)
    · obtain ⟨rfl, rfl⟩ : π' = π ∧ j = i := by simpa [Prod.ext_iff, and_assoc] using c
      simp only [update_self]
    · rw [part_ne _ _ c, update_of_ne c]; exact h.held π' j (said ▸ q)
  · rw [said] at m
    have c : (π'.1, π'.2, j) ≠ (π.1, π.2, i) := fun c => by
      obtain ⟨rfl, rfl⟩ : π' = π ∧ j = i := by simpa [Prod.ext_iff, and_assoc] using c
      exact quiet _ m
    rw [part_ne _ _ c, shapes, token, update_of_ne c]; exact h.said π' j rq ct m
  · have c : x ≠ (π.1, π.2, i) := fun c => by
      subst c; rw [token, update_self] at a; cases a _ rfl
    rw [token, update_of_ne c] at a
    rw [y, update_of_ne c]; exact h.fresh x a
/-- A signer answers, and hands in its nonce and the term of its share. -/
theorem Tally.answer (h : Tally H F L K part) {π : Place} {i : Party G} {t : Token G} (e : L.token (π.1, π.2, i) = some t)
    (n : ¬ t.spent) {β : Shape G} (m : β ∈ L.shapes) (rid : β.rid = π.1) (rq : Request G) (ct : Bytes) (z : Share G)
    (shapes : L'.shapes = L.shapes) (token : L'.token = update L.token (π.1, π.2, i) (some { t with spent := true }))
    (y : K'.y = K.y) (said : K'.said = (π, i, rq, ct) :: K.said)
    (owed : K'.owed = update K.owed π (K.owed π + (modp (K.y (π.1, π.2, i)).1 + scale (H ct) (lagrange β.S i • F i)) - z))
    (shown : K'.shown = update K.shown π (K.shown π + z)) (sum : K'.sum = K.sum) :
    Tally H F L' K' (update part π (update (part π) i (-scale (H ct) (lagrange β.S i • F i)))) := by
  have quiet (θ) : (π, i, θ) ∉ K.said := fun m => by
    obtain ⟨-, u, a, b⟩ := h.said π i θ.1 θ.2 m
    rw [e] at a; cases a; exact n b
  refine ⟨fun π' => ?_, fun π' j q => ?_, fun π' j rq' ct' m' => ?_, fun x a => ?_⟩
  · rw [sum_update, owed, shown, sum]
    split_ifs with c
    · subst c; rw [update_self, update_self, ← h.total, h.held _ _ quiet]; abel
    · rw [update_of_ne c, update_of_ne c, add_zero, h.total]
  · have c : (π'.1, π'.2, j) ≠ (π.1, π.2, i) := fun c => by
      obtain ⟨rfl, rfl⟩ : π' = π ∧ j = i := by simpa [Prod.ext_iff, and_assoc] using c
      exact q (rq, ct) (said ▸ List.mem_cons_self)
    rw [part_ne _ _ c, y]; exact h.held π' j fun θ m => q θ (said ▸ List.mem_cons_of_mem _ m)
  · rw [said] at m'
    rw [shapes, token]
    rcases List.mem_cons.1 m' with c | old
    · cases c; exact ⟨⟨β, m, rid, by simp only [update_self]⟩, _, update_self .., rfl⟩
    · have c : (π'.1, π'.2, j) ≠ (π.1, π.2, i) := fun c => by
        obtain ⟨rfl, rfl⟩ : π' = π ∧ j = i := by simpa [Prod.ext_iff, and_assoc] using c
        exact quiet (rq', ct') old
      rw [part_ne _ _ c, update_of_ne c]; exact h.said π' j rq' ct' old
  · rw [y]; refine h.fresh x fun u d => ?_
    by_cases c : x = (π.1, π.2, i)
    · subst c; rw [e] at d; cases d; rw [token, update_self] at a; exact a { t with spent := true } rfl
    · rw [token, update_of_ne c] at a; exact a u d
/-- The last response of a place is the sum of its nonces and the term of the key, less the corrupt shares and all that was shown. -/
theorem Tally.last (h : Tally H F L K part) (inv : L.Inv) {π : Place} {i : Party G} {t : Token G} (e : L.token (π.1, π.2, i) = some t)
    (n : ¬ t.spent) {β : Shape G} (fits : L.Fits β) (rid : β.rid = π.1) {rq : Request G} {ct : Bytes}
    (all : ∀ j ∈ (β.S \ G.C).erase i, (π, j, rq, ct) ∈ K.said) {i₀ : Given G} {s : Pair}
    (key : ∑ j ∈ β.S, lagrange β.S j • F j = modp s.1) (share : ∀ j ∈ G.C, i₀.share j = F j) :
    modp (K.y (π.1, π.2, i)).1 + scale (H ct) (lagrange β.S i • F i) + K.owed π =
      modp (Flurry.scale₂ (H ct) s + K.sum π).1 - scale (H ct) (theirs i₀ β) - K.shown π := by
  have only {j u} (d : L.token (π.1, π.2, j) = some u) : j ∈ β.S \ G.C := by
    obtain ⟨b, a, r, c, -⟩ := inv.token _ _ d
    rwa [← fits.2.2.2 b a (r.trans rid.symm)]
  have quiet (θ) : (π, i, θ) ∉ K.said := fun m => by
    obtain ⟨-, u, a, b⟩ := h.said π i θ.1 θ.2 m
    rw [e] at a; cases a; exact n b
  have parts : ∑ j, part π j = modp (K.y (π.1, π.2, i)).1 - ∑ j ∈ (β.S \ G.C).erase i, scale (H ct) (lagrange β.S j • F j) := by
    rw [← sum_subset (subset_univ (β.S \ G.C)) fun j _ c => ?_, ← add_sum_erase _ _ (only e), h.held _ _ quiet, sub_eq_add_neg,
      ← sum_neg_distrib]
    · refine congrArg _ (sum_congr rfl fun j m => ?_)
      obtain ⟨⟨b, a, r, c⟩, -⟩ := h.said _ _ _ _ (all j m)
      rwa [← fits.2.2.2 b a (r.trans rid.symm)]
    · rw [h.held π j fun θ m => ?_, h.fresh _ fun u d => (c (only d)).elim]
      · exact modp_zero
      · obtain ⟨-, u, d, -⟩ := h.said π j θ.1 θ.2 m
        exact c (only d)
  have split : modp s.1 = theirs i₀ β + (lagrange β.S i • F i + ∑ j ∈ (β.S \ G.C).erase i, lagrange β.S j • F j) := by
    rw [← key, add_sum_erase _ (fun j => lagrange β.S j • F j) (only e), ← sum_inter_add_sum_sdiff β.S G.C, theirs]
    exact congrArg (· + _) (sum_congr rfl fun j m => by rw [share j (mem_inter.1 m).2])
  have total := h.total π
  rw [Prod.fst_add, modp_add, show (Flurry.scale₂ (H ct) s).1 = scale (H ct) s.1 from rfl, modp_scale, split, scale_add, scale_add,
    scale_sum, ← total, parts]
  abel
end HelpedWhiteout.Sessions.Total
