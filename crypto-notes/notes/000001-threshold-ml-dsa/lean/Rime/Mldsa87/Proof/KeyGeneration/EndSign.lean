import Rime.Mldsa87.Proof.KeyGeneration.EndSeen
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Mldsa87.Keygen.Ending
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {g₁ : (z : _) → Below T z} {g : (z : _) → Both T z}
  {b : Box' T} {vs : Party G → G.W.identity.VK} {d : Dealt.State T}
theorem ownF_eq (s : Box' T) (a u) : ownF 13 s a u = starOf s a >>= fun _ => up (cell (.own a u)) := by simp [ownF, discard_bind]
theorem bothF_eq (s : Box' T) (a j u) : bothF 13 s a j u = must G.pairs >>= fun _ => got (s.sent a j) >>= fun _ => up (cell (.both a j u)) := by
  simp [bothF, discard_bind]
theorem serves_noDraw (s : Box' T) (i k z) : NoDraw (serves 13 s i k z) := by
  cases z with
  | h x => exact fun _ => trivial
  | f y => exact fun _ => trivial
  | own u => exact noDraw_map _ (ownF_eq s i u ▸ noDraw_optionBind (starOf_noDraw ..) fun _ _ => trivial)
  | pair j u =>
    simp only [serves]; split_ifs
    · exact noDraw_map _ (bothF_eq s _ _ u ▸ noDraw_optionBind (must_noDraw _) fun _ => noDraw_optionBind trivial fun _ _ => trivial)
    · trivial
theorem serves_noDraw' (i : Party G) (k z) : NoDraw (Dealt.serves (T := T) i k z) := by
  cases z with
  | pair j u => simp only [Dealt.serves]; split_ifs; exacts [fun _ => trivial, trivial]
  | _ => exact fun _ => trivial
theorem serves_eq {g₂ g₃} (L : Link g₁ g₂ g₃) {s : Box' T} {i m} (k) (h : Hop.eval g₁ (starOf s i).run = some m)
    (sent : ∀ a j, Honest a → Honest j → a < j → (s.sent a j).isSome) (z) (hz : Barred i z = false) :
    Hop.eval g₁ (serves 13 s i k z) = Hop.eval g₃ (Dealt.serves i k z) := by
  cases z with
  | h x => exact L.s x
  | f y => exact L.f y
  | own u =>
    simp only [serves, ownF_eq, eval_map, eval_optionBind, h, Option.bind_some, up_eval, Option.getD_some]
    exact L.own i u (by cases u <;> first | rfl | cases hz)
  | pair j u =>
    have a : G.pairs ∧ j ≠ i := by cases u <;> first | cases hz | simpa [Barred] using hz
    by_cases e : Honest j
    · have i' := starOf_honest h
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (sent (min i j) (max i j) (by rcases min_choice i j with e' | e' <;> rwa [e'])
        (by rcases max_choice i j with e' | e' <;> rwa [e']) (min_lt_max.2 a.2.symm))
      simp only [serves, Dealt.serves, e, a, bothF_eq, eval_map, eval_optionBind, must_eval.2 a.1, got_eval, hx, Option.bind_some, up_eval,
        Option.getD_some, if_true, ne_eq, not_false_eq_true, and_self, (must_eval (u := ())).2 trivial]
      exact L.both _ _ u (by cases u <;> first | rfl | cases hz)
    · simp [serves, Dealt.serves, e]
theorem request_sim {w} (fit : Fit T C' ld w) (L : Link g₁ (fun z => g (.inl z)) fun z => g (.inr z)) (I : Inv C' ld g₁ g b vs d) (i l free x) :
    Sim C' ld g₁ g vs d (refuse C' ld 13 (merge C' ld b d) (.request i l free x)) (finish C' ld (.request i l free x) (b, vs)) :=
  sim_of I _ fun F F' le => worthO_got_le fun y (h : d.group = some y) => worthO_got_le fun E (hE : d.shares i = some E) =>
    worthO_sure (keyOf_noDraw _ i) fun k e => by
    obtain ⟨rfl, m, hm⟩ := keyOf_eval e
    simp only [finish, worthO_bind, worthO_up, worthO_pure, ran_map, avg_map]
    erw [ran_down]; simp only [Dealt.answer, h, hE, fixed_map, avg_map]
    rw [fixed_via _ (serves_noDraw _ _ _), fixed_via _ (serves_noDraw' _ _), ← I.ks]
    have key := serves_eq L E.2 hm (I.sent (by simp [h]))
    simp only [merge] at key ⊢
    refine Twin.fixed (Twin.of_calls (c := Barred i) (fit.work y ⟨i, d.ks i, E.1⟩ _ x (d.links (i, l))).2) key ?_
    rintro o _ rfl
    have := le (some (o.1, o.2.2)) b { d with links := update d.links (i, l) o.2.1, log := o.2.2.map (i, ·) ++ d.log }
      ⟨I.rho, I.A, I.ok, I.lost, I.won, I.vs, I.ks, I.piece, I.seen, I.image, I.hid, I.shown, I.img, I.sent⟩
    simpa [merge, starImage, h] using this
theorem mem_led {C : PieceSet G} {j : Party G} (h : dealer C = some j) : C ∈ dealtBy j := by
  have : C ∈ pieceSets G := by
    refine List.mem_filterMap.2 ⟨Nat.ofBits fun i : Fin G.n => decide (i ∈ C.1), List.mem_range.2 (Nat.ofBits_lt_two_pow _), ?_⟩
    have : (Finset.univ.filter fun i : Party G => (Nat.ofBits fun i : Fin G.n => decide (i ∈ C.1)).testBit i) = C.1 := by ext i; simp
    simp only [this, C.2, dif_pos]
  simp [dealtBy, this, h]
theorem padsOf_noDraw (V) (l : Listing G) : NoDraw (padsOf (T := T) V l) :=
  noDraw_each fun j => by cases l j; exacts [trivial, fun _ => trivial]
theorem showSi_sim {w} (fit : Fit T C' ld w) (L : Link g₁ (fun z => g (.inl z)) fun z => g (.inr z)) (I : Inv C' ld g₁ g b vs d) (l) :
    Sim C' ld g₁ g vs d (refuse C' ld 13 (merge C' ld b d) (.showSi l)) (finish C' ld (.showSi l) (b, vs)) :=
  sim_of I _ fun F F' le => worthO_got_le fun y h => worthO_must_le fun m => by
    obtain ⟨⟨V, ims, r⟩, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨⟨E, hE⟩, l₁, l₂⟩ := I.image _ hx
    have hi := I.hid m.1
    simp only [siOf, Nat.reduceLeDiff, if_true]; rw [LawfulMonad.bind_assoc]
    refine worthO_sure (starOf_noDraw ..) fun _ _ => ?_
    simp only [finish, hx, worthO_bind, worthO_up, worthO_pure, ran_bind, ran_side, fixed_eval _ (padsOf_noDraw V l), PMF.pure_map, PMF.pure_bind,
      fixed_eval _ (show NoDraw (cell (T := T) .si) from fun _ => trivial), avg_pure]
    erw [ran_down]; simp only [Dealt.answer, hE, hi, fixed_pure, PMF.pure_bind, ran_pure, avg_pure, Option.getD_some]
    have t : starImage d = image d.A E.2 := by simp [starImage, hE]
    have k : (dealtBy ld).idxOf C' < ims.length := l₁ ▸ List.idxOf_lt_length_of_mem (mem_led fit.lead)
    refine le_trans (le_of_eq ?_) (le _ _ _ ⟨I.rho, I.A, I.ok, I.lost, I.won, I.vs, I.ks, hE ▸ I.piece, I.seen, ?_, by simp,
      fun _ => ⟨_, l, _, rfl, rfl, m.2, rfl, by simp [starImage], fun C => ?_⟩, fun y hy => by simpa [hi] using I.img y hy, I.sent⟩)
    · simp only [merge, hx, t, hE, starImage, Option.map_some, List.set_set]
      rw [show Hop.eval g₁ (cell .si) = Hop.eval (fun z => g (.inl z)) (cell .si) from L.rest _ rfl]
    · rintro _ ⟨⟩; exact ⟨⟨E, rfl⟩, by simpa using l₁, l₂⟩
    · by_cases e : C = C'
      · subst e; simp [fit.lead, k]
      · rw [update_of_ne e]
        split_ifs with e'
        · have : (dealtBy ld).idxOf C' ≠ (dealtBy ld).idxOf C := fun q => e ((List.idxOf_inj (mem_led fit.lead)).1 q).symm
          simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne this]
        · rfl
end Rime.Mldsa87.Keygen.Ending
