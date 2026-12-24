import Rime.Estimates.Repair.Proof.KeyGeneration.ShellFourBytes
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellFourOps
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellRunAct
open Common.Hop
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Still.Keygen.Shell.Four
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Shell.On
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld i : Party G} {b : Box' T}
def seedHeld (g : (z : Ora T ⊕ Cell G) → Below T z) (i : Party G) (rs : Dig) (got : Party G → List Key) (C : PieceSet G) : Key :=
  (dealer C).elim 0 fun j => if j = i then at' g (.dealDraw rs (.seed C)) else (got j).getD ((sent j i).idxOf C) 0
variable {rs : Dig} {got : Party G → List Key}
theorem secret_seed {C : PieceSet G} (h : C ∈ held i) : (secretOf (plainly g) i rs got).getD ((held i).idxOf C) 0 = seedHeld g i rs got C := by
  rw [secretOf, List.getD_eq_getElem?_getD, map_at _ h]; rfl
theorem secret_le : (secretOf (plainly g) i rs got).length ≤ G.width := by
  have := List.length_filter_le (fun C : PieceSet G => decide (i ∉ C.1)) (pieceSets G)
  unfold secretOf Setting.width; simp only [List.length_map, held]; omega
theorem unbox_box {gid y} (h : Hop.eval (reads g i) (unbox (T := T) 0 gid (number i) (boxOf (reads g i) i 0 gid (flat (secretOf (plainly g) i rs got)))).run
    = some y) : keys y = secretOf (plainly g) i rs got := by
  rw [eval_unbox] at h
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
  rw [← Option.some.inj h, boxOf, xor_twice _ _ (by rw [flat_length, B.bytes, List.length_ofFn]; exact Nat.mul_le_mul_left _ secret_le), keys_flat]
theorem text_sign {m σ rs V x gid n y} (o : Open b) (a : On.Has g b m σ rs)
    (h : sigOf (reads g i) 0 "certify" (at' g (.certify gid n y)) (at' g (.draw σ V .sig)) = some x) :
    wr g C' ld (text i m do identitySign 0 "certify" (← H (.certify gid n y)) (← H (.draw 0 V .sig))) b = some (x, b) := by
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h
  change G.W.identity.sign (G.W.identity.gen (g (.inr (.seed i .host)))).2 _ _ _ = _ at h1
  change G.W.identity.verify (G.W.identity.gen (g (.inr (.seed i .host)))).1 _ _ _ = _ at h2
  rw [text_bind, wr_then (text_H (x := .certify gid n y) trivial), text_bind, wr_then (text_sig o a 0 V), identitySign, text_bind, wr_then (text_host o _), text_bind,
    wr_then ((text_pub (pub_need _) i).trans (congrArg (Option.map _) h1)), text_bind,
    wr_then ((text_pub (pub_test _) i).trans (by rw [eval_test, if_pos h2]; rfl))]
  rfl
def keptOf (g : (z : Ora T ⊕ Cell G) → Below T z) (C' : PieceSet G) (i : Party G) (rs : Dig) (got : Party G → List Key) (C : PieceSet G) : Key :=
  if C ∈ held i ∧ C ∉ cover C' then seedHeld g i rs got C else 0
theorem run_four {R : Run G} {p : Description G} {σ V₂ V₃ rho sid e₃ mine e s' got' h x c ims y E} (o : Open b) (st : b.star = some R.ms)
    (hm : ∀ a, Honest a → (b.made (R.ms a)).isSome) (hi : Honest i) (a : On.Has g b (R.ms i) σ rs)
    (hc : C' ∈ cover C') (hcov : ∀ C ∈ cover C', G.W.C ⊆ C.1)
    (t : Test₄ (plainly g) i V₂ e₃ mine e) (sh : R.shown) (h0 : ∀ e' ∈ R.e₄, e' = e)
    (h1 : b.image = some (V₂, ims, y)) (h2 : b.listed = some fun j => (e₃ j).images) (h3 : b.si = some ((e ld).getD 0))
    (P : Public G) (hP : P = publicOf (plainly g) V₂ rho sid e₃ e) (h4 : ∀ y ∈ b.img, y = P.img)
    (h5 : b.piece = some (some E)) (h6 : b.seen = some (c, rho, sid, g (.inl (.a rho))))
    (rsC : PieceSet G → Dig) (h7 : Hop.eval (reads g i) (piece (T := T) (at' g (.dealDraw (rsC C') (.seed C'))) sid C').run = some E)
    (h8 : ∀ C ∈ held i, C ∈ cover C' → ∃ a σa, dealer C = some a ∧ Honest a ∧ On.Has g b (R.ms a) σa (rsC C) ∧
      seedHeld g i rs got C = at' g (.dealDraw (rsC C) (.seed C)))
    (h8' : ∀ C ∈ held i, C ∉ cover C' → seedHeld g i rs got' C = seedHeld g i rs got C)
    (ld' : Loads (reads g i) P i (secretOf (plainly g) i rs got) h) (V gid : Dig) (hV : V = view₄ (plainly g) V₃ e)
    (hg : gid = gidOf (plainly g) p V P) (bx : Box) (hb : bx = boxOf (reads g i) i 0 gid (flat (secretOf (plainly g) i rs got)))
    (g1 : b.shares i = none) (g2 : (i, gid) ∉ b.macs ∧ ∀ c ∈ b.closed, c.1 ≠ i) (g3 : (i, bx.2) ∉ b.pads)
    (g4 : ∀ C ∈ held i, C ∉ cover C' → ∀ z ∈ b.seeds, z.1 = C → z.2 = seedHeld g i rs got C)
    (sg : sigOf (reads g i) 0 "certify" (at' g (.certify gid (number i) bx)) (at' g (.draw σ V .sig)) = some x) :
    ∃ k, (∀ j, ¬ Honest j → k j = h.pairKeys j) ∧
    wr g C' ld (onRun C' ld p i (R.ms i) R (.four 0 0 V₂ V₃ rho sid e₃ s' got' mine) (.four e)) b =
      some ((.certification V P (bx, x), none, { R with
          e₄ := e, sealed := update R.sealed i (some (gid, V, P, bx)), kept := update R.kept i (keptOf g C' i rs got) }), { b with
        img := some P.img, shares := update b.shares i (some (h.E, k)),
        seeds := b.seeds ++ ((held i).filter (· ∉ cover C')).map (fun C => (C, seedHeld g i rs got C)), closed := (i, gid, bx.2) :: b.closed }) := by
  have hs : P.sid = sid := by rw [hP]; rfl
  have hlead (C : PieceSet G) (hC : C ∈ held i) : ∃ j, dealer C = some j := Option.isSome_iff_exists.1 (t.2.2.2 C hC)
  have hseed (C : PieceSet G) (hC : C ∈ held i) : h.seed C = seedHeld g i rs got C := by
    have hn : i ∉ C.1 := of_decide_eq_true (List.mem_filter.1 hC).2
    rw [ld'.seed C, if_neg hn, secret_seed hC]
  let v (C : PieceSet G) : Key × Pair := if C = C' then (0, 0) else if C ∈ cover C' then (0, h.E C) else (seedHeld g i rs got C, h.E C)
  have vx (C) : ((held i).map v).getD ((held i).idxOf C) 0 = if C ∈ held i then v C else 0 := by
    split_ifs with k
    · rw [List.getD_eq_getElem?_getD, map_at _ k]; rfl
    · rw [List.getD_eq_getElem?_getD, List.idxOf_eq_length k, List.getElem?_eq_none (by simp)]; rfl
  have v1 (C) : (((held i).map v).getD ((held i).idxOf C) 0).1 = keptOf g C' i rs got C := by
    rw [vx]; unfold keptOf
    by_cases k : C ∈ held i
    · rw [if_pos k]
      by_cases c : C ∈ cover C'
      · rw [if_neg (fun x : C ∈ held i ∧ C ∉ cover C' => x.2 c)]; simp only [v]; split_ifs <;> rfl
      · have n : C ≠ C' := fun e => c (e ▸ hc)
        rw [if_pos ⟨k, c⟩]; simp only [v, if_neg n, if_neg c]
    · rw [if_neg k, if_neg (fun x : C ∈ held i ∧ C ∉ cover C' => k x.1)]; rfl
  have v2 (C) (hC : C ∈ held i) (k : C ≠ C') : (((held i).map v).getD ((held i).idxOf C) 0).2 = h.E C := by
    rw [vx, if_pos hC]; simp only [v, if_neg k]; split_ifs <;> rfl
  let kf (j : Party G) : Key := if Honest j then 0 else
    at' g (.partyKey sid {i, j} ((common i j).map fun C => (((held i).map v).getD ((held i).idxOf C) 0).1))
  have kg (j : Party G) : ((parties G).map kf).getD j 0 = kf j := by simp [parties]
  refine ⟨fun j => ((parties G).map kf).getD j 0, fun j n => ?_, ?_⟩
  · beta_reduce; rw [kg]; simp only [kf, if_neg n]
    have ji : j ≠ i := fun e => n (e ▸ hi)
    rw [ld'.pair j, if_neg ji, hs]
    refine congrArg (fun l => at' g (.partyKey sid {i, j} l)) (List.map_congr_left fun C hC => ?_)
    have hC' := List.mem_filter.1 hC
    have cn : C ∉ cover C' := fun c => of_decide_eq_true hC'.2 (hcov C c (by simpa [Honest] using n))
    rw [v1, keptOf, if_pos ⟨hC'.1, cn⟩, hseed C hC'.1]
  have xs (b₁ : Box' T) (o : Open b₁) (a : On.Has g b₁ (R.ms i) σ rs) (st₁ : b₁.star = some R.ms)
      (se : b₁.seen = some (c, rho, sid, g (.inl (.a rho)))) (hm₁ : b₁.made = b.made) (hp₁ : b₁.pid = b.pid) :
      wr g C' ld ((held i).mapM fun C => if C = C' then pure (0, 0) else if C ∈ cover C' then do
        let k : Key × Dig ← OptionT.mk (call (Op.ident C)); (fun E => (0, E.2)) <$> text i (R.ms i) (pieceTries k.1 sid C (List.finRange 64))
      else text i (R.ms i) do
        let x ← match dealer C with
          | some j => if j = i then H (.dealDraw 0 (.seed C)) else pure ((got' j).getD ((sent j i).idxOf C) 0)
          | none => failure
        pure (x, (← piece x sid C).2)) b₁ = some ((held i).map v, b₁) := wr_mapM fun C hC => by
    by_cases k : C = C'
    · simp only [v, if_pos k]; rfl
    by_cases cc : C ∈ cover C'
    · obtain ⟨a', σa, hl, ha', has, hsd⟩ := h8 C hC cc
      have has₁ : On.Has g b₁ (R.ms a') σa (rsC C) := by unfold On.Has at has ⊢; rw [hm₁, hp₁]; exact has
      obtain ⟨r, e⟩ := ld'.piece C hC
      rw [hseed C hC, hsd, hs] at e
      simp only [v, if_neg k, if_pos cc]
      rw [wr_then (op_ident (C := C) o cc hl has₁ st₁ ha' se), if_neg k, wr_map, text_pub (pub_tries ..) i]
      rw [piece, eval_optionBind, eval_H, Option.bind_some] at e
      rw [show reads g i (.h (.pieceKey (at' g (.dealDraw (rsC C) (.seed C))) sid C)) = at' g (.pieceKey (at' g (.dealDraw (rsC C) (.seed C))) sid C) from
        reads_pub trivial] at e
      simp only [e, Option.map_some]
    · have e8 := h8' C hC cc
      obtain ⟨r, e⟩ := ld'.piece C hC
      rw [hseed C hC, hs, ← e8] at e
      obtain ⟨j, hj⟩ := hlead C hC
      simp only [v, if_neg k, if_neg cc]; rw [← e8]
      simp only [seedHeld, hj, Option.elim_some] at e ⊢
      split_ifs at e ⊢
      · rw [text_bind, wr_then (text_seed o a 0 cc), text_bind, wr_then ((text_pub (pub_piece ..) i).trans (congrArg (Option.map _) e))]; rfl
      · rw [pure_bind, text_bind, wr_then ((text_pub (pub_piece ..) i).trans (congrArg (Option.map _) e))]; rfl
  have hE : (if i ∈ C'.1 then fun C => (((held i).map v).getD ((held i).idxOf C) 0).2
      else update (fun C => (((held i).map v).getD ((held i).idxOf C) 0).2) C' E.2) = h.E := by
    funext C
    have m : C' ∈ held i ↔ i ∉ C'.1 := by simp [held, mem_parts]
    by_cases k : C = C'
    · rw [k]; split_ifs with k'
      · dsimp only; rw [vx, if_neg (mt m.1 (not_not.2 k')), ld'.off _ (mt m.1 (not_not.2 k'))]; rfl
      · rw [update_self]
        obtain ⟨a', σa, hl, ha', has, hsd⟩ := h8 C' (m.2 k') hc
        obtain ⟨r, e⟩ := ld'.piece C' (m.2 k')
        rw [hseed C' (m.2 k'), hsd, hs, h7] at e; exact congrArg Prod.snd (Option.some.inj e)
    · have : (((held i).map v).getD ((held i).idxOf C) 0).2 = h.E C := by
        by_cases n : C ∈ held i
        · exact v2 C n k
        · rw [vx, if_neg n, ld'.off C n]; rfl
      split_ifs
      · exact this
      · rw [update_of_ne k]; exact this
  have hz : (held i).map (fun C => if C ∈ cover C' then at' g (.dealDraw (rsC C) (.seed C)) else (((held i).map v).getD ((held i).idxOf C) 0).1) =
      secretOf (plainly g) i rs got := by
    unfold secretOf
    refine List.map_congr_left fun C hC => ?_
    show _ = seedHeld g i rs got C
    split_ifs with cc
    · obtain ⟨a', σa, hl, ha', has, hsd⟩ := h8 C hC cc; exact hsd.symm
    · rw [v1, keptOf, if_pos ⟨hC, cc⟩]
  have kk : (fun C => (((held i).map v).getD ((held i).idxOf C) 0).1) = keptOf g C' i rs got := funext v1
  have ss : ((held i).filter (· ∉ cover C')).map (fun C => (C, (((held i).map v).getD ((held i).idxOf C) 0).1)) =
      ((held i).filter (· ∉ cover C')).map (fun C => (C, seedHeld g i rs got C)) := List.map_congr_left fun C hC => by
    have hC' := List.mem_filter.1 hC; rw [v1, keptOf, if_pos ⟨hC'.1, of_decide_eq_true hC'.2⟩]
  rw [← kk, ← ss]
  simp only [onRun]
  rw [wr_then ((text_pub (pub_test _) i).trans (by rw [eval_test, if_pos t.1]; rfl)), if_neg (not_not.2 sh), wr_then (wr_keep h0 _),
    wr_then (op_opened o t h1 h2 h3 (by rw [hP] at h4; exact h4)),
    wr_then ((text_pub (pub_view ..) i).trans (by rw [eval_view]; rfl)), text_bind, LawfulMonad.bind_assoc, wr_then (text_H (x := .description p) trivial), text_bind,
    LawfulMonad.bind_assoc, wr_then (text_H (x := .publicValues _) trivial), wr_then (text_H (x := .group ..) trivial)]
  refine (wr_then (xs _ (by exact o) (by exact a) (by exact st) (by exact h6) (by rfl) (by rfl))).trans ?_
  rw [wr_then (wr_mapM (v := kf) fun j _ => by simp only [kf]; split_ifs; exacts [rfl, text_H (x := .partyKey ..) trivial])]
  subst hP hV hg
  subst hb
  refine (wr_then (a := ()) ((wr_map _ _ _).trans (congrArg (Option.map _) (op_load (E' := h.E) (by exact o) (by exact h5) rfl (by exact h6)
    (by exact ⟨hi, g1⟩) hE (by exact ⟨ld'.image, ld'.check⟩) fun y hy z hz e => ?_)))).trans ?_
  · obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hy
    have hC' := List.mem_filter.1 hC
    have cn : C ∉ cover C' := of_decide_eq_true hC'.2
    rw [v1, keptOf, if_pos ⟨hC'.1, cn⟩]; exact g4 C hC'.1 cn z hz e
  refine (wr_then (op_close (seed := fun C => (((held i).map v).getD ((held i).idxOf C) 0).1) (rsC := rsC) (by exact o) (by exact st)
    (by simp [h6]) (by exact hm) hi (fun C hC cc => ?_) (by exact g2) (z := flat (secretOf (plainly g) i rs got)) (by rw [hz])
    (by exact g3))).trans (wr_then (text_sign (by exact o) (by exact a) (by exact sg)))
  obtain ⟨a', σa, hl, -, has, -⟩ := h8 C hC cc; exact ⟨σa, by rw [hl]; exact has⟩
end Rime.Estimates.Repair.Still.Keygen.Shell.Four
