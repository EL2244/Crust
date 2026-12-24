import RimeCapped.Keygen.Proof.ShellFourBytes
import RimeCapped.Keygen.Proof.ShellFourOps
open Common.Hop
noncomputable section
set_option linter.unusedSimpArgs false
namespace RimeCapped.Keygen.Hops.Shell.Four
open Classical Finset Function Shared.Games Shared.GamesRime Common RimeCapped.Keygen.Hops.Shell.On
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld i : Party G} {b : Box' T}
def seedAt (g : (z : Ora T ⊕ Cell G) → Below T z) (i : Party G) (rs : Dig) (got : Party G → List Key) (C : PieceSet G) : Key :=
  (dealer C).elim 0 fun j => if j = i then at' g (.dealDraw rs (.seed C)) else (got j).getD ((sent j i).idxOf C) 0
variable {rs sid : Dig} {s : Party G → Dig} {got : Party G → List Key}
theorem seedOf_eq (C : PieceSet G) : seedOf (reads g i) i rs got C = seedAt g i rs got C := rfl
theorem keys_length : (keysOf (reads g i) i rs s).length = 1 + if G.pairs then G.n - 1 else 0 := by
  unfold keysOf; split_ifs <;> simp only [List.length_cons, List.length_map, others_length, List.length_nil] <;> omega
theorem held_length : (heldOf (reads g i) i rs sid got).length = (held i).length := List.length_map _
theorem secret_root : (keys (secretOf (reads g i) i rs sid s got)).getD 0 0 = at' g (.dealDraw rs .root) := by
  rw [secretOf, keys_packed _ _ _ (by rw [List.length_append, keys_length]; omega)]; rfl
theorem secret_seed {C : PieceSet G} (h : C ∈ held i) : (keys (secretOf (reads g i) i rs sid s got)).getD
    (1 + (if G.pairs then G.n - 1 else 0) + (held i).idxOf C) 0 = seedAt g i rs got C := by
  have l := List.idxOf_lt_length_of_mem h
  rw [secretOf, keys_packed _ _ _ (by rw [List.length_append, keys_length, List.length_map, held_length]; omega), List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [keys_length]; omega), keys_length, Nat.add_sub_cancel_left, heldOf, List.map_map, map_at _ h]; rfl
theorem secret_draw {C : PieceSet G} (h : C ∈ held i) : (secretOf (reads g i) i rs sid s got).getD (32 * secretLength i + (held i).idxOf C) 0 =
    (numberOf (reads g i) (seedAt g i rs got C) sid C).castLE (by decide) := by
  have := tail_packed (keysOf (reads g i) i rs s) (heldOf (reads g i) i rs sid got) ((held i).idxOf C)
  rw [List.length_append, keys_length, List.length_map, held_length] at this
  rw [secretOf, secretLength, this, heldOf, map_at _ h]; rfl
theorem secret_pair {j : Party G} (k : G.pairs) (h : j ≠ i) :
    (keys (secretOf (reads g i) i rs sid s got)).getD (1 + (others i).idxOf j) 0 = at' g (.pairKey (s j)) := by
  have m : j ∈ others i := by simpa [others] using h
  have l := List.idxOf_lt_length_of_mem m
  rw [secretOf, keys_packed _ _ _ (by rw [List.length_append, keys_length, if_pos k, ← others_length i]; omega), keysOf, if_pos k,
    List.getD_eq_getElem?_getD, Nat.add_comm, List.cons_append, List.getElem?_cons_succ,
    List.getElem?_append_left (by simpa using l), map_at _ m]; rfl
theorem secret_le : (secretOf (reads g i) i rs sid s got).length ≤ 33 * G.width := by
  have := List.length_filter_le (fun C : PieceSet G => decide (i ∉ C.1)) (pieceSets G); have := i.2
  rw [secretOf, packed_length, keys_length, held_length]; unfold Setting.width held; split_ifs <;> omega
theorem unbox_box {gid y} (h : Hop.eval (reads g i) (unbox (T := T) 0 gid (number i) (boxOf (reads g i) i 0 gid (secretOf (reads g i) i rs sid s got))).run
    = some y) : y = secretOf (reads g i) i rs sid s got := by
  rw [eval_unbox] at h
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
  rw [← Option.some.inj h, boxOf, xor_twice _ _ (by rw [B.bytes, List.length_ofFn]; exact secret_le)]
theorem found_piece {P : Public G} {h : Held G} (hs : P.sid = sid) (fd : Found (reads g i) i rs sid got)
    (ld' : Loads (reads g i) P i (secretOf (reads g i) i rs sid s got) h) {C : PieceSet G} (hC : C ∈ held i) :
    ∃ y, Hop.eval (reads g i) (piece (T := T) (seedAt g i rs got C) sid C).run = some y ∧ y.2 = h.E C ∧
      numberOf (reads g i) (seedAt g i rs got C) sid C = y.1.1 := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (fd C hC)
  rw [seedOf_eq] at e
  have n : numberOf (reads g i) (seedAt g i rs got C) sid C = y.1.1 := by rw [numberOf, e]; rfl
  have := ld'.piece C hC
  rw [secret_seed hC, secret_draw hC, hs, n, piece_at e] at this
  exact ⟨y, e, Option.some.inj this, n⟩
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
theorem run_four {R : Run G} {p : Description G} {σ σ' rs' V₂ V₃ rho e₃ mine e s' got' h x c ims y E} (o : Open b) (st : b.star = some R.ms)
    (hi : Honest i) (hl : Honest ld) (a : On.Has g b (R.ms i) σ rs) (a' : On.Has g b (R.ms ld) σ' rs')
    (t : Test₄ (plainly g) i V₂ e₃ mine e) (sh : R.shown) (h0 : ∀ e' ∈ R.e₄, e' = e)
    (h1 : b.image = some (V₂, ims, y)) (h2 : b.listed = some fun j => (e₃ j).images) (h3 : b.si = some ((e ld).getD 0))
    (P : Public G) (hP : P = publicOf (plainly g) V₂ rho sid e₃ e) (h4 : ∀ y ∈ b.img, y = P.img)
    (h5 : b.piece = some (some E)) (h6 : b.seen = some (c, rho, sid, g (.inl (.a rho))))
    (h7 : Hop.eval (reads g i) (piece (T := T) (at' g (.dealDraw rs' (.seed C'))) sid C').run = some E)
    (h8 : ∀ C ∈ held i, if C = C' then seedAt g i rs got C = at' g (.dealDraw rs' (.seed C')) else seedAt g i rs got' C = seedAt g i rs got C)
    (h9 : ∀ j, j ≠ i → if Honest j then eo g (pairKeyOf 0 b (min i j) (max i j)) = some (at' g (.pairKey (s j))) else s' j = s j)
    (fd : Found (reads g i) i rs sid got) (ld' : Loads (reads g i) P i (secretOf (reads g i) i rs sid s got) h) (V gid : Dig) (hV : V = view₄ (plainly g) V₃ e)
    (hg : gid = gidOf (plainly g) p V P) (bx : Box) (hb : bx = boxOf (reads g i) i 0 gid (secretOf (reads g i) i rs sid s got))
    (g1 : b.shares i = none) (g2 : (i, gid) ∉ b.macs ∧ ∀ c ∈ b.closed, c.1 ≠ i) (g3 : (i, bx.2) ∉ b.pads)
    (sg : sigOf (reads g i) 0 "certify" (at' g (.certify gid (number i) bx)) (at' g (.draw σ V .sig)) = some x) :
    ∃ k, (∀ j, ¬ Honest j → k j = h.pairKeys j) ∧
    wr g C' ld (onRun C' ld p i (R.ms i) R (.four 0 0 V₂ V₃ rho sid e₃ s' got' mine) (.four e)) b =
      some ((.certification V P (bx, x), none, { R with e₄ := e, sealed := update R.sealed i (some (gid, V, P, bx)) }),
        { b with img := some P.img, shares := update b.shares i (some (h.E, k)), closed := (i, gid, bx.2) :: b.closed }) := by
  let kf (j : Party G) : Key := if G.pairs ∧ ¬ Honest j then at' g (.pairKey (s' j)) else 0
  have kg (j : Party G) : ((parties G).map kf).getD j 0 = kf j := by simp [parties]
  have kk (j) (n : ¬ Honest j) : j ≠ i := fun e => n (e ▸ hi)
  refine ⟨fun j => ((parties G).map kf).getD j 0, fun j n => ?_, ?_⟩
  · have := h9 j (kk j n); rw [if_neg n] at this
    beta_reduce; rw [kg, ld'.pair]; by_cases k : G.pairs = true
    · rw [if_pos ⟨k, kk j n⟩, secret_pair k (kk j n)]; simp only [kf]; rw [if_pos ⟨k, n⟩, this]
    · simp [kf, k]
  let v (C : PieceSet G) : (Key × Fin 64) × Pair :=
    if C = C' then 0 else ((seedAt g i rs got C, numberOf (reads g i) (seedAt g i rs got C) sid C), h.E C)
  have vx (C) : ((held i).map v).getD ((held i).idxOf C) 0 = if C ∈ held i then v C else 0 := by
    split_ifs with k
    · rw [List.getD_eq_getElem?_getD, map_at _ k]; rfl
    · rw [List.getD_eq_getElem?_getD, List.idxOf_eq_length k, List.getElem?_eq_none (by simp)]; rfl
  have hs : P.sid = sid := by rw [hP]; rfl
  have xs (b₁ : Box' T) (o : Open b₁) (a : On.Has g b₁ (R.ms i) σ rs) : wr g C' ld ((held i).mapM fun C => if C = C' then pure 0 else text i (R.ms i) do
      let x ← match dealer C with
        | some j => if j = i then H (.dealDraw 0 (.seed C)) else pure ((got' j).getD ((sent j i).idxOf C) 0)
        | none => failure
      let y ← piece x sid C; pure ((x, y.1.1), y.2)) b₁ = some ((held i).map v, b₁) := wr_mapM fun C hC => by
    by_cases k : C = C'
    · simp only [v, if_pos k]; rfl
    have e8 := h8 C hC; rw [if_neg k] at e8
    obtain ⟨y, e, e1, e2⟩ := found_piece hs fd ld' hC
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (t.2.2.2 C hC)
    simp only [v, if_neg k]; rw [e2, ← e1]; rw [← e8] at e ⊢
    simp only [seedAt, hj, Option.elim_some] at e ⊢
    split_ifs at e ⊢
    · rw [text_bind, wr_then (text_seed o a 0 k), text_bind, wr_then ((text_pub (pub_piece ..) i).trans (congrArg (Option.map _) e))]; rfl
    · rw [pure_bind, text_bind, wr_then ((text_pub (pub_piece ..) i).trans (congrArg (Option.map _) e))]; rfl
  have hE : (if i ∈ C'.1 then fun C => (((held i).map v).getD ((held i).idxOf C) 0).2
      else update (fun C => (((held i).map v).getD ((held i).idxOf C) 0).2) C' E.2) = h.E := by
    funext C; simp only [vx]
    have m : C' ∈ held i ↔ i ∉ C'.1 := by simp [held, mem_parts]
    by_cases k : C = C'
    · subst k; split_ifs with k
      · simp only [if_neg (mt m.1 (not_not.2 k)), ld'.off _ (mt m.1 (not_not.2 k))]; rfl
      · obtain ⟨y, e, e1, -⟩ := found_piece hs fd ld' (m.2 k)
        have e8 := h8 _ (m.2 k); rw [if_pos rfl] at e8
        rw [e8, h7] at e; rw [update_self, Option.some.inj e, e1]
    · have : (if C ∈ held i then v C else 0).2 = h.E C := by
        split_ifs with n
        · simp only [v, if_neg k]
        · rw [ld'.off C n]; rfl
      split_ifs
      · exact this
      · rw [update_of_ne k]; exact this
  simp only [onRun]
  rw [wr_then ((text_pub (pub_test _) i).trans (by rw [eval_test, if_pos t.1]; rfl)), if_neg (not_not.2 sh), wr_then (wr_keep h0 _),
    wr_then (op_opened o t h1 h2 h3 (by rw [hP] at h4; exact h4)),
    wr_then ((text_pub (pub_view ..) i).trans (by rw [eval_view]; rfl)), text_bind, LawfulMonad.bind_assoc, wr_then (text_H (x := .description p) trivial), text_bind, LawfulMonad.bind_assoc,
    wr_then (text_H (x := .publicValues _) trivial), wr_then (text_H (x := .group ..) trivial),
    wr_then (wr_mapM (v := kf) fun j _ => by simp only [kf]; split_ifs; exacts [text_H (x := .pairKey _) trivial, rfl])]
  refine (wr_then (xs _ (by exact o) (by exact a))).trans ?_
  subst hP hV hg
  subst hb
  refine (wr_then (a := ()) ((wr_map _ _ _).trans (congrArg (Option.map _) (op_load (E' := h.E) (by exact o) (by exact h5) rfl (by exact h6)
    (by exact ⟨hi, g1⟩) hE (by exact ld'.image))))).trans ?_
  refine (wr_then (op_close (u := fun j => at' g (.pairKey (s j))) (v := fun C => (seedAt g i rs got C, numberOf (reads g i) (seedAt g i rs got C) sid C))
    (E := E) (by exact o) (by exact st) (by exact h5) hi hl (by exact a)
    (by exact a') (by exact g2) (fun pr j n => ?_) (fun C hC => ?_) rfl (by exact g3))).trans
    (wr_then (text_sign (by exact o) (by exact a) (by exact sg)))
  · have := h9 j n
    split_ifs at this ⊢ with k
    · exact this
    · rw [kg]; simp only [kf]; rw [if_pos ⟨pr, k⟩, this]
  · have := h8 C hC
    rw [vx, if_pos hC]; simp only [v]; split_ifs at this ⊢ with k
    · subst k; rw [this, numberOf, h7]; rfl
    · rfl
end RimeCapped.Keygen.Hops.Shell.Four
