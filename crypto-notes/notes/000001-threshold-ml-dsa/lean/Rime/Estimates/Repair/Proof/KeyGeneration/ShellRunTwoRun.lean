import Rime.Estimates.Repair.Proof.KeyGeneration.ShellRunAct
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellRunTwo
open Common Common.Hop
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Still.Keygen.Shell.On
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {α β : Type}
  {s b : Box' T} {R : Run G} {ms : Party G → ℕ} {a : Party G} {σs rss : Party G → Dig} {V₁ V₂ : Dig} {c : Party G → Key} {rho : Key}
  {sid : Dig} {e : Party G → SecondEntry G}
theorem wr_if {c : Prop} [Decidable c] {x y : W T α} {r} (h : c → wr g C' ld x b = r) (h' : ¬ c → wr g C' ld y b = r) :
    wr g C' ld (if c then x else y) b = r := by split_ifs with k; exacts [h k, h' k]
structure AtThird (g : (z : Ora T ⊕ Cell G) → Below T z) (C' : PieceSet G) (ld : Party G) (s : Box' T) (ms : Party G → ℕ) (a : Party G)
    (σs rss : Party G → Dig) (V₁ : Dig) (c : Party G → Key) (rho : Key) (sid : Dig) (e : Party G → SecondEntry G) : Prop where
  o : Open s
  lead : dealer C' = some ld
  self : C' ∈ cover C'
  sub : ∀ C ∈ cover C', ∀ j, ¬ Honest j → j ∈ C.1
  star : s.star = some ms
  ha : Honest a
  inj : ∀ a b, Honest a → Honest b → ms a = ms b → a = b
  has : ∀ j, Honest j → Has g s (ms j) (σs j) (rss j)
  kem : ∀ j, Honest j → s.kem (ms j) = some V₁
  ek : ∀ j, Honest j → (G.W.kem.gen (at' g (.draw (σs j) V₁ .kem))).1 = (e j).ek
  seen : s.seen = some (c, rho, sid, g (.inl (.a rho)))
  ld : a = ld → s.piece = none ∧ s.image = none
def keptAt (g : (z : Ora T ⊕ Cell G) → Below T z) (a : Party G) (σ V₂ : Dig) (e : Party G → SecondEntry G) (j : Party G) :
    G.W.kem.CT × Key × Dig := ((encOf (reads g a) σ V₂ j (e j).ek).1, (encOf (reads g a) σ V₂ j (e j).ek).2, V₂)
theorem rest_bad (h : AtThird g C' ld s ms a σs rss V₁ c rho sid e) {j : Party G} (hj : ¬ Honest j) (rs : Dig) :
    restAt g C' rs a j = payloadOf (reads g a) rs a j := by
  refine List.map_congr_left fun C hC => if_neg fun k => ?_
  exact (List.mem_filter.1 hC).2 |> fun t => by simpa using (decide_eq_true_iff.1 t) (h.sub C k j hj)
theorem two_out (h : AtThird g C' ld s ms a σs rss V₁ c rho sid e) (hs : ∀ j, s.sent a j = none) (ht : s.taken = []) (V₂ : Dig) :
    wr g C' ld (((above a).zip ((above a).map (restAt g C' (rss a) a))).mapM fun (j, y) => if Honest j then
        (fun r : Parcel G × Dig => (r.1, r.2, (0 : Dig))) <$> OptionT.mk (call (Op.send a j V₂ y))
      else text a (ms a) do
        let (ct, key) := G.W.kem.enc (e j).ek (← H (.draw 0 V₂ (.m (number j) (e j).ek)))
        let s ← H (.pair key V₂ (number a) (number j) ct); let x := hide y (← H (.pad s))
        pure ((ct, x), ← H (.tag s x), ← H (.give s))) s =
    some ((above a).map (outV g a (σs a) (rss a) V₂ e), { s with
      sent := update s.sent a fun j => if j ∈ above a ∧ Honest j then some (keptAt g a (σs a) V₂ e j) else none
      past := List.replicate ((above a).countP (¬ Honest ·)) (ms a) ++ s.past }) := by
  have ha := h.ha
  let st (pre : List (Party G)) : Box' T := { s with
    sent := update s.sent a fun j => if j ∈ pre ∧ Honest j then some (keptAt g a (σs a) V₂ e j) else none
    past := List.replicate (pre.countP (¬ Honest ·)) (ms a) ++ s.past }
  have z : s = st [] := by
    simp only [st, List.not_mem_nil, false_and, if_false, List.countP_nil, List.replicate_zero, List.nil_append]
    rw [← funext hs, update_eq_self]
  conv_lhs => rw [z]
  rw [zip_mapM]
  refine wr_loop st (above a) [] fun pre j post sp => ?_
  have mj : j ∈ above a := by rw [show above a = _ from sp]; simp
  have nj : j ∉ pre := fun k => by
    have := nodup_above a; rw [show above a = _ from sp] at this; exact (List.nodup_append.1 this).2.2 j k j (by simp) rfl
  refine wr_if (fun hj => ?_) fun hj => ?_
  · rw [wr_map, op_send (s := st pre) h.o (h.has a ha) (h.has j hj) h.star ha hj (h.kem j hj)
      ⟨mem_above.1 mj, by simp [st, nj], by simp [st, ht], by simp [restAt]⟩ (h.ek j hj) rfl (rest_pay (rss a) a j)]
    simp only [Option.map_some, outV, if_pos hj, st, update_self, update_idem, List.countP_append, List.countP_singleton, hj, not_true,
      decide_false, Bool.false_eq_true, if_false, Nat.add_zero]
    congr 4
    funext k; by_cases q : k = j
    · subst q; simp [hj]; rfl
    · simp [q]
  · rw [text_bind, wr_then (text_enc (s := st pre) h.o (h.has a ha) hj 0 _ _), rest_bad h hj]
    refine (text_pub ?_ a).trans ?_
    · exact pub_obind (pub_H trivial) fun _ => pub_obind (pub_H trivial) fun _ => pub_obind (pub_H trivial) fun _ =>
        pub_obind (pub_H trivial) fun _ => pub_pure _
    simp only [outV, if_neg hj, st, List.countP_append, List.countP_singleton, hj, not_false_eq_true, decide_true, if_true,
      List.replicate_succ, List.cons_append]
    refine congrArg₂ (fun a b => some (a, b)) rfl ?_
    congr 2
    funext k; by_cases q : k = j
    · subst q; simp [hj]
    · simp [q]
def keyAt (g : (z : Ora T ⊕ Cell G) → Below T z) (C' : PieceSet G) (rs sid : Dig) (C : PieceSet G) : Key × Dig :=
  let k := at' g (.pieceKey (at' g (.dealDraw rs (.seed C))) sid C); (if C = C' then 0 else k.1, k.2)
theorem two_keys (h : AtThird g C' ld s ms a σs rss V₁ c rho sid e) :
    wr g C' ld ((dealtBy a).mapM fun C => (if C ∈ cover C' then OptionT.mk (call (Op.ident C))
      else text a (ms a) (do H (.pieceKey (← H (.dealDraw 0 (.seed C))) sid C)) : W T (Key × Dig))) s =
    some ((dealtBy a).map (keyAt g C' (rss a) sid), s) := by
  refine wr_mapM fun C hC => ?_
  have hl : dealer C = some a := by simpa [dealtBy] using (List.mem_filter.1 hC).2
  by_cases k : C ∈ cover C'
  · rw [if_pos k]; exact op_ident h.o k hl (h.has a h.ha) h.star h.ha h.seen
  · have n : C ≠ C' := fun e => k (e ▸ h.self)
    rw [if_neg k, text_bind, wr_then (text_seed h.o (h.has a h.ha) 0 k),
      text_pub (pub_H (T := T) (x := .pieceKey (at' g (.dealDraw (rss a) (.seed C))) sid C) trivial) a]
    simp only [keyAt, if_neg n, eval_H]; rfl
def pieceAt (g : (z : Ora T ⊕ Cell G) → Below T z) (a : Party G) (rs sid : Dig) (C : PieceSet G) : Fin 64 × Pair :=
  (Hop.eval (reads g a) (piece (T := T) (at' g (.dealDraw rs (.seed C))) sid C).run).getD 0
theorem two_pieces (h : AtThird g C' ld s ms a σs rss V₁ c rho sid e) {E} (hE : piecesOf (reads g a) a (rss a) sid = some E)
    (tr : a = ld → eo g (triesOf C' (at' g (.pieceKey (at' g (.dealDraw (rss a) (.seed C'))) sid C')).1 sid (List.finRange 64) []) =
      some (some (pieceAt g a (rss a) sid C'))) :
    wr g C' ld (((dealtBy a).zip ((dealtBy a).map (keyAt g C' (rss a) sid))).mapM fun (C, x) => if C = C' then do
        let r ← OptionT.mk (call Op.tries); r.elim quit fun r => pure (r, (0 : Pair))
      else text a (ms a) (pieceTries x.1 sid C (List.finRange 64))) s =
    some ((dealtBy a).map fun C => if C = C' then ((pieceAt g a (rss a) sid C).1, 0) else pieceAt g a (rss a) sid C,
      { s with piece := if a = ld then some (some (pieceAt g a (rss a) sid C')) else s.piece }) := by
  let f (pre : List (PieceSet G)) : Box' T := { s with piece := if C' ∈ pre then some (some (pieceAt g a (rss a) sid C')) else s.piece }
  rw [zip_mapM]
  have := wr_loop (g := g) (C' := C') (ld := ld) (f := fun C => if C = C' then do
        let r ← OptionT.mk (call Op.tries); r.elim quit fun r => pure (r, (0 : Pair))
      else text a (ms a) (pieceTries (keyAt g C' (rss a) sid C).1 sid C (List.finRange 64)))
    (v := fun C => if C = C' then ((pieceAt g a (rss a) sid C).1, 0) else pieceAt g a (rss a) sid C) f (dealtBy a) [] fun pre C post sp => by
    have mC : C ∈ dealtBy a := by rw [show dealtBy a = _ from sp]; simp
    have nC : C ∉ pre := fun k => by
      have := nodup_led a; rw [show dealtBy a = _ from sp] at this; exact (List.nodup_append.1 this).2.2 C k C (by simp) rfl
    refine wr_if (fun k => ?_) fun k => ?_
    · subst k; obtain rfl := (led_iff h.lead).1 mC
      rw [wr_then (op_tries (s := f pre) h.o h.self (h.has a h.ha) h.star h.ha h.seen (by simp [f, nC, (h.ld rfl).1]) (tr rfl))]
      simp [f]
    · have e := (mapM_each 0 hE).1 C mC
      have p : Hop.eval (reads g a) (pieceTries (T := T) (keyAt g C' (rss a) sid C).1 sid C (List.finRange 64)).run =
          Hop.eval (reads g a) (piece (T := T) (at' g (.dealDraw (rss a) (.seed C))) sid C).run := by
        simp only [keyAt, if_neg k, piece, eval_optionBind, eval_H, Option.bind_some]; rfl
      rw [text_pub (pub_tries ..) a, p]
      erw [e]; simp [f, Ne.symm k, pieceAt, k]; rfl
  simpa only [f, List.not_mem_nil, if_false, List.nil_append, led_iff h.lead] using this
def pastOf (a ld : Party G) (m : ℕ) : List ℕ :=
  List.replicate ((above a).countP (¬ Honest ·)) m ++ if a = ld ∨ dealtBy a = [] then [] else [m]
def imsOf (g : (z : Ora T ⊕ Cell G) → Below T z) (C' : PieceSet G) (ld a : Party G) (rs sid : Dig) (rho : Key) : List (Vec 6 Fq) :=
  (((dealtBy a).map fun C => if C = C' then ((pieceAt g a rs sid C).1, (0 : Pair)) else pieceAt g a rs sid C).map
    fun y => Common.image (g (.inl (.a rho))) y.2).set ((dealtBy ld).idxOf C') (Common.image (g (.inl (.a rho))) (pieceAt g a rs sid C').2)
theorem pieces_eq {rs sid E} (h : piecesOf (reads g a) a rs sid = some E) : E = (dealtBy a).map (pieceAt g a rs sid) := (mapM_each 0 h).2
attribute [local irreducible] pieceAt
theorem wr_step {x : W T α} {f : α → W T β} {v b'} {r} (h : wr g C' ld x b = some (v, b')) (k : wr g C' ld (f v) b' = r) :
    wr g C' ld (x >>= f) b = r := (wr_then h).trans k
theorem third_run (h : AtThird g C' ld s ms a σs rss V₁ c rho sid e) (hs : ∀ j, s.sent a j = none) (ht : s.taken = []) (R : Run G)
    (V₂ : Dig) {E}
    (hE : piecesOf (reads g a) a (rss a) sid = some E)
    (tr : a = ld → eo g (triesOf C' (at' g (.pieceKey (at' g (.dealDraw (rss a) (.seed C'))) sid C')).1 sid (List.finRange 64) []) =
      some (some (pieceAt g a (rss a) sid C'))) :
    let m := thirdOf (reads g a) a (σs a) (rss a) V₂ rho sid e E
    let out := (above a).map fun j => outOf (reads g a) a (σs a) (rss a) V₂ j (e j).ek
    wr g C' ld (third C' ld a (ms a) V₂ e sid (g (.inl (.a rho))) R) s = some ({ R with
        three := update R.three a (some (m, out.map (·.1)))
        more := update R.more a (E.map (·.1), fun j => if Honest j then 0 else (out[(above a).idxOf j]?.map (·.2.2)).getD 0)
        rest := update R.rest a fun j => if a < j then restAt g C' (rss a) a j else [] },
      { s with
        sent := update s.sent a fun j => if j ∈ above a ∧ Honest j then some (keptAt g a (σs a) V₂ e j) else none
        past := pastOf a ld (ms a) ++ s.past, piece := if a = ld then some (some (pieceAt g a (rss a) sid C')) else s.piece
        image := if a = ld then m.images.map (V₂, imsOf g C' ld a (rss a) sid rho, ·) else s.image }) := by
  intro m out
  have ha := h.ha
  obtain rfl := pieces_eq hE
  let A := g (.inl (.a rho))
  let P := pieceAt g a (rss a) sid
  let E' := (dealtBy a).map fun C => if C = C' then ((P C).1, (0 : Pair)) else P C
  let out' := (above a).map (outV g a (σs a) (rss a) V₂ e)
  let s₁ : Box' T := { s with
    sent := update s.sent a fun j => if j ∈ above a ∧ Honest j then some (keptAt g a (σs a) V₂ e j) else none
    past := List.replicate ((above a).countP (¬ Honest ·)) (ms a) ++ s.past }
  let s₂ : Box' T := { s₁ with piece := if a = ld then some (some (P C')) else s.piece }
  have h₁ : AtThird g C' ld s₁ ms a σs rss V₁ c rho sid e :=
    ⟨h.o, h.lead, h.self, h.sub, h.star, h.ha, h.inj, h.has, h.kem, h.ek, h.seen, h.ld⟩
  have a1 : out'.map (·.2.1) = (above a).map fun j => (outOf (reads g a) a (σs a) (rss a) V₂ j (e j).ek).2.1 := by
    simp only [out', List.map_map]; exact List.map_congr_left fun j _ => by simp only [comp, outV]; split_ifs <;> rfl
  have a2 : out'.map (·.1) = out.map (·.1) := by
    simp only [out', out, List.map_map]; exact List.map_congr_left fun j _ => by simp only [comp, outV]; split_ifs <;> rfl
  have a3 : (fun j => (out'[(above a).idxOf j]?.map (·.2.2)).getD 0) =
      fun j => if Honest j then 0 else (out[(above a).idxOf j]?.map (·.2.2)).getD 0 := by
    funext j; simp only [out', out, map_idx, outV]; split_ifs <;> rfl
  have a4 : (fun j => ((above a).map fun j => restAt g C' (rss a) a j).getD ((above a).idxOf j) []) =
      fun j => if a < j then restAt g C' (rss a) a j else [] := by
    funext j; simp only [List.getD_eq_getElem?_getD, map_idx, mem_above]; split_ifs <;> rfl
  have a5 : E'.map (·.1) = ((dealtBy a).map P).map (·.1) := by
    simp only [E', List.map_map]; exact List.map_congr_left fun j _ => by simp only [comp]; split_ifs <;> rfl
  have a6 : a = ld → images C' ld (E'.map fun y => Common.image A y.2) (Common.image A (P C').2) =
      ((dealtBy a).map P).map fun y => Wide.of (Common.image A y.2) := by
    rintro rfl
    simp only [images, E', List.map_map]
    rw [map_set (f := fun C => Common.image A (P C).2) (nodup_led a) fun C _ n => by simp only [comp, if_neg n], List.map_map]; rfl
  have a7 : a ≠ ld → E' = (dealtBy a).map P := fun n =>
    List.map_congr_left fun C k => if_neg fun (q : C = C') => n ((led_iff h.lead).1 (q ▸ k))
  have a8 : ((dealtBy a).map (keyAt g C' (rss a) sid)).map (·.2) = (dealtBy a).map fun C =>
      seedIdOf (reads g a) (reads g a (.h (.dealDraw (rss a) (.seed C)))) sid C := by
    simp only [List.map_map]; rfl
  simp only [third]
  refine (wr_then (wr_mapM fun j _ => wr_rest h.o (h.has a ha) j)).trans ((wr_then (two_out h hs ht V₂)).trans
    ((wr_then (two_keys h₁)).trans ((wr_then (two_pieces h₁ hE tr)).trans ?_)))
  by_cases l : a = ld
  · have nl : dealtBy a ≠ [] := List.ne_nil_of_mem ((led_iff h.lead).2 l)
    let s₃ : Box' T := { s₁ with piece := if a = ld then some (some (P C')) else s₁.piece }
    rw [if_pos l]
    have hi := op_image (g := g) (C' := C') (ld := ld) (s := s₃) (x := (c, rho, sid, A)) (ms := ms) (σ := σs a) (rs := rss a)
      (V := V₂) h.o (by rw [← l]; exact h.has a ha) h.star (l ▸ ha) h.seen (E := P C') (if_pos l)
      (ims := E'.map fun y => Common.image A y.2) ⟨(h.ld l).2, by simp only [E', List.length_map, l]⟩
    refine wr_step ((wr_map ..).trans (congrArg _ hi)) ?_
    refine (wr_pure _ _).trans ?_
    dsimp only [out', E', P, A, m, thirdOf] at a1 a2 a3 a5 a6 ⊢
    subst l
    rw [a6 rfl, a1, a2, a3, a4, a5, a8]
    simp only [if_neg nl, pastOf, true_or, ↓reduceIte, Option.map_some, List.append_nil, s₃, s₁, imsOf]
    rfl
  · have a7' := a7 l
    rw [if_neg l]
    by_cases n : dealtBy a = []
    · rw [if_pos n]
      refine wr_step (wr_pure _ _) ((wr_pure _ _).trans ?_)
      dsimp only [out', E', P, A, m, thirdOf] at a1 a2 a3 a5 a7' ⊢
      rw [a1, a2, a3, a4, a5, a8]
      simp only [if_neg l, pastOf, n, or_true, ↓reduceIte, List.append_nil]
      rfl
    · rw [if_neg n, text_bind, LawfulMonad.bind_assoc]
      let s₃ : Box' T := { s₁ with piece := if a = ld then some (some (P C')) else s₁.piece }
      refine wr_step (text_si (s := s₃) (σ := σs a) (rs := rss a) (ms := ms) h.o (h.has a ha)
        ⟨h.star, rfl, ha, fun b hb k => h.inj b a hb ha k⟩ l 0 _) ?_
      refine wr_step (text_pub (by exact pub_obind (pub_H trivial) fun _ => pub_pure _) a) ?_
      refine (wr_pure _ _).trans ?_
      dsimp only [out', E', P, A, m, thirdOf] at a1 a2 a3 a5 a7' ⊢
      rw [a1, a2, a3, a4, a5, a8, a7']
      simp only [if_neg l, pastOf, n, or_false, ↓reduceIte, List.append_nil, s₃, s₁, ← List.replicate_succ', List.replicate_succ,
        List.cons_append]
      rfl
end Rime.Estimates.Repair.Still.Keygen.Shell.On
