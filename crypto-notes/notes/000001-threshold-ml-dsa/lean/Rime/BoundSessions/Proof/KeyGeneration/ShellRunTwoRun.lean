import Rime.BoundSessions.Proof.KeyGeneration.ShellRunTwo
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell.On
export Rime.Keygen.Shell.On (Open Placed eo led_iff mapM_each mem_above nodup_above nodup_led)
end Rime.BoundSessions.Keygen.Shell.On
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.BoundSessions.Keygen.Shell.On
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {α β : Type}
  {s b : Box' T} {R : Run G} {p : Description G} {i : Party G} {σs rss : Party G → Dig} {V₁ : Dig} {e₁ : Party G → FirstEntry}
  {mine : SecondEntry G × G.W.identity.Sig} {e : Party G → SecondEntry G × G.W.identity.Sig}
theorem wr_if {c : Prop} [Decidable c] {x y : W T α} {r} (h : c → wr g C' ld x b = r) (h' : ¬ c → wr g C' ld y b = r) :
    wr g C' ld (if c then x else y) b = r := by split_ifs with k; exacts [h k, h' k]
def keptAt (g : (z : Ora T ⊕ Cell G) → Below T z) (i : Party G) (σ V₂ : Dig) (e : Party G → SecondEntry G × G.W.identity.Sig) (j : Party G) :
    G.W.kem.CT × Key × Dig := ((encOf (reads g i) σ V₂ j (e j).1.ek).1, (encOf (reads g i) σ V₂ j (e j).1.ek).2, V₂)
theorem two_out (h : AtTwo g C' ld s R p i σs rss V₁ e₁ mine e) (x) (V₂ : Dig) :
    wr g C' ld (((above i).zip ((above i).map (restAt g C' (rss i) i))).mapM fun (j, y) => if Honest j then
        (fun r : Parcel G × Dig => (r.1, r.2, (0 : Dig × Dig))) <$> OptionT.mk (call (Op.send i j V₂ y))
      else text i (R.ms i) do
        let (ct, key) := G.W.kem.enc (e j).1.ek (← H (.draw 0 V₂ (.m (number j) (e j).1.ek)))
        let s ← H (.pair key V₂ (number i) (number j) ct); let x := hide y (← H (.pad s))
        pure ((ct, x), ← H (.tag s x), ← H (.give s), s)) { s with seen := x } =
    some ((above i).map (outV g i (σs i) (rss i) V₂ e), { s with
      seen := x, sent := update s.sent i fun j => if j ∈ above i ∧ Honest j then some (keptAt g i (σs i) V₂ e j) else none
      past := List.replicate ((above i).countP (¬ Honest ·)) (R.ms i) ++ s.past }) := by
  have hi := h.seated.2.2.1
  let st (pre : List (Party G)) : Box' T := { s with
    seen := x, sent := update s.sent i fun j => if j ∈ pre ∧ Honest j then some (keptAt g i (σs i) V₂ e j) else none
    past := List.replicate (pre.countP (¬ Honest ·)) (R.ms i) ++ s.past }
  have z : ({ s with seen := x } : Box' T) = st [] := by
    simp only [st, List.not_mem_nil, false_and, if_false]; rw [← funext h.sent, update_eq_self]; rfl
  rw [z, zip_mapM]
  refine wr_loop st (above i) [] fun pre a post sp => ?_
  have ma : a ∈ above i := by rw [show above i = _ from sp]; simp
  have na : a ∉ pre := fun k => by
    have := nodup_above i; rw [show above i = _ from sp] at this; exact (List.nodup_append.1 this).2.2 a k a (by simp) rfl
  refine wr_if (fun ha => ?_) fun ha => ?_
  · rw [wr_map, op_send (s := st pre) h.o (h.has i hi) (h.has a ha) h.seated.1 hi ha (h.kem a ha)
      ⟨mem_above.1 ma, by simp [st, na], by simp [st, h.taken], by simp [restAt]⟩ (h.ek a ha) rfl (rest_pay h a)]
    simp only [Option.map_some, outV, if_pos ha, st, update_self, update_idem, List.countP_append, List.countP_singleton, ha, not_true,
      decide_false, Bool.false_eq_true, if_false, Nat.add_zero]
    congr 4
    funext j; by_cases k : j = a
    · subst k; simp [ha]; rfl
    · simp [k]
  · have y := rest_pay h a
    rw [if_neg fun k => by simpa [h.sub a ha] using (List.mem_filter.1 k.2).2] at y
    rw [text_bind, wr_then (text_enc (s := st pre) h.o (h.has i hi) ha 0 _ _), y]
    refine (text_pub ?_ i).trans ?_
    · exact pub_obind (pub_H trivial) fun _ => pub_obind (pub_H trivial) fun _ => pub_obind (pub_H trivial) fun _ =>
        pub_obind (pub_H trivial) fun _ => pub_pure _
    simp only [outV, if_neg ha, st, List.countP_append, List.countP_singleton, ha, not_false_eq_true, decide_true, if_true,
      List.replicate_succ, List.cons_append]
    refine congrArg₂ (fun a b => some (a, b)) rfl ?_
    congr 2
    funext j; by_cases k : j = a
    · subst k; simp [ha]
    · simp [k]
theorem two_ids (o : Open b) (hi : Honest i) (hp : G.pairs) {σ rs V₂ x} (hx : b.seen = some x)
    (hs : ∀ j, Honest j → i < j → b.sent i j = some (keptAt g i σ V₂ e j)) :
    wr g C' ld (((above i).zip ((above i).map (outV g i σ rs V₂ e))).mapM fun (j, o) => (if Honest j then OptionT.mk (call (Op.ids i j))
      else text i (R.ms i) (do keyId (← H (.pairKey o.2.2.1)) x.2.2.1 i j) : W T Dig)) b =
    some ((above i).map fun j => idOf (reads g i) (reads g i (.h (.pairKey (outOf (reads g i) i σ rs V₂ j (e j).1.ek).2.2.1))) x.2.2.1 i j, b) := by
  rw [zip_mapM]
  refine wr_mapM fun j hj => wr_if (fun k => op_ids o ⟨hi, k, mem_above.1 hj⟩ hp (hs j k (mem_above.1 hj)) hx) fun k => ?_
  refine (text_pub ?_ i).trans ?_
  · exact pub_obind (pub_H trivial) fun _ => pub_keyId ..
  · rw [outV, if_neg k]; rfl
def pieceAt (g : (z : Ora T ⊕ Cell G) → Below T z) (i : Party G) (rs sid : Dig) (C : PieceSet G) : Fin 64 × Pair :=
  (Hop.eval (reads g i) (piece (T := T) (at' g (.dealDraw rs (.seed C))) sid C).run).getD 0
theorem two_pieces (o : Open b) (hl : dealer C' = some ld) (st : Placed b R.ms i (R.ms i)) {σ rs x} (h : Has g b (R.ms i) σ rs) (hx : b.seen = some x)
    (n : i = ld → b.piece = none) {E} (hE : piecesOf (reads g i) i rs x.2.2.1 = some E)
    (tr : i = ld → eo g (triesOf C' (at' g (.pieceKey (at' g (.dealDraw rs (.seed C'))) x.2.2.1 C')) x.2.2.1 (List.finRange 64) []) =
      some (some (pieceAt g i rs x.2.2.1 C'))) :
    wr g C' ld ((dealtBy i).mapM fun C => if C = C' then do
        let r ← OptionT.mk (call Op.tries); r.elim quit fun r => pure (r, (0 : Pair))
      else text i (R.ms i) do piece (← H (.dealDraw 0 (.seed C))) x.2.2.1 C) b =
    some ((dealtBy i).map fun C => if C = C' then ((pieceAt g i rs x.2.2.1 C).1, 0) else pieceAt g i rs x.2.2.1 C,
      { b with piece := if i = ld then some (some (pieceAt g i rs x.2.2.1 C')) else b.piece }) := by
  let f (pre : List (PieceSet G)) : Box' T := { b with piece := if C' ∈ pre then some (some (pieceAt g i rs x.2.2.1 C')) else b.piece }
  have := wr_loop (g := g) (C' := C') (ld := ld) (f := fun C => if C = C' then do
        let r ← OptionT.mk (call Op.tries); r.elim quit fun r => pure (r, (0 : Pair))
      else text i (R.ms i) do piece (← H (.dealDraw 0 (.seed C))) x.2.2.1 C)
    (v := fun C => if C = C' then ((pieceAt g i rs x.2.2.1 C).1, 0) else pieceAt g i rs x.2.2.1 C) f (dealtBy i) [] fun pre a post sp => by
    have ma : a ∈ dealtBy i := by rw [show dealtBy i = _ from sp]; simp
    have na : a ∉ pre := fun k => by
      have := nodup_led i; rw [show dealtBy i = _ from sp] at this; exact (List.nodup_append.1 this).2.2 a k a (by simp) rfl
    refine wr_if (fun k => ?_) fun k => ?_
    · subst k; obtain rfl := (led_iff hl).1 ma
      rw [wr_then (op_tries (s := f pre) o h st.1 st.2.2.1 hx (by simp [f, na, n rfl]) (tr rfl))]
      simp [f]
    · rw [text_bind, wr_then (text_seed (s := f pre) o h 0 k), text_pub (pub_piece ..) i, if_neg k]
      have := (mapM_each 0 hE).1 a ma
      erw [this]; simp [f, Ne.symm k, pieceAt]; rfl
  simpa only [f, List.not_mem_nil, if_false, List.nil_append, led_iff hl] using this
end Rime.BoundSessions.Keygen.Shell.On
