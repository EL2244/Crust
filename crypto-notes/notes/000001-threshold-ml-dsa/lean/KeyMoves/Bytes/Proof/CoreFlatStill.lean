import KeyMoves.Bytes.Proof.CoreBase

/-! # The parts of the code on bytes draw nothing -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {α β : Type}

/-- The code draws nothing. -/
structure Still (c : Code F α) : Prop where out : NoDraw c.run
theorem Still.bind {c : Code F α} {f : α → Code F β} (h : Still c) (hf : ∀ a, Still (f a)) : Still (c >>= f) :=
  ⟨noDraw_bind h.out fun | none => trivial | some a => (hf a).out⟩
theorem Still.orElse {c d : Code F α} (h : Still c) (h' : Still d) : Still (c <|> d) := ⟨noDraw_bind h.out fun | none => h'.out | some _ => trivial⟩
theorem Still.ite (p : Prop) [Decidable p] {c d : Code F α} (h : Still c) (h' : Still d) : Still (if p then c else d) := by split <;> assumption
theorem still_pure (a : α) : Still (pure a : Code F α) := ⟨trivial⟩
theorem still_failure : Still (failure : Code F α) := ⟨trivial⟩
theorem still_guard (p : Prop) [Decidable p] : Still (guard p : Code F Unit) := by unfold guard; split <;> exact ⟨trivial⟩
theorem still_need (x : Option α) : Still (need x : Code F α) := ⟨trivial⟩
theorem still_ask (c : Call F) : Still (ask c) := ⟨fun _ => trivial⟩
theorem still_map {g : α → β} {c : Code F α} (h : Still c) : Still (g <$> c) := by rw [← bind_pure_comp]; exact h.bind fun _ => still_pure _
theorem still_mapM {X : Type} {g : X → Code F α} (l : List X) (h : ∀ x, Still (g x)) : Still (l.mapM g) := by
  induction l with
  | nil => exact still_pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => still_pure _
theorem still_all {X : Type} {g : X → Code F Bool} (l : List X) (h : ∀ x, Still (g x)) : Still (all l g) := by
  unfold all
  induction l with
  | nil => exact still_pure _
  | cons a l ih => exact .bind (.bind (h a) fun _ => still_guard _) fun _ => ih
theorem still_str (o) : Still (F := F) (str o) := still_map (still_ask _)
theorem still_hash (w) : Still (F := F) (hash w) := still_str _
theorem still_val (z) : Still (F := F) (ask (.val z)) := still_ask _
theorem still_prf (k w) : Still (F := F) (prf k w) := .bind (still_hash _) fun _ => still_map (still_str _)
theorem still_nonce (p n) : Still (F := F) (nonce p n) := still_map (still_map (still_str _))
theorem still_halves (s v nc i j ct) : Still (F := F) (halves s v nc i j ct) := .bind (still_prf ..) fun _ => .bind (still_prf ..) fun _ => still_pure _
theorem still_sentLeaf (v nc a) : Still (F := F) (sentLeaf v nc a) := .bind (still_str _) fun _ => .bind (still_str _) fun _ => still_pure _
theorem still_decaps (p c) : Still (F := F) (decaps p c) := by
  unfold decaps; split
  exacts [still_map (still_ask _), still_failure]
theorem still_encaps (P p own K j n) : Still (F := F) (encaps P p own K j n) := by
  refine .bind (still_guard _) fun _ => ?_
  dsimp only; split
  exacts [.bind (still_ask _) fun _ => still_pure _, .bind (still_map (still_ask _)) fun _ => still_pure _]
theorem still_coins (P p own K j n) : Still (F := F) (coins P p own K j n) := by
  unfold coins; split
  exacts [still_ask _, still_map (still_ask _)]
theorem still_signed (ev K j w) : Still (F := F) (signed ev K j w) := .bind (still_need _) fun _ => .bind (still_hash _) fun _ => still_ask _
theorem still_sign (p w) : Still (F := F) (sign p w) := .bind (still_hash _) fun _ => still_ask _
theorem still_value (k w) : Still (F := F) (value k w) := .bind (still_hash _) fun _ => still_val _
theorem still_mac (k w) : Still (F := F) (mac k w) := .bind (still_hash _) fun _ => still_str _
theorem still_cover (k ks) : Still (F := F) (cover k ks) := still_mapM _ fun _ => still_map (still_str _)
theorem still_tagged (ev k w) : Still (F := F) (tagged ev k w) := .bind (still_hash _) fun _ => .bind (still_mac ..) fun _ => still_pure _
theorem still_fresh (u p n) : Still (F := F) (fresh u p n) := still_map (still_str _)
theorem still_saltOf (p rid K u) : Still (F := F) (saltOf p rid K u) := .bind (still_fresh ..) fun _ => still_prf ..
theorem still_runKey (r l) : Still (F := F) (runKey r l) := by
  unfold runKey; split
  exacts [.bind (still_prf ..) fun _ => .bind (still_prf ..) fun _ => still_pure _, still_pure _]
theorem still_tags (r s x) : Still (F := F) (tags r s x) := still_mapM _ fun _ => still_mac ..
theorem still_hears (ev r s l x) : Still (F := F) (hears ev r s l x) := .bind (still_need _) fun _ => .bind (still_need _) fun _ => still_tagged ..
theorem still_kappa (r l) : Still (F := F) (kappa r l) := .bind (still_runKey ..) fun _ => still_prf ..
theorem still_pairKey (r l) : Still (F := F) (pairKey r l) := .bind (still_runKey ..) fun _ => still_prf ..
theorem still_stream (r l g x) : Still (F := F) (stream r l g x) := .bind (still_kappa ..) fun _ => still_prf ..
theorem still_nodeKey (r y came m W) : Still (F := F) (nodeKey r y came m W) := by
  induction m generalizing W with
  | zero => exact still_pure _
  | succ m ih =>
    unfold nodeKey; split; · exact still_pure _
    split
    exacts [.bind (ih _) fun _ => still_prf .., .bind (still_kappa ..) fun _ => still_prf ..]
theorem still_entry (r y l) : Still (F := F) (entry r y l) :=
  .bind (still_mapM _ fun _ => still_map (still_str _)) fun _ => .bind (still_pairKey ..) fun _ => .bind (still_str _) fun _ => .bind (still_hash _) fun _ => still_pure _
theorem still_suOf (K kind L heard list) : Still (F := F) (suOf K kind L heard list) := .bind (still_hash _) fun _ => still_hash _
theorem still_kid (b g) : Still (F := F) (kid b g) := .bind (still_suOf ..) fun _ => still_hash _
theorem still_seat (st p) : Still (F := F) (seat st p) := .bind (still_guard _) fun _ => still_need _
theorem still_member (st p) : Still (F := F) (member st p) := .bind (still_seat ..) fun _ => .bind (still_need _) fun _ => still_pure _
theorem still_admitted (st p su) : Still (F := F) (admitted st p su) :=
  .bind (still_seat ..) fun _ => .bind (still_need _) fun _ => .bind (still_guard _) fun _ => still_pure _
theorem still_seedAt (st p su U) : Still (F := F) (seedAt st p su U) := .bind (still_admitted ..) fun _ => .bind (still_guard _) fun _ => still_pure _
theorem still_dealt (R s f f' l) : Still (F := F) (dealt R s f f' l) := by
  unfold dealt; dsimp only; split
  · exact .bind (still_mapM _ fun _ => still_map (still_mapM _ fun _ => still_map (still_value ..))) fun _ => still_pure _
  · exact .bind (still_map (still_value ..)) fun _ => .bind (still_mapM _ fun _ => still_map (still_value ..)) fun _ =>
      .bind (still_mapM _ fun _ => still_map (still_value ..)) fun _ => still_pure _
theorem still_pads (r l i j c) : Still (F := F) (pads r l i j c) :=
  .bind (still_runKey ..) fun _ => .bind (still_mapM _ fun _ => still_map (still_value ..)) fun _ => .bind (still_value ..) fun _ => still_pure _
theorem still_seedHash (p n me) : Still (F := F) (seedHash p n me) := .bind (still_fresh ..) fun _ => .bind (still_nonce ..) fun _ => still_map (still_str _)
theorem still_sealOf (s c) : Still (F := F) (sealOf s c) := still_map (still_str _)
theorem still_meets (s j u salt c) : Still (F := F) (meets s j u salt c) := .bind (still_sealOf ..) fun _ => still_pure _
theorem still_passing (st p s X Q) : Still (F := F) (passing st p s X Q) :=
  .bind (still_member ..) fun _ => .bind (still_hash _) fun _ => .bind (still_guard _) fun _ => .bind (still_all _ fun _ => .bind (still_need _) fun c =>
    .bind (by cases c.2; exacts [still_pure _, still_meets ..]) fun _ => .bind (still_saltOf ..) fun _ => .bind (still_meets ..) fun _ => still_pure _) fun _ => still_pure _
theorem still_drawn {M : Type} [AddCommGroup M] [Module T.A M] (s R su y j use) (part : Val (On T) → M) : Still (F := F) (drawn s R su y j use part) :=
  still_map (still_mapM _ fun _ => still_map (still_value ..))
theorem still_padding {M : Type} [AddCommGroup M] (s su Z j use) (part : Val (On T) → M) : Still (F := F) (padding s su Z j use part) :=
  still_map (still_mapM _ fun _ => still_map (still_value ..))
theorem still_barePoint (st p R su) : Still (F := F) (barePoint st p R su) :=
  .bind (still_admitted ..) fun _ => .bind (still_need _) fun _ => .bind (still_guard _) fun _ => still_map (still_drawn ..)
theorem still_run (st p n s) : Still (F := F) (run st p n s) :=
  .bind (still_seat ..) fun _ => .bind (still_need _) fun _ => .bind (still_guard _) fun _ => still_pure _
theorem still_rowsRun (st p n s) : Still (F := F) (rowsRun st p n s) := .bind (still_run ..) fun _ => by
  split
  exacts [still_pure _, still_failure]
theorem still_setupRun (st p n s) : Still (F := F) (setupRun st p n s) := .bind (still_run ..) fun _ => by
  split
  exacts [still_pure _, still_failure]
theorem still_keepRow (st p K j row s) : Still (F := F) (keepRow st p K j row s) := .bind (still_hash _) fun _ => .bind (still_guard _) fun _ => still_pure _
theorem still_hold (st ev p K kid Q w) : Still (F := F) (hold st ev p K kid Q w) := .bind (still_all _ fun _ => still_signed ..) fun _ => still_pure _
theorem still_same (c) : Still (F := F) (same c) := still_map (still_need _)
theorem still_ownValue (w) : Still (F := F) (ownValue w) := .bind (still_hash _) fun _ => still_ask _
theorem still_namedPoints (P C st K x row) : Still (F := F) (namedPoints P C st K x row) := by
  unfold namedPoints; dsimp only; split
  exacts [still_pure _, .bind (still_mapM _ fun _ => .bind (still_saltOf ..) fun _ => still_pure _) fun _ => still_pure _]

end KeyMoves.Bytes
