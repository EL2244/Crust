import KeyMoves.Bytes.Proof.HopsObeys

/-! # Rules for code on one table: what it returns, and that its calls are safe -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {α β : Type}

/-- A table of strings with all keys and coins. -/
structure Ground (F : Frame T) where (G : Tbl F) (keys : Keys F) (coins : F.Slot → F.suite.Coins) (links : Links F)
variable (Γ : Ground F)
def Ground.P : Public := pub Γ.keys Γ.links
def Sure (c : Code F α) (post : α → Prop) : Prop := Obeys (Safe Γ.G Γ.keys) (Ok Γ.G Γ.keys Γ.coins Γ.links) c.run fun o => ∀ a ∈ o, post a
abbrev Calm (c : Code F α) : Prop := Sure Γ c fun _ => True

variable {Γ}
namespace Sure
variable {c d : Code F α} {f : α → Code F β} {mid : α → Prop} {post : β → Prop}
theorem pure {a : α} (h : mid a) : Sure Γ (pure a) mid := fun _ e => Option.some.inj e ▸ h
theorem failure : Sure Γ failure mid := fun _ e => nomatch e
theorem bind (h : Sure Γ c mid) (hf : ∀ a, mid a → Sure Γ (f a) post) : Sure Γ (c >>= f) post :=
  Obeys.bind h fun | none, _ => fun _ e => nomatch e | some a, h => hf a (h a rfl)
theorem seq (h : Calm Γ c) (hf : ∀ a, Sure Γ (f a) post) : Sure Γ (c >>= f) post := h.bind fun a _ => hf a
theorem map {g : α → β} (h : Sure Γ c fun a => post (g a)) : Sure Γ (g <$> c) post := by
  rw [← bind_pure_comp]; exact h.bind fun _ => pure
theorem mono {mid' : α → Prop} (h : Sure Γ c mid) (i : ∀ a, mid a → mid' a) : Sure Γ c mid' := by
  rw [← bind_pure c]; exact h.bind fun a e => pure (i a e)
theorem calm (h : Sure Γ c mid) : Calm Γ c := h.mono fun _ _ => trivial
theorem guard (p : Prop) [Decidable p] : Sure Γ (guard p) fun _ => p := by
  unfold _root_.guard; split
  exacts [pure ‹_›, failure]
theorem need (x : Option α) : Sure Γ (need x) (x = some ·) := fun _ e => e
theorem ask {c : Call F} (h : Safe Γ.G Γ.keys c) : Sure Γ (ask c) (Ok Γ.G Γ.keys Γ.coins Γ.links c) := ⟨h, fun _ hv => pure hv⟩
theorem orElse (h : Sure Γ c mid) (h' : Sure Γ d mid) : Sure Γ (c <|> d) mid := Obeys.bind h fun | none, _ => h' | some _, h => h
theorem ite (p : Prop) [Decidable p] (h : Sure Γ c mid) (h' : Sure Γ d mid) : Sure Γ (if p then c else d) mid := by split <;> assumption
theorem mapM {X : Type} {g : X → Code F α} {R : X → α → Prop} {l : List X} (h : ∀ x ∈ l, Sure Γ (g x) (R x)) : Sure Γ (l.mapM g) (List.Forall₂ R l) := by
  induction l with
  | nil => exact pure .nil
  | cons a l ih => rw [List.mapM_cons]; exact (h a (by simp)).bind fun _ e => (ih fun x hx => h x (by simp [hx])).bind fun _ e' => pure (.cons e e')
end Sure
theorem calm_pure (a : α) : Calm Γ (pure a) := .pure trivial
theorem calm_guard (p : Prop) [Decidable p] : Calm Γ (guard p) := (Sure.guard p).calm
theorem calm_need (x : Option α) : Calm Γ (need x) := (Sure.need x).calm
theorem calm_map {g : α → β} {c : Code F α} (h : Calm Γ c) : Calm Γ (g <$> c) := .map h
theorem calm_mapM {X : Type} {g : X → Code F α} (l : List X) (h : ∀ x, Calm Γ (g x)) : Calm Γ (l.mapM g) := (Sure.mapM fun x _ => h x).calm
theorem calm_all {X : Type} {g : X → Code F Bool} (l : List X) (h : ∀ x, Calm Γ (g x)) : Calm Γ (all l g) := by
  unfold all
  induction l with
  | nil => exact calm_pure _
  | cons a l ih => exact .seq (.seq (h a) fun _ => calm_guard _) fun _ => ih
theorem calm_val (z) : Calm Γ (ask (.val z)) := (Sure.ask (c := .val z) trivial).calm

theorem sure_look (o : Ora T) : Sure Γ (str o) fun d => (look Γ.G o).map Fin.val = some d :=
  .map ((Sure.ask (c := .str o) trivial).mono fun _ e => congrArg _ e)
theorem sure_str (o : Ora T) : Sure Γ (str o) (· = strV Γ.G o) := (sure_look o).mono fun _ e => by rw [strV, e]; rfl
theorem sure_prf (k w) : Sure Γ (prf k w) (· = prfV Γ.G k w) :=
  .bind (sure_str _) fun _ e => .map ((sure_str _).mono fun _ e' => by rw [e', e]; rfl)
theorem sure_halves (s v nc i j ct) : Sure Γ (halves s v nc i j ct) (· = halvesV Γ.G s v nc i j ct) :=
  .bind (sure_prf ..) fun _ e => .bind (sure_prf ..) fun _ e' => .pure (by rw [e, e']; rfl)
theorem sure_sentLeaf (v nc a) : Sure Γ (sentLeaf v nc a) (· = sentV Γ.G v nc a) :=
  .bind (sure_str _) fun _ e => .bind (sure_str _) fun _ e' => .pure (by rw [e, e']; rfl)
theorem sure_nonce (p n) : Sure Γ (nonce p n) (· = (0, strV Γ.G (.own 0 p n))) := .map (.map ((sure_str _).mono fun _ e => by rw [e]; rfl))
theorem sure_decaps (p c) : Sure Γ (decaps p c) fun s => ∀ h : p < F.n, s = openV Γ.keys ⟨p, h⟩ c := by
  unfold decaps; split
  · exact .map ((Sure.ask (c := .kem _) trivial).mono fun _ e _ => by rw [show _ = _ from e]; rfl)
  · exact .failure
theorem owner_line {P : Public} {K j q} (h : owner P F K j = some q) : K.line j = some (P.ek q, P.vk q) := by simpa using List.find?_some h
theorem sure_encaps (p own K j n) : Sure Γ (encaps Γ.P p own K j n) fun y => Opens Γ.keys Γ.coins → p < F.n → ∀ q, owner Γ.P F K j = some q →
    y.2 = openV Γ.keys q y.1 := by
  refine .bind (.guard _) fun _ hn => ?_
  dsimp only
  split <;> rename_i e
  · refine .bind (.ask trivial) fun y hy => .pure fun ok hp q hq => ?_
    rw [slot, dif_pos ⟨hp, hn⟩, hq] at e
    cases e; rw [show y = _ from hy]
    exact congrArg (fun s => Key.own (F.suite.secretBits s)) (ok (⟨p, hp⟩, ⟨n, hn⟩, decide (K = own), q)).symm
  · refine .seq (calm_map (Sure.ask (c := .coins ..) trivial).calm) fun y => .pure fun _ hp q hq => ?_
    rw [slot, dif_pos ⟨hp, hn⟩, hq] at e
    cases e
theorem sure_signed (ev K j w) : Sure Γ (signed ev K j w) fun b => b = true → ∀ q, owner Γ.P F K j = some q →
    ∃ d, (look Γ.G (.hash w)).map Fin.val = some d ∧ Fair Γ.G Γ.keys q d :=
  .bind (.need _) fun _ e => .bind (sure_look _) fun d e' => (Sure.ask (c := .check ..) trivial).mono fun _ h b q hq =>
    ⟨d, e', h b q q.2 (by cases e.symm.trans (owner_line hq); rfl)⟩
theorem calm_sign_of {p w} (h : ∀ v nc x, w = .dispute v nc x → ∀ h : p < F.n,
    let y := halvesV Γ.G (openV Γ.keys ⟨p, h⟩ x.ct) v nc x.src x.dst x.ct; sentV Γ.G v nc { x with half := y.1, tagKey := y.2 } ≠ x) : Calm Γ (sign p w) :=
  .bind (sure_look _) fun _ e => (Sure.ask (c := .sign ..) ⟨w, e, h⟩).calm
theorem calm_claim (p K j tag body) : Calm Γ (sign p (.claim K j tag body)) := calm_sign_of fun _ _ _ => nofun
theorem calm_str (o) : Calm Γ (str o) := (sure_str o).calm
theorem calm_hash (w) : Calm Γ (hash w) := calm_str _
theorem calm_prf (k w) : Calm Γ (prf k w) := (sure_prf k w).calm
theorem calm_nonce (p n) : Calm Γ (nonce p n) := (sure_nonce p n).calm
theorem calm_decaps (p c) : Calm Γ (decaps p c) := (sure_decaps p c).calm
theorem calm_encaps (p own K j n) : Calm Γ (encaps Γ.P p own K j n) := (sure_encaps p own K j n).calm
theorem calm_signed (ev K j w) : Calm Γ (signed ev K j w) := (sure_signed ev K j w).calm
theorem calm_value (k w) : Calm Γ (value k w) := .seq (calm_hash _) fun _ => calm_val _
theorem calm_mac (k w) : Calm Γ (mac k w) := .seq (calm_hash _) fun _ => calm_str _
theorem calm_cover (k ks) : Calm Γ (cover k ks) := calm_mapM _ fun _ => calm_map (calm_str _)
theorem calm_tagged (ev k w) : Calm Γ (tagged ev k w) := .seq (calm_hash _) fun _ => .seq (calm_mac ..) fun _ => calm_pure _
theorem calm_fresh (u p n) : Calm Γ (fresh u p n) := calm_map (calm_str _)
theorem calm_saltOf (p rid K u) : Calm Γ (saltOf p rid K u) := .seq (calm_fresh ..) fun _ => calm_prf ..
theorem calm_runKey (r l) : Calm Γ (runKey r l) := by
  unfold runKey; split
  exacts [.seq (calm_prf ..) fun _ => .seq (calm_prf ..) fun _ => calm_pure _, calm_pure _]
theorem calm_tags (r s x) : Calm Γ (tags r s x) := calm_mapM _ fun _ => calm_mac ..
theorem calm_hears (ev r s l x) : Calm Γ (hears ev r s l x) := .seq (calm_need _) fun _ => .seq (calm_need _) fun _ => calm_tagged ..
theorem calm_kappa (r l) : Calm Γ (kappa r l) := .seq (calm_runKey ..) fun _ => calm_prf ..
theorem calm_pairKey (r l) : Calm Γ (pairKey r l) := .seq (calm_runKey ..) fun _ => calm_prf ..
theorem calm_stream (r l g x) : Calm Γ (stream r l g x) := .seq (calm_kappa ..) fun _ => calm_prf ..
theorem calm_nodeKey (r y came m W) : Calm Γ (nodeKey r y came m W) := by
  induction m generalizing W with
  | zero => exact calm_pure _
  | succ m ih =>
    unfold nodeKey; split; · exact calm_pure _
    split
    exacts [.seq (ih _) fun _ => calm_prf .., .seq (calm_kappa ..) fun _ => calm_prf ..]
theorem calm_entry (r y l) : Calm Γ (entry r y l) :=
  .seq (calm_mapM _ fun _ => calm_map (calm_str _)) fun _ => .seq (calm_pairKey ..) fun _ => .seq (calm_str _) fun _ => .seq (calm_hash _) fun _ => calm_pure _
theorem calm_suOf (K kind L heard list) : Calm Γ (suOf K kind L heard list) := .seq (calm_hash _) fun _ => calm_hash _
theorem calm_kid (b g) : Calm Γ (kid b g) := .seq (calm_suOf ..) fun _ => calm_hash _
theorem calm_seat (st p) : Calm Γ (seat st p) := .seq (calm_guard _) fun _ => calm_need _
theorem calm_member (st p) : Calm Γ (member st p) := .seq (calm_seat ..) fun _ => .seq (calm_need _) fun _ => calm_pure _
theorem calm_admitted (st p su) : Calm Γ (admitted st p su) :=
  .seq (calm_seat ..) fun _ => .seq (calm_need _) fun _ => .seq (calm_guard _) fun _ => calm_pure _
theorem calm_seedAt (st p su U) : Calm Γ (seedAt st p su U) := .seq (calm_admitted ..) fun _ => .seq (calm_guard _) fun _ => calm_pure _
theorem calm_dealt (R s f f' l) : Calm Γ (dealt R s f f' l) := by
  unfold dealt; dsimp only; split
  · exact .seq (calm_mapM _ fun _ => calm_map (calm_mapM _ fun _ => calm_map (calm_value ..))) fun _ => calm_pure _
  · exact .seq (calm_map (calm_value ..)) fun _ => .seq (calm_mapM _ fun _ => calm_map (calm_value ..)) fun _ =>
      .seq (calm_mapM _ fun _ => calm_map (calm_value ..)) fun _ => calm_pure _
theorem calm_pads (r l i j c) : Calm Γ (pads r l i j c) :=
  .seq (calm_runKey ..) fun _ => .seq (calm_mapM _ fun _ => calm_map (calm_value ..)) fun _ => .seq (calm_value ..) fun _ => calm_pure _
theorem calm_seedHash (p n me) : Calm Γ (seedHash p n me) := .seq (calm_fresh ..) fun _ => .seq (calm_nonce ..) fun _ => calm_map (calm_str _)
theorem calm_sealOf (s c) : Calm Γ (sealOf s c) := calm_map (calm_str _)
theorem calm_meets (s j u salt c) : Calm Γ (meets s j u salt c) := .seq (calm_sealOf ..) fun _ => calm_pure _
theorem calm_passing (st p s X Q) : Calm Γ (passing st p s X Q) :=
  .seq (calm_member ..) fun _ => .seq (calm_hash _) fun _ => .seq (calm_guard _) fun _ => .seq (calm_all _ fun _ => .seq (calm_need _) fun c =>
    .seq (by cases c.2; exacts [calm_pure _, calm_meets ..]) fun _ => .seq (calm_saltOf ..) fun _ => .seq (calm_meets ..) fun _ => calm_pure _) fun _ => calm_pure _
theorem calm_drawn {M : Type} [AddCommGroup M] [Module T.A M] (s R su y j use) (part : Val (On T) → M) : Calm Γ (drawn s R su y j use part) :=
  calm_map (calm_mapM _ fun _ => calm_map (calm_value ..))
theorem calm_padding {M : Type} [AddCommGroup M] (s su Z j use) (part : Val (On T) → M) : Calm Γ (padding s su Z j use part) :=
  calm_map (calm_mapM _ fun _ => calm_map (calm_value ..))
theorem calm_barePoint (st p R su) : Calm Γ (barePoint st p R su) :=
  .seq (calm_admitted ..) fun _ => .seq (calm_need _) fun _ => .seq (calm_guard _) fun _ => calm_map (calm_drawn ..)

end KeyMoves.Bytes
