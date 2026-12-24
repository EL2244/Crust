import MoulinTables.Proof.Wire.Locks.Same

/-! # Each call of a board is the call of its form over the operations -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {v : View p} {s : Secrets R} {j : p.Party}

theorem secrets_commit (a : Name) : (secretsOf (.commit a) : Code' R _) = pure 0 := rfl
theorem secrets_list (l : Listing p) : (secretsOf (.list l) : Code' R _) = pure 0 := rfl
attribute [local irreducible] each secretsOf List.finRange
theorem own_eq (y : Spot p) : onTables (R := R) (.own y) = secretsOf (.step y.view) >>= fun s => y.cast s <$> look (.hash (y.point s)) := rfl
theorem own_same (y : Spot p) {s : Secrets R} : Same y.view s (y.cast s <$> look (.hash (y.point s))) (onTables (.own y)) := by
  rw [own_eq]; exact (Same.secrets (fun s => y.cast s <$> look (.hash (y.point s)))).symm
theorem via_secrets (v : View p) : (op (R := R) (.secrets v)).via onTables = secretsOf (.step v) := via_call _ _
theorem secrets_via {α : Type} (f : Secrets R → Code' R α) : Same v s ((op (R := R) (.secrets v)).via onTables >>= f) (f s) := by
  rw [via_secrets]; exact Same.secrets f
theorem start_via {α : Type} {f f' : Secrets R → Code' R α} (h : ∀ s, Same v s (f s) (f' s)) (T : Tbl R) :
    lawWith tab (secretsOf (.step v) >>= f) T = lawWith tab ((op (R := R) (.secrets v)).via onTables >>= f') T := by
  rw [via_secrets]; exact Same.start h T
theorem via_op (x : Op R) : (op x).via onTables = onTables x := via_call _ _
theorem chain_eq (σ : Setting R) (h : j ∉ C') (i : Fin 16) : σ.chain C' v s i j = chainOf s v i j := by
  simp only [Setting.chain, chainOf, Named.gateKey, Named.guardKey, Named.seeds, if_neg h, firsts]
theorem accept_eq (n : Named R) (t : KitKeys R) (h : j ∉ C') : n.accept C' t j = (t j).1.1 + (t j).1.2 := by
  simp only [Named.accept, Named.seeds, if_neg h]
theorem own_body (σ : Setting R) (h : j ∉ C') (i : Fin 16) :
    Same v s (look (.hash (.body v i j (σ.chain C' v s i j))) : Code' R ((p.Party → R.K) × Vec 5 Fq)) (onTables (.own (.body v i j))) := by
  rw [chain_eq σ h]
  exact (Same.of_eq (id_map _).symm).trans (own_same (.body v i j))
theorem own_lock (n : Named R) (h : j ∉ C') (i : Fin 16) :
    Same v s (look (.hash (.lock v i j (n.accept C' (s.2 i) j))) : Code' R (Vec 5 Fq)) (onTables (.own (.lock v i j))) := by
  rw [accept_eq n _ h]
  exact (Same.of_eq (id_map _).symm).trans (own_same (.lock v i j))
theorem same_locked (σ : Setting R) (o : Values R) :
    Same v s (locked C' σ o s j (.step v)) ((lockedO C' σ o s j (.step v)).via onTables) := by
  simp only [locked, lockedO, via_each]
  refine Same.each fun i => ?_
  by_cases r : Released v i
  · simp only [if_pos r, via_map]
    refine Same.map _ ?_
    by_cases h : j ∈ C'
    · rw [if_pos h, via_op]; exact Same.refl _
    · rw [if_neg h, via_op]; exact own_lock _ h i
  · simp only [if_neg r]; exact Same.refl _
theorem same_streams (σ : Setting R) : Same v s (streams C' σ s j (.step v)) ((streamsO C' σ s j (.step v)).via onTables) := by
  simp only [streams, streamsO, via_map, via_each]
  refine Same.map _ (Same.each fun i => ?_)
  by_cases r : Released v i
  · simp only [if_pos r]
    by_cases h : j ∈ C'
    · rw [if_pos h, via_op]; exact Same.refl _
    · rw [if_neg h, via_op]; exact own_body _ h i
  · simp only [if_neg r]; exact Same.refl _
theorem same_opening {α : Type} (J : Job R) (M : Notes R) (a : α) :
    Same v s (pure a) ((opening C J M (.step v)).via onTables >>= fun _ => pure a) := by
  simp only [opening]
  split_ifs
  · rw [via_op]; simp only [onTables, bind_map_left]; exact (Same.secrets fun _ => pure a).symm
  · exact Same.refl _
theorem same_unlock (σ : Setting R) (i : Fin 16) (z : Option (Vec 5 Fq)) (M : Notes R) :
    Same v s (unlock C C' σ v i z M) ((unlockO C C' σ v i z M).via onTables) := by
  simp only [unlock, unlockO, secretsO, via_bind, via_foldlM, via_pure]
  refine (Same.secrets _).trans (Same.trans ?_ (secrets_via _).symm)
  refine Same.bind (Same.foldlM (fun M g hg => ?_) M) fun _ => Same.refl _
  have : g ∉ C' := (mem_sdiff.1 (mem_filter.1 (mem_toList.1 hg)).2.1).2
  rw [via_op]
  exact Same.bind (own_body σ this i) fun _ => Same.refl _

/-- The part of `fake` after the secrets. -/
theorem fake_step (σ : Setting R) (M : Notes R) {α : Type} (f f' : _ → Code' R α) (h : ∀ s a, Same v s (f a) (f' a)) (T : Tbl R) :
    lawWith tab (fake C C' σ M j (.step v) >>= f) T = lawWith tab ((fakeO C C' σ M j (.step v)).via onTables >>= f') T := by
  simp only [fake, fakeO, secretsO, via_bind, via_sample, via_pure, bind_assoc, pure_bind]
  refine start_via (fun s => ?_) T
  refine Same.bind (Same.refl _) fun u => Same.bind (Same.refl _) fun w => ?_
  by_cases c : j ∈ C'
  · simp only [if_pos c, bind_assoc, via_bind, via_pure, pure_bind]
    exact (same_locked σ _).bind fun z => (same_streams σ).bind fun b => h s _
  · simp only [if_neg c, bind_assoc, via_bind, via_pure, pure_bind]
    exact (same_streams σ).bind fun b => h s _

theorem pad_send (l : Label p) (J : Job R) (M : Notes R) (T : Tbl R) : lawWith tab (do
    let s ← secretsOf l
    let u : l.Msg R ← sample (match l with | .commit _ | .list _ | .step _ => unif _)
    let m := l.gather j fun O => if (O \ C).erase j ⊆ M.who l then
      J.total C C' s l - ∑ i ∈ O ∩ C, term C' J.setting {} 0 s i l O - ∑ i ∈ (O \ C).erase j, M.sent l i else u
    pure ((m, ← locked C' J.setting J.values s j l) + (← streams C' J.setting s j l),
      { M with who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j m) }) : Code' R _) T =
    lawWith tab ((padSend C C' j l J M).via onTables) T := by
  cases l with
  | commit a => rw [secrets_commit]; rfl
  | list l => rw [secrets_list]; rfl
  | step v =>
    simp only [padSend, secretsO, via_bind, via_sample, via_pure]
    refine start_via (fun s => ?_) T
    exact Same.bind (Same.refl _) fun u => (same_locked _ _).bind fun z => (same_streams _).bind fun b => same_opening J _ _

theorem lock_send (l : Label p) (J : Job R) (M : Notes R) (T : Tbl R) : lawWith tab (do
    let (u, M) ← fake C C' J.setting (J.notes C M l) j l
    let ask (v : View p) (M : Notes R) (i : Fin 16) : Code' R (Notes R) :=
      if Released v i ∧ v.list.signers \ C ⊆ M.who l ∧ J.Live v i then unlock C C' J.setting v i (J.answer v i) M else pure M
    let M ← match l with | .step v => (List.finRange 16).foldlM (ask v) M | _ => pure M
    pure (u, M) : Code' R _) T = lawWith tab ((lockSend C C' j l J M).via onTables) T := by
  cases l with
  | commit a => simp only [fake, secrets_commit]; rfl
  | list l => simp only [fake, secrets_list]; rfl
  | step v =>
    simp only [lockSend, via_bind, via_pure, via_foldlM]
    refine fake_step _ _ _ _ (fun s a => ?_) T
    refine Same.bind (Same.foldlM (fun M i _ => ?_) _) fun M => same_opening J M _
    rw [via_ite]
    split_ifs
    · exact same_unlock _ _ _ _
    · exact Same.refl _

theorem board_form {f f' g} (h : ∀ j l J M T, lawWith tab (f j l J M) T = lawWith tab ((f' j l J M).via onTables) T) (x : Post R) (B : Board R)
    (T : Tbl R) : lawWith tab (board C C' f g x B) T = lawWith first (boardO C C' f' g x B) T := by
  rw [show first (R := R) = fun x T => lawWith tab (onTables x) T from rfl, ← lawWith_via]
  unfold board boardO
  by_cases a : B.Allows C x
  swap
  · simp only [if_neg a]; rfl
  simp only [if_pos a]
  cases x with
  | hash z =>
    dsimp only
    rw [via_map]
    rcases B.set z with _ | y
    · exact congrArg (fun c => lawWith tab ((·, B) <$> c) T) (via_op (.hash z)).symm
    · rfl
  | send j l J => simp only [via_map, lawWith_map, h]
  | «show» j v i k =>
    by_cases c : j ∈ C'
    · simp only [if_pos c, via_map]
      erw [via_op]; rfl
    · simp only [if_neg c, via_map, accept_eq _ _ c]
      erw [via_op]; simp only [onTables, Functor.map_map]
theorem pad_form (x : Post R) (B : Board R) (T : Tbl R) : lawWith tab (padBoard C C' x B) T = lawWith first (padO C C' x B) T :=
  board_form (fun _ l J M T => pad_send l J M T) x B T
theorem lock_form (x : Post R) (B : Board R) (T : Tbl R) : lawWith tab (lockBoard C C' x B) T = lawWith first (lockO C C' x B) T :=
  board_form (fun _ l J M T => lock_send l J M T) x B T

end MoulinTables.Wire.Locks
