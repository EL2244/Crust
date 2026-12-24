import SeedEngine.Proof.HonestDefs
import SeedEngine.Proof.Game.ClashTools
import SeedEngine.Proof.Game.SumsKnown
import SeedEngine.Proof.CheckRing
/-! Actions in turn, code that runs again on a larger table, and the steps of a party on the oracle. -/
noncomputable section
namespace SeedEngine.Proof.Honest
open Common Finset Function Classical Setting Game
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {N : G.Matching} {p : G.Plan} {hid : G.Table} {ν : G.H → G.Dg} {v : G.View}
  {a : G.Replies} {o : G.H → G.Sent}

theorem each_support {Q σ β : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {n : ℕ} (f : Fin n → Prog Q R β)
    (I : σ → Prop) (A : Fin n → σ → Prop) (B : Fin n → β → σ → Prop)
    (step : ∀ j s, I s → A j s → ∀ r ∈ (lawWith h (f j) s).support,
      I r.2 ∧ B j r.1 r.2 ∧ ∀ j' ≠ j, (A j' s → A j' r.2) ∧ ∀ a, B j' a s → B j' a r.2)
    {s : σ} (hI : I s) (hA : ∀ j, A j s) : ∀ r ∈ (lawWith h (each n f) s).support, I r.2 ∧ ∀ j, B j (r.1 j) r.2 := by
  induction n generalizing I s with
  | zero => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨hI, fun j => j.elim0⟩
  | succ n ih =>
    intro r hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
    obtain rfl := mem_lawWith_pure.1 hr
    obtain ⟨i1, b1, k1⟩ := step 0 s hI (hA 0) a ha
    obtain ⟨⟨i2, b2⟩, k2⟩ := ih (fun j => f j.succ) (fun s => I s ∧ B 0 a.1 s) (fun j => A j.succ) (fun j => B j.succ)
      (fun j s hs h1 r hr => by
        obtain ⟨x, y, z⟩ := step j.succ s hs.1 h1 r hr
        exact ⟨⟨x, (z 0 (Fin.succ_ne_zero j).symm).2 _ hs.2⟩, y, fun j' ne => z j'.succ fun e => ne (Fin.succ_injective _ e)⟩)
      ⟨i1, b1⟩ (fun j => (k1 j.succ (Fin.succ_ne_zero j)).1 (hA _)) b hb
    exact ⟨i2, fun j => Fin.cases b2 k2 j⟩

theorem inTurn_support {Q σ β ι : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} [Fintype ι] (f : ι → Prog Q R β)
    (I : σ → Prop) (A : ι → σ → Prop) (B : ι → β → σ → Prop)
    (step : ∀ j s, I s → A j s → ∀ r ∈ (lawWith h (f j) s).support,
      I r.2 ∧ B j r.1 r.2 ∧ ∀ j' ≠ j, (A j' s → A j' r.2) ∧ ∀ a, B j' a s → B j' a r.2)
    {s : σ} (hI : I s) (hA : ∀ j, A j s) : ∀ r ∈ (lawWith h (inTurn f) s).support, I r.2 ∧ ∀ j, B j (r.1 j) r.2 := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
  have := each_support (fun n => f ((Fintype.equivFin ι).symm n)) I (fun n => A ((Fintype.equivFin ι).symm n))
    (fun n => B ((Fintype.equivFin ι).symm n)) (fun n s hs ha r hr =>
      let ⟨i, b, k⟩ := step _ s hs ha r hr
      ⟨i, b, fun n' ne => k _ ((Fintype.equivFin ι).symm.injective.ne ne)⟩) hI (fun n => hA _) x hx
  exact ⟨this.1, fun j => by simpa using this.2 (Fintype.equivFin ι j)⟩

/-! ## The oracle -/

variable {T T' : Tb G} {α β : Type}

variable (G) in
/-- The oracle as a host. -/
abbrev orc : (z : G.Hash) → Tb G → PMF (Hash.Ans G z × Tb G) := ro (Hash.law G)

theorem orc_grows {z : G.Hash} {r} (hr : r ∈ (orc G z T).support) : Grows T r.2 ∧ r.2 z = some r.1 := by
  obtain ⟨e, k⟩ := mem_ro _ hr
  rw [e]
  exact ⟨grows_update fun b hb => k b hb, update_self ..⟩

theorem run_grows (q : Prog G.Hash (Hash.Ans G) α) (T : Tb G) : ∀ r ∈ (lawWith (orc G) q T).support, Grows T r.2 :=
  lawWith_inv (h := orc G) (Inv := Grows T) (fun z _ hu _ hr => hu.trans (orc_grows (z := z) hr).1) q (.refl T)

/-- Code with no draw gives the same result again, on each larger table. -/
theorem replay {q : Prog G.Hash (Hash.Ans G) α} (hq : NoDraw q) {r} (hr : r ∈ (lawWith (orc G) q T).support)
    (h : Grows r.2 T') : lawWith (orc G) q T' = .pure (r.1, T') := by
  induction q generalizing T with
  | ret a => obtain rfl := mem_lawWith_pure.1 hr; rfl
  | draw l k => exact hq.elim
  | ask x k ih =>
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have : T' x = some y.1 := h _ _ (run_grows _ _ _ hr _ _ (orc_grows hy).2)
    show (orc G x T').bind _ = _
    rw [show orc G x T' = _ from ro_some _ this, PMF.pure_bind]
    exact ih _ (hq _) hr

theorem noDraw_bind {Z : Type} {V : Z → Type} {c : Prog Z V α} {f : α → Prog Z V β} (hc : NoDraw c) (hf : ∀ a, NoDraw (f a)) :
    NoDraw (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw l k => exact hc.elim
  | ask x k ih => exact fun r => ih r (hc r)

/-- The table grows, and at no call of the chain. -/
def Keeps (T T' : Tb G) : Prop := Grows T T' ∧ ∀ r g e, T' (.chain r g e) = T (.chain r g e)

theorem Keeps.refl (T : Tb G) : Keeps T T := ⟨.refl T, fun _ _ _ => rfl⟩
theorem Keeps.trans {T'' : Tb G} (h : Keeps T T') (k : Keeps T' T'') : Keeps T T'' :=
  ⟨h.1.trans k.1, fun r g e => (k.2 r g e).trans (h.2 r g e)⟩

theorem orc_keeps {z : G.Hash} (hz : ∀ r g e, z ≠ .chain r g e) {r} (hr : r ∈ (orc G z T).support) : Keeps T r.2 :=
  ⟨(orc_grows hr).1, fun k g e => by rw [(mem_ro _ hr).1, update_of_ne (hz k g e).symm]⟩

theorem grown_congr {g j part part' n d z} (w : Grown T g j part n d z) (h : ∀ i < n, part i = part' i) :
    Grown T g j part' n d z := by
  induction w with
  | zero => exact .zero
  | succ _ e ih => exact .succ (ih fun i hi => h i (by omega)) (by rw [← h _ (by omega)]; exact e)

theorem grow_support (g : G.Dg) (j : G.H) (f : ℕ → (ℕ → G.K.Λ) → G.K.Λ × G.K.Λ)
    (hf : ∀ i z z', (∀ k < i, z k = z' k) → f i z = f i z') : ∀ (n : ℕ) (T : Tb G),
    ∀ r ∈ (lawWith (orc G) (grow call g j (fun i z => pure (f i z)) n) T).support,
      Keeps T r.2 ∧ Grown r.2 g j (fun i => f i r.1.2.1) n r.1.1 r.1.2.1
  | 0, T, r, hr => by obtain rfl := mem_lawWith_pure.1 hr; exact ⟨.refl _, .zero⟩
  | n + 1, T, r, hr => by
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨k, w⟩ := grow_support g j f hf n T y hy
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain rfl := mem_lawWith_pure.1 hr
    have kb := orc_keeps (fun _ _ _ e => by cases e) hb
    have same (i) (hi : i ≤ n) : f i y.1.2.1 = f i (update y.1.2.1 n b.1.2) :=
      hf _ _ _ fun k hk => (update_of_ne (by omega) _ _).symm
    refine ⟨k.trans kb, .succ (grown_congr (w.mono kb.1) fun i hi => same i hi.le) ?_⟩
    rw [← same n le_rfl]
    exact (orc_grows hb).2

theorem grow_noDraw (g : G.Dg) (j : G.H) (f : ℕ → (ℕ → G.K.Λ) → G.K.Λ × G.K.Λ) :
    ∀ n, NoDraw (grow (call (R := Hash.Ans G)) g j (fun i z => pure (f i z)) n)
  | 0 => trivial
  | n + 1 => noDraw_bind (grow_noDraw g j f n) fun _ _ => trivial

theorem trees_support (P : G.Program) (g : G.Dg) (m : G.Msg) : ∀ (l : List G.H) (T : Tb G),
    ∀ r ∈ (lawWith (orc G) (trees call P g m l) T).support,
      Keeps T r.2 ∧ ∀ j ∈ l, ∃ d, Grown r.2 g j (m.part j) (parts (P.layers j)) d (r.1 j)
  | [], T, r, hr => by obtain rfl := mem_lawWith_pure.1 hr; exact ⟨.refl _, fun _ h => by cases h⟩
  | i :: l, T, r, hr => by
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨k, w⟩ := grow_support g i (fun n _ => m.part i n) (fun _ _ _ _ => rfl) _ T y hy
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨k', w'⟩ := trees_support P g m l _ b hb
    obtain rfl := mem_lawWith_pure.1 hr
    refine ⟨k.trans k', fun j hj => ?_⟩
    by_cases e : j = i
    · subst e; exact ⟨_, by simpa only [update_self] using w.mono k'.1⟩
    · simpa only [update_of_ne e] using w' j ((List.mem_cons.1 hj).resolve_left e)

theorem trees_noDraw (P : G.Program) (g : G.Dg) (m : G.Msg) : ∀ l, NoDraw (trees (call (R := Hash.Ans G)) P g m l)
  | [] => trivial
  | i :: l => noDraw_bind (grow_noDraw g i (fun n _ => m.part i n) _) fun _ => noDraw_bind (trees_noDraw P g m l) fun _ => trivial

/-- The coin of a level in round `r` meets a node. -/
abbrev Hits (P : G.Program) (r : ℕ) (k : G.Coins) : Prop :=
  ∃ c, ∃ i < (P.blocks c).length, r = P.depth + i + 1 ∧ Meets (G.ring c).node (k c).2

/-- What a party does after the call of the chain. -/
def tail (P : G.Program) (j : G.H) (v : G.View) (m : G.Msg) (a : G.Dg × G.Coins × G.Tail) : Prog G.Hash (Hash.Ans G) (Option G.View) := do
  let r := v.len + 1
  let o : G.Expansion ← if P.Linked ∧ r = P.tied + 1 then P.expand false <$> call (Hash.coin v.rid false (m (.coin false)))
    else if P.Linked ∧ r = P.tied + 3 then P.expand true <$> call (Hash.coin v.rid true (m (.coin true))) else pure 0
  let z ← if r = P.tied + 4 then trees call P v.now m P.dealers.toList else pure 0
  let v' : G.View := ⟨v.rid, v.steps ++ [(⟨m, P.coins r a.2, o, z⟩, a.1)]⟩
  pure (if (r ≤ P.depth ∧ ¬ P.test r (P.pub (P.replies v'.seen))) ∨ (j ∈ P.preparers ∧ Hits P r (P.coins r a.2)) then none
    else some v')

/-- Off a node all parties do the same. -/
theorem tail_eq {P : G.Program} {m : G.Msg} {a : G.Dg × G.Coins × G.Tail} (k : ¬ Hits P (v.len + 1) (P.coins (v.len + 1) a.2))
    (j j' : G.H) : tail P j v m a = tail P j' v m a := by
  unfold tail
  simp only [k, and_false]

theorem advance_eq {P : G.Program} {j : G.H} {sent m : G.Msg} {e : G.Str} (rd : X.read P (v.len + 1) e = some m)
    (kept : P.keep (v.len + 1) m = m) (own : ∀ x, P.when x = v.len + 1 → P.owner x = some j → m x = sent x) :
    advance call X P j v sent e = call (Hash.chain (v.len + 1) v.now e) >>= tail P j v m := by
  have : advance call X P j v sent e = if ∃ x, P.when x = v.len + 1 ∧ P.owner x = some j ∧ P.keep (v.len + 1) m x ≠ sent x
      then pure none else call (Hash.chain (v.len + 1) v.now e) >>= tail P j v (P.keep (v.len + 1) m) := by
    unfold advance
    simp only [rd]
    rfl
  rw [this, kept, if_neg fun ⟨x, a, b, c⟩ => c (own x a b)]

theorem tail_noDraw (P : G.Program) (j : G.H) (v : G.View) (m : G.Msg) (a : G.Dg × G.Coins × G.Tail) : NoDraw (tail P j v m a) := by
  have t (o : G.Expansion) : NoDraw ((if v.len + 1 = P.tied + 4 then trees call P v.now m P.dealers.toList else pure 0) >>= fun z =>
      (pure (if (v.len + 1 ≤ P.depth ∧ ¬ P.test (v.len + 1) (P.pub (P.replies
        (View.seen ⟨v.rid, v.steps ++ [(⟨m, P.coins (v.len + 1) a.2, o, z⟩, a.1)]⟩)))) ∨
          (j ∈ P.preparers ∧ Hits P (v.len + 1) (P.coins (v.len + 1) a.2)) then none
        else some ⟨v.rid, v.steps ++ [(⟨m, P.coins (v.len + 1) a.2, o, z⟩, a.1)]⟩) : Prog G.Hash (Hash.Ans G) (Option G.View))) :=
    noDraw_bind (by split_ifs; exacts [trees_noDraw .., trivial]) fun _ => trivial
  unfold tail
  dsimp only
  split_ifs at t ⊢ <;> first | exact fun o => t _ | exact t 0

theorem tail_support (P : G.Program) (j : G.H) (v : G.View) (m : G.Msg) (a : G.Dg × G.Coins × G.Tail) :
    ∀ r ∈ (lawWith (orc G) (tail P j v m a) T).support, Keeps T r.2 ∧ ∃ o z,
      (v.len + 1 = P.tied + 4 → ∀ j ∈ P.dealers, ∃ d, Grown r.2 v.now j (m.part j) (parts (P.layers j)) d (z j)) ∧
      r.1 = if (v.len + 1 ≤ P.depth ∧ ¬ P.test (v.len + 1) (P.pub (P.replies
        (View.seen ⟨v.rid, v.steps ++ [(⟨m, P.coins (v.len + 1) a.2, o, z⟩, a.1)]⟩)))) ∨
          (j ∈ P.preparers ∧ Hits P (v.len + 1) (P.coins (v.len + 1) a.2)) then none
        else some ⟨v.rid, v.steps ++ [(⟨m, P.coins (v.len + 1) a.2, o, z⟩, a.1)]⟩ := by
  have e : tail P j v m a = (if P.Linked ∧ v.len + 1 = P.tied + 1 then P.expand false <$> call (Hash.coin v.rid false (m (.coin false)))
      else if P.Linked ∧ v.len + 1 = P.tied + 3 then P.expand true <$> call (Hash.coin v.rid true (m (.coin true))) else pure 0) >>= fun o =>
      (if v.len + 1 = P.tied + 4 then trees call P v.now m P.dealers.toList else pure 0) >>= fun z =>
      (pure (if (v.len + 1 ≤ P.depth ∧ ¬ P.test (v.len + 1) (P.pub (P.replies
        (View.seen ⟨v.rid, v.steps ++ [(⟨m, P.coins (v.len + 1) a.2, o, z⟩, a.1)]⟩)))) ∨
          (j ∈ P.preparers ∧ Hits P (v.len + 1) (P.coins (v.len + 1) a.2)) then none
        else some ⟨v.rid, v.steps ++ [(⟨m, P.coins (v.len + 1) a.2, o, z⟩, a.1)]⟩) : Prog G.Hash (Hash.Ans G) (Option G.View)) := by
    unfold tail
    dsimp only
    split_ifs <;> rfl
  intro r hr
  rw [e] at hr
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  have k1 : Keeps T x.2 := by
    split_ifs at hx
    · obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hx
      exact orc_keeps (z := .coin _ false _) (fun _ _ _ e => by cases e) (lawWith_call (orc G) _ _ ▸ hb)
    · obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hx
      exact orc_keeps (z := .coin _ true _) (fun _ _ _ e => by cases e) (lawWith_call (orc G) _ _ ▸ hb)
    · obtain rfl := mem_lawWith_pure.1 hx; exact .refl _
  split_ifs at hy with h4
  · obtain ⟨k2, w⟩ := trees_support P _ m _ _ y hy
    exact ⟨k1.trans k2, _, _, fun _ j hj => w j (mem_toList.2 hj), rfl⟩
  · obtain rfl := mem_lawWith_pure.1 hy
    exact ⟨k1, _, _, fun e => absurd e h4, rfl⟩

theorem keep_keep (P : G.Program) (r : ℕ) (m : G.Msg) : P.keep r (P.keep r m) = P.keep r m := funext fun x => by
  unfold Program.keep
  split_ifs <;> rfl

/-- What a party sends. -/
theorem send_support (L : G.Live) (t : G.Table) (j : G.H) (y : G.Entry) :
    ∀ r ∈ (lawWith (orc G) (L.send X t j y) T).support, Keeps T r.2 ∧
      if L.view.len < L.req.prog.last then ∃ z, r.1 = (.round (L.message t j y z), { L with sent := L.message t j y z }) ∧
        (L.view.len + 1 = L.req.prog.tied + 4 → j ∈ L.req.prog.dealers →
          ∃ d, Grown r.2 L.view.now j ((L.message t j y z).part j) (parts (L.req.prog.layers j)) d z)
      else r.1 = (.verdict fun w => if j ∈ L.req.prog.preparers ∧ w ∈ L.req.prog.targets ∧ w ≠ j then L.toward X t w j else 0, L) := by
  intro r hr
  unfold Live.send at hr
  dsimp only at hr
  split_ifs at hr ⊢ with h1 h2
  · obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨g, hg, rfl⟩ := mem_lawWith_map.1 hx
    obtain rfl := mem_lawWith_pure.1 hr
    obtain ⟨k, w⟩ := grow_support L.view.now j (fun i z => (L.message t j y z).part j i) (fun i z z' hz => by
      unfold Msg.part Live.message
      dsimp only
      split_ifs
      exacts [listed_coins (i := ⟨i, by assumption⟩) hz .., rfl, rfl, rfl]) _ T g hg
    exact ⟨k, _, rfl, fun _ _ => ⟨_, w⟩⟩
  · obtain rfl := mem_lawWith_pure.1 hr
    exact ⟨.refl _, _, rfl, fun a b => absurd ⟨a, b⟩ h2⟩
  · obtain rfl := mem_lawWith_pure.1 hr
    exact ⟨.refl _, rfl⟩

/-! ## The chance of a node -/

theorem mean_meets {P : G.Program} (h : P.Fair) (r : ℕ) (c : G.Rg) : mean (unif (G.Dg × G.Coins × G.Tail))
    (fun a => ind (Meets (G.ring c).node (P.coins r a.2 c).2)) ≤ 15 / residues (G.ring c).Λ := by
  rw [mean_unif_prod]
  refine mean_le _ fun _ _ => ((mean_map _ (P.coins r) fun k => ind (Meets (G.ring c).node (k c).2)).symm.trans
    (congrArg (mean · _) (h.1 r))).trans_le ?_
  have e := Check.unif_map_onto ((AddMonoidHom.snd _ _).comp
    (Pi.evalAddMonoidHom (fun c : G.Rg => ((G.A → (G.ring c).Λ) × (G.B → (G.ring c).Λ)) × (G.ring c).Λ) c))
    (Prod.snd_surjective.comp (surjective_eval c))
  have := Check.mean_residue_mem (Λ := (G.ring c).Λ) ((fun m => IsLocalRing.residue _ ((G.ring c).node m)) '' Set.Iio 15) 15
    ((Set.encard_image_le _ _).trans (by rw [← Finset.coe_range, Set.encard_coe_eq_coe_finsetCard, card_range]))
  rw [← e, mean_map] at this
  refine le_trans (mean_ind_mono _ fun k _ ⟨m, hm, h⟩ => ⟨m, hm, ?_⟩) this
  rw [Check.isUnit_sub_iff, not_not] at h
  exact h.symm

/-- The chance of a node in the rounds after `n`. -/
def left (P : G.Program) (n : ℕ) : ℝ≥0∞ := ∑ c, ((P.blocks c).length - (n - P.depth) : ℕ) * (15 / residues (G.ring c).Λ)

theorem mean_hits {P : G.Program} (hf : P.Fair) (n : ℕ) : mean (unif (G.Dg × G.Coins × G.Tail))
    (fun a => ind (Hits P (n + 1) (P.coins (n + 1) a.2))) + left P (n + 1) ≤ left P n := by
  have : mean (unif (G.Dg × G.Coins × G.Tail)) (fun a => ind (Hits P (n + 1) (P.coins (n + 1) a.2))) ≤
      ∑ c, mean (unif (G.Dg × G.Coins × G.Tail)) fun a =>
      ind (∃ i < (P.blocks c).length, n + 1 = P.depth + i + 1 ∧ Meets (G.ring c).node (P.coins (n + 1) a.2 c).2) :=
    (mean_ind_mono _ fun _ _ ⟨c, h⟩ => ⟨c, mem_univ c, h⟩).trans (mean_ind_exists_le _ _ _)
  refine (add_le_add_left this _).trans ?_
  rw [left, left, ← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  by_cases h : P.depth ≤ n ∧ n < P.depth + (P.blocks c).length
  · rw [show (P.blocks c).length - (n - P.depth) = (P.blocks c).length - (n + 1 - P.depth) + 1 by omega, Nat.cast_succ, add_mul,
      one_mul, add_comm]
    exact add_le_add_right ((mean_ind_mono _ fun _ _ ⟨_, _, _, k⟩ => k).trans (mean_meets hf _ c)) _
  · rw [(mean_ind_eq_zero _ _).2 fun _ _ ⟨i, a, b, _⟩ => h (by omega), zero_add]
    exact mul_le_mul_left (Nat.cast_le.2 (by omega)) _

end SeedEngine.Proof.Honest
